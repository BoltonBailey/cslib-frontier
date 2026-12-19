/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.RegisterFrame
public import CslibFrontier.Computability.WordRAM.StoreFree
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public import Mathlib.Data.Set.Function
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame.Core
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame.Discharge
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame.Scan
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame.Search

/-!
# Memory facts across calls

A proof about a word-RAM program carries memory invariants and cell values across calls: each
subprogram specification gives a result state `y` together with either a whole-memory equation
`y.mem = x.mem`, a *frame* `∀ a, P₁ a → … → y.mem a = x.mem a`, a `Set.EqOn y.mem x.mem R`, a
`Modifies writes x.mem y.mem`, or a store-free execution `Exec w c x y n` / `ExecWithin w c x y T`.
Writing frame chains by hand repeats arithmetic disjointness proofs (`by wram_omega`) and manual
`.trans` pipelines across intermediate states.

This file provides `mem_frame`, the memory-framing twin of `regs_frame`
(`CslibFrontier/Computability/WordRAM/SymbolicExec/Frame.lean`), discharging whole-memory edges
from store-free executions via `Code.StoreFree`, `Exec.mem_eq`, and `ExecWithin.mem_eq` (re-exported
from `CslibFrontier.Computability.WordRAM.StoreFree`). Implementation internals live in
`MemFrame.Core`, `MemFrame.Discharge`, `MemFrame.Scan`, and `MemFrame.Search` (loaded via
`public meta import` to keep them out of non-meta kernel interfaces).

## Main definitions

* `mem_frame`: the tactic proving whole-memory equations `z.mem = x.mem`, pointwise reads
  `z.mem a = v` / `z.mem a = x.mem a`, quantified frames `∀ a, P a → z.mem a = x.mem a`,
  `Set.EqOn`, `Modifies`, conjunctions, and `Prop`-valued structures (plus user-selected unfolded
  `Prop` definitions via `mem_frame [TableRep, ...]`).
* `Cslib.WordRAM.MemFrame.decompose`, `Cslib.WordRAM.MemFrame.closeAtomic`,
  `Cslib.WordRAM.MemFrame.tryProve`: metaprogramming entry points used by `mem_frame` and
  `struct_frame`.
-/

public section

namespace Cslib.WordRAM

namespace MemFrame

open Lean Meta Elab Tactic

private meta def fvarsIn (lctx : LocalContext) (e : Expr) : Bool :=
  !e.hasFVar ||
    (e.find? fun t => match t with | .fvar fv => !lctx.contains fv | _ => false).isNone

/-- Decompose a goal through `And`, `Prop`-valued structures, and user-selected `unfoldDefs`
`Prop` definitions, plus `Modifies` / `Set.EqOn` / universal quantifiers. -/
meta partial def decompose (unfoldDefs : NameSet) (g : MVarId) :
    MetaM (Array MVarId) := g.withContext do
  let (_, g) ← g.intros
  g.withContext do
    let tgt0 ← instantiateMVars (← g.getType)
    let tgtZ := headZeta tgt0
    let g ← if tgtZ != tgt0 then g.replaceTargetDefEq tgtZ else pure g
    let tgt ← instantiateMVars (← g.getType)
    let stepTarget? : MetaM (Option Expr) := do
      if tgt.isAppOfArity ``Modifies 3 || tgt.isAppOfArity ``Set.EqOn 5 then
        if let some t ← withAtLeastTransparency .default <| unfoldDefinition? tgt then return some t
      if let .const c _ := tgt.getAppFn then
        if ← isMatcher c then
          let t ← withAtLeastTransparency .default <| whnf tgt
          if t != tgt then return some t
        if unfoldDefs.contains c then
          if let some t ← unfoldHeadDef? unfoldDefs tgt then return some t
      return none
    if let some tgt' ← stepTarget? then return ← decompose unfoldDefs (← g.replaceTargetDefEq tgt')
    let .const c _ := (← whnfR tgt).getAppFn | return #[g]
    let env ← getEnv
    let isPropStruct := c == ``And ||
      (c != ``Iff && isStructure env c && !isClass env c &&
        match env.find? c with | some info => info.type.getForallBody.isProp | none => false)
    unless isPropStruct do return #[g]
    let some gs ← tryMeta? g.constructor | return #[g]
    return (← gs.toArray.mapM (decompose unfoldDefs)).flatten

/-- Close an atomic subgoal `g`, reusing an already scanned parent context (`base?`) and
`baseLCtx`-guarded `Code.StoreFree` cache across sibling subgoals of `decompose`. -/
private meta partial def closeAtomicWithBase (unfoldDefs : NameSet)
    (hints : Array (Expr × MessageData × Bool))
    (base? : Option (Facts × FVarIdSet × IO.Ref (Std.HashMap (Name × ℕ) Bool)))
    (sharedStoreFree? : Option (LocalContext × IO.Ref (Std.HashMap Expr (Option Expr))))
    (g : MVarId) :
    MetaM (Option (Expr × Expr × Array (Expr × Array (MessageData × Expr)))) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  if let some h ← WP.Exec.assumption? tgt then
    g.assign h
    return none
  let (F, _, _, hasNewSF) ← scan unfoldDefs hints base?
  let initSF ← match sharedStoreFree? with
    | none => pure {}
    | some (_, ref) =>
      let m ← ref.get
      pure (if hasNewSF then m.filter fun _ v => v.isSome else m)
  let cache ← IO.mkRef ({ storeFree := initSF } : Cache)
  let syncSF : MetaM Unit := do
    if let some (baseLCtx, ref) := sharedStoreFree? then
      let env ← getEnv
      let cur := (← cache.get).storeFree
      ref.modify fun shared => cur.fold (init := shared) fun acc k v =>
        match v with
        | some pf =>
          if fvarsIn baseLCtx k && fvarsIn baseLCtx pf && constsInEnv env pf then
            acc.insert k (some pf) else acc
        | none => if !hasNewSF && fvarsIn baseLCtx k then acc.insert k none else acc
  let assignDone (gCur : MVarId) (pf : Expr) := do
    syncSF
    gCur.assign pf
    return none
  if let some (α, lhs, rhs) := tgt.cleanupAnnotations.eq? then
    let lhs ← instantiateMVars lhs
    let rhs ← instantiateMVars rhs
    if !α.isConstOf ``Nat then
      if ← isMemType α then
        if let some pf ← findWholeMemEq? F cache lhs rhs then
          return ← assignDone g (← mkExpectedTypeHint pf tgt)
        let sfSnap? ← sharedStoreFree?.mapM fun (_, ref) => ref.get
        let saved ← saveState
        if let some gBody ← tryMeta? (do
          let [g1] ← g.apply (mkConst ``funext [Level.one, Level.one]) | failure
          return (← g1.intro1).2) then
          syncSF
          if (← closeAtomicWithBase unfoldDefs hints base? sharedStoreFree? gBody).isNone then
            return none
        saved.restore
        if let (some (_, ref), some snap) := (sharedStoreFree?, sfSnap?) then ref.set snap
        syncSF
        return some (tgt, tgt, (← cache.get).stuck)
    if α.isConstOf ``Nat then
      if let some pf ← solveNatEq? F cache lhs rhs then
        return ← assignDone g (← mkExpectedTypeHint pf tgt)
  let ctx ← Simp.mkContext (config := { maxSteps := 20000 })
    (congrTheorems := ← getSimpCongrTheorems)
  let (res, stats) ← Simp.main tgt ctx (methods := { pre := frameSimpStep F cache })
  Simp.reportDiag stats.diag
  if (← instantiateMVars res.expr).cleanupAnnotations != tgt.cleanupAnnotations then
    let g' ← applySimpResultToTarget g tgt res
    let tgt' ← instantiateMVars (← g'.getType)
    if let some h ← WP.Exec.assumption? tgt' then return ← assignDone g' h
    if let some (α, a, b) := tgt'.cleanupAnnotations.eq? then
      if ← isDefEq a b then return ← assignDone g' (← mkEqRefl a)
      if α.isConstOf ``Nat then
        if let some h ← discharge F cache tgt' then return ← assignDone g' h
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← withReducible (isDefEq d.type tgt') then
        return ← assignDone g' d.toExpr
    syncSF
    return some (tgt, tgt', (← cache.get).stuck)
  if let some (α, lhs, rhs) := tgt.cleanupAnnotations.eq? then
    if α.isConstOf ``Nat then
      let bestL ← bestReadTarget F cache lhs
      let bestR ← bestReadTarget F cache rhs
      if bestL != lhs || bestR != rhs then
        syncSF
        return some (tgt, mkNatEq bestL bestR, (← cache.get).stuck)
  syncSF
  return some (tgt, tgt, (← cache.get).stuck)

/-- Try to close a single atomic subgoal `g`. Returns `none` on success or `some (orig, left)`
plus stuck entries for diagnostics. -/
meta partial def closeAtomic (unfoldDefs : NameSet)
    (hints : Array (Expr × MessageData × Bool)) (g : MVarId) :
    MetaM (Option (Expr × Expr × Array (Expr × Array (MessageData × Expr)))) :=
  closeAtomicWithBase unfoldDefs hints none none g

private meta def runGoal (unfoldDefs : NameSet) (hints : Array (Expr × MessageData × Bool))
    (stopOnFirst : Bool) (g0 : MVarId) :
    MetaM (Array (MVarId × Expr × Expr × Array (Expr × Array (MessageData × Expr)))) := do
  let baseLCtx ← g0.withContext getLCtx
  let subgoals ← decompose unfoldDefs g0
  let base? ← if subgoals.size > 1 then
      g0.withContext do
        let (F, seen, memo, _) ← scan unfoldDefs hints
        pure (some (F, seen, memo))
    else pure none
  let sharedSF ← IO.mkRef ({} : Std.HashMap Expr (Option Expr))
  let mut failures := #[]
  for g in subgoals do
    if let some (orig, left, stuck) ←
        closeAtomicWithBase unfoldDefs hints base? (some (baseLCtx, sharedSF)) g then
      failures := failures.push (g, orig, left, stuck)
      if stopOnFirst then break
  return failures

/-- Attempt to close `g` with `mem_frame`, restoring the state and returning `false` on failure. -/
meta def tryProve (g : MVarId) (unfoldDefs : NameSet := {})
    (hints : Array (Expr × MessageData × Bool) := #[]) : MetaM Bool := do
  let saved ← saveState
  let ok ← try
    pure (← runGoal unfoldDefs hints true g).isEmpty
  catch ex =>
    rethrowFatal ex
    pure false
  unless ok do saved.restore
  return ok

private meta def elabHints (args : Array Term) :
    TacticM (NameSet × Array (Expr × MessageData × Bool)) := do
  let mut defs : NameSet := {}
  let mut terms : Array (Expr × MessageData × Bool) := #[]
  let env ← getEnv
  for stx in args do
    let raw := stx.raw
    if raw.isIdent then
      let sIdent ← saveState
      let n ← try withoutRecover <| realizeGlobalConstNoOverloadWithInfo raw
        catch ex =>
          rethrowFatal ex
          sIdent.restore (restoreInfo := true)
          pure Name.anonymous
      match env.find? n with
      | some (.defnInfo _) | some (.opaqueInfo _) =>
        defs := defs.insert n
        continue
      | some (.thmInfo _) =>
        terms := terms.push (← mkConstWithFreshMVarLevels n, m!"{.ofConstName n}", true)
        continue
      | _ => if n != Name.anonymous then sIdent.restore (restoreInfo := true)
    let e ← instantiateMVars (← withMainContext <| elabTerm stx none)
    terms := terms.push (e, m!"{stx}", true)
  return (defs, terms)

end MemFrame

/-- `mem_frame` proves a fact about memory after a sequence of stores or calls from the frames
among the hypotheses:

* an exact memory equality `z.mem = x.mem` (or `y.mem = m`);
* a single cell read `z.mem a = v`, `z.mem a = x.mem a`, or `z.mem a = ?v` (inferring `?v`);
* a quantified frame `∀ a, P₁ a → … → z.mem a = x.mem a`, `Set.EqOn z.mem x.mem R`, or
  `Modifies F x.mem z.mem`;
* an indexed slice equality `∀ i, P i → z.mem (base + i) = f i`;
* a conjunction or `Prop`-valued structure of any of the above (splitting fields recursively).

Optional hints `mem_frame [h₁, h₂, DefName]` supply either extra fact terms / polymorphic frame
lemmas (such as `insertMem_of_outside`) or `def` names to unfold when splitting goals and
hypotheses (such as `TableRep` or `restoreAfterHashInitData`).

It follows each memory map or read back through:

* whole-memory equations `h : y.mem = x.mem` and state equations `h : y = x`;
* store-free execution hypotheses `he : Exec w c x y n` / `ExecWithin w c x y T` (or any `J`
  with a `J.mem_eq` lemma), deciding `Code.StoreFree c` in the kernel when `c` is closed and
  structurally when `c` contains parameters;
* pointwise frames `∀ a, P a → y.mem a = x.mem a`, `Set.EqOn`, and `Modifies`;
* `Data.set`, `Data.comap`, `Data.extend`, `Data.havoc`, `Data.write`, `Function.update`, and
  `let`-bound states;
* concrete cell values `h : x.mem a = v` and indexed slice equations
  `∀ i, P i → x.mem (base + i) = f i`.

Frame premises (`a ≠ b`, `a < base ∨ base + n ≤ a`, `a ∉ b.footprint`, `a ∉ Finset.Ico l u`,
`a ∈ Set.Ico l u`, …) are discharged by closed evaluation, hypotheses, `omega`, and silent
`@[wram_arith]` unfolding without triggering `linter.unnecessaryWramOmega`. -/
syntax (name := memFrame) "mem_frame" (" [" term,* "]")? : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| mem_frame $[[$args,*]]?) => withMainContext do
    recordExtraModUse (isMeta := false) `Init.Omega
    let (unfoldDefs, hints) ← MemFrame.elabHints ((args.map (·.getElems)).getD #[])
    let failures ← MemFrame.runGoal unfoldDefs hints false (← getMainGoal)
    unless failures.isEmpty do
      let mut msg := m!"mem_frame: could not prove"
      for (g, orig, left, stuck) in failures do
        msg := msg ++ (← g.withContext do
          let mut sub := indentExpr orig
          unless left == orig do sub := sub ++ m!"\nFollowing the frames leaves{indentExpr left}"
          for (e, failed) in stuck do
            if failed.isEmpty then
              sub := sub ++ m!"\nNo hypothesis gives `{e}` or a frame of its memory."
            else
              for (f, p) in failed do
                sub := sub ++ m!"\n`{f}` does not give `{e}`: it needs{indentExpr p}"
          addMessageContext sub)
      throwError msg
    replaceMainGoal []

end Cslib.WordRAM

end
