/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Computability.WordRAM.MemoryView
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame

/-!
# Metaprogramming engine for `struct_frame`

Implements 1-to-1 field transport for `Prop`-valued `structure` and conjunction predicates across
word-RAM state updates, delegating register equations to `RegsFrame.tryProve`, memory/view frame
conditions to `MemFrame.tryProve` and `ram_keep`, and leaf fallback to `wram_simp`. Loaded via
`public meta import` to keep metaprogramming internals out of non-meta kernel interfaces.

## Main definitions

* `Cslib.WordRAM.StructFrame.elabStructFrame`: elaborator for `struct_frame`.
-/

public meta section

namespace Cslib.WordRAM.StructFrame

open Lean Meta Elab Tactic

private def isViewApp (e : Expr) : Bool :=
  e.isAppOf ``Block.Realizes || e.isAppOf ``Block.HoldsList || e.isAppOf ``HeapAssertion.holds

private def tryNoteTactic (g : MVarId) (tag : Name) (h : Expr)
    (mkTac : Ident → MacroM (TSyntax `tactic)) : MetaM Bool := do
  return (← WP.Exec.tryMeta? (do
    let (fv, g1) ← g.note (← mkFreshUserName tag) h
    let id := mkIdent ((← g1.getDecl).lctx.get! fv).userName
    let rem ← g1.withContext <| Term.TermElabM.run' <| Tactic.run g1 do
      evalTactic (← liftMacroM <| mkTac id)
    unless rem.isEmpty do failure)).isSome

private def viewKeepSpec? (ht hty : Expr) : MetaM (Option (Name × Expr × Expr × Expr)) := do
  if ht.isAppOfArity ``Block.Realizes 3 && hty.isAppOfArity ``Block.Realizes 3 then
    let b := ht.getArg! 0
    let base ← mkAppM ``Block.base #[b]
    let hi ← mkAppM ``HAdd.hAdd #[base, ← mkAppM ``Block.length #[b]]
    return some (``Block.Realizes.keep, ht.getArg! 1, hty.getArg! 1, ← mkAppM ``Set.Ico #[base, hi])
  if ht.isAppOfArity ``Block.HoldsList 3 && hty.isAppOfArity ``Block.HoldsList 3 then
    let base := ht.getArg! 0
    let hi ← mkAppM ``HAdd.hAdd #[base, ← mkAppM ``List.length #[ht.getArg! 1]]
    let reads ← mkAppM ``Set.Ico #[base, hi]
    return some (``Block.HoldsList.keep, ht.getArg! 2, hty.getArg! 2, reads)
  if ht.isAppOfArity ``HeapAssertion.holds 2 && hty.isAppOfArity ``HeapAssertion.holds 2 then
    let fp ← mkAppM ``HeapAssertion.footprint #[ht.getArg! 0]
    let reads ← mkAppM ``SetLike.coe #[fp]
    return some (``HeapAssertion.keep, ht.getArg! 1, hty.getArg! 1, reads)
  return none

private def tryKeepView (g : MVarId) (h : Expr) : MetaM Bool := g.withContext do
  let ht := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let hty := (← instantiateMVars (← inferType h)).cleanupAnnotations
  unless isViewApp ht do return false
  if let some (keepLem, after, before, reads) ← viewKeepSpec? ht hty then
    if (← WP.Exec.tryMeta? (do
        let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Set.EqOn #[after, before, reads])
        unless ← MemFrame.tryProve mEq.mvarId! do failure
        let sub ← mkAppOptM ``Set.Subset.rfl #[none, some reads]
        g.assign (← mkExpectedTypeHint (← mkAppM keepLem #[h, mEq, sub]) ht))).isSome then
      return true
  tryNoteTactic g `sfView h fun id => `(tactic|
    (try dsimp only [Cslib.WordRAM.Data.set_mem, Cslib.WordRAM.Data.write_mem]
     ram_keep $id))

private def tryCloseRegEq (g : MVarId) (h lhs rhs : Expr) : MetaM Bool := do
  if (← WP.Exec.tryMeta? (do
      let (_, g1) ← g.note (← mkFreshUserName `sfReg) h
      unless ← RegsFrame.tryProve g1 do failure)).isSome then
    return true
  if let .app fn arg := lhs then
    let hit? ← WP.Exec.findHypRev? fun d ty => do
      let some (_, rl, rr) := ty.eq? | return none
      unless (← inferType rl).isForall do return none
      WP.Exec.tryMeta? do
        unless ← withReducible (isDefEq fn rl) do failure
        let step ← mkCongrFun d.toExpr arg
        unless ← withReducible (isDefEq (← inferType h) (← mkEq (mkApp rr arg) rhs)) do failure
        g.assign (← mkEqTrans step h)
    if hit?.isSome then return true
  tryNoteTactic g `sfReg h fun id => `(tactic|
    (wram_simp
     try exact $id
     try rfl))

private def unfoldSameHead? (tgt hty : Expr) : MetaM (Option (Expr × Expr)) := do
  let (.const c₁ _, .const c₂ _) := (tgt.getAppFn, hty.getAppFn) | return none
  if c₁ != c₂ || c₁ == ``And || c₁ == ``Eq || c₁ == ``Iff || isViewApp tgt then return none
  let env ← getEnv
  if WP.Exec.isPropStruct env c₁ then return none
  let some (.defnInfo _) := env.find? c₁ | return none
  let (some tgt', some hty') := (← unfoldDefinition? tgt, ← unfoldDefinition? hty) | return none
  return some (tgt', hty')

private def isAuxFactProp (e : Expr) : Bool :=
  e.isAppOf ``LE.le || e.isAppOf ``LT.lt || e.isAppOf ``Eq

private partial def exposeAuxFacts (g : MVarId) (h ty : Expr) (depth : ℕ := 0) :
    MetaM MVarId := do
  if depth ≥ 2 then return g
  let ty := ty.cleanupAnnotations
  if let some (p, q) := ty.and? then
    let g1 ← exposeAuxFacts g (mkApp3 (mkConst ``And.left) p q h) p depth
    return ← exposeAuxFacts g1 (mkApp3 (mkConst ``And.right) p q h) q depth
  let .const c _ := ty.getAppFn | return g
  let env ← getEnv
  if WP.Exec.isPropStruct env c then
    let mut cur := g
    for field in getStructureFields env c do
      let some proj := getProjFnForField? env c field | continue
      let p ← cur.withContext <| mkAppOptM proj ((ty.getAppArgs.map some).push (some h))
      if isAuxFactProp (← cur.withContext <| inferType p) then
        cur := (← cur.note (← mkFreshUserName `sfFact) p).2
    return cur
  if let some (.defnInfo _) := env.find? c then
    if depth == 0 && !isViewApp ty then
      if let some ty' ← unfoldDefinition? ty then
        return ← exposeAuxFacts g (← mkExpectedTypeHint h ty') ty' (depth + 1)
  if isAuxFactProp ty then return (← g.note (← mkFreshUserName `sfFact) h).2
  return g

private partial def frameField (g : MVarId) (h : Expr) (depth : ℕ := 0) :
    MetaM (Array MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let hty := (← instantiateMVars (← inferType h)).cleanupAnnotations
  if tgt.isLet || hty.isLet then
    let g' ← g.change (← zetaReduce tgt)
    return ← frameField g' (← mkExpectedTypeHint h (← zetaReduce hty)) depth
  if ← isDefEq tgt hty then
    g.assign h
    return #[]
  if let (.const c _, .const c' _) := (tgt.getAppFn, hty.getAppFn) then
    let env ← getEnv
    if c == c' && WP.Exec.isPropStruct env c then
      let fields := getStructureFields env c
      let gs ← g.constructor
      let args := hty.getAppArgs.map some
      let mut rem : Array MVarId := #[]
      for i in [:gs.length] do
        let gi := gs[i]!
        if hlt : i < fields.size then
          if let some proj := getProjFnForField? env c fields[i] then
            let hi ← gi.withContext <| mkAppOptM proj (args.push (some h))
            rem := rem ++ (← frameField gi hi (depth + 1))
          else rem := rem.push gi
        else rem := rem.push gi
      return rem
  if tgt.and?.isSome then
    if let some (hp, hq) := hty.and? then
      let gs ← g.constructor
      if gs.length == 2 then
        let r1 ← frameField gs[0]! (mkApp3 (mkConst ``And.left) hp hq h) depth
        let r2 ← frameField gs[1]! (mkApp3 (mkConst ``And.right) hp hq h) depth
        return r1 ++ r2
  if (← WP.Exec.tryMeta? (do
      let (_, g1) ← g.intros
      g1.refl)).isSome then return #[]
  if let some (_, lhs, rhs) := tgt.eq? then
    if lhs.isAppOf ``Data.regs then
      if ← tryCloseRegEq g h lhs rhs then return #[]
  if ← tryKeepView g h then return #[]
  if tgt.isForall && hty.isForall then
    if ← isDefEq tgt.bindingDomain! hty.bindingDomain! then
      let (fv, g1) ← g.intro1P
      return ← g1.withContext <| frameField g1 (mkApp h (mkFVar fv)) depth
  if !isViewApp tgt then
    if (← WP.Exec.tryMeta? (do
        let (_, g1) ← g.note (← mkFreshUserName `sfPrev) h
        unless ← MemFrame.tryProve g1 do failure)).isSome then
      return #[]
  if (tgt.find? fun e =>
      e.isAppOf ``Data.set || e.isAppOf ``Data.write ||
        e.isAppOf `Cslib.WordRAM.Data.havoc).isSome then
    if (← WP.Exec.tryMeta? (do
        let mut g0 := g
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``Fin 1 then
            g0 := (← g0.note (← mkFreshUserName `hfin) (← mkAppM ``Fin.isLt #[d.toExpr])).2
        unless ← tryNoteTactic g0 `sfPrev h fun id => `(tactic|
            (try wram_simp
             try exact $id)) do failure)).isSome then
      return #[]
  if depth < 8 then
    if let some (tgt', hty') ← unfoldSameHead? tgt hty then
      return ← frameField (← g.change tgt') (← mkExpectedTypeHint h hty') (depth + 1)
    if tgt.isAppOf ``Block.Realizes && hty.isAppOf ``Block.Realizes then
      if (← WP.Exec.tryMeta? (do
          let (some tgt', some hty') := (← unfoldDefinition? tgt, ← unfoldDefinition? hty) | failure
          let rem ← frameField (← g.change tgt') (← mkExpectedTypeHint h hty') (depth + 1)
          unless rem.isEmpty do failure)).isSome then
        return #[]
  return #[(← g.note (← mkFreshUserName `hprev) h).2]

private def findMatchingHyp? (tgt : Expr) : MetaM (Option Expr) := do
  let .const c _ := tgt.getAppFn | return none
  WP.Exec.findHypRev? fun d ty => return if ty.getAppFn.isConstOf c then some d.toExpr else none

/-- Elaborator for `struct_frame` and `struct_frame h`. -/
def elabStructFrame (h? : Option Term) : TacticM Unit := withMainContext do
  recordExtraModUse (isMeta := false) `Init.Omega
  let g0 ← getMainGoal
  let tgt ← instantiateMVars (← g0.getType)
  let hExpr ← match h? with
    | some hTerm => Term.elabTerm hTerm none
    | none =>
      let some e ← findMatchingHyp? tgt
        | throwError "struct_frame: no hypothesis matches goal head{indentExpr tgt}"
      pure e
  let hTy ← instantiateMVars (← inferType hExpr)
  if let (.const c₁ _, .const c₂ _) :=
      (tgt.cleanupAnnotations.getAppFn, hTy.cleanupAnnotations.getAppFn) then
    if c₁ == c₂ then
      let (tgtArgs, hArgs) := (tgt.cleanupAnnotations.getAppArgs, hTy.cleanupAnnotations.getAppArgs)
      for idx in [:min tgtArgs.size hArgs.size] do
        if idx + 1 < tgtArgs.size && tgtArgs[idx]!.hasExprMVar then
          discard <| isDefEq tgtArgs[idx]! hArgs[idx]!
  let g1 ← exposeAuxFacts g0 hExpr hTy
  replaceMainGoal (← frameField g1 hExpr).toList

end Cslib.WordRAM.StructFrame

end
