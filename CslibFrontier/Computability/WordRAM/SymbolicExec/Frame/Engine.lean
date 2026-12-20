/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Computability.WordRAM.RegisterFrame
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame.Scan

/-!
# Frame-following engine and tactic elaborators for `regs_frame`, `wram_exec *`, and `wram_simp *`

Follows register reads back through frames, `Data.set`, `Data.write`, `Data.extend`, `Data.comap`,
`Data.havoc`, and `let`-bindings, decomposes conjunction / `Prop`-structure goals, and drives
`regs_frame`, `wram_exec *`, and `wram_simp *`. Loaded via `public meta import` to keep internals
out of non-meta kernel interfaces.

## Main definitions

* `Cslib.WordRAM.RegsFrame.Stuck`, `Cslib.WordRAM.RegsFrame.reduceExtendRegs?`,
  `Cslib.WordRAM.RegsFrame.frameSimp`, `Cslib.WordRAM.RegsFrame.components`,
  `Cslib.WordRAM.RegsFrame.closeGoal`, `Cslib.WordRAM.RegsFrame.tryProve`,
  `Cslib.WordRAM.RegsFrame.autoReadSimp`: public metaprogramming entry points re-exported by
  `CslibFrontier.Computability.WordRAM.SymbolicExec.Frame`.
-/

public meta section

namespace Cslib.WordRAM.RegsFrame

open Lean Meta Elab Tactic

private def knownPropHeads : Array Name :=
  #[``Ne, ``Not, ``Eq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``And, ``Or, ``Membership.mem,
    ``Code.Preserves]

private def applyFrameDirect? (f : Frame) (eR eS eIdx : Expr)
    (cache? : Option (IO.Ref EvalCache)) : MetaM (Option (Except (Option Expr) (Expr × Expr))) := do
  let .forallE _ dom0 rest0 _ := f.type | return none
  let dom0C := dom0.cleanupAnnotations
  unless dom0C.isAppOfArity ``Fin 1 && dom0C.appArg! == eR do return none
  let mut cur := rest0
  let mut premDoms : Array Expr := #[]
  while cur.isForall do
    let .forallE _ d b _ := cur | break
    premDoms := premDoms.push d
    cur := b
  let some (_, lhs, rhs) := cur.cleanupAnnotations.eq? | return none
  let (some (rL, sL, iL), some (rR, sR, iR)) := (read? lhs, read? rhs) | return none
  let k := premDoms.size
  unless iL == .bvar k && iR == .bvar k && rL == eR && rR == eR && sL == eS &&
      !sR.hasLooseBVars do
    return none
  let mut subst : Array Expr := #[eIdx]
  for dom in premDoms do
    let p := if dom.hasLooseBVars then dom.instantiateRev subst else dom
    unless p.cleanupAnnotations.getAppFn.constName?.any knownPropHeads.contains do
      unless ← isProp p do return none
    let some h ← discharge p cache? | return some (.error (some p))
    subst := subst.push h
  return some (.ok (mkApp3 (mkConst ``Data.regs) eR sR eIdx, mkAppN f.proof subst))

private def applyFrame (f : Frame) (e : Expr) (cache? : Option (IO.Ref EvalCache) := none) :
    MetaM (Except (Option Expr) (Expr × Expr)) := do
  if let some (eR, eS, eIdx) := read? e then
    if let some res ← applyFrameDirect? f eR eS eIdx cache? then return res
  withNewMCtxDepth do
    let (xs, _, body) ← forallMetaTelescope f.type
    let some (_, lhs, rhs) := body.eq? | return .error none
    unless ← withReducible (isDefEq lhs e) do return .error none
    for x in xs do
      let x' ← instantiateMVars x
      unless x'.isMVar do continue
      let p ← instantiateMVars (← inferType x')
      unless ← isProp p do return .error none
      let some h ← discharge p cache? | return .error (some p)
      x'.mvarId!.assign h
    return .ok (← instantiateMVars rhs, ← instantiateMVars (mkAppN f.proof xs))

/-- The reads that could not be followed further, each with the frames of its state and the
premise of each that could not be proved. -/
abbrev Stuck := Array (Expr × Array (MessageData × Expr))

private def mkExtendEqHit (r f y x j i : Expr) (useRefl : Bool := false) :
    MetaM (Option (Expr × Expr)) := do
  let some hf ← proveBankInjective? f | return none
  let hEq ← if useRefl then mkEqRefl j else mkDecideProof (← mkEq (mkApp f i) j)
  return some (mkApp3 (mkConst ``Data.regs) r y i,
    ← mkAppM ``Data.extend_regs_of_eq #[hf, y, x, i, j, hEq])

/-- Reduce a single register read `d.regs j` across `Data.extend`:
* `(y.extend f x).regs (f i) = y.regs i` using `proveBankInjective? f`
* `(y.extend f x).regs j = x.regs j` when a hypothesis gives `j ∉ Set.range f` or `∀ k, f k ≠ j`
* `Fin.castAdd` / `Fin.castLE` / `Fin.natAdd` numeric and symbolic embeddings
* closed finite banks `f : Fin n → Fin s` with literal `j`. -/
def reduceExtendRegs? (r s f y x j : Expr) : MetaM (Option (Expr × Expr)) :=
    withAtLeastTransparency .default do
  if let .app f' a := j then
    if f' == f then
      if let some hit ← mkExtendEqHit r f y x j a (useRefl := true) then return some hit
  if let some hne ← WP.Exec.forallRangeNe? f j then
    return some (mkApp3 (mkConst ``Data.regs) s x j,
      ← mkAppM ``Data.extend_regs_of_forall_ne #[y, x, j, hne])
  if let some (some hit) ← WP.Exec.tryMeta? (do
      let memNot := mkNot (← mkAppM ``Membership.mem #[← mkAppM ``Set.range #[f], j])
      let some hj ← WP.Exec.assumption? memNot | return none
      return some (mkApp3 (mkConst ``Data.regs) s x j,
        ← mkAppM ``Data.extend_regs_of_notMem #[y, x, hj])) then
    return some hit
  let finR := mkApp (mkConst ``Fin) r
  let (some n, some jv) := (← getNatValue? (← whnf r), ← WP.Exec.regValue? s j) | return none
  if f.isAppOfArity ``Fin.castLE 3 then
    if jv < n then
      if let some hit ← mkExtendEqHit r f y x j (← mkNumeral finR jv) then return some hit
    else
      let hle ← mkDecideProof (← mkAppM ``LE.le #[r, mkApp2 (mkConst ``Fin.val) s j])
      let pf ← mkAppOptM ``Data.extend_castLE_regs_of_le
        #[some r, some s, some (f.getArg! 2), some y, some x, some j, some hle]
      return some (mkApp3 (mkConst ``Data.regs) s x j, pf)
  let tryIdx (k : ℕ) : MetaM (Option (Option (Expr × Expr))) := do
    let i ← mkNumeral finR k
    let some iv ← WP.Exec.regValue? s (mkApp f i) | return none
    if iv == jv then return some (← mkExtendEqHit r f y x j i)
    return some none
  if jv < n then
    if let some (some hit) ← tryIdx jv then return some hit
  if n ≤ 64 then
    for k in [:n] do
      let some hit? ← tryIdx k | return none
      if let some hit := hit? then return some hit
    let hp := mkAppN (mkConst ``Data.extend_regs_of_forall_ne) #[r, s, f, y, x, j]
    let .forallE _ p _ _ ← inferType hp | return none
    if let some (some hi) ← WP.Exec.decideClosed? p then
      return some (mkApp3 (mkConst ``Data.regs) s x j, mkApp hp hi)
  return none

private def reduceComapRegs? (r s f x i : Expr) : MetaM (Option (Expr × Expr)) := do
  let xExpanded ← match x with | .fvar fv => pure ((← fv.getValue?).getD x) | _ => pure x
  match_expr xExpanded with
  | Data.extend r' _ f' y caller =>
    if ← isDefEq f f' then
      if let some hf ← proveBankInjective? f then
        let hComap ← mkAppM ``Data.comap_extend #[hf, y, caller]
        let regFn ← withLocalDeclD `_d (mkApp (mkConst ``Data) r') fun d =>
          mkLambdaFVars #[d] (mkApp3 (mkConst ``Data.regs) r' d i)
        return some (mkApp3 (mkConst ``Data.regs) r' y i, ← mkCongrArg regFn hComap)
  | _ => pure ()
  return some (mkApp3 (mkConst ``Data.regs) s x (mkApp f i),
    mkAppN (mkConst ``Data.comap_regs) #[r, s, f, x, i])

private def reduceHavocRegs? (B r c x v m i : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let presLem := `Cslib.WordRAM.Data.havoc_regs_of_preserves
  let notPresLem := `Cslib.WordRAM.Data.havoc_regs_of_not_preserves
  unless env.contains presLem do return none
  let presProp := mkApp4 (mkConst ``Code.Preserves) B r i c
  if let some hp ← discharge presProp then
    return some (mkApp3 (mkConst ``Data.regs) r x i,
      ← mkAppOptM presLem #[some B, some r, some c, some i, some hp, some x, some v, some m])
  if env.contains notPresLem then
    let notPresProp := mkNot presProp
    let hnp? ← match ← WP.Exec.decideClosed? notPresProp with
      | some r => pure r
      | none => WP.Exec.assumption? notPresProp
    if let some hnp := hnp? then
      return some (mkApp v i,
        ← mkAppOptM notPresLem #[some B, some r, some c, some i, some hnp, some x, some v, some m])
  return none

private def stepWrapperRegs? (s i : Expr) : MetaM (Option (Expr × Expr)) := do
  let a := s.getAppArgs
  if s.isAppOfArity ``Data.extend 5 then reduceExtendRegs? a[0]! a[1]! a[2]! a[3]! a[4]! i
  else if s.isAppOfArity ``Data.comap 4 then reduceComapRegs? a[0]! a[1]! a[2]! a[3]! i
  else if s.isAppOfArity `Cslib.WordRAM.Data.havoc 6 then
    reduceHavocRegs? a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! i
  else return none

private def followRead (F : Facts) (stuck? : Option (IO.Ref Stuck))
    (cache? : Option (IO.Ref EvalCache)) (e : Expr) : MetaM (Option (Expr × Option Expr)) := do
  if let some ref := cache? then
    if stuck?.isNone then
      let c ← ref.get
      if let some hit := c.resolved[e]? then
        let lctx ← getLCtx
        match hit with
        | some (cur, pf?) => if fvarsIn lctx cur && pf?.all (fvarsIn lctx) then return hit
        | none => if lctx.numIndices == c.baseLCtx.numIndices then return none
  let mut cur := e
  let mut proof? : Option Expr := none
  let mut visited : Std.HashSet Expr := {}
  let mut changed := false
  repeat
    let some (r, s, i) := read? cur | do
      if let some (r, v, i) ← finFnRead? cur then
        if !visited.contains v then
          visited := visited.insert v
          if let some (val, h) := F.values[(v, ← regKeyCached cache? r i)]? then
            proof? ← WP.Exec.mkEqTransOpt proof? (← mkExpectedTypeHint h (← mkEq cur val))
            cur := val
            continue
      break
    if visited.contains s then break
    visited := visited.insert s
    if let some (v, h) := F.values[(s, ← regKeyCached cache? r i)]? then
      proof? ← WP.Exec.mkEqTransOpt proof? (← mkExpectedTypeHint h (← mkEq cur v))
      cur := v
      continue
    if let some (rhs, h) ← WP.Exec.reduceRegsFast? r s i then
      proof? ← WP.Exec.mkEqTransOpt proof? h
      cur := rhs
      continue
    let mut next? := none
    let mut failed := #[]
    for f in (F.frames.getD s #[]).reverse do
      match ← applyFrame f cur cache? with
      | .ok r =>
        next? := some r
        break
      | .error (some p) => if stuck?.isSome then failed := failed.push (f.name, p)
      | .error none => pure ()
    if let some (rhs, h) := next? then
      proof? ← WP.Exec.mkEqTransOpt proof? h
      cur := rhs
      continue
    if let some (rhs, h) ← stepWrapperRegs? s i then
      proof? ← WP.Exec.mkEqTransOpt proof? (← mkExpectedTypeHint h (← mkEq cur rhs))
      cur := rhs
      continue
    if let .fvar fv := s.getAppFn then
      if let some val ← fv.getValue? then
        cur := mkApp3 (mkConst ``Data.regs) r (mkAppN val s.getAppArgs).headBeta i
        changed := true
        continue
    if let some stuck := stuck? then
      stuck.modify fun st => if st.any (·.1 == cur) then st else st.push (cur, failed)
    break
  let out : Option (Expr × Option Expr) :=
    if proof?.isNone && !changed then none else some (cur, proof?)
  if let some ref := cache? then
    if stuck?.isNone && !e.hasMVar then
      let c ← ref.get
      let lctx ← getLCtx
      let okStore : Bool := match out with
        | none => lctx.numIndices == c.baseLCtx.numIndices && fvarsIn c.baseLCtx e
        | some (cur', pf?) => !cur'.hasExprMVar && pf?.all (!·.hasExprMVar) &&
            fvarsIn c.baseLCtx e && fvarsIn c.baseLCtx cur' && pf?.all (fvarsIn c.baseLCtx)
      if okStore then ref.modify fun c => { c with resolved := c.resolved.insert e out }
  return out

private def frameStep (F : Facts) (hasFinFn : Bool) (stuck? : Option (IO.Ref Stuck))
    (cache? : Option (IO.Ref EvalCache)) (e : Expr) : SimpM Simp.Step := do
  let isReg := (read? e).isSome
  let isFinFn ← if isReg || !hasFinFn then pure false else pure (← finFnRead? e).isSome
  unless isReg || isFinFn do return .continue
  let mut cur := e
  let mut proof? : Option Expr := none
  let mut changed := false
  let mut visited : Std.HashSet Expr := {}
  repeat
    if let some (next, p?) ← followRead F stuck? cache? cur then
      if let some p := p? then proof? ← WP.Exec.mkEqTransOpt proof? p
      cur := next
      changed := true
    if let some (_, s', _) := read? cur then
      if (s'.isAppOf ``Data.set || s'.isAppOf ``Data.write) && !visited.contains s' then
        visited := visited.insert s'
        if let .visit stepRes ← WP.Exec.reduceRegsStep cur then
          proof? ← WP.Exec.mkEqTransOpt proof? (← stepRes.getProof)
          cur := stepRes.expr
          changed := true
          continue
    break
  unless changed do return .continue
  let res : Simp.Result := { expr := cur, proof? }
  return if (read? cur).isSome || (cur.find? (read? · |>.isSome)).isNone then .done res
    else .visit res

private def mkFrameSimpCtx : MetaM Simp.Context := do
  Simp.mkContext (config := { maxSteps := 20000 }) (congrTheorems := ← getSimpCongrTheorems)

private def frameSimpWithCtx (F : Facts) (ctx : Simp.Context) (stuck : IO.Ref Stuck)
    (cache? : Option (IO.Ref EvalCache)) (e : Expr) : MetaM Simp.Result := do
  let hasFinFn ← hasFinFnValues F
  return (← Simp.main e ctx (methods := { pre := frameStep F hasFinFn (some stuck) cache? })).1

/-- Rewrite the reads of registers in `e` along the frames. -/
def frameSimp (F : Facts) (stuck : IO.Ref Stuck) (e : Expr) : MetaM Simp.Result := do
  frameSimpWithCtx F (← mkFrameSimpCtx) stuck none e

/-- Split the goal into the components of conjunctions and `Prop`-valued structures. -/
partial def components (g : MVarId) : MetaM (Array MVarId) := g.withContext do
  let .const c _ := (← whnfR (← instantiateMVars (← g.getType))).getAppFn | return #[g]
  unless c == ``And || WP.Exec.isPropStruct (← getEnv) c do return #[g]
  let some gs ← observing? g.constructor | return #[g]
  return (← gs.toArray.mapM components).flatten

private def isSimpleRead (e : Expr) : Bool :=
  match read? e with
  | some (_, s, i) =>
    (s.find? (read? · |>.isSome)).isNone && (i.find? (read? · |>.isSome)).isNone
  | none => false

private def fastSideStop (e : Expr) : Bool :=
  match read? e with
  | some (_, s', _) =>
    s'.isAppOf ``Data.set || s'.isAppOf ``Data.write || s'.isAppOf ``Data.mk || !isSimpleRead e
  | none => (e.find? (read? · |>.isSome)).isSome

private def closeGoalLazy (F : Facts) (ctxRef : IO.Ref (Option Simp.Context))
    (stuck : IO.Ref Stuck) (cache? : Option (IO.Ref EvalCache)) (g : MVarId) :
    MetaM (Option Expr) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  if let some (_, lhs, rhs) := tgt.cleanupAnnotations.eq? then
    let (lhsS, rhsS) := (isSimpleRead lhs, isSimpleRead rhs)
    if (lhsS || rhsS) && (lhsS || (lhs.find? (read? · |>.isSome)).isNone) &&
        (rhsS || (rhs.find? (read? · |>.isSome)).isNone) then
      unless ← hasFinFnValues F do
        let followSide sim e := do
          if sim then pure ((← followRead F none cache? e).getD (e, none)) else pure (e, none)
        let ((lhs', pL?), (rhs', pR?)) := (← followSide lhsS lhs, ← followSide rhsS rhs)
        if !fastSideStop lhs' && !fastSideStop rhs' then
          if ← isDefEq lhs' rhs' then
            g.assign (← WP.Exec.combineEqProofs lhs' pL? pR?)
            return none
          let tgt' ← mkEq lhs' rhs'
          if !tgt'.hasExprMVar then
            if let some h ← WP.Exec.assumption? tgt' then
              g.assign (← WP.Exec.combineEqProofs lhs' pL? pR? (some h))
              return none
  let ctx ← match ← ctxRef.get with
    | some ctx => pure ctx
    | none =>
      let c ← mkFrameSimpCtx
      ctxRef.set (some c)
      pure c
  let g' ← applySimpResultToTarget g tgt (← frameSimpWithCtx F ctx stuck cache? tgt)
  let tgt' ← instantiateMVars (← g'.getType)
  if let some (_, a, b) := tgt'.cleanupAnnotations.eq? then
    if ← isDefEq a b then
      g'.assign (← mkEqRefl a)
      return none
  if !tgt'.hasExprMVar then
    if let some h ← WP.Exec.assumption? tgt' then
      g'.assign h
      return none
  return some tgt'

/-- Prove the equation `g` along the frames `F`, or return what is left of it. -/
def closeGoal (F : Facts) (stuck : IO.Ref Stuck) (g : MVarId) : MetaM (Option Expr) :=
  g.withContext do closeGoalLazy F (← IO.mkRef none) stuck none g

/-- Attempt to close `g` with `regs_frame` (including `intros` and structure splitting).
Restores the state and returns `false` on failure. -/
def tryProve (g : MVarId) (facts? : Option Facts := none) : MetaM Bool := do
  return (← WP.Exec.tryMeta? (do
    let (_, g') ← g.intros
    g'.withContext do
      let facts ← match facts? with | some F => pure F | none => scanRegs
      let (ctxRef, cache, stuck) := (← IO.mkRef none, ← mkEvalCache, ← IO.mkRef #[])
      for g'' in ← components g' do
        if (← closeGoalLazy facts ctxRef stuck (some cache) g'').isSome then failure)).isSome

private def autoReadPre (F : Facts) (cache? : Option (IO.Ref EvalCache)) (e : Expr) :
    SimpM Simp.Step := do
  if let some (_, s, _) := read? e then
    if s.isAppOf ``Data.set || s.isAppOf ``Data.write then return .continue
    match ← frameStep F false none cache? e with
    | .done res | .visit res => return .visit res
    | .continue _ => return .continue
  if let some (r, s, a) := memRead? e then
    if let some (v, h) := F.memValues[(s, a)]? then
      return .visit { expr := v, proof? := some (← mkExpectedTypeHint h (← mkEq e v)) }
    if let some (sPrev, h) := F.memEqs[s]? then
      let rhs := mkApp3 (mkConst ``Data.mem) r sPrev a
      let pf ← mkExpectedTypeHint (← mkCongrFun h a) (← mkEq e rhs)
      return .visit { expr := rhs, proof? := some pf }
  return .continue

private def autoReadSimpWithCtx (F : Facts) (ctx : Simp.Context)
    (cache? : Option (IO.Ref EvalCache)) (e : Expr) : MetaM Simp.Result := do
  unless (e.find? fun t => (read? t).isSome || (memRead? t).isSome).isSome do return { expr := e }
  return (← Simp.main e ctx (methods := { pre := autoReadPre F cache? })).1

/-- Rewrite the leaf register and memory reads in `e` using `F` (register equations, frames,
`Exec`/`ExecWithin.regs_eq`, `Data.extend`/`Data.comap`/`Data.havoc`, `s'.mem = s.mem`, and
`s.mem a = v`). -/
def autoReadSimp (F : Facts) (e : Expr) : MetaM Simp.Result := do
  autoReadSimpWithCtx F (← mkFrameSimpCtx) none e

private def mkAutoReadSimp : MetaM (Expr → MetaM Simp.Result) := do
  return autoReadSimpWithCtx (← scan) (← mkFrameSimpCtx) (some (← mkEvalCache))

/-- Elaborator for `wram_exec *`. -/
def elabWramExecStar (cfg : TSyntax ``Lean.Parser.Tactic.optConfig)
    (d? : Option (TSyntax ``Lean.Parser.Tactic.discharger)) (args : Array Syntax) :
    TacticM Unit := withMainContext do
  WP.Exec.runWramExec cfg d? args "wram_exec*" (some (← mkAutoReadSimp))

/-- Elaborator for `wram_simp *`. -/
def elabWramSimpStar (d? : Option (TSyntax ``Lean.Parser.Tactic.discharger))
    (args : Array Syntax) : TacticM Unit := withMainContext do
  let extra ← mkAutoReadSimp
  WP.Exec.withSimpContext
    (← liftMacroM <| WP.Exec.dischOf d? (wram.exec.autoWramOmega.get (← getOptions))) args
    fun ctx simprocs disch => do
      let g ← getMainGoal
      let tgt ← instantiateMVars (← g.getType)
      let res ← WP.Exec.simpWithExtra ctx simprocs disch (some extra) tgt
      let g' ← applySimpResultToTarget g tgt res
      if (← instantiateMVars (← g'.getType)).isTrue then
        g'.assign (mkConst ``True.intro)
        replaceMainGoal []
      else replaceMainGoal [g']

/-- Elaborator for `regs_frame`. -/
def elabRegsFrame : TacticM Unit := withMainContext do
  let (_, g) ← (← getMainGoal).intros
  g.withContext do
    let facts ← scanRegs
    let (ctxRef, cache, stuck) := (← IO.mkRef none, ← mkEvalCache, ← IO.mkRef #[])
    let mut failures : Array (Expr × Expr) := #[]
    for g in ← components g do
      let tgt ← g.getType
      if let some left ← closeGoalLazy facts ctxRef stuck (some cache) g then
        failures := failures.push (tgt, left)
    unless failures.isEmpty do
      let mut msg := m!"regs_frame: could not prove"
      for (tgt, left) in failures do
        msg := msg ++ indentExpr tgt
        unless left == tgt do msg := msg ++ m!"\nFollowing the frames leaves{indentExpr left}"
        for (e, failed) in ← stuck.get do
          unless (left.find? (· == e)).isSome do continue
          if failed.isEmpty then
            msg := msg ++ m!"\nNo hypothesis gives `{e}` or a frame of its state."
          for (f, p) in failed do
            msg := msg ++ m!"\n`{f}` does not give `{e}`: it needs{indentExpr p}"
      throwError msg
    replaceMainGoal []

end Cslib.WordRAM.RegsFrame

end
