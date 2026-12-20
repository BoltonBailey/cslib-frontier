/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Premise discharge engine for `wram_call`

Automatically discharges routine-contract premises via direct hypotheses/hints, memory-map
transport (`rewriteMemTarget`), `regs_frame`, lazy `wram_simps`, `fits`, tiered FVar-focused
`Omega.omega`, and silent `wram_omega`. Loaded via `public meta import` to keep metaprogramming
internals out of non-meta kernel interfaces.

## Main definitions

* `Cslib.WordRAM.WramCall.dischargePremises`: two-phase metavariable premise discharger used by
  `wram_call` and `CanonicalCall`.
-/

public meta section

namespace Cslib.WordRAM.WramCall

open Lean Meta Elab Tactic

private def memWrapperHeads : Array Name :=
  #[``Data.set, ``Data.comap, ``Data.extend, `Cslib.WordRAM.Data.havoc, ``Data.mk]

private def rewriteMemTarget (F : RegsFrame.Facts) (g : MVarId) : MetaM MVarId :=
    g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  unless (tgt.find? (·.isAppOf ``Data.mem)).isSome do return g
  if F.memEqs.isEmpty then
    unless (tgt.find? fun e => e.getAppFn.constName?.any memWrapperHeads.contains).isSome do
      return g
  let hasHavocMem := (← getEnv).contains `Cslib.WordRAM.Data.havoc_mem
  let step : Simp.Simproc := fun e => do
    let ec := e.cleanupAnnotations
    unless ec.isAppOfArity ``Data.mem 2 do return .continue
    let d := (ec.getArg! 1).cleanupAnnotations
    let a := d.getAppArgs
    let visit (expr pf : Expr) : SimpM Simp.Step := return .visit { expr, proof? := some pf }
    match d.getAppFn.constName?, a.size with
    | some ``Data.set, 4 =>
      return ← visit (mkApp2 (mkConst ``Data.mem) a[0]! a[1]!) (mkAppN (mkConst ``Data.set_mem) a)
    | some ``Data.comap, 4 =>
      return ← visit (mkApp2 (mkConst ``Data.mem) a[1]! a[3]!) (mkAppN (mkConst ``Data.comap_mem) a)
    | some ``Data.extend, 5 =>
      return ← visit (mkApp2 (mkConst ``Data.mem) a[0]! a[3]!)
        (mkAppN (mkConst ``Data.extend_mem) a)
    | some `Cslib.WordRAM.Data.havoc, 6 =>
      if hasHavocMem then return ← visit a[5]! (mkAppN (mkConst `Cslib.WordRAM.Data.havoc_mem) a)
    | _, _ => pure ()
    if let some (_, h) := F.memEqs[d]? then
      if let some (_, _, rhs) := (← instantiateMVars (← inferType h)).cleanupAnnotations.eq? then
        return ← visit rhs h
    return .continue
  let ctx ← Simp.mkContext (config := { maxSteps := 4000 })
    (congrTheorems := ← getSimpCongrTheorems)
  let (res, stats) ← Simp.main tgt ctx (methods := { pre := step })
  Simp.reportDiag stats.diag
  applySimpResultToTarget g tgt res

private def isRigidHead (env : Environment) (c : Name) : MetaM Bool := do
  match env.find? c with
  | some (.inductInfo _) => return true
  | some (.defnInfo _) =>
    if env.isProjectionFn c || isMatcherCore env c || isAuxRecursor env c then return false
    return !(← isReducible c)
  | _ => return false

private def incompatibleRigidHeads (tgtC hBodyC : Expr) : MetaM Bool := do
  let (some c1, some c2) := (tgtC.getAppFn.constName?, hBodyC.getAppFn.constName?) | return false
  if c1 == c2 then return false
  let env ← getEnv
  let isInd (c : Name) := match env.find? c with | some (.inductInfo _) => true | _ => false
  return isInd c1 && isInd c2

private def closeByAssumeOrHint (hints : Array (Expr × Expr)) (g : MVarId) : MetaM Bool :=
    g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let tgtC := tgt.cleanupAnnotations
  if tgtC.isTrue then
    g.assign (mkConst ``True.intro)
    return true
  for (h, hty) in hints do
    if (← instantiateMVars hty).cleanupAnnotations == tgtC then
      g.assign (← mkExpectedTypeHint h tgt)
      return true
  if let some h ← WP.Exec.assumption? tgt then
    g.assign h
    return true
  for (h, hty) in hints do
    let hBodyC := (← instantiateMVars hty).getForallBody.cleanupAnnotations
    if ← incompatibleRigidHeads tgtC hBodyC then continue
    if (← WP.Exec.tryMeta? (do unless (← g.apply h).isEmpty do failure)).isSome then return true
  let env ← getEnv
  let tgtHead? := tgtC.getAppFn.constName?
  let tgtRigid ← match tgtHead? with | some c => isRigidHead env c | none => pure false
  let hit? ← WP.Exec.findHypRev? fun d dty => do
    if dty.isForall then return none
    if tgtRigid then
      if let some dc := dty.getAppFn.constName? then
        if some dc != tgtHead? then
          if ← isRigidHead env dc then return none
    let s ← saveState
    if ← withReducible (isDefEq dty tgt) then
      g.assign d.toExpr
      return some ()
    s.restore
    return none
  return hit?.isSome

private def mkLazyCallSimp (F : RegsFrame.Facts) (hintStx : Array Syntax) :
    TacticM (Expr → TacticM Simp.Result) := do
  let buildCtx : TacticM (Simp.Context × Simp.SimprocsArray × Simp.DischargeWrapper) := do
    let autoWram := wram.exec.autoWramOmega.get (← getOptions)
    let disch ← liftMacroM <| WP.Exec.dischOf none autoWram
    let args : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
      ``Lean.Parser.Tactic.simpLemma] "," := ⟨(Syntax.mkSep hintStx (mkAtom ",")).getArgs⟩
    let stx ← `(tactic| simp (disch := $disch) only [wram_simps, ↓reduceIte, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, Nat.reduceGT,
      Nat.reduceLeDiff, Nat.reduceEqDiff, Cslib.WordRAM.Data.comap_regs,
      Cslib.WordRAM.Data.comap_mem, Matrix.cons_val, Nat.zero_mul, Nat.mul_zero, Nat.one_mul,
      Nat.mul_one, Nat.pow_zero, Nat.shiftLeft_zero, $args,*])
    let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext stx (eraseLocal := false)
    return (ctx, simprocs, dischargeWrapper)
  let cacheRef ← IO.mkRef (← if hintStx.isEmpty then pure none else some <$> buildCtx)
  return fun e => do
    let (ctx, simprocs, dischargeWrapper) ← match ← cacheRef.get with
      | some triple => pure triple
      | none =>
        let triple ← withoutRecover buildCtx
        cacheRef.set (some triple)
        pure triple
    dischargeWrapper.with fun tac? =>
      WP.Exec.simpWithExtra ctx simprocs (WP.Exec.discharge (tac?.getD fun _ => pure none))
        (some (RegsFrame.autoReadSimp F)) e

private def extraOmegaTypes : Array Name :=
  #[``Bool, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
    ``Int8, ``Int16, ``Int32, ``Int64, ``ISize]

private partial def isOmegaArithProp (allowRegs : Bool) (ty : Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let isArithTy (α : Expr) : Bool :=
    let αC := α.cleanupAnnotations
    Cslib.Tactic.WramOmega.isNumberType αC ||
      αC.constName?.any extraOmegaTypes.contains || αC.isAppOfArity ``BitVec 1
  if let .forallE _ dom body _ := ty then
    !body.hasLooseBVars && isOmegaArithProp allowRegs dom && isOmegaArithProp allowRegs body
  else match ty.getAppFn.constName?, ty.getAppNumArgs with
  | some ``Eq, 3 =>
    isArithTy (ty.getArg! 0) &&
      (allowRegs || (!(ty.getArg! 1).cleanupAnnotations.isAppOf ``Data.regs &&
        !(ty.getArg! 2).cleanupAnnotations.isAppOf ``Data.regs))
  | some ``Ne, 3 | some ``LE.le, 4 | some ``LT.lt, 4 | some ``GE.ge, 4 | some ``GT.gt, 4 =>
    isArithTy (ty.getArg! 0)
  | some ``Dvd.dvd, 4 =>
    let αC := (ty.getArg! 0).cleanupAnnotations
    αC.isConstOf ``Nat || αC.isConstOf ``Int
  | some ``Not, 1 => isOmegaArithProp allowRegs ty.appArg!
  | some ``And, 2 | some ``Or, 2 | some ``Iff, 2 =>
    isOmegaArithProp allowRegs (ty.getArg! 0) || isOmegaArithProp allowRegs (ty.getArg! 1)
  | some ``False, 0 => true
  | _, _ => false

private partial def collectFVarsExpand (lctx : LocalContext) (e : Expr)
    (acc : FVarIdSet := {}) (depth : ℕ := 2) : FVarIdSet :=
  (Lean.collectFVars {} e).fvarSet.foldl (init := acc) fun acc fv =>
    if acc.contains fv then acc
    else
      let acc := acc.insert fv
      if depth == 0 then acc
      else match lctx.find? fv with
        | some (.ldecl (value := v) ..) => collectFVarsExpand lctx v acc (depth - 1)
        | _ => acc

private def filterOmegaTiers (origTy : Expr) (lctxBefore : LocalContext) :
    MetaM (Array Expr × Array Expr × Array Expr) := do
  let lctx ← getLCtx
  let allowRegs := (origTy.find? (·.isConstOf ``Data.regs)).isSome
  let fvarsOf (e : Expr) : FVarIdSet := (Lean.collectFVars {} e).fvarSet
  let union (acc s : FVarIdSet) : FVarIdSet := s.foldl (init := acc) (·.insert ·)
  let mut seedFVars := collectFVarsExpand lctx origTy {}
  let mut always : Array Expr := #[]
  let mut cands : Array (Expr × FVarIdSet × FVarIdSet × Bool) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    if !lctxBefore.contains d.fvarId then
      if ← isProp d.type then
        always := always.push d.toExpr
        seedFVars := collectFVarsExpand lctx d.type seedFVars
      else seedFVars := seedFVars.insert d.fvarId
      continue
    let ty := d.type.cleanupAnnotations
    if ty.isForall && ty.bindingBody!.hasLooseBVars then continue
    let tyEff ←
      if isOmegaArithProp true ty then pure ty
      else if let some n := ty.getAppFn.constName? then
        if ← isReducible n then pure (← whnfR ty).cleanupAnnotations else continue
      else continue
    unless isOmegaArithProp true tyEff do continue
    let fvs := fvarsOf tyEff
    if allowRegs || isOmegaArithProp allowRegs tyEff then
      cands := cands.push (d.toExpr, fvs, fvs, false)
    else
      let trig := match tyEff.eq? with
        | some (_, l, r) =>
          let (lC, rC) := (l.cleanupAnnotations, r.cleanupAnnotations)
          match lC.isAppOf ``Data.regs, rC.isAppOf ``Data.regs with
          | true, false => fvarsOf rC
          | false, true => fvarsOf lC
          | _, _ => fvs
        | none => fvs
      cands := cands.push (d.toExpr, fvs, trig, true)
  let mut freq : Std.HashMap FVarId Nat := {}
  for (_, fvs, _, isReg) in cands do
    if !isReg then
      for fv in fvs do
        if seedFVars.contains fv then freq := freq.insert fv ((freq.getD fv 0) + 1)
  let mut focused := always
  let mut used := Array.replicate cands.size false
  let mut active := seedFVars
  for i in [:cands.size] do
    let (h, fvs, _, isReg) := cands[i]!
    if !isReg && (fvs.isEmpty || fvs.all seedFVars.contains ||
        fvs.any fun fv => seedFVars.contains fv && (freq.getD fv 99) ≤ 4) then
      focused := focused.push h
      used := used.set! i true
      active := union active fvs
  let mut connected := focused
  for _ in [:2] do
    let mut added := false
    for i in [:cands.size] do
      let (h, fvs, trig, _) := cands[i]!
      if !used[i]! && trig.any active.contains then
        used := used.set! i true
        connected := connected.push h
        active := union active fvs
        added := true
    unless added do break
  let mut allArith := connected
  for i in [:cands.size] do
    unless used[i]! do allArith := allArith.push cands[i]!.1
  return (focused, connected, allArith)

private def tryMetaOmega (g : MVarId) : MetaM Bool := do
  return (← WP.Exec.tryMeta? (do
    let (_, g') ← g.intros
    let origTy ← g'.withContext <| instantiateMVars (← g'.getType)
    let lctxBefore ← g'.withContext getLCtx
    let some gContra ← g'.falseOrByContra | return
    gContra.withContext do
      let type ← gContra.getType
      let (focused, connected, allArith) ← filterOmegaTiers origTy lctxBefore
      let tiers := #[connected, allArith, ← getLocalHyps].foldl (init := #[focused]) fun acc t =>
        if t.size > acc.back!.size then acc.push t else acc
      for facts in tiers do
        if let some pf ← WP.Exec.tryMeta? (do
            let proof ← mkFreshExprSyntheticOpaqueMVar type
            Omega.omega facts.toList proof.mvarId!
            instantiateMVars proof) then
          gContra.assign (← mkAuxTheorem type pf (zetaDelta := true))
          return
      failure)).isSome

private def tryDischargeRegOrMem (F : RegsFrame.Facts) (hints : Array (Expr × Expr))
    (hintStx : Array Syntax) (runSimp : Expr → TacticM Simp.Result) (m : MVarId) :
    TacticM Bool := do
  if ← m.isAssigned then return false
  let s ← saveState
  let ok ← m.withContext do
    let tgt ← instantiateMVars (← m.getType)
    unless ← isProp tgt do return false
    let mentionsMem := (tgt.find? (·.isAppOf ``Data.mem)).isSome
    if !tgt.hasExprMVar || mentionsMem then
      let mMem ← if mentionsMem then rewriteMemTarget F m else pure m
      if ← closeByAssumeOrHint hints mMem then return true
      if (← instantiateMVars (← mMem.getType)).and?.isSome then
        if (← WP.Exec.tryMeta? (do
            for sub in ← mMem.constructor do
              unless ← closeByAssumeOrHint hints sub do failure)).isSome then
          return true
      s.restore (restoreInfo := true)
    if let some (_, lhs, rhs) := tgt.cleanupAnnotations.eq? then
      if (lhs.find? fun t => (RegsFrame.read? t).isSome).isSome then
        if ← RegsFrame.tryProve m (some F) then return true
        if !hintStx.isEmpty || (lhs.find? (·.isAppOf ``Data.comap)).isSome ||
            (lhs.find? (·.isAppOf ``Data.set)).isSome then
          if (← WP.Exec.tryTactic? (do
              let rl ← runSimp lhs
              let rr? ← if ← isDefEq rl.expr rhs then pure none
                else if !rhs.hasExprMVar then
                  let rr ← runSimp rhs
                  unless ← isDefEq rl.expr rr.expr do failure
                  pure rr.proof?
                else failure
              let pf ← WP.Exec.combineEqProofs rl.expr rl.proof? rr?
              m.assign (← mkExpectedTypeHint pf tgt))).isSome then
            return true
    if !tgt.hasExprMVar then
      if ← RegsFrame.tryProve m (some F) then return true
    return false
  unless ok do s.restore (restoreInfo := true)
  return ok

private def tryRefl (g : MVarId) : MetaM Bool :=
  g.withContext do return (← WP.Exec.tryMeta? g.refl).isSome

private def tryCloseArith (m : MVarId) (tgt : Expr) : TacticM Bool := do
  if tgt.cleanupAnnotations.isAppOf ``Fits then
    if ← WP.Exec.closesWith (← `(tactic| fits)) m then return true
  if ← m.withContext <| tryMetaOmega m then return true
  m.withContext <| Cslib.Tactic.WramOmega.tryProve m

private def tryQuantifiedMem (F : RegsFrame.Facts) (hints : Array (Expr × Expr)) (m : MVarId) :
    TacticM Bool := do
  return (← WP.Exec.tryTactic? (do
    let m' ← rewriteMemTarget F m
    if ← closeByAssumeOrHint hints m' then return
    let (fvs, body) ← m'.intros
    if fvs.isEmpty then failure
    body.withContext do
      let b' ← rewriteMemTarget F body
      if ← closeByAssumeOrHint hints b' then return
      let bTgtC := (← instantiateMVars (← b'.getType)).cleanupAnnotations
      let hit? ← WP.Exec.findHypRev? fun d dt => do
        unless dt.isForall do return none
        if ← incompatibleRigidHeads bTgtC dt.getForallBody.cleanupAnnotations then return none
        WP.Exec.tryMeta? do
          for r in ← b'.apply d.toExpr do
            let r' ← r.withContext <| instantiateMVars (← r.getType)
            if let some h ← r.withContext <| WP.Exec.assumption? r' then r.assign h
            else unless ← r.withContext <| tryMetaOmega r do failure
      if hit?.isNone then failure)).isSome

private def groundSimpHeads : Array Name :=
  #[``Data.regs, ``Data.mem, ``Data.comap, ``Data.extend, `Cslib.WordRAM.Data.havoc, ``Data.mk,
    ``HPow.hPow, ``HShiftLeft.hShiftLeft, ``HMul.hMul, ``HAdd.hAdd]

private partial def tryDischargeGround (F : RegsFrame.Facts) (hints : Array (Expr × Expr))
    (hintStx : Array Syntax) (runSimp : Expr → TacticM Simp.Result) (alreadyCheckedRegMem : Bool)
    (m : MVarId) : TacticM Bool := do
  if ← m.isAssigned then return false
  let s ← saveState
  let tgt ← m.withContext <| instantiateMVars (← m.getType)
  unless ← m.withContext <| isProp tgt do return false
  if tgt.hasExprMVar then return false
  if ← tryRefl m then return true
  if let some (some h) ← m.withContext <| WP.Exec.decideClosed? tgt then
    m.withContext do m.assign (← mkExpectedTypeHint h tgt)
    return true
  if !alreadyCheckedRegMem then
    if ← tryDischargeRegOrMem F hints hintStx runSimp m then return true
  if ← tryCloseArith m tgt then return true
  if tgt.isForall then
    if ← tryQuantifiedMem F hints m then return true
  if !hintStx.isEmpty ||
      (tgt.find? fun e => e.getAppFn.constName?.any groundSimpHeads.contains).isSome then
    if (← WP.Exec.tryTactic? (do
        let (_, mBody) ← m.intros
        let bTgt ← mBody.withContext do instantiateMVars (← mBody.getType)
        let m' ← mBody.withContext do
          let res ← runSimp bTgt
          applySimpResultToTarget mBody bTgt res
        let tgt' ← m'.withContext do instantiateMVars (← m'.getType)
        if tgt'.cleanupAnnotations.isTrue then
          m'.assign (mkConst ``True.intro)
          return
        if ← tryRefl m' then return
        if ← closeByAssumeOrHint hints m' then return
        if ← tryCloseArith m' tgt' then return
        failure)).isSome then
      return true
  let tgtC := tgt.cleanupAnnotations
  for (h, hty) in hints do
    let hBodyC := (← m.withContext <| instantiateMVars hty).getForallBody.cleanupAnnotations
    if ← m.withContext <| incompatibleRigidHeads tgtC hBodyC then continue
    if (← WP.Exec.tryTactic? (do
        for sg in ← m.apply h do
          unless ← tryDischargeGround F #[] #[] runSimp false sg do failure)).isSome then
      return true
  s.restore (restoreInfo := true)
  return false

/-- Discharge all resolvable `Prop` metavariables in `mvars`:
1. Fixpoint pass binding value metavariables via register equations and direct hypotheses/hints
   (caching failed target expressions so unchanged premises are not re-tested).
2. Single ground pass running arithmetic, `fits`, and `simp` dischargers once per remaining
   ground `Prop` premise. -/
def dischargePremises (mvars : Array MVarId) (hintTerms : Array Term) :
    TacticM (Array MVarId) := do
  if mvars.isEmpty then return #[]
  recordExtraModUse (isMeta := false) `Init.Omega
  let mut unique : Array MVarId := #[]
  let mut seen : Std.HashSet MVarId := {}
  for m in mvars do
    if !seen.contains m then
      seen := seen.insert m
      unique := unique.push m
  let facts ← RegsFrame.scan
  let mut hints : Array (Expr × Expr) := #[]
  let mut hintStx : Array Syntax := #[]
  for t in hintTerms do
    hintStx := hintStx.push (← `(Lean.Parser.Tactic.simpLemma| $t:term)).raw
    if let some pair ← WP.Exec.tryTactic? (do
        let e ← instantiateMVars (← withoutRecover (Tactic.elabTerm t none false))
        return (e, ← instantiateMVars (← inferType e))) then
      hints := hints.push pair
  let runSimp ← mkLazyCallSimp facts hintStx
  let mut lastFailed : Std.HashMap MVarId Expr := {}
  for _ in [:4] do
    let mut progress := false
    for m in unique do
      if ← m.isAssignedOrDelayedAssigned then continue
      let curTgt ← m.withContext <| instantiateMVars (← m.getType)
      if lastFailed[m]? == some curTgt then continue
      if ← tryDischargeRegOrMem facts hints hintStx runSimp m then progress := true
      else lastFailed := lastFailed.insert m curTgt
    unless progress do break
  for m in unique do
    if ← m.isAssignedOrDelayedAssigned then continue
    let curTgt ← m.withContext <| instantiateMVars (← m.getType)
    discard <| tryDischargeGround facts hints hintStx runSimp (lastFailed[m]? == some curTgt) m
  unique.filterM fun m => return !(← m.isAssignedOrDelayedAssigned)

end Cslib.WordRAM.WramCall

end
