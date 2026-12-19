/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo.UntilBad
public import CslibFrontier.Tactic.GameHop.Common

/-!
# Tactic for identical-until-bad cryptographic game hops

Two cryptographic games that run the same `ProbOracleComp` program against stateful oracle handlers
agreeing until a bad state (or couple a shared first-stage distribution outside a bad event) have
distinguishing advantage or closeness bounded by the probability of the bad event
([BonehShoup2023], Theorem 4.7).

## Main definitions

* `until_bad`: discharge or reduce identical-until-bad game hops on `Game.advantage`,
  `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, and `CloseTo` goals.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7.
-/

public section

namespace Cslib.Tactic.GameHop.UntilBad

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability
open Cslib.Tactic.BindChain Cslib.Tactic.GameHop.Common

private structure StatefulRun where
  stateTy : Expr
  handler : Expr
  program : Expr
  init : Expr

private meta def matchStatefulRun? (e : Expr) : MetaM (Option StatefulRun) := do
  let e ← stripSpineLetsM e
  if e.isAppOfArity ``ProbOracleComp.runWith 7 then
    let a := e.getAppArgs
    return some { stateTy := a[2]!, handler := a[4]!, program := a[5]!, init := a[6]! }
  return none

private meta def matchMeasureEvent? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e0 := e.cleanupAnnotations
  let mass :=
    if e0.isAppOfArity ``ENNReal.toReal 1 then e0.getAppArgs[0]!.cleanupAnnotations else e0
  if mass.isAppOfArity ``DFunLike.coe 6 then
    let a := mass.getAppArgs; let om := a[4]!.cleanupAnnotations
    if om.isAppOfArity ``PMF.toOuterMeasure 2 then return some (om.getAppArgs[1]!, a[5]!)
  return none

private meta def extractStatePred? (σ setExpr : Expr) : MetaM (Option Expr) := do
  let s0 := (← whnfR setExpr).cleanupAnnotations
  let s := if s0.isAppOfArity ``Set.ofPred 2 then s0.getAppArgs[1]!.cleanupAnnotations else s0
  let .lam xName xTy body _ := s | return none
  let xTyW ← whnfR xTy
  if !xTyW.isAppOfArity ``Prod 2 then return none
  unless ← defEqInst xTyW.getAppArgs[1]! σ do return none
  withLocalDeclD xName xTy fun x => do
    let b := body.instantiate1 x; let sndApp ← mkAppM ``Prod.snd #[x]
    withLocalDeclD `s σ fun sVar => do
      let r1 := (← Meta.kabstract b (mkProj ``Prod 1 x)).instantiate1 sVar
      let replaced := (← Meta.kabstract r1 sndApp).instantiate1 sVar
      if replaced.containsFVar x.fvarId! then return none
      return some (← mkLambdaFVars #[sVar] replaced)

private meta def matchIdenticalUntilBadProof? (h₁ h₂ uExpr uTy : Expr) :
    MetaM (Option (Expr × Bool × Expr)) := do
  let tryPair (f1 f2 bad : Expr) (lift : Bool) : MetaM (Option (Expr × Bool × Expr)) := do
    for (a1, a2, fl) in [(h₁, h₂, false), (h₂, h₁, true)] do
      let saved ← saveState
      if (← withReducibleAndInstances (isDefEq f1 a1)) &&
          (← withReducibleAndInstances (isDefEq f2 a2)) then
        let pf0 ← if lift then mkAppM ``OracleComp.IdenticalUntilBad.probOracleComp #[uExpr]
          else pure uExpr
        let pf ← instantiateMVars pf0; let b ← instantiateMVars bad
        if !pf.hasExprMVar && !b.hasExprMVar then return some (b, fl, pf)
      saved.restore
    return none
  -- Check `ProbOracleComp.IdenticalUntilBad` BEFORE `whnfR` (it is a reducible `abbrev`).
  let raw := uTy.cleanupAnnotations
  if raw.isAppOfArity ``ProbOracleComp.IdenticalUntilBad 6 then
    let a := raw.getAppArgs
    if let some hit ← tryPair a[3]! a[4]! a[5]! false then return some hit
  let tc := (← whnfR uTy).cleanupAnnotations
  if tc.isAppOfArity ``OracleComp.IdenticalUntilBad 6 then
    let a := tc.getAppArgs; return ← tryPair a[3]! a[4]! a[5]! true
  return none

private meta def liftCloseToGoal (info : ParsedGoal) (hCt : Expr) : MetaM (Expr × Expr) := do
  let bound ← info.bound!
  let rhsB ← match info.mode with
    | .advNNReal => mkAppM ``ENNReal.ofNNReal #[bound] | _ => pure bound
  let hBM ← mkFreshExprSyntheticOpaqueMVar
    (← mkAppM ``LE.le #[(← inferType hCt).getAppArgs[3]!, rhsB]) `hbad
  let hMono ← mkAppM ``CloseTo.mono #[hCt, hBM]
  let prf ← match info.mode with
    | .advNNReal =>
      let hIff ← mkAppOptM ``Game.closeTo_iff_advantage_le
        #[some info.lhs, some info.rhs, some bound]
      mkAppM ``Iff.mp #[hIff, hMono]
    | _ => pure hMono
  return (prf, hBM)

private meta def tryStatefulUntilBad? (goal : MVarId) (info : ParsedGoal)
    (badStx? : Option Syntax) (usingStxs : Array Syntax) :
    TacticM (Option (List MVarId)) := goal.withContext do
  let bound ← info.bound!
  if !info.lhs.isAppOfArity ``PMF.bind 4 || !info.rhs.isAppOfArity ``PMF.bind 4 then return none
  let lA := info.lhs.getAppArgs; let rA := info.rhs.getAppArgs
  unless ← defEqInst lA[3]! rA[3]! do return none
  let (some rL, some rR) := (← matchStatefulRun? lA[2]!, ← matchStatefulRun? rA[2]!) | return none
  unless (← defEqInst rL.program rR.program) && (← defEqInst rL.init rR.init) do return none
  let (h₁, h₂, prog, init, σ, next) :=
    (rL.handler, rR.handler, rL.program, rL.init, rL.stateTy, lA[3]!)
  let explicitBad? ← match badStx? with
    | some stx => tryElabExpected? stx (← mkArrow σ (mkSort .zero))
    | none => pure none
  if badStx?.isSome && explicitBad?.isNone then return none
  let mut iubProof? : Option (Expr × Bool × Expr × Nat) := none
  for idx in [0:usingStxs.size] do
    if iubProof?.isSome then break
    let hit? ← runCleanProbe?
      (fun (b, _, pf) => pure (!pf.hasSorry && !pf.hasExprMVar && !b.hasExprMVar)) do
        let uE ← instantiateMVars (← Term.elabTerm usingStxs[idx]! none)
        Term.synthesizeSyntheticMVarsNoPostponing
        let uE ← instantiateMVars uE; let uTy ← instantiateMVars (← inferType uE)
        let some hit ← matchIdenticalUntilBadProof? h₁ h₂ uE uTy | failure
        return hit
    if let some (b, fl, pf) := hit? then iubProof? := some (b, fl, pf, idx)
  let boundBad? : Option (Expr × Bool) ← do
    let some (μB, setB) ← matchMeasureEvent? bound | pure none
    let some badPred ← extractStatePred? σ setB | pure none
    let some rB ← matchStatefulRun? μB | pure none
    if ← defEqInst rB.handler h₂ then pure (some (badPred, true))
    else if ← defEqInst rB.handler h₁ then pure (some (badPred, false))
    else pure none
  let some badPred := explicitBad?.orElse (fun _ => iubProof?.map (·.1))
      |>.orElse (fun _ => boundBad?.map (·.1))
    | throwError "until_bad: could not infer the bad-state predicate `bad : {σ} → Prop`; \
        supply it via `until_bad bad` or pass an `IdenticalUntilBad` proof via `until_bad using h`"
  let wantFlip := match boundBad?, iubProof?, explicitBad? with
    | some (_, bFl), _, _ => bFl
    | none, some (_, fl, _, _), none => fl
    | none, some (bU, fl, _, _), some bE => fl && (bE == bU)
    | none, none, _ => false
  let (iubPrf?, usedIdx?) ← match iubProof? with
    | some (bU, fl, pf, idx) =>
      if ← defEqInst badPred bU then
        let aligned ← if wantFlip == fl then pure pf
          else mkAppM ``ProbOracleComp.IdenticalUntilBad.symm #[pf]
        pure (some aligned, some idx)
      else pure (none, none)
    | none => pure (none, none)
  let saved ← saveState
  let (curGoal, curInfo) ← if wantFlip then flipGoal goal info else pure (goal, info)
  let (fFirst, fSecond) := if wantFlip then (h₂, h₁) else (h₁, h₂)
  curGoal.withContext do
    let mut openGoals : List MVarId := []
    let iubTerm ← match iubPrf? with
      | some pf => pure pf
      | none =>
        let m ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``OracleComp.IdenticalUntilBad #[fFirst, fSecond, badPred]) `until_bad
        openGoals := [m.mvarId!]
        mkAppM ``OracleComp.IdenticalUntilBad.probOracleComp #[m]
    let (fullPrf, hBM) ← match curInfo.mode with
      | .advReal => do
        let hAdv ← mkAppM ``ProbOracleComp.IdenticalUntilBad.advantage_le
          #[iubTerm, prog, init, next]
        let hBM ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``LE.le #[(← inferType hAdv).getAppArgs[3]!, ← curInfo.bound!]) `hbad
        pure (← mkAppM ``le_trans #[hAdv, hBM], hBM)
      | .advNNReal | .closeTo _ => do
        let hCt ← mkAppM ``ProbOracleComp.IdenticalUntilBad.closeTo_bind
          #[iubTerm, prog, init, next]
        liftCloseToGoal curInfo hCt
      | .eqPMF _ => saved.restore; return none
    unless ← isDefEq (← inferType fullPrf) (← curGoal.getType) do saved.restore; return none
    curGoal.assign fullPrf
    let mut remUsing : Array Syntax := #[]
    for idx in [0:usingStxs.size] do
      if usedIdx? != some idx then remUsing := remUsing.push usingStxs[idx]!
    if !(← tryAutoCloseBound hBM.mvarId!) then
      openGoals := openGoals ++
        [← hBM.mvarId!.replaceTargetDefEq (← instantiateMVars (← hBM.mvarId!.getType))]
    return some (← dischargeWithUsing openGoals remUsing)

private meta def tryMixtureUntilBad? (goal : MVarId) (info : ParsedGoal)
    (badStx? : Option Syntax) (usingStxs : Array Syntax) :
    TacticM (Option (List MVarId)) := goal.withContext do
  let some badStx := badStx? | return none
  if !(info.mode matches .advNNReal | .closeTo _) then return none
  if !info.lhs.isAppOfArity ``PMF.bind 4 || !info.rhs.isAppOfArity ``PMF.bind 4 then return none
  let lA := info.lhs.getAppArgs; let rA := info.rhs.getAppArgs
  let (α, μL, f, g) := (lA[0]!, lA[2]!, lA[3]!, rA[3]!)
  unless ← defEqInst μL rA[2]! do return none
  let some badSet ← tryElabExpected? badStx (← mkAppM ``Set #[α]) | return none
  let saved ← saveState
  let agreeTy ← withLocalDeclD `a α fun a => do
    withLocalDeclD `ha (← mkAppM ``Membership.mem #[← mkAppM ``PMF.support #[μL], a]) fun ha => do
      withLocalDeclD `hgood (← mkAppM ``Not #[← mkAppM ``Membership.mem #[badSet, a]]) fun hg => do
        mkForallFVars #[a, ha, hg] (← mkEq (f.beta #[a]) (g.beta #[a]))
  let agreeM ← mkFreshExprSyntheticOpaqueMVar agreeTy `hagree
  let hCt ← mkAppM ``Cslib.Interactive.CloseTo.bind_of_eq_on #[μL, f, g, badSet, agreeM]
  let (fullPrf, hBM) ← liftCloseToGoal info hCt
  unless ← isDefEq (← inferType fullPrf) (← goal.getType) do saved.restore; return none
  goal.assign fullPrf
  let mut openGoals : List MVarId := [agreeM.mvarId!]
  if !(← tryAutoCloseBound hBM.mvarId!) then
    openGoals := openGoals ++
      [← hBM.mvarId!.replaceTargetDefEq (← instantiateMVars (← hBM.mvarId!.getType))]
  return some (← dischargeWithUsing openGoals usingStxs)

/-- Reduce or discharge an identical-until-bad cryptographic game hop on a `Game.advantage`,
`(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, or `CloseTo` goal
([BonehShoup2023], Theorem 4.7). -/
syntax (name := untilBad) "until_bad" (ppSpace colGt term)? : tactic

@[tactic_alt untilBad]
syntax (name := untilBadUsing) "until_bad" (ppSpace colGt term)?
  " using " gameHopUsingArg : tactic

private meta def runUntilBad (badStx? : Option Syntax)
    (usingStx? : Option (TSyntax ``gameHopUsingArg)) : TacticM Unit := withMainContext do
  let origGoals ← getUnsolvedGoals; let mainGoal ← getMainGoal
  let usingStxs ← extractUsingArray usingStx?
  let saved ← saveState
  let (curGoal0, curInfo0) ← prepareGoal "until_bad" mainGoal
  let tryOnce (g : MVarId) (i : ParsedGoal) := do
    if let some r ← tryStatefulUntilBad? g i badStx? usingStxs then return some r
    tryMixtureUntilBad? g i badStx? usingStxs
  let matched? ← do
    if let some r ← tryOnce curGoal0 curInfo0 then pure (some r)
    else
      let (gN, iN) ← normalizeGoalHeads curGoal0 curInfo0
      if gN != curGoal0 then tryOnce gN iN else pure none
  match matched? with
  | some newGoals => setGoals (newGoals ++ origGoals.drop 1)
  | none =>
    saved.restore
    throwError "until_bad: could not align an identical-until-bad hop in goal\
      {indentExpr (← instantiateMVars (← mainGoal.getType))}\n\
      Expected stateful `ProbOracleComp.runWith` runs or a `PMF.bind` mixture with a bad event \
      `bad`."

elab_rules : tactic
  | `(tactic| until_bad $[$badStx?]?) => runUntilBad (badStx?.map (·.raw)) none
  | `(tactic| until_bad $[$badStx?]? using $uStx) =>
    runUntilBad (badStx?.map (·.raw)) (some uStx)

end Cslib.Tactic.GameHop.UntilBad

end
