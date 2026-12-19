/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
public import CslibFrontier.Tactic.GameHop.Common

/-!
# Tactic for lazy random-oracle commutation and reprogramming hops

Discharges exact lazy-RO commutation equalities (`RandomOracle.answer_bind_comm`) and bounded-hit
reprogramming hops (`closeTo_runWith_answer_of_hit_le` and adaptive `lazyProgramHandler` vs.
`overwriteProgramHandler` programming) ([BonehShoup2023], Theorem 4.7).

## Main definitions

* `ro_reprogram`: commute or reprogram lazy random-oracle queries across exact equality and
  bounded-hit advantage/`CloseTo` goals.

## Main results

* `Cslib.RandomOracle.answer_bind_comm`: continuation-form lazy `RandomOracle.answer` commutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7, Section 19.6.1, and Section 20.3.5.
-/

public section

namespace Cslib.RandomOracle

open Probability

universe u

/-- Commute two consecutive lazy `RandomOracle.answer` calls before any continuation `k`. -/
theorem answer_bind_comm {Query : Type u} {Response : Query → Type u} {β : Type u}
    [DecidableEq Query] (dist : (q : Query) → PMF (Response q))
    (q₁ q₂ : Query) (cache : Cache Response)
    (k : Response q₁ → Response q₂ → Cache Response → PMF β) :
    ((answer dist q₁ cache).bind fun p₁ =>
      (answer dist q₂ p₁.2).bind fun p₂ => k p₁.1 p₂.1 p₂.2) =
    ((answer dist q₂ cache).bind fun p₂ =>
      (answer dist q₁ p₂.2).bind fun p₁ => k p₁.1 p₂.1 p₁.2) := by
  have h := congrArg (PMF.bind · fun ⟨⟨v₁, v₂⟩, c⟩ => k v₁ v₂ c) (answer_comm dist q₁ q₂ cache)
  simpa only [pmf_norm] using h

end Cslib.RandomOracle

namespace Cslib.Tactic.GameHop.ROReprogram

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open Cslib.Tactic.GameHop.Common

private meta def tryAutoCloseROSide (g : MVarId) : TacticM Bool := do
  if ← tryAutoCloseBound g then return true
  let saved ← saveState
  try
    Term.withoutErrToSorry do
      setGoals [g]
      evalTactic (← `(tactic|
        (try simp only [List.length_nil, zero_add, add_zero, Nat.mul_zero, Nat.zero_mul,
           div_eq_mul_inv, Nat.cast_mul, mul_div_assoc, ENNReal.coe_mul, ENNReal.coe_natCast]);
        first | exact le_rfl | (apply le_of_eq; first | ring1 | (push_cast; ring1) | ac_rfl)))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ => saved.restore; return false

private meta def finishSubgoals (goals : List MVarId) (usingStxs : Array Syntax) :
    TacticM (List MVarId) := do
  let rem ← dischargeWithUsing goals usingStxs
  let mut out : List MVarId := []
  for g in rem do
    let g' ← g.withContext do g.replaceTargetDefEq (← instantiateMVars (← g.getType))
    if !(← tryAutoCloseROSide g') then out := out ++ [g']
  return out

/-- Try applying bounded reprogramming lemma `lemName` (directly or after flipping) to `goal`.
When `extraArg?` is supplied, require that it binds cleanly to an unassigned data metavariable. -/
private meta def tryApplyCandidate? (goal : MVarId) (info : ParsedGoal) (lemName : Name)
    (extraArg? : Option Syntax) (usingStxs : Array Syntax) :
    TacticM (Option (List MVarId)) := do
  for doFlip in [false, true] do
    let saved ← saveState; let savedMsgs ← Core.getMessageLog; Core.resetMessageLog
    try
      let (curGoal, _) ← if doFlip then flipGoal goal info else pure (goal, info)
      let res ← curGoal.withContext do
        let lemConst ← mkConstWithFreshMVarLevels lemName
        let (mvars, bis, concl) ← forallMetaTelescope (← inferType lemConst)
        let applied := mkAppN lemConst mvars
        let targetTy ← instantiateMVars (← curGoal.getType)
        let some cInfo ← parseGoal? concl true | failure
        let some tInfo ← parseGoal? targetTy true | failure
        let matchEnds (cL cR tL tR : Expr) : MetaM Bool := do
          if ← withReducibleAndInstances (isDefEq cL tL <&&> isDefEq cR tR) then return true
          let hasRO (e : Expr) := (e.find? fun x =>
            x.isConstOf ``RandomOracle.lazyProgramHandler ||
              x.isConstOf ``RandomOracle.overwriteProgramHandler).isSome
          if hasRO tL && hasRO tR then return ← isDefEq cL tL <&&> isDefEq cR tR
          return false
        let mut liftedPrf := applied
        let directOk ← match cInfo.mode, tInfo.mode with
          | .advNNReal, .advNNReal | .closeTo _, .closeTo _ =>
            matchEnds cInfo.lhs cInfo.rhs tInfo.lhs tInfo.rhs
          | _, _ => pure false
        if !directOk then
          match cInfo.mode, tInfo.mode with
          | .closeTo _, .closeTo _ =>
            if tInfo.lhs.isAppOfArity ``PMF.bind 4 && tInfo.rhs.isAppOfArity ``PMF.bind 4 then
              let lA := tInfo.lhs.getAppArgs; let rA := tInfo.rhs.getAppArgs
              unless (← defEqInst lA[3]! rA[3]!) &&
                  (← matchEnds cInfo.lhs cInfo.rhs lA[2]! rA[2]!) do failure
              liftedPrf ← mkAppM ``CloseTo.bind_left #[applied, lA[3]!]
            else if tInfo.lhs.isAppOfArity ``PMF.map 4 && tInfo.rhs.isAppOfArity ``PMF.map 4 then
              let lA := tInfo.lhs.getAppArgs; let rA := tInfo.rhs.getAppArgs
              unless (← defEqInst lA[2]! rA[2]!) &&
                  (← matchEnds cInfo.lhs cInfo.rhs lA[3]! rA[3]!) do failure
              liftedPrf ← mkAppM ``CloseTo.map #[applied, lA[2]!]
            else failure
          | _, _ => failure
        let (some cB, some tB) := (cInfo.bound?, tInfo.bound?) | failure
        let bM ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[cB, tB]) `bound
        let fullPrf ← match tInfo.mode with
          | .advNNReal => mkAppM ``le_trans #[liftedPrf, bM]
          | .closeTo _ => mkAppM ``CloseTo.mono #[liftedPrf, bM]
          | _ => failure
        curGoal.assign fullPrf
        if let some argStx := extraArg? then
          let mut boundArg := false
          for mv in mvars do
            if boundArg then break
            if !(← mv.mvarId!.isAssigned) then
              let mvTy ← instantiateMVars (← inferType mv)
              if !(← isProp mvTy) && (← isClass? mvTy).isNone then
                if let some argVal ← tryElabExpected? argStx mvTy then
                  if ← isDefEq mv argVal then boundArg := true
          unless boundArg do failure
        let synthInsts : MetaM Unit := do
          for i in [0:mvars.size] do
            let mv := mvars[i]!
            if !(← mv.mvarId!.isAssigned) && bis[i]!.isInstImplicit then
              let some inst ← synthInstance? (← instantiateMVars (← inferType mv)) | failure
              unless ← isDefEq mv inst do failure
        synthInsts
        let mut propGoals : List MVarId := []
        for mv in mvars do
          if !(← mv.mvarId!.isAssigned) && (← isProp (← instantiateMVars (← inferType mv))) then
            propGoals := propGoals ++ [mv.mvarId!]
        propGoals := propGoals ++ [bM.mvarId!]
        let remGoals ← finishSubgoals propGoals usingStxs
        synthInsts
        for mv in mvars do
          if !(← mv.mvarId!.isAssigned) &&
              !(← isProp (← instantiateMVars (← inferType mv))) &&
              !remGoals.contains mv.mvarId! then failure
        return remGoals
      Core.setMessageLog (savedMsgs ++ (← Core.getMessageLog))
      return some res
    catch _ => saved.restore; Core.setMessageLog savedMsgs
  return none

private meta def tryAnswerBindComm? (goal : MVarId) (info : ParsedGoal)
    (extraArg? : Option Syntax) : TacticM (Option (List MVarId)) := goal.withContext do
  if extraArg?.isSome then return none
  let .eqPMF _ := info.mode | return none
  let lhs := info.lhs.cleanupAnnotations
  if !lhs.isAppOfArity ``PMF.bind 4 then return none
  let lA := lhs.getAppArgs; let ans1 := lA[2]!.cleanupAnnotations
  if !ans1.isAppOfArity ``RandomOracle.answer 6 then return none
  let a1 := ans1.getAppArgs; let (dist, q1, c) := (a1[3]!, a1[4]!, a1[5]!)
  let .lam xName xTy xBody _ := lA[3]!.cleanupAnnotations | return none
  let saved ← saveState
  try
    let prf ← withLocalDeclD xName xTy fun x => do
      let xb := (xBody.instantiate1 x).cleanupAnnotations
      let (ans2, yn, yt, yb, wrapPure) ←
        if xb.isAppOfArity ``PMF.bind 4 then
          let ba := xb.getAppArgs
          let .lam yn yt yb _ := ba[3]!.cleanupAnnotations | failure
          pure (ba[2]!.cleanupAnnotations, yn, yt, yb, false)
        else if xb.isAppOfArity ``PMF.map 4 then
          let ma := xb.getAppArgs
          let .lam yn yt yb _ := ma[2]!.cleanupAnnotations | failure
          pure (ma[3]!.cleanupAnnotations, yn, yt, yb, true)
        else failure
      if !ans2.isAppOfArity ``RandomOracle.answer 6 then failure
      let a2 := ans2.getAppArgs; let (dist2, q2, c2) := (a2[3]!, a2[4]!, a2[5]!)
      unless (← isDefEq dist dist2) && (← isDefEq c2 (mkProj ``Prod 1 x)) do failure
      let cacheTy ← inferType c
      let kabsProj (e pair v : Expr) (idx : Nat) : MetaM Expr := do
        let r1 := (← Meta.kabstract e (mkProj ``Prod idx pair)).instantiate1 v
        let fn := if idx == 0 then ``Prod.fst else ``Prod.snd
        return (← Meta.kabstract r1 (← mkAppM fn #[pair])).instantiate1 v
      let f ← withLocalDeclD yn yt fun y => do
        let bRaw := yb.instantiate1 y
        let b0 ← if wrapPure then mkAppM ``PMF.pure #[bRaw] else pure bRaw
        withLocalDeclD `v1 (mkApp a1[1]! q1).headBeta fun v1 =>
          withLocalDeclD `v2 (mkApp a1[1]! q2).headBeta fun v2 =>
            withLocalDeclD `c' cacheTy fun c' => do
              let r ← kabsProj (← kabsProj (← kabsProj b0 x v1 0) y v2 0) y c' 1
              if r.containsFVar x.fvarId! || r.containsFVar y.fvarId! then failure
              mkLambdaFVars #[v1, v2, c'] r
      mkAppM ``RandomOracle.answer_bind_comm #[dist, q1, q2, c, f]
    unless ← isDefEq (← inferType prf) (← goal.getType) do failure
    goal.assign prf; return some []
  catch _ => saved.restore; return none

private meta def boundedCandidates (mode : GoalMode) (wantRect : Bool) : Array Name :=
  match mode with
  | .advNNReal =>
    #[``RandomOracle.advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le]
  | .closeTo _ =>
    let rect := #[
      ``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler,
      ``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded]
    let c2 := #[
      ``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_choose_two,
      ``RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two]
    (if wantRect then rect ++ c2 else c2 ++ rect) ++
      #[``RandomOracle.closeTo_runWith_answer_of_hit_le]
  | _ => #[]

/-- Commute or reprogram lazy random-oracle queries across exact `PMF` / `ProbComp.eval` equality
goals and bounded-hit `Game.advantage`, `Encryption.advantage`, `Experiment.advantage`, or
`CloseTo` goals. -/
syntax (name := roReprogram) "ro_reprogram" (ppSpace colGt term)? : tactic

@[tactic_alt roReprogram]
syntax (name := roReprogramUsing) "ro_reprogram" (ppSpace colGt term)?
  " using " gameHopUsingArg : tactic

private meta def runROReprogram (extraArg? : Option Syntax)
    (usingStx? : Option (TSyntax ``gameHopUsingArg)) : TacticM Unit := withMainContext do
  let origGoals ← getUnsolvedGoals; let mainGoal ← getMainGoal
  let usingStxs ← extractUsingArray usingStx?
  let saved ← saveState
  let (curGoal, curInfo) ← prepareGoal "ro_reprogram" mainGoal (allowEqPMF := true)
  let mut matched? : Option (List MVarId) := none
  match curInfo.mode with
  | .eqPMF _ =>
    matched? ← tryAnswerBindComm? curGoal curInfo extraArg?
    if matched?.isNone then
      let (gN, iN) ← normalizeGoalHeads curGoal curInfo (preserveMap := true)
      if gN != curGoal then matched? ← tryAnswerBindComm? gN iN extraArg?
  | .advNNReal | .closeTo _ =>
    let wantRect := match curInfo.bound? with
      | some b => !b.isMVar && (b.find? (·.isConstOf ``Nat.choose)).isNone | none => false
    let mut fallback? : Option (List MVarId × MetavarContext) := none
    for lem in boundedCandidates curInfo.mode wantRect do
      let savedTry ← saveState
      if let some rem ← tryApplyCandidate? curGoal curInfo lem extraArg? usingStxs then
        if rem.isEmpty then matched? := some rem; break
        if fallback?.isNone then fallback? := some (rem, ← getMCtx)
        savedTry.restore
    if matched?.isNone then
      if let some (rem, mctx) := fallback? then setMCtx mctx; matched? := some rem
  | .advReal => pure ()
  match matched? with
  | some newGoals => setGoals (newGoals ++ origGoals.drop 1)
  | none =>
    saved.restore
    throwError "ro_reprogram: could not match a lazy random-oracle commutation or reprogramming \
      rule in goal{indentExpr (← instantiateMVars (← mainGoal.getType))}"

elab_rules : tactic
  | `(tactic| ro_reprogram $[$arg?]?) => runROReprogram (arg?.map (·.raw)) none
  | `(tactic| ro_reprogram $[$arg?]? using $uStx) =>
    runROReprogram (arg?.map (·.raw)) (some uStx)

end Cslib.Tactic.GameHop.ROReprogram

end
