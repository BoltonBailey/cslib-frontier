/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Tactic.GameHop.Common

/-!
# Tactic for hybrid telescoping game hops

Discharges or reduces `q`-step hybrid telescoping bounds on `Game.advantage`,
`(Game.advantage : ℝ)`, `Encryption.advantage`, and `Experiment.advantage` goals, supporting
`Fin q` sums, `Finset.range q` sums, uniform `q * ε` bounds, and uniformly sampled hybrid averages
(`Game.advantage_hybrid_average`) ([AroraBarak09], Section 9.3).

## Main definitions

* `hybrid_step`: construct and discharge `q`-step hybrid telescoping bounds.

## Main results

* `Cslib.Crypto.Game.advantage_hybrid_le_fin_sum`,
  `Cslib.Crypto.Game.coe_advantage_hybrid_le_fin_sum`: `Fin q`-indexed hybrid telescopes in `ℝ≥0`
  and `ℝ`.
* `Cslib.Crypto.Game.hybridFamily_step_real`, `Cslib.Crypto.Game.hybridFamily_step_ideal`:
  pointwise `< j` / `= j` / `> j` step equalities rewriting an explicit challenge-slot branch into
  `Cslib.Crypto.Game.hybridFamily` at index `j` (real) or `j + 1` (ideal).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped NNReal

/-- `Fin q`-indexed hybrid telescope: the advantage between `H 0` and `H q` is at most the sum of
adjacent advantages over `i : Fin q`. -/
theorem advantage_hybrid_le_fin_sum (H : ℕ → Game) (q : ℕ) :
    advantage (H 0) (H q) ≤ ∑ i : Fin q, advantage (H i.val) (H (i.val + 1)) :=
  (advantage_hybrid_le_sum H q).trans_eq
    (Fin.sum_univ_eq_sum_range (fun i => advantage (H i) (H (i + 1))) q).symm

/-- Real-valued `Fin q`-indexed hybrid telescope. -/
theorem coe_advantage_hybrid_le_fin_sum (H : ℕ → Game) (q : ℕ) :
    (advantage (H 0) (H q) : ℝ) ≤ ∑ i : Fin q, (advantage (H i.val) (H (i.val + 1)) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (advantage_hybrid_le_fin_sum H q)
  simpa only [NNReal.coe_sum] using h

/-- Pointwise step equality matching a `< j` ideal / `= j` challenge / `> j` real branch against
`hybridFamily` at index `j` with slot `j` of the real input array updated to `v`. -/
theorem hybridFamily_step_real {u : ℕ} {α β : Type*} (j : Fin u) (v : α)
    (arr : Fin u → α) (ideal : Fin u → β) (f : Fin u → α → β) :
    (fun i : Fin u => if i.val < j.val then ideal i else if i = j then f j v else f i (arr i)) =
      hybridFamily (fun i => f i (Function.update arr j v i)) ideal j.val := by
  rw [← update_hybridFamily_real]
  funext i
  by_cases h : i = j <;> simp [hybridFamily, h]

/-- Pointwise step equality matching a `< j` ideal / `= j` challenge / `> j` real branch against
`hybridFamily` at index `j + 1` with slot `j` of the ideal array updated to `v`. -/
theorem hybridFamily_step_ideal {u : ℕ} {α : Type*} (j : Fin u) (v : α)
    (ideal real : Fin u → α) :
    (fun i : Fin u => if i.val < j.val then ideal i else if i = j then v else real i) =
      hybridFamily real (Function.update ideal j v) (j.val + 1) := by
  rw [← update_hybridFamily_ideal]
  funext i
  by_cases h : i = j <;> simp [hybridFamily, h]

end Cslib.Crypto.Game

namespace Cslib.Tactic.GameHop.HybridStep

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability
open Cslib.Tactic.GameHop.Common

private inductive BoundShape
  | finSum (q f : Expr) | rangeSum (q f : Expr) | mulConst (q ε : Expr) | other

private meta def evalStep (H idx : Expr) : MetaM (Expr × Expr) := do
  return ((mkApp H idx).headBeta, (mkApp H (← mkAppM ``HAdd.hAdd #[idx, mkNatLit 1])).headBeta)

private meta def mkFinTele (mode : GoalMode) (H q : Expr) : MetaM Expr :=
  match mode with
  | .advNNReal => mkAppM ``Game.advantage_hybrid_le_fin_sum #[H, q]
  | .advReal => mkAppM ``Game.coe_advantage_hybrid_le_fin_sum #[H, q]
  | _ => failure

private meta def mkFinSumLe (mode : GoalMode) (H q stepPrf : Expr) : MetaM Expr := do
  let finQ ← mkAppM ``Fin #[q]
  let univFinQ ← mkAppOptM ``Finset.univ #[some finQ, none]
  let hStepSum ← withLocalDeclD `i finQ fun i => do
    withLocalDeclD `_hi (← mkAppM ``Membership.mem #[univFinQ, i]) fun hmem =>
      mkLambdaFVars #[i, hmem] (mkApp stepPrf i)
  mkAppM ``le_trans #[← mkFinTele mode H q, ← mkAppM ``Finset.sum_le_sum #[hStepSum]]

private meta def mkFinStepTy (mode : GoalMode) (H q : Expr) (mkBound : Expr → Expr) :
    MetaM Expr := do
  withLocalDeclD `i (← mkAppM ``Fin #[q]) fun i => do
    let (hi, hi1) ← evalStep H (← mkAppM ``Fin.val #[i])
    mkForallFVars #[i] (← rebuildGoalProp mode hi hi1 (some (mkBound i)))

private meta def assignLeTrans (goal : MVarId) (prf rhs : Expr) : MetaM MVarId := do
  let bM ← mkFreshExprSyntheticOpaqueMVar
    (← mkAppM ``LE.le #[(← inferType prf).getAppArgs[3]!, rhs]) `bound
  goal.assign (← mkAppM ``le_trans #[prf, bM])
  return bM.mvarId!

private meta def extractNatCast? (e : Expr) : MetaM (Option Expr) := do
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Nat.cast 3 then return some c.getAppArgs[2]!
  if c.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := c.getAppArgs[1]!.rawNatLit? then return some (mkNatLit n)
  return none

private meta def classifyBound (B : Expr) : MetaM BoundShape := do
  let c := B.cleanupAnnotations
  if c.isAppOfArity ``Finset.sum 5 then
    let a := c.getAppArgs; let idxTy := (← whnfR a[0]!).cleanupAnnotations
    let s := a[3]!.cleanupAnnotations
    if idxTy.isAppOfArity ``Fin 1 && s.isAppOfArity ``Finset.univ 2 then
      return .finSum idxTy.getAppArgs[0]! a[4]!
    if s.isAppOfArity ``Finset.range 1 then return .rangeSum s.getAppArgs[0]! a[4]!
  if c.isAppOfArity ``HMul.hMul 6 then
    if let some q ← extractNatCast? c.getAppArgs[4]! then return .mulConst q c.getAppArgs[5]!
  return .other

private meta partial def findHybridHole? (lhs rhs : Expr) :
    MetaM (Option ((Expr → Expr) × Expr × Bool)) := do
  let (l, r) := (lhs.cleanupAnnotations, rhs.cleanupAnnotations)
  if ← defEqInst l r then return none
  let isZero (e : Expr) : MetaM Bool := do
    if e.isConstOf ``Nat.zero then return true
    return e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[1]!.rawNatLit? == some 0 &&
      (← whnfR e.getAppArgs[0]!).isConstOf ``Nat
  if (← whnfR (← inferType l)).isConstOf ``Nat then
    if ← isZero l then return some (id, r, false)
    if ← isZero r then return some (id, l, true)
    return none
  if let (.lam n d b bi, .lam _ d' b' _) := (l, r) then
    if ← defEqInst d d' then
      return ← withLocalDecl n bi d fun x => do
        let some (ctx, q, rev) ← findHybridHole? (b.instantiate1 x) (b'.instantiate1 x)
          | return none
        if q.containsFVar x.fvarId! then return none
        return some (fun (k : Expr) => Expr.lam n d ((ctx k).abstract #[x]) bi, q, rev)
  if l.isApp && r.isApp then
    if ← defEqInst l.appFn! r.appFn! then
      if let some (ctx, q, rev) ← findHybridHole? l.appArg! r.appArg! then
        return some (fun x => mkApp l.appFn! (ctx x), q, rev)
    else if ← defEqInst l.appArg! r.appArg! then
      if let some (ctx, q, rev) ← findHybridHole? l.appFn! r.appFn! then
        return some (fun x => mkApp (ctx x) l.appArg!, q, rev)
  return none

private meta def tryCloseExactStepGoal (stepGoal : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let (_, inner) ← stepGoal.intros
    let ok ← inner.withContext do
      let p := (← instantiateMVars (← inner.getType)).cleanupAnnotations
      if !p.isAppOfArity ``LE.le 4 then return false
      let (lhs, rhs) := (p.getAppArgs[2]!, p.getAppArgs[3]!)
      if ← defEqInst lhs rhs then inner.assign (← mkAppM ``le_refl #[lhs]); return true
      return false
    if ok then return true
    saved.restore; return false
  catch _ => saved.restore; return false

private meta def tryHybridAverageEq? (goal : MVarId) (info : ParsedGoal)
    (H? q? : Option Expr) (usingStxs : Array Syntax) : TacticM (Option (List MVarId)) :=
  goal.withContext do
    let some bound := info.bound? | return none
    let saved ← saveState
    try
      let .mulConst cap advExpr ← classifyBound bound | return none
      let advInn := if advExpr.isAppOfArity ``NNReal.toReal 1 then
        advExpr.getAppArgs[0]!.cleanupAnnotations else advExpr.cleanupAnnotations
      if !advInn.isAppOfArity ``Game.advantage 2 then return none
      let (H, q, rev) ← match H?, q? with
        | some H, some q =>
          let (H0, Hq) := ((mkApp H (mkNatLit 0)).headBeta, (mkApp H q).headBeta)
          pure (H, q, !(← defEqInst info.lhs H0) &&
            ((← defEqInst info.rhs H0) || (← defEqInst info.lhs Hq)))
        | _, _ =>
          let some (ctx, q, r) ← findHybridHole? info.lhs info.rhs | return none
          let fam ← withLocalDeclD `i (mkConst ``Nat) fun i => mkLambdaFVars #[i] (ctx i)
          pure (fam, q, r)
      let (H0, Hq) := ((mkApp H (mkNatLit 0)).headBeta, (mkApp H q).headBeta)
      let mut g := goal; let mut curL := info.lhs; let mut curR := info.rhs
      if rev then
        let hc ← mkAppM ``Game.advantage_comm #[curL, curR]
        let hc' ← match info.mode with
          | .advReal => mkCongrArg (mkConst ``NNReal.toReal) hc | _ => pure hc
        let lhs' ← match info.mode with
          | .advReal => pure (mkApp (mkConst ``NNReal.toReal)
              (← mkAppM ``Game.advantage #[curR, curL]))
          | _ => mkAppM ``Game.advantage #[curR, curL]
        let g' ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs' bound) (← g.getTag)
        g.assign (← mkEqTrans hc' g'); g := g'.mvarId!; curL := info.rhs; curR := info.lhs
      if !(← defEqInst curL H0) || !(← defEqInst curR Hq) then saved.restore; return none
      g.withContext do
        let hleTy ← mkAppM ``LE.le #[q, cap]
        let hleM ← mkFreshExprSyntheticOpaqueMVar hleTy `hle
        let mut openGoals : List MVarId := []
        if ← defEqInst q cap then hleM.mvarId!.assign (← mkAppM ``le_refl #[q])
        else openGoals ← dischargeWithUsing [hleM.mvarId!] usingStxs
        let hAvg ← mkAppM ``Game.advantage_hybrid_average #[H, q, cap, hleM]
        let hAvgE ← match info.mode with
          | .advReal => mkCongrArg (mkConst ``NNReal.toReal) hAvg
          | .advNNReal => pure hAvg | _ => failure
        let hTy ← instantiateMVars (← inferType hAvgE)
        if (← withNewMCtxDepth (isDefEq hTy (← g.getType))) && (← isDefEq hTy (← g.getType)) then
          g.assign hAvgE; return some openGoals
        let avgRhs := hTy.getAppArgs[2]!
        let eqM ← mkFreshExprSyntheticOpaqueMVar (← mkEq avgRhs bound)
        let savedEq ← saveState
        let ok ← try
          Term.withoutErrToSorry do
            setGoals [eqM.mvarId!]
            evalTactic (← `(tactic|
              simp only [NNReal.coe_mul, NNReal.coe_natCast, Fin.isLt, ↓reduceIte]))
            unless (← getUnsolvedGoals).isEmpty do failure
          pure true
        catch _ => savedEq.restore; pure false
        if ok then g.assign (← mkEqTrans hAvgE eqM); return some openGoals
        saved.restore; return none
    catch _ => saved.restore; return none

/-- Optional hybrid family `H` and optional step count `q` (written `H` or `H, q`). -/
syntax hybridStepSpec := term ("," term)?

/-- Construct and discharge a `q`-step hybrid telescoping bound on a `Game.advantage`,
`(Game.advantage : ℝ)`, `Encryption.advantage`, or `Experiment.advantage` goal
([AroraBarak09], Section 9.3). -/
syntax (name := hybridStep) "hybrid_step" (ppSpace colGt hybridStepSpec)? : tactic

@[tactic_alt hybridStep]
syntax (name := hybridStepUsing) "hybrid_step" (ppSpace colGt hybridStepSpec)?
  " using " gameHopUsingArg : tactic

private meta def runHybridStep (spec? : Option (TSyntax ``hybridStepSpec))
    (usingStx? : Option (TSyntax ``gameHopUsingArg)) : TacticM Unit := withMainContext do
  let origGoals ← getUnsolvedGoals; let mainGoal ← getMainGoal
  let (hStx?, qStx?) ← match spec? with
    | none => pure (none, none)
    | some stx => match stx with
      | `(hybridStepSpec| $h:term , $q:term) => pure (some h.raw, some q.raw)
      | `(hybridStepSpec| $h:term) => pure (some h.raw, none)
      | _ => throwUnsupportedSyntax
  let usingStxs ← extractUsingArray usingStx?
  let elabHQ : TacticM (Option Expr × Option Expr) := do
    let H? ← match hStx? with
      | some s =>
        let e ← Term.elabTermEnsuringType s (some (← mkArrow (mkConst ``Nat) (mkConst ``Game)))
        Term.synthesizeSyntheticMVarsNoPostponing; pure (some (← instantiateMVars e))
      | none => pure none
    let q? ← match qStx? with
      | some s =>
        let e ← Term.elabTermEnsuringType s (some (mkConst ``Nat))
        Term.synthesizeSyntheticMVarsNoPostponing; pure (some (← instantiateMVars e))
      | none => pure none
    return (H?, q?)
  let origTy ← instantiateMVars (← mainGoal.getType); let unfolded ← expandGameAbbrevs origTy
  if let some (_, eqL, eqR) := unfolded.cleanupAnnotations.eq? then
    let eqInfo? : Option ParsedGoal :=
      if eqL.isAppOfArity ``Game.advantage 2 then
        let a := eqL.getAppArgs
        some { mode := .advNNReal, lhs := a[0]!, rhs := a[1]!, bound? := some eqR }
      else if eqL.isAppOfArity ``NNReal.toReal 1 &&
          eqL.getAppArgs[0]!.cleanupAnnotations.isAppOfArity ``Game.advantage 2 then
        let a := eqL.getAppArgs[0]!.cleanupAnnotations.getAppArgs
        some { mode := .advReal, lhs := a[0]!, rhs := a[1]!, bound? := some eqR }
      else none
    if let some eqInfo := eqInfo? then
      let gEq ← if unfolded != origTy then mainGoal.replaceTargetDefEq unfolded else pure mainGoal
      let (H?, q?) ← elabHQ
      if let some avgG ← tryHybridAverageEq? gEq eqInfo H? q? usingStxs then
        setGoals (avgG ++ origGoals.drop 1); return
  let (curGoal0, info0) ← prepareGoal "hybrid_step" mainGoal (allowCloseTo := false)
  curGoal0.withContext do
    let bound0 ← info0.bound!
    let (H0?, q0?) ← elabHQ
    let mut H? := H0?; let mut q? := q0?; let mut wantFlip := false
    if let some (ctx, eq, eRev) ← findHybridHole? info0.lhs info0.rhs then
      let eH ← withLocalDeclD `i (mkConst ``Nat) fun i => mkLambdaFVars #[i] (ctx i)
      if H?.isNone then H? := some eH; wantFlip := eRev
      if q?.isNone then q? := some eq
    if q?.isNone then
      match ← classifyBound bound0 with
      | .finSum q _ | .rangeSum q _ | .mulConst q _ => q? := some q | .other => pure ()
    let some H := H?
      | throwError "hybrid_step: could not infer hybrid family `H`; supply it via `hybrid_step H`"
    let some q := q?
      | throwError "hybrid_step: could not infer step count `q`; supply it via `hybrid_step H, q`"
    let (H0, Hq) := ((mkApp H (mkNatLit 0)).headBeta, (mkApp H q).headBeta)
    if !wantFlip && !(← defEqInst info0.lhs H0) && (← defEqInst info0.rhs H0) then wantFlip := true
    let (curGoal1, info1) ← if wantFlip then flipGoal curGoal0 info0 else pure (curGoal0, info0)
    unless (← defEqInst info1.lhs H0) && (← defEqInst info1.rhs Hq) do
      throwError "hybrid_step: goal endpoints do not match `H 0` and `H {q}`"
    curGoal1.withContext do
      let bound1 ← info1.bound!
      let mut openGoals : List MVarId := []
      let mut trailingBound? : Option MVarId := none
      match ← classifyBound bound1 with
      | .finSum qB fB =>
        unless ← defEqInst qB q do
          throwError "hybrid_step: sum upper bound index `{qB}` does not match step count `{q}`"
        let stepM ← mkFreshExprSyntheticOpaqueMVar
          (← mkFinStepTy info1.mode H q fun i => fB.beta #[i]) `hstep
        curGoal1.assign (← mkFinSumLe info1.mode H q stepM)
        if !(← tryCloseExactStepGoal stepM.mvarId!) then openGoals := [stepM.mvarId!]
      | .rangeSum qB fB =>
        unless ← defEqInst qB q do
          throwError "hybrid_step: range upper bound `{qB}` does not match step count `{q}`"
        let .advNNReal := info1.mode
          | throwError "hybrid_step: `Finset.range` hybrid sums require an `ℝ≥0` advantage goal"
        let hTele ← mkAppM ``Game.advantage_hybrid_le_sum #[H, q]
        let stepTy ← withLocalDeclD `i (mkConst ``Nat) fun i => do
          withLocalDeclD `hi (← mkAppM ``LT.lt #[i, q]) fun hi => do
            let (hiE, hi1E) ← evalStep H i
            mkForallFVars #[i, hi] (← rebuildGoalProp .advNNReal hiE hi1E (some (fB.beta #[i])))
        let stepM ← mkFreshExprSyntheticOpaqueMVar stepTy `hstep
        let hStepSum ← withLocalDeclD `i (mkConst ``Nat) fun i => do
          let memTy ← mkAppM ``Membership.mem #[← mkAppM ``Finset.range #[q], i]
          withLocalDeclD `hi memTy fun hm => do
            mkLambdaFVars #[i, hm] (mkApp2 stepM i
              (← mkAppM ``Iff.mp #[← mkAppOptM ``Finset.mem_range #[some q, some i], hm]))
        curGoal1.assign (← mkAppM ``le_trans #[hTele, ← mkAppM ``Finset.sum_le_sum #[hStepSum]])
        if !(← tryCloseExactStepGoal stepM.mvarId!) then openGoals := [stepM.mvarId!]
      | .mulConst qB εB =>
        if (info1.mode matches .advNNReal) && (← defEqInst qB q) then
          let stepM ← mkFreshExprSyntheticOpaqueMVar
            (← mkFinStepTy .advNNReal H q fun _ => εB) `hstep
          let stepNat ← withLocalDeclD `i (mkConst ``Nat) fun i => do
            withLocalDeclD `hi (← mkAppM ``LT.lt #[i, q]) fun hi => do
              mkLambdaFVars #[i, hi] (mkApp stepM (← mkAppM ``Fin.mk #[i, hi]))
          curGoal1.assign (← mkAppM ``Game.advantage_hybrid_le #[H, q, εB, stepNat])
          openGoals := [stepM.mvarId!]
        else trailingBound? := some (← assignLeTrans curGoal1 (← mkFinTele info1.mode H q) bound1)
      | .other =>
        trailingBound? := some (← assignLeTrans curGoal1 (← mkFinTele info1.mode H q) bound1)
      let mut rem ← dischargeWithUsing openGoals usingStxs
      if let some bG := trailingBound? then
        if !(← tryAutoCloseBound bG) then
          rem := rem ++ (← dischargeWithUsing [bG] usingStxs)
      let finalGoals ← rem.mapM fun g => g.withContext do
        g.replaceTargetDefEq (← instantiateMVars (← g.getType))
      setGoals (finalGoals ++ origGoals.drop 1)

elab_rules : tactic
  | `(tactic| hybrid_step $[$spec?]?) => runHybridStep spec? none
  | `(tactic| hybrid_step $[$spec?]? using $uStx) => runHybridStep spec? (some uStx)

end Cslib.Tactic.GameHop.HybridStep

end
