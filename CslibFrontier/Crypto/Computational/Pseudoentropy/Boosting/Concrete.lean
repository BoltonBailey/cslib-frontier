/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Basic
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Training
public import CslibFrontier.Crypto.Computational.Pseudoentropy.SequenceLearner
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security Bounds and Refutations for Boosting

Provides **original** parameter-explicit `ℝ≥0` concrete prediction-error surfaces, uniform
strict-PPT boosted-predictor certificates, an existential finite-control
(`ControlTime.ControlProfile`) weak-learner failure contrapositive, and
`WithinDistinguisherControl` prediction-success refutations built atop
`CslibFrontier/Crypto/Computational/Pseudoentropy/Boosting/Training.lean` and
`CslibFrontier/Crypto/Computational/Pseudoentropy/SequenceLearner.lean` (the general
`SamplablePair` concrete soft-mask and `HasGap` bridges live in
`CslibFrontier/Crypto/Computational/Pseudoentropy/Concrete.lean`):

* **Existential `ControlProfile` boundary (`#4088`, `#5285`):** `weakLearner_fails_of_succWithin`
  extracts its `ControlProfile` `B` existentially from `IsPPTOn` (via
  `exists_withinControlProfile_of_isPPTOn`) without proving an explicit `ControlProfile →
  ControlProfile` overhead map; `B` depends on `(evaluate, source, learn, params)` and is
  quantified before `{εSucc}`.
* **References scope:** `[Holenstein2005]` and `[Holenstein2006]` are cited solely for the
  underlying boosting loop and parameter budget; the concrete `ℝ≥0` error surfaces, existential
  `ControlProfile` extraction, and refutations here are original.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.Boosting.boostingConcreteError`,
  `Cslib.Crypto.Pseudoentropy.Boosting.sequenceBoostingConcreteError`: original `ℝ≥0` concrete
  error surfaces for `Boosting.train` / `Boosting.predict` and `SequenceLearner.predict`.
* `Cslib.Crypto.Pseudoentropy.Boosting.boostingTrainedPredictor`: word-level `Distinguisher`
  realizing boosted training and prediction.
* `Cslib.Crypto.Pseudoentropy.Boosting.fairBitSource`,
  `Cslib.Crypto.Pseudoentropy.Boosting.deterministicTrueSource`: uniform-bit and
  deterministic-`true` sources for `WithinDistinguisherControl` tightness refutations.

## Main results

* `Cslib.Crypto.Pseudoentropy.Boosting.isPPT_boostingTrainedPredictor`,
  `Cslib.Crypto.Pseudoentropy.Boosting.failProbability_predictionGame_boostingTrainedPredictor_le`:
  uniform strict-PPT certificate and `ℝ≥0` concrete `predictionGame` error bound for
  `boostingTrainedPredictor`.
* `Cslib.Crypto.Pseudoentropy.Boosting.weakLearner_fails_of_succWithin`: existential
  finite-control weak-learner failure contrapositive (`B` quantified before `{εSucc}`).
* `Cslib.Crypto.Pseudoentropy.Boosting.succProbability_predictionGame_fairBitSource`,
  `Cslib.Crypto.Pseudoentropy.Boosting.not_succWithin_predictionGame_fairBitSource`,
  `Cslib.Crypto.Pseudoentropy.Boosting.not_succWithin_predictionGame_deterministicTrue`:
  `WithinDistinguisherControl` prediction-game refutations (`< 1 / 2` and `< 1`).

## References

* [T. Holenstein, *Key Agreement from Weak Bit Agreement*, STOC 2005][Holenstein2005], Section 2.2.
* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for Any
  Hardness*, TCC 2006][Holenstein2006], Section 5.
-/

public section

namespace Cslib.Crypto.Pseudoentropy.Boosting

open Probability Probability.ControlTime Probability.PMF BitString Turing.MultiTapeTM
open scoped NNReal

section BoostingErrorBudgets

/-- Explicit nonnegative concrete prediction-error surface for `Boosting.train` and
`Boosting.predict` with parameters `params` and weak-learner failure probability `error`
(original). -/
@[expose] noncomputable def boostingConcreteError (params : Parameters) (error : ℝ) : ℝ≥0 :=
  Real.toNNReal (params.delta / 2 - 1 / params.predictionInverseTolerance +
    params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
    (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence)

/-- Real-valued identity for `boostingConcreteError` under valid parameters and nonnegative
learner error. -/
theorem coe_boostingConcreteError {params : Parameters} (hparams : params.Valid)
    {error : ℝ} (herror : 0 ≤ error) :
    (boostingConcreteError params error : ℝ) =
      params.delta / 2 - 1 / params.predictionInverseTolerance +
        params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
        (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence := by
  refine Real.coe_toNNReal _ ?_
  have hdelta := hparams.delta_pos
  have hmaj := hparams.majority_error_le
  have hpos : 0 ≤ params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
      (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence := by
    positivity
  linarith

/-- Explicit nonnegative concrete prediction-error surface for `SequenceLearner.predict` using
`SequenceLearner.failureBound` (original). -/
@[expose] noncomputable def sequenceBoostingConcreteError (params : Parameters) (inverseGap : ℕ) :
    ℝ≥0 :=
  Real.toNNReal (params.delta / 2 - 1 / params.predictionInverseTolerance +
    (SequenceLearner.failureBound params inverseGap : ℝ))

/-- Real-valued identity for `sequenceBoostingConcreteError` under valid parameters. -/
theorem coe_sequenceBoostingConcreteError {params : Parameters} (hparams : params.Valid)
    (inverseGap : ℕ) :
    (sequenceBoostingConcreteError params inverseGap : ℝ) =
      params.delta / 2 - 1 / params.predictionInverseTolerance +
        (SequenceLearner.failureBound params inverseGap : ℝ) := by
  refine Real.coe_toNNReal _ ?_
  have hdelta := hparams.delta_pos
  have hmaj := hparams.majority_error_le
  have hfail : (0 : ℝ) ≤ SequenceLearner.failureBound params inverseGap := NNReal.coe_nonneg _
  linarith

end BoostingErrorBudgets

section BoostingConcreteGames

/-- Word-level `Distinguisher` running `Boosting.train` followed by `Boosting.predict`. -/
noncomputable def boostingTrainedPredictor (evaluate : List Bool → List Bool → Bool)
    (source : ℕ → ProbComp (List Bool × Bool)) (learn : ℕ → State → ProbComp (List Bool))
    (params : ℕ → Parameters) : Distinguisher := fun n observation => do
  let model ← train evaluate (source n) (learn n) (params n)
  predict evaluate (params n).predictionGridBound model observation

/-- Uniform strict-PPT certificate for `boostingTrainedPredictor`. -/
theorem isPPT_boostingTrainedPredictor {evaluate : List Bool → List Bool → Bool}
    {source : ℕ → ProbComp (List Bool × Bool)} {learn : ℕ → State → ProbComp (List Bool)}
    {params : ℕ → Parameters}
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsource : IsPPTOn encUnary (encProd encBits encBool) source)
    (hlearn : IsPPTOn (encProd encUnary State.encoding) encBits (fun p => learn p.1 p.2))
    (hparams : ComputableInPolyTime params encUnary Parameters.encoding) :
    IsPPT encBool (boostingTrainedPredictor evaluate source learn params) := by
  unfold IsPPT boostingTrainedPredictor
  fun_prop

/-- Concrete `ℝ≥0` prediction-error bound for `boostingTrainedPredictor` in `predictionGame`
(original; nonnegativity of `error` is derived from `hlearn` at `State.initial`). -/
theorem failProbability_predictionGame_boostingTrainedPredictor_le {α : ℕ → Type}
    (source : ∀ n, ProbComp (α n)) (observe : ∀ n, α n → List Bool)
    (truth : ∀ n, α n → Bool) (evaluate : List Bool → List Bool → Bool)
    (learn : ℕ → State → ProbComp (List Bool)) (params : ℕ → Parameters) {n : ℕ}
    [Fintype (α n)] (hparams : (params n).Valid) {error : ℝ}
    (hlearn : ∀ state : State,
      (params n).delta ≤ density (ProbComp.eval (source n)) (params n).rate
        (fun x => state.margin (fun code x => evaluate code (observe n x)) (truth n) x -
          state.threshold) →
      ((ProbComp.eval (learn n state)).toOuterMeasure
        {code | ¬ State.GoodPredictor (ProbComp.eval (source n))
          (fun code x => evaluate code (observe n x)) (truth n) (params n) state code}).toReal ≤
        error) :
    Game.failProbability (ProbComp.eval (predictionGame
      (fun k => (fun x => (observe k x, truth k x)) <$> source k)
      (boostingTrainedPredictor evaluate
        (fun k => (fun x => (observe k x, truth k x)) <$> source k) learn params) n)) ≤
      boostingConcreteError (params n) error := by
  have hinit : (params n).delta ≤ density (ProbComp.eval (source n)) (params n).rate
      (fun x => State.initial.margin (fun code x => evaluate code (observe n x)) (truth n) x -
        State.initial.threshold) := by
    simp only [State.margin_initial, show State.initial.threshold = 0 from rfl, Nat.cast_zero,
      sub_zero, density_zero]
    exact hparams.delta_le_one
  have herror : 0 ≤ error := ENNReal.toReal_nonneg.trans (hlearn State.initial hinit)
  have h := train_predict_error (source n) (observe n) (truth n) evaluate (learn n)
    (params n) hparams herror hlearn
  have hlaw : ProbComp.eval (predictionGame
      (fun k => (fun x => (observe k x, truth k x)) <$> source k)
      (boostingTrainedPredictor evaluate
        (fun k => (fun x => (observe k x, truth k x)) <$> source k) learn params) n) =
      ProbComp.eval (do
        let x ← source n
        let model ← train evaluate ((fun x => (observe n x, truth n x)) <$> source n)
          (learn n) (params n)
        (fun answer => answer == truth n x) <$>
          predict evaluate (params n).predictionGridBound model (observe n x)) := by
    simp only [pmf_norm, predictionGame, predictionExperiment, boostingTrainedPredictor, PMF.map]
  rw [← NNReal.coe_le_coe, Game.coe_failProbability, hlaw]
  exact h.trans (Real.le_coe_toNNReal _)

/-- **Existential finite-control weak-learner failure contrapositive (original; `#4088`, `#5285`):**
extracts a fixed finite-control profile `B` (`PolynomiallyBounded B.profile`) from `IsPPTOn` via
`exists_withinControlProfile_of_isPPTOn` (no explicit `ControlProfile → ControlProfile` overhead
map), quantified ahead of `{εSucc}`: for any `Game.SuccWithin ... WithinDistinguisherControl εSucc`
bound, whenever `boostingConcreteError` lies strictly below `1 - εSucc n B`, `learn n` cannot meet
its correlation contract with failure at most `error` on every `δ`-dense state. -/
theorem weakLearner_fails_of_succWithin {α : ℕ → Type} [∀ n, Fintype (α n)]
    (source : ∀ n, ProbComp (α n)) (observe : ∀ n, α n → List Bool) (truth : ∀ n, α n → Bool)
    (evaluate : List Bool → List Bool → Bool) (learn : ℕ → State → ProbComp (List Bool))
    (params : ℕ → Parameters)
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsource : IsPPTOn encUnary (encProd encBits encBool)
      (fun k => (fun x => (observe k x, truth k x)) <$> source k))
    (hlearn : IsPPTOn (encProd encUnary State.encoding) encBits (fun p => learn p.1 p.2))
    (hparams : ComputableInPolyTime params encUnary Parameters.encoding) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εSucc : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (fun A m => ProbComp.eval
            (predictionGame (fun k => (fun x => (observe k x, truth k x)) <$> source k) A m))
          WithinDistinguisherControl εSucc →
        ∀ n, (params n).Valid → ∀ {error : ℝ},
          (boostingConcreteError (params n) error : ℝ) < 1 - (εSucc n B : ℝ) →
          ∃ state : State,
            (params n).delta ≤ density (ProbComp.eval (source n)) (params n).rate
              (fun x => state.margin (fun code x => evaluate code (observe n x)) (truth n) x -
                state.threshold) ∧
            error < ((ProbComp.eval (learn n state)).toOuterMeasure
              {code | ¬ State.GoodPredictor (ProbComp.eval (source n))
                (fun code x => evaluate code (observe n x))
                (truth n) (params n) state code}).toReal := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_boostingTrainedPredictor hevaluate hsource hlearn hparams).on
  refine ⟨B, hB, fun {εSucc} hsucc n hvalid {error} hlt => ?_⟩
  by_contra hnone
  push Not at hnone
  have hup := hsucc n B _ (hw n)
  have hfail := failProbability_predictionGame_boostingTrainedPredictor_le source observe truth
    evaluate learn params hvalid hnone
  have hlow := Game.one_sub_le_succProbability_of_failProbability_le hfail
  have hsum : (1 : ℝ) ≤ εSucc n B + boostingConcreteError (params n) error := by
    exact_mod_cast tsub_le_iff_right.mp (hlow.trans hup)
  linarith only [hsum, hlt]

end BoostingConcreteGames

section TightnessRefutations

/-- Uniform hidden-bit source with empty public observation (original). -/
@[expose] noncomputable def fairBitSource (_ : ℕ) : ProbComp (List Bool × Bool) :=
  (fun b => ([], b)) <$> ProbComp.uniform Bool

/-- Deterministic constant-`true` source with empty public observation (original). -/
@[expose] def deterministicTrueSource (_ : ℕ) : ProbComp (List Bool × Bool) := pure ([], true)

/-- Every predictor has exact success probability `1 / 2` on `fairBitSource` (original). -/
theorem succProbability_predictionGame_fairBitSource (A : Distinguisher) (n : ℕ) :
    Game.succProbability (ProbComp.eval (predictionGame fairBitSource A n)) = 1 / 2 := by
  have hgame : ProbComp.eval (predictionGame fairBitSource A n) =
      ProbComp.eval (ProbComp.uniform Bool) := by
    simp only [predictionGame, ProbComp.eval_predictionExperiment, fairBitSource, ProbComp.eval_map,
      ProbComp.eval_uniform]
    exact predictionExperiment_uniform_bit [] _
  rw [hgame, Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply]
  simp [Fintype.card_bool, ENNReal.toNNReal_ofNat, one_div]

/-- Finite-control prediction tightness on `fairBitSource` (original): there exists a
polynomially bounded `ControlProfile` `B` refuting any `Game.SuccWithin` prediction-success bound
`ε n B < 1 / 2` under `WithinDistinguisherControl`. -/
theorem not_succWithin_predictionGame_fairBitSource :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ), ε n B < 1 / 2 →
        ¬ Game.SuccWithin (fun A m => ProbComp.eval (predictionGame fairBitSource A m))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (input := encProd encUnary encBits) (output := encBool)
    (ComputableInPolyTime.const true).isPPTOn
  refine ⟨B, hB, fun {ε} n hε => ?_⟩
  refine Game.SuccWithin.not_of_lt n B (fun _ _ => pure true) (hw n) ?_
  rwa [succProbability_predictionGame_fairBitSource]

/-- Finite-control prediction refutation on `deterministicTrueSource` (original): there exists a
polynomially bounded `ControlProfile` `B` refuting any `Game.SuccWithin` prediction-success bound
`ε n B < 1` under `WithinDistinguisherControl`. -/
theorem not_succWithin_predictionGame_deterministicTrue :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ), ε n B < 1 →
        ¬ Game.SuccWithin (fun A m => ProbComp.eval (predictionGame deterministicTrueSource A m))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (input := encProd encUnary encBits) (output := encBool)
    (ComputableInPolyTime.const true).isPPTOn
  refine ⟨B, hB, fun {ε} n hε => ?_⟩
  refine Game.SuccWithin.not_of_lt n B (fun _ _ => pure true) (hw n) ?_
  have hgame : ProbComp.eval (predictionGame deterministicTrueSource (fun _ _ => pure true) n) =
      PMF.pure true := by
    simp [pmf_norm, predictionGame, predictionExperiment, deterministicTrueSource]
  simpa only [hgame, Game.succProbability_pure_true] using hε

end TightnessRefutations

end Cslib.Crypto.Pseudoentropy.Boosting

end
