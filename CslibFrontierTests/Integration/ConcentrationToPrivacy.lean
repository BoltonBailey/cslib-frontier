/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Privacy.DifferentialPrivacy.AdvancedComposition
import CslibFrontier.Privacy.DifferentialPrivacy.Laplace
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Probability.AnytimeValid.EProcess
import CslibFrontier.Probability.Concentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cross-area stress test: Concentration & AnytimeValid e-processes → Differential Privacy

Exercises anytime-valid Ville rejection transfer across `(ε, δ)`-pairwise-close measure families,
adaptive composition of randomized response, finite-sample Hoeffding concentration transfer across
Hamming-adjacent surveys, and a concrete non-vacuous likelihood-ratio `IsEProcess` instantiation on
`laplaceMeasure`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Integration.ConcentrationToPrivacy

open Cslib MeasureTheory Cslib.Privacy Cslib.Probability Cslib.Probability.AnytimeValid
open scoped ENNReal unitInterval

theorem pairwiseClose_eProcess_reject_le {S Ω : Type*} {m : MeasurableSpace Ω}
    {P : S → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞} (hP : PairwiseClose P ε δ)
    {ℱ : Filtration ℕ m} {E : ℕ → Ω → ℝ≥0∞} {y : S} (hE : IsEProcess ℱ {P y} E)
    {α : ℝ} (hα : 0 < α) (x : S) :
    P x {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} ≤
      ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal α + δ := by
  have hmeas : MeasurableSet {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion fun t =>
      measurableSet_le measurable_const (hE.adapted.measurable (i := t))
  exact (hP x y _ hmeas).trans
    (add_le_add (mul_le_mul_right (hE.measure_exists_ge_inv_le rfl hα) _) le_rfl)

theorem rr_advancedComposition_eProcess_reject_le {m : MeasurableSpace (List Bool)}
    [DiscreteMeasurableSpace (List Bool)] (k : ℕ) {δ' α : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hα : 0 < α) {ℱ : Filtration ℕ m} {E : ℕ → List Bool → ℝ≥0∞} (y : Bool)
    (hE : IsEProcess ℱ
      {(adaptiveComposition (fun _ b => ProbComp.eval (randomizedResponse b)) k y).toMeasure} E)
    (x : Bool) :
    (adaptiveComposition (fun _ b => ProbComp.eval (randomizedResponse b)) k x).toMeasure
        {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} ≤
      ENNReal.ofReal (Real.exp (Real.sqrt (2 * k * Real.log (1 / δ')) * Real.log 3 +
          k * Real.log 3 * Real.tanh (Real.log 3 / 2))) * ENNReal.ofReal α + ENNReal.ofReal δ' := by
  have hdp := DifferentiallyPrivate.advancedComposition_sqrt (Adj := fun _ _ : Bool => True)
    (fun _ _ _ => trivial) (Real.log_nonneg (by norm_num))
    (fun _ => differentiallyPrivate_randomizedResponse) k hδ' hδ'1
  simpa only [mul_zero, zero_add] using
    pairwiseClose_eProcess_reject_le (pairwiseClose_toMeasure_iff.mpr hdp) hE hα x

theorem laplaceMeasure_eProcess_reject_le {ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ)}
    {E : ℕ → ℝ → ℝ≥0∞}
    (hE : IsEProcess ℱ {laplaceMeasure (0 : ℝ) (1 / (1 / 2))} E) :
    laplaceMeasure (1 : ℝ) (1 / (1 / 2)) {ω | ∃ t : ℕ, (ENNReal.ofReal (1 / 10))⁻¹ ≤ E t ω} ≤
      ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (1 / 10) := by
  have hsens : Sensitivity (fun _ _ : Bool => True) (fun b => if b then (1 : ℝ) else 0) 1 := by
    intro a b _
    cases a <;> cases b <;> norm_num
  simpa only [add_zero, ↓reduceIte] using pairwiseClose_eProcess_reject_le
    (pairwiseClose_laplaceMeasure hsens (by norm_num : (0 : ℝ) < 1 / 2)) (y := false) hE
    (by norm_num) true

/-- Concrete `n = 100` Hamming-adjacent randomized-response survey Hoeffding transfer with an
explicit `< 1` upper bound `6 * exp (-2) < 1`. -/
example :
    let p : I := ⟨3 / 4, by norm_num, by norm_num⟩
    let y : Fin 100 → Bool := fun _ => true
    let x : Fin 100 → Bool := Function.update y 0 false
    let S : Set (Fin 100 → Bool) :=
      {ω | 10 ≤ |((Finset.univ.filter fun t => ω t = true).card : ℝ) -
        100 * (randomizedResponseLaw p true true).toReal|}
    ((randomizedResponseSurveyLaw p x).toOuterMeasure S).toReal ≤ 6 * Real.exp (-2) ∧
      6 * Real.exp (-2) < 1 := by
  intro p y x S
  have hdp := differentiallyPrivate_randomizedResponseSurveyLaw (p := p) (by norm_num [p])
    (by norm_num [p]) 100 (hammingAdjacent_update y 0 false).symm S
  have hhoeff := PMF.iid_bool_count_far_le (N := 100) (by norm_num) (randomizedResponseLaw p true)
    (ε := 10) (by norm_num)
  have hy : randomizedResponseSurveyLaw p y =
      PMF.pi fun _ : Fin 100 => randomizedResponseLaw p true :=
    PMF.ext fun a => (randomizedResponseSurveyLaw_apply p y a).trans (PMF.pi_apply _ a).symm
  have hlog3 : Real.exp |Real.log ((p : ℝ) / (1 - p))| = 3 := by
    rw [show (p : ℝ) / (1 - p) = 3 by norm_num [p],
      abs_of_nonneg (Real.log_nonneg (by norm_num)), Real.exp_log (by norm_num)]
  rw [add_zero, hlog3, hy] at hdp
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.toOuterMeasure_ne_top _ _)) hdp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto
  have hhoeff' : ((PMF.pi fun _ : Fin 100 => randomizedResponseLaw p true).toOuterMeasure S).toReal
      ≤ 2 * Real.exp (-2) := by
    simpa only [S, Nat.cast_ofNat, show (-2 * (10 : ℝ) ^ 2 / 100 : ℝ) = -2 by norm_num] using hhoeff
  have hexp1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
    linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
  have hexp2 : (6 / 5 : ℝ) ^ 10 ≤ Real.exp 2 := by
    calc (6 / 5 : ℝ) ^ 10 ≤ Real.exp (1 / 5) ^ 10 := by gcongr
      _ = Real.exp 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
  have hlt1 : 6 * Real.exp (-2) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]
    linarith [show (6 : ℝ) < (6 / 5 : ℝ) ^ 10 by norm_num]
  exact ⟨by linarith [hto, hhoeff'], hlt1⟩

/-- Concrete non-vacuous `IsEProcess` witness on `laplaceMeasure`: the two-stage likelihood-ratio
process `E 0 = 1`, `E (t + 1) = laplacePDF 8 2 / laplacePDF 0 2` is a valid e-process under
`laplaceMeasure 0 2`, genuinely crosses `(1 / 10)⁻¹` at `ω = 8`, and transfers via
`laplaceMeasure_eProcess_reject_le` to an explicit `< 1` rejection bound under `laplaceMeasure 1 2`.
-/
theorem laplaceMeasure_likelihoodRatio_eProcess_witness :
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
      { seq := fun t => if t = 0 then ⊥ else inferInstance
        mono' := fun i j hij => by
          dsimp only
          split_ifs with hi hj
          · exact le_rfl
          · exact bot_le
          · omega
          · exact le_rfl
        le' := fun t => by split_ifs <;> simp }
    let E : ℕ → ℝ → ℝ≥0∞ := fun t ω => if t = 0 then 1 else laplacePDF 8 2 ω / laplacePDF 0 2 ω
    IsEProcess ℱ {laplaceMeasure (0 : ℝ) (1 / (1 / 2))} E ∧
      (8 : ℝ) ∈ {ω | ∃ t : ℕ, (ENNReal.ofReal (1 / 10))⁻¹ ≤ E t ω} ∧
      laplaceMeasure (1 : ℝ) (1 / (1 / 2)) {ω | ∃ t : ℕ, (ENNReal.ofReal (1 / 10))⁻¹ ≤ E t ω} ≤
        ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (1 / 10) ∧
      ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (1 / 10) < 1 := by
  intro ℱ E
  have hE : IsEProcess ℱ {laplaceMeasure (0 : ℝ) (1 / (1 / 2))} E := by
    refine isEProcess_of_setLIntegral_le (fun t => ?_) (fun P hP => ?_) (fun P hP n s hs => ?_)
    · cases t with
      | zero => exact measurable_const
      | succ k => exact (measurable_laplacePDF 8 2).div (measurable_laplacePDF 0 2)
    · obtain rfl : P = laplaceMeasure 0 (1 / (1 / 2)) := Set.mem_singleton_iff.mp hP
      simp only [E, ↓reduceIte, lintegral_const, one_mul, measure_univ, le_rfl]
    · obtain rfl : P = laplaceMeasure 0 (1 / (1 / 2)) := Set.mem_singleton_iff.mp hP
      cases n with
      | zero =>
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
        · simp
        · simp only [Measure.restrict_univ, E, Nat.succ_ne_zero, ↓reduceIte,
            lintegral_const, one_mul, measure_univ]
          rw [show (1 / (1 / 2) : ℝ) = 2 by norm_num, laplaceMeasure_of_pos 0 (by norm_num)]
          exact (isEVariable_density_div_of_le (measurable_laplacePDF 0 2)
            (measurable_laplacePDF 0 2) (measurable_laplacePDF 8 2)
            (fun _ => le_rfl) (lintegral_laplacePDF_eq_one 8 (by norm_num)).le).lintegral_le_one
            _ rfl
      | succ k =>
        simp only [E, Nat.succ_ne_zero, ↓reduceIte, le_rfl]
  have hmem : (8 : ℝ) ∈ {ω | ∃ t : ℕ, (ENNReal.ofReal (1 / 10))⁻¹ ≤ E t ω} := by
    refine ⟨1, ?_⟩
    simp only [E, Nat.one_ne_zero, ↓reduceIte, laplacePDF_of_pos _ (by norm_num : (0 : ℝ) < 2)]
    rw [show -|(8 : ℝ) - 8| / 2 = 0 by norm_num, Real.exp_zero, mul_one,
      show -|(8 : ℝ) - 0| / 2 = -4 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := by gcongr
        _ = Real.exp 4 := by
          rw [← Real.exp_natCast_mul]
          norm_num
    rw [show (2 * 2 : ℝ)⁻¹ / ((2 * 2 : ℝ)⁻¹ * Real.exp (-4)) = Real.exp 4 by
      rw [Real.exp_neg]
      field_simp]
    linarith
  have hlt : ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (1 / 10) < 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_le_exp (-(1 / 2) : ℝ)]
    have hle2 : Real.exp (1 / 2) ≤ 2 := by
      rw [Real.exp_neg] at hhalf
      have h := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos (1 / 2))).mp hhalf
      linarith
    linarith
  exact ⟨hE, hmem, laplaceMeasure_eProcess_reject_le hE, hlt⟩

end CslibFrontierTests.Integration.ConcentrationToPrivacy
