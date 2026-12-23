/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.MachineLearning.StatisticalQuery.LowDegree
import CslibFrontier.Privacy.DifferentialPrivacy.AboveThreshold
import CslibFrontier.Privacy.DifferentialPrivacy.AdvancedComposition
import CslibFrontier.Privacy.DifferentialPrivacy.BayesianPrivacy
import CslibFrontier.Privacy.DifferentialPrivacy.Composition
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
import CslibFrontier.Privacy.DifferentialPrivacy.ExponentialMechanism
import CslibFrontier.Privacy.DifferentialPrivacy.FingerprintingLowerBound
import CslibFrontier.Privacy.DifferentialPrivacy.InformationBounds
import CslibFrontier.Privacy.DifferentialPrivacy.Laplace
import CslibFrontier.Privacy.DifferentialPrivacy.LocalSensitivity
import CslibFrontier.Privacy.DifferentialPrivacy.PackingCharacterization
import CslibFrontier.Privacy.DifferentialPrivacy.PrivatePAC
import CslibFrontier.Privacy.DifferentialPrivacy.PrivateSQ
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Privacy.DifferentialPrivacy.SmallUniverse
import CslibFrontier.Privacy.DifferentialPrivacy.StabilityHistogram
import CslibFrontierTests.StatisticalQuery
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Differential privacy: instances, non-instances and clients

* A constant mechanism is `(0, 0)`-private; releasing the input bit is `(ε, δ)`-private for no
  `ε` when `δ < 1`, so the definition is not vacuous in either direction.
* Randomized response: its masses, failure of `(1, 0)`-privacy (`1 < ln 3`), group privacy of the
  survey at Hamming distance two, and `k`-fold composition of the survey.
* Hamming adjacency on concrete datasets, in both directions.
* The count query `x ↦ #{i | x i}` has sensitivity one for Hamming adjacency, so the geometric
  and discrete Laplace mechanisms make it private.
* The two-sided geometric distribution with ratio `1/2`: the mass of `0` is `1/3`, and the
  two-sided tail at `1` is `2/3 = 1 - 1/3`, consistent with the mass of `0`.
* Global sensitivity examples ([Vadhan2016, §1.5, p. 8]): pointwise maximum (`Sensitivity.sup'`),
  distance to a nonempty set (`sensitivity_sInf_hammingDist`), and `[0, 1]`-valued empirical average
  (`sensitivity_average_unit`), each with tightness witnesses.
* Continuous Laplace mechanism on `ℝ` ([Vadhan2016, Definition 1.2 & Theorem 1.3, p. 8]):
  `PairwiseClose` guessing bound, and failure when `σ = 0`, `B < GS_q`, `B < 0`, or `β = 0`.
-/

namespace CslibFrontierTests.Privacy.DifferentialPrivacy

open Cslib Cslib.Privacy
open scoped ENNReal

/-! ### The definition is not vacuous -/

/-- A mechanism ignoring its input is `(0, 0)`-private for every adjacency relation. -/
example {D R : Type} (Adj : D → D → Prop) (p : PMF R) :
    DifferentiallyPrivate Adj (fun _ => p) 0 0 :=
  DifferentiallyPrivate.of_apply_le fun _ _ _ r => by simp

/-- A failure probability of one cannot serve as a meaningful guarantee. -/
example (ε : ℝ) :
    ¬ DifferentiallyPrivateWithValidBudget (fun _ _ => True) (fun b : Bool => PMF.pure b) ε 1 :=
  fun h => (lt_irrefl _) h.delta_lt_one

/-- A negative privacy loss is rejected even for a constant mechanism. -/
example : ¬ DifferentiallyPrivateWithValidBudget (fun _ _ => True)
    (fun _ : Bool => PMF.pure ()) (-1) (1 / 2) :=
  fun h => (by norm_num : ¬ (0 : ℝ) ≤ -1) h.epsilon_nonneg

/-- Missing respondents and fair coins both make debiasing undefined. -/
example :
    randomizedResponseEstimator? 1 (fun _ : Fin 0 => false) = none ∧
    randomizedResponseEstimator? ⟨1 / 2, by norm_num, by norm_num⟩
      (fun _ : Fin 1 => true) = none := by
  simp [randomizedResponseEstimator?]

/-- Releasing the input bit is `(ε, δ)`-private for no `ε` when `δ < 1`. -/
example (ε : ℝ) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ DifferentiallyPrivate (fun _ _ => True) (fun b : Bool => PMF.pure b) ε δ := by
  intro h
  have := h (x := true) (y := false) trivial {true}
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, ite_true, Bool.false_eq_true,
    ite_false, mul_zero, zero_add] at this
  exact absurd hδ (not_lt.mpr this)

/-! ### Randomized response -/

example : ProbComp.eval (randomizedResponse true) true = 3 / 4 := by
  rw [eval_randomizedResponse_apply]; rfl

example : ProbComp.eval (randomizedResponse true) false = 1 / 4 := by
  rw [eval_randomizedResponse_apply]; rfl

/-- Randomized response is not `(1, 0)`-private, since `1 < ln 3`. -/
example :
    ¬ DifferentiallyPrivate (fun _ _ => True)
      (fun truth => ProbComp.eval (randomizedResponse truth)) 1 0 := by
  rw [differentiallyPrivate_randomizedResponse_iff, not_le, Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_three

/-- Group privacy: the survey is `(2 ln 3, 0)`-private for datasets differing in two rows. -/
example (n : ℕ) :
    DifferentiallyPrivate (fun x y : Fin n → Bool => hammingDist x y ≤ 2)
      (fun x => ProbComp.eval (randomizedResponseSurvey x)) (2 * Real.log 3) 0 := by
  exact_mod_cast (differentiallyPrivate_randomizedResponseSurvey n).hammingDist_le_of_pure 2

/-- Running the survey `k` times, non-adaptively, is `(k ln 3, 0)`-private. -/
example (n k : ℕ) :
    DifferentiallyPrivate HammingAdjacent
      (adaptiveComposition (fun _ x => ProbComp.eval (randomizedResponseSurvey (n := n) x)) k)
      (k * Real.log 3) 0 := by
  have := DifferentiallyPrivate.adaptiveComposition (ε := fun _ => Real.log 3) (δ := fun _ => 0)
    (M := fun (_ : List (Fin n → Bool)) x => ProbComp.eval (randomizedResponseSurvey x))
    (fun _ => differentiallyPrivate_randomizedResponseSurvey n) k
  simpa using this

/-- The expected number of "Yes" answers when one of two respondents has true answer "Yes". -/
example :
    ∑ answers, (ProbComp.eval (randomizedResponseSurvey ![true, false]) answers).toReal *
        (Finset.univ.filter fun i => answers i = true).card = 1 := by
  have hcard : (Finset.univ.filter fun i => (![true, false] : Fin 2 → Bool) i = true).card = 1 := by
    decide
  rw [sum_eval_randomizedResponseSurvey_mul_card, hcard]
  norm_num

/-- Deterministic boundary endpoints `p = 0` and `p = 1` are not `(ε, 0)`-private for any `ε`. -/
example (ε : ℝ) :
    ¬ DifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw 0) ε 0 ∧
    ¬ DifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw 1) ε 0 := by
  constructor <;> intro h
  · have hle := DifferentiallyPrivate.iff_apply_le.mp h (x := true) (y := false) trivial false
    simp only [randomizedResponseLaw_apply, Bool.false_eq_true, ↓reduceIte,
      Set.Icc.coe_zero, sub_zero, ENNReal.ofReal_one, ENNReal.ofReal_zero, mul_zero,
      nonpos_iff_eq_zero, one_ne_zero] at hle
  · have hle := DifferentiallyPrivate.iff_apply_le.mp h (x := true) (y := false) trivial true
    simp only [randomizedResponseLaw_apply, Bool.true_eq_false, ↓reduceIte,
      Set.Icc.coe_one, sub_self, ENNReal.ofReal_one, ENNReal.ofReal_zero, mul_zero,
      nonpos_iff_eq_zero, one_ne_zero] at hle

/-- Fair-coin randomized response (`p = 1 / 2`) is `(ε, 0)`-private exactly when `0 ≤ ε`. -/
example (ε : ℝ) :
    DifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw ⟨1 / 2, by norm_num, by norm_num⟩) ε 0 ↔ 0 ≤ ε := by
  rw [differentiallyPrivate_randomizedResponseLaw_iff (by norm_num) (by norm_num)]
  norm_num

/-- Symmetry below `1 / 2`: `p = 1 / 4` has the same pure privacy parameter `ln 3` as `p = 3 / 4`,
and its debiased estimator is still unbiased despite negative bias `2p - 1 = -1 / 2`. -/
example {n : ℕ} (hn : n ≠ 0) (x : Fin n → Bool) :
    DifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw ⟨1 / 4, by norm_num, by norm_num⟩) (Real.log 3) 0 ∧
    ∑ answers, (randomizedResponseSurveyLaw ⟨1 / 4, by norm_num, by norm_num⟩ x answers).toReal *
        randomizedResponseEstimator ⟨1 / 4, by norm_num, by norm_num⟩ answers =
      (Finset.univ.filter fun i => x i = true).card / n := by
  refine ⟨?_, sum_randomizedResponseSurveyLaw_mul_estimator (by norm_num) hn x⟩
  rw [differentiallyPrivate_randomizedResponseLaw_iff (by norm_num) (by norm_num)]
  have h : |Real.log ((1 / 4 : ℝ) / (1 - 1 / 4))| = Real.log 3 := by
    rw [show (1 / 4 : ℝ) / (1 - 1 / 4) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv, abs_neg,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
  exact h.le

/-- Logistic parameterization `p = exp ε / (1 + exp ε)` gives exact `(ε, 0)`-DP for `0 ≤ ε`. -/
example {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw ⟨Real.exp ε / (1 + Real.exp ε),
        by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩) ε 0 := by
  have h1 : 0 < Real.exp ε / (1 + Real.exp ε) := by positivity
  have h2 : Real.exp ε / (1 + Real.exp ε) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [differentiallyPrivate_randomizedResponseLaw_iff h1 h2]
  have hdiv : (Real.exp ε / (1 + Real.exp ε)) / (1 - Real.exp ε / (1 + Real.exp ε)) =
      Real.exp ε := by
    have hden : (1 : ℝ) + Real.exp ε ≠ 0 := by positivity
    rw [show (1 : ℝ) - Real.exp ε / (1 + Real.exp ε) = 1 / (1 + Real.exp ε) by
      field_simp; ring, div_div_div_cancel_right₀ hden, div_one]
  rw [hdiv, Real.log_exp, abs_of_nonneg hε]

/-- Vadhan §1.5 linear-bias client: `p = (1 + 1 / 4) / 2` gives `(1, 0)`-DP and
`√(ln (2 / β) / (2 n)) / (1 / 4)` accuracy under `HammingAdjacent`. -/
example {n : ℕ} (hn : n ≠ 0) (x : Fin n → Bool) {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) :
    DifferentiallyPrivate HammingAdjacent
      (randomizedResponseSurveyLaw ⟨(1 + (1 / 4 : ℝ)) / 2, by norm_num, by norm_num⟩ (n := n))
      1 0 ∧
    (randomizedResponseSurveyLaw ⟨(1 + (1 / 4 : ℝ)) / 2, by norm_num, by norm_num⟩ x).toOuterMeasure
        {answers | Real.sqrt (Real.log (2 / β) / (2 * n)) / (1 / 4) ≤
          |randomizedResponseEstimator ⟨(1 + (1 / 4 : ℝ)) / 2, by norm_num, by norm_num⟩ answers -
            (Finset.univ.filter fun i => x i = true).card / n|} ≤
      ENNReal.ofReal β :=
  ⟨by simpa only [show (4 : ℝ) * (1 / 4) = 1 by norm_num] using
      differentiallyPrivate_randomizedResponseSurveyLaw_half_add_linear (ε := 1 / 4)
        (by norm_num) (by norm_num) n,
    randomizedResponseSurveyLaw_half_add_toOuterMeasure_estimator_ge_sqrt (ε := 1 / 4)
      (by norm_num) (by norm_num) hn x hβ hβ2⟩

/-! ### Hamming adjacency -/

example : HammingAdjacent ![0, 1, 2] ![0, 5, 2] := by
  rw [hammingAdjacent_iff_hammingDist_le_one]; decide

example : ¬ HammingAdjacent ![0, 1] ![1, 0] := by
  rw [hammingAdjacent_iff_hammingDist_le_one]; decide

/-! ### Count queries under the geometric and discrete Laplace mechanisms -/

/-- The number of `true` rows. -/
def countTrue {n : ℕ} (x : Fin n → Bool) : ℤ := ∑ j, if x j = true then 1 else 0

/-- The count query has sensitivity one for Hamming adjacency. -/
theorem sensitivity_countTrue {n : ℕ} :
    Sensitivity HammingAdjacent (fun x : Fin n → Bool => (countTrue x : ℝ)) 1 := by
  intro x y h
  by_cases hxy : x = y
  · subst hxy; simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have key (j : Fin n) (hj : j ≠ i) : x j = y j := by
    by_contra hne
    exact hj (h hne hi)
  have hdiff : (countTrue x : ℝ) - countTrue y =
      (if x i = true then 1 else 0) - (if y i = true then 1 else 0) := by
    simp only [countTrue, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hj
      rw [key j hj, sub_self]
    · simp
  rw [hdiff]
  cases x i <;> cases y i <;> norm_num

/-- The `α`-geometric mechanism on the count query is `(ln α⁻¹, 0)`-private. -/
example {n : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    DifferentiallyPrivate HammingAdjacent
      (addNoise (countTrue (n := n)) (twoSidedGeometric α h0.le h1)) (Real.log α⁻¹) 0 := by
  simpa using differentiallyPrivate_addNoise_twoSidedGeometric sensitivity_countTrue h0 h1

/-- Discrete Laplace noise of scale `1 / ε` makes the count query `(ε, 0)`-private. -/
example {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (addNoise (countTrue (n := n)) (discreteLaplace (1 / ε) (by positivity))) ε 0 :=
  differentiallyPrivate_addNoise_discreteLaplace one_pos sensitivity_countTrue hε

/-! ### The two-sided geometric distribution with ratio `1/2` -/

example : twoSidedGeometric (1 / 2) (by norm_num) (by norm_num) 0 = ENNReal.ofReal (1 / 3) := by
  rw [twoSidedGeometric_apply]; norm_num

example :
    (twoSidedGeometric (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure {z | 1 ≤ z.natAbs} =
      ENNReal.ofReal (2 / 3) := by
  rw [twoSidedGeometric_toOuterMeasure_le_natAbs _ _ one_ne_zero]; norm_num

example :
    (twoSidedGeometric (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure (Set.Ici 0) =
      ENNReal.ofReal (2 / 3) := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, twoSidedGeometric_toOuterMeasure_Ici]; norm_num

/-- A feasible unnormalized fingerprinting regime. A single marginal over 576 rows with
discrete Laplace noise of scale two meets the privacy and accuracy premises at error 48. -/
example : ∃ M : (Fin 576 → Unit → Bool) → PMF (Unit → ℝ),
    DifferentiallyPrivate HammingAdjacent M (1 / 2) 0 ∧
    (∀ x j, ENNReal.ofReal (1 - 1 / 12) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ 48}) ∧
    Real.sqrt (Fintype.card Unit : ℝ) ≤ 36 * (12 * 48 + 1) * (1 / 2) := by
  let noise := discreteLaplace (1 / (1 / 2)) (by norm_num)
  let project (x : Fin 576 → Unit → Bool) := fun i => x i ()
  let M : (Fin 576 → Unit → Bool) → PMF (Unit → ℝ) := fun x =>
    (addNoise countTrue noise (project x)).map fun (z : ℤ) (_ : Unit) => (z : ℝ)
  have hdp : DifferentiallyPrivate HammingAdjacent M (1 / 2) 0 := by
    have h := differentiallyPrivate_addNoise_discreteLaplace one_pos
      (sensitivity_countTrue (n := 576)) (ε := 1 / 2) (by norm_num)
    simpa only [M, noise, Function.comp_def] using!
      (h.comp (Adj' := HammingAdjacent) project (fun _ _ hxy _ hi _ hj =>
        hxy (fun e => hi (congrFun e ())) (fun e => hj (congrFun e ())))).map
        (fun z : ℤ => fun _ : Unit => (z : ℝ))
  have hacc : ∀ x j, ENNReal.ofReal (1 - 1 / 12) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ 48} := by
    intro x j
    cases j
    have he : noise.toOuterMeasure {z | 48 < |(z : ℝ)|} ≤ ENNReal.ofReal (1 / 12) := by
      refine (discreteLaplace_toOuterMeasure_lt_abs_le (1 / (1 / 2)) (by norm_num)
        (a := 48) (by norm_num)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (48 / (1 / (1 / 2)))]
    have heq : (countTrue (project x) : ℝ) = oneWayMarginals x () := by
      simp only [oneWayMarginals_apply, countTrue, Finset.sum_boole]
      norm_cast
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
    rw [show M x = noise.map (fun z (_ : Unit) => ((countTrue (project x) + z : ℤ) : ℝ)) by
      simp only [M, addNoise, PMF.map_comp, Function.comp_def]]
    rw [PMF.toOuterMeasure_map_apply]
    refine (Probability.PMF.one_sub_le_toOuterMeasure_compl noise _ he).trans
      (noise.toOuterMeasure.mono fun z hz => ?_)
    simpa [heq] using hz
  exact ⟨M, hdp, hacc, hdp.sqrt_card_le_of_oneWayMarginals_unnormalized (E := 48) (β := 1 / 12)
    (by norm_num) (by norm_num) ENNReal.zero_ne_top (by norm_num) (by norm_num)
    le_rfl (by norm_num) hacc⟩

/-! ### Sensitivity examples (Vadhan 2016, §1.5, p. 8) -/

/-- Pointwise maximum of count queries with sensitivities `1` and `2` has sensitivity `2`, and
this bound is tight on `n = 2`. -/
example :
    let q := fun x : Fin 2 → Bool =>
      ({(0 : Fin 2), 1} : Finset (Fin 2)).sup' ⟨0, by simp⟩
        (fun i => if i = 0 then (countTrue x : ℝ) else 2 * (countTrue x : ℝ))
    Sensitivity HammingAdjacent q 2 ∧
      HammingAdjacent ![true, false] ![true, true] ∧
      |q ![true, false] - q ![true, true]| = 2 := by
  refine ⟨?_, by rw [hammingAdjacent_iff_hammingDist_le_one]; decide, ?_⟩
  · refine (Sensitivity.sup' ⟨0, by simp⟩
        (Δ := fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2) fun i _ => ?_).mono
        (by simp [Finset.sup'_insert, Finset.sup'_singleton])
    fin_cases i
    · simpa using sensitivity_countTrue (n := 2)
    · intro x y hxy
      have h := sensitivity_countTrue (n := 2) hxy
      dsimp only
      simp only [show (⟨1, by decide⟩ : Fin 2) ≠ 0 by decide, ite_false]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
      linarith
  · have h1 : countTrue ![true, false] = 1 := by decide
    have h2 : countTrue ![true, true] = 2 := by decide
    simp [Finset.sup'_insert, Finset.sup'_singleton, h1, h2]
    norm_num

/-- Distance to the nonempty Hamming code `H = {![true, true], ![false, false]}` has sensitivity
at most `1` under `HammingAdjacent`, realized by adjacent `![true, false]` (distance `1`) and
`![false, false]` (distance `0`). -/
example :
    let H : Set (Fin 2 → Bool) := {![true, true], ![false, false]}
    let q := fun x : Fin 2 → Bool => ((sInf ((fun z => hammingDist x z) '' H) : ℕ) : ℝ)
    Sensitivity HammingAdjacent q 1 ∧
      HammingAdjacent (![true, false] : Fin 2 → Bool) ![false, false] ∧
      |q ![true, false] - q ![false, false]| = 1 := by
  refine ⟨sensitivity_sInf_hammingDist ⟨![true, true], by simp⟩, ?_, ?_⟩
  · intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp_all
  · have hs1 : sInf ((fun z => hammingDist (![true, false] : Fin 2 → Bool) z) ''
        ({![true, true], ![false, false]} : Set (Fin 2 → Bool))) = 1 := by
      have hd11 : hammingDist (![true, false] : Fin 2 → Bool) ![true, true] = 1 := by
        simp [hammingDist, Fin.univ_succ, Finset.filter_insert, Finset.filter_singleton]
      have hd10 : hammingDist (![true, false] : Fin 2 → Bool) ![false, false] = 1 := by
        simp [hammingDist, Fin.univ_succ, Finset.filter_insert, Finset.filter_singleton]
      refine le_antisymm (Nat.sInf_le ⟨![true, true], by simp, hd11⟩)
        (le_csInf ⟨1, ⟨![true, true], by simp, hd11⟩⟩ ?_)
      rintro k ⟨z, hz, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hd11.ge
      · exact hd10.ge
    have hs0 : sInf ((fun z => hammingDist (![false, false] : Fin 2 → Bool) z) ''
        ({![true, true], ![false, false]} : Set (Fin 2 → Bool))) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨![false, false], by simp, hammingDist_self _⟩)
    dsimp only
    rw [hs1, hs0]
    norm_num

/-- Empirical average of a `[0, 1]`-valued row predicate over `Fin 3 → Bool` has sensitivity at
most `1 / 3` under `HammingAdjacent`, realized when flipping one row. -/
example :
    let q := fun x : Fin 3 → Bool =>
      (Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ i, (if x i then (1 : ℝ) else 0)
    Sensitivity HammingAdjacent q (1 / Fintype.card (Fin 3)) ∧
      HammingAdjacent ![false, false, false] ![true, false, false] ∧
      |q ![false, false, false] - q ![true, false, false]| = 1 / 3 := by
  refine ⟨sensitivity_average_unit (f := fun b : Bool => if b then (1 : ℝ) else 0)
      (fun b => by cases b <;> norm_num) (fun b => by cases b <;> norm_num),
    by rw [hammingAdjacent_iff_hammingDist_le_one]; decide, ?_⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Bool.false_eq_true, ite_false, ite_true]
  norm_num

/-! ### Continuous Laplace mechanism on ℝ (Vadhan 2016, Def 1.2 & Thm 1.3) -/

/-- Guessing bound via `PairwiseClose`: two secrets `{0, 1}` with query difference `1` released
with `Lap(1 / ε)` are `(ε, 0)`-pairwise close and bound uniform secret guessing by
`q * exp ε / 2`. -/
example {ε : ℝ} (hε : 0 < ε) {g : ℝ → Finset (Fin 2)}
    (hg : ∀ s, MeasurableSet {o | s ∈ g o}) {q : ℕ} (hq : ∀ o, (g o).card ≤ q) :
    ∑ s : Fin 2, (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ *
        laplaceMeasure (s : ℝ) (1 / ε) {o | s ∈ g o} ≤
      q * ENNReal.ofReal (Real.exp ε) / Fintype.card (Fin 2) + 0 := by
  have hsens : Sensitivity (fun _ _ : Fin 2 => True) (fun s : Fin 2 => (s : ℝ)) 1 := by
    intro x y _
    fin_cases x <;> fin_cases y <;> norm_num
  exact (pairwiseClose_laplaceMeasure hsens hε).sum_inv_card_mul_measure_mem_le hg hq

/-- Zero scale `σ = 0` (refuting `ε = 0` via `1 / 0 = 0`, and `0 < σ` in
`laplaceMeasure_apply_le`) fails `(ε, 0)`-privacy for a sensitivity-`1` query. -/
example (ε : ℝ) :
    ¬ ∀ ⦃x y : Bool⦄, (fun _ _ => True) x y → ∀ S : Set ℝ,
      laplaceMeasure (if x then (1 : ℝ) else 0) 0 S ≤
        ENNReal.ofReal (Real.exp ε) * laplaceMeasure (if y then (1 : ℝ) else 0) 0 S := by
  intro h
  have h1 := h (x := true) (y := false) trivial {1}
  simp only [ite_true, Bool.false_eq_true, ite_false, laplaceMeasure_of_nonpos _ le_rfl] at h1
  rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton 1),
    MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton 1)] at h1
  simp at h1

/-- Under-scaled noise (`B = 1 / 4 < 1` at `ε = 1`) fails `1`-DP on a sensitivity-`1` query. -/
example :
    ¬ ∀ ⦃x y : Bool⦄, (fun _ _ => True) x y → ∀ S : Set ℝ,
      laplaceMeasure (if x then (1 : ℝ) else 0) (1 / 4) S ≤
        ENNReal.ofReal (Real.exp 1) * laplaceMeasure (if y then (1 : ℝ) else 0) (1 / 4) S := by
  intro h
  set S : Set ℝ := {z | |z - 1| ≤ 1 / 4}
  have hfail := h (x := true) (y := false) trivial S
  simp only [ite_true, Bool.false_eq_true, ite_false] at hfail
  have hcompl : (laplaceMeasure 1 (1 / 4)) S = 1 - ENNReal.ofReal (Real.exp (-1)) := by
    have hcomp : Sᶜ = {z : ℝ | 1 / 4 < |z - 1|} := by
      ext z
      simp [S]
    have hmeas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    have hadd := MeasureTheory.measure_add_measure_compl (μ := laplaceMeasure 1 (1 / 4)) hmeas
    rw [MeasureTheory.measure_univ, hcomp] at hadd
    have htail : laplaceMeasure 1 (1 / 4) {z | 1 / 4 < |z - 1|} =
        ENNReal.ofReal (Real.exp (-1)) := by
      simpa [show -(1 / 4 : ℝ) / (1 / 4) = -1 by norm_num] using
        laplaceMeasure_abs_sub_gt 1 (σ := 1 / 4) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [htail] at hadd
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd
  have hsub : S ⊆ {z : ℝ | 1 / 2 < |z - 0|} := fun z hz => by
    simp only [S, Set.mem_ofPred_eq, sub_zero] at hz ⊢
    have h1 : 3 / 4 ≤ z := by linarith [(abs_le.mp hz).1]
    have h2 : 1 / 2 < z := by linarith
    exact lt_of_lt_of_le h2 (le_abs_self z)
  have h0 : laplaceMeasure 0 (1 / 4) S ≤ ENNReal.ofReal (Real.exp (-2)) := by
    refine (MeasureTheory.measure_mono hsub).trans_eq ?_
    simpa [show -(2⁻¹ * (4 : ℝ)) = -2 by norm_num] using
      laplaceMeasure_abs_sub_gt 0 (σ := 1 / 4) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hineq : 1 - ENNReal.ofReal (Real.exp (-1)) ≤
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-2)) :=
    hcompl ▸ hfail.trans (mul_le_mul_right h0 _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, ← Real.exp_add,
    show (1 : ℝ) + (-2 : ℝ) = -1 by norm_num,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos (-1)).le] at hineq
  have hineqR := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos (-1)).le).mp hineq
  have hexp : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have : 1 ≤ 2 * Real.exp (-1) := by linarith
  have : Real.exp 1 ≤ 2 := by
    calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
      _ ≤ Real.exp 1 * (2 * Real.exp (-1)) := mul_le_mul_of_nonneg_left this (Real.exp_pos 1).le
      _ = 2 * (Real.exp 1 * Real.exp (-1)) := by ring
      _ = 2 := by rw [← Real.exp_add]; norm_num
  linarith

/-- Negative sensitivity bound `B = -1` violates `laplaceMeasure_accuracy` at `ε = 1`, `β = 1 / 2`,
refuting any attempt to drop `0 ≤ B`. -/
example :
    ¬ laplaceMeasure 0 ((-1 : ℝ) / 1) {z | (-1 : ℝ) / 1 * Real.log (1 / (1 / 2)) < |z - 0|} ≤
      ENNReal.ofReal (1 / 2) := by
  rw [show (-1 : ℝ) / 1 = -1 by norm_num, laplaceMeasure_of_nonpos _ (by norm_num)]
  have hmem : (0 : ℝ) ∈ {z : ℝ | -1 * Real.log (1 / (1 / 2)) < |z - 0|} := by
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, one_div, inv_inv, neg_mul, one_mul,
      Left.neg_neg_iff]
    exact Real.log_pos (by norm_num)
  rw [MeasureTheory.Measure.dirac_apply' _ (by measurability), Set.indicator_of_mem hmem]
  norm_num

/-- Zero failure budget `β = 0` violates the accuracy inequality because `Real.log (1 / 0) = 0`. -/
example :
    ¬ laplaceMeasure 0 1 {z | 1 * Real.log (1 / 0) < |z - 0|} ≤ ENNReal.ofReal 0 := by
  rw [show {z : ℝ | 1 * Real.log (1 / 0) < |z - 0|} = {z | 0 < |z - 0|} by
    simp [Real.log_zero], laplaceMeasure_abs_sub_gt 0 one_pos le_rfl]
  norm_num

end CslibFrontierTests.Privacy.DifferentialPrivacy

/-!
# Exponential mechanism, AboveThreshold and Sparse: instances and clients

* The exponential mechanism on a count-valued utility is private, and in Dwork and Roth's
  "best of two" example (Example 3.6) it returns the wrong condition with probability at most
  `2 exp (-c ε / 2)`.
* AboveThreshold and Sparse with discrete Laplace noise on count queries are `(ε, 0)`-private,
  however many queries are asked, for Sparse also on an adaptively chosen stream.
* AboveThreshold on no queries reports nothing; the accuracy condition holds and fails on concrete
  answers.
* The full accuracy statement of [DworkRoth2014, Theorem 3.24] for discrete noise, on two answers
  with the first far below threshold.
-/

namespace CslibFrontierTests.Privacy.SparseVector

open Cslib Cslib.Privacy CslibFrontierTests.Privacy.DifferentialPrivacy
open scoped ENNReal

/-! ### The exponential mechanism -/

/-- Selecting a row value by a count utility: utility `#{i | x i = b}` has sensitivity one. -/
noncomputable def countUtility {n : ℕ} (x : Fin n → Bool) (b : Bool) : ℝ :=
  countTrue (fun i => x i == b)

example {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate HammingAdjacent (exponentialMechanism (countUtility (n := n)) 1 ε) ε 0 :=
  differentiallyPrivate_exponentialMechanism one_pos hε fun x y h b => by
    refine sensitivity_countTrue fun i hi j hj => h (fun hxy => hi ?_) (fun hxy => hj ?_)
    · simp only [hxy]
    · simp only [hxy]

/-- Dwork and Roth's "best of two" (Example 3.6): with counts `0` for condition `A` (`false`) and
`c` for `B` (`true`), utility the count and `Δ = 1`, the exponential mechanism outputs the wrong
condition `A` with probability at most `2 exp (-c ε / 2)`. (Dwork and Roth take `c > 0`; the bound
holds for every `c`.) -/
example {c ε : ℝ} (hε : 0 < ε) :
    (exponentialMechanism (fun (_ : Unit) (b : Bool) => if b then c else 0) 1 ε ()).toOuterMeasure
        {false} ≤ ENNReal.ofReal (2 * Real.exp (-(c * ε / 2))) := by
  set u : Unit → Bool → ℝ := fun _ b => if b then c else 0
  have hopt : c ≤ optUtility u () := le_optUtility u () true
  have h := exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card (u := u) one_pos hε ()
    (c * ε / 2 - Real.log 2)
  have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
  rw [hcard] at h
  have hexp : Real.exp (-(c * ε / 2 - Real.log 2)) = 2 * Real.exp (-(c * ε / 2)) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos]
  rw [hexp] at h
  refine le_trans (MeasureTheory.measure_mono fun b hb => ?_) h
  rw [Set.mem_singleton_iff] at hb
  subst hb
  simp only [Set.mem_ofPred_eq, u, Bool.false_eq_true, ↓reduceIte]
  have : 2 * 1 / ε * (Real.log 2 + (c * ε / 2 - Real.log 2)) = c := by field_simp; ring
  linarith

/-! ### AboveThreshold and Sparse on count queries -/

/-- AboveThreshold with discrete Laplace noise on any list of count queries is `(ε, 0)`-private. -/
example {n : ℕ} (qs : List ((Fin n → Bool) → ℝ))
    (hqs : ∀ q ∈ qs, Sensitivity HammingAdjacent q 1) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (aboveThresholdMechanism (discreteLaplace (2 * (1 : ℕ) / ε) (by positivity))
        (discreteLaplace (4 * (1 : ℕ) / ε) (by positivity)) T qs) ε 0 :=
  differentiallyPrivate_aboveThreshold_discreteLaplace one_pos (by exact_mod_cast hqs) hε

/-- Two copies of the count query: the privacy cost does not double. -/
example {n : ℕ} (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (aboveThresholdMechanism (discreteLaplace (2 * (1 : ℕ) / ε) (by positivity))
        (discreteLaplace (4 * (1 : ℕ) / ε) (by positivity)) T
        [fun x => (countTrue (n := n) x : ℝ), fun x => (countTrue (n := n) x : ℝ)]) ε 0 :=
  differentiallyPrivate_aboveThreshold_discreteLaplace one_pos
    (fun q hq x y h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;>
        simpa only [Nat.cast_one] using sensitivity_countTrue h) hε

/-- Sparse with cutoff `2` on a fixed stream of count queries is `(ε, 0)`-private. -/
example {n : ℕ} (qs : List ((Fin n → Bool) → ℝ))
    (hqs : ∀ q ∈ qs, Sensitivity HammingAdjacent q 1) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (sparse (discreteLaplace (2 * (2 : ℕ) * (1 : ℕ) / ε) (by positivity))
        (discreteLaplace (4 * (2 : ℕ) * (1 : ℕ) / ε) (by positivity)) T (sparseStream qs) 2) ε 0 :=
  differentiallyPrivate_sparse_sparseStream_discreteLaplace one_pos (by exact_mod_cast hqs)
    two_pos hε

/-- Each round asks two consecutive shifts of the count, starting at the index the
previous round reported. The round's query depends on the transcript, and Sparse with cutoff `3`
stays `(ε, 0)`-private. -/
noncomputable def shiftedCount {n : ℕ} (history : List (Option ℕ)) :
    List ((Fin n → Bool) → ℝ) :=
  [fun x => (countTrue x : ℝ) + ((history.head?.bind id).getD 0 : ℕ),
   fun x => (countTrue x : ℝ) + (((history.head?.bind id).getD 0 : ℕ) + 1 : ℕ)]

/-- With zero noise and threshold one both reports are reachable. Their next queries differ. -/
example :
    aboveThresholdMechanism (PMF.pure 0) (PMF.pure 0) 1 (shiftedCount [])
      (fun _ : Fin 1 => true) = PMF.pure (some 0) ∧
    aboveThresholdMechanism (PMF.pure 0) (PMF.pure 0) 1 (shiftedCount [])
      (fun _ : Fin 1 => false) = PMF.pure (some 1) ∧
    shiftedCount (n := 1) [some 0] ≠ shiftedCount [some 1] := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [aboveThresholdMechanism, shiftedCount, countTrue, aboveThreshold, aboveThresholdAux]
  · norm_num [aboveThresholdMechanism, shiftedCount, countTrue, aboveThreshold, aboveThresholdAux]
  · intro h
    have := congrArg (fun fs : List ((Fin 1 → Bool) → ℝ) => fs.map (fun f => f (fun _ => false))) h
    norm_num [shiftedCount] at this

example {n : ℕ} (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (sparse (discreteLaplace (2 * (3 : ℕ) * (1 : ℕ) / ε) (by positivity))
        (discreteLaplace (4 * (3 : ℕ) * (1 : ℕ) / ε) (by positivity)) T (shiftedCount (n := n))
        3) ε 0 :=
  differentiallyPrivate_sparse_discreteLaplace one_pos
    (fun history q hq x y h => by
      simp only [shiftedCount, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;>
        simpa only [add_sub_add_right_eq_sub, Nat.cast_one] using sensitivity_countTrue h)
    (by norm_num) hε

/-! ### Concrete behaviour and the accuracy condition -/

/-- On no queries, AboveThreshold reports nothing. -/
example (ρ ν : PMF ℤ) (T : ℝ) : aboveThreshold ρ ν T [] = PMF.pure none := by
  simp [aboveThreshold, aboveThresholdAux]

/-- A proposed restart after exhaustion is ignored. -/
example :
    sparse (PMF.pure 0) (PMF.pure 0) 0
      (fun h => if h = [] then [] else [fun _ : Unit => 1]) 2 () = PMF.pure [none, none] := by
  simp [sparse, adaptiveComposition, sparseQueries, aboveThresholdMechanism, aboveThreshold,
    aboveThresholdAux, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]

/-- No reported index may equal or exceed the stream length. -/
example : ¬ ThresholdAccurate 4 1 [] (some 0) ∧
    ¬ ThresholdAccurate 4 1 [0] (some 1) ∧ ¬ ThresholdAccurate 4 1 [0] (some 99) := by
  simp [ThresholdAccurate]

/-- Reporting the second of the answers `0, 7` against `T = 4` is `1`-accurate. -/
example : ThresholdAccurate 4 1 [0, 7] (some 1) := by
  simp only [ThresholdAccurate]; norm_num

/-- Reporting the first answer `0` against `T = 4` is not `1`-accurate. -/
example : ¬ ThresholdAccurate 4 1 [0, 7] (some 0) := by
  simp only [ThresholdAccurate]; norm_num

/-- Reporting nothing on the answers `0, 7` against `T = 4` is not `1`-accurate, since
`7 > 4 + 1`. -/
example : ¬ ThresholdAccurate 4 1 [0, 7] none := by
  simp only [ThresholdAccurate]; norm_num

/-- The accuracy theorem of [DworkRoth2014, Theorem 3.24] for discrete Laplace noise, on two
answers with the first far below threshold: except with probability `β` the output is accurate
and does not halt at the first answer. -/
example {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1) (T a : ℝ)
    (ha : a < T - 8 * (Real.log (([a, T] : List ℝ).length + 1) + Real.log (2 / β)) / ε) :
    (aboveThreshold (discreteLaplace (2 / ε) (by positivity))
        (discreteLaplace (4 / ε) (by positivity)) T [a, T]).toOuterMeasure
      {o | ¬ (ThresholdAccurate T
          (8 * (Real.log (([a, T] : List ℝ).length + 1) + Real.log (2 / β)) / ε) [a, T] o ∧
        ∀ i, o = some i → ([a, T] : List ℝ).length = i + 1)} ≤ ENNReal.ofReal β :=
  aboveThreshold_discreteLaplace_toOuterMeasure_not_accurate_le hε hβ hβ1 T [a, T]
    fun j hj => by
      have hj0 : j = 0 := by simp only [List.length_cons, List.length_nil] at hj; omega
      subst hj0
      exact ha

end CslibFrontierTests.Privacy.SparseVector

/-!
# De's lower bound over a small universe: instances and edge cases

* The histogram excess ignores the order of the rows: swapping the two rows of a dataset gives
  excess `0` although the Hamming distance is `2`. Two datasets with different histograms have
  positive excess.
* The hypotheses of the Dwork–Roth form are satisfiable: `80` rows over a universe of `33` items,
  `k = 2` and `ε = 1 / 40` (`min (k, d) / ε = 80`).
* A mechanism ignoring its input is `(0, 0)`-private, so the theorem applies to it: for the query
  it provides, some dataset sees noise at least `2 / (1024 ε) = 5 / 64` with probability more than
  `1 / 2`.
-/

namespace CslibFrontierTests.Privacy.SmallUniverse

open Cslib Cslib.Privacy
open scoped ENNReal

/-! ### The histogram excess -/

/-- Swapping the two rows does not change the histogram, so the excess is `0`. -/
example : countExcess (![0, 1] : Fin 2 → Fin 2) ![1, 0] = 0 := by
  have h : (![1, 0] : Fin 2 → Fin 2) = ![0, 1] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [h, countExcess_comp_equiv_right, countExcess_self]

/-- The same two datasets are at Hamming distance `2`. -/
example : hammingDist (![0, 1] : Fin 2 → Fin 2) ![1, 0] = 2 := by decide

/-- One row of `![0, 0]` has no match in `![0, 1]`. -/
example : countExcess (![0, 0] : Fin 2 → Fin 2) ![0, 1] = 1 := by
  rw [countExcess_apply, Fin.sum_univ_two, rowCount_apply, rowCount_apply, rowCount_apply,
    rowCount_apply]
  decide

/-! ### The Dwork–Roth form -/

/-- The hypotheses of `exists_symmetric_query_forall_exists_half_lt` hold for `80` rows over a
universe of `33` items, `k = 2` and `ε = 1 / 40`. -/
example : min ((2 : ℕ) : ℝ) (Fintype.card (Fin 33)) / (1 / 40) ≤ Fintype.card (Fin 80) := by
  simp only [Fintype.card_fin]
  norm_num

/-- For the query `F` provided by the theorem, the constant mechanism `fun _ => PMF.pure 0` sees
noise at least `5 / 64` with probability more than `1 / 2` on some dataset. -/
example : ∃ F : (Fin 80 → Fin 33) → Fin 2 → ℝ,
    (∀ (x : Fin 80 → Fin 33) (σ : Equiv.Perm (Fin 80)), F (x ∘ σ) = F x) ∧
    PointwiseSensitivity HammingAdjacent F 1 ∧
    ∃ x, 2⁻¹ < (PMF.pure (0 : Fin 2 → ℝ)).toOuterMeasure {a | ∃ j, 5 / 64 ≤ |a j - F x j|} := by
  obtain ⟨F, hsymm, hsens, hF⟩ := exists_symmetric_query_forall_exists_half_lt
    (ι := Fin 80) (X := Fin 33) (k := 2) le_rfl (by simp) (ε := 1 / 40) (by norm_num)
    (by norm_num) (by simp only [Fintype.card_fin]; norm_num)
  have hdp : DifferentiallyPrivate HammingAdjacent
      (fun _ : Fin 80 → Fin 33 => PMF.pure (0 : Fin 2 → ℝ)) (1 / 40) 0 :=
    DifferentiallyPrivate.of_apply_le fun _ _ _ r => by
      have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (1 / 40)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by norm_num))
      calc (PMF.pure (0 : Fin 2 → ℝ)) r = 1 * (PMF.pure (0 : Fin 2 → ℝ)) r := (one_mul _).symm
        _ ≤ _ := by gcongr
  obtain ⟨x, hx⟩ := hF _ hdp
  refine ⟨F, hsymm, hsens, x, hx.trans_le ((PMF.pure _).toOuterMeasure.mono fun a ha => ?_)⟩
  obtain ⟨j, hj⟩ := ha
  refine ⟨j, le_of_eq_of_le ?_ hj⟩
  norm_num

/-- The largest admissible `ε = 1 / 18` needs only `36` rows over `33` items for `k = 2`, and the
noise bound is `2 / (1024 / 18) = 9 / 256`. -/
example : ∃ F : (Fin 36 → Fin 33) → Fin 2 → ℝ,
    (∀ (x : Fin 36 → Fin 33) (σ : Equiv.Perm (Fin 36)), F (x ∘ σ) = F x) ∧
    PointwiseSensitivity HammingAdjacent F 1 ∧
    ∀ M : (Fin 36 → Fin 33) → PMF (Fin 2 → ℝ), DifferentiallyPrivate HammingAdjacent M (1 / 18) 0 →
      ∃ x, 2⁻¹ < (M x).toOuterMeasure {a | ∃ j, 9 / 256 ≤ |a j - F x j|} := by
  obtain ⟨F, hsymm, hsens, hF⟩ := exists_symmetric_query_forall_exists_half_lt
    (ι := Fin 36) (X := Fin 33) (k := 2) le_rfl (by simp) (ε := 1 / 18) (by norm_num) le_rfl
    (by simp only [Fintype.card_fin]; norm_num)
  refine ⟨F, hsymm, hsens, fun M hM => ?_⟩
  obtain ⟨x, hx⟩ := hF M hM
  refine ⟨x, hx.trans_le ((M x).toOuterMeasure.mono fun a ha => ?_)⟩
  obtain ⟨j, hj⟩ := ha
  refine ⟨j, le_of_eq_of_le ?_ hj⟩
  norm_num

end CslibFrontierTests.Privacy.SmallUniverse

/-!
# Advanced composition: instances

* `k` nonadaptive rounds of randomized response, in the form of [DworkRoth2014, Theorem 3.20] and in
  the `tanh` form. Since `tanh (ln 3 / 2) = 1 / 2`, the linear term drops from `2 k ln 3` to
  `k ln 3 / 2`.
* A genuinely approximate round: randomized response together with a leak that releases a `true`
  input with probability `δ`. It is `(ln 3, δ)`-private but `(ε, 0)`-private for no `ε` when
  `δ > 0`, and the failure budget for `k` nonadaptive rounds includes an upper bound `k δ`.
* [DworkRoth2014, Corollary 3.21] with `k = 10000`, `δ' = e^{-32}`, `ε₀ = 1`: per-round privacy
  `1 / 1600` gives `(1, 10000 δ + e^{-32})`. Basic composition of the same rounds only gives
  `ε = 10000 / 1600 = 25 / 4`.
* The composition experiment against a randomized adaptive adversary, whose coin decides how it
  maps the challenge bit to a respondent's datum and whose next question depends on the previous
  answer.
-/

namespace CslibFrontierTests.Privacy.AdvancedComposition

open Cslib Cslib.Privacy
open scoped ENNReal

/-- Randomized response as a mechanism on one bit. -/
noncomputable abbrev rr : Bool → PMF Bool := fun truth => ProbComp.eval (randomizedResponse truth)

theorem tanh_log_three_div_two : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  rw [Real.tanh_half_eq_exp_sub_one_div, Real.exp_log (by norm_num)]
  norm_num

/-! ### Randomized response -/

/-- [DworkRoth2014, Theorem 3.20] for `k` rounds of randomized response (`e^{ln 3} - 1 = 2`). -/
example (k : ℕ) {δ' : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) :
    DifferentiallyPrivate (fun _ _ => True) (adaptiveComposition (fun _ : List Bool => rr) k)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * Real.log 3 + k * Real.log 3 * 2)
      (k * 0 + ENNReal.ofReal δ') := by
  have := DifferentiallyPrivate.advancedComposition (fun _ _ _ => trivial)
    (M := fun _ : List Bool => rr) (Real.log_nonneg (by norm_num))
    (fun _ => differentiallyPrivate_randomizedResponse) k hδ' hδ'1
  rw [Real.exp_log (by norm_num)] at this
  exact this.mono (le_of_eq (by ring)) le_rfl

/-- The `tanh` form for randomized response: the linear term is `k ln 3 / 2`. -/
example (k : ℕ) {δ' : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) :
    DifferentiallyPrivate (fun _ _ => True) (adaptiveComposition (fun _ : List Bool => rr) k)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * Real.log 3 + k * Real.log 3 / 2)
      (k * 0 + ENNReal.ofReal δ') := by
  have := DifferentiallyPrivate.advancedComposition_sqrt (fun _ _ _ => trivial)
    (M := fun _ : List Bool => rr) (Real.log_nonneg (by norm_num))
    (fun _ => differentiallyPrivate_randomizedResponse) k hδ' hδ'1
  rw [tanh_log_three_div_two] at this
  exact this.mono (le_of_eq (by ring)) le_rfl

/-! ### A genuinely approximate round -/

/-- A coin showing `true` with probability `δ`. -/
noncomputable def coin (δ : ℝ≥0∞) (hδ : δ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun r => if r then δ else 1 - δ) (by
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    exact add_tsub_cancel_of_le hδ)

/-- Releases a `true` input with probability `δ`, and `false` otherwise. -/
noncomputable def leak (δ : ℝ≥0∞) (hδ : δ ≤ 1) (b : Bool) : PMF Bool :=
  if b then coin δ hδ else PMF.pure false

theorem differentiallyPrivate_leak (δ : ℝ≥0∞) (hδ : δ ≤ 1) :
    DifferentiallyPrivate (fun _ _ => True) (leak δ hδ) 0 δ := by
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y _
  rw [Probability.PMF.hockeyStick_eq_sum]
  cases x <;> cases y <;>
    simp only [leak, coin, Fintype.sum_bool, PMF.ofFintype_apply, PMF.pure_apply, Real.exp_zero,
      ENNReal.ofReal_one, one_mul, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
      tsub_self, add_zero, tsub_zero, zero_tsub, zero_le]
  · rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hδ, zero_add]
  · rw [tsub_eq_zero_of_le tsub_le_self, add_zero]

/-- Randomized response released together with the `δ`-leak of the same bit. -/
noncomputable def leakyRR (δ : ℝ≥0∞) (hδ : δ ≤ 1) (b : Bool) : PMF (Bool × Bool) := do
  let r₁ ← rr b
  let r₂ ← leak δ hδ b
  return (r₁, r₂)

theorem differentiallyPrivate_leakyRR (δ : ℝ≥0∞) (hδ : δ ≤ 1) :
    DifferentiallyPrivate (fun _ _ => True) (leakyRR δ hδ) (Real.log 3) δ := by
  have := differentiallyPrivate_randomizedResponse.prod (differentiallyPrivate_leak δ hδ)
  rw [add_zero, zero_add] at this
  exact this

theorem leakyRR_apply_true_true (δ : ℝ≥0∞) (hδ : δ ≤ 1) (b : Bool) :
    leakyRR δ hδ b (true, true) = rr b true * leak δ hδ b true := by
  simp only [leakyRR, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    PMF.bind_apply, PMF.pure_apply, tsum_bool, Prod.mk.injEq, Bool.true_eq_false, and_false,
    and_true, ite_false, ite_true, mul_zero, zero_add, mul_one]

/-- For `δ > 0` the leaky mechanism is `(ε, 0)`-private for no `ε`. -/
example (δ : ℝ≥0∞) (hδ : δ ≤ 1) (hδ0 : δ ≠ 0) (ε : ℝ) :
    ¬ DifferentiallyPrivate (fun _ _ => True) (leakyRR δ hδ) ε 0 := by
  rw [DifferentiallyPrivate.iff_apply_le]
  intro h
  have := h (x := true) (y := false) trivial (true, true)
  simp only [leakyRR_apply_true_true, leak, coin, ite_true, Bool.false_eq_true, ite_false,
    PMF.pure_apply, Bool.true_eq_false, mul_zero, PMF.ofFintype_apply, nonpos_iff_eq_zero,
    mul_eq_zero] at this
  rw [rr, eval_randomizedResponse_apply] at this
  simp only [ite_true] at this
  exact this.elim (by norm_num) hδ0

/-- Nonadaptive repetition contributes at most `k δ` to the failure budget. -/
example (δ : ℝ≥0∞) (hδ : δ ≤ 1) (k : ℕ) {δ' : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) :
    DifferentiallyPrivate (fun _ _ => True)
      (adaptiveComposition (fun _ : List (Bool × Bool) => leakyRR δ hδ) k)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * Real.log 3 + k * Real.log 3 / 2)
      (k * δ + ENNReal.ofReal δ') := by
  have := DifferentiallyPrivate.advancedComposition_sqrt (fun _ _ _ => trivial)
    (M := fun _ : List (Bool × Bool) => leakyRR δ hδ) (Real.log_nonneg (by norm_num))
    (fun _ => differentiallyPrivate_leakyRR δ hδ) k hδ' hδ'1
  rw [tanh_log_three_div_two] at this
  exact this.mono (le_of_eq (by ring)) le_rfl

/-- Allow a leak of probability `1/8` after a positive response only. -/
example (k : ℕ) {δ' : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) :
    DifferentiallyPrivate (fun _ _ => True)
      (adaptiveComposition (fun history : List (Bool × Bool) =>
        if history.head?.map Prod.fst = some true then leakyRR (1 / 8) (by norm_num)
        else leakyRR 0 bot_le) k)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * Real.log 3 +
        k * Real.log 3 * Real.tanh (Real.log 3 / 2))
      (k * (1 / 8) + ENNReal.ofReal δ') := by
  refine DifferentiallyPrivate.advancedComposition_sqrt (fun _ _ _ => trivial)
    (Real.log_nonneg (by norm_num)) (fun history => ?_) k hδ' hδ'1
  split
  · exact differentiallyPrivate_leakyRR (1 / 8) (by norm_num)
  · exact (differentiallyPrivate_leakyRR 0 bot_le).mono le_rfl bot_le

/-! ### Corollary 3.21 with concrete parameters -/

theorem log_one_div_exp_neg_32 : Real.log (1 / Real.exp (-32)) = 32 := by
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

theorem sqrt_eq_800 : Real.sqrt (2 * (10000 : ℕ) * Real.log (1 / Real.exp (-32))) = 800 := by
  rw [log_one_div_exp_neg_32, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num

/-- Per-round privacy `1 / 1600` makes `10000` adaptive rounds `(1, 10000 δ + e^{-32})`-private. -/
example {D R : Type} {Adj : D → D → Prop} (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : List R → D → PMF R} {δ : ℝ≥0∞}
    (h : ∀ history, DifferentiallyPrivate Adj (M history) (1 / 1600) δ) :
    DifferentiallyPrivate Adj (adaptiveComposition M 10000) 1
      (10000 * δ + ENNReal.ofReal (Real.exp (-32))) := by
  have := DifferentiallyPrivate.advancedComposition_of_target hAdj (M := M) (ε₀ := 1) (δ := δ)
    10000 (by decide) (δ' := Real.exp (-32)) zero_le_one (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by norm_num)) (by rw [log_one_div_exp_neg_32]; norm_num)
    (fun history => by
      rw [sqrt_eq_800, show (1 : ℝ) / (2 * 800) = 1 / 1600 by norm_num]
      exact h history)
  simpa only [Nat.cast_ofNat] using this

/-- Basic composition of the same rounds gives only `ε = 25 / 4`. -/
example {D R : Type} {Adj : D → D → Prop} {M : List R → D → PMF R} {δ : ℝ≥0∞}
    (h : ∀ history, DifferentiallyPrivate Adj (M history) (1 / 1600) δ) :
    DifferentiallyPrivate Adj (adaptiveComposition M 10000) (25 / 4) (10000 * δ) := by
  have := DifferentiallyPrivate.adaptiveComposition (ε := fun _ => 1 / 1600) (δ := fun _ => δ)
    (fun history => h history) 10000
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this.mono (le_of_eq (by norm_num)) le_rfl

/-! ### The composition experiment -/

/-- A randomized adaptive adversary: its coin `ω` decides whether the respondent's datum is the
challenge bit or its negation, and after a `true` answer it negates once more. Every round runs
randomized response, so the adversary's view is private in the challenge bit. -/
example (k : ℕ) {δ' : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) :
    DifferentiallyPrivate (fun _ _ => True)
      (fun b : Bool => do
        let ω ← Probability.PMF.uniformOfFintype Bool
        let view ← adaptiveComposition
          (fun history b => rr (if ω = (history.head? == some true) then b else !b)) k b
        return (ω, view))
      (Real.sqrt (2 * k * Real.log (1 / δ')) * Real.log 3 +
        k * Real.log 3 * (Real.exp (Real.log 3) - 1))
      (k * 0 + ENNReal.ofReal δ') :=
  DifferentiallyPrivate.advancedComposition_experiment (Probability.PMF.uniformOfFintype Bool)
    (fun ω history b => if ω = (history.head? == some true) then b else !b) (fun _ _ => rr)
    (Real.log_nonneg (by norm_num)) (fun _ _ => differentiallyPrivate_randomizedResponse)
    (fun _ _ => ⟨trivial, trivial⟩) k hδ' hδ'1

/-! ### Domain-guard boundary checks -/

/-- Boundary check for `advancedComposition_tanh` at `k = 1`, `a = 1`: `exp (-1 / 2) < 1` and
`0 < k` holds directly. -/
example :
    DifferentiallyPrivate (fun _ _ => True) (adaptiveComposition (fun _ : List Bool => rr) 1)
      ((1 : ℕ) * Real.log 3 * Real.tanh (Real.log 3 / 2) + 1 * Real.log 3)
      (ENNReal.ofReal (Real.exp (-(1 ^ 2 / (2 * (1 : ℕ))))) + (1 : ℕ) * 0) :=
  DifferentiallyPrivate.advancedComposition_tanh (fun _ _ _ => trivial)
    (M := fun _ : List Bool => rr) (Real.log_nonneg (by norm_num))
    (fun _ => differentiallyPrivate_randomizedResponse) 1 Nat.one_pos zero_le_one

/-- Boundary check at `δ' = 1`: `Real.log (1 / 1) = 0` and `Real.sqrt 0 = 0`, so
`advancedComposition_sqrt` applies cleanly at the upper endpoint `δ' = 1` for both `k = 0` and
`k = 1`. -/
example :
    DifferentiallyPrivate (fun _ _ => True) (adaptiveComposition (fun _ : List Bool => rr) 0)
      0 1 ∧
      DifferentiallyPrivate (fun _ _ => True) (adaptiveComposition (fun _ : List Bool => rr) 1)
        (Real.log 3 / 2) 1 := by
  have h0 := DifferentiallyPrivate.advancedComposition_sqrt (fun _ _ _ => trivial)
    (M := fun _ : List Bool => rr) (Real.log_nonneg (by norm_num))
    (fun _ => differentiallyPrivate_randomizedResponse) 0 zero_lt_one le_rfl
  have h1 := DifferentiallyPrivate.advancedComposition_sqrt (fun _ _ _ => trivial)
    (M := fun _ : List Bool => rr) (Real.log_nonneg (by norm_num))
    (fun _ => differentiallyPrivate_randomizedResponse) 1 zero_lt_one le_rfl
  rw [tanh_log_three_div_two] at h1
  refine ⟨?_, ?_⟩
  · simpa using h0
  · simpa [div_eq_mul_inv, mul_comm] using h1

/-- Boundary check for `advancedComposition_of_target` at `k = 1`, `ε₀ = 0`, and
`δ' = e^{-1} < 1`: the denominator `2 √(2 · 1 · 1)` is strictly positive. -/
example :
    DifferentiallyPrivate (fun _ _ => True)
      (adaptiveComposition (fun _ : List Unit => fun _ : Bool => PMF.pure ()) 1) 0
      ((1 : ℕ) * 0 + ENNReal.ofReal (Real.exp (-1))) := by
  have hlog : Real.log (1 / Real.exp (-1)) = 1 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  refine DifferentiallyPrivate.advancedComposition_of_target (fun _ _ _ => trivial) 1 Nat.one_pos
    (δ' := Real.exp (-1)) le_rfl (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by norm_num))
    (by rw [hlog]; norm_num) fun _ =>
      DifferentiallyPrivate.of_apply_le fun _ _ _ _ => by
        simp only [zero_div, Real.exp_zero, ENNReal.ofReal_one, one_mul, le_rfl]

/-- Concrete regime check for `advancedComposition_sqrt_prod`: two rounds with budgets `δ 0 = 0`
and `δ 1 = 1 / 2` (and an unprivate mechanism at `history.length ≥ 2`) at `δ' = 1 / 2` yield
non-trivial failure probability `1 - (1 - 0) (1 - 1 / 2) (1 - 1 / 2) = 3 / 4 < 1`, whereas the
additive bound `0 + 1 / 2 + 1 / 2 = 1` is vacuous. -/
example :
    DifferentiallyPrivate (fun _ _ => True)
      (adaptiveComposition
        (fun history =>
          if history.length = 0 then leakyRR 0 bot_le
          else if history.length = 1 then leakyRR (1 / 2) (by norm_num)
          else fun b => PMF.pure (b, b)) 2)
      (Real.sqrt (4 * Real.log 2) * Real.log 3 + Real.log 3) (ENNReal.ofReal (3 / 4)) := by
  have h := DifferentiallyPrivate.advancedComposition_sqrt_prod (fun _ _ _ => trivial)
    (M := fun history =>
      if history.length = 0 then leakyRR 0 bot_le
      else if history.length = 1 then leakyRR (1 / 2) (by norm_num)
      else fun b => PMF.pure (b, b))
    (ε := Real.log 3) (δ := fun i => if i = 0 then 0 else ENNReal.ofReal (1 / 2))
    (Real.log_nonneg (by norm_num)) 2
    (fun history hl => by
      match hlen : history.length with
      | 0 => simpa only [hlen, ↓reduceIte] using differentiallyPrivate_leakyRR 0 bot_le
      | 1 =>
        have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        simpa only [hlen, Nat.one_ne_zero, ↓reduceIte, hhalf] using
          differentiallyPrivate_leakyRR (1 / 2) (by norm_num)
      | _ + 2 => omega)
    (δ' := 1 / 2) (by norm_num) (by norm_num)
  refine h.mono (le_of_eq ?_) (le_of_eq ?_)
  · rw [tanh_log_three_div_two]
    norm_num
    ring
  · rw [Finset.prod_range_succ, Finset.prod_range_one]
    simp only [↓reduceIte, Nat.one_ne_zero, tsub_zero, one_mul]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2),
      ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ (1 - 1 / 2) * (1 - 1 / 2))]
    norm_num

end CslibFrontierTests.Privacy.AdvancedComposition

/-!
# Bayesian privacy: forward and converse witnesses

* Forward check: applying `DifferentiallyPrivate.closeTo_conditionalSnd_prior` to
  `randomizedResponse` (`ε = ln 3`) yields statistical distance at most `1 - 1 / 9 = 8 / 9 < 1`.
* Converse check: on `randomizedResponse` at the boundary `ε = 1 / 4`,
  `apply_le_of_closeTo_conditionalSnd` recovers the tight multiplicative factor `3`.
-/

namespace CslibFrontierTests.Privacy.BayesianPrivacy

open Cslib Cslib.Privacy
open scoped ENNReal

/-- On `randomizedResponse` (`ε = ln 3`), Proposition 1.6 gives a nontrivial bound `8 / 9 < 1`
between the posterior and the uniform prior after observing `true`. -/
example :
    Probability.CloseTo
      (Probability.PMF.conditionalSnd
        ((Probability.PMF.uniformOfFintype Bool).bind fun b =>
          (ProbComp.eval (randomizedResponse b)).map (·, b)) true)
      (Probability.PMF.uniformOfFintype Bool)
      (ENNReal.ofReal (8 / 9)) := by
  have hy : true ∈ (((Probability.PMF.uniformOfFintype Bool).bind fun b =>
      (ProbComp.eval (randomizedResponse b)).map (·, b)).map Prod.fst).support := by
    rw [PMF.mem_support_iff]
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply,
      Probability.PMF.uniformOfFintype_apply, eval_randomizedResponse_apply]
  have h := differentiallyPrivate_randomizedResponse.closeTo_conditionalSnd_prior
    (fun _ _ _ => trivial) (Probability.PMF.uniformOfFintype Bool) (x₀ := false)
    (fun _ _ => trivial) hy
  refine h.mono (ENNReal.ofReal_le_ofReal ?_)
  rw [show -(2 * Real.log 3) = Real.log ((3 : ℝ) ^ (-2 : ℤ)) by rw [Real.log_zpow]; push_cast; ring,
    Real.exp_log (by positivity)]
  norm_num

/-- On `randomizedResponse` at the boundary `ε = 1 / 4`, Proposition 1.7 recovers the exact
likelihood ratio `(1 + 1 / 2) / (1 - 1 / 2) = 3` between `true` and `false` at output `true`. -/
example :
    ProbComp.eval (randomizedResponse true) true ≤
      3 * ProbComp.eval (randomizedResponse false) true := by
  let M : Bool → PMF Bool := fun b => ProbComp.eval (randomizedResponse b)
  let jR := (twoPointPrior false true).bind fun p => (M p.1).map (·, p.1)
  let jI := (twoPointPrior false true).bind fun p => (M p.2).map (·, p.1)
  have hclose : Probability.CloseTo
      (Probability.PMF.conditionalSnd jR true)
      (Probability.PMF.conditionalSnd jI true)
      (ENNReal.ofReal (1 / 4)) := by
    have hR (b : Bool) :
        Probability.PMF.conditionalSnd jR true b = if b then 3 / 4 else 4⁻¹ := by
      have hm : true ∈ (jR.map Prod.fst).support := by
        simp [jR, M, twoPointPrior, PMF.map_bind, PMF.map_comp, Function.comp_def,
          Probability.PMF.uniformOfFintype_apply, eval_randomizedResponse_apply]
      have hne : (2⁻¹ * (3 / 4) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))
      have hne' : (2⁻¹ * 4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
      rw [Probability.PMF.conditionalSnd_apply _ true hm]
      suffices (2⁻¹ * (if b then 3 / 4 else 4⁻¹) / (2⁻¹ * (3 / 4) + 2⁻¹ * 4⁻¹) : ℝ≥0∞) =
          if b then 3 / 4 else 4⁻¹ by
        cases b <;> simpa [jR, M, twoPointPrior, PMF.map_bind, PMF.map_comp, Function.comp_def,
          PMF.bind_apply, PMF.map_apply, Probability.PMF.uniformOfFintype_apply,
          eval_randomizedResponse_apply] using this
      rw [← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.div_ne_top (by cases b with | false => exact hne' | true => exact hne) (by simp))
        (by cases b <;> finiteness),
        ENNReal.toReal_div, ENNReal.toReal_add hne hne']
      cases b <;> norm_num
    have hI (b : Bool) : Probability.PMF.conditionalSnd jI true b = 2⁻¹ := by
      have hm : true ∈ (jI.map Prod.fst).support := by
        simp [jI, M, twoPointPrior, PMF.map_bind, PMF.map_comp, Function.comp_def,
          eval_randomizedResponse_apply]
      have hhalf : (2⁻¹ * 4⁻¹ / 4⁻¹ : ℝ≥0∞) = 2⁻¹ :=
        ENNReal.mul_div_cancel_right (by simp) (by simp)
      rw [Probability.PMF.conditionalSnd_apply _ true hm]
      cases b <;> simpa [jI, M, twoPointPrior, PMF.map_bind, PMF.map_comp, Function.comp_def,
        PMF.bind_apply, PMF.map_apply, Probability.PMF.uniformOfFintype_apply,
        eval_randomizedResponse_apply] using hhalf
    rw [Probability.closeTo_iff_tsum_tsub_le, tsum_fintype, Fintype.sum_bool, hR, hR, hI, hI]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hle₁ : (2⁻¹ : ℝ≥0∞) ≤ 3 / 4 := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      norm_num
    have hle₂ : (4⁻¹ : ℝ≥0∞) ≤ 2⁻¹ := ENNReal.inv_le_inv.mpr (by norm_num)
    rw [tsub_eq_zero_of_le hle₂, add_zero,
      ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_sub_of_le hle₁ (by finiteness)]
    norm_num
  have hy₀ : true ∈ (M false).support := by
    simp [M, eval_randomizedResponse_apply]
  have h := (apply_le_of_closeTo_conditionalSnd (by norm_num) (by norm_num) hy₀ hclose).2
  norm_num at h
  exact h

end CslibFrontierTests.Privacy.BayesianPrivacy

/-!
# Pure DP KL divergence and mutual-information bounds

* Concrete checks of `klDiv_le_of_apply_le`, `DifferentiallyPrivate.klDiv_le_of_pure`, and
  `DifferentiallyPrivate.klDiv_add_klDiv_le_of_pure` on `randomizedResponseLaw (3 / 4)`
  (`ε = ln 3 > 1`), exercising the non-constant output masses (`3 / 4` vs. `1 / 4`).
* Mutual-information checks of `DifferentiallyPrivate.mutualInfo_le_div_log_two_of_pure` and
  `DifferentiallyPrivate.mutualInfo_le_of_pure` on `Fin 1 → Bool` via
  `randomizedResponseLaw (5 / 9)` (`ε = 1 / 4`, giving `< 1` bit) and on the empty-dataset
  boundary `Fin 0 → Bool` (`≤ 0`).
-/

namespace CslibFrontierTests.Privacy.InformationBounds

open Cslib Cslib.Privacy InformationTheory
open scoped ENNReal unitInterval

example :
    let p34 : I := ⟨3 / 4, by norm_num, by norm_num⟩
    let p59 : I := ⟨5 / 9, by norm_num, by norm_num⟩
    let _ : MeasurableSpace Bool := ⊤
    have _ : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
    randomizedResponseLaw p34 true true = ENNReal.ofReal (3 / 4) ∧
    randomizedResponseLaw p34 false true = ENNReal.ofReal (1 / 4) ∧
    klDiv (randomizedResponseLaw p34 true).toMeasure (randomizedResponseLaw p34 false).toMeasure ≤
      ENNReal.ofReal (Real.log 3) ∧
    klDiv (randomizedResponseLaw p34 true).toMeasure (randomizedResponseLaw p34 false).toMeasure ≤
      ENNReal.ofReal (2 * Real.log 3 ^ 2) ∧
    klDiv (randomizedResponseLaw p34 true).toMeasure (randomizedResponseLaw p34 false).toMeasure +
      klDiv (randomizedResponseLaw p34 false).toMeasure (randomizedResponseLaw p34 true).toMeasure ≤
      ENNReal.ofReal (2 * Real.log 3 * (1 - Real.exp (-Real.log 3))) ∧
    Probability.PMF.mutualInfo ((Probability.PMF.uniformOfFintype (Fin 1 → Bool)).bind fun x =>
      (randomizedResponseLaw p59 (x 0)).map (x, ·)) ≤ (1 / 4) / Real.log 2 ∧
    Probability.PMF.mutualInfo ((Probability.PMF.uniformOfFintype (Fin 1 → Bool)).bind fun x =>
      (randomizedResponseLaw p59 (x 0)).map (x, ·)) ≤ (3 / 2) * (1 / 4) * 1 ∧
    Probability.PMF.mutualInfo ((Probability.PMF.uniformOfFintype (Fin 0 → Bool)).bind fun x =>
      (PMF.pure true).map (x, ·)) ≤ 0 := by
  intro p34 p59 _ _
  have hm_true : randomizedResponseLaw p34 true true = ENNReal.ofReal (3 / 4) := by
    simp [randomizedResponseLaw_apply, p34]
  have hm_false : randomizedResponseLaw p34 false true = ENNReal.ofReal (1 / 4) := by
    rw [randomizedResponseLaw_apply]
    simp only [Bool.true_eq_false, ↓reduceIte, p34]
    norm_num
  have hdp3 : DifferentiallyPrivate (fun _ _ : Bool => True)
      (randomizedResponseLaw p34) (Real.log 3) 0 := by
    have h := differentiallyPrivate_randomizedResponseLaw (p := p34) (by norm_num) (by norm_num)
    have hlog : |Real.log ((3 / 4 : ℝ) / (1 - 3 / 4))| = Real.log 3 := by
      rw [show (3 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num,
        abs_of_nonneg (Real.log_nonneg (by norm_num))]
    exact h.mono (le_of_eq hlog) le_rfl
  have hkl1 := klDiv_le_of_apply_le
    (DifferentiallyPrivate.iff_apply_le.mp hdp3 (x := true) (y := false) trivial)
  have hkl2 := hdp3.klDiv_le_of_pure (x := true) (y := false) trivial trivial
  have hkl_sum := hdp3.klDiv_add_klDiv_le_of_pure (x := true) (y := false) trivial trivial
  have hdp_small : DifferentiallyPrivate HammingAdjacent
      (fun x : Fin 1 → Bool => randomizedResponseLaw p59 (x 0)) (1 / 4) 0 := by
    have h := (differentiallyPrivate_randomizedResponseLaw (p := p59)
      (by norm_num) (by norm_num)).comp (Adj' := HammingAdjacent) (fun x : Fin 1 → Bool => x 0)
      (fun _ _ _ => trivial)
    refine h.mono ?_ le_rfl
    rw [show ((p59 : ℝ) / (1 - p59)) = 5 / 4 by dsimp [p59]; norm_num,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have hmi_unrounded : Probability.PMF.mutualInfo
      ((Probability.PMF.uniformOfFintype (Fin 1 → Bool)).bind fun x =>
        (randomizedResponseLaw p59 (x 0)).map (x, ·)) ≤ (1 / 4) / Real.log 2 := by
    simpa only [Fintype.card_fin, Nat.cast_one, one_mul] using
      hdp_small.mutualInfo_le_div_log_two_of_pure (Probability.PMF.uniformOfFintype (Fin 1 → Bool))
  have hmi1 : Probability.PMF.mutualInfo
      ((Probability.PMF.uniformOfFintype (Fin 1 → Bool)).bind fun x =>
        (randomizedResponseLaw p59 (x 0)).map (x, ·)) ≤ (3 / 2) * (1 / 4) * 1 := by
    simpa only [Fintype.card_fin, Nat.cast_one] using
      hdp_small.mutualInfo_le_of_pure (Probability.PMF.uniformOfFintype (Fin 1 → Bool))
  have hmi0 : Probability.PMF.mutualInfo
      ((Probability.PMF.uniformOfFintype (Fin 0 → Bool)).bind fun x =>
        (PMF.pure true).map (x, ·)) ≤ 0 := by
    have hconst : DifferentiallyPrivate HammingAdjacent
        (fun _ : Fin 0 → Bool => PMF.pure true) 0 0 :=
      DifferentiallyPrivate.of_apply_le fun _ _ _ _ => by
        simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul, le_rfl]
    simpa only [Fintype.card_fin, Nat.cast_zero, mul_zero] using
      hconst.mutualInfo_le_of_pure (Probability.PMF.uniformOfFintype (Fin 0 → Bool))
  exact ⟨hm_true, hm_false, hkl1, hkl2, hkl_sum, hmi_unrounded, hmi1, hmi0⟩

end CslibFrontierTests.Privacy.InformationBounds

namespace CslibFrontierTests.Privacy.StabilityHistogram

open Cslib.Privacy

open Classical in
/-- Concrete non-vacuous witness exercising `stabilityHistogram` and `stabilityPointQueries` on a
universe of size `10^6` with `n = 1000`, `ε = 1`, and `δ = 1 / 1000`:
1. `thresholdedDiscreteLaplace` specification equations on `0` and `1`;
2. add/remove `(1, 1 / 1000)`-DP and Hamming `(1, 1 / 1000)`-DP;
3. universe-independent `O(log (1 / δ) / (ε n))` accuracy with concrete error `< 1 / 10` and
   failure probability `1 / 1000 < 1` despite `|X| = 10^6 ≫ n`. -/
theorem stabilityHistogram_checked :
    thresholdedDiscreteLaplace 1 one_pos 2 0 = PMF.pure 0 ∧
    thresholdedDiscreteLaplace 1 one_pos 2 1 =
      (discreteLaplace 1 one_pos).map (fun z : ℤ =>
        if ((((1 : ℕ) : ℤ) + z : ℤ) : ℝ) < 2 then (0 : ℤ) else ((1 : ℕ) : ℤ) + z) ∧
    DifferentiallyPrivate HistogramAdjacent
      (stabilityHistogram (X := Fin 1000000) (1 / (1 : ℝ)) (by positivity)
        (1 + Real.log (1 / (1 / 1000 : ℝ)) / 1))
      1 (ENNReal.ofReal (1 / 1000)) ∧
    DifferentiallyPrivate HammingAdjacent
      (stabilityPointQueries (ι := Fin 1000) (X := Fin 1000000) 1 (1 / 1000) one_pos)
      1 (ENNReal.ofReal (1 / 1000)) ∧
    ∀ x : Fin 1000 → Fin 1000000,
      (stabilityPointQueries 1 (1 / 1000) one_pos x).toOuterMeasure
          {a | ∃ y : Fin 1000000,
            (1 / 10 : ℝ) < |a y - (rowCount x y : ℝ) / (Fintype.card (Fin 1000) : ℝ)|} ≤
        ENNReal.ofReal (1 / 1000) := by
  have hδ0 : (0 : ℝ) < 1 / 1000 := by norm_num
  have hlog_ge : (1 : ℝ) ≤ Real.log (2 / (1 / 1000 : ℝ)) := by
    rw [show (2 : ℝ) / (1 / 1000 : ℝ) = 2000 by norm_num]
    have h1 : Real.exp 1 ≤ 2000 := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr h1
  have hlog_le : Real.log (2 / (1 / 1000 : ℝ)) ≤ 10 := by
    rw [show (2 : ℝ) / (1 / 1000 : ℝ) = 2000 by norm_num]
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hexp10 : Real.exp 1 ^ 10 = Real.exp 10 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have he3 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
      rw [← hexp10]
      gcongr
      linarith [Real.exp_one_gt_d9]
    norm_num at he3
    linarith
  refine ⟨thresholdedDiscreteLaplace_zero 1 one_pos 2,
    thresholdedDiscreteLaplace_of_ne_zero 1 one_pos 2 one_ne_zero,
    differentiallyPrivate_stabilityHistogram one_pos hδ0,
    differentiallyPrivate_stabilityPointQueries one_pos hδ0, fun x => ?_⟩
  have hacc := stabilityPointQueries_accuracy_vadhan (ι := Fin 1000) (X := Fin 1000000)
    one_pos hδ0 (by simp) hlog_ge x
  refine ((stabilityPointQueries 1 (1 / 1000) one_pos x).toOuterMeasure.mono fun a ha => ?_).trans
    hacc
  simp only [Set.mem_ofPred_eq] at ha ⊢
  obtain ⟨y, hy⟩ := ha
  refine ⟨y, lt_of_le_of_lt ?_ hy⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_mul]
  linarith

end CslibFrontierTests.Privacy.StabilityHistogram

/-! ### Packing lower bounds and packing characterization ([Vadhan2016, §5.2, Thms 5.14–5.15]) -/

namespace CslibFrontierTests.Privacy.PackingCharacterization

open Cslib Cslib.Privacy
open scoped ENNReal

/-- Point queries on `Fin 4` distinguish all universe elements, and
`nonRedundant_pure_error_lower_bound` gives the sharp `1 / 2 ≤ α` bound (since
`(log 2 - 1 / 4) / (1 / 2) > 5 / 6 > 1 / 2`) for `(1 / 4, 0)`-DP on one row with `p = 1 / 2`. -/
example (M : (Fin 1 → Fin 4) → PMF (Fin 4 → ℝ)) (α : ℝ) (hα : 0 ≤ α)
    (hM : DifferentiallyPrivate HammingAdjacent M (1 / 4) 0)
    (hacc : ∀ x, ENNReal.ofReal (1 / 2) ≤ (M x).toOuterMeasure
      {a | ∀ j, |a j - countingQueryVec (fun (j w : Fin 4) => decide (j = w)) x j| ≤ α}) :
    (1 / 2 : ℝ) ≤ α := by
  have hdist : ∀ ⦃w w' : Fin 4⦄, w ≠ w' → ∃ j : Fin 4, decide (j = w) ≠ decide (j = w') :=
    fun w w' hne => ⟨w, by simp [hne]⟩
  have hlb := hM.nonRedundant_pure_error_lower_bound hdist (by norm_num) hα (by norm_num) hacc
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one] at hlb
  have hge : (1 / 2 : ℝ) ≤ (Real.log (1 / 2 * 4) - 1 / 4) / (2 * (1 / 4) * 1) := by
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [show (1 / 2 : ℝ) * 4 = 2 by norm_num, le_div_iff₀ (by norm_num)]
    linarith
  exact (le_min le_rfl hge).trans hlb

/-- Approximate-DP non-redundant lower bound is also non-vacuous: for `(1 / 4, 1 / 1000)`-DP on one
row over `Fin 8` with `p = 1 / 2`, both logarithmic branches are strictly positive. -/
example (M : (Fin 1 → Fin 8) → PMF (Fin 8 → ℝ)) (α : ℝ) (hα : 0 ≤ α)
    (hM : DifferentiallyPrivate HammingAdjacent M (1 / 4) (ENNReal.ofReal (1 / 1000)))
    (hacc : ∀ x, ENNReal.ofReal (1 / 2) ≤ (M x).toOuterMeasure
      {a | ∀ j, |a j - countingQueryVec (fun (j w : Fin 8) => decide (j = w)) x j| ≤ α}) :
    (0 : ℝ) < α := by
  have hdist : ∀ ⦃w w' : Fin 8⦄, w ≠ w' → ∃ j : Fin 8, decide (j = w) ≠ decide (j = w') :=
    fun w w' hne => ⟨w, by simp [hne]⟩
  have hδ : (0 : ℝ) < (ENNReal.ofReal (1 / 1000)).toReal := by
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hlb := hM.nonRedundant_approx_error_lower_bound hdist (by norm_num) hδ hα (by norm_num) hacc
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 1000)] at hlb
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : (0 : ℝ) < (Real.log (1 / 2 * 8 / 2) - 1 / 4) / (2 * (1 / 4) * 1) := by
    rw [show (1 / 2 : ℝ) * 8 / 2 = 2 by norm_num]
    exact div_pos (by linarith) (by norm_num)
  have h2 : (0 : ℝ) < Real.log (1 / 2 * (1 - Real.exp (-(1 / 4))) / (2 * (1 / 1000))) /
      (2 * (1 / 4) * 1) := by
    have hexp : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
      have hge := Real.add_one_le_exp (1 / 4 : ℝ)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hgt1 : (1 : ℝ) < 1 / 2 * (1 - Real.exp (-(1 / 4))) / (2 * (1 / 1000)) := by
      rw [lt_div_iff₀ (by norm_num)]; linarith
    exact div_pos (Real.log_pos hgt1) (by norm_num)
  exact (lt_min (by norm_num) (lt_min h1 h2)).trans_le hlb

/-- Concrete packing-number witnesses on `X = Bool` with the single identity query `q _ b = b`:
`{0, 1/2, 1}` is a `(1 / 3)`-packing of `queryPolytope q` of size `3` (so `3 ≤ packingNumber`),
while any `1`-packing has size at most `1`. -/
example :
    let q : Unit → Bool → Bool := fun _ b => b
    (3 : ℕ∞) ≤ Cslib.Metric.packingNumber (queryPolytope q) (1 / 3) ∧
    Cslib.Metric.packingNumber (queryPolytope q) 1 ≤ 1 := by
  intro q
  let S : Finset (Unit → ℝ) := {fun _ => 0, fun _ => 1 / 2, fun _ => 1}
  have h0_mem : (fun _ : Unit => (0 : ℝ)) ∈ queryPolytope q :=
    subset_convexHull ℝ _ ⟨false, funext fun ⟨⟩ => by simp [vertexVec, q]⟩
  have h1_mem : (fun _ : Unit => (1 : ℝ)) ∈ queryPolytope q :=
    subset_convexHull ℝ _ ⟨true, funext fun ⟨⟩ => by simp [vertexVec, q]⟩
  have hhalf_mem : (fun _ : Unit => (1 / 2 : ℝ)) ∈ queryPolytope q := by
    have h := (convex_convexHull ℝ (Set.range (vertexVec q))) h0_mem h1_mem
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • (fun _ : Unit => (0 : ℝ)) +
        (1 / 2 : ℝ) • (fun _ : Unit => (1 : ℝ)) = fun _ => 1 / 2 :=
      funext fun ⟨⟩ => by norm_num
    rwa [heq] at h
  have hSK : ∀ a ∈ S, a ∈ queryPolytope q := fun a ha => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (1 / 3 : ℝ) < dist a b := fun a ha b hb hne => by
    refine lt_of_lt_of_le ?_ (dist_le_pi_dist a b ())
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (rw [Real.dist_eq]; norm_num)
  have hScard : S.card = 3 := by
    have h01 : (fun _ : Unit => (0 : ℝ)) ∉ ({fun _ => 1 / 2, fun _ => 1} : Finset (Unit → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by linarith [congrFun h ()], fun h => by linarith [congrFun h ()]⟩
    have h12 : (fun _ : Unit => (1 / 2 : ℝ)) ∉ ({fun _ => 1} : Finset (Unit → ℝ)) := by
      simp only [Finset.mem_singleton]
      exact fun h => by linarith [congrFun h ()]
    rw [show S = insert (fun _ => 0) (insert (fun _ => 1 / 2) {fun _ => 1}) from rfl,
      Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h12, Finset.card_singleton]
  exact ⟨by simpa [hScard] using Cslib.Metric.card_le_packingNumber hSK hsep,
    packingNumber_queryPolytope_le_one q le_rfl⟩

/-- Explicit non-vacuous `netExponentialMechanism` client: on `X = Bool` with `q _ b = b` and the
`(1 / 4)`-net `{0, 1/2, 1}`, on `n = 20` rows at `ε = 1` and `γ = 1 / 5`, the mechanism is
`(1, 0)`-DP and achieves error `< 4 / 5` (strictly `< 1`) with failure probability `≤ 1 / 5`. -/
example :
    let q : Unit → Bool → Bool := fun _ b => b
    let S : Finset (Unit → ℝ) := {fun _ => 0, fun _ => 1 / 2, fun _ => 1}
    let hS : S.Nonempty := ⟨fun _ => 0, by simp [S]⟩
    DifferentiallyPrivate HammingAdjacent (netExponentialMechanism (ι := Fin 20) q S hS 1) 1 0 ∧
    ∀ x : Fin 20 → Bool,
      (netExponentialMechanism q S hS 1 x).toOuterMeasure
        {a | ∃ j, (4 / 5 : ℝ) < |a j - countingQueryVec q x j|} ≤ ENNReal.ofReal (1 / 5) := by
  intro q S hS
  have hScard_le : S.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have hnet : ∀ a ∈ queryPolytope q, ∃ b ∈ S, dist a b ≤ 1 / 4 := by
    intro a ha
    have hconv : Convex ℝ {v : Unit → ℝ | v () ∈ Set.Icc (0 : ℝ) 1} :=
      fun u hu v hv c d hc hd hcd =>
        ⟨by dsimp; nlinarith [hu.1, hv.1], by dsimp; nlinarith [hu.2, hv.2]⟩
    have hI : a () ∈ Set.Icc (0 : ℝ) 1 :=
      convexHull_min (by rintro _ ⟨b, rfl⟩; cases b <;> simp [vertexVec, q]) hconv ha
    rcases le_total (a ()) (1 / 4) with h1 | h1
    · refine ⟨fun _ => 0, by simp [S], (dist_pi_le_iff (by norm_num)).mpr fun _ => ?_⟩
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hI.1], by linarith⟩
    · rcases le_total (a ()) (3 / 4) with h2 | h2
      · refine ⟨fun _ => 1 / 2, by simp [S], (dist_pi_le_iff (by norm_num)).mpr fun _ => ?_⟩
        rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
      · refine ⟨fun _ => 1, by simp [S], (dist_pi_le_iff (by norm_num)).mpr fun _ => ?_⟩
        rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith [hI.2]⟩
  refine ⟨differentiallyPrivate_netExponentialMechanism q S hS zero_le_one, fun x => ?_⟩
  have hacc := netExponentialMechanism_accuracy (ι := Fin 20) q S hS hnet zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 5) x
  have hlogS : Real.log S.card ≤ Real.log 3 :=
    Real.log_le_log (Nat.cast_pos.mpr hS.card_pos) (by exact_mod_cast hScard_le)
  have hlog15 : Real.log (3 * 5 : ℝ) < 3 := by
    refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_
    have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_natCast_mul]; norm_num]
    exact (by norm_num : (3 * 5 : ℝ) < (5 / 2) ^ 3).trans
      (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 3 ≠ 0))
  have hbound : (1 / 4 : ℝ) + 2 * (Real.log S.card + Real.log (1 / (1 / 5))) /
      (1 * Fintype.card (Fin 20)) ≤ 4 / 5 := by
    have h5 : (1 : ℝ) / (1 / 5) = 5 := by norm_num
    have hsum : Real.log 3 + Real.log 5 = Real.log (3 * 5 : ℝ) :=
      (Real.log_mul (by norm_num) (by norm_num)).symm
    rw [Fintype.card_fin, Nat.cast_ofNat, h5]
    have hdiv : 2 * (Real.log S.card + Real.log 5) / (1 * 20 : ℝ) < 3 / 10 := by
      rw [div_lt_iff₀ (by norm_num), show (3 / 10 : ℝ) * (1 * 20) = 6 by norm_num]
      linarith
    linarith
  refine (MeasureTheory.measure_mono fun a ha => ?_).trans hacc
  obtain ⟨j, hj⟩ := ha
  exact ⟨j, hbound.trans_lt hj⟩

/-- Direct instantiation of both directions of Theorem 5.15 (`packingCharacterization_lower_bound`
and `packingCharacterization_upper_bound`). -/
example :
    (∃ α > 0, ∀ (M : (Fin 1 → Bool) → PMF (Unit → ℝ)),
      DifferentiallyPrivate HammingAdjacent M 1 0 →
      (∀ x, (4 / 5 : ℝ≥0∞) ≤
        (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec (fun (_ : Unit) b => b) x j| ≤ α}) →
      Real.log (Cslib.Metric.packingNumber (queryPolytope (fun (_ : Unit) b => b)) (1 / 3)).toNat /
        (1 / 3 * 1) ≤ 1) ∧
    (∃ β > 0, ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      Real.log (Cslib.Metric.packingNumber (queryPolytope (fun (_ : Unit) b => b)) β).toNat /
          (β * 1) ≤
        Fintype.card ι →
      ∃ M : (ι → Bool) → PMF (Unit → ℝ),
        DifferentiallyPrivate HammingAdjacent M 1 0 ∧
        ∀ x, ENNReal.ofReal (4 / 5) ≤
          (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec (fun (_ : Unit) b => b) x j| ≤
            1 / 4}) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨α, hα, hlb⟩ := packingCharacterization_lower_bound (β := 1 / 3) (by norm_num)
    exact ⟨α, hα, fun M hM hacc => by
      simpa using hlb (fun (_ : Unit) b => b) M zero_lt_one le_rfl hM hacc⟩
  · obtain ⟨β, hβ, hub⟩ :=
      packingCharacterization_upper_bound (α := 1 / 4) (γ := 1 / 5) (by norm_num) (by norm_num)
    refine ⟨β, hβ, fun ι _ _ hn => ?_⟩
    have h := hub (fun (_ : Unit) b => b) zero_lt_one hn
    rwa [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at h

end CslibFrontierTests.Privacy.PackingCharacterization

namespace CslibFrontierTests.Privacy.PrivatePAC

open MeasureTheory Cslib.Privacy Cslib.MachineLearning.PACLearning

/-- Concrete non-vacuous private PAC learning witness ([Vadhan2016, §8.1, Theorem 8.3]):
the 4 point functions on `Fin 4` have VC dimension at most `1`, so `privateERM` on `m = 100000`
examples with `ε = 1` is a proper `(1 / 4, 1 / 10)`-accurate, `(1, 0)`-differentially private
agnostic PAC learner over all distributions on `Fin 4 × Bool`, and `privateERMUtility` achieves
tight `HammingAdjacent` sensitivity `1`. -/
example :
    let H : Finset (Fin 4 → Bool) := Finset.univ.image fun a : Fin 4 => fun x => decide (x = a)
    have hH : H.Nonempty :=
      ⟨fun x => decide (x = 0), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    IsPrivatePACLearner (privateERM H hH 100000 1) (H : Set (Fin 4 → Bool)) Set.univ
        (1 / 4) (1 / 10) 1 0 ∧
      (∀ S, (privateERM H hH 100000 1 S).support ⊆ (H : Set (Fin 4 → Bool))) ∧
      (1 / 4 : ℝ) < 1 ∧ (1 / 10 : ℝ) < 1 := by
  let H : Finset (Fin 4 → Bool) := Finset.univ.image fun a : Fin 4 => fun x => decide (x = a)
  have hH : H.Nonempty :=
    ⟨fun x => decide (x = 0), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hvc : ∀ W : Finset (Fin 4), SetShatters (H : Set (Fin 4 → Bool)) ↑W → W.card ≤ 1 := by
    intro W hW
    by_contra hlt
    push Not at hlt
    obtain ⟨a, haW, b, hbW, hab⟩ := Finset.one_lt_card.mp hlt
    obtain ⟨h, hhH, hagree⟩ := hW ↑W Set.Subset.rfl
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hhH
    have ha : a = c := of_decide_eq_true ((Set.ext_iff.mp hagree a).mpr haW).1
    have hb : b = c := of_decide_eq_true ((Set.ext_iff.mp hagree b).mpr hbW).1
    exact hab (ha.trans hb.symm)
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_le : ∀ {x : ℝ}, 0 < x → x ≤ 160 → Real.log x ≤ 6 := fun hx hx160 => by
    rw [Real.log_le_iff_le_exp hx]
    have hpow : (2.7 : ℝ) ^ (6 : ℕ) ≤ Real.exp 6 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) hexp1.le 6
      rwa [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at this
    linarith [show (160 : ℝ) ≤ (2.7 : ℝ) ^ (6 : ℕ) by norm_num]
  have hm_uc : uniformConvergenceSampleSize 1 ((1 / 4 : ℝ) / 4) ((1 / 10 : ℝ) / 2) ≤ 100000 := by
    rw [uniformConvergenceSampleSize]
    have h1 : Real.log (10 / ((1 / 4 : ℝ) / 4)) ≤ 6 := hlog_le (by norm_num) (by norm_num)
    have h2 : Real.log (4 / ((1 / 10 : ℝ) / 2)) ≤ 6 := hlog_le (by norm_num) (by norm_num)
    norm_num at h1 h2 ⊢
    linarith
  have hm_dp : 4 * ((1 : ℕ) * Real.log (Fintype.card (Fin 4) + 1) + Real.log (2 / (1 / 10 : ℝ))) ≤
      1 * (1 / 4 : ℝ) * 100000 := by
    have h1 : Real.log ((Fintype.card (Fin 4) : ℝ) + 1) ≤ 6 := by
      convert hlog_le (x := 5) (by norm_num) (by norm_num) using 2
      norm_num
    have h2 : Real.log (2 / (1 / 10 : ℝ)) ≤ 6 := hlog_le (by norm_num) (by norm_num)
    norm_num at h1 h2 ⊢
    linarith
  refine ⟨isPrivatePACLearner_privateERM_of_fintype_vcDim hH hvc
    (by norm_num) zero_le_one hm_uc hm_dp,
    privateERM_support_subset H hH 100000 1, by norm_num, by norm_num⟩

/-- Tightness witness for `pointwiseSensitivity_privateERMUtility`: flipping one label changes the
utility score by exactly `1`. -/
example :
    let h : Fin 4 → Bool := fun x => decide (x = 0)
    let S₁ : LabeledSample (Fin 4) Bool 2 := ![(0, true), (1, false)]
    let S₂ : LabeledSample (Fin 4) Bool 2 := ![(0, false), (1, false)]
    HammingAdjacent S₁ S₂ ∧ |privateERMUtility S₁ h - privateERMUtility S₂ h| = 1 := by
  refine ⟨?_, ?_⟩
  · intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp_all
  · have h1 :
        empiricalMiscount (fun x : Fin 4 => decide (x = 0)) ![(0, true), (1, false)] = 0 := by
      decide
    have h2 :
        empiricalMiscount (fun x : Fin 4 => decide (x = 0)) ![(0, false), (1, false)] = 1 := by
      decide
    simp [privateERMUtility_apply, h1, h2]

end CslibFrontierTests.Privacy.PrivatePAC

/-!
# Local sensitivity, Propose-Test-Release, and stability-based mode

* Proposition 3.1 tightness witness on a binary query with local sensitivity `1`: at `ε = ln 3`,
  `δ = 0`, the lower bound evaluates to `3 / 4`, matching randomized response.
* Proposition 3.2 (`proposeTestRelease`): `(2, 1 / 10)`-DP and exact zero-abort behavior on the
  globally sensitivity-`1` count query, plus concrete `< 1` abort bound
  `≤ 1 / 10` when the bad set is sufficiently far away.
* Proposition 3.3 (`stableValueMechanism`): `(1, 1 / 10)`-DP and exact probability-`1` release on
  a constant query.
* Proposition 3.4 (`exists_differentiallyPrivate_mode`): concrete 20-row dataset over the infinite
  universe `ℕ` whose mode `7` has gap `14 > 4 ⌈ln 10⌉₊ = 12`, released with probability
  `≥ 1 - 1 / 10`.
-/

namespace CslibFrontierTests.Privacy.LocalSensitivity

open Cslib Cslib.Privacy
open scoped ENNReal

example :
    let q : Bool → ℝ := fun b => if b then 1 else 0
    localSensitivity (fun _ _ : Bool => True) q true = 1 ∧
    ∀ M : Bool → PMF ℝ, DifferentiallyPrivate (fun _ _ => True) M (Real.log 3) 0 →
      ∃ x' : Bool, (M x').toOuterMeasure {y | |y - q x'| < 1 / 2} ≤ 3 / 4 := by
  intro q
  have hls : localSensitivity (fun _ _ : Bool => True) q true = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← localSensitivityAt_iff_localSensitivity_le ⟨true, trivial⟩]
      intro y _
      cases y <;> simp [q]
    · have := abs_sub_le_localSensitivity (Adj := fun _ _ : Bool => True) (q := q)
        (x := true) (y := false) trivial
      simpa [q] using this
  refine ⟨hls, fun M hM => ?_⟩
  obtain ⟨x', _, hx'⟩ := hM.localSensitivity_lower_bound q (x := true) trivial
  rw [hls, Real.exp_log (by norm_num), add_zero] at hx'
  refine ⟨x', hx'.trans_eq ?_⟩
  ennreal_to_real
  norm_num

example :
    DifferentiallyPrivate HammingAdjacent
      (proposeTestRelease (CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue (n := 4))
        1 one_pos 1 one_pos (1 / 10)) 2 (ENNReal.ofReal (1 / 10)) ∧
    (proposeTestRelease (CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue (n := 4))
      1 one_pos 1 one_pos (1 / 10) (fun _ => true)).toOuterMeasure {none} = 0 ∧
    DifferentiallyPrivate HammingAdjacent
      (stableValueMechanism (fun _ : Fin 4 → ℕ => (42 : ℕ)) 1 one_pos (1 / 10))
      1 (ENNReal.ofReal (1 / 10)) ∧
    (stableValueMechanism (fun _ : Fin 4 → ℕ => (42 : ℕ)) 1 one_pos (1 / 10)
      (fun _ => 0)).toOuterMeasure {some 42} = 1 := by
  refine ⟨?_, ?_, differentiallyPrivate_stableValueMechanism _ one_pos (by norm_num), ?_⟩
  · simpa only [mul_one] using differentiallyPrivate_proposeTestRelease
      (CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue (n := 4))
      one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 10)
  · rw [proposeTestRelease_eq_of_sensitivity one_pos one_pos (1 / 10)
      CslibFrontierTests.Privacy.DifferentialPrivacy.sensitivity_countTrue,
      PMF.toOuterMeasure_apply_singleton]
    simp [PMF.map_apply]
  · rw [stableValueMechanism_eq_pure_of_const 1 one_pos (1 / 10) (fun _ => rfl)]
    simp

/-- Concrete finite-distance Propose-Test-Release non-abort bound on a threshold query with
nonempty high-sensitivity region (`countTrue ≤ 1` jumps by `10 > 1`). -/
example :
    let q : (Fin 10 → Bool) → ℤ :=
      fun x => if CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue x ≤ 1 then 10 else 0
    (proposeTestRelease q 1 one_pos 1 one_pos (1 / 10) (fun _ => true)).toOuterMeasure {none} ≤
      ENNReal.ofReal (1 / 10) := by
  intro q
  have hlog : Real.log (1 / (1 / 10 : ℝ)) / 1 ≤ 3 := by
    rw [div_one, one_div_one_div, Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    rw [hpow]
    nlinarith [sq_nonneg (Real.exp 1)]
  refine proposeTestRelease_toOuterMeasure_none_le q one_pos one_pos (by norm_num) fun x' hx' => ?_
  have hd : hammingDist (fun _ : Fin 10 => true) x' < 6 := by
    have : (hammingDist (fun _ : Fin 10 => true) x' : ℝ) < (6 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hcount : 4 ≤ CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue x' := by
    have hfalse : (Finset.univ.filter fun i : Fin 10 => x' i ≠ true).card < 6 := by
      have heq : (Finset.univ.filter fun i : Fin 10 => x' i ≠ true) =
          (Finset.univ.filter fun i : Fin 10 => true ≠ x' i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
      simpa [hammingDist, heq] using hd
    have htrue : (Finset.univ.filter fun i : Fin 10 => x' i = true).card +
        (Finset.univ.filter fun i : Fin 10 => x' i ≠ true).card = 10 := by
      have hunion : (Finset.univ.filter fun i : Fin 10 => x' i = true) ∪
          (Finset.univ.filter fun i : Fin 10 => x' i ≠ true) = Finset.univ := by
        ext i; simp
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin 10 => x' i = true)
          (Finset.univ.filter fun i : Fin 10 => x' i ≠ true) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    have hct : CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue x' =
        ((Finset.univ.filter fun i : Fin 10 => x' i = true).card : ℤ) := by
      simp [CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue, Finset.sum_boole]
    omega
  intro y hy
  have hsens := CslibFrontierTests.Privacy.DifferentialPrivacy.sensitivity_countTrue hy
  have hy_ge : (3 : ℝ) ≤ (CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue y : ℝ) := by
    have hx'R : (4 : ℝ) ≤ (CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue x' : ℝ) := by
      exact_mod_cast hcount
    linarith [(abs_sub_le_iff.mp hsens).1]
  have hy_gt : ¬ CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue y ≤ 1 := by
    intro hle
    have : (CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue y : ℝ) ≤ 1 := by
      exact_mod_cast hle
    linarith
  have hx_gt : ¬ CslibFrontierTests.Privacy.DifferentialPrivacy.countTrue x' ≤ 1 := by omega
  simp [q, hx_gt, hy_gt]

example :
    ∃ M : (Fin 20 → ℕ) → PMF ℕ,
      DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / 10)) ∧
      1 - ENNReal.ofReal (1 / 10) ≤
        (M (fun i : Fin 20 => if i.val < 17 then 7 else 0)).toOuterMeasure {7} := by
  obtain ⟨M, hdp, hacc⟩ := exists_differentiallyPrivate_mode (ι := Fin 20) (X := ℕ)
    (ε := 1) one_pos (δ := 1 / 10) (by norm_num)
  refine ⟨M, hdp, hacc _ 7 fun b hb => ?_⟩
  have hlog : Real.log (1 / (1 / 10 : ℝ)) / 1 ≤ 3 := by
    rw [div_one, one_div_one_div, Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    rw [hpow]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hceil : ⌈Real.log (1 / (1 / 10 : ℝ)) / 1⌉₊ ≤ 3 := Nat.ceil_le.mpr (by exact_mod_cast hlog)
  have h7 : rowCount (fun i : Fin 20 => if i.val < 17 then 7 else 0) 7 = 17 := by
    rw [rowCount_apply]; decide
  have hb_le : rowCount (fun i : Fin 20 => if i.val < 17 then 7 else 0) b ≤ 3 := by
    rw [rowCount_apply]
    have hsub : (Finset.univ.filter fun i : Fin 20 => (if i.val < 17 then 7 else 0) = b) ⊆
        Finset.univ.filter fun i : Fin 20 => ¬ i.val < 17 := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hlt
      rw [ite_eq_left hlt] at hi
      exact hb hi.symm
    exact (Finset.card_le_card hsub).trans (by decide)
  omega

end CslibFrontierTests.Privacy.LocalSensitivity

/-! ### Private statistical query simulation -/

namespace CslibFrontierTests.Privacy.PrivateSQ

open Cslib Cslib.Privacy Cslib.MachineLearning Cslib.MachineLearning.StatisticalQuery
open Cslib.MachineLearning.PACLearning Cslib.Probability CslibFrontierTests.StatisticalQuery
open Finset MeasureTheory
open scoped ENNReal NNReal

/-- `quantizedQuerySum` attains Hamming sensitivity `1` on `signQuery`. -/
example :
    ∃ s₁ s₂ : Fin 1 → Unit × Bool, HammingAdjacent s₁ s₂ ∧
      |(quantizedQuerySum signQuery s₁ : ℝ) - (quantizedQuerySum signQuery s₂ : ℝ)| = 1 := by
  refine ⟨fun _ => ((), true), fun _ => ((), false), fun i _ j _ => Subsingleton.elim i j, ?_⟩
  have h1 : quantizedQuerySum signQuery (fun _ : Fin 1 => ((), true)) = -1 := by
    rw [quantizedQuerySum_eq]
    have hsum : (∑ _ : Fin 1, signQuery () true) / 2 = (-1 : ℝ) / 2 := by
      simp [signQuery, BitString.signVal_true]
    rw [hsum]
    exact Int.floor_eq_iff.mpr (by norm_num)
  have h2 : quantizedQuerySum signQuery (fun _ : Fin 1 => ((), false)) = 0 := by
    rw [quantizedQuerySum_eq]
    have hsum : (∑ _ : Fin 1, signQuery () false) / 2 = (1 : ℝ) / 2 := by
      simp [signQuery, BitString.signVal_false]
    rw [hsum]
    exact Int.floor_eq_iff.mpr (by norm_num)
  rw [h1, h2]
  norm_num

/-- With zero noise on a block of 4 `true`-labelled examples, `privateSimulateDet` on `signLearner`
returns `fun _ => true`. -/
example :
    privateSimulateDet 1 (fun _ => 0) (fun _ _ => ((), true) : Fin 1 → Fin 4 → Unit × Bool)
      signLearner = fun _ => true := by
  have hq : quantizedQuerySum signQuery (fun _ : Fin 4 => ((), true)) = -2 := by
    rw [quantizedQuerySum_eq]
    have hsum : (∑ _ : Fin 4, signQuery () true) / 2 = (-2 : ℝ) := by
      simp [signQuery, BitString.signVal_true]; norm_num
    rw [hsum]
    exact Int.floor_eq_iff.mpr (by norm_num)
  have hn : perturbedEmpirical signQuery (fun _ : Fin 4 => ((), true)) 0 = -3 / 4 := by
    rw [perturbedEmpirical_eq, hq]; norm_num
  rw [signLearner, privateSimulateDet_query_bind, hn, privateSimulateDet_pure]
  funext
  simp only [decide_eq_true_eq]
  norm_num

/-- Non-vacuous distribution-free private SQ witness on a 2-point domain `Bool` (`q = 1`, `m = 256`)
via `privateSimulateLearner_dp_and_accuracy_realizable_of_sampleSize`: the exact same named learner
is simultaneously pure `(1, 0)`-DP and `(1/4, 1/2)`-accurate across all realizable distributions on
`Bool × Bool` for the constant concepts `{fun _ => false, fun _ => true}`. -/
example :
    let φ : Query Bool := ⟨fun _ y => if y then 1 else -1, fun _ y => by cases y <;> norm_num⟩
    let A : OracleComp (spec Bool) (Bool → Bool) :=
      OracleComp.query φ >>= fun a => pure (fun _ => decide (0 ≤ a))
    let C : ConceptClass Bool Bool := {fun _ => false, fun _ => true}
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (privateSimulateLearner A 1 256 (by norm_num : (0 : ℝ) < 1)) 1 0 ∧
    ∀ (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ], μ ∈ realizableDistributions C →
      ∫⁻ S : LabeledSample Bool Bool (1 * 256),
        (privateSimulateLearner A 1 256 (by norm_num : (0 : ℝ) < 1) S).toOuterMeasure
          {h | optimalError μ C + ↑(⟨1 / 4, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ≥0) 1).val <
            error μ h}
        ∂(Measure.pi fun _ : Fin (1 * 256) => μ) ≤
          ↑(⟨1 / 2, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ≥0) 1).val := by
  let φ : Query Bool := ⟨fun _ y => if y then 1 else -1, fun _ y => by cases y <;> norm_num⟩
  let A : OracleComp (spec Bool) (Bool → Bool) :=
    OracleComp.query φ >>= fun a => pure (fun _ => decide (0 ≤ a))
  let C : ConceptClass Bool Bool := {fun _ => false, fun _ => true}
  have hq : OracleComp.IsQueryBounded A 1 :=
    OracleComp.IsCostBounded.liftBind φ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
  have hA : ∀ D : PMF Bool, Learns A D C (1 / 2) ((1 / 4 : ℝ≥0) : ℝ) := by
    intro D
    refine ⟨by norm_num, fun c hc h hh => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Set.mem_iUnion₂.mp hh
    have hconst (b : Bool) (hb : c = fun _ => b) :
        disagreement D (fun _ => b) (fun _ => decide (0 ≤ a)) ≤ ((1 / 4 : ℝ≥0) : ℝ) := by
      subst hb
      have hex : StatisticalQuery.expect D (fun _ => b) φ = if b then 1 else -1 := by
        simp only [StatisticalQuery.expect, φ, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
      have hle := abs_le.mp (show |a - StatisticalQuery.expect D (fun _ => b) φ| ≤ 1 / 2 from ha)
      rw [hex] at hle
      have hdec : decide (0 ≤ a) = b := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
          decide_eq_true_eq, not_le] at hle ⊢ <;> linarith
      simp only [disagreement, hdec, ↓reduceIte, mul_zero, sum_const_zero]
      positivity
    rcases hc with rfl | rfl
    · exact hconst false rfl
    · exact hconst true rfl
  have hlog : Real.log (4 * (1 : ℝ) / (1 / 2 : ℝ)) ≤ 7 := by
    have h8 : (4 * (1 : ℝ) / (1 / 2 : ℝ)) = 8 := by norm_num
    rw [h8]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  refine privateSimulateLearner_dp_and_accuracy_realizable_of_sampleSize
    (by norm_num : (0 : ℝ) < 1 / 2) hA hq (by norm_num : (0 : ℝ) < 1) ?_ ?_
  · push_cast
    rw [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
    linarith
  · push_cast; linarith

/-- Non-vacuous multi-query coupled private SQ witness for `lowDegree (Fin 3) 1` (`q = 4`,
`m = 4096`): the exact same named learner `privateSimulateLearner` is simultaneously pure
`(1, 0)`-DP with valid budget and `(1/4, 1/2)`-accurate for degree-`≤ 1` parities on 3 bits. -/
example :
    let C : ConceptClass (Fin 3 → Bool) Bool := {c | ∃ S : Finset (Fin 3), #S ≤ 1 ∧ c = parityOn S}
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (privateSimulateLearner (lowDegree (Fin 3) 1) 4 4096 (by norm_num : (0 : ℝ) < 1)) 1 0 ∧
    ∀ (μ : Measure ((Fin 3 → Bool) × Bool)) [IsProbabilityMeasure μ],
      μ ∈ realizable (PMF.uniformOfFintype (Fin 3 → Bool)) C →
      ∫⁻ S : LabeledSample (Fin 3 → Bool) Bool (4 * 4096),
        (privateSimulateLearner (lowDegree (Fin 3) 1) 4 4096
          (by norm_num : (0 : ℝ) < 1) S).toOuterMeasure
          {h | optimalError μ C + ↑(⟨1 / 4, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ≥0) 1).val <
            error μ h}
        ∂(Measure.pi fun _ : Fin (4 * 4096) => μ) ≤
          ↑(⟨1 / 2, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ≥0) 1).val := by
  have hcard : #{S : Finset (Fin 3) | #S ≤ 1} = 4 := by decide
  have hq : OracleComp.IsQueryBounded (lowDegree (Fin 3) 1) 4 := by
    simpa only [hcard] using isQueryBounded_lowDegree (ι := Fin 3) 1
  have hlearns : Learns (lowDegree (Fin 3) 1) (PMF.uniformOfFintype (Fin 3 → Bool))
      {c | ∃ S : Finset (Fin 3), #S ≤ 1 ∧ c = parityOn S} (1 / 4) ((1 / 4 : ℝ≥0) : ℝ) := by
    have h := learns_lowDegree_parityOn (ι := Fin 3) 1 (τ := 1 / 4) (by norm_num)
    rw [hcard] at h
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      (by norm_num at h; exact h : Learns _ _ _ (1 / 4) (1 / 4))
  refine privateSimulateLearner_dp_and_accuracy hlearns hq (by norm_num : (0 : ℝ) < 1) ?_
  have hexp32 : Real.exp (-32 : ℝ) ≤ 1 / 33 := by
    rw [Real.exp_neg]
    have h33 : (33 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
    rw [inv_le_comm₀ (Real.exp_pos 32) (by norm_num)]
    linarith
  have h1 : Real.exp (-((4096 : ℕ) * (1 / 4 : ℝ) ^ 2) / 8) ≤ 1 / 33 := by
    exact (Real.exp_le_exp.mpr (by norm_num)).trans hexp32
  have h2 : Real.exp (-(1 : ℝ) * ((4096 : ℕ) * (1 / 4 : ℝ) / 4 - 1 / 2)) ≤ 1 / 33 := by
    exact (Real.exp_le_exp.mpr (by norm_num)).trans hexp32
  push_cast
  linarith

end CslibFrontierTests.Privacy.PrivateSQ
