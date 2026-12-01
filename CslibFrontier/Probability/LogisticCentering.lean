/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.LogisticGrid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz

/-!
# Centering logistic indicators with a random bias

Let `Y` be a real random variable with the standard logistic law, `P(Y > s) = σ(-s)`
(`Real.sigmoid`). Its tails are exponential: `P(|Y| > s) ≤ 2 e^{-s}`
(`Cslib.measure_lt_abs_le_logistic`), so `E e^{|Y|/2} ≤ 3`
(`Cslib.integral_exp_abs_half_le_logistic`) and `E[Y² 1_{|Y| > s}] ≤ 96 e^{-s/4}`
(`Cslib.integral_sq_indicator_le_logistic`).

**Centering.** For a threshold `|t| ≤ M/2` and a bias `ξ` uniform on the `n` midpoints of `[-M, M]`
(`Cslib.midpointGrid`), the indicator `1_{Y > t - ξ}` has conditional mean, given `Y = y`, within
`1/n` of the line `c_t + y / (2M)` with `c_t = 1/2 - t/(2M)` when `|y| ≤ M/2`. Consequently, for a
pair law `π` of a second variable `X` with `Y`, the average pairing
`E_ξ E_π[X (1_{Y > t - ξ} - c_t)]` is within `‖X‖ √(1/n² + 9 · 96 e^{-M/8} / M²)` of
`E_π[X Y] / (2M)` (`Cslib.integral_centering_le`). This is the centering step of the
one-bias-per-site lemma [Anonymous, Lemma 12][Anonymous2026MonotoneCNF] (Section 5.2), applied there
to the pair laws of threshold flags [OpenAI2026HamiltonianPermanent, §§9–10].

## Main results

* `Cslib.measure_lt_abs_le_logistic`, `Cslib.integral_exp_abs_half_le_logistic`,
  `Cslib.integral_sq_indicator_le_logistic`: logistic tails.
* `Cslib.abs_card_lt_midpointGrid_sub_le`: counting midpoints above a level.
* `Cslib.integral_centering_le`: the centering estimate.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Lemma 12][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, §§9–10
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib

open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal

/-! ### Logistic tails -/

section Logistic

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Both tails of a logistic law: `P(|Y| > s) ≤ 2 e^{-s}`. -/
theorem measure_lt_abs_le_logistic (hμ : ∀ s, μ (Ioi s) = ENNReal.ofReal (sigmoid (-s)))
    (s : ℝ) : μ {y | s < |y|} ≤ ENNReal.ofReal (2 * exp (-s)) := by
  have hsplit : {y : ℝ | s < |y|} ⊆ Ioi s ∪ Iic (-s) := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    rcases le_total 0 y with h | h
    · left; rw [abs_of_nonneg h] at hy; exact hy
    · right; rw [abs_of_nonpos h] at hy; simp only [Set.mem_Iic]; linarith
  have hlow : μ (Iic (-s)) = ENNReal.ofReal (sigmoid (-s)) := by
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, hμ, neg_neg,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sigmoid_nonneg _), ← sigmoid_neg]
  calc μ {y | s < |y|} ≤ μ (Ioi s ∪ Iic (-s)) := measure_mono hsplit
    _ ≤ μ (Ioi s) + μ (Iic (-s)) := measure_union_le _ _
    _ = ENNReal.ofReal (sigmoid (-s)) + ENNReal.ofReal (sigmoid (-s)) := by rw [hμ, hlow]
    _ ≤ ENNReal.ofReal (2 * exp (-s)) := by
        rw [← ENNReal.ofReal_add (sigmoid_nonneg _) (sigmoid_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [sigmoid_le_exp (-s)])

/-- `∫ t in 0..a, e^{t/2} / 2 = e^{a/2} - 1`. -/
private theorem integral_exp_half (a : ℝ) :
    ∫ t in (0 : ℝ)..a, exp (t / 2) / 2 = exp (a / 2) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => exp (t / 2))
    (fun x _ => ?_)
    ((by fun_prop : Continuous fun t : ℝ => exp (t / 2) / 2).intervalIntegrable _ _)]
  · simp
  · have := ((hasDerivAt_id x).div_const 2).exp
    simp only [id] at this
    convert this using 1
    ring

/-- An exponential moment of a logistic law: `E e^{|Y|/2} ≤ 3`. -/
theorem integral_exp_abs_half_le_logistic
    (hμ : ∀ s, μ (Ioi s) = ENNReal.ofReal (sigmoid (-s))) :
    Integrable (fun y => exp (|y| / 2)) μ ∧ ∫ y, exp (|y| / 2) ∂μ ≤ 3 := by
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ (f := fun y => |y|)
    (g := fun t => exp (t / 2) / 2) (Filter.Eventually.of_forall fun y => abs_nonneg y)
    continuous_abs.measurable.aemeasurable
    (fun t _ => (by fun_prop : Continuous fun t : ℝ => exp (t / 2) / 2).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t => by positivity)
  simp only [integral_exp_half] at hlc
  have hint : IntegrableOn (fun t : ℝ => exp (-1 / 2 * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hbound : ∫⁻ t in Ioi 0, μ {y | t < |y|} * ENNReal.ofReal (exp (t / 2) / 2) ≤
      ENNReal.ofReal 2 := by
    calc ∫⁻ t in Ioi 0, μ {y | t < |y|} * ENNReal.ofReal (exp (t / 2) / 2)
        ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-1 / 2 * t)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          calc μ {y | t < |y|} * ENNReal.ofReal (exp (t / 2) / 2)
              ≤ ENNReal.ofReal (2 * exp (-t)) * ENNReal.ofReal (exp (t / 2) / 2) := by
                gcongr; exact measure_lt_abs_le_logistic hμ t
            _ = ENNReal.ofReal (exp (-1 / 2 * t)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [show 2 * exp (-t) * (exp (t / 2) / 2) = exp (-t) * exp (t / 2) by ring,
                  ← exp_add]
                ring_nf
      _ = ENNReal.ofReal 2 := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun t => (exp_pos _).le), integral_exp_mul_Ioi
            (by norm_num) 0]
          norm_num
  have hlin : ∫⁻ y, ENNReal.ofReal (exp (|y| / 2)) ∂μ ≤ ENNReal.ofReal 3 := by
    calc ∫⁻ y, ENNReal.ofReal (exp (|y| / 2)) ∂μ
        ≤ ∫⁻ y, (ENNReal.ofReal (exp (|y| / 2) - 1) + 1) ∂μ := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by
            have := one_le_exp (by positivity : (0 : ℝ) ≤ |y| / 2); linarith) zero_le_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ∫⁻ y, ENNReal.ofReal (exp (|y| / 2) - 1) ∂μ + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
      _ ≤ ENNReal.ofReal 2 + 1 := by rw [hlc]; gcongr
      _ = ENNReal.ofReal 3 := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) zero_le_one]; norm_num
  have hmeas : AEStronglyMeasurable (fun y => exp (|y| / 2)) μ := by
    fun_prop
  have hfin : Integrable (fun y => exp (|y| / 2)) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => (exp_pos _).le)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => (exp_pos _).le)
    hmeas]
  calc (∫⁻ y, ENNReal.ofReal (exp (|y| / 2)) ∂μ).toReal ≤ (ENNReal.ofReal 3).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = 3 := ENNReal.toReal_ofReal (by norm_num)

/-- The second moment of a logistic law beyond `s`: `E[Y² 1_{|Y| > s}] ≤ 96 e^{-s/4}`. -/
theorem integral_sq_indicator_le_logistic
    (hμ : ∀ s, μ (Ioi s) = ENNReal.ofReal (sigmoid (-s))) (s : ℝ) :
    Integrable (fun y => {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y) μ ∧
      ∫ y, {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y ∂μ ≤ 96 * exp (-s / 4) := by
  obtain ⟨hint, hle⟩ := integral_exp_abs_half_le_logistic hμ
  have hmeasS : MeasurableSet {y : ℝ | s < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hpt (y : ℝ) : {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y ≤
      32 * exp (-s / 4) * exp (|y| / 2) := by
    by_cases hy : s < |y|
    · rw [indicator_of_mem (by exact hy)]
      have hq := quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ |y| / 4)
      have h1 : y ^ 2 ≤ 32 * exp (|y| / 4) := by
        rw [← sq_abs]; nlinarith [abs_nonneg y]
      have h2 : exp (|y| / 4) ≤ exp (-s / 4) * exp (|y| / 2) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      nlinarith [exp_pos (|y| / 4)]
    · rw [indicator_of_notMem (by exact hy)]; positivity
  have hnn (y : ℝ) : 0 ≤ {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y :=
    indicator_nonneg (fun y _ => sq_nonneg y) y
  have hint2 : Integrable (fun y => {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y) μ := by
    refine Integrable.mono' (hint.const_mul (32 * exp (-s / 4))) ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · exact (Measurable.indicator (by fun_prop) hmeasS).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hnn y)]; exact hpt y
  refine ⟨hint2, ?_⟩
  calc ∫ y, {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y ∂μ
      ≤ ∫ y, 32 * exp (-s / 4) * exp (|y| / 2) ∂μ :=
        integral_mono hint2 (hint.const_mul _) hpt
    _ = 32 * exp (-s / 4) * ∫ y, exp (|y| / 2) ∂μ := integral_const_mul _ _
    _ ≤ 32 * exp (-s / 4) * 3 := by gcongr
    _ = 96 * exp (-s / 4) := by ring

end Logistic

/-! ### Counting midpoints -/

/-- **Counting midpoints above a level.** For `|a| ≤ M`, the number of the `n` midpoints of
`[-M, M]` above `a` is within `1` of `n (M - a) / (2M)`. -/
theorem abs_card_lt_midpointGrid_sub_le {n : ℕ} {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) :
    |((univ.filter fun ℓ : Fin n => a < midpointGrid n M ℓ).card : ℝ) - n * (M - a) / (2 * M)|
      ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_le] at ha
  set β : ℝ := ((a + M) * n / M - 1) / 2 with hβ
  have hβ0 : -1 / 2 ≤ β := by
    rw [hβ]; have : 0 ≤ (a + M) * n / M := by apply div_nonneg <;> nlinarith
    linarith
  have hβn : β ≤ n - 1 / 2 := by
    rw [hβ]
    have : (a + M) * n / M ≤ 2 * n := by rw [div_le_iff₀ hM]; nlinarith
    linarith
  have hkey (ℓ : Fin n) : a < midpointGrid n M ℓ ↔ β < (ℓ : ℝ) := by
    rw [midpointGrid, hβ]
    constructor <;> intro h
    · have h1 : (a + M) * n < (2 * ℓ + 1) * M := by
        have := (lt_div_iff₀ hn').mp (by linarith : a + M < (2 * (ℓ : ℝ) + 1) * M / n)
        linarith
      have h2 : (a + M) * n / M < 2 * ℓ + 1 := by rw [div_lt_iff₀ hM]; linarith
      linarith
    · have h2 : (a + M) * n / M < 2 * ℓ + 1 := by linarith
      rw [div_lt_iff₀ hM] at h2
      have : a + M < (2 * (ℓ : ℝ) + 1) * M / n := by rw [lt_div_iff₀ hn']; linarith
      linarith
  set b : ℤ := ⌊β⌋ with hb
  have hb1 : -1 ≤ b := by
    rw [hb, Int.le_floor]; push_cast; linarith
  have hbn : b + 1 ≤ n := by
    have : (b : ℝ) ≤ β := Int.floor_le β
    have h : (b : ℝ) < n := by linarith
    exact_mod_cast (Int.add_one_le_iff.mpr (by exact_mod_cast h))
  set N0 : ℕ := (b + 1).toNat with hN0
  have hN0z : (N0 : ℤ) = b + 1 := Int.toNat_of_nonneg (by omega)
  have hN0n : N0 ≤ n := by omega
  have hiff (ℓ : Fin n) : a < midpointGrid n M ℓ ↔ N0 ≤ (ℓ : ℕ) := by
    rw [hkey, ← Int.cast_natCast (R := ℝ), Int.floor_lt.symm.trans Int.lt_iff_add_one_le]
    rw [← hb]; omega
  have hcard : (univ.filter fun ℓ : Fin n => a < midpointGrid n M ℓ).card = n - N0 := by
    rw [Finset.filter_congr fun ℓ _ => hiff ℓ]
    rw [← Finset.card_map Fin.valEmbedding]
    have : (univ.filter fun ℓ : Fin n => N0 ≤ (ℓ : ℕ)).map Fin.valEmbedding =
        Finset.Ico N0 n := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      constructor
      · rintro ⟨ℓ, hℓ, rfl⟩; exact ⟨hℓ, ℓ.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
    rw [this, Nat.card_Ico]
  rw [hcard, Nat.cast_sub hN0n]
  have hN0r : (N0 : ℝ) = b + 1 := by exact_mod_cast hN0z
  have hfl1 : (b : ℝ) ≤ β := Int.floor_le β
  have hfl2 : β < b + 1 := Int.lt_floor_add_one β
  have heq : (n : ℝ) * (M - a) / (2 * M) = n - (β + 1 / 2) := by
    rw [hβ]; field_simp; ring
  rw [heq, hN0r, abs_le]
  constructor <;> linarith

/-- The grid-averaged centered indicator is within `1/n` of the line `y / (2M)` for
`|t|, |y| ≤ M/2`. -/
private theorem abs_expect_indicator_sub_le {n : ℕ} (hn : 0 < n) {M t y : ℝ} (hM : 0 < M)
    (ht : |t| ≤ M / 2) (hy : |y| ≤ M / 2) :
    |(𝔼 ℓ : Fin n, ((if t - midpointGrid n M ℓ < y then (1 : ℝ) else 0) - (1 / 2 - t / (2 * M))))
      - y / (2 * M)| ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : NeZero n := ⟨hn.ne'⟩
  have ha : |t - y| ≤ M := (abs_sub _ _).trans (by linarith)
  have hc := abs_card_lt_midpointGrid_sub_le (n := n) hM ha
  have hsum : 𝔼 ℓ : Fin n, ((if t - midpointGrid n M ℓ < y then (1 : ℝ) else 0) -
      (1 / 2 - t / (2 * M))) =
      ((univ.filter fun ℓ : Fin n => t - y < midpointGrid n M ℓ).card : ℝ) / n -
        (1 / 2 - t / (2 * M)) := by
    rw [expect_sub_distrib, Fintype.expect_const, Finset.expect_eq_sum_div_card, card_univ,
      Fintype.card_fin, ← Finset.sum_boole]
    congr 2
    exact Finset.sum_congr rfl fun ℓ _ => by
      simp only [show (t - midpointGrid n M ℓ < y) ↔ (t - y < midpointGrid n M ℓ) by
        constructor <;> intro h <;> linarith]
  rw [hsum]
  have hdiv : |((univ.filter fun ℓ : Fin n => t - y < midpointGrid n M ℓ).card : ℝ) / n -
      (M - (t - y)) / (2 * M)| ≤ 1 / n := by
    rw [show ((univ.filter fun ℓ : Fin n => t - y < midpointGrid n M ℓ).card : ℝ) / n -
        (M - (t - y)) / (2 * M) = (((univ.filter fun ℓ : Fin n => t - y <
          midpointGrid n M ℓ).card : ℝ) - n * (M - (t - y)) / (2 * M)) / n by
      field_simp, abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right hc hn'.le
  have : (M - (t - y)) / (2 * M) = 1 / 2 - t / (2 * M) + y / (2 * M) := by field_simp; ring
  rw [this] at hdiv
  convert hdiv using 2; ring

/-! ### Centering -/

/-- A centered indicator `1_p - c_t`, with `c_t = 1/2 - t/(2M)` for `|t| ≤ M/2`, lies in
`[-1, 1]`. -/
private theorem abs_indicator_sub_center_le {M t : ℝ} (hM : 0 < M) (ht : |t| ≤ M / 2) (p : Prop)
    [Decidable p] : |(if p then (1 : ℝ) else 0) - (1 / 2 - t / (2 * M))| ≤ 1 := by
  have hc0 : 0 ≤ 1 / 2 - t / (2 * M) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith [le_abs_self t]
  have hc1 : 1 / 2 - t / (2 * M) ≤ 1 := by
    have : -(t / (2 * M)) ≤ 1 / 2 := by
      rw [neg_le, le_div_iff₀ (by positivity)]; linarith [neg_abs_le t]
    linarith
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- The centered indicator averaged over the grid of biases. -/
private noncomputable def gridIndicator (n : ℕ) (M t y : ℝ) : ℝ :=
  𝔼 ℓ : Fin n, ((if t - midpointGrid n M ℓ < y then (1 : ℝ) else 0) - (1 / 2 - t / (2 * M)))

private theorem measurable_gridIndicator (n : ℕ) (M t : ℝ) : Measurable (gridIndicator n M t) := by
  unfold gridIndicator
  simp only [Finset.expect_eq_sum_div_card]
  refine Measurable.div_const (Finset.measurable_sum _ fun ℓ _ => ?_) _
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    measurable_const).sub measurable_const

/-- The grid-averaged centered indicator lies in `[-1, 1]` for `|t| ≤ M/2`. -/
private theorem abs_gridIndicator_le {n : ℕ} [NeZero n] {M t : ℝ} (hM : 0 < M)
    (ht : |t| ≤ M / 2) (y : ℝ) : |gridIndicator n M t y| ≤ 1 :=
  (abs_expect_le _ _).trans
    (expect_le univ_nonempty fun _ _ => abs_indicator_sub_center_le hM ht _)

/-- The squared error of the grid-averaged indicator against the line `y / (2M)`. -/
private theorem sq_gridIndicator_sub_le {n : ℕ} (hn : 0 < n) {M t : ℝ} (hM : 0 < M)
    (ht : |t| ≤ M / 2) (y : ℝ) :
    (gridIndicator n M t y - y / (2 * M)) ^ 2 ≤
      1 / n ^ 2 + 9 / M ^ 2 * {y : ℝ | M / 2 < |y|}.indicator (fun y => y ^ 2) y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_cases hy : M / 2 < |y|
  · rw [indicator_of_mem (by exact hy)]
    have hb := abs_gridIndicator_le (n := n) hM ht y
    have h1 : |gridIndicator n M t y - y / (2 * M)| ≤ 3 * |y| / M := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * M)]
      have : 1 ≤ 2 * |y| / M := by rw [le_div_iff₀ hM]; linarith
      have : |y| / (2 * M) = |y| / M / 2 := by ring
      have h2 : 2 * |y| / M = 2 * (|y| / M) := by ring
      have h3 : 3 * |y| / M = 3 * (|y| / M) := by ring
      linarith
    have h2 : (gridIndicator n M t y - y / (2 * M)) ^ 2 ≤ (3 * |y| / M) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (3 * |y| / M) ^ 2 = 9 / M ^ 2 * y ^ 2 := by
      rw [div_pow, mul_pow, sq_abs]; ring
    have h4 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
    linarith
  · rw [indicator_of_notMem (by exact hy)]
    push Not at hy
    have h1 := abs_expect_indicator_sub_le hn hM ht hy
    have h2 : (gridIndicator n M t y - y / (2 * M)) ^ 2 ≤ (1 / n) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [div_pow, one_pow] at h2
    linarith

/-- **Centering logistic indicators with a random bias.** Let `ν i` be pair laws of a variable
`X` with logistic variables `Y_i`, with `E X² = ‖X‖²` for every `i`, and suppose the barycenter
inequality `∑ i, E_{ν i}[X Y_i] ≤ 0`. For a threshold `|t| ≤ M/2` and a bias uniform on the `n`
midpoints of `[-M, M]`, the average over sites and biases of `E[X (1_{Y_i > t - ξ} - c_t)]` is at
most `√(1/n² + 864 e^{-M/8} / M²) ‖X‖`. -/
theorem integral_centering_le {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} (hn : 0 < n)
    {M t : ℝ} (hM : 0 < M) (ht : |t| ≤ M / 2) (ν : ι → Measure (ℝ × ℝ))
    [∀ i, IsProbabilityMeasure (ν i)]
    (hlog : ∀ i s, (ν i) {z | s < z.2} = ENNReal.ofReal (sigmoid (-s)))
    {Xn : ℝ} (hXn : 0 ≤ Xn) (hX : ∀ i, Integrable (fun z => z.1 ^ 2) (ν i))
    (hXsq : ∀ i, ∫ z, z.1 ^ 2 ∂ν i = Xn ^ 2) (hbar : ∑ i, ∫ z, z.1 * z.2 ∂ν i ≤ 0) :
    𝔼 i, 𝔼 ℓ : Fin n, ∫ z, z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ) else 0) -
      (1 / 2 - t / (2 * M))) ∂ν i ≤ √(1 / n ^ 2 + 864 * exp (-M / 8) / M ^ 2) * Xn := by
  have : NeZero n := ⟨hn.ne'⟩
  set K := 1 / (n : ℝ) ^ 2 + 864 * exp (-M / 8) / M ^ 2 with hK
  -- One site.
  have hsite (i : ι) : 𝔼 ℓ : Fin n, ∫ z, z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ)
      else 0) - (1 / 2 - t / (2 * M))) ∂ν i ≤
      (∫ z, z.1 * z.2 ∂ν i) / (2 * M) + √K * Xn := by
    -- The marginal of the second coordinate is logistic.
    set μ := (ν i).map Prod.snd with hμdef
    have hμprob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    have hμ (s : ℝ) : μ (Ioi s) = ENNReal.ofReal (sigmoid (-s)) := by
      rw [hμdef, Measure.map_apply measurable_snd measurableSet_Ioi]; exact hlog i s
    obtain ⟨hind, hindle⟩ := integral_sq_indicator_le_logistic hμ (M / 2)
    -- Integrability.
    have hX1 : Integrable (fun z : ℝ × ℝ => z.1) (ν i) := by
      refine Integrable.mono' (g := fun z : ℝ × ℝ => z.1 ^ 2 + 1) ((hX i).add (integrable_const 1))
        measurable_fst.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      change |z.1| ≤ z.1 ^ 2 + 1
      nlinarith [abs_nonneg z.1, sq_abs z.1, sq_nonneg (|z.1| - 1)]
    have hY2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) (ν i) := by
      -- Beyond `-1` the indicator is everything.
      have h := (integral_sq_indicator_le_logistic hμ (-1)).1
      have huniv : {y : ℝ | -1 < |y|}.indicator (fun y => y ^ 2) = fun y => y ^ 2 :=
        funext fun y => indicator_of_mem (show -1 < |y| by linarith [abs_nonneg y]) _
      rw [huniv] at h
      exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp h
    have hXY : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (ν i) := by
      refine Integrable.mono' (g := fun z : ℝ × ℝ => (z.1 ^ 2 + z.2 ^ 2) / 2)
        (((hX i).add hY2).div_const 2) (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
      change ‖z.1 * z.2‖ ≤ (z.1 ^ 2 + z.2 ^ 2) / 2
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_abs z.1, sq_abs z.2, sq_nonneg (|z.1| - |z.2|)]
    set φ := gridIndicator n M t with hφ
    have hφm : Measurable φ := measurable_gridIndicator n M t
    have hφint : Integrable (fun z : ℝ × ℝ => z.1 * φ z.2) (ν i) := by
      refine Integrable.mono' (g := fun z : ℝ × ℝ => |z.1|) hX1.abs
        (measurable_fst.mul (hφm.comp measurable_snd)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      change ‖z.1 * φ z.2‖ ≤ |z.1|
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_gridIndicator_le hM ht _)
    -- Swap the average over biases with the integral.
    have hswap : 𝔼 ℓ : Fin n, ∫ z, z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ)
        else 0) - (1 / 2 - t / (2 * M))) ∂ν i = ∫ z, z.1 * φ z.2 ∂ν i := by
      have hint_f (ℓ : Fin n) : Integrable (fun z : ℝ × ℝ => z.1 * ((if t - midpointGrid n M ℓ <
          z.2 then (1 : ℝ) else 0) - (1 / 2 - t / (2 * M)))) (ν i) := by
        refine Integrable.mono' (g := fun z : ℝ × ℝ => |z.1|) hX1.abs ?_
          (Filter.Eventually.of_forall fun z => ?_)
        · exact (measurable_fst.mul ((Measurable.ite (measurableSet_lt measurable_const
            measurable_snd) measurable_const measurable_const).sub
            measurable_const)).aestronglyMeasurable
        · change ‖z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ) else 0) -
            (1 / 2 - t / (2 * M)))‖ ≤ |z.1|
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_sub_center_le hM ht _)
      have hfun : (fun z : ℝ × ℝ => z.1 * φ z.2) = fun z => 𝔼 ℓ : Fin n,
          z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ) else 0) -
            (1 / 2 - t / (2 * M))) := by
        funext z; rw [hφ]; unfold gridIndicator; rw [mul_expect]
      rw [hfun]
      simp only [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin]
      rw [integral_div, integral_finsetSum _ fun ℓ _ => hint_f ℓ]
    set e : ℝ → ℝ := fun y => φ y - y / (2 * M) with he
    have hprod : Integrable (fun z : ℝ × ℝ => z.1 * e z.2) (ν i) := by
      have : (fun z : ℝ × ℝ => z.1 * e z.2) = fun z => z.1 * φ z.2 - z.1 * z.2 / (2 * M) := by
        funext z; simp only [he]; ring
      rw [this]; exact hφint.sub (hXY.div_const _)
    have hsplit : ∫ z, z.1 * φ z.2 ∂ν i =
        (∫ z, z.1 * z.2 ∂ν i) / (2 * M) + ∫ z, z.1 * e z.2 ∂ν i := by
      have h1 : (fun z : ℝ × ℝ => z.1 * φ z.2) =
          fun z => z.1 * z.2 / (2 * M) + z.1 * e z.2 := by
        funext z; simp only [he]; ring
      rw [h1, integral_add (hXY.div_const _) hprod, integral_div]
    have hCS : ∫ z, z.1 * e z.2 ∂ν i ≤ √K * Xn := by
      have hem : Measurable e := hφm.sub (measurable_id.div_const _)
      have hmeasS : MeasurableSet {y : ℝ | M / 2 < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hindν : Integrable (fun z : ℝ × ℝ =>
          {y : ℝ | M / 2 < |y|}.indicator (fun y => y ^ 2) z.2) (ν i) :=
        (integrable_map_measure (Measurable.indicator (by fun_prop) hmeasS).aestronglyMeasurable
          measurable_snd.aemeasurable).mp hind
      have hbound (z : ℝ × ℝ) : e z.2 ^ 2 ≤ 1 / n ^ 2 + 9 / M ^ 2 *
          {y : ℝ | M / 2 < |y|}.indicator (fun y => y ^ 2) z.2 := by
        simp only [he, hφ]; exact sq_gridIndicator_sub_le hn hM ht z.2
      have he2 : Integrable (fun z : ℝ × ℝ => e z.2 ^ 2) (ν i) := by
        refine Integrable.mono' (g := fun z : ℝ × ℝ => 1 / (n : ℝ) ^ 2 + 9 / M ^ 2 *
            {y : ℝ | M / 2 < |y|}.indicator (fun y => y ^ 2) z.2)
          ((integrable_const (1 / (n : ℝ) ^ 2)).add (hindν.const_mul (9 / M ^ 2)))
          ((hem.comp measurable_snd).pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        change ‖e z.2 ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound z
      have hint_e : ∫ z, e z.2 ^ 2 ∂ν i ≤ K := by
        calc ∫ z, e z.2 ^ 2 ∂ν i ≤ ∫ z, (1 / (n : ℝ) ^ 2 + 9 / M ^ 2 *
              {y : ℝ | M / 2 < |y|}.indicator (fun y => y ^ 2) z.2) ∂ν i :=
            integral_mono he2 ((integrable_const (1 / (n : ℝ) ^ 2)).add
              (hindν.const_mul (9 / M ^ 2))) hbound
          _ = 1 / (n : ℝ) ^ 2 + 9 / M ^ 2 *
              ∫ y, {y : ℝ | M / 2 < |y|}.indicator (fun y => y ^ 2) y ∂μ := by
            rw [integral_add (integrable_const (1 / (n : ℝ) ^ 2)) (hindν.const_mul (9 / M ^ 2)),
              integral_const,
              integral_const_mul, hμdef, integral_map measurable_snd.aemeasurable
                (Measurable.indicator (by fun_prop) hmeasS).aestronglyMeasurable]
            simp
          _ ≤ 1 / (n : ℝ) ^ 2 + 9 / M ^ 2 * (96 * exp (-(M / 2) / 4)) := by gcongr
          _ = K := by rw [hK]; ring_nf
      have hcs := sq_integral_mul_le (hX i) he2 hprod
      rw [hXsq i] at hcs
      have hK0 : 0 ≤ K := by rw [hK]; positivity
      have h3 : (∫ z, z.1 * e z.2 ∂ν i) ^ 2 ≤ (√K * Xn) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK0]
        calc (∫ z, z.1 * e z.2 ∂ν i) ^ 2 ≤ Xn ^ 2 * ∫ z, e z.2 ^ 2 ∂ν i := hcs
          _ ≤ Xn ^ 2 * K := mul_le_mul_of_nonneg_left hint_e (sq_nonneg _)
          _ = K * Xn ^ 2 := by ring
      exact abs_le_of_sq_le_sq' h3 (by positivity) |>.2
    rw [hswap, hsplit]; linarith
  -- Average over sites.
  calc 𝔼 i, 𝔼 ℓ : Fin n, ∫ z, z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ) else 0) -
        (1 / 2 - t / (2 * M))) ∂ν i
      ≤ 𝔼 i, ((∫ z, z.1 * z.2 ∂ν i) / (2 * M) + √K * Xn) := expect_le_expect fun i _ => hsite i
    _ = (𝔼 i, ∫ z, z.1 * z.2 ∂ν i) / (2 * M) + √K * Xn := by
        rw [expect_add_distrib, Fintype.expect_const, expect_div]
    _ ≤ √K * Xn := by
        have : 𝔼 i, ∫ z, z.1 * z.2 ∂ν i ≤ 0 := by
          rw [Finset.expect_eq_sum_div_card]
          exact div_nonpos_of_nonpos_of_nonneg hbar (by positivity)
        have : (𝔼 i, ∫ z, z.1 * z.2 ∂ν i) / (2 * M) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg this (by positivity)
        linarith

end Cslib
