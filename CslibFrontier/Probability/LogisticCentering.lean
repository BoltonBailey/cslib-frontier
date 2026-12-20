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
import CslibFrontier.Tactic.LinarithCast

/-!
# Centering logistic indicators with a random bias

Let `Y` be a real random variable with the standard logistic law, `P(Y > s) = σ(-s)`
(`Real.sigmoid`). Its tails are exponential: `P(|Y| > s) ≤ 2 e^{-s}`
(`Cslib.measure_lt_abs_le_logistic`), so `E e^{|Y|/2} ≤ 3`
(`Cslib.integral_exp_abs_half_le_logistic`) and `E[Y² 1_{|Y| > s}] ≤ 96 e^{-s/4}`
(`Cslib.integral_sq_indicator_le_logistic`).

**Centering.** For a threshold `|t| ≤ M/2` and a bias `ξ` uniform on the `n` midpoints of `[-M, M]`
(`Cslib.midpointGrid`), the indicator `1_{Y > t - ξ}` has conditional mean within `1/n` of the line
`c_t + y / (2M)` with `c_t = 1/2 - t/(2M)` when `|y| ≤ M/2`. Averaging over sites gives
`Cslib.integral_centering_le`, the centering step of the one-bias-per-site lemma
[Anonymous, Lemma 12][Anonymous2026MonotoneCNF] (Section 5.2), applied there to the pair laws of
threshold flags [OpenAI2026HamiltonianPermanent, §§9–10].

## Main results

* `Cslib.measure_lt_abs_le_logistic`, `Cslib.integral_exp_abs_half_le_logistic`,
  `Cslib.integral_sq_indicator_le_logistic`: logistic tails.
* `Cslib.abs_card_lt_midpointGrid_sub_le`: counting midpoints above a level.
* `Cslib.integral_centering_le`: multi-site centering estimate.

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
  have hsplit : {y : ℝ | s < |y|} ⊆ Ioi s ∪ Iic (-s) := fun y (hy : s < |y|) => by
    rcases lt_abs.mp hy with h | h
    · exact Or.inl h
    · exact Or.inr (show y ≤ -s by linarith)
  have hlow : μ (Iic (-s)) = ENNReal.ofReal (sigmoid (-s)) := by
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, hμ, neg_neg,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sigmoid_nonneg _), ← sigmoid_neg]
  calc μ {y | s < |y|} ≤ μ (Ioi s ∪ Iic (-s)) := measure_mono hsplit
    _ ≤ μ (Ioi s) + μ (Iic (-s)) := measure_union_le _ _
    _ = ENNReal.ofReal (sigmoid (-s) + sigmoid (-s)) := by
        rw [hμ, hlow, ← ENNReal.ofReal_add (sigmoid_nonneg _) (sigmoid_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * exp (-s)) :=
        ENNReal.ofReal_le_ofReal (by linarith [sigmoid_le_exp (-s)])

/-- `∫ t in 0..a, e^{t/2} / 2 = e^{a/2} - 1`. -/
private theorem integral_exp_half (a : ℝ) :
    ∫ t in (0 : ℝ)..a, exp (t / 2) / 2 = exp (a / 2) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => exp (t / 2))
    (fun x _ => (((hasDerivAt_id x).div_const 2).exp).congr_deriv (by
      dsimp only [id_eq]
      ring))
    ((by fun_prop : Continuous fun t : ℝ => exp (t / 2) / 2).intervalIntegrable _ _)]
  simp

/-- An exponential moment of a logistic law: `E e^{|Y|/2} ≤ 3`. -/
theorem integral_exp_abs_half_le_logistic
    (hμ : ∀ s, μ (Ioi s) = ENNReal.ofReal (sigmoid (-s))) :
    Integrable (fun y => exp (|y| / 2)) μ ∧ ∫ y, exp (|y| / 2) ∂μ ≤ 3 := by
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ (f := fun y => |y|)
    (g := fun t => exp (t / 2) / 2) (Filter.Eventually.of_forall abs_nonneg) (by fun_prop)
    (fun t _ => (by fun_prop : Continuous fun t : ℝ => exp (t / 2) / 2).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t => by positivity)
  simp only [integral_exp_half] at hlc
  have hint : IntegrableOn (fun t : ℝ => exp (-1 / 2 * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hbound : ∫⁻ t in Ioi 0, μ {y | t < |y|} * ENNReal.ofReal (exp (t / 2) / 2) ≤
      ENNReal.ofReal 2 := by
    calc ∫⁻ t in Ioi 0, μ {y | t < |y|} * ENNReal.ofReal (exp (t / 2) / 2)
        ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-1 / 2 * t)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
          calc μ {y | t < |y|} * ENNReal.ofReal (exp (t / 2) / 2)
              ≤ ENNReal.ofReal (2 * exp (-t)) * ENNReal.ofReal (exp (t / 2) / 2) := by
                gcongr
                exact measure_lt_abs_le_logistic hμ t
            _ = ENNReal.ofReal (exp (-1 / 2 * t)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [show 2 * exp (-t) * (exp (t / 2) / 2) = exp (-t) * exp (t / 2) by ring,
                  ← exp_add]
                ring_nf
      _ = ENNReal.ofReal 2 := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ => by positivity),
            integral_exp_mul_Ioi (by norm_num) 0]
          norm_num
  have hlin : ∫⁻ y, ENNReal.ofReal (exp (|y| / 2)) ∂μ ≤ ENNReal.ofReal 3 := by
    calc ∫⁻ y, ENNReal.ofReal (exp (|y| / 2)) ∂μ
        = ∫⁻ y, (ENNReal.ofReal (exp (|y| / 2) - 1) + 1) ∂μ := lintegral_congr fun y => by
          have hexp1 : 0 ≤ exp (|y| / 2) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hexp1 zero_le_one, sub_add_cancel]
      _ = ∫⁻ y, ENNReal.ofReal (exp (|y| / 2) - 1) ∂μ + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
      _ ≤ ENNReal.ofReal 2 + 1 := by
          rw [hlc]
          gcongr
      _ = ENNReal.ofReal 3 := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) zero_le_one]
          norm_num
  have hmeas : AEStronglyMeasurable (fun y => exp (|y| / 2)) μ := by fun_prop
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ => by positivity)).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity) hmeas]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hlin

/-- The second moment of a logistic law beyond `s`: `E[Y² 1_{|Y| > s}] ≤ 96 e^{-s/4}`. -/
theorem integral_sq_indicator_le_logistic
    (hμ : ∀ s, μ (Ioi s) = ENNReal.ofReal (sigmoid (-s))) (s : ℝ) :
    Integrable (fun y => {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y) μ ∧
      ∫ y, {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y ∂μ ≤ 96 * exp (-s / 4) := by
  obtain ⟨hint, hle⟩ := integral_exp_abs_half_le_logistic hμ
  have hmeasS : MeasurableSet {y : ℝ | s < |y|} := measurableSet_lt measurable_const (by fun_prop)
  have hpt (y : ℝ) : {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y ≤
      32 * exp (-s / 4) * exp (|y| / 2) := by
    by_cases hy : s < |y|
    · rw [indicator_of_mem hy]
      have hq := quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ |y| / 4)
      have h1 : y ^ 2 ≤ 32 * exp (|y| / 4) := by
        rw [← sq_abs]
        nlinarith [abs_nonneg y]
      have h2 : exp (|y| / 4) ≤ exp (-s / 4) * exp (|y| / 2) := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith)
      nlinarith [exp_pos (|y| / 4)]
    · rw [indicator_of_notMem hy]
      positivity
  have hint2 : Integrable (fun y => {y : ℝ | s < |y|}.indicator (fun y => y ^ 2) y) μ :=
    (hint.const_mul (32 * exp (-s / 4))).mono'
      (Measurable.indicator (by fun_prop) hmeasS).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) y)]
        exact hpt y)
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
    have : 0 ≤ (a + M) * n / M := div_nonneg (by nlinarith) hM.le
    linarith [hβ]
  have hβn : β ≤ n - 1 / 2 := by
    have : (a + M) * n / M ≤ 2 * n := (div_le_iff₀ hM).mpr (by nlinarith)
    linarith [hβ]
  have hkey (ℓ : Fin n) : a < midpointGrid n M ℓ ↔ β < (ℓ : ℝ) := by
    rw [midpointGrid, hβ, ← sub_lt_iff_lt_add', sub_neg_eq_add, lt_div_iff₀ hn', ← div_lt_iff₀ hM]
    constructor <;> intro h <;> linarith
  set b : ℤ := ⌊β⌋ with hb
  have hb1 : -1 ≤ b := Int.le_floor.mpr (by cast_linarith)
  have hbn : b + 1 ≤ n :=
    Int.add_one_le_iff.mpr (Int.cast_lt.mp (by cast_linarith [Int.floor_le β] : (b : ℝ) < n))
  set N0 : ℕ := (b + 1).toNat
  have hN0z : (N0 : ℤ) = b + 1 := Int.toNat_of_nonneg (by omega)
  have hN0n : N0 ≤ n := by omega
  have hiff (ℓ : Fin n) : a < midpointGrid n M ℓ ↔ N0 ≤ (ℓ : ℕ) := by
    rw [hkey, ← Int.cast_natCast (R := ℝ), Int.floor_lt.symm.trans Int.lt_iff_add_one_le, ← hb]
    omega
  have hcard : (univ.filter fun ℓ : Fin n => a < midpointGrid n M ℓ).card = n - N0 := by
    rw [Finset.filter_congr fun ℓ _ => hiff ℓ, ← Finset.card_map Fin.valEmbedding,
      show (univ.filter fun ℓ : Fin n => N0 ≤ (ℓ : ℕ)).map Fin.valEmbedding = Finset.Ico N0 n from
        Finset.ext fun x => by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.valEmbedding_apply, Finset.mem_Ico]
          exact ⟨fun ⟨ℓ, hℓ, hx⟩ => hx ▸ ⟨hℓ, ℓ.isLt⟩, fun ⟨h1, h2⟩ => ⟨⟨x, h2⟩, h1, rfl⟩⟩,
      Nat.card_Ico]
  rw [hcard, Nat.cast_sub hN0n, show (n : ℝ) * (M - a) / (2 * M) = n - (β + 1 / 2) by
    rw [hβ]
    field_simp
    ring, abs_le]
  constructor <;> cast_linarith [Int.floor_le β, Int.lt_floor_add_one β]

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
      (1 / 2 - t / (2 * M) + y / (2 * M))| ≤ 1 / n := by
    rw [show ((univ.filter fun ℓ : Fin n => t - y < midpointGrid n M ℓ).card : ℝ) / n -
        (1 / 2 - t / (2 * M) + y / (2 * M)) = (((univ.filter fun ℓ : Fin n => t - y <
          midpointGrid n M ℓ).card : ℝ) - n * (M - (t - y)) / (2 * M)) / n by
      field_simp
      ring, abs_div, abs_of_pos hn']
    gcongr
  convert hdiv using 2
  ring

/-! ### Centering -/

/-- A centered indicator `1_p - c_t`, with `c_t = 1/2 - t/(2M)` for `|t| ≤ M/2`, lies in
`[-1, 1]`. -/
private theorem abs_indicator_sub_center_le {M t : ℝ} (hM : 0 < M) (ht : |t| ≤ M / 2) (p : Prop)
    [Decidable p] : |(if p then (1 : ℝ) else 0) - (1 / 2 - t / (2 * M))| ≤ 1 := by
  have ht' : |t / (2 * M)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * M), div_le_iff₀ (by positivity)]
    linarith
  rw [abs_le] at ht'
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- The centered indicator averaged over the `n`-point midpoint grid of biases on `[-M, M]`. -/
private noncomputable def gridIndicator (n : ℕ) (M t y : ℝ) : ℝ :=
  𝔼 ℓ : Fin n, ((if t - midpointGrid n M ℓ < y then (1 : ℝ) else 0) - (1 / 2 - t / (2 * M)))

@[local fun_prop]
private theorem measurable_gridIndicator (n : ℕ) (M t : ℝ) : Measurable (gridIndicator n M t) := by
  unfold gridIndicator
  simp only [Finset.expect_eq_sum_div_card]
  refine Measurable.div_const (Finset.measurable_sum _ fun ℓ _ => ?_) _
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
    (by fun_prop)).sub (by fun_prop)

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
  · rw [indicator_of_mem hy]
    have h1 : |gridIndicator n M t y - y / (2 * M)| ≤ 3 * |y| / M := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * M), le_div_iff₀ hM, add_mul,
        show |y| / (2 * M) * M = |y| / 2 by field_simp]
      nlinarith [abs_gridIndicator_le (n := n) hM ht y]
    have h2 : (gridIndicator n M t y - y / (2 * M)) ^ 2 ≤ 9 / M ^ 2 * y ^ 2 := by
      rw [← sq_abs, show 9 / M ^ 2 * y ^ 2 = (3 * |y| / M) ^ 2 by
        rw [div_pow, mul_pow, sq_abs]
        ring]
      gcongr
    linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 by positivity]
  · rw [indicator_of_notMem hy, mul_zero, add_zero, ← sq_abs,
      show 1 / (n : ℝ) ^ 2 = (1 / (n : ℝ)) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_expect_indicator_sub_le hn hM ht (not_lt.mp hy)) 2

/-- Mean-squared approximation error of `gridIndicator n M t` against `y ↦ y / (2M)` under a
standard logistic law `μ`. -/
private theorem integral_sq_gridIndicator_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ s, μ (Ioi s) = ENNReal.ofReal (sigmoid (-s)))
    {n : ℕ} (hn : 0 < n) {M t : ℝ} (hM : 0 < M) (ht : |t| ≤ M / 2) :
    Integrable (fun y => (gridIndicator n M t y - y / (2 * M)) ^ 2) μ ∧
      ∫ y, (gridIndicator n M t y - y / (2 * M)) ^ 2 ∂μ ≤
        1 / (n : ℝ) ^ 2 + 864 * exp (-M / 8) / M ^ 2 := by
  obtain ⟨hind, hindle⟩ := integral_sq_indicator_le_logistic hμ (M / 2)
  have hdom : Integrable (fun y => 1 / (n : ℝ) ^ 2 +
      9 / M ^ 2 * {y : ℝ | M / 2 < |y|}.indicator (fun y => y ^ 2) y) μ :=
    (integrable_const _).add (hind.const_mul _)
  have he2 : Integrable (fun y => (gridIndicator n M t y - y / (2 * M)) ^ 2) μ :=
    hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_gridIndicator_sub_le hn hM ht y)
  refine ⟨he2, ?_⟩
  calc ∫ y, (gridIndicator n M t y - y / (2 * M)) ^ 2 ∂μ
      ≤ ∫ y, (1 / (n : ℝ) ^ 2 +
          9 / M ^ 2 * {y : ℝ | M / 2 < |y|}.indicator (fun y => y ^ 2) y) ∂μ :=
        integral_mono he2 hdom (sq_gridIndicator_sub_le hn hM ht)
    _ = 1 / (n : ℝ) ^ 2 +
          9 / M ^ 2 * ∫ y, {y : ℝ | M / 2 < |y|}.indicator (fun y => y ^ 2) y ∂μ := by
        rw [integral_add (integrable_const _) (hind.const_mul _), integral_const,
          integral_const_mul]
        simp
    _ ≤ 1 / (n : ℝ) ^ 2 + 9 / M ^ 2 * (96 * exp (-(M / 2) / 4)) := by gcongr
    _ = 1 / (n : ℝ) ^ 2 + 864 * exp (-M / 8) / M ^ 2 := by ring_nf

/-- Single-site centering estimate for a pair law `ν` whose second marginal is standard logistic
and whose first marginal has second moment `Xn²`. -/
private theorem integral_centering_one_site_le {n : ℕ} (hn : 0 < n) {M t : ℝ} (hM : 0 < M)
    (ht : |t| ≤ M / 2) (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hlog : ∀ s, ν {z | s < z.2} = ENNReal.ofReal (sigmoid (-s)))
    {Xn : ℝ} (hXn : 0 ≤ Xn) (hX : Integrable (fun z => z.1 ^ 2) ν)
    (hXsq : ∫ z, z.1 ^ 2 ∂ν = Xn ^ 2) :
    𝔼 ℓ : Fin n, ∫ z, z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ) else 0) -
        (1 / 2 - t / (2 * M))) ∂ν ≤
      (∫ z, z.1 * z.2 ∂ν) / (2 * M) + √(1 / (n : ℝ) ^ 2 + 864 * exp (-M / 8) / M ^ 2) * Xn := by
  have : NeZero n := ⟨hn.ne'⟩
  set K := 1 / (n : ℝ) ^ 2 + 864 * exp (-M / 8) / M ^ 2
  set μ := ν.map Prod.snd
  have hμprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hμ (s : ℝ) : μ (Ioi s) = ENNReal.ofReal (sigmoid (-s)) := by
    rw [Measure.map_apply measurable_snd measurableSet_Ioi]
    exact hlog s
  have hX1 : Integrable (fun z : ℝ × ℝ => z.1) ν :=
    (hX.add (integrable_const 1)).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => by
      change |z.1| ≤ z.1 ^ 2 + 1
      nlinarith [abs_nonneg z.1, sq_abs z.1, sq_nonneg (|z.1| - 1)])
  have hY2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) ν := by
    have h := (integral_sq_indicator_le_logistic hμ (-1)).1
    rw [show {y : ℝ | -1 < |y|}.indicator (fun y => y ^ 2) = fun y => y ^ 2 from
      funext fun y => indicator_of_mem (show -1 < |y| by linarith [abs_nonneg y]) _] at h
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp h
  have hXY : Integrable (fun z : ℝ × ℝ => z.1 * z.2) ν :=
    ((hX.add hY2).div_const 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => by
      change |z.1 * z.2| ≤ (z.1 ^ 2 + z.2 ^ 2) / 2
      rw [abs_mul]
      nlinarith [sq_abs z.1, sq_abs z.2, sq_nonneg (|z.1| - |z.2|)])
  have hint_bdd (g : ℝ → ℝ) (hgm : Measurable g) (hgb : ∀ y, |g y| ≤ 1) :
      Integrable (fun z : ℝ × ℝ => z.1 * g z.2) ν :=
    hX1.abs.mono' (by fun_prop) (Filter.Eventually.of_forall fun z => by
      change |z.1 * g z.2| ≤ |z.1|
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hgb z.2))
  set φ := gridIndicator n M t
  have hφint : Integrable (fun z : ℝ × ℝ => z.1 * φ z.2) ν :=
    hint_bdd φ (by fun_prop) (abs_gridIndicator_le hM ht)
  have hswap : 𝔼 ℓ : Fin n, ∫ z, z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ)
      else 0) - (1 / 2 - t / (2 * M))) ∂ν = ∫ z, z.1 * φ z.2 ∂ν := by
    have hfun : (fun z : ℝ × ℝ => z.1 * φ z.2) = fun z => 𝔼 ℓ : Fin n,
        z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ) else 0) -
          (1 / 2 - t / (2 * M))) := funext fun z => by
      simp only [φ, gridIndicator, mul_expect]
    rw [hfun]
    simp only [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin]
    rw [integral_div, integral_finsetSum _ fun ℓ _ =>
      hint_bdd (fun y => (if t - midpointGrid n M ℓ < y then (1 : ℝ) else 0) -
        (1 / 2 - t / (2 * M)))
        ((Measurable.ite (measurableSet_lt measurable_const measurable_id)
          (by fun_prop) (by fun_prop)).sub (by fun_prop)) fun _ =>
        abs_indicator_sub_center_le hM ht _]
  set e : ℝ → ℝ := fun y => φ y - y / (2 * M)
  have hsub : (fun z : ℝ × ℝ => z.1 * e z.2) = fun z => z.1 * φ z.2 - z.1 * z.2 / (2 * M) :=
    funext fun z => by
      dsimp only [e]
      ring
  have hsplit : ∫ z, z.1 * e z.2 ∂ν =
      ∫ z, z.1 * φ z.2 ∂ν - (∫ z, z.1 * z.2 ∂ν) / (2 * M) := by
    rw [hsub, integral_sub hφint (hXY.div_const _), integral_div]
  obtain ⟨he2_μ, hint_e_μ⟩ := integral_sq_gridIndicator_sub_le hμ hn hM ht
  have he2 : Integrable (fun z : ℝ × ℝ => e z.2 ^ 2) ν :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).mp he2_μ
  have hint_e : ∫ z, e z.2 ^ 2 ∂ν ≤ K := by
    rwa [integral_map (by fun_prop) (by fun_prop)] at hint_e_μ
  have hcs := hXsq ▸ sq_integral_mul_le hX he2 (hsub ▸ hφint.sub (hXY.div_const _))
  have hCS : ∫ z, z.1 * e z.2 ∂ν ≤ √K * Xn := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg Xn]) (by positivity)).2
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
  set K := 1 / (n : ℝ) ^ 2 + 864 * exp (-M / 8) / M ^ 2
  calc 𝔼 i, 𝔼 ℓ : Fin n, ∫ z, z.1 * ((if t - midpointGrid n M ℓ < z.2 then (1 : ℝ) else 0) -
        (1 / 2 - t / (2 * M))) ∂ν i
      ≤ 𝔼 i, ((∫ z, z.1 * z.2 ∂ν i) / (2 * M) + √K * Xn) :=
        expect_le_expect fun i _ =>
          integral_centering_one_site_le hn hM ht (ν i) (hlog i) hXn (hX i) (hXsq i)
    _ = (𝔼 i, ∫ z, z.1 * z.2 ∂ν i) / (2 * M) + √K * Xn := by
        rw [expect_add_distrib, Fintype.expect_const, expect_div]
    _ ≤ √K * Xn := by
        have havg : 𝔼 i, ∫ z, z.1 * z.2 ∂ν i ≤ 0 := by
          rw [Finset.expect_eq_sum_div_card]
          exact div_nonpos_of_nonpos_of_nonneg hbar (by positivity)
        linarith [div_nonpos_of_nonpos_of_nonneg havg (by positivity : (0 : ℝ) ≤ 2 * M)]

end Cslib
