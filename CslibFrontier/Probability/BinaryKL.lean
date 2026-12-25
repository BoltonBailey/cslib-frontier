/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Probability.BinaryEntropy
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Binary relative entropy

The binary relative entropy `binaryKL q p = q log (q / p) + (1 - q) log ((1 - q) / (1 - p))` of
Bernoulli parameters `q, p ∈ [0, 1]`, in nats, written with Mathlib's `klFun` as
`p klFun (q / p) + (1 - p) klFun ((1 - q) / (1 - p))`.

At `p ∈ {0, 1}` with `q ≠ p` the true divergence is infinite; `binaryKL` takes finite junk values
there, so Jensen's inequality is stated for pairs with `q = p` wherever `p ∈ {0, 1}`.

## Main definitions

* `Cslib.Probability.binaryKL`: the binary relative entropy.

## Main results

* `Cslib.Probability.binaryKL_nonneg`, `Cslib.Probability.binaryKL_self`: nonnegativity and
  vanishing on the diagonal.
* `Cslib.Probability.binaryKL_eq_mul_log`: the closed form for `p ∈ (0, 1)`.
* `Cslib.Probability.hasDerivAt_binaryKL_left`: the `q`-derivative on `(0, 1)`.
* `Cslib.Probability.convexOn_binaryKL`, `Cslib.Probability.convexOn_exp_mul_binaryKL`: for fixed
  `p ∈ [0, 1]`, `binaryKL · p` and `exp (t binaryKL · p)` with `t ≥ 0` are convex on `[0, 1]`.
* `Cslib.Probability.choose_mul_pow_mul_exp_binaryKL_le_one`: a binomial probability is at most
  `exp (-m binaryKL (k / m) p)`.
* `Cslib.Probability.sum_filter_le_choose_mul_pow_le_exp_binaryKL`,
  `Cslib.Probability.sum_filter_le_choose_mul_pow_le_exp_binaryKL'`: the binomial lower and
  upper tails are at most `exp (-n binaryKL θ p)` [Roth2006], Lemma 4.13.
* `Cslib.Probability.mul_klFun_integral_div_integral_le`: the log-sum inequality in integral form.
* `Cslib.Probability.binaryKL_integral_le_integral`: Jensen's inequality for `binaryKL`.
* `Cslib.Probability.two_mul_sq_le_binaryKL`: Bernoulli Pinsker inequality
  `2 (q - p)² ≤ binaryKL q p`.
* `Cslib.Probability.sub_sq_div_two_mul_le_binaryKL`: quadratic empirical-Bernstein lower bound
  `(p - q)² / (2 p) ≤ binaryKL q p`.
* `Cslib.Probability.abs_sub_le_sqrt_of_binaryKL_le`,
  `Cslib.Probability.le_add_add_sqrt_of_binaryKL_le`,
  `Cslib.Probability.le_add_sqrt_two_mul_add_two_mul_of_binaryKL_le`,
  `Cslib.Probability.le_one_sub_exp_neg_of_binaryKL_zero_le`: analytical inversions of
  `binaryKL q p ≤ c`.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §4.6
* [I. O. Tolstikhin, Y. Seldin, *PAC-Bayes-Empirical-Bernstein Inequality*][TolstikhinSeldin2013]
  (locator unverified)
-/

public section

namespace Cslib.Probability

open InformationTheory Set

/-- The binary relative entropy `q log (q / p) + (1 - q) log ((1 - q) / (1 - p))` of Bernoulli
parameters, in nats, for `0 < p < 1`. At `p = 0`, only the `klFun (1 - q)` summand remains;
at `p = 1`, only `klFun q` remains. Use `InformationTheory.klDiv` from
`CslibFrontier.Probability.Divergence` for the extended divergence, where mismatched supports
have infinite KL divergence. -/
noncomputable def binaryKL (q p : ℝ) : ℝ :=
  p * klFun (q / p) + (1 - p) * klFun ((1 - q) / (1 - p))

theorem binaryKL_def (q p : ℝ) :
    binaryKL q p = p * klFun (q / p) + (1 - p) * klFun ((1 - q) / (1 - p)) := by
  rw [binaryKL]

theorem binaryKL_nonneg {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ binaryKL q p :=
  add_nonneg (mul_nonneg hp.1 (klFun_nonneg (div_nonneg hq.1 hp.1)))
    (mul_nonneg (sub_nonneg.2 hp.2)
      (klFun_nonneg (div_nonneg (sub_nonneg.2 hq.2) (sub_nonneg.2 hp.2))))

@[simp]
theorem binaryKL_self (p : ℝ) : binaryKL p p = 0 := by
  have h (x : ℝ) : x * klFun (x / x) = 0 := by
    by_cases hx : x = 0 <;> simp [hx, klFun_one]
  rw [binaryKL_def, h, h, add_zero]

/-- For fixed `p`, `binaryKL · p` is continuous. -/
@[fun_prop]
theorem continuous_binaryKL_left (p : ℝ) : Continuous fun q => binaryKL q p := by
  fun_prop [binaryKL]

/-- For `p ∈ (0, 1)`, `binaryKL q p = q log (q / p) + (1 - q) log ((1 - q) / (1 - p))`. -/
theorem binaryKL_eq_mul_log {q p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binaryKL q p = q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  have : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
  rw [binaryKL_def, klFun_apply, klFun_apply]
  field_simp
  ring

private theorem exp_mul_log_eq_pow {y : ℝ} {n : ℕ} (h : 0 < y ∨ n = 0) :
    Real.exp (n * Real.log y) = y ^ n := by
  rcases h with h | rfl
  · rw [← Real.log_pow, Real.exp_log (pow_pos h n)]
  · simp

/-- A binomial probability is at most `exp (-m binaryKL (k / m) p)`:
`C(m, k) p ^ k (1 - p) ^ (m - k) exp (m binaryKL (k / m) p) ≤ 1` for `p ∈ [0, 1]`, `0 < m`, and
`k ≤ m`. The left side is the probability of `k` successes in `m` trials of success probability
`k / m`. -/
theorem choose_mul_pow_mul_exp_binaryKL_le_one {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {m k : ℕ}
    (hm : 0 < m) (hk : k ≤ m) :
    (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * Real.exp (m * binaryKL (k / m) p) ≤ 1 := by
  rcases hp.1.eq_or_lt with rfl | hp0
  · cases k <;> simp
  rcases hp.2.eq_or_lt with rfl | hp1
  · rcases hk.eq_or_lt with rfl | hkm
    · simp [hm.ne']
    · simp [zero_pow (Nat.sub_pos_of_lt hkm).ne']
  set q : ℝ := k / m
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h1q : 1 - q = ((m - k : ℕ) : ℝ) / m := by rw [Nat.cast_sub hk, sub_div, div_self hm0]
  have hexp : Real.exp (m * binaryKL q p) = (q / p) ^ k * ((1 - q) / (1 - p)) ^ (m - k) := by
    rw [binaryKL_eq_mul_log hp0 hp1, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hm0,
      show (m : ℝ) * (1 - q) = ((m - k : ℕ) : ℝ) by rw [h1q, mul_div_cancel₀ _ hm0],
      Real.exp_add, exp_mul_log_eq_pow, exp_mul_log_eq_pow]
    · exact (Nat.eq_zero_or_pos (m - k)).symm.imp (fun h => by rw [h1q]; positivity) id
    · exact (Nat.eq_zero_or_pos k).symm.imp (fun h => by positivity) id
  rw [show (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * Real.exp (m * binaryKL q p) =
      m.choose k * q ^ k * (1 - q) ^ (m - k) by
    rw [hexp, div_pow q, div_pow (1 - q)]
    field_simp [hp0.ne', (sub_pos.2 hp1).ne']]
  exact (Finset.single_le_sum (f := fun j => (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j))
    (fun _ _ => by
      rw [h1q]
      positivity)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans_eq (Cslib.sum_choose_mul_pow_eq_one m q)

/-- For fixed `p ∈ [0, 1]`, the binary relative entropy is convex in its first argument. -/
theorem convexOn_binaryKL {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) fun q => binaryKL q p := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left
    (convexOn_klFun.2 (div_nonneg hx.1 hp.1) (div_nonneg hy.1 hp.1) ha hb hab) hp.1
  have h2 := mul_le_mul_of_nonneg_left
    (convexOn_klFun.2 (div_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hp.2))
      (div_nonneg (sub_nonneg.2 hy.2) (sub_nonneg.2 hp.2)) ha hb hab) (sub_nonneg.2 hp.2)
  simp only [binaryKL_def, smul_eq_mul] at h1 h2 ⊢
  rw [show (a * x + b * y) / p = a * (x / p) + b * (y / p) by ring,
    show (1 - (a * x + b * y)) / (1 - p) = a * ((1 - x) / (1 - p)) + b * ((1 - y) / (1 - p)) by
      linear_combination (1 - p)⁻¹ * hab.symm]
  linarith

/-- For fixed `p ∈ [0, 1]` and `t ≥ 0`, `exp (t binaryKL · p)` is convex on `[0, 1]`. -/
theorem convexOn_exp_mul_binaryKL {p t : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) fun q => Real.exp (t * binaryKL q p) :=
  ⟨convex_Icc 0 1, fun _ hx _ hy _ _ ha hb hab =>
    (Real.exp_le_exp.2 (by
      simpa only [smul_eq_mul, mul_add, mul_left_comm] using
        mul_le_mul_of_nonneg_left ((convexOn_binaryKL hp).2 hx hy ha hb hab) ht)).trans
      (convexOn_exp.2 trivial trivial ha hb hab)⟩

section Jensen

open MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- The tangent line of `klFun` at `t > 0` lies below it on `[0, ∞)`. -/
private theorem klFun_add_log_mul_sub_le {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    klFun t + Real.log t * (x - t) ≤ klFun x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [klFun_apply]
    linarith
  · have h := mul_nonneg ht.le (klFun_nonneg (div_nonneg hx.le ht.le))
    rw [klFun_apply, Real.log_div hx.ne' ht.ne', mul_sub, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ ht.ne', mul_one] at h
    simp only [klFun_apply]
    linarith

/-- **The log-sum inequality** [CoverThomas2006, Theorem 2.7.1] in integral form: Jensen for the
perspective of `klFun`: for nonnegative integrable `a` and `b` with `a = 0` wherever `b = 0`,
`(∫ b) klFun ((∫ a) / ∫ b) ≤ ∫ b klFun (a / b)`. -/
theorem mul_klFun_integral_div_integral_le {a b : α → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hab : ∀ x, b x = 0 → a x = 0)
    (hai : Integrable a μ) (hbi : Integrable b μ)
    (hi : Integrable (fun x => b x * klFun (a x / b x)) μ) :
    (∫ x, b x ∂μ) * klFun ((∫ x, a x ∂μ) / ∫ x, b x ∂μ) ≤ ∫ x, b x * klFun (a x / b x) ∂μ := by
  rcases (integral_nonneg (f := b) (μ := μ) hb).eq_or_lt with hB | hB
  · rw [← hB, zero_mul]
    exact integral_nonneg fun x => mul_nonneg (hb x) (klFun_nonneg (div_nonneg (ha x) (hb x)))
  rcases (integral_nonneg (f := a) (μ := μ) ha).eq_or_lt with hA | hA
  · rw [← hA, zero_div, klFun_zero, mul_one]
    exact (integral_congr_ae (((integral_eq_zero_iff_of_nonneg ha hai).1 hA.symm).mono
      fun x (hx : a x = 0) => by simp [hx, klFun_zero])).le
  set A := ∫ x, a x ∂μ
  set B := ∫ x, b x ∂μ
  have h1 : Integrable (fun x => b x * klFun (A / B)) μ := hbi.mul_const _
  have h2 : Integrable (fun x => Real.log (A / B) * (a x - b x * (A / B))) μ :=
    (hai.sub (hbi.mul_const _)).const_mul _
  refine (le_of_eq ?_).trans (integral_mono
    (show Integrable (fun x => b x * klFun (A / B) + Real.log (A / B) * (a x - b x * (A / B))) μ
      from h1.add h2) hi fun x => ?_)
  · rw [integral_add h1 h2, integral_mul_const, integral_const_mul,
      integral_sub hai (hbi.mul_const _), integral_mul_const, mul_div_cancel₀ _ hB.ne', sub_self,
      mul_zero, add_zero]
  · rcases (hb x).eq_or_lt with h | h
    · simp [← h, hab x h.symm]
    · have := mul_le_mul_of_nonneg_left
        (klFun_add_log_mul_sub_le (div_pos hA hB) (div_nonneg (ha x) h.le)) h.le
      rwa [mul_add, mul_left_comm (b x), mul_sub, mul_div_cancel₀ _ h.ne'] at this

private theorem mul_klFun_part_of_binaryKL [IsProbabilityMeasure μ] {q p : α → ℝ}
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ x, p x = 0 → q x = 0) (hqm : AEMeasurable q μ) (hpm : AEMeasurable p μ)
    (hkl : Integrable (fun x => binaryKL (q x) (p x)) μ) :
    Integrable (fun x => p x * klFun (q x / p x)) μ ∧
      (∫ x, p x ∂μ) * klFun ((∫ x, q x ∂μ) / ∫ x, p x ∂μ) ≤
        ∫ x, p x * klFun (q x / p x) ∂μ := by
  have hi : Integrable (fun x => p x * klFun (q x / p x)) μ :=
    hkl.mono' (hpm.mul (measurable_klFun.comp_aemeasurable (hqm.div hpm))).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hp x).1 (klFun_nonneg (div_nonneg (hq x).1 (hp x).1))),
          binaryKL_def]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (hp x).2)
          (klFun_nonneg (div_nonneg (sub_nonneg.2 (hq x).2) (sub_nonneg.2 (hp x).2)))))
  exact ⟨hi, mul_klFun_integral_div_integral_le (fun x => (hq x).1) (fun x => (hp x).1) h0
    (Integrable.of_mem_Icc 0 1 hqm (ae_of_all _ hq))
    (Integrable.of_mem_Icc 0 1 hpm (ae_of_all _ hp)) hi⟩

/-- **Jensen's inequality for the binary relative entropy**: for `q, p` with values in `[0, 1]`
under a probability measure, with `q = 0` wherever `p = 0` and `q = 1` wherever `p = 1`,
`binaryKL (∫ q) (∫ p) ≤ ∫ binaryKL q p`. Without the conditions on `p = 0` and `p = 1`, where the
true divergence is infinite unless `q = p`, the junk values of `binaryKL` are not convex. -/
theorem binaryKL_integral_le_integral [IsProbabilityMeasure μ] {q p : α → ℝ}
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ x, p x = 0 → q x = 0) (h1 : ∀ x, p x = 1 → q x = 1)
    (hqm : AEMeasurable q μ) (hpm : AEMeasurable p μ)
    (hkl : Integrable (fun x => binaryKL (q x) (p x)) μ) :
    binaryKL (∫ x, q x ∂μ) (∫ x, p x ∂μ) ≤ ∫ x, binaryKL (q x) (p x) ∂μ := by
  have ⟨hi1, j1⟩ := mul_klFun_part_of_binaryKL hq hp h0 hqm hpm hkl
  have ⟨hi2, j2⟩ := mul_klFun_part_of_binaryKL (q := fun x => 1 - q x) (p := fun x => 1 - p x)
    (fun x => ⟨sub_nonneg.2 (hq x).2, by linarith [(hq x).1]⟩)
    (fun x => ⟨sub_nonneg.2 (hp x).2, by linarith [(hp x).1]⟩)
    (fun x h => by rw [h1 x (by linarith), sub_self])
    (aemeasurable_const.sub hqm) (aemeasurable_const.sub hpm)
    (hkl.congr (ae_of_all _ fun x => by simp only [binaryKL_def, sub_sub_cancel]; ring))
  simp only [integral_sub (integrable_const 1) (Integrable.of_mem_Icc 0 1 hqm (ae_of_all _ hq)),
    integral_sub (integrable_const 1) (Integrable.of_mem_Icc 0 1 hpm (ae_of_all _ hp)),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at j2
  simp_rw [binaryKL_def]
  rw [integral_add hi1 hi2]
  exact add_le_add j1 j2

end Jensen

section LowerBounds

open Real

/-- The `q`-derivative of `binaryKL q p` on `(0, 1)` is
`log (q / p) - log ((1 - q) / (1 - p))`. -/
theorem hasDerivAt_binaryKL_left {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t => binaryKL t p)
      (log (q / p) - log ((1 - q) / (1 - p))) q := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  refine ((((hasDerivAt_klFun (div_pos hq0 hp0).ne').comp q
    ((hasDerivAt_id q).div_const p)).const_mul p).add
    (((hasDerivAt_klFun (div_pos (sub_pos.mpr hq1) h1p).ne').comp q
      (((hasDerivAt_id q).const_sub 1).div_const (1 - p))).const_mul (1 - p))).congr_deriv ?_
  field_simp [hp0.ne', h1p.ne']
  ring

/-- The `p`-derivative of `binaryKL q p` on `(0, 1)` is `(p - q) / (p * (1 - p))`. -/
private theorem hasDerivAt_binaryKL_right {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t => binaryKL q t) ((p - q) / (p * (1 - p))) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpart {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      HasDerivAt (fun u => u * klFun (a / u)) (1 - a / b) b := by
    refine ((hasDerivAt_id' b).mul ((hasDerivAt_klFun (div_pos ha hb).ne').comp b
      ((hasDerivAt_const b a).div (hasDerivAt_id' b) hb.ne'))).congr_deriv ?_
    dsimp only [Function.comp_def]
    rw [klFun_apply]
    field_simp [hb.ne']
    ring
  refine ((hpart hq0 hp0).add
    ((hpart (sub_pos.mpr hq1) h1p).comp p ((hasDerivAt_id' p).const_sub 1))).congr_deriv ?_
  field_simp [hp0.ne', h1p.ne']
  ring

/-- **Bernoulli Pinsker's inequality**: for `q ∈ [0, 1]` and `p ∈ (0, 1)`,
`2 * (q - p) ^ 2 ≤ binaryKL q p`. -/
theorem two_mul_sq_le_binaryKL {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp1 : p < 1) :
    2 * (q - p) ^ 2 ≤ binaryKL q p :=
  binaryKL_eq_mul_log hp0 hp1 ▸ two_mul_sq_le_mul_log_div hq.1 hq.2 hp0 hp1

/-- **Quadratic empirical-Bernstein lower bound on `binaryKL`**: for `0 ≤ q ≤ p < 1` (`0 < p`),
`(p - q) ^ 2 / (2 * p) ≤ binaryKL q p`. Sharp for small `q` (`O(p)` at `q = 0`), yielding the
fast-rate PAC-Bayes inversion [TolstikhinSeldin2013] (locator unverified). -/
theorem sub_sq_div_two_mul_le_binaryKL {q p : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (p - q) ^ 2 / (2 * p) ≤ binaryKL q p := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · rw [binaryKL_eq_mul_log hp0 hp1]
    simp only [zero_mul, zero_add, sub_zero, one_mul, one_div, log_inv]
    linarith [log_le_sub_one_of_pos (sub_pos.mpr hp1),
      show p ^ 2 / (2 * p) = p / 2 by field_simp]
  have hd (t : ℝ) (ht : t ∈ Icc q p) :
      HasDerivAt (fun u => binaryKL q u - (u - q) ^ 2 / (2 * u))
        ((t - q) * (t - q + t ^ 2 + t * q) / (2 * t ^ 2 * (1 - t))) t := by
    have ht0 : 0 < t := hqpos.trans_le ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hp1)
    refine ((hasDerivAt_binaryKL_right hqpos (hqp.trans_lt hp1) ht0 (ht.2.trans_lt hp1)).sub
      ((((hasDerivAt_id' t).sub_const q).pow 2).div
        ((hasDerivAt_id' t).const_mul 2) (mul_ne_zero two_ne_zero ht0.ne'))).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp [ht0.ne', h1t.ne']
    ring
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q p)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1.le) (by nlinarith [hqpos.trans ht.1, ht.1]))
        (by positivity [sub_pos.mpr (ht.2.trans hp1)]))
    ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
  simpa only [binaryKL_self, sub_self, zero_pow two_ne_zero, zero_div, sub_zero, sub_nonneg] using h

/-- Exact Pinsker inversion: for `q ∈ [0, 1]` and `p ∈ (0, 1)`, `binaryKL q p ≤ c` implies
`|p - q| ≤ √(c / 2)`. -/
theorem abs_sub_le_sqrt_of_binaryKL_le {q p c : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hle : binaryKL q p ≤ c) :
    |p - q| ≤ sqrt (c / 2) :=
  abs_sub_comm q p ▸ abs_le_sqrt (by linarith [two_mul_sq_le_binaryKL hq hp0 hp1])

/-- Sharp quadratic inversion of `binaryKL q p ≤ c`: for `0 ≤ q`, `p < 1`, and `0 ≤ c`,
`p ≤ q + c + √(c ^ 2 + 2 * q * c)`. -/
theorem le_add_add_sqrt_of_binaryKL_le {q p c : ℝ} (hq0 : 0 ≤ q) (hp1 : p < 1)
    (hc : 0 ≤ c) (hle : binaryKL q p ≤ c) :
    p ≤ q + c + sqrt (c ^ 2 + 2 * q * c) := by
  rcases le_or_gt p q with hle_pq | hgt
  · linarith [sqrt_nonneg (c ^ 2 + 2 * q * c)]
  have hp_pos : 0 < p := lt_of_le_of_lt hq0 hgt
  have hbern := (div_le_iff₀ (mul_pos zero_lt_two hp_pos)).mp
    ((sub_sq_div_two_mul_le_binaryKL hq0 hgt.le hp_pos hp1).trans hle)
  linarith [(abs_le.mp (abs_le_sqrt (show (p - (q + c)) ^ 2 ≤ c ^ 2 + 2 * q * c by nlinarith))).2]

/-- Standard relaxed fast-rate inversion [TolstikhinSeldin2013] (locator unverified):
`binaryKL q p ≤ c ⟹ p ≤ q + √(2 * q * c) + 2 * c`. -/
theorem le_add_sqrt_two_mul_add_two_mul_of_binaryKL_le {q p c : ℝ} (hq0 : 0 ≤ q)
    (hp1 : p < 1) (hc : 0 ≤ c) (hle : binaryKL q p ≤ c) :
    p ≤ q + sqrt (2 * q * c) + 2 * c :=
  (le_add_add_sqrt_of_binaryKL_le hq0 hp1 hc hle).trans (by
    linarith [show sqrt (c ^ 2 + 2 * q * c) ≤ c + sqrt (2 * q * c) from
      sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [mul_nonneg hc (sqrt_nonneg (2 * q * c)),
          sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hq0) hc)]⟩])

/-- Zero-empirical-risk inversion: for `p ∈ [0, 1)`, `binaryKL 0 p ≤ c` gives
`p ≤ 1 - exp (-c)` (and hence `p ≤ c`). -/
theorem le_one_sub_exp_neg_of_binaryKL_zero_le {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hle : binaryKL 0 p ≤ c) :
    p ≤ 1 - exp (-c) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [binaryKL_self] at hle
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hle)]
  · rw [binaryKL_eq_mul_log hp_pos hp1, zero_mul, zero_add, sub_zero, one_mul, one_div,
      log_inv] at hle
    linarith [exp_log (sub_pos.mpr hp1) ▸ exp_le_exp.mpr (show -c ≤ log (1 - p) by linarith)]

end LowerBounds

section BinomialTails

open Finset Real

/-- **The binomial lower tail** (the Chernoff bound in relative-entropy form): for
`0 ≤ θ ≤ p < 1`, at most `θ n` successes in `n` independent trials of success probability `p`
occur with probability at most `exp (-n binaryKL θ p)`. This is the binomial core of
[Roth2006], Lemma 4.13 (i) (p. 112). The proof tilts each term by `z ^ (i - θ n)` with
`z = θ (1 - p) / (p (1 - θ)) ≤ 1`, as in the source. -/
theorem sum_filter_le_choose_mul_pow_le_exp_binaryKL {n : ℕ} {θ p : ℝ} (hθ : 0 ≤ θ)
    (hθp : θ ≤ p) (hp1 : p < 1) :
    ∑ i ∈ range (n + 1) with ((i : ℕ) : ℝ) ≤ θ * n, (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) ≤
      exp (-(n * binaryKL θ p)) := by
  have hq := sub_pos.2 hp1
  rcases hθ.eq_or_lt with rfl | hθ0
  · -- At `θ = 0` only the term without successes remains.
    have hfilter : ((range (n + 1)).filter fun i : ℕ => (i : ℝ) ≤ 0 * n) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, zero_mul, Nat.cast_nonpos,
        Finset.mem_singleton]
      omega
    rw [hfilter, sum_singleton]
    rcases hθp.eq_or_lt with rfl | hp0
    · simp [binaryKL_self]
    rw [binaryKL_eq_mul_log hp0 hp1]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, zero_mul,
      sub_zero, zero_add, one_div, log_inv]
    rw [← exp_log (pow_pos hq n), exp_le_exp, log_pow]
    linarith
  have hp0 := hθ0.trans_le hθp
  have hθ1 := sub_pos.2 (hθp.trans_lt hp1)
  set z := θ * (1 - p) / (p * (1 - θ))
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  set s := log z
  have hs : s ≤ 0 := log_nonpos hz0.le hz1
  have hterm (i : ℕ) : 0 ≤ (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by positivity
  calc ∑ i ∈ range (n + 1) with ((i : ℕ) : ℝ) ≤ θ * n, (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      ≤ ∑ i ∈ range (n + 1) with ((i : ℕ) : ℝ) ≤ θ * n,
          (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) * exp (s * (i - θ * n)) := by
        refine sum_le_sum fun i hi => le_mul_of_one_le_right (hterm i) (one_le_exp ?_)
        exact mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.2 (mem_filter.1 hi).2)
    _ ≤ ∑ i ∈ range (n + 1),
          (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) * exp (s * (i - θ * n)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity
    _ = exp (-(s * θ * n)) * (p * z + (1 - p)) ^ n := by
        rw [add_pow, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [show s * (i - θ * n) = i * s + -(s * θ * n) by ring, exp_add, exp_natCast_mul,
          exp_log hz0]
        ring_nf
    _ = exp (-(n * binaryKL θ p)) := by
        have hsum : p * z + (1 - p) = (1 - p) / (1 - θ) := by
          simp only [z]
          field_simp
          ring
        rw [hsum, ← exp_log (show 0 < (1 - p) / (1 - θ) by positivity), ← exp_natCast_mul,
          ← exp_add, binaryKL_eq_mul_log hp0 hp1]
        congr 1
        simp only [s, z]
        rw [log_div (by positivity) (by positivity), log_mul hθ0.ne' hq.ne',
          log_mul hp0.ne' hθ1.ne', log_div hθ1.ne' hq.ne', log_div hθ0.ne' hp0.ne',
          log_div hq.ne' hθ1.ne']
        ring

/-- **The binomial upper tail** (the Chernoff bound in relative-entropy form): for
`0 < p ≤ θ ≤ 1`, at least `θ n` successes in `n` independent trials of success probability `p`
occur with probability at most `exp (-n binaryKL θ p)`. This is the binomial core of
[Roth2006], Lemma 4.13 (ii) (p. 112), obtained from the lower tail by exchanging successes and
failures. -/
theorem sum_filter_le_choose_mul_pow_le_exp_binaryKL' {n : ℕ} {θ p : ℝ} (hp0 : 0 < p)
    (hpθ : p ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ i ∈ range (n + 1) with θ * n ≤ ((i : ℕ) : ℝ), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) ≤
      exp (-(n * binaryKL θ p)) := by
  rcases (hpθ.trans hθ1).eq_or_lt with rfl | hp1
  · -- At `p = 1` all trials succeed.
    obtain rfl : θ = 1 := le_antisymm hθ1 hpθ
    rw [binaryKL_self, mul_zero, neg_zero, exp_zero]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity).trans ?_
    exact (sum_choose_mul_pow_eq_one n 1).le
  have h := sum_filter_le_choose_mul_pow_le_exp_binaryKL (n := n) (θ := 1 - θ) (p := 1 - p)
    (sub_nonneg.2 hθ1) (by linarith) (by linarith)
  have hkl : binaryKL (1 - θ) (1 - p) = binaryKL θ p := by
    rw [binaryKL_eq_mul_log (by linarith) (by linarith), binaryKL_eq_mul_log hp0 hp1]
    ring_nf
  rw [hkl] at h
  refine le_of_eq_of_le ?_ h
  rw [sum_filter, sum_filter, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [show n + 1 - 1 - j = n - j by omega, Nat.choose_symm hj, Nat.sub_sub_self hj,
    Nat.cast_sub hj, sub_sub_cancel]
  simp only [show θ * n ≤ (n : ℝ) - j ↔ (j : ℝ) ≤ (1 - θ) * n by constructor <;> intro <;> linarith]
  split_ifs <;> ring

end BinomialTails

end Cslib.Probability
