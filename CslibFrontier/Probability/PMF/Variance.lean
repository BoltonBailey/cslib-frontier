/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Davide Paglieri, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expectation and variance under finite discrete distributions

For a probability mass function `p : PMF α` on a finite type and a real-valued function
`f : α → ℝ`, `Cslib.Probability.PMF.expect p f` (re-exported from
`CslibFrontier.Probability.PMF.RealExpect`) is the finite expectation `∑ x, (p x).toReal * f x` and
`Cslib.Probability.PMF.variance p f` is the finite variance
`∑ x, (p x).toReal * (f x - expect p f) ^ 2`.

For `K > 0` independent draws from `p` (`PMF.iid p K`), the empirical batch mean has expectation
`expect p g` (`expect_iid_expect`), variance `variance p g / K` (`variance_iid_expect`, derived
directly from `sum_pi_mul_sum_sq`), and satisfies Chebyshev's tail bound
`iid_expect_abs_sub_gt_le`. Under `PMF.uniformOfFintype α`, `expect` and `variance` agree with
uniform averages `𝔼` (`expect_uniformOfFintype`, `variance_uniformOfFintype`).

## Main definitions

* `Cslib.Probability.PMF.variance`: variance of a real-valued function under a finite `PMF`.

## Main results

* `Cslib.Probability.PMF.variance_nonneg`, `.variance_eq_expect_sq_sub_sq`,
  `.variance_le_expect_sq`, `.variance_add_const`, `.expect_sub_sq`,
  `.variance_le_mul_one_sub`: nonnegativity, second-moment formula, parallel-axis identity,
  Popoviciu `[0, 1]` bound, and shift invariance of variance.
* `Cslib.Probability.PMF.expect_uniformOfFintype`, `.variance_uniformOfFintype`: identification
  with uniform averages `𝔼`.
* `Cslib.Probability.PMF.toOuterMeasure_abs_sub_expect_ge_le`: Chebyshev's inequality in terms of
  `PMF.expect` and `PMF.variance`.
* `Cslib.Probability.PMF.expect_iid_expect`, `.variance_iid_expect`,
  `.iid_expect_abs_sub_gt_le`: unbiasedness, `1 / K` variance scaling, and Chebyshev tail bound
  for i.i.d. batch means.
* `Cslib.Probability.PMF.variance_eq_half_expect_sq_sub`,
  `.variance_eq_two_mul_toOuterMeasure_ne`, `.variance_eq_expect_abs_sub`: two-copy and absolute
  deviation variance identities for real and `±1`-valued random variables
  [O'Donnell, Exercise 1.17][ODonnell2014].

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- Variance `∑ x, (p x).toReal * (f x - expect p f) ^ 2` of a real-valued function under a finite
`PMF`. -/
@[expose] noncomputable def variance (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * (f x - expect p f) ^ 2

/-- Variance is nonnegative. -/
theorem variance_nonneg (p : PMF α) (f : α → ℝ) : 0 ≤ variance p f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Second-moment formula `variance p f = expect p (f ^ 2) - (expect p f) ^ 2`. -/
theorem variance_eq_expect_sq_sub_sq (p : PMF α) (f : α → ℝ) :
    variance p f = expect p (fun x => f x ^ 2) - expect p f ^ 2 := by
  rw [variance]
  set μ := expect p f
  have h (x : α) : (p x).toReal * (f x - μ) ^ 2 =
      (p x).toReal * f x ^ 2 - 2 * μ * ((p x).toReal * f x) + (p x).toReal * μ ^ 2 := by
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_toReal, one_mul]
  change expect p (fun x => f x ^ 2) - 2 * μ * μ + μ ^ 2 = expect p (fun x => f x ^ 2) - μ ^ 2
  ring

/-- Variance is bounded above by the second moment. -/
theorem variance_le_expect_sq (p : PMF α) (f : α → ℝ) :
    variance p f ≤ expect p (fun x => f x ^ 2) := by
  rw [variance_eq_expect_sq_sub_sq]
  linarith [sq_nonneg (expect p f)]

/-- Adding a constant leaves `variance` invariant. -/
theorem variance_add_const (p : PMF α) (f : α → ℝ) (c : ℝ) :
    variance p (fun x => f x + c) = variance p f := by
  simp only [variance, expect_add, expect_const]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Parallel-axis identity: `expect p ((f - c) ^ 2) = variance p f + (expect p f - c) ^ 2`. -/
theorem expect_sub_sq (p : PMF α) (f : α → ℝ) (c : ℝ) :
    expect p (fun x => (f x - c) ^ 2) = variance p f + (expect p f - c) ^ 2 := by
  have h := variance_eq_expect_sq_sub_sq p (fun x => f x + (-c))
  rw [variance_add_const, expect_add, expect_const] at h
  simp only [← sub_eq_add_neg] at h
  linarith

/-- Popoviciu variance bound for `[0, 1]`-valued functions: if `0 ≤ f x ≤ 1` on `p.support`, then
`variance p f ≤ expect p f * (1 - expect p f)`. -/
theorem variance_le_mul_one_sub (p : PMF α) {f : α → ℝ}
    (h0 : ∀ x ∈ p.support, 0 ≤ f x) (h1 : ∀ x ∈ p.support, f x ≤ 1) :
    variance p f ≤ expect p f * (1 - expect p f) := by
  rw [variance_eq_expect_sq_sub_sq]
  have h2 : expect p (fun x => f x ^ 2) ≤ expect p f :=
    sum_toReal_mul_mono_support p fun x hx => by nlinarith [h0 x hx, h1 x hx]
  nlinarith

/-- Expectation under `PMF.uniformOfFintype α` coincides with the uniform average `𝔼 x, f x`. -/
theorem expect_uniformOfFintype [Nonempty α] (f : α → ℝ) :
    expect (PMF.uniformOfFintype α) f = 𝔼 x, f x := by
  simp only [expect, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, inv_mul_eq_div, Finset.sum_div]

/-- Variance under `PMF.uniformOfFintype α` coincides with the uniform mean squared deviation
`𝔼 x, (f x - 𝔼 y, f y) ^ 2`. -/
theorem variance_uniformOfFintype [Nonempty α] (f : α → ℝ) :
    variance (PMF.uniformOfFintype α) f = 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  rw [variance, expect_uniformOfFintype]
  exact expect_uniformOfFintype (fun x => (f x - 𝔼 y, f y) ^ 2)

/-- The empirical mean of `K > 0` i.i.d. draws from `p` has expectation `expect p g`. -/
theorem expect_iid_expect (p : PMF α) {K : ℕ} (hK : 0 < K) (g : α → ℝ) :
    expect (iid p K) (fun v => 𝔼 l, g (v l)) = expect p g := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp only [expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin, mul_div_assoc',
    ← Finset.sum_div, iid_eq_pi, sum_pi_mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hK'

/-- The empirical mean of `K > 0` i.i.d. draws from `p` has variance `variance p g / K`. -/
theorem variance_iid_expect (p : PMF α) {K : ℕ} (hK : 0 < K) (g : α → ℝ) :
    variance (iid p K) (fun v => 𝔼 l, g (v l)) = variance p g / K := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [variance_eq_expect_sq_sub_sq, variance_eq_expect_sq_sub_sq, expect_iid_expect p hK]
  simp only [expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_pow, mul_div_assoc',
    ← Finset.sum_div, iid_eq_pi, sum_pi_mul_sum_sq]
  field_simp
  ring

/-- **Chebyshev's inequality** for a finite `PMF` in terms of `PMF.expect` and `PMF.variance`:
for `0 < ε`, `Pr_p[|f - E_p[f]| ≥ ε] ≤ Var_p[f] / ε²`. -/
theorem toOuterMeasure_abs_sub_expect_ge_le (p : PMF α) (f : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (p.toOuterMeasure {a | ε ≤ |f a - expect p f|}).toReal ≤ variance p f / ε ^ 2 := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite]
  exact sum_mul_ite_le_sum_mul_sq_div p f (expect p f) hε
    (fun a => ε ≤ |f a - expect p f|) fun _ ha => ha

/-- Chebyshev's inequality for the empirical mean of `K > 0` i.i.d. draws from `p`. -/
theorem iid_expect_abs_sub_gt_le (p : PMF α) {K : ℕ} (hK : 0 < K) (g : α → ℝ) {t : ℝ}
    (ht : 0 < t) :
    ((iid p K).toOuterMeasure {v | t < |(𝔼 l, g (v l)) - expect p g|}).toReal ≤
      variance p g / (K * t ^ 2) := by
  rw [toOuterMeasure_toReal_eq_sum_ite, ← div_div]
  have hcheb := sum_mul_ite_le_sum_mul_sq_div (iid p K) (fun v => 𝔼 l, g (v l)) (expect p g)
    ht (fun v => t < |(𝔼 l, g (v l)) - expect p g|) fun _ hv => hv.le
  have hvar : ∑ v : Fin K → α, (iid p K v).toReal * ((𝔼 l, g (v l)) - expect p g) ^ 2 =
      variance p g / K := by
    rw [← expect_iid_expect p hK g, ← variance, variance_iid_expect p hK g]
  simpa only [Set.mem_ofPred_eq, hvar] using hcheb

/-- **Two-copy variance identity** [O'Donnell, Exercise 1.17][ODonnell2014]: for any real-valued
function `f` and independent copies `x, y ∼ p`, `Var[f] = (1 / 2) E[(f x - f y)²]`. -/
theorem variance_eq_half_expect_sq_sub (p : PMF α) (f : α → ℝ) :
    variance p f =
      expect (p.bind fun x => p.map fun y => (x, y)) (fun q => (f q.1 - f q.2) ^ 2) / 2 := by
  have hprod (g : α × α → ℝ) :
      expect (p.bind fun x => p.map fun y => (x, y)) g =
        ∑ x, ∑ y, (p x).toReal * (p y).toReal * g (x, y) := by
    rw [expect, sum_bind_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hprod, variance_eq_expect_sq_sub_sq, expect, expect]
  have hexp : ∑ x, ∑ y, (p x).toReal * (p y).toReal * (f x - f y) ^ 2 =
      2 * (∑ x, (p x).toReal * f x ^ 2) - 2 * (∑ x, (p x).toReal * f x) ^ 2 := by
    have hpt (x y : α) :
        (p x).toReal * (p y).toReal * (f x - f y) ^ 2 =
          (p x).toReal * f x ^ 2 * (p y).toReal +
          (p x).toReal * ((p y).toReal * f y ^ 2) -
          2 * (((p x).toReal * f x) * ((p y).toReal * f y)) := by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_toReal, mul_one, one_mul, sq]
    ring
  rw [hexp]
  ring

/-- **Disagreement formula for the variance of a `±1` random variable**
[O'Donnell, Exercise 1.17][ODonnell2014]: if `f` takes values in `{-1, 1}` on `p.support`, then
`Var[f] = 2 Pr[f x ≠ f y]` for independent `x, y ∼ p`. -/
theorem variance_eq_two_mul_toOuterMeasure_ne (p : PMF α) {f : α → ℝ}
    (hf : ∀ x ∈ p.support, f x = 1 ∨ f x = -1) :
    variance p f =
      2 * ((p.bind fun x => p.map fun y => (x, y)).toOuterMeasure {q | f q.1 ≠ f q.2}).toReal := by
  classical
  rw [variance_eq_half_expect_sq_sub, toOuterMeasure_toReal_eq_sum_ite, expect]
  have hsum :
      ∑ q : α × α, ((p.bind fun x => p.map fun y => (x, y)) q).toReal * (f q.1 - f q.2) ^ 2 =
        4 * ∑ q : α × α, if f q.1 ≠ f q.2 then
          ((p.bind fun x => p.map fun y => (x, y)) q).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (p.bind fun x => p.map fun y => (x, y)) q = 0
    · simp [hq]
    · have hmem : q ∈ (p.bind fun x => p.map fun y => (x, y)).support := hq
      rw [PMF.mem_support_bind_iff] at hmem
      obtain ⟨x, hx, hmap⟩ := hmem
      rw [PMF.mem_support_map_iff] at hmap
      obtain ⟨y, hy, hxy⟩ := hmap
      have hq1 : q.1 = x := by rw [← hxy]
      have hq2 : q.2 = y := by rw [← hxy]
      rcases hf q.1 (hq1 ▸ hx) with h1 | h1 <;> rcases hf q.2 (hq2 ▸ hy) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num <;> ring
  rw [hsum]
  simp only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
  ring

/-- **Mean absolute deviation formula for the variance of a `±1` random variable**
[O'Donnell, Exercise 1.17][ODonnell2014]: if `f` takes values in `{-1, 1}` on `p.support`, then
`Var[f] = E[|f - E[f]|]`. -/
theorem variance_eq_expect_abs_sub (p : PMF α) {f : α → ℝ}
    (hf : ∀ x ∈ p.support, f x = 1 ∨ f x = -1) :
    variance p f = expect p fun x => |f x - expect p f| := by
  have hle1 : -1 ≤ expect p f ∧ expect p f ≤ 1 := by
    have habs : |expect p f| ≤ 1 :=
      abs_sum_toReal_mul_le_of_support p fun x hx => by
        rcases hf x hx with h | h <;> simp [h]
    exact abs_le.mp habs
  have hsq : expect p (fun x => f x ^ 2) = 1 := by
    calc expect p (fun x => f x ^ 2) = expect p (fun _ => 1) :=
          sum_toReal_mul_congr_support p fun x hx => by rcases hf x hx with h | h <;> simp [h]
      _ = 1 := expect_const p 1
  have habs_eq : expect p (fun x => |f x - expect p f|) =
      expect p (fun x => 1 - expect p f * f x) :=
    sum_toReal_mul_congr_support p fun x hx => by
      rcases hf x hx with h | h
      · rw [h, abs_of_nonneg (by linarith)]; ring
      · rw [h, abs_of_nonpos (by linarith)]; ring
  rw [variance_eq_expect_sq_sub_sq, hsq, habs_eq, expect_sub, expect_const]
  have hmul : expect p (fun x => expect p f * f x) = expect p f ^ 2 := by
    rw [show (fun x => expect p f * f x) = (fun x => f x * expect p f) from
        funext fun x => mul_comm _ _, expect_mul_const, sq]
  rw [hmul]

end Cslib.Probability.PMF
