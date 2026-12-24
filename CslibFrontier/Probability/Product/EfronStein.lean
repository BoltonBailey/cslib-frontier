/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.Product.Resample

/-!
# The variance explained by single coordinates of a product distribution

For independent coordinates `x ~ pi μ` and a real function `f`, fix one coordinate `i` to `a` and
average `f` over the others. The variances, in `a ~ μ i`, of these conditional means add up to at
most the variance of `f`.

Let `h i` be the conditional mean given coordinate `i`, centered. The terms `h i (x i)` are
independent with mean zero, so the second moment of their sum `H` is the sum of their variances
(`Cslib.Probability.PMF.sum_pi_mul_sum_sq_of_mean_zero`). Redrawing coordinate `i`
(`Cslib.Probability.PMF.sum_pi_mul_update`) shows that the covariance of `f` with `H` is the same
sum. The expected square of `f - E f - H` is then the variance of `f` minus that sum, and it is
nonnegative. These are the singleton terms of the decomposition of Efron and Stein.

## Main results

* `Cslib.Probability.PMF.sum_variance_expect_update_le`: the variances explained by single
  coordinates add up to at most the whole variance.

## References

* [B. Efron, C. Stein, *The jackknife estimate of variance*][EfronStein1981]
* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching], where it
  bounds the information that the entries of random tables give about a test.
-/

public section

namespace Cslib.Probability.PMF

open Finset

/-- **The variance explained by single coordinates.** For independent coordinates, the variances
of the conditional means of `f` given one coordinate add up to at most the variance of `f`. -/
theorem sum_variance_expect_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : ∀ i, PMF (A i)) (f : (∀ i, A i) → ℝ) :
    ∑ i, variance (μ i) (fun a => expect (pi μ) fun x => f (Function.update x i a)) ≤
      variance (pi μ) f := by
  set m := expect (pi μ) f
  -- Redraw coordinate `i` independently, then exchange the two means.
  have redraw (i : ι) (F : (∀ i, A i) → ℝ) (g : A i → ℝ) :
      (expect (pi μ) fun x => F x * g (x i)) =
        expect (μ i) fun a => (expect (pi μ) fun x => F (Function.update x i a)) * g a := by
    refine (sum_pi_mul_update μ i fun x => F x * g (x i)).trans ?_
    change (expect (pi μ) fun y => expect (μ i) fun a =>
      F (Function.update y i a) * g (Function.update y i a i)) = _
    simp only [Function.update_self]
    rw [expect_comm]
    simp only [expect_mul_const]
  have mean (i : ι) : (expect (μ i) fun a => expect (pi μ) fun x => f (Function.update x i a)) =
      m := by
    simpa only [mul_one] using (redraw i f fun _ => 1).symm
  set h : ∀ i, A i → ℝ := fun i a => (expect (pi μ) fun x => f (Function.update x i a)) - m
    with hh
  have centered (i : ι) : expect (μ i) (h i) = 0 := by
    simp only [hh, expect_sub, mean, expect_const, sub_self]
  have explained (i : ι) :
      variance (μ i) (fun a => expect (pi μ) fun x => f (Function.update x i a)) =
        expect (μ i) fun a => h i a ^ 2 := by
    simp only [variance, mean]
    rfl
  have square : (expect (pi μ) fun x => (∑ i, h i (x i)) ^ 2) =
      ∑ i, expect (μ i) fun a => h i a ^ 2 :=
    sum_pi_mul_sum_sq_of_mean_zero μ h centered
  have cross : (expect (pi μ) fun x => (f x - m) * ∑ i, h i (x i)) =
      ∑ i, expect (μ i) fun a => h i a ^ 2 := by
    simp only [mul_sum, expect_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [redraw i (fun x => f x - m) (h i)]
    refine congrArg (expect (μ i)) (funext fun a => ?_)
    simp only [hh, expect_sub, expect_const, sq]
  have residual : (expect (pi μ) fun x => (f x - m - ∑ i, h i (x i)) ^ 2) =
      variance (pi μ) f - 2 * (expect (pi μ) fun x => (f x - m) * ∑ i, h i (x i)) +
        expect (pi μ) fun x => (∑ i, h i (x i)) ^ 2 := by
    have : (fun x => (f x - m - ∑ i, h i (x i)) ^ 2) = fun x =>
        (f x - m) ^ 2 - 2 * ((f x - m) * ∑ i, h i (x i)) + (∑ i, h i (x i)) ^ 2 :=
      funext fun x => by ring
    rw [this, expect_add, expect_sub, expect_const_mul]
    rfl
  have nonneg : 0 ≤ expect (pi μ) fun x => (f x - m - ∑ i, h i (x i)) ^ 2 :=
    sum_toReal_mul_nonneg _ fun x _ => sq_nonneg _
  rw [residual, cross, square] at nonneg
  rw [sum_congr rfl fun i _ => explained i]
  linarith

end Cslib.Probability.PMF
