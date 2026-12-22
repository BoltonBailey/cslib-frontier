/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.BitString.FlipExpect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Directed pivotality on the Boolean cube

Each edge across which a Boolean function changes value has exactly one endpoint of each
colour. Counting from just one colour gives half the influence. Bounding that count by the
size of the smaller colour class gives a Fourier-free comparison with variance.

## Main results

* `Cslib.BitString.influence_signVal_eq_two_mul_expect_pivotal`: a coordinate is `b`-pivotal
  with probability half its influence.
* `Cslib.BitString.totalInfluence_signVal_eq_two_mul_expect_pivotal`: total influence is
  twice the expected number of `b`-pivotal coordinates.
* `Cslib.BitString.influence_signVal_le_expect_sub_expect_sq`: the variance bounds each
  coordinate influence from above.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercises 2.8 and 2.10][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coordinate is `b`-pivotal if flipping it changes the output from `b` to the other value.
For either `b`, this happens with probability half the influence of the coordinate
[O'Donnell, Exercise 2.10][ODonnell2014]. -/
theorem influence_signVal_eq_two_mul_expect_pivotal (f : (ι → Bool) → Bool) (i : ι) (b : Bool) :
    influence i (fun x => signVal (f x)) =
      2 * 𝔼 x, if f x = b ∧ f (update x i (!x i)) ≠ b then (1 : ℝ) else 0 := by
  let D (x : ι → Bool) := if f x = b ∧ f (update x i (!x i)) ≠ b then (1 : ℝ) else 0
  rw [influence_signVal]
  calc
    _ = 𝔼 x, (D x + D (update x i (!x i))) := by
      refine expect_congr rfl fun x _ => ?_
      simp only [D, update_self, Bool.not_not, update_idem, update_eq_self]
      cases b <;> cases f x <;> cases f (update x i (!x i)) <;> simp
    _ = _ := by rw [expect_add_distrib, expect_update_not i D, two_mul]

/-- Total influence is twice the expected number of `b`-pivotal coordinates
[O'Donnell, Exercise 2.10][ODonnell2014]. -/
theorem totalInfluence_signVal_eq_two_mul_expect_pivotal (f : (ι → Bool) → Bool) (b : Bool) :
    totalInfluence (fun x => signVal (f x)) =
      2 * 𝔼 x, (#{i | f x = b ∧ f (update x i (!x i)) ≠ b} : ℝ) := by
  simp only [totalInfluence, natCast_card_filter, expect_sum_comm, mul_sum]
  exact sum_congr rfl fun i _ => influence_signVal_eq_two_mul_expect_pivotal f i b

/-- Each influence is at most twice the distance to the nearer constant
[O'Donnell, Exercise 2.8, hint][ODonnell2014]. -/
theorem influence_signVal_le_two_mul_min (f : (ι → Bool) → Bool) (i : ι) :
    influence i (fun x => signVal (f x)) ≤
      2 * min ((hammingDist f (fun _ => false) : ℝ) / 2 ^ Fintype.card ι)
        (hammingDist f (fun _ => true) / 2 ^ Fintype.card ι) := by
  have h (b : Bool) : influence i (fun x => signVal (f x)) ≤
      2 * ((hammingDist f (fun _ => b) : ℝ) / 2 ^ Fintype.card ι) := by
    rw [influence_signVal_eq_two_mul_expect_pivotal f i (!b), hammingDist_div_two_pow_eq_expect]
    refine mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => ?_) zero_le_two
    cases b <;> cases f x <;> cases f (update x i (!x i)) <;> simp
  rw [mul_min_of_nonneg _ _ zero_le_two]
  exact le_min (h false) (h true)

/-- Every coordinate influence of a Boolean function is at most its variance
[O'Donnell, Exercise 2.8][ODonnell2014]. The proof counts directed edges and applies the
distance bound of Proposition 1.15, without using Fourier formulas. -/
theorem influence_signVal_le_expect_sub_expect_sq (f : (ι → Bool) → Bool) (i : ι) :
    influence i (fun x => signVal (f x)) ≤
      𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 :=
  (influence_signVal_le_two_mul_min f i).trans (two_mul_min_le_expect_sub_expect_sq_signVal f)

end Cslib.BitString
