/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.BooleanAnalysis.QuadraticMoments

/-!
# Detecting the second-order Reed–Muller code by Hamming weights

The Hamming weight distribution of a coset determines whether its representative
belongs to the code. In fact, just one moment of the centered weights suffices.
We center a weight `w` by taking `2 ^ n - 2 * w`, the number of zeros minus
the number of ones. The expectation is uniform over the code.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.coset_weight_moment_gap` detects code
  membership by a gap of less than two at any even order at least eight.

## References

* This is an application of the moment comparison in
  `CslibFrontier.Foundations.BooleanAnalysis.QuadraticMoments` and the
  identity `boolWalshSum_zero_eq` relating the Walsh sum to Hamming weight.
-/

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset
open scoped BigOperators

/-- At every even order at least eight, the code maximizes the centered Hamming
weight moment among its cosets. A coset is the code exactly when the deficit
is less than two. The unit weights in the moment expansion make this deficit
twice an integer, even though the moment is an average. -/
public theorem coset_weight_moment_gap {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (hk : 8 ≤ k) (he : Even k) :
    let M := fun g : (Fin n → ZMod 2) → ZMod 2 =>
      𝔼 q : {q : (Fin n → ZMod 2) → ZMod 2 // boolAlgDeg q ≤ 2},
        ((2 : ℝ) ^ n - 2 * boolHammingWeight (q.val + g)) ^ k
    M f ≤ M 0 ∧ (M 0 - M f < 2 ↔ boolAlgDeg f ≤ 2) := by
  intro M
  have bridge (g : (Fin n → ZMod 2) → ZMod 2) :
      M g = quadraticMoment (fun _ => 1) g k := by
    apply expect_congr rfl
    intro q _
    have h := congrArg (Int.cast : ℤ → ℝ) (boolWalshSum_zero_eq (q.val + g))
    simp only [boolWalshSum_eq_sum_sign, dotProduct_zero, add_zero, Int.cast_sum,
      Pi.add_apply, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at h
    simp only [one_mul, h]
  rw [bridge f, bridge 0]
  refine ⟨quadraticMoment_le (fun _ => zero_le_one) f k, ?_⟩
  rw [← quadraticMoment_eq_iff (fun _ => one_pos) f hk he]
  constructor
  · intro h
    rw [eq_comm, ← sub_eq_zero]
    rw [quadraticMoment_sub] at h ⊢
    simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at h ⊢
    suffices ∀ r : ℕ, (2 : ℝ) * r < 2 → (2 : ℝ) * r = 0 from this _ h
    rintro (_ | r) hr
    · simp
    · exact (hr.not_ge (by simp)).elim
  · intro h
    rw [h, sub_self]
    exact zero_lt_two

end Cslib.BooleanAnalysis.DicksonBent
