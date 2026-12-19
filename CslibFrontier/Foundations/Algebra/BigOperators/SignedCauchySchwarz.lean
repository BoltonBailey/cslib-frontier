/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cauchy–Schwarz with signed weights

`Cslib.ForMathlib.Finset.sq_sum_mul_mul_le`: in a linearly ordered commutative ring,
`(∑ c a b)² ≤ (∑ |c| a²) (∑ |c| b²)`. It is Mathlib's weighted
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` with the weights `|c| a²` and `|c| b²`. It bounds a
sum against a signed measure (for instance the difference of two laws) by the second moments
under its total variation.
-/

public section

namespace Cslib.ForMathlib.Finset

/-- **Weighted Cauchy–Schwarz** with signed weights: `(∑ c a b)² ≤ (∑ |c| a²) (∑ |c| b²)`. -/
theorem sq_sum_mul_mul_le {κ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset κ) (c a b : κ → R) :
    (∑ k ∈ s, c k * (a k * b k)) ^ 2 ≤ (∑ k ∈ s, |c k| * a k ^ 2) * ∑ k ∈ s, |c k| * b k ^ 2 :=
  _root_.Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    fun k _ => le_of_eq <| by rw [mul_pow, mul_pow, ← sq_abs (c k)]; ring

end Cslib.ForMathlib.Finset
