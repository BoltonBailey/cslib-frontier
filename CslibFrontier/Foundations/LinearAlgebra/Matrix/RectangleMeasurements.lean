/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearMeasurements
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.Data.Finset.SignedKernel
import Mathlib.Algebra.Order.Star.Int

/-!
# Trace recovery from fixed rectangle sums

A test fixes one side of a rectangle and allows every finite set on the other side.
When the possible intersection counts on `U` are too few to distinguish its subsets,
the tests cannot determine the trace on `U`, even on positive semidefinite integer
matrices with entries in `{-1, 0, 1}`. The ambient index type can be infinite.

## Main results

* `Cslib.ForMathlib.Matrix.exists_vecMulVec_of_prod_card_inter_lt`: a matrix
  with positive trace on the unknown region and the same tested sums as the zero matrix.

## References

* [Fixed rectangle measurements](https://opengoat.com/c/pnp/t/1b0dc45b3f0b.json).
  Here the count uses the unknown part of each test separately.
-/

public section

open Finset Matrix

namespace Cslib.ForMathlib.Matrix

/-- A single signed vector yields an outer product supported on `U × U` that escapes
all the fixed tests. The same vector works for both orientations and every other side. -/
theorem exists_vecMulVec_of_prod_card_inter_lt {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : Finset α) (A : ι → Finset α)
    (h : ∏ j, ((A j ∩ U).card + 1) < 2 ^ U.card) :
    ∃ z : α → ℤ, let M := vecMulVec z z
      M.PosSemidef ∧ IsUnitTrinary M ∧
      (∀ i k, i ∉ U ∨ k ∉ U → M i k = 0) ∧
      0 < ∑ i ∈ U, M i i ∧
      ∀ j (B : Finset α), (∑ i ∈ A j, ∑ k ∈ B, M i k) = 0 ∧
        (∑ k ∈ B, ∑ i ∈ A j, M k i) = 0 := by
  obtain ⟨z, hn, hb, hs, hz⟩ := exists_signed_kernel_of_prod_card_inter_lt U A h
  refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using posSemidef_vecMulVec_self_star z
  · refine (isUnitTrinary_int_iff _).2 fun i k => ?_
    rw [vecMulVec_apply, abs_mul]
    exact (mul_le_mul (hb i) (hb k) (abs_nonneg _) zero_le_one).trans (by simp)
  · rintro i k (hi | hk)
    · rw [vecMulVec_apply, hs i hi, zero_mul]
    · rw [vecMulVec_apply, hs k hk, mul_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact sum_pos' (fun k _ => mul_self_nonneg (z k))
      ⟨i, of_not_not fun h => hi (hs i h), mul_self_pos.mpr hi⟩
  · intro j B
    simp [vecMulVec_apply, ← mul_sum, ← sum_mul, hz j]

end Cslib.ForMathlib.Matrix
