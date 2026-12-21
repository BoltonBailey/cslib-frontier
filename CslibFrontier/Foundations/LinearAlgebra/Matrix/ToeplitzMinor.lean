/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Toeplitz
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Rank deficiency of an arbitrary Toeplitz submatrix

Select any distinct rows and columns before sampling the diagonals over a finite field.
Despite dependencies among the entries, a fixed nonzero vector maps to a uniform vector.
Counting pairs of seeds and nonzero kernel vectors gives an exact moment and a tail bound.

## Main results

* `Cslib.ForMathlib.Matrix.sum_toeplitz_submatrix_nullity` counts nonzero kernel elements over all
  seeds.
* `Cslib.ForMathlib.Matrix.card_toeplitz_submatrix_nullity_ge` bounds the number of deficient
  seeds.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {K ι κ : Type*} [Field K] {m n : ℕ}

private theorem toeplitz_submatrix_surjective [Fintype κ]
    (r : ι ↪ Fin m) (c : κ ↪ Fin n) {x : κ → K} (hx : x ≠ 0) :
    Function.Surjective fun a : Fin (m + n - 1) → K =>
      (toeplitz a).submatrix r c *ᵥ x := by
  have hx' : Function.extend c x 0 ≠ 0 := by
    intro h
    apply hx
    ext j
    exact (c.injective.extend_apply x 0 j).symm.trans (congrFun h _)
  intro y
  obtain ⟨a, ha⟩ := toeplitz_mulVec_surjective (m := m) hx' (Function.extend r y 0)
  dsimp only at ha
  rw [mulVec_extend_zero c.injective] at ha
  exact ⟨a, funext fun i => (congrFun ha (r i)).trans (r.injective.extend_apply y 0 i)⟩

variable [Fintype K] [Fintype ι] [Fintype κ]

open Classical in
private theorem sum_nonzero_kernel (M : Matrix ι κ K) :
    (∑ x ∈ univ.erase (0 : κ → K), if M *ᵥ x = 0 then 1 else 0) =
      Fintype.card K ^ (Fintype.card κ - M.rank) - 1 := by
  have h := Finset.sum_erase_add (univ : Finset (κ → K))
    (fun x => if M *ᵥ x = 0 then 1 else (0 : ℕ)) (mem_univ 0)
  have hcard : (∑ x, if M *ᵥ x = 0 then 1 else (0 : ℕ)) =
      Fintype.card K ^ (Fintype.card κ - M.rank) := by
    rw [Finset.sum_boole]
    change (univ.filter (fun x => M.mulVecLin x = 0)).card = _
    rw [LinearMap.card_filter_eq_card_ker _ ⟨0, map_zero _⟩,
      LinearMap.card_ker_eq_pow_sub_finrank, finrank_range_mulVecLin, Module.finrank_pi]
  rw [hcard, mulVec_zero, ite_eq_left rfl] at h
  exact (Nat.eq_sub_of_add_eq h)

open Classical in
/-- Count nonzero kernel vectors across all seeds, clearing the denominator of the
uniform expectation. The two sets of indices need not be intervals. -/
theorem sum_toeplitz_submatrix_nullity (r : ι ↪ Fin m) (c : κ ↪ Fin n) :
    (∑ a : Fin (m + n - 1) → K, (Fintype.card K ^
      (Fintype.card κ - ((toeplitz a).submatrix r c).rank) - 1)) *
      Fintype.card K ^ Fintype.card ι =
    (Fintype.card K ^ Fintype.card κ - 1) * Fintype.card K ^ (m + n - 1) := by
  simp_rw [← sum_nonzero_kernel]
  rw [sum_comm, Finset.sum_mul]
  have h (x : κ → K) (hx : x ∈ univ.erase 0) :
      (∑ a : Fin (m + n - 1) → K, if (toeplitz a).submatrix r c *ᵥ x = 0 then 1 else 0) *
        Fintype.card K ^ Fintype.card ι = Fintype.card K ^ (m + n - 1) := by
    let f : (Fin (m + n - 1) → K) →+ (ι → K) :=
      { toFun := fun a => (toeplitz a).submatrix r c *ᵥ x
        map_zero' := by simp
        map_add' := fun a b => by
          rw [toeplitz_add, submatrix_add]
          exact add_mulVec _ _ _ }
    have he := AddMonoidHom.card_filter_eq_mul_card_of_surjective f
      (toeplitz_submatrix_surjective r c (mem_erase.mp hx).1) 0
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin] at he
    rw [Finset.sum_boole]
    exact he
  rw [sum_congr rfl h, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fun]

open Classical in
/-- For a minor with at least as many rows as columns, the fraction with nullity at
least `t` is at most the reciprocal of `q^t - 1` when `t` is positive. The formula
retains the extra saving for tall matrices and also covers wide matrices. -/
theorem card_toeplitz_submatrix_nullity_ge (r : ι ↪ Fin m) (c : κ ↪ Fin n) (t : ℕ) :
    #{a : Fin (m + n - 1) → K | t ≤ Fintype.card κ - ((toeplitz a).submatrix r c).rank} *
      (Fintype.card K ^ t - 1) * Fintype.card K ^ Fintype.card ι ≤
        (Fintype.card K ^ Fintype.card κ - 1) * Fintype.card K ^ (m + n - 1) := by
  rw [← sum_toeplitz_submatrix_nullity (K := K) r c]
  apply Nat.mul_le_mul_right
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine le_trans (sum_le_sum fun a ha => ?_) (sum_le_sum_of_subset (filter_subset _ _))
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right Fintype.card_pos (mem_filter.mp ha).2) _

end Cslib.ForMathlib.Matrix
