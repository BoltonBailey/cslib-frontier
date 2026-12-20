/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, intersection matrices of finite set families)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Combinatorics.InclusionExclusion
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Intersection matrices of hereditary families

For a finite family `D` of nonempty finite sets, `Matrix.intersectionMatrix R D` records whether
two members intersect. If every nonempty subset of a member also belongs to `D`, its determinant
is a product of signs and hence a unit over every commutative ring. In particular the matrix
has full rank over every nontrivial commutative ring, including every field and every finite
characteristic.

The exact determinant is Knill's unimodularity theorem for the connection matrix of a finite
abstract simplicial complex [Knill2019Energy, Theorem 1, p. 1]. The source uses
`(-1) ^ (S.card - 1)`; nonemptiness makes this equal to `(-1) ^ (S.card + 1)`.
Here the integral identity is proved over any commutative coefficient ring.

The proof factors the matrix as `Z * Δ * Zᵀ`, where `Z S U = [U ⊆ S]` and
`Δ U U = (-1) ^ (U.card + 1)`. Inclusion-exclusion supplies the entries; ordering the sets by
cardinality makes `Z` unitriangular. The empty family is allowed. An empty *member* is
excluded because it would give a zero row.

## Main definitions

* `Matrix.intersectionMatrix`: the zero-one nonempty-intersection matrix of a finite set family.

## Main results

* `Matrix.det_intersectionMatrix`: its exact signed determinant for a family of nonempty
  sets closed under nonempty subsets.
* `Matrix.rank_intersectionMatrix`: the matrix has full rank over every nontrivial commutative
  ring.

## References

* [O. Knill, *The Energy of a Simplicial Complex*][Knill2019Energy], Theorem 1, p. 1
-/

public section

open Cslib.ForMathlib.Finset (sum_powerset_erase_neg_one_pow_card)

namespace Matrix

open Finset

variable {κ R : Type*} [DecidableEq κ]

/-- The zero-one matrix whose entry is one exactly when the two members intersect. -/
@[expose] def intersectionMatrix (R : Type*) [Zero R] [One R] (D : Finset (Finset κ)) :
    Matrix D D R :=
  fun S T => if (S.val ∩ T.val).Nonempty then 1 else 0

private def subsetZeta (R : Type*) [Zero R] [One R] (D : Finset (Finset κ)) : Matrix D D R :=
  fun S U => if U.val ⊆ S.val then 1 else 0

private theorem det_subsetZeta [CommRing R] (D : Finset (Finset κ)) :
    (subsetZeta R D).det = 1 := by
  classical
  have hT : (subsetZeta R D).BlockTriangular fun S => OrderDual.toDual S.val.card :=
    fun S U hlt => by
      simp [subsetZeta, show ¬U.val ⊆ S.val from
        fun h => not_le_of_gt hlt (card_le_card h)]
  rw [hT.det]
  refine prod_eq_one fun b _ => ?_
  suffices (subsetZeta R D).toSquareBlock (fun S => OrderDual.toDual S.val.card) b = 1 by
    rw [this, det_one]
  ext ⟨S, hS⟩ ⟨U, hU⟩
  simp only [toSquareBlock_def, Matrix.one_apply, Subtype.mk.injEq]
  refine if_congr ⟨fun h => ?_, fun h => by cases h; exact fun _ hx => hx⟩ rfl rfl
  have hcard : S.val.card = U.val.card := congrArg OrderDual.ofDual (hS.trans hU.symm)
  exact Subtype.ext (eq_of_subset_of_card_le h hcard.le).symm

private theorem intersectionMatrix_factorization [CommRing R] (D : Finset (Finset κ))
    (hnonempty : ∀ S ∈ D, S.Nonempty)
    (hdown : ∀ S ∈ D, ∀ U ⊆ S, U.Nonempty → U ∈ D) :
    intersectionMatrix R D = subsetZeta R D * diagonal (fun U => (-1 : R) ^ (U.val.card + 1)) *
      (subsetZeta R D).transpose := by
  classical
  ext S T
  rw [Matrix.mul_apply]
  simp only [intersectionMatrix, mul_diagonal, subsetZeta, transpose_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [← sum_powerset_erase_neg_one_pow_card (R := R) (S.val ∩ T.val)]
  symm
  rw [Finset.sum_coe_sort D (fun U =>
    if U ⊆ T.val then if U ⊆ S.val then (-1 : R) ^ (U.card + 1) else 0 else 0)]
  have hfilter : D.filter (fun U => U ⊆ S.val ∧ U ⊆ T.val) =
      (S.val ∩ T.val).powerset.erase ∅ := by
    ext U
    simp only [mem_filter, mem_erase, mem_powerset, subset_inter_iff]
    exact ⟨fun ⟨hU, hUS, hUT⟩ => ⟨(hnonempty U hU).ne_empty, hUS, hUT⟩,
      fun ⟨hU, hUS, hUT⟩ => ⟨hdown _ S.prop _ hUS (ne_empty_iff_nonempty.mp hU), hUS, hUT⟩⟩
  rw [← hfilter, sum_filter]
  refine sum_congr rfl fun U _ => ?_
  by_cases hUS : U ⊆ S.val <;> by_cases hUT : U ⊆ T.val <;> simp [hUS, hUT]

/-- Knill's unimodularity formula [Knill2019Energy, Theorem 1] for a family of nonempty sets
closed under nonempty subsets. The exact determinant identity holds over every commutative
ring, including characteristic two. -/
theorem det_intersectionMatrix [CommRing R] (D : Finset (Finset κ))
    (hnonempty : ∀ S ∈ D, S.Nonempty)
    (hdown : ∀ S ∈ D, ∀ U ⊆ S, U.Nonempty → U ∈ D) :
    (intersectionMatrix R D).det = ∏ S : D, (-1 : R) ^ (S.val.card + 1) := by
  rw [intersectionMatrix_factorization D hnonempty hdown, det_mul, det_mul,
    det_transpose, det_subsetZeta, det_diagonal, one_mul, mul_one]

/-- The nonempty-intersection matrix of a family of nonempty sets closed under nonempty
subsets has rank equal to the family size. No characteristic-zero assumption is needed. -/
theorem rank_intersectionMatrix [CommRing R] [Nontrivial R] (D : Finset (Finset κ))
    (hnonempty : ∀ S ∈ D, S.Nonempty)
    (hdown : ∀ S ∈ D, ∀ U ⊆ S, U.Nonempty → U ∈ D) :
    (intersectionMatrix R D).rank = D.card := by
  classical
  rw [← Fintype.card_coe D]
  apply rank_of_isUnit
  rw [isUnit_iff_isUnit_det, det_intersectionMatrix D hnonempty hdown, prod_pow_eq_pow_sum]
  exact (isUnit_one.neg).pow _

end Matrix
