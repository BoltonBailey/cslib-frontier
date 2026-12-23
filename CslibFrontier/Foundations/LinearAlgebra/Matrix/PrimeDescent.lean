/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.NumberTheory.PrimeAvoidance
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Specializing integer row relations at a small prime

The prime descent in Section 17 of [OpenAI2026HamiltonianPermanent] clears a
rational row relation by a maximal minor. Avoiding the prime factors of this
minor preserves the relation over every extension of the chosen prime field.
The matrix may have arbitrarily many rows. Finitely many columns suffice to
ensure that a finite subfamily of the rows spans the rational row space.

## Main results

* `Cslib.ForMathlib.Matrix.mem_rowSpan_iff_annihilates_kernel` tests row membership on kernel
  vectors.
* `Cslib.ForMathlib.Matrix.exists_bounded_row_denominator` clears coefficients with a common minor.
* `Cslib.ForMathlib.Matrix.exists_prime_preserving_rowSpan` chooses one prime for all the row
  relations.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Submodule

variable {m n : Type*}

/-- The row span consists of exactly the linear forms vanishing on the kernel. -/
theorem mem_rowSpan_iff_annihilates_kernel [Fintype n]
    {K : Type*} [Field K] (A : Matrix m n K) (u : n → K) :
    u ∈ span K (Set.range A.row) ↔ ∀ v, A *ᵥ v = 0 → u ⬝ᵥ v = 0 := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff,
    (dotProductEquiv K n).surjective.forall]
  refine forall_congr' fun v => ?_
  rw [← SetLike.mem_coe, coe_dualAnnihilator_span, Set.mem_ofPred_eq, Set.range_subset_iff]
  simp [dotProduct_comm v, funext_iff, mulVec, row]

/-- A single bounded nonzero determinant clears every rational row relation of
an integer matrix. The bound depends on the rank and entry height. -/
theorem exists_bounded_row_denominator [Finite n]
    (A : Matrix m n ℤ) (B : ℕ) (hB : ∀ i j, |A i j| ≤ B) :
    ∃ d : ℤ, d ≠ 0 ∧ |d| ≤ (Nat.factorial (A.map (Int.castRingHom ℚ)).rank *
      B ^ (A.map (Int.castRingHom ℚ)).rank : ℕ) ∧
      ∀ u : n → ℤ, (fun j => (u j : ℚ)) ∈ span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row) →
        d • u ∈ span ℤ (Set.range A.row) := by
  classical
  let φ := Int.castRingHom ℚ
  let Q := A.map φ
  -- A finite row basis suffices even when the original row type is infinite.
  obtain ⟨κ, i, _, hspan, hrows⟩ := exists_linearIndependent' ℚ Q.row
  have : Finite κ := hrows.finite
  let _ := Fintype.ofFinite κ
  let T := Q.submatrix i id
  change span ℚ (Set.range T.row) = _ at hspan
  change LinearIndependent ℚ T.row at hrows
  have hrank : T.rank = Q.rank := by
    refine le_antisymm (rank_submatrix_le_of_finite_width Q i id) ?_
    have h (j : m) : Q.row j ∈ LinearMap.range T.vecMulLinear := by
      rw [range_vecMulLinear, hspan]
      exact subset_span ⟨j, rfl⟩
    choose C hC using fun j => LinearMap.mem_range.mp (h j)
    have hQ : Q = _root_.Matrix.of C * T := _root_.Matrix.ext fun j k => congrFun (hC j).symm k
    exact (congrArg rank hQ).trans_le (rank_mul_le_right _ _)
  obtain ⟨a, c, ha, _, hdet⟩ := exists_submatrix_det_ne_zero T
  -- A maximal minor of T uses every basis row.
  have hsurj := ha.surjective_of_finite
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hrows.rank_matrix]))
  let r := i ∘ a
  let S := (A.submatrix r c).transpose
  let d := S.det
  have hcast : φ d = (T.submatrix a c).det := by
    rw [show d = (A.submatrix r c).det from det_transpose _]
    exact φ.map_det _
  have hd : d ≠ 0 := fun h => hdet (by rw [← hcast, h, map_zero])
  have hsize : |d| ≤ (Nat.factorial Q.rank * B ^ Q.rank : ℕ) := by
    rw [← hrank]
    simpa [d, nsmul_eq_mul] using det_le (abv := AbsoluteValue.abs)
      (show ∀ i j, |S i j| ≤ B from fun i j => hB (r j) (c i))
  refine ⟨d, hd, hsize, ?_⟩
  intro u hu
  have hspan' : span ℚ (Set.range (Q.submatrix r id).row) = span ℚ (Set.range Q.row) := by
    change span ℚ (Set.range (T.row ∘ a)) = _
    rw [hsurj.range_comp, hspan]
  rw [← hspan', ← range_vecMulLinear] at hu
  obtain ⟨v, hv⟩ := hu
  change v ᵥ* (A.submatrix r id).map φ = φ ∘ u at hv
  have hS : S.map φ *ᵥ v = φ ∘ (u ∘ c) := by
    unfold S
    rw [transpose_map, mulVec_transpose]
    exact funext fun i => congrFun hv (c i)
  let z := S.cramer (u ∘ c)
  have hz : φ ∘ z = φ d • v := map_cramer_eq_det_smul φ hS
  -- Verify the integral combination by casting back to ℚ.
  apply span_mono (Set.range_comp_subset_range r A.row)
  change _ ∈ span ℤ (Set.range (A.submatrix r id).row)
  rw [← range_vecMulLinear]
  refine ⟨z, funext fun j => Int.cast_injective (α := ℚ) ?_⟩
  change φ ((z ᵥ* A.submatrix r id) j) = φ ((d • u) j)
  rw [φ.map_vecMul, hz, smul_vecMul, hv]
  simp [smul_eq_mul]

/-- One prime of polynomial numerical size in the denominator bit bound preserves
every integral vector in the rational row span, over every extension field. The
positive exceptional factor allows simultaneous specialization of fixed constants. -/
theorem exists_prime_preserving_rowSpan [Finite n]
    (A : Matrix m n ℤ) (B b E : ℕ)
    (hB : ∀ i j, |A i j| ≤ B) (hE : 0 < E)
    (hb : E * (Nat.factorial (A.map (Int.castRingHom ℚ)).rank *
      B ^ (A.map (Int.castRingHom ℚ)).rank) < 2 ^ b) :
    ∃ p, p.Prime ∧ p ≤ (6 * (b + 1)) ^ 2 ∧ ¬p ∣ E ∧
      ∀ (K : Type*) [Field K] [CharP K p] (u : n → ℤ),
        (fun j => (u j : ℚ)) ∈ span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row) →
        (fun j => (u j : K)) ∈ span K (Set.range (A.map (Int.castRingHom K)).row) := by
  obtain ⟨d, hd, hsize, hden⟩ := exists_bounded_row_denominator A B hB
  let r := (A.map (Int.castRingHom ℚ)).rank
  have hsize' : d.natAbs ≤ Nat.factorial r * B ^ r := by
    exact_mod_cast (Int.natCast_natAbs d ▸ hsize : (d.natAbs : ℤ) ≤ _)
  obtain ⟨p, hp, hpb, hgood⟩ := Nat.exists_prime_not_dvd_of_lt_two_pow
    (Nat.mul_pos hE (Int.natAbs_pos.mpr hd))
    (lt_of_le_of_lt (Nat.mul_le_mul_left E hsize') hb)
  refine ⟨p, hp, hpb, fun h => hgood (dvd_mul_of_dvd_left h _), ?_⟩
  intro K _ _ u hu
  have hdK : (d : K) ≠ 0 := by
    intro h
    have hdiv := (CharP.intCast_eq_zero_iff K p d).mp h
    exact hgood (dvd_mul_of_dvd_right (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv) _)
  let f := (Algebra.linearMap ℤ K).compLeft n
  have h := image_span_subset_span f _ (Set.mem_image_of_mem f (hden u hu))
  rw [map_smul, ← Int.cast_smul_eq_zsmul K, ← Set.range_comp] at h
  exact (Submodule.smul_mem_iff _ hdK).mp (span_subset_span ℤ K _ h)

end Cslib.ForMathlib.Matrix
