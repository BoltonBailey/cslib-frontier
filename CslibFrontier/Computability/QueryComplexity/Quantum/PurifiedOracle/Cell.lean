/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Testing a cell of a purified table

For a nonempty alphabet, a fresh cell is in the uniform state `|+⟩`.
Projecting onto its span splits a joint device and table vector into two orthogonal
components. Call the component perpendicular to `|+⟩` occupied, following the
recording interpretation of [Zhandry2019]. The test acts on a single cell even
when the device and the other cells are entangled with it.

## Main results

* `norm_sq_uniformAt_add_norm_sq_occupiedAt` splits the squared norm of any joint vector.
* `uniformAt_allPlus` and `occupiedAt_allPlus` describe the initial state.
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix Function TableRegister

variable {X : Type*} {V : X → Type*} {D : Type*}

section Cell

variable [∀ x, Fintype (V x)]

variable (V) in
/-- The projector `|+⟩⟨+|` on the register `x`: every entry is `1 / |V x|`. -/
noncomputable def plusProj (x : X) : Matrix (V x) (V x) ℂ :=
  vecMulVec (plus V x).ofLp (star (plus V x).ofLp)

theorem plusProj_apply (x : X) (v w : V x) : plusProj V x v w = (Fintype.card (V x) : ℂ)⁻¹ := by
  simp only [plusProj, vecMulVec_apply, plus_apply, Pi.star_apply]
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]

theorem conjTranspose_plusProj (x : X) : (plusProj V x)ᴴ = plusProj V x := by
  ext v w
  simp [plusProj_apply]

theorem plusProj_mul_self (x : X) : plusProj V x * plusProj V x = plusProj V x := by
  ext v w
  simp only [Matrix.mul_apply, plusProj_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let _ : Nonempty (V x) := ⟨v⟩
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end Cell

section Tests

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  [DecidableEq D]

variable (V D) in
/-- The test `uniformAt x = |+⟩⟨+|` on the register `x`. -/
@[expose]
noncomputable def uniformAt (x : X) : Matrix (D × Table V) (D × Table V) ℂ :=
  onRegister x (plusProj V x)

variable (V D) in
/-- The complementary test `occupiedAt x = 1 - uniformAt x`. -/
@[expose]
noncomputable def occupiedAt (x : X) : Matrix (D × Table V) (D × Table V) ℂ :=
  1 - uniformAt V D x

theorem uniformAt_add_occupiedAt (x : X) : uniformAt V D x + occupiedAt V D x = 1 := by
  rw [occupiedAt, add_sub_cancel]

theorem isHermitian_uniformAt (x : X) : (uniformAt V D x).IsHermitian := by
  rw [IsHermitian, uniformAt, conjTranspose_onRegister, conjTranspose_plusProj]

theorem isHermitian_occupiedAt (x : X) : (occupiedAt V D x).IsHermitian := by
  rw [IsHermitian, occupiedAt, conjTranspose_sub, conjTranspose_one, (isHermitian_uniformAt x).eq]

variable [Fintype D]

theorem uniformAt_mulVec (x : X) (φ : D × Table V → ℂ) (d : D) (T : Table V) :
    (uniformAt V D x *ᵥ φ) (d, T) = (Fintype.card (V x) : ℂ)⁻¹ * ∑ v, φ (d, update T x v) := by
  simp only [uniformAt, onRegister_mulVec, plusProj_apply, Finset.mul_sum]

theorem uniformAt_toEuclideanLin_apply (x : X) (φ : EuclideanSpace ℂ (D × Table V)) (d : D)
    (T : Table V) :
    ((uniformAt V D x).toEuclideanLin φ).ofLp (d, T) =
      (Fintype.card (V x) : ℂ)⁻¹ * ∑ v, φ.ofLp (d, update T x v) := by
  rw [Matrix.ofLp_toLpLin, uniformAt_mulVec]

/-- At a uniform cell the slice is independent of the cell value. -/
theorem slice_update_of_uniformAt {x : X} {ξ : EuclideanSpace ℂ (D × Table V)}
    (h : (uniformAt V D x).toEuclideanLin ξ = ξ)
    (T : Table V) (v : V x) : slice ξ (update T x v) = slice ξ T := by
  ext d
  rw [slice_apply, slice_apply, ← h, uniformAt_toEuclideanLin_apply,
    uniformAt_toEuclideanLin_apply]
  simp only [update_idem]

theorem uniformAt_mul_self (x : X) : uniformAt V D x * uniformAt V D x = uniformAt V D x := by
  rw [uniformAt, onRegister_mul, plusProj_mul_self]

/-- The two alternatives are orthogonal. -/
theorem uniformAt_mul_occupiedAt (x : X) : uniformAt V D x * occupiedAt V D x = 0 := by
  rw [occupiedAt]
  exact IsIdempotentElem.mul_one_sub_self (uniformAt_mul_self x)

/-- `uniformAt x` and `occupiedAt x` split the squared norm. -/
theorem norm_sq_uniformAt_add_norm_sq_occupiedAt (x : X) (φ : EuclideanSpace ℂ (D × Table V)) :
    ‖(uniformAt V D x).toEuclideanLin φ‖ ^ 2 +
      ‖(occupiedAt V D x).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have hsum : (uniformAt V D x).toEuclideanLin φ + (occupiedAt V D x).toEuclideanLin φ = φ := by
    rw [← LinearMap.add_apply, ← map_add, uniformAt_add_occupiedAt, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have horth : inner ℂ ((uniformAt V D x).toEuclideanLin φ)
      ((occupiedAt V D x).toEuclideanLin φ) = 0 := by
    rw [(isSymmetric_toEuclideanLin_iff.2 (isHermitian_uniformAt x)) φ, ← toEuclideanLin_mul_apply,
      uniformAt_mul_occupiedAt, map_zero, LinearMap.zero_apply, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at h
  simpa only [sq] using h.symm

/-- The test `uniformAt x` is a contraction. -/
theorem norm_sq_uniformAt_le (x : X) (φ : EuclideanSpace ℂ (D × Table V)) :
    ‖(uniformAt V D x).toEuclideanLin φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  rw [← norm_sq_uniformAt_add_norm_sq_occupiedAt x φ]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The purified state passes the test `uniformAt x`. -/
theorem uniformAt_allPlus (x : X) (ψ : EuclideanSpace ℂ D) :
    (uniformAt V D x).toEuclideanLin (allPlus ψ) = allPlus ψ := by
  ext ⟨d, T⟩
  rw [uniformAt_toEuclideanLin_apply]
  simp only [allPlus_apply', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let _ : Nonempty (V x) := ⟨T x⟩
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- An initial table has no occupied cells: `occupiedAt x (ψ ⊗ |+⟩^X) = 0`. -/
theorem occupiedAt_allPlus (x : X) (ψ : EuclideanSpace ℂ D) :
    (occupiedAt V D x).toEuclideanLin (allPlus ψ) = 0 := by
  rw [occupiedAt, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    uniformAt_allPlus, sub_self]

end Tests

end Cslib.Quantum.PurifiedOracle
