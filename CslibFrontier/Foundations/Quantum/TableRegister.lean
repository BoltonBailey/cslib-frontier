/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker

/-!
# A table register indexed by a family of finite types

An operator can act on the device, on the table, or on the device controlled by the
table. Taking a slice at a fixed table recovers the corresponding device vector.
-/

public section

namespace Cslib.Quantum

section Apply

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product of matrices acts on a vector factor by factor. -/
theorem toEuclideanLin_mul_apply (A B : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin φ = A.toEuclideanLin (B.toEuclideanLin φ) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Commuting matrices can be applied to a vector in either order. -/
theorem toEuclideanLin_comm_apply {A B : Matrix ι ι ℂ} (h : Commute A B)
    (φ : EuclideanSpace ℂ ι) :
    A.toEuclideanLin (B.toEuclideanLin φ) = B.toEuclideanLin (A.toEuclideanLin φ) := by
  rw [← toEuclideanLin_mul_apply, h.eq, toEuclideanLin_mul_apply]

end Apply

namespace TableRegister

open Matrix Finset Function

open scoped Kronecker

variable {X : Type*} {W : X → Type*} {D : Type*}

/-- The **tables**: one basis state `T x` of the register `W x` for every address `x`. -/
abbrev Table (W : X → Type*) : Type _ := (x : X) → W x

section Placement

variable {Dev : Type*} [DecidableEq X]

variable (Dev) in
/-- Split register `x` off: `Dev × Table W ≃ (Dev × W x) × (the other registers)`. -/
@[expose]
def splitAt (x : X) :
    Dev × Table W ≃ (Dev × W x) × ((y : {y // y ≠ x}) → W y) :=
  ((Equiv.refl Dev).prodCongr (Equiv.piSplitAt x W)).trans
    (Equiv.prodAssoc Dev (W x) _).symm

@[simp] theorem splitAt_apply (x : X) (i : Dev × Table W) :
    splitAt (W := W) Dev x i = ((i.1, i.2 x), fun y : {y // y ≠ x} => i.2 y) :=
  rfl

variable [Fintype X] [∀ x, DecidableEq (W x)]

/-- The operator `M` on `Dev × W x`, placed on `Dev × Table W` as `M ⊗ 1` on the other
registers. -/
@[expose]
def atRegister (x : X) (M : Matrix (Dev × W x) (Dev × W x) ℂ) :
    Matrix (Dev × Table W) (Dev × Table W) ℂ :=
  (M ⊗ₖ (1 : Matrix ((y : {y // y ≠ x}) → W y) ((y : {y // y ≠ x}) → W y) ℂ)
    ).submatrix (splitAt Dev x) (splitAt Dev x)

theorem atRegister_apply (x : X) (M : Matrix (Dev × W x) (Dev × W x) ℂ)
    (i j : Dev × Table W) :
    atRegister (W := W) x M i j =
      if ∀ y, y ≠ x → i.2 y = j.2 y then M (i.1, i.2 x) (j.1, j.2 x) else 0 := by
  simp only [atRegister, submatrix_apply, splitAt_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : ∀ y, y ≠ x → i.2 y = j.2 y
  · have he : (fun y : {y // y ≠ x} => i.2 y) = fun y : {y // y ≠ x} => j.2 y :=
      funext fun y => h y.val y.property
    rw [ite_eq_left he, ite_eq_left h, mul_one]
  · have he : (fun y : {y // y ≠ x} => i.2 y) ≠ fun y : {y // y ≠ x} => j.2 y :=
      fun he => h fun y hy => congrFun he ⟨y, hy⟩
    rw [ite_eq_right he, ite_eq_right h, mul_zero]

/-- `atRegister` multiplies. -/
theorem atRegister_mul [∀ x, Fintype (W x)] [Fintype Dev] (x : X)
    (M N : Matrix (Dev × W x) (Dev × W x) ℂ) :
    atRegister (W := W) x (M * N) = atRegister x M * atRegister x N := by
  rw [atRegister, atRegister, atRegister, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

end Placement

section Tables

variable [Fintype X] [DecidableEq X] [∀ x, DecidableEq (W x)]

/-- An operator `M` on the register `x`, on the tables alone: its entry at `(T, T')` is
`M (T x) (T' x)` if `T` and `T'` agree off `x`, and `0` otherwise. -/
@[expose]
def tableOp (x : X) (M : Matrix (W x) (W x) ℂ) : Matrix (Table W) (Table W) ℂ :=
  Matrix.of fun T T' => if update T x (T' x) = T' then M (T x) (T' x) else 0

theorem tableOp_apply (x : X) (M : Matrix (W x) (W x) ℂ) (T T' : Table W) :
    tableOp x M T T' = if update T x (T' x) = T' then M (T x) (T' x) else 0 :=
  rfl

/-- Taking adjoints commutes with placing an operator on one table cell. -/
theorem conjTranspose_tableOp (x : X) (M : Matrix (W x) (W x) ℂ) :
    (tableOp x M)ᴴ = tableOp x Mᴴ := by
  ext T T'
  have h : update T x (T' x) = T' ↔ update T' x (T x) = T := by
    simp only [update_eq_iff, true_and]
    exact ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩
  simp only [conjTranspose_apply, tableOp_apply, h, apply_ite star, star_zero]

variable [∀ x, Fintype (W x)]

/-- An operator on the register `x` replaces the value at `x`:
`(M_x φ)(T) = ∑ v, M (T x) v · φ(T[x ↦ v])`. -/
theorem tableOp_mulVec (x : X) (M : Matrix (W x) (W x) ℂ) (φ : Table W → ℂ) (T : Table W) :
    (tableOp x M *ᵥ φ) T = ∑ v, M (T x) v * φ (update T x v) := by
  have h : ∀ T' : Table W, tableOp x M T T' * φ T' =
      ∑ v, if T' = update T x v then M (T x) v * φ (update T x v) else 0 := by
    intro T'
    rw [Finset.sum_eq_single (T' x), tableOp_apply]
    · by_cases hT : update T x (T' x) = T'
      · rw [ite_eq_left hT, ite_eq_left hT.symm, hT]
      · rw [ite_eq_right hT, ite_eq_right (Ne.symm hT), zero_mul]
    · intro v _ hv
      rw [ite_eq_right]
      rintro rfl
      exact hv (update_self x v T).symm
    · simp
  simp only [mulVec, dotProduct, h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem tableOp_mul (x : X) (M N : Matrix (W x) (W x) ℂ) :
    tableOp x M * tableOp x N = tableOp x (M * N) := by
  refine Matrix.ext_iff_mulVec.mpr fun φ => funext fun T => ?_
  rw [← mulVec_mulVec, tableOp_mulVec, tableOp_mulVec]
  simp only [tableOp_mulVec, update_self, update_idem, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- Operators on distinct table cells commute. -/
theorem tableOp_commute {x y : X} (hxy : x ≠ y) (M : Matrix (W x) (W x) ℂ)
    (N : Matrix (W y) (W y) ℂ) : Commute (tableOp x M) (tableOp y N) := by
  refine Matrix.ext_iff_mulVec.mpr fun φ => funext fun T => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, tableOp_mulVec, tableOp_mulVec]
  simp only [tableOp_mulVec, update_of_ne hxy.symm, update_of_ne hxy, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [update_comm hxy]
  exact mul_left_comm _ _ _

end Tables

/-- The **slice** `φ(·, T)` of a vector at the table `T`: a vector of the device. -/
@[expose]
def slice (φ : EuclideanSpace ℂ (D × Table W)) (T : Table W) : EuclideanSpace ℂ D :=
  WithLp.toLp 2 fun d => φ.ofLp (d, T)

@[simp] theorem slice_apply (φ : EuclideanSpace ℂ (D × Table W)) (T : Table W) (d : D) :
    (slice φ T).ofLp d = φ.ofLp (d, T) :=
  rfl

/-- The squared norm of a vector is the sum of the squared norms of its slices. -/
theorem norm_sq_eq_sum_slice [Fintype D] [Fintype X] [DecidableEq X] [∀ x, Fintype (W x)]
    (φ : EuclideanSpace ℂ (D × Table W)) :
    ‖φ‖ ^ 2 = ∑ T, ‖slice φ T‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, slice_apply]
  exact Finset.sum_comm

section Ctrl

variable [Fintype X] [∀ x, DecidableEq (W x)]

/-- A device operator **controlled by the table**: `∑ T, K T ⊗ |T⟩⟨T|`, Mathlib's
`Matrix.blockDiagonal` with the table as the control. -/
@[expose]
def ctrl (K : Table W → Matrix D D ℂ) : Matrix (D × Table W) (D × Table W) ℂ :=
  blockDiagonal K

theorem ctrl_apply (K : Table W → Matrix D D ℂ) (p q : D × Table W) :
    ctrl K p q = if p.2 = q.2 then K p.2 p.1 q.1 else 0 :=
  rfl

theorem ctrl_sum {ι : Type*} (s : Finset ι) (K : ι → Table W → Matrix D D ℂ) :
    ctrl (fun T => ∑ i ∈ s, K i T) = ∑ i ∈ s, ctrl (K i) := by
  have h := map_sum (blockDiagonalAddMonoidHom D D (Table W) ℂ) K s
  simp only [blockDiagonalAddMonoidHom_apply] at h
  unfold ctrl
  rw [← h]
  congr 1
  funext T
  rw [Finset.sum_apply]

variable [DecidableEq X] [∀ x, Fintype (W x)] [Fintype D]

theorem ctrl_mulVec (K : Table W → Matrix D D ℂ) (φ : D × Table W → ℂ) (d : D) (T : Table W) :
    (ctrl K *ᵥ φ) (d, T) = ∑ d', K T d d' * φ (d', T) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, ctrl_apply, ite_mul, zero_mul]
  exact Finset.sum_congr rfl fun d' _ => by simp

theorem ctrl_mul (K K' : Table W → Matrix D D ℂ) :
    ctrl K * ctrl K' = ctrl fun T => K T * K' T :=
  (blockDiagonal_mul K K').symm

variable [DecidableEq D]

/-- **The slice formula**: a controlled operator acts on the slice at `T` as `K T`. -/
theorem slice_ctrl (K : Table W → Matrix D D ℂ) (φ : EuclideanSpace ℂ (D × Table W))
    (T : Table W) :
    slice ((ctrl K).toEuclideanLin φ) T = (K T).toEuclideanLin (slice φ T) := by
  ext d
  rw [slice_apply, Matrix.ofLp_toLpLin, ctrl_mulVec, Matrix.ofLp_toLpLin]
  rfl

end Ctrl

section Device

variable [Fintype X] [∀ x, DecidableEq (W x)]

/-- An operator `G` on the device alone: `G ⊗ 1`. -/
@[expose]
def onDevice (G : Matrix D D ℂ) : Matrix (D × Table W) (D × Table W) ℂ :=
  G ⊗ₖ (1 : Matrix (Table W) (Table W) ℂ)

/-- An operator on the device is controlled by the table in the trivial way. -/
theorem onDevice_eq_ctrl (G : Matrix D D ℂ) : onDevice (W := W) G = ctrl fun _ => G :=
  kronecker_one G

variable [DecidableEq X] [∀ x, Fintype (W x)] [Fintype D]

variable [DecidableEq D]

theorem slice_onDevice (G : Matrix D D ℂ) (φ : EuclideanSpace ℂ (D × Table W)) (T : Table W) :
    slice ((onDevice G).toEuclideanLin φ) T = G.toEuclideanLin (slice φ T) := by
  rw [onDevice_eq_ctrl, slice_ctrl]

end Device

section Register

variable [Fintype X] [DecidableEq X] [∀ x, DecidableEq (W x)] [DecidableEq D]

/-- An operator `M` on the register `x` alone: `1 ⊗ M_x`. -/
@[expose]
def onRegister (x : X) (M : Matrix (W x) (W x) ℂ) : Matrix (D × Table W) (D × Table W) ℂ :=
  (1 : Matrix D D ℂ) ⊗ₖ tableOp x M

/-- Adjoining the device identity preserves the adjoint law for a single cell. -/
theorem conjTranspose_onRegister (x : X) (M : Matrix (W x) (W x) ℂ) :
    (onRegister (D := D) x M)ᴴ = onRegister x Mᴴ := by
  rw [onRegister, onRegister, conjTranspose_kronecker, conjTranspose_one, conjTranspose_tableOp]

variable [∀ x, Fintype (W x)] [Fintype D]

/-- A cell operation changes only its table index and leaves the device index fixed. -/
theorem onRegister_mulVec (x : X) (M : Matrix (W x) (W x) ℂ) (φ : D × Table W → ℂ) (d : D)
    (T : Table W) :
    (onRegister x M *ᵥ φ) (d, T) = ∑ v, M (T x) v * φ (d, update T x v) := by
  rw [onRegister, Cslib.ForMathlib.Matrix.one_kronecker_mulVec_apply, tableOp_mulVec]

theorem onRegister_mul (x : X) (M N : Matrix (W x) (W x) ℂ) :
    onRegister (D := D) x M * onRegister x N = onRegister x (M * N) := by
  rw [onRegister, onRegister, onRegister, ← mul_kronecker_mul, Matrix.mul_one, tableOp_mul]

/-- Operators on distinct cells also commute on the joint system. -/
theorem onRegister_commute {x y : X} (hxy : x ≠ y) (M : Matrix (W x) (W x) ℂ)
    (N : Matrix (W y) (W y) ℂ) : Commute (onRegister (D := D) x M) (onRegister y N) := by
  rw [Commute, SemiconjBy, onRegister, onRegister, ← mul_kronecker_mul, ← mul_kronecker_mul,
    (tableOp_commute hxy M N).eq]

/-- **An operator on a register commutes with an operator on the device.** -/
theorem onRegister_commute_onDevice (x : X) (M : Matrix (W x) (W x) ℂ) (G : Matrix D D ℂ) :
    Commute (onRegister x M) (onDevice G) := by
  rw [Commute, SemiconjBy, onRegister, onDevice, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- A controlled operator independent of cell `y` commutes with every operator on that cell. -/
theorem ctrl_commute_onRegister {K : Table W → Matrix D D ℂ} (y : X)
    (hK : ∀ T T' : Table W, (∀ z, z ≠ y → T z = T' z) → K T = K T')
    (M : Matrix (W y) (W y) ℂ) : Commute (ctrl K) (onRegister y M) := by
  refine Matrix.ext_iff_mulVec.mpr fun φ => funext fun ⟨d, T⟩ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ctrl_mulVec, onRegister_mulVec]
  simp only [onRegister_mulVec, ctrl_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun d' _ => ?_
  rw [hK (update T y v) T fun z hz => update_of_ne hz v T]
  exact mul_left_comm _ _ _

end Register

end TableRegister

end Cslib.Quantum
