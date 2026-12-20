/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SL2F4
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Explicit faithful 3D icosahedral representation of `A₅` and `SL₂(𝔽₄)`

This module constructs the classical faithful 3-dimensional icosahedral representation
`A₅ ↪ SO(3, ℝ)` (`Cslib.icosahedralRep`) and transports it across
`Cslib.GF4.sl2GF4EquivAlternatingGroup` to obtain `SL₂(𝔽₄) ↪ SO(3, ℝ)`
(`Cslib.GF4.icosahedralRepSL2`).

The construction works algebraically over `ℚ(φ) = QuadraticAlgebra ℚ 1 1` (with `ω² = 1 + ω`),
using three explicit orthogonal determinant-1 generators `g₂, g₃, R₅`:
* `g₂ = diag(1, -1, -1)` and the cyclic permutation `g₃` generate the 12-element tetrahedral
  subgroup `A₄` (purely rational signed even permutation matrices),
* `R₅ = (1/2) • !![ω - 1, -ω, 1; ω, 1, ω - 1; -1, ω - 1, ω]` has order 5,
* Five explicit commutation identities (`g₂ * R₅ = R₅⁴ * g₂` and `g₃ * R₅^j ∈ C₅ * A₄` for
  `j = 1, 2, 3, 4`) show that the subgroup `I = ⟨g₂, g₃, R₅⟩` equals the 60-element product
  `C₅ * A₄`,
* The left action of `I` on the 5 left cosets `I / A₄ ≃ Fin 5` induces a group isomorphism
  `I ≃* alternatingGroup (Fin 5)`,
* Lifting `QuadraticAlgebra ℚ 1 1 →+* ℝ` via `ω ↦ Real.goldenRatio` (injective by
  `Real.goldenRatio_irrational`) yields an injective orthogonal representation into
  `Matrix.SpecialLinearGroup (Fin 3) ℝ`.

Because `det (c • 1) = c ^ 3` and `c ^ 3 = 1 ↔ c = 1` in `ℝ`, every nontrivial element maps to a
non-scalar matrix (`icosahedralRep_not_scalar`, `icosahedralRepSL2_not_scalar`). Moreover, every
involution in `A₅` is conjugate to `g₂`, so its image has trace `-1`
(`trace_icosahedralRep_of_involution`, `trace_icosahedralRepSL2_involutionT0`).

## Main definitions

* `Cslib.icosahedralRep`: faithful 3D orthogonal representation
  `alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ`.
* `Cslib.GF4.icosahedralRepSL2`: faithful 3D orthogonal representation
  `GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ`.

## Main results

* `Cslib.icosahedralRep_injective`: `icosahedralRep` is injective.
* `Cslib.icosahedralRep_orthogonal`: every matrix in the image of `icosahedralRep` is orthogonal.
* `Cslib.icosahedralRep_not_scalar`: every nontrivial element of `A₅` maps to a non-scalar matrix.
* `Cslib.trace_icosahedralRep_of_involution`: every involution in `A₅` has image trace `-1`.
* `Cslib.GF4.icosahedralRepSL2_injective`: `icosahedralRepSL2` is injective.
* `Cslib.GF4.icosahedralRepSL2_orthogonal`: every matrix in the image of `icosahedralRepSL2` is
  orthogonal.
* `Cslib.GF4.icosahedralRepSL2_not_scalar`: every nontrivial element of `SL₂(𝔽₄)` maps to a
  non-scalar matrix.
* `Cslib.GF4.trace_icosahedralRepSL2_involutionT0`: `(icosahedralRepSL2 involutionT0).1.trace = -1`.
-/

public section

namespace Cslib

open Equiv Equiv.Perm Matrix Finset
open scoped QuadraticAlgebra

/-! ### Algebraic icosahedral group over `ℚ(φ)` -/

/-- `ℚ(φ)` represented as `QuadraticAlgebra ℚ 1 1` (`ω² = 1 + ω`). -/
abbrev QPhi : Type := QuadraticAlgebra ℚ 1 1

private abbrev SL3QPhi : Type := Matrix.SpecialLinearGroup (Fin 3) QPhi

/-- Embed `ℚ(φ) →+* ℝ` by sending `ω ↦ Real.goldenRatio`. -/
noncomputable def liftQPhiToReal : QPhi →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℚ) (a := (1 : ℚ)) (b := (1 : ℚ)) (A := ℝ)
    ⟨Real.goldenRatio, by
      have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
        simpa only [sq] using Real.goldenRatio_sq
      simp only [one_smul, hsq, add_comm]⟩).toRingHom

private theorem liftQPhiToReal_apply (z : QPhi) :
    liftQPhiToReal z = (z.re : ℝ) + (z.im : ℝ) * Real.goldenRatio := by
  change z.re • (1 : ℝ) + z.im • Real.goldenRatio = _
  simp only [Rat.smul_def, mul_one]

/-- `liftQPhiToReal` is injective (since `Real.goldenRatio` is irrational). -/
theorem liftQPhiToReal_injective : Function.Injective liftQPhiToReal := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [liftQPhiToReal_apply] at hz
  by_cases him : z.im = 0
  · simp only [him, Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hz
    exact QuadraticAlgebra.ext hz him
  · refine absurd ⟨-z.re / z.im, ?_⟩ Real.goldenRatio_irrational
    push_cast
    rw [div_eq_iff (Rat.cast_ne_zero.mpr him)]
    linarith

/-- The order-2 diagonal generator `diag(1, -1, -1)`. -/
private def g2Mat : Matrix (Fin 3) (Fin 3) QPhi :=
  !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-- The order-3 cyclic permutation generator. -/
private def g3Mat : Matrix (Fin 3) (Fin 3) QPhi :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The order-5 icosahedral rotation generator
`(1/2) • !![ω - 1, -ω, 1; ω, 1, ω - 1; -1, ω - 1, ω]`. -/
private def r5Mat : Matrix (Fin 3) (Fin 3) QPhi :=
  !![⟨-1 / 2, 1 / 2⟩, ⟨0, -1 / 2⟩, ⟨1 / 2, 0⟩;
     ⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩;
     ⟨-1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩, ⟨0, 1 / 2⟩]

/-- Explicit form of `r5Mat ^ 2`. -/
private def r5SqMat : Matrix (Fin 3) (Fin 3) QPhi :=
  !![⟨0, -1 / 2⟩, ⟨-1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩;
     ⟨1 / 2, 0⟩, ⟨1 / 2, -1 / 2⟩, ⟨0, 1 / 2⟩;
     ⟨1 / 2, -1 / 2⟩, ⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩]

/-- The four signed diagonal matrices of the Klein four-subgroup `V₄ ≤ A₄`. -/
private def vMat : Fin 4 → Matrix (Fin 3) (Fin 3) QPhi
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => g2Mat
  | ⟨2, _⟩ => !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  | ⟨3, _⟩ => !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

private theorem det_g2Mat : g2Mat.det = 1 := by
  rw [Matrix.det_fin_three]
  apply QuadraticAlgebra.ext <;> simp [g2Mat]

private theorem det_g3Mat : g3Mat.det = 1 := by
  rw [Matrix.det_fin_three]
  apply QuadraticAlgebra.ext <;> simp [g3Mat]

private theorem det_r5Mat : r5Mat.det = 1 := by
  rw [Matrix.det_fin_three]
  apply QuadraticAlgebra.ext <;> (simp [r5Mat]; norm_num)

private theorem g2Mat_orth : g2Matᵀ * g2Mat = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> simp [g2Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem g3Mat_orth : g3Matᵀ * g3Mat = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> simp [g3Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem r5Mat_orth : r5Matᵀ * r5Mat = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> (simp [r5Mat, Matrix.mul_apply, Fin.sum_univ_three]; norm_num))

private theorem det_vMat (i : Fin 4) : (vMat i).det = 1 := by
  fin_cases i <;>
    (rw [Matrix.det_fin_three]; apply QuadraticAlgebra.ext <;> simp [vMat, g2Mat])

private def g2SL : SL3QPhi := ⟨g2Mat, det_g2Mat⟩
private def g3SL : SL3QPhi := ⟨g3Mat, det_g3Mat⟩
private def r5SL : SL3QPhi := ⟨r5Mat, det_r5Mat⟩
private def vSL (i : Fin 4) : SL3QPhi := ⟨vMat i, det_vMat i⟩

private theorem g3Mat_sq_eq_transpose : g3Mat * g3Mat = g3Matᵀ := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> simp [g3Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem g3SL_cube : g3SL ^ 3 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, pow_succ, sq]
  change (g3Mat * g3Mat) * g3Mat = 1
  rw [g3Mat_sq_eq_transpose, g3Mat_orth]

private theorem r5Mat_mul_self : r5Mat * r5Mat = r5SqMat := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp [r5Mat, r5SqMat, Matrix.mul_apply, Fin.sum_univ_three]; norm_num))

private theorem r5SqMat_mul_r5Mat : r5SqMat * r5Mat = r5SqMatᵀ := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp [r5Mat, r5SqMat, Matrix.mul_apply, Fin.sum_univ_three]; norm_num))

private theorem r5SqMat_orth : r5SqMatᵀ * r5SqMat = 1 := by
  rw [← r5Mat_mul_self, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc r5Matᵀ r5Mat,
    r5Mat_orth, Matrix.one_mul, r5Mat_orth]

private theorem r5SL_pow_five : r5SL ^ 5 = 1 := by
  apply Subtype.ext
  have h5 : r5Mat ^ 5 = (r5Mat * r5Mat * r5Mat) * (r5Mat * r5Mat) := by
    simp [pow_succ, Matrix.mul_assoc]
  change r5Mat ^ 5 = 1
  rw [h5, r5Mat_mul_self, r5SqMat_mul_r5Mat, r5SqMat_orth]

private theorem r5SL_pow_val (k : Fin 5) :
    (r5SL ^ k.val).val = ![1, r5Mat, r5SqMat, r5SqMatᵀ, r5Matᵀ] k := by
  match k with
  | 0 => rfl
  | 1 =>
    rw [Fin.val_one, pow_one]
    rfl
  | 2 =>
    rw [Fin.val_two, Matrix.SpecialLinearGroup.coe_pow, sq]
    exact r5Mat_mul_self
  | 3 =>
    rw [show (3 : Fin 5).val = 3 from rfl, Matrix.SpecialLinearGroup.coe_pow, pow_succ, sq]
    change r5Mat * r5Mat * r5Mat = r5SqMatᵀ
    rw [r5Mat_mul_self, r5SqMat_mul_r5Mat]
  | 4 =>
    have h5 : r5Mat * (r5SL ^ 4).val = 1 := by
      have h := congrArg Subtype.val r5SL_pow_five
      rw [show r5SL ^ 5 = r5SL * r5SL ^ 4 from pow_succ' r5SL 4,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h
      exact h
    change (r5SL ^ 4).val = r5Matᵀ
    rw [← Matrix.one_mul (r5SL ^ 4).val, ← r5Mat_orth, Matrix.mul_assoc, h5, Matrix.mul_one]

private theorem g3SL_pow_val (c : Fin 3) :
    (g3SL ^ c.val).val = ![1, g3Mat, !![0, 1, 0; 0, 0, 1; 1, 0, 0]] c := by
  match c with
  | 0 => rfl
  | 1 =>
    rw [Fin.val_one, pow_one]
    rfl
  | 2 =>
    rw [Fin.val_two, Matrix.SpecialLinearGroup.coe_pow, sq,
      show g3SL.val = g3Mat from rfl, g3Mat_sq_eq_transpose]
    exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-! ### The 12-element tetrahedral subgroup `A₄ = ⟨g₂, g₃⟩ ≤ SL₃(ℚ(φ))` -/

private theorem vSL_eq_zero : vSL 0 = 1 := rfl
private theorem vSL_eq_one : vSL 1 = g2SL := rfl

private theorem vSL_mul (i j : Fin 4) :
    vSL i * vSL j = vSL ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow (n := 2) i.isLt j.isLt⟩ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  refine Matrix.ext fun r s => ?_
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    (apply QuadraticAlgebra.ext <;>
      simp [vSL, vMat, g2Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem g3SL_mul_vSL (i : Fin 4) : g3SL * vSL i = vSL (![0, 2, 3, 1] i) * g3SL := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  refine Matrix.ext fun r s => ?_
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    (apply QuadraticAlgebra.ext <;>
      simp [g3SL, vSL, vMat, g2Mat, g3Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem vSL_eq_two : vSL 2 = g3SL * g2SL * g3SL ^ 2 := by
  have h1 : vSL 2 * g3SL = g3SL * g2SL := (g3SL_mul_vSL 1).symm
  calc vSL 2 = vSL 2 * (g3SL * g3SL ^ 2) := by rw [← pow_succ', g3SL_cube, mul_one]
    _ = g3SL * g2SL * g3SL ^ 2 := by rw [← mul_assoc, h1]

private theorem vSL_eq_three : vSL 3 = g3SL ^ 2 * g2SL * g3SL := by
  have h2 : vSL 3 * g3SL = g3SL * vSL 2 := (g3SL_mul_vSL 2).symm
  calc vSL 3 = vSL 3 * g3SL * g3SL ^ 2 := by rw [mul_assoc, ← pow_succ', g3SL_cube, mul_one]
    _ = g3SL * vSL 2 * g3SL ^ 2 := by rw [h2]
    _ = g3SL ^ 2 * g2SL * g3SL := by
        rw [vSL_eq_two, mul_assoc, mul_assoc, mul_assoc, ← pow_add,
          show g3SL ^ (2 + 2) = g3SL from by rw [pow_succ, g3SL_cube, one_mul]]
        simp only [← mul_assoc, sq]

private theorem g3SL_pow_mul_vSL (n : ℕ) (i : Fin 4) :
    ∃ k : Fin 4, g3SL ^ n * vSL i = vSL k * g3SL ^ n := by
  induction n generalizing i with
  | zero => exact ⟨i, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (![0, 2, 3, 1] i)
    exact ⟨k, by rw [pow_succ, mul_assoc, g3SL_mul_vSL, ← mul_assoc, hk, mul_assoc, ← pow_succ]⟩

private theorem g3SL_pow_mod (n : ℕ) : g3SL ^ n = g3SL ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, g3SL_cube, one_pow, one_mul]

private theorem r5SL_pow_mod (n : ℕ) : r5SL ^ n = r5SL ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, r5SL_pow_five, one_pow, one_mul]

/-- The 12-element tetrahedral subgroup `A₄` inside `SL₃(ℚ(φ))`. -/
private def a4Subgroup : Subgroup SL3QPhi where
  carrier := {x | ∃ (i : Fin 4) (c : Fin 3), x = vSL i * g3SL ^ c.val}
  one_mem' := ⟨0, 0, by simp [vSL_eq_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨i₁, c₁, rfl⟩ ⟨i₂, c₂, rfl⟩
    obtain ⟨j, hj⟩ := g3SL_pow_mul_vSL c₁.val i₂
    refine ⟨⟨i₁.val ^^^ j.val, Nat.xor_lt_two_pow (n := 2) i₁.isLt j.isLt⟩,
      ⟨(c₁.val + c₂.val) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [mul_assoc, ← mul_assoc (g3SL ^ c₁.val), hj, mul_assoc, ← pow_add, g3SL_pow_mod,
      ← mul_assoc, vSL_mul]
  inv_mem' := by
    rintro _ ⟨i, c, rfl⟩
    have hv_inv : (vSL i)⁻¹ = vSL i :=
      inv_eq_of_mul_eq_one_left (by rw [vSL_mul]; fin_cases i <;> rfl)
    have hg3_inv : (g3SL ^ c.val)⁻¹ = g3SL ^ ((3 - c.val) % 3) :=
      inv_eq_of_mul_eq_one_left (by
        rw [← pow_add, g3SL_pow_mod, show ((3 - c.val) % 3 + c.val) % 3 = 0 by omega, pow_zero])
    obtain ⟨k, hk⟩ := g3SL_pow_mul_vSL ((3 - c.val) % 3) i
    exact ⟨k, ⟨(3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩, by rw [mul_inv_rev, hv_inv, hg3_inv, hk]⟩

private theorem g2SL_mem_a4 : g2SL ∈ a4Subgroup :=
  ⟨1, 0, by simp [vSL_eq_one]⟩

private theorem im_eq_zero_of_mem_a4 {a : SL3QPhi} (ha : a ∈ a4Subgroup) :
    (a.val 0 0).im = 0 := by
  obtain ⟨i, c, rfl⟩ := ha
  rw [Matrix.SpecialLinearGroup.coe_mul, g3SL_pow_val]
  fin_cases i <;> fin_cases c <;>
    simp [vSL, vMat, g2Mat, g3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem r5SL_pow_mem_a4_iff (j : Fin 5) : r5SL ^ j.val ∈ a4Subgroup ↔ j = 0 := by
  constructor
  · intro hmem
    have him := im_eq_zero_of_mem_a4 hmem
    rw [r5SL_pow_val] at him
    fin_cases j <;> simp [r5Mat, r5SqMat] at him ⊢
  · rintro rfl
    simpa only [Fin.val_zero, pow_zero] using a4Subgroup.one_mem

/-! ### Explicit commutation relations between `{g₂, g₃}` and `C₅ = ⟨R₅⟩` -/

private theorem g2SL_mul_r5SL : g2SL * r5SL = r5SL ^ 4 * g2SL := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    show (r5SL ^ 4).val = r5Matᵀ from r5SL_pow_val 4]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      simp [g2SL, r5SL, g2Mat, r5Mat, Matrix.mul_apply, Fin.sum_univ_three, neg_div])

private theorem g2SL_mul_r5SL_pow (j : Fin 5) :
    g2SL * r5SL ^ j.val = r5SL ^ ((5 - j.val) % 5) * g2SL := by
  have hstep : ∀ n : ℕ, g2SL * r5SL ^ n = r5SL ^ (4 * n) * g2SL := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, g2SL_mul_r5SL, ← mul_assoc, ← pow_add,
        show 4 * n + 4 = 4 * (n + 1) by omega]
  rw [hstep, r5SL_pow_mod, show 4 * j.val % 5 = (5 - j.val) % 5 by omega]

private theorem g3SL_mul_r5SL_pow (j : Fin 5) :
    g3SL * r5SL ^ j.val =
      r5SL ^ (![0, 4, 1, 3, 2] j : Fin 5).val *
        (vSL (![0, 0, 3, 2, 3] j) * g3SL ^ (![1, 2, 0, 2, 1] j : Fin 3).val) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, r5SL_pow_val, r5SL_pow_val, g3SL_pow_val]
  refine Matrix.ext fun r s => ?_
  fin_cases j <;> fin_cases r <;> fin_cases s <;>
    (apply QuadraticAlgebra.ext <;>
      simp [g3SL, vSL, g3Mat, r5Mat, r5SqMat, vMat, Matrix.mul_apply,
        Fin.sum_univ_three, neg_div])

/-- The 60-element icosahedral subgroup `I = ⟨g₂, g₃, R₅⟩ ≤ SL₃(ℚ(φ))`. -/
private def icoSubgroup : Subgroup SL3QPhi :=
  Subgroup.closure ({g2SL, g3SL, r5SL} : Set SL3QPhi)

private theorem g2SL_mem_ico : g2SL ∈ icoSubgroup :=
  Subgroup.subset_closure (by simp)

private theorem g3SL_mem_ico : g3SL ∈ icoSubgroup :=
  Subgroup.subset_closure (by simp)

private theorem r5SL_mem_ico : r5SL ∈ icoSubgroup :=
  Subgroup.subset_closure (by simp)

private theorem a4Subgroup_le_ico : a4Subgroup ≤ icoSubgroup := by
  rintro _ ⟨i, c, rfl⟩
  have hv : vSL i ∈ icoSubgroup := by
    fin_cases i
    · exact icoSubgroup.one_mem
    · exact g2SL_mem_ico
    · exact vSL_eq_two ▸ mul_mem (mul_mem g3SL_mem_ico g2SL_mem_ico) (pow_mem g3SL_mem_ico 2)
    · exact vSL_eq_three ▸ mul_mem (mul_mem (pow_mem g3SL_mem_ico 2) g2SL_mem_ico) g3SL_mem_ico
  exact mul_mem hv (pow_mem g3SL_mem_ico c.val)

/-- Every element of `icoSubgroup` factors as `R₅^j * a` with `j : Fin 5` and `a ∈ a4Subgroup`. -/
private theorem mem_ico_factor {x : SL3QPhi} (hx : x ∈ icoSubgroup) :
    ∃ (j : Fin 5) (a : SL3QPhi), a ∈ a4Subgroup ∧ x = r5SL ^ j.val * a := by
  let S : Set SL3QPhi :=
    {y | ∃ (j : Fin 5) (a : SL3QPhi), a ∈ a4Subgroup ∧ y = r5SL ^ j.val * a}
  have hmul_g2 : ∀ y ∈ S, g2SL * y ∈ S := by
    rintro _ ⟨j, a, ha, rfl⟩
    exact ⟨⟨(5 - j.val) % 5, Nat.mod_lt _ (by decide)⟩, g2SL * a, mul_mem g2SL_mem_a4 ha, by
      rw [← mul_assoc, g2SL_mul_r5SL_pow, mul_assoc]⟩
  have hmul_g3 : ∀ y ∈ S, g3SL * y ∈ S := by
    rintro _ ⟨j, a, ha, rfl⟩
    exact ⟨_, _, mul_mem ⟨_, _, rfl⟩ ha, by rw [← mul_assoc, g3SL_mul_r5SL_pow, mul_assoc]⟩
  have hmul_r5 : ∀ y ∈ S, r5SL * y ∈ S := by
    rintro _ ⟨j, a, ha, rfl⟩
    exact ⟨⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩, a, ha, by
      rw [← mul_assoc, ← pow_succ', r5SL_pow_mod]⟩
  refine Subgroup.closure_induction_left (p := fun z _ => z ∈ S) ⟨0, 1, a4Subgroup.one_mem, by simp⟩
    (fun g hg _ _ hy => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact hmul_g2 _ hy
      · exact hmul_g3 _ hy
      · exact hmul_r5 _ hy)
    (fun g hg _ _ hy => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · rw [(inv_eq_of_mul_eq_one_left (vSL_mul 1 1) : g2SL⁻¹ = g2SL)]
        exact hmul_g2 _ hy
      · rw [inv_eq_of_mul_eq_one_left ((pow_succ g3SL 2).symm.trans g3SL_cube), sq, mul_assoc]
        exact hmul_g3 _ (hmul_g3 _ hy)
      · rw [inv_eq_of_mul_eq_one_left ((pow_succ r5SL 4).symm.trans r5SL_pow_five)]
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
          hmul_r5 _ (hmul_r5 _ (hmul_r5 _ (hmul_r5 _ hy))))
    hx

/-- Every element of `icoSubgroup` is orthogonal (`Mᵀ * M = 1`). -/
private theorem icoSubgroup_orthogonal {x : SL3QPhi} (hx : x ∈ icoSubgroup) :
    x.valᵀ * x.val = 1 := by
  refine Subgroup.closure_induction (p := fun z _ => z.valᵀ * z.val = 1) ?_ ?_ ?_ ?_ hx
  · rintro g (rfl | rfl | rfl)
    · exact g2Mat_orth
    · exact g3Mat_orth
    · exact r5Mat_orth
  · simp
  · intro a b _ _ ha hb
    change (a.val * b.val)ᵀ * (a.val * b.val) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.valᵀ a.val, ha, Matrix.one_mul,
      hb]
  · intro a _ ha
    have hmul : a.val * (a⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel a)
    have hinv_eq : (a⁻¹).val = a.valᵀ := by
      rw [← Matrix.one_mul (a⁻¹).val, ← ha, Matrix.mul_assoc, hmul, Matrix.mul_one]
    conv_lhs => arg 1; rw [hinv_eq]
    rwa [Matrix.transpose_transpose]

/-! ### Left coset action `icoSubgroup ≃* alternatingGroup (Fin 5)` -/

private def g2Ico : icoSubgroup := ⟨g2SL, g2SL_mem_ico⟩
private def g3Ico : icoSubgroup := ⟨g3SL, g3SL_mem_ico⟩
private def r5Ico : icoSubgroup := ⟨r5SL, r5SL_mem_ico⟩

private def a4InIco : Subgroup icoSubgroup :=
  a4Subgroup.subgroupOf icoSubgroup

/-- Canonical bijection between `Fin 5` and the left cosets `icoSubgroup ⧸ a4InIco`. -/
private noncomputable def cosetEquiv : Fin 5 ≃ icoSubgroup ⧸ a4InIco :=
  Equiv.ofBijective (fun j : Fin 5 => (QuotientGroup.mk (r5Ico ^ j.val) : icoSubgroup ⧸ a4InIco))
    ⟨by
      intro j k hjk
      rw [QuotientGroup.eq] at hjk
      change ((r5Ico ^ j.val)⁻¹ * r5Ico ^ k.val).val ∈ a4Subgroup at hjk
      have hval : ((r5Ico ^ j.val)⁻¹ * r5Ico ^ k.val).val =
          r5SL ^ ((5 - j.val + k.val) % 5) := by
        change (r5SL ^ j.val)⁻¹ * r5SL ^ k.val = _
        have hj_inv : (r5SL ^ j.val)⁻¹ = r5SL ^ (5 - j.val) := by
          apply inv_eq_of_mul_eq_one_left
          rw [← pow_add, Nat.sub_add_cancel j.isLt.le, r5SL_pow_five]
        rw [hj_inv, ← pow_add, r5SL_pow_mod]
      rw [hval] at hjk
      have hzero :=
        (r5SL_pow_mem_a4_iff ⟨(5 - j.val + k.val) % 5, Nat.mod_lt _ (by decide)⟩).mp hjk
      have hmod : (5 - j.val + k.val) % 5 = 0 := congrArg Fin.val hzero
      exact Fin.ext (by have := j.isLt; have := k.isLt; omega),
    by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨j, a, ha, hx⟩ := mem_ico_factor x.property
      refine ⟨j, ?_⟩
      rw [QuotientGroup.eq]
      change ((r5Ico ^ j.val)⁻¹ * x).val ∈ a4Subgroup
      have heq : ((r5Ico ^ j.val)⁻¹ * x).val = a := by
        change (r5SL ^ j.val)⁻¹ * x.val = a
        rw [hx, inv_mul_cancel_left]
      rwa [heq]⟩

/-- Left multiplication action of `icoSubgroup` on the 5 cosets `Fin 5`. -/
private noncomputable def actIcoPerm : icoSubgroup →* Perm (Fin 5) where
  toFun g := Equiv.permCongr cosetEquiv.symm (MulAction.toPerm g)
  map_one' := by
    refine Perm.ext fun j => ?_
    simp [Equiv.permCongr_apply]
  map_mul' a b := by
    refine Perm.ext fun j => ?_
    simp [Equiv.permCongr_apply, mul_smul]

private theorem actIcoPerm_apply_eq (g : icoSubgroup) (j k : Fin 5)
    (h : ∃ a ∈ a4Subgroup, g.val * r5SL ^ j.val = r5SL ^ k.val * a) :
    actIcoPerm g j = k := by
  obtain ⟨a, ha, hga⟩ := h
  apply cosetEquiv.symm_apply_eq.mpr
  change (QuotientGroup.mk (g * r5Ico ^ j.val) : icoSubgroup ⧸ a4InIco) =
    QuotientGroup.mk (r5Ico ^ k.val)
  rw [QuotientGroup.eq]
  change (g.val * r5SL ^ j.val)⁻¹ * r5SL ^ k.val ∈ a4Subgroup
  rw [hga, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact inv_mem ha

private def p2Perm : Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
private def p3Perm : Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 4 2
private def p5Perm : Perm (Fin 5) := Equiv.addRight (1 : Fin 5)

private theorem actIcoPerm_g2 : actIcoPerm g2Ico = p2Perm := by
  refine Perm.ext fun j => ?_
  rw [actIcoPerm_apply_eq g2Ico j ⟨(5 - j.val) % 5, Nat.mod_lt _ (by decide)⟩
    ⟨g2SL, g2SL_mem_a4, g2SL_mul_r5SL_pow j⟩]
  fin_cases j <;> decide

private theorem actIcoPerm_g3 : actIcoPerm g3Ico = p3Perm := by
  refine Perm.ext fun j => ?_
  rw [actIcoPerm_apply_eq g3Ico j _ ⟨_, ⟨_, _, rfl⟩, g3SL_mul_r5SL_pow j⟩]
  fin_cases j <;> decide

private theorem actIcoPerm_r5 : actIcoPerm r5Ico = p5Perm := by
  refine Perm.ext fun j => ?_
  rw [actIcoPerm_apply_eq r5Ico j ⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
    ⟨1, a4Subgroup.one_mem, by
      change r5SL * r5SL ^ j.val = r5SL ^ ((j.val + 1) % 5) * 1
      rw [mul_one, ← pow_succ', r5SL_pow_mod]⟩]
  fin_cases j <;> decide

private theorem p2Perm_mem_alt : p2Perm ∈ alternatingGroup (Fin 5) :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 4, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩

private theorem p3Perm_mem_alt : p3Perm ∈ alternatingGroup (Fin 5) :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 4, by decide, rfl⟩ ⟨4, 2, by decide, rfl⟩

private theorem p5Perm_mem_alt : p5Perm ∈ alternatingGroup (Fin 5) := by
  rw [show p5Perm = (Equiv.swap (0 : Fin 5) 4 * Equiv.swap 0 3) *
      (Equiv.swap 0 2 * Equiv.swap 0 1) from Perm.ext fun i => by fin_cases i <;> decide]
  exact mul_mem
    (Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 4, by decide, rfl⟩ ⟨0, 3, by decide, rfl⟩)
    (Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 2, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩)

private theorem actIcoPerm_mem_alt (g : icoSubgroup) : actIcoPerm g ∈ alternatingGroup (Fin 5) :=
  Subgroup.closure_induction (p := fun x hx => actIcoPerm ⟨x, hx⟩ ∈ alternatingGroup (Fin 5))
    (by
      rintro x (rfl | rfl | rfl)
      · exact actIcoPerm_g2 ▸ p2Perm_mem_alt
      · exact actIcoPerm_g3 ▸ p3Perm_mem_alt
      · exact actIcoPerm_r5 ▸ p5Perm_mem_alt)
    (by simpa only [show (⟨1, icoSubgroup.one_mem⟩ : icoSubgroup) = 1 from rfl, map_one] using
      one_mem _)
    (fun a b ha hb hpa hpb => by
      simpa only [show (⟨a * b, mul_mem ha hb⟩ : icoSubgroup) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl,
        map_mul] using mul_mem hpa hpb)
    (fun a ha hpa => by
      simpa only [show (⟨a⁻¹, inv_mem ha⟩ : icoSubgroup) = (⟨a, ha⟩ : icoSubgroup)⁻¹ from rfl,
        map_inv] using inv_mem hpa)
    g.property

private noncomputable def actIcoAlt : icoSubgroup →* alternatingGroup (Fin 5) :=
  actIcoPerm.codRestrict (alternatingGroup (Fin 5)) actIcoPerm_mem_alt

/-- Surjective parameterization `Fin 5 × Fin 4 × Fin 3 → icoSubgroup`. -/
private def icoParam : Fin 5 × Fin 4 × Fin 3 → icoSubgroup
  | (j, i, c) =>
    ⟨r5SL ^ j.val * (vSL i * g3SL ^ c.val),
      mul_mem (pow_mem r5SL_mem_ico _) (a4Subgroup_le_ico ⟨i, c, rfl⟩)⟩

private theorem icoParam_surjective : Function.Surjective icoParam := fun x => by
  obtain ⟨j, a, ⟨i, c, rfl⟩, hx⟩ := mem_ico_factor x.property
  exact ⟨(j, i, c), Subtype.ext hx.symm⟩

private def pvPerm : Fin 4 → Perm (Fin 5)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => p2Perm
  | ⟨2, _⟩ => p3Perm * p2Perm * p3Perm ^ 2
  | ⟨3, _⟩ => p3Perm ^ 2 * p2Perm * p3Perm

private theorem actIcoPerm_icoParam (j : Fin 5) (i : Fin 4) (c : Fin 3) :
    actIcoPerm (icoParam (j, i, c)) = p5Perm ^ j.val * (pvPerm i * p3Perm ^ c.val) := by
  have hv (i : Fin 4) : actIcoPerm ⟨vSL i, a4Subgroup_le_ico ⟨i, 0, by simp⟩⟩ = pvPerm i := by
    match i with
    | 0 => exact map_one actIcoPerm
    | 1 => exact actIcoPerm_g2
    | 2 =>
      rw [show (⟨vSL 2, _⟩ : icoSubgroup) = g3Ico * g2Ico * g3Ico ^ 2 from Subtype.ext vSL_eq_two,
        map_mul, map_mul, map_pow, actIcoPerm_g3, actIcoPerm_g2]
      rfl
    | 3 =>
      rw [show (⟨vSL 3, _⟩ : icoSubgroup) = g3Ico ^ 2 * g2Ico * g3Ico from Subtype.ext vSL_eq_three,
        map_mul, map_mul, map_pow, actIcoPerm_g3, actIcoPerm_g2]
      rfl
  rw [show icoParam (j, i, c) = r5Ico ^ j.val * (⟨vSL i, a4Subgroup_le_ico ⟨i, 0, by simp⟩⟩ *
      g3Ico ^ c.val) from Subtype.ext rfl,
    map_mul, map_mul, map_pow, map_pow, actIcoPerm_r5, actIcoPerm_g3, hv i]

private theorem actIcoPerm_icoParam_injective :
    Function.Injective (fun p => actIcoPerm (icoParam p)) := by
  rintro ⟨j₁, i₁, c₁⟩ ⟨j₂, i₂, c₂⟩ h
  dsimp only at h
  rw [actIcoPerm_icoParam, actIcoPerm_icoParam] at h
  have h0 : ∀ (j : Fin 5) (i : Fin 4) (c : Fin 3),
      (p5Perm ^ j.val * (pvPerm i * p3Perm ^ c.val)) 0 = j := by decide
  have hj : j₁ = j₂ := by
    simpa only [h0] using congrFun (congrArg DFunLike.coe h) 0
  subst hj
  have ha := mul_left_cancel h
  obtain ⟨rfl, rfl⟩ := (by decide : ∀ a₁ a₂ : Fin 4, ∀ b₁ b₂ : Fin 3,
      (∀ x : Fin 5, (pvPerm a₁ * p3Perm ^ b₁.val) x = (pvPerm a₂ * p3Perm ^ b₂.val) x) →
      a₁ = a₂ ∧ b₁ = b₂) i₁ i₂ c₁ c₂ (fun x => congrFun (congrArg DFunLike.coe ha) x)
  rfl

private theorem actIcoAlt_bijective : Function.Bijective actIcoAlt := by
  have : Finite icoSubgroup := Finite.of_surjective icoParam icoParam_surjective
  let _ : Fintype icoSubgroup := Fintype.ofFinite icoSubgroup
  have hcardA5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]
    rfl
  have hcardP : Fintype.card (Fin 5 × Fin 4 × Fin 3) = 60 := by decide
  have hsurj : Function.Surjective actIcoAlt :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => actIcoPerm_icoParam_injective (congrArg Subtype.val h),
        hcardP.trans hcardA5.symm⟩).2.of_comp
  have hle : Fintype.card icoSubgroup ≤ 60 :=
    (Fintype.card_le_of_surjective icoParam icoParam_surjective).trans_eq hcardP
  have hge : 60 ≤ Fintype.card icoSubgroup :=
    hcardA5 ▸ Fintype.card_le_of_surjective actIcoAlt hsurj
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by omega⟩

/-- The group isomorphism `icoSubgroup ≃* alternatingGroup (Fin 5)`. -/
private noncomputable def icoEquivAlternatingGroup :
    icoSubgroup ≃* alternatingGroup (Fin 5) :=
  MulEquiv.ofBijective actIcoAlt actIcoAlt_bijective

/-! ### Public 3D icosahedral representations of `A₅` and `SL₂(𝔽₄)` -/

/-- **Algebraic 3D icosahedral representation `A₅ ↪ SO(3, ℚ(φ))`** over
`QPhi = QuadraticAlgebra ℚ 1 1` (with `ω² = 1 + ω`). -/
noncomputable def icosahedralRepQPhi :
    alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) QPhi :=
  icoSubgroup.subtype.comp icoEquivAlternatingGroup.symm.toMonoidHom

/-- `icosahedralRepQPhi` is injective. -/
theorem icosahedralRepQPhi_injective : Function.Injective icosahedralRepQPhi :=
  Subtype.val_injective.comp icoEquivAlternatingGroup.symm.injective

/-- Every matrix in the image of `icosahedralRepQPhi` is orthogonal (`Mᵀ * M = 1`). -/
theorem icosahedralRepQPhi_orthogonal (g : alternatingGroup (Fin 5)) :
    (icosahedralRepQPhi g).valᵀ * (icosahedralRepQPhi g).val = 1 :=
  icoSubgroup_orthogonal (icoEquivAlternatingGroup.symm g).property

/-- Canonical order-2 generator `(1 4)(2 3)` of `alternatingGroup (Fin 5)`. -/
def p2Alt : alternatingGroup (Fin 5) := ⟨p2Perm, p2Perm_mem_alt⟩

/-- Canonical order-3 generator `(1 4 2)` of `alternatingGroup (Fin 5)`. -/
def p3Alt : alternatingGroup (Fin 5) := ⟨p3Perm, p3Perm_mem_alt⟩

/-- Canonical order-5 generator `(0 1 2 3 4)` (`Equiv.addRight 1`) of `alternatingGroup (Fin 5)`. -/
def p5Alt : alternatingGroup (Fin 5) := ⟨p5Perm, p5Perm_mem_alt⟩

/-- Explicit underlying permutation of `p2Alt`. -/
theorem p2Alt_val : p2Alt.val = Equiv.swap 1 4 * Equiv.swap 2 3 := by rfl

/-- Explicit underlying permutation of `p3Alt`. -/
theorem p3Alt_val : p3Alt.val = Equiv.swap 1 4 * Equiv.swap 4 2 := by rfl

/-- Explicit underlying permutation of `p5Alt`. -/
theorem p5Alt_val : p5Alt.val = Equiv.addRight (1 : Fin 5) := by rfl

/-- Exact matrix of `icosahedralRepQPhi` on `p2Alt`. -/
theorem icosahedralRepQPhi_p2Alt :
    (icosahedralRepQPhi p2Alt).val = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  rw [show p2Alt = icoEquivAlternatingGroup g2Ico from (Subtype.ext actIcoPerm_g2).symm]
  exact congrArg (fun x : icoSubgroup => x.val.val)
    (icoEquivAlternatingGroup.symm_apply_apply g2Ico)

/-- Exact matrix of `icosahedralRepQPhi` on `p3Alt`. -/
theorem icosahedralRepQPhi_p3Alt :
    (icosahedralRepQPhi p3Alt).val = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  rw [show p3Alt = icoEquivAlternatingGroup g3Ico from (Subtype.ext actIcoPerm_g3).symm]
  exact congrArg (fun x : icoSubgroup => x.val.val)
    (icoEquivAlternatingGroup.symm_apply_apply g3Ico)

/-- Exact matrix of `icosahedralRepQPhi` on `p5Alt`. -/
theorem icosahedralRepQPhi_p5Alt :
    (icosahedralRepQPhi p5Alt).val =
      !![⟨-1 / 2, 1 / 2⟩, ⟨0, -1 / 2⟩, ⟨1 / 2, 0⟩;
         ⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩;
         ⟨-1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩, ⟨0, 1 / 2⟩] := by
  rw [show p5Alt = icoEquivAlternatingGroup r5Ico from (Subtype.ext actIcoPerm_r5).symm]
  exact congrArg (fun x : icoSubgroup => x.val.val)
    (icoEquivAlternatingGroup.symm_apply_apply r5Ico)

/-- The three generators `p2Alt`, `p3Alt`, `p5Alt` generate all of `alternatingGroup (Fin 5)`. -/
theorem closure_p2Alt_p3Alt_p5Alt :
    Subgroup.closure ({p2Alt, p3Alt, p5Alt} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  set K := Subgroup.closure ({p2Alt, p3Alt, p5Alt} : Set (alternatingGroup (Fin 5)))
  have hgen : ∀ x (hx : x ∈ icoSubgroup), icoEquivAlternatingGroup ⟨x, hx⟩ ∈ K := fun x hx =>
    Subgroup.closure_induction
      (by
        rintro y (rfl | rfl | rfl)
        · exact (Subtype.ext actIcoPerm_g2 : icoEquivAlternatingGroup g2Ico = p2Alt).symm ▸
            Subgroup.subset_closure (Or.inl rfl)
        · exact (Subtype.ext actIcoPerm_g3 : icoEquivAlternatingGroup g3Ico = p3Alt).symm ▸
            Subgroup.subset_closure (Or.inr (Or.inl rfl))
        · exact (Subtype.ext actIcoPerm_r5 : icoEquivAlternatingGroup r5Ico = p5Alt).symm ▸
            Subgroup.subset_closure (Or.inr (Or.inr rfl)))
      (by simpa only [show (⟨1, icoSubgroup.one_mem⟩ : icoSubgroup) = 1 from rfl, map_one] using
        K.one_mem)
      (fun a b ha hb iha ihb => by
        simpa only [show (⟨a * b, mul_mem ha hb⟩ : icoSubgroup) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl,
          map_mul] using K.mul_mem iha ihb)
      (fun a ha iha => by
        simpa only [show (⟨a⁻¹, inv_mem ha⟩ : icoSubgroup) = ⟨a, ha⟩⁻¹ from rfl,
          map_inv] using K.inv_mem iha) hx
  simpa only [Subtype.coe_eta, MulEquiv.apply_symm_apply] using
    hgen _ (icoEquivAlternatingGroup.symm g).property

/-- **Faithful 3D icosahedral representation `A₅ ↪ SO(3, ℝ)`** constructed algebraically over
`ℚ(φ)` and embedded into `Matrix.SpecialLinearGroup (Fin 3) ℝ`. -/
noncomputable def icosahedralRep :
    alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  (Matrix.SpecialLinearGroup.map liftQPhiToReal).comp icosahedralRepQPhi

/-- `icosahedralRep` is the entrywise `liftQPhiToReal` image of `icosahedralRepQPhi`. -/
theorem icosahedralRep_val_eq_map (g : alternatingGroup (Fin 5)) :
    (icosahedralRep g).val = (icosahedralRepQPhi g).val.map liftQPhiToReal := by rfl

/-- `icosahedralRep` is injective. -/
theorem icosahedralRep_injective : Function.Injective icosahedralRep := fun _ _ h =>
  icosahedralRepQPhi_injective (Subtype.ext (Matrix.ext fun i j =>
    liftQPhiToReal_injective (congrFun (congrFun (congrArg Subtype.val h) i) j)))

/-- Every matrix in the image of `icosahedralRep` is orthogonal (`Mᵀ * M = 1`). -/
theorem icosahedralRep_orthogonal (g : alternatingGroup (Fin 5)) :
    (icosahedralRep g).valᵀ * (icosahedralRep g).val = 1 := by
  rw [icosahedralRep_val_eq_map, ← Matrix.transpose_map, ← Matrix.map_mul,
    icosahedralRepQPhi_orthogonal, Matrix.map_one _ liftQPhiToReal.map_zero liftQPhiToReal.map_one]

/-- Every nontrivial element of `A₅` maps under `icosahedralRep` to a non-scalar matrix
(since `det (c • 1) = c ^ 3 = 1` forces `c = 1` in `ℝ`). -/
theorem icosahedralRep_not_scalar {g : alternatingGroup (Fin 5)} (hg : g ≠ 1) (c : ℝ) :
    (icosahedralRep g).val ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro h
  have hdet : (icosahedralRep g).val.det = 1 := (icosahedralRep g).property
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  have hc : c = 1 := by
    have hfac : (c - 1) * ((c + 1 / 2) ^ 2 + 3 / 4) = 0 := by nlinarith
    have hpos : (c + 1 / 2) ^ 2 + 3 / 4 ≠ 0 := by nlinarith
    linarith [(mul_eq_zero.mp hfac).resolve_right hpos]
  rw [hc, one_smul] at h
  exact hg (icosahedralRep_injective ((Subtype.ext h).trans (map_one icosahedralRep).symm))

/-- Every involution in `A₅` has trace `-1` under `icosahedralRep` (since all involutions in `A₅`
are conjugate to the diagonal rotation `g₂ = diag(1, -1, -1)`). -/
theorem trace_icosahedralRep_of_involution {g : alternatingGroup (Fin 5)}
    (hg : g ≠ 1) (hsq : g * g = 1) :
    (icosahedralRep g).val.trace = -1 := by
  obtain ⟨⟨j, i, c⟩, hp⟩ := icoParam_surjective (icoEquivAlternatingGroup.symm g)
  have hgp : actIcoAlt (icoParam (j, i, c)) = g :=
    (congrArg actIcoAlt hp).trans (icoEquivAlternatingGroup.apply_symm_apply g)
  have hval : (g : Perm (Fin 5)) = p5Perm ^ j.val * (pvPerm i * p3Perm ^ c.val) :=
    (congrArg Subtype.val hgp.symm).trans (actIcoPerm_icoParam j i c)
  have hne : ∃ x : Fin 5, (p5Perm ^ j.val * (pvPerm i * p3Perm ^ c.val)) x ≠ x := by
    by_contra hall
    push Not at hall
    exact hg (Subtype.ext (hval.trans (Perm.ext hall)))
  obtain ⟨e, k, hek⟩ := (by decide : ∀ (j : Fin 5) (i : Fin 4) (c : Fin 3),
      let p := p5Perm ^ j.val * (pvPerm i * p3Perm ^ c.val)
      (∃ x : Fin 5, p x ≠ x) → (∀ x : Fin 5, (p * p) x = x) →
      ∃ (e : Fin 5) (k : Fin 3), ∀ x : Fin 5,
        (p * (p5Perm ^ e.val * p3Perm ^ k.val)) x =
          (p5Perm ^ e.val * p3Perm ^ k.val * p2Perm) x)
    j i c hne fun x => by
      simpa only [Subgroup.coe_mul, Subgroup.coe_one, Perm.coe_one, id_eq, hval] using
        congrFun (congrArg DFunLike.coe (congrArg Subtype.val hsq)) x
  let h : alternatingGroup (Fin 5) := p5Alt ^ e.val * p3Alt ^ k.val
  have hconj : g = h * p2Alt * h⁻¹ := eq_mul_inv_of_mul_eq (Subtype.ext (Perm.ext fun x => by
    simpa only [Subgroup.coe_mul, Subgroup.coe_pow, hval, h, p2Alt, p3Alt, p5Alt] using hek x))
  rw [hconj, map_mul, map_mul, map_inv]
  have htr : ((icosahedralRep h * icosahedralRep p2Alt * (icosahedralRep h)⁻¹).val).trace =
      (icosahedralRep p2Alt).val.trace := by
    change ((icosahedralRep h).val * (icosahedralRep p2Alt).val *
      ((icosahedralRep h)⁻¹).val).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [htr, icosahedralRep_val_eq_map, icosahedralRepQPhi_p2Alt, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, map_one, map_neg]
  norm_num

namespace GF4

/-- **Faithful 3D icosahedral representation `SL₂(𝔽₄) ↪ SO(3, ℝ)`**, obtained by composing
`Cslib.icosahedralRep` with `Cslib.GF4.sl2GF4EquivAlternatingGroup`. Its Lean codomain is
`Matrix.SpecialLinearGroup (Fin 3) ℝ`, with orthogonality proved in
`Cslib.GF4.icosahedralRepSL2_orthogonal`. -/
@[expose] noncomputable def icosahedralRepSL2 :
    GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  icosahedralRep.comp sl2GF4EquivAlternatingGroup.toMonoidHom

/-- `icosahedralRepSL2` is injective. -/
theorem icosahedralRepSL2_injective : Function.Injective icosahedralRepSL2 :=
  icosahedralRep_injective.comp sl2GF4EquivAlternatingGroup.injective

/-- Every matrix in the image of `icosahedralRepSL2` is orthogonal (`Mᵀ * M = 1`). -/
theorem icosahedralRepSL2_orthogonal (g : GF4.SL2) :
    (icosahedralRepSL2 g).valᵀ * (icosahedralRepSL2 g).val = 1 :=
  icosahedralRep_orthogonal _

/-- Every nontrivial element of `SL₂(𝔽₄)` maps under `icosahedralRepSL2` to a non-scalar matrix. -/
theorem icosahedralRepSL2_not_scalar {g : GF4.SL2} (hg : g ≠ 1) (c : ℝ) :
    (icosahedralRepSL2 g).val ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  icosahedralRep_not_scalar (fun h => hg (sl2GF4EquivAlternatingGroup.injective (by
    simpa only [MulEquiv.coe_toMonoidHom, map_one] using h))) c

/-- The canonical involution `involutionT0 ∈ SL₂(𝔽₄)` has trace `-1` under `icosahedralRepSL2`. -/
theorem trace_icosahedralRepSL2_involutionT0 :
    (icosahedralRepSL2 involutionT0).val.trace = -1 := by
  refine trace_icosahedralRep_of_involution ?_ ?_
  · intro h
    exact involutionT0_ne_one (sl2GF4EquivAlternatingGroup.injective (by
      simpa only [MulEquiv.coe_toMonoidHom, map_one] using h))
  · rw [← map_mul, involutionT0_mul_self, map_one]

end GF4

end Cslib
