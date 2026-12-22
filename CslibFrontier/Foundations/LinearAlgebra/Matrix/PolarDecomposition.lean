/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, finite-dimensional polar decomposition)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup -- shake: keep
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral

/-!
# Finite-dimensional polar decomposition

Matrices with the same column Gram matrix differ by a unitary on the left. The Gram
identity first gives an isometry on the range and the finite-dimensional extension theorem
makes it unitary on the whole space. The result gives a polar decomposition even at
singular inputs and a variational characterization of the trace norm. The trace norm, defined as
the trace of the positive modulus, is nonnegative and vanishes only at zero.

## Main results

* `Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq`: align two equal Gram factors.
* `Matrix.exists_unitary_polar`: factor a square matrix into a unitary and its positive modulus.
* `Matrix.traceNorm_eq_max_re_trace`: a unitary attains the trace norm by maximizing overlap.
* `Matrix.traceNorm_nonneg`, `Matrix.traceNorm_eq_zero_iff`: the trace norm is nonnegative and
  vanishes only at zero.
* `Cslib.ForMathlib.Matrix.l2_opNorm_le_traceNorm`: `‖A‖ ≤ A.traceNorm` for any complex matrix `A`.
* `Cslib.ForMathlib.Matrix.abs_re_trace_mul_le_l2_opNorm_mul_traceNorm`:
  `|(B * A).trace.re| ≤ ‖B‖ * A.traceNorm` for arbitrary square complex matrices `B` and `A`.
-/

public section

namespace Matrix

open scoped MatrixOrder ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- Two matrices with the same column Gram matrix differ by a unitary on the left. -/
theorem exists_unitary_mul_eq_of_conjTranspose_mul_eq [Finite n] (A B : Matrix m n ℂ)
    (h : Aᴴ * A = Bᴴ * B) : ∃ U ∈ unitaryGroup m ℂ, U * A = B := by
  classical
  let := Fintype.ofFinite n
  let f := A.toEuclideanLin
  let g := B.toEuclideanLin
  have hs : (LinearMap.adjoint f).comp f = (LinearMap.adjoint g).comp g := by
    have he (M : Matrix m n ℂ) :
        (Mᴴ * M).toEuclideanLin = (LinearMap.adjoint M.toEuclideanLin).comp M.toEuclideanLin :=
      (toLpLin_mul_same 2 Mᴴ M).trans <|
        congrArg (·.comp M.toEuclideanLin) (toEuclideanLin_conjTranspose_eq_adjoint M)
    rw [← he A, ← he B, h]
  have hn (x) : ‖f x‖ = ‖g x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg RCLike.re <|
      (LinearMap.adjoint_inner_right f x (f x)).symm.trans <|
        (congrArg (fun L : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n => inner ℂ x (L x))
          hs).trans (LinearMap.adjoint_inner_right g x (g x))
  have hk : LinearMap.ker f ≤ LinearMap.ker g := fun x hx =>
    LinearMap.mem_ker.mpr <| norm_eq_zero.mp <| by
      rw [← hn x, LinearMap.mem_ker.mp hx, norm_zero]
  let L := ((LinearMap.ker f).liftQ g hk).comp f.quotKerEquivRange.symm.toLinearMap
  have hL (x) : L ⟨f x, LinearMap.mem_range_self f x⟩ = g x := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image]
    exact Submodule.liftQ_apply _ _ x
  let V : LinearMap.range f →ₗᵢ[ℂ] EuclideanSpace ℂ m :=
    ⟨L, fun ⟨_, x, hx⟩ => by
      subst hx
      rw [hL]
      exact (hn x).symm⟩
  let U := Matrix.toEuclideanLin.symm V.extend.toLinearMap
  have hU : U.toEuclideanLin = V.extend.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨U, (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mpr fun x =>
    (congrArg norm (LinearMap.congr_fun hU x)).trans (V.extend.norm_map x),
    Matrix.toEuclideanLin.injective <| (toLpLin_mul_same 2 U A).trans <| by
      rw [hU]
      ext x : 1
      exact (V.extend_apply ⟨f x, LinearMap.mem_range_self f x⟩).trans (hL x)⟩

omit [DecidableEq m] in
/-- The trace norm is the trace of the positive modulus `√(Aᴴ A)`. -/
@[expose] noncomputable def traceNorm (A : Matrix m n ℂ) : ℝ :=
  (CFC.sqrt (Aᴴ * A)).trace.re

omit [DecidableEq m] in
/-- The trace norm of any rectangular matrix is nonnegative. -/
theorem traceNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ A.traceNorm :=
  (Complex.nonneg_iff.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).trace_nonneg).1

omit [DecidableEq m] in
/-- The zero matrix has trace norm zero. -/
@[simp] theorem traceNorm_zero : (0 : Matrix m n ℂ).traceNorm = 0 := by
  simp only [traceNorm, conjTranspose_zero, Matrix.mul_zero, CFC.sqrt_zero, trace_zero,
    Complex.zero_re]

omit [DecidableEq m] in
/-- A rectangular matrix has trace norm zero if and only if it is zero. -/
theorem traceNorm_eq_zero_iff (A : Matrix m n ℂ) : A.traceNorm = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, traceNorm_zero]⟩
  have hB : (CFC.sqrt (Aᴴ * A)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB0 : CFC.sqrt (Aᴴ * A) = 0 := by
    simpa only [Matrix.mul_one] using (hB.trace_mul_eq_zero_iff PosSemidef.one).mp <| by
      simpa only [Matrix.mul_one] using
        Complex.ext h (Complex.nonneg_iff.mp hB.trace_nonneg).2.symm
  have hAA : Aᴴ * A = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg, hB0,
      Matrix.mul_zero]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hAA, trace_zero])

/-- A square matrix is a unitary times its positive modulus. -/
theorem exists_unitary_polar (A : Matrix n n ℂ) :
    ∃ U ∈ unitaryGroup n ℂ, U * CFC.sqrt (Aᴴ * A) = A := by
  apply exists_unitary_mul_eq_of_conjTranspose_mul_eq
  have h := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  rw [h.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg]

omit [DecidableEq n] in
/-- Taking the adjoint of one factor in the real trace pairing with a Hermitian matrix
preserves the pairing. -/
theorem IsHermitian.re_trace_conjTranspose_mul {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (U : Matrix n n ℂ) : (Uᴴ * H).trace.re = (U * H).trace.re := by
  have h : ((U * H)ᴴ).trace.re = (U * H).trace.re := by
    rw [trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rwa [conjTranspose_mul, hH.eq, trace_mul_comm H] at h

private theorem re_trace_mul_le_trace_of_unitary (U H : Matrix n n ℂ)
    (hU : U ∈ unitaryGroup n ℂ) (hH : H.PosSemidef) :
    (U * H).trace.re ≤ H.trace.re := by
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  have h := (Complex.nonneg_iff.mp
    ((posSemidef_conjTranspose_mul_self (1 - U)).trace_mul_nonneg hH)).1
  simp only [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, hUU,
    Matrix.one_mul, Matrix.mul_one, trace_sub, Complex.sub_re,
    hH.isHermitian.re_trace_conjTranspose_mul U] at h
  linarith

/-- Real trace overlap with a unitary is bounded by the trace norm. -/
theorem re_trace_conjTranspose_mul_le_traceNorm (A U : Matrix n n ℂ)
    (hU : U ∈ unitaryGroup n ℂ) : (Uᴴ * A).trace.re ≤ A.traceNorm := by
  obtain ⟨V, hV, hAV⟩ := exists_unitary_polar A
  have hW : Uᴴ * V ∈ unitaryGroup n ℂ := (unitaryGroup n ℂ).mul_mem (Unitary.star_mem hU) hV
  conv_lhs => rw [← hAV, ← Matrix.mul_assoc]
  exact re_trace_mul_le_trace_of_unitary _ _ hW
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A)))

/-- The polar witness attains the trace norm as a complex trace with zero imaginary part. -/
theorem trace_conjTranspose_mul_eq_traceNorm_of_polar (A U : Matrix n n ℂ)
    (hU : U ∈ unitaryGroup n ℂ) (h : U * CFC.sqrt (Aᴴ * A) = A) :
    (Uᴴ * A).trace = (A.traceNorm : ℂ) := by
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  conv_lhs => rw [← h, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  exact Complex.ext rfl (Complex.nonneg_iff.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).trace_nonneg).2.symm

/-- The trace norm is the maximum real trace overlap with a unitary, attained by a polar
factor. -/
theorem traceNorm_eq_max_re_trace (A : Matrix n n ℂ) :
    ∃ U ∈ unitaryGroup n ℂ,
      (Uᴴ * A).trace.re = A.traceNorm ∧
      ∀ V ∈ unitaryGroup n ℂ, (Vᴴ * A).trace.re ≤ (Uᴴ * A).trace.re := by
  obtain ⟨U, hU, h⟩ := A.exists_unitary_polar
  have he : (Uᴴ * A).trace.re = A.traceNorm := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re
      (trace_conjTranspose_mul_eq_traceNorm_of_polar A U hU h)
  exact ⟨U, hU, he, fun V hV => he ▸ A.re_trace_conjTranspose_mul_le_traceNorm V hV⟩

/-- The trace norm of a positive semidefinite matrix is its real trace. -/
theorem PosSemidef.traceNorm_eq_trace_re {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  rw [traceNorm, hA.isHermitian.eq, CFC.sqrt_mul_self _ hA.nonneg]

private theorem traceNorm_adjoint_square (A : Matrix n n ℂ) :
    Aᴴ.traceNorm = A.traceNorm := by
  obtain ⟨U, hU, hA⟩ := A.exists_unitary_polar
  let H := CFC.sqrt (Aᴴ * A)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  have hroot : CFC.sqrt (A * Aᴴ) = U * H * Uᴴ := by
    apply CFC.sqrt_unique _ (hH.mul_mul_conjTranspose_same U).nonneg
    rw [← show U * H = A from hA, conjTranspose_mul, hH.isHermitian.eq]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U * H) Uᴴ U, hUU, Matrix.mul_one]
  rw [traceNorm, traceNorm, conjTranspose_conjTranspose, hroot, trace_mul_comm (U * H) Uᴴ,
    ← Matrix.mul_assoc, hUU, Matrix.one_mul]

open Classical in
private theorem sqrt_fromBlocks_diagonal {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p p ℂ) (B : Matrix q q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (fromBlocks A 0 0 B) = fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B) := by
  classical
  apply CFC.sqrt_unique _
    (fromBlocks_posSemidef_diagonal _ _ ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)))
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))).nonneg
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    add_zero, CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]

/-- The trace norm of a rectangular matrix is unchanged by taking the conjugate transpose. -/
theorem traceNorm_conjTranspose (A : Matrix m n ℂ) : Aᴴ.traceNorm = A.traceNorm := by
  let B : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks 0 A 0 0
  have h := traceNorm_adjoint_square B
  rw [traceNorm, traceNorm, conjTranspose_conjTranspose] at h
  have hleft : B * Bᴴ = fromBlocks (A * Aᴴ) 0 0 0 := by
    simp only [B, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
      Matrix.zero_mul, Matrix.mul_zero, zero_add]
  have hright : Bᴴ * B = fromBlocks 0 0 0 (Aᴴ * A) := by
    simp only [B, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [hleft, hright, sqrt_fromBlocks_diagonal _ _ (posSemidef_self_mul_conjTranspose A)
    PosSemidef.zero, sqrt_fromBlocks_diagonal _ _ PosSemidef.zero
      (posSemidef_conjTranspose_mul_self A), CFC.sqrt_zero, CFC.sqrt_zero] at h
  simpa only [traceNorm, conjTranspose_conjTranspose, Matrix.trace, Matrix.diag,
    Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    Finset.sum_const_zero, add_zero, zero_add] using h

/-- Trace is invariant under unitary conjugation. -/
theorem trace_conjStarAlgAut (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- Trace norm is invariant under unitary conjugation. -/
theorem traceNorm_conjStarAlgAut (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).traceNorm = A.traceNorm := by
  let F := Unitary.conjStarAlgAut ℂ _ U
  have hpos : (F (CFC.sqrt (Aᴴ * A))).PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).mul_mul_conjTranspose_same
      (U : Matrix n n ℂ)
  have hroot : CFC.sqrt ((F A)ᴴ * F A) = F (CFC.sqrt (Aᴴ * A)) := by
    apply CFC.sqrt_unique _ hpos.nonneg
    rw [← map_mul, ← star_eq_conjTranspose (F A), ← map_star, ← map_mul, star_eq_conjTranspose,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg]
  rw [traceNorm, traceNorm, hroot, trace_conjStarAlgAut]

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped _root_.Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The `L2Operator` norm of any complex matrix is bounded above by its trace norm. -/
theorem l2_opNorm_le_traceNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix m n ℂ) : ‖A‖ ≤ A.traceNorm := by
  let P := CFC.sqrt (Aᴴ * A)
  have hP : P.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hPP : P * P = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have hPtr : P.trace.re = ∑ i : n, hP.isHermitian.eigenvalues i := by
    have hcfc := hP.isHermitian.re_trace_cfc id
    rwa [cfc_id ℝ P hP.isHermitian.isSelfAdjoint, RCLike.re_to_complex] at hcfc
  have hPn : ‖P‖ ≤ A.traceNorm := by
    refine (IsHermitian.opNorm_toEuclideanCLM_le_iff hP.isHermitian A.traceNorm_nonneg).mpr fun i =>
      ?_
    rw [abs_of_nonneg (hP.eigenvalues_nonneg i), traceNorm, hPtr]
    exact Finset.single_le_sum (fun j _ => hP.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hsq : ‖A‖ ^ 2 ≤ A.traceNorm ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self A, ← hPP, sq]
    exact (norm_mul_le P P).trans (mul_le_mul hPn hPn (norm_nonneg P) A.traceNorm_nonneg)
  exact (sq_le_sq₀ (norm_nonneg A) A.traceNorm_nonneg).mp hsq

/-- Dual pairing bound `|(B * A).trace.re| ≤ ‖B‖ * A.traceNorm` for arbitrary square complex
matrices `B` and `A`. -/
theorem abs_re_trace_mul_le_l2_opNorm_mul_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (B A : _root_.Matrix n n ℂ) : |(B * A).trace.re| ≤ ‖B‖ * A.traceNorm := by
  obtain ⟨U, hU, hA⟩ := A.exists_unitary_polar
  set H := CFC.sqrt (Aᴴ * A)
  have hH : H.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  set C := B * U
  set Cre : _root_.Matrix n n ℂ := (2 : ℝ)⁻¹ • (C + Cᴴ)
  have hCre_h : Cre.IsHermitian := by
    rw [_root_.Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm]
  have hCn : ‖C‖ ≤ ‖B‖ :=
    (norm_mul_le B U).trans <|
      (mul_le_mul_of_nonneg_left (l2_opNorm_le_one_of_mem_unitaryGroup hU)
        (norm_nonneg B)).trans_eq (mul_one _)
  have hCre_n : ‖Cre‖ ≤ ‖B‖ := by
    rw [show Cre = (2 : ℝ)⁻¹ • (C + Cᴴ) from rfl, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hadd := (norm_add_le C Cᴴ).trans_eq (by rw [l2_opNorm_conjTranspose])
    linarith
  have htr : (B * A).trace.re = (Cre * H).trace.re := by
    conv_lhs => rw [← hA, ← _root_.Matrix.mul_assoc]
    simp only [Cre, _root_.Matrix.smul_mul, _root_.Matrix.add_mul, trace_smul, trace_add,
      Complex.smul_re, smul_eq_mul, Complex.add_re, hH.isHermitian.re_trace_conjTranspose_mul C]
    linarith
  have hlo : (-‖B‖) • (1 : _root_.Matrix n n ℂ) ≤ Cre :=
    hCre_h.smul_one_le_iff_le_eigenvalues.mpr fun i =>
      (abs_le.mp ((IsHermitian.abs_eigenvalues_le_opNorm hCre_h i).trans hCre_n)).1
  have hhi : Cre ≤ ‖B‖ • (1 : _root_.Matrix n n ℂ) :=
    hCre_h.le_smul_one_iff_eigenvalues_le.mpr fun i =>
      (abs_le.mp ((IsHermitian.abs_eigenvalues_le_opNorm hCre_h i).trans hCre_n)).2
  have h1 : 0 ≤ ((‖B‖ • (1 : _root_.Matrix n n ℂ) - Cre) * H).trace.re :=
    (_root_.Matrix.le_iff.mp hhi).re_trace_mul_nonneg hH
  have h2 : 0 ≤ ((Cre - (-‖B‖) • (1 : _root_.Matrix n n ℂ)) * H).trace.re :=
    (_root_.Matrix.le_iff.mp hlo).re_trace_mul_nonneg hH
  simp only [_root_.Matrix.sub_mul, _root_.Matrix.smul_mul, _root_.Matrix.one_mul, trace_sub,
    trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, neg_mul, sub_neg_eq_add] at h1 h2
  rw [htr, traceNorm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Cslib.ForMathlib.Matrix
