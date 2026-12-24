/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.MMWU
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.MatrixSign
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Gaussian-Dyadic Fixed-Point Matrix Arithmetic

This module defines computable fixed-point arithmetic on `p`-bit Gaussian-dyadic complex matrices
`Matrix m n GaussianInt` representing `((2 : ℝ) ^ p)⁻¹ • A.map GaussianInt.toComplex`, together
with `L2Operator`-norm rounding-error and Hermiticity-preservation bounds. It supplies the finite-
precision linear-algebra primitives (`fpMatDiv`, `fpTraceNormalize`, `fpExpTrunc`,
`fpNewtonSchulzStep`, `fpNewtonSchulzSign`) consumed by the computable `QIP(3)` MMWU SDP gap
solver in `CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU`.

## Design

* **Symmetric truncation toward zero (`Int.tdiv`):** dividing real and imaginary integer parts by a
  positive integer `d` via `gTdiv z d = ⟨z.re.tdiv d, z.im.tdiv d⟩` is odd
  (`(-a).tdiv d = -(a.tdiv d)`), so `fpMatDiv d` commutes with `Matrix.conjTranspose` and preserves
  `Matrix.IsHermitian` exactly.
* **Exact Hermiticity across polynomial iterations:** the truncated Taylor matrix exponential
  `fpExpTrunc` symmetrizes each recurrence step as `(H * T_k + T_k * H) / (2 * (k + 1) * 2^p)`,
  and `fpNewtonSchulzStep` rounds `(3 * 2^(2*p) • Z - Z * Z * Z) / 2^(2*p + 1)` in a single
  Hermitian-preserving step.
* **No bit-width blowup:** every rounded operation returns a `Matrix ... GaussianInt` at the same
  scale `2 ^ (-p)`, and `l2_opNorm_fpExpTrunc_state_le` bounds every intermediate Taylor term and
  partial sum by `(1 + k * δ) * Real.exp r`.

## Main definitions

* `Cslib.Matrix.GaussianDyadic.fpMatDecode`: decoding of `Matrix m n GaussianInt` at scale
  `2 ^ (-p)`.
* `Cslib.Matrix.GaussianDyadic.gTdiv`, `Cslib.Matrix.GaussianDyadic.fpMatDiv`: symmetric
  truncation-toward-zero division on `GaussianInt` and matrices.
* `Cslib.Matrix.GaussianDyadic.fpRoundMatrix`: entrywise `2 ^ (-p)`-rounding of a complex matrix.
* `Cslib.Matrix.GaussianDyadic.fpTraceNormalize`: computable `p`-bit trace normalization.
* `Cslib.Matrix.GaussianDyadic.FpExpState`, `Cslib.Matrix.GaussianDyadic.fpExpTruncInit`,
  `Cslib.Matrix.GaussianDyadic.fpExpTruncStep`, `Cslib.Matrix.GaussianDyadic.fpExpTrunc`:
  computable Hermitian-preserving truncated Taylor matrix exponential.
* `Cslib.Matrix.GaussianDyadic.fpNewtonSchulzStep`,
  `Cslib.Matrix.GaussianDyadic.fpNewtonSchulzSign`: computable Hermitian-preserving cubic
  Newton–Schulz matrix-sign iteration.

## Main results

* `Cslib.Matrix.GaussianDyadic.fpExpTruncStep_idx`,
  `Cslib.Matrix.GaussianDyadic.fpExpTruncStep_acc`,
  `Cslib.Matrix.GaussianDyadic.fpExpTruncStep_term_succ`: index, partial-sum, and recurrence
  unfoldings for iterated `fpExpTruncStep`.
* `Cslib.Matrix.GaussianDyadic.isHermitian_fpMatDiv`,
  `Cslib.Matrix.GaussianDyadic.isHermitian_fpTraceNormalize`,
  `Cslib.Matrix.GaussianDyadic.isHermitian_fpExpTrunc`,
  `Cslib.Matrix.GaussianDyadic.isHermitian_fpNewtonSchulzSign`: exact Hermiticity preservation.
* `Cslib.Matrix.GaussianDyadic.l2_opNorm_fpMatDiv_sub_le`,
  `Cslib.Matrix.GaussianDyadic.l2_opNorm_fpRoundMatrix_sub_le`,
  `Cslib.Matrix.GaussianDyadic.l2_opNorm_fpTraceNormalize_sub_le`,
  `Cslib.Matrix.GaussianDyadic.l2_opNorm_fpExpTrunc_sub_le`,
  `Cslib.Matrix.GaussianDyadic.l2_opNorm_fpExpTrunc_state_le`,
  `Cslib.Matrix.GaussianDyadic.l2_opNorm_fpNewtonSchulzStep_sub_le`: `L2Operator`-norm rounding
  error and intermediate-state magnitude bounds.
* `Cslib.Matrix.GaussianDyadic.l2_opNorm_partialTraceRight_le`,
  `Cslib.Matrix.GaussianDyadic.natAbs_re_le_of_l2_opNorm`,
  `Cslib.Matrix.GaussianDyadic.natAbs_im_le_of_l2_opNorm`: partial-trace norm and integer
  entry-magnitude transfer bounds.
-/

public section

open Finset Matrix Cslib.Matrix.MMWU Cslib.ForMathlib.Matrix Cslib.Quantum
open scoped Matrix.Norms.L2Operator Kronecker

namespace Cslib.Matrix.GaussianDyadic

/-! ### Decoding and Basic Matrix Norm Bridges -/

section Decode

variable {m n ι κ : Type*}

/-- Decode a `p`-bit Gaussian-dyadic matrix `A : Matrix m n GaussianInt` into `Matrix m n ℂ` at
scale `2 ^ (-p)`. -/
@[expose] noncomputable def fpMatDecode (p : ℕ) (A : Matrix m n GaussianInt) : Matrix m n ℂ :=
  ((2 : ℝ) ^ p)⁻¹ • A.map GaussianInt.toComplex

@[simp] theorem fpMatDecode_apply (p : ℕ) (A : Matrix m n GaussianInt) (i : m) (j : n) :
    fpMatDecode p A i j = ((2 : ℝ) ^ p)⁻¹ • (A i j : ℂ) := rfl

@[simp] theorem fpMatDecode_zero (p : ℕ) :
    fpMatDecode p (0 : Matrix m n GaussianInt) = 0 := by
  ext i j
  simp [fpMatDecode]

@[simp] theorem fpMatDecode_add (p : ℕ) (A B : Matrix m n GaussianInt) :
    fpMatDecode p (A + B) = fpMatDecode p A + fpMatDecode p B := by
  ext i j
  simp [fpMatDecode, GaussianInt.toComplex_add, smul_add]

@[simp] theorem fpMatDecode_sub (p : ℕ) (A B : Matrix m n GaussianInt) :
    fpMatDecode p (A - B) = fpMatDecode p A - fpMatDecode p B := by
  ext i j
  simp [fpMatDecode, GaussianInt.toComplex_sub, smul_sub]

@[simp] theorem fpMatDecode_neg (p : ℕ) (A : Matrix m n GaussianInt) :
    fpMatDecode p (-A) = -fpMatDecode p A := by
  ext i j
  simp [fpMatDecode, GaussianInt.toComplex_neg]

@[simp] theorem fpMatDecode_zsmul (p : ℕ) (k : ℤ) (A : Matrix m n GaussianInt) :
    fpMatDecode p (k • A) = (k : ℝ) • fpMatDecode p A := by
  ext i j
  simp only [fpMatDecode_apply, Matrix.smul_apply, zsmul_eq_mul, GaussianInt.toComplex_mul,
    Complex.real_smul]
  have hk : ((k : GaussianInt) : ℂ) = ((k : ℝ) : ℂ) := by
    rw [map_intCast]
    norm_cast
  rw [hk]
  ring

@[simp] theorem fpMatDecode_conjTranspose (p : ℕ) (A : Matrix m n GaussianInt) :
    fpMatDecode p Aᴴ = (fpMatDecode p A)ᴴ := by
  ext i j
  simp only [fpMatDecode_apply, conjTranspose_apply, Complex.real_smul,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  congr 1
  exact GaussianInt.toComplex_star (A j i)

/-- `fpMatDecode` preserves Hermiticity. -/
theorem isHermitian_fpMatDecode (p : ℕ) {A : Matrix ι ι GaussianInt} (hA : A.IsHermitian) :
    (fpMatDecode p A).IsHermitian := by
  rw [IsHermitian, ← fpMatDecode_conjTranspose, hA.eq]

/-- Product scaling for `fpMatDecode`:
`fpMatDecode p A * fpMatDecode p B = ((2 : ℝ) ^ p)⁻¹ • fpMatDecode p (A * B)`. -/
theorem fpMatDecode_mul [Fintype n] (p : ℕ) (A : Matrix m n GaussianInt)
    (B : Matrix n κ GaussianInt) :
    fpMatDecode p A * fpMatDecode p B = ((2 : ℝ) ^ p)⁻¹ • fpMatDecode p (A * B) := by
  rw [fpMatDecode, fpMatDecode, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Matrix.map_mul (f := GaussianInt.toComplex)]
  rw [fpMatDecode, smul_smul]

@[simp] theorem fpMatDecode_submatrix (p : ℕ) (A : Matrix m n GaussianInt)
    (f : ι → m) (g : κ → n) :
    fpMatDecode p (A.submatrix f g) = (fpMatDecode p A).submatrix f g := by
  ext i j
  rfl

@[simp] theorem fpMatDecode_partialTraceRight [Fintype κ] (p : ℕ)
    (A : Matrix (ι × κ) (ι × κ) GaussianInt) :
    fpMatDecode p (partialTraceRight A) = partialTraceRight (fpMatDecode p A) := by
  ext i j
  simp [fpMatDecode, partialTraceRight_apply, map_sum, Finset.smul_sum]

@[simp] theorem fpMatDecode_kronecker_one [DecidableEq κ] (p : ℕ)
    (A : Matrix m n GaussianInt) :
    fpMatDecode p (A ⊗ₖ (1 : Matrix κ κ GaussianInt)) =
      fpMatDecode p A ⊗ₖ (1 : Matrix κ κ ℂ) := by
  ext ⟨i, k₁⟩ ⟨j, k₂⟩
  by_cases hk : k₁ = k₂ <;> simp [fpMatDecode, Matrix.kroneckerMap_apply, hk]

/-- Decoding the scaled fixed-point identity matrix `2 ^ p • 1` yields `1`. -/
theorem fpMatDecode_scale_one [DecidableEq ι] (p : ℕ) :
    fpMatDecode p ((((2 : ℕ) ^ p : ℤ)) • (1 : Matrix ι ι GaussianInt)) =
      (1 : Matrix ι ι ℂ) := by
  ext i j
  have h2 : ((2 : ℝ) ^ p) ≠ 0 := by positivity
  by_cases hij : i = j
  · subst hij
    simp only [fpMatDecode_apply, Matrix.smul_apply, Matrix.one_apply_eq, zsmul_eq_mul, mul_one,
      Complex.real_smul]
    have hcast : (((((2 : ℕ) ^ p : ℤ) : GaussianInt) : ℂ)) = (((2 : ℝ) ^ p : ℝ) : ℂ) := by
      rw [map_intCast]
      norm_cast
    rw [hcast, ← Complex.ofReal_mul, inv_mul_cancel₀ h2, Complex.ofReal_one]
  · simp only [fpMatDecode_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero,
      GaussianInt.toComplex_zero]

/-- Real part of the trace of `fpMatDecode p A`. -/
theorem re_trace_fpMatDecode [Fintype ι] (p : ℕ) (A : Matrix ι ι GaussianInt) :
    (fpMatDecode p A).trace.re = ((2 : ℝ) ^ p)⁻¹ * (A.trace.re : ℝ) := by
  have hmap : (A.map GaussianInt.toComplex).trace = (A.trace : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
  rw [fpMatDecode, Matrix.trace_smul, hmap, Complex.real_smul, Complex.re_ofReal_mul,
    GaussianInt.intCast_re]

/-- If every entry of a square complex matrix has norm at most `b`, its `L2Operator` norm is at
most `|ι| * b`. -/
private theorem l2_opNorm_le_card_mul_of_entry_le [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {b : ℝ} (h : ∀ i j, ‖A i j‖ ≤ b) :
    ‖A‖ ≤ (Fintype.card ι : ℝ) * b := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have hA : A = 0 := Matrix.ext fun i => isEmptyElim i
    simp [hA]
  have hb : 0 ≤ b := (norm_nonneg _).trans (h i i)
  have h1 := Matrix.l2_opNorm_le_sqrt_card_mul_norm A
  have hsq : Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)) = (Fintype.card ι : ℝ) :=
    Real.sqrt_mul_self (Nat.cast_nonneg _)
  have hel : @norm (Matrix ι ι ℂ) Matrix.normedAddCommGroup.toNorm A ≤ b :=
    (open scoped Matrix.Norms.Elementwise in Matrix.norm_le_iff hb).mpr h
  rw [hsq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hel (Nat.cast_nonneg _))

private theorem norm_apply_le_two_pow_mul [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℕ} {A : Matrix m n GaussianInt} {B : ℝ} (hB : ‖fpMatDecode p A‖ ≤ B) (i : m) (j : n) :
    ‖(A i j : ℂ)‖ ≤ (2 : ℝ) ^ p * B := by
  have h1 : ‖fpMatDecode p A i j‖ ≤ B := (Matrix.norm_apply_le_l2_opNorm _ i j).trans hB
  rw [fpMatDecode_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
  exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ p)).mp h1

/-- Entrywise integer real-part magnitude bound from an `L2Operator` norm bound on `fpMatDecode`. -/
theorem natAbs_re_le_of_l2_opNorm [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℕ} {A : Matrix m n GaussianInt} {B : ℝ} (hB : ‖fpMatDecode p A‖ ≤ B) (i : m) (j : n) :
    ((A i j).re.natAbs : ℝ) ≤ (2 : ℝ) ^ p * B := by
  have hre : ((A i j).re.natAbs : ℝ) = |(A i j : ℂ).re| := by
    rw [← GaussianInt.intCast_re, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans (norm_apply_le_two_pow_mul hB i j)

/-- Entrywise integer imaginary-part magnitude bound from an `L2Operator` norm bound on
`fpMatDecode`. -/
theorem natAbs_im_le_of_l2_opNorm [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℕ} {A : Matrix m n GaussianInt} {B : ℝ} (hB : ‖fpMatDecode p A‖ ≤ B) (i : m) (j : n) :
    ((A i j).im.natAbs : ℝ) ≤ (2 : ℝ) ^ p * B := by
  have him : ((A i j).im.natAbs : ℝ) = |(A i j : ℂ).im| := by
    rw [← GaussianInt.intCast_im, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [him]
  exact (Complex.abs_im_le_norm _).trans (norm_apply_le_two_pow_mul hB i j)

/-- Right partial trace expands `L2Operator` norm by at most the traced-out dimension `|κ|`. -/
theorem l2_opNorm_partialTraceRight_le [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : Matrix (ι × κ) (ι × κ) ℂ) :
    ‖partialTraceRight E‖ ≤ (Fintype.card κ : ℝ) * ‖E‖ := by
  rw [partialTraceRight_eq_sum_submatrix]
  refine (norm_sum_le _ _).trans ?_
  have hsub (k : κ) : ‖E.submatrix (fun i => (i, k)) (fun j => (j, k))‖ ≤ ‖E‖ :=
    l2_opNorm_submatrix_le_of_injective (Prod.mk_left_injective k) (Prod.mk_left_injective k) E
  exact (Finset.sum_le_sum fun k _ => hsub k).trans_eq (by simp)

end Decode

/-! ### Symmetric Truncation Division and Complex Matrix Rounding -/

section Rounding

variable {m n ι : Type*}

/-- Componentwise truncation-toward-zero division of a Gaussian integer by an integer `d`. -/
@[expose] def gTdiv (z : GaussianInt) (d : ℤ) : GaussianInt :=
  ⟨z.re.tdiv d, z.im.tdiv d⟩

/-- Entrywise truncation-toward-zero division of a `GaussianInt` matrix by `d`. -/
@[expose] def fpMatDiv (d : ℤ) (A : Matrix m n GaussianInt) : Matrix m n GaussianInt :=
  A.map (gTdiv · d)

@[simp] theorem gTdiv_star (z : GaussianInt) (d : ℤ) :
    gTdiv (star z) d = star (gTdiv z d) := by
  apply Zsqrtd.ext
  · rfl
  · change (-z.im).tdiv d = -(z.im.tdiv d)
    exact Int.neg_tdiv z.im d

@[simp] theorem gTdiv_one (z : GaussianInt) : gTdiv z 1 = z := by
  apply Zsqrtd.ext <;> simp [gTdiv]

/-- `fpMatDiv` commutes with conjugate transposition. -/
@[simp] theorem fpMatDiv_conjTranspose (d : ℤ) (A : Matrix m n GaussianInt) :
    (fpMatDiv d A)ᴴ = fpMatDiv d Aᴴ := by
  refine Matrix.ext fun i j => ?_
  simp only [fpMatDiv, conjTranspose_apply, Matrix.map_apply, gTdiv_star]

/-- `fpMatDiv` preserves Hermiticity for every integer divisor `d`. -/
theorem isHermitian_fpMatDiv (d : ℤ) {A : Matrix ι ι GaussianInt} (hA : A.IsHermitian) :
    (fpMatDiv d A).IsHermitian := by
  rw [IsHermitian, fpMatDiv_conjTranspose, hA.eq]

/-- Truncation-toward-zero division `a.tdiv d` lies within `1` of exact division `a / d` for
every positive integer `d`. -/
private theorem abs_int_tdiv_sub_div_le_one (a : ℤ) {d : ℤ} (hd : 0 < d) :
    |((a.tdiv d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have hlo : -((d : ℝ)) ≤ (a.tmod d : ℝ) := by
    exact_mod_cast (Int.lt_tmod_of_pos a hd).le
  have hhi : (a.tmod d : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Int.tmod_lt_of_pos a hd).le
  have hrem_le : |((a.tmod d : ℤ) : ℝ)| ≤ (d : ℝ) := abs_le.mpr ⟨hlo, hhi⟩
  have hid : (a : ℝ) = (d : ℝ) * (a.tdiv d : ℝ) + (a.tmod d : ℝ) := by
    have h := Int.mul_tdiv_add_tmod a d
    exact_mod_cast h.symm
  have hdiff : ((a.tdiv d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ) = -((a.tmod d : ℝ) / (d : ℝ)) := by
    rw [hid]
    field_simp [hdR.ne']
    ring
  rw [hdiff, abs_neg, abs_div, abs_of_pos hdR, div_le_one hdR]
  exact hrem_le

/-- Rounding a fixed-point inner-product trace `Re(Tr(A * B))` by `2 ^ p` via `Int.tdiv` matches
`Re(Tr(fpMatDecode p A * fpMatDecode p B))` within `2 ^ (-p)`. -/
theorem abs_tdiv_trace_sub_le [Fintype ι] (p : ℕ) (A B : Matrix ι ι GaussianInt) :
    |(((A * B).trace.re.tdiv ((2 : ℕ) ^ p : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ p -
      (fpMatDecode p A * fpMatDecode p B).trace.re| ≤ 1 / (2 : ℝ) ^ p := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h2pZ : (0 : ℤ) < ((2 : ℕ) ^ p : ℤ) := by positivity
  have htr : (fpMatDecode p A * fpMatDecode p B).trace.re =
      (((A * B).trace.re : ℝ) / (2 : ℝ) ^ p) / (2 : ℝ) ^ p := by
    rw [fpMatDecode_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      re_trace_fpMatDecode]
    ring
  have hdiv := abs_int_tdiv_sub_div_le_one (A * B).trace.re h2pZ
  have hcast : ((((2 : ℕ) ^ p : ℤ) : ℝ)) = (2 : ℝ) ^ p := by
    push_cast
    rfl
  rw [hcast] at hdiv
  rw [htr, ← sub_div, abs_div, abs_of_pos h2p]
  exact div_le_div_of_nonneg_right hdiv h2p.le

private theorem norm_gTdiv_sub_le (z : GaussianInt) {d : ℤ} (hd : 0 < d) :
    ‖(gTdiv z d : ℂ) - ((d : ℝ)⁻¹ : ℝ) • (z : ℂ)‖ ≤ 2 := by
  have hre : ((gTdiv z d : ℂ) - ((d : ℝ)⁻¹ : ℝ) • (z : ℂ)).re =
      ((z.re.tdiv d : ℤ) : ℝ) - (z.re : ℝ) / (d : ℝ) := by
    simp only [Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, ← GaussianInt.intCast_re,
      gTdiv]
    ring
  have him : ((gTdiv z d : ℂ) - ((d : ℝ)⁻¹ : ℝ) • (z : ℂ)).im =
      ((z.im.tdiv d : ℤ) : ℝ) - (z.im : ℝ) / (d : ℝ) := by
    simp only [Complex.sub_im, Complex.real_smul, Complex.im_ofReal_mul, ← GaussianInt.intCast_im,
      gTdiv]
    ring
  have h1 := Complex.norm_le_abs_re_add_abs_im ((gTdiv z d : ℂ) - ((d : ℝ)⁻¹ : ℝ) • (z : ℂ))
  rw [hre, him] at h1
  linarith [abs_int_tdiv_sub_div_le_one z.re hd, abs_int_tdiv_sub_div_le_one z.im hd]

/-- `L2Operator`-norm rounding error of `fpMatDiv d` on a square matrix for any `0 < d`. -/
theorem l2_opNorm_fpMatDiv_sub_le [Fintype ι] [DecidableEq ι] (p : ℕ) {d : ℤ} (hd : 0 < d)
    (A : Matrix ι ι GaussianInt) :
    ‖fpMatDecode p (fpMatDiv d A) - ((d : ℝ)⁻¹ : ℝ) • fpMatDecode p A‖ ≤
      2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p := by
  have h := l2_opNorm_le_card_mul_of_entry_le
    (A := fpMatDecode p (fpMatDiv d A) - ((d : ℝ)⁻¹ : ℝ) • fpMatDecode p A)
    (b := 2 / (2 : ℝ) ^ p) fun i j => ?_
  · exact h.trans_eq (by ring)
  · have hentry : (fpMatDecode p (fpMatDiv d A) - ((d : ℝ)⁻¹ : ℝ) • fpMatDecode p A) i j =
        ((2 : ℝ) ^ p)⁻¹ • ((gTdiv (A i j) d : ℂ) - ((d : ℝ)⁻¹ : ℝ) • (A i j : ℂ)) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, fpMatDecode_apply, fpMatDiv, Matrix.map_apply,
        smul_sub, smul_comm ((2 : ℝ) ^ p)⁻¹ ((d : ℝ)⁻¹)]
    rw [hentry, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_gTdiv_sub_le (A i j) hd) (by positivity)

/-- Noncomputable entrywise `2 ^ (-p)`-rounding of an arbitrary complex matrix into `GaussianInt`,
witnessing that any finite-dimensional complex matrix admits a `p`-bit Gaussian-dyadic
approximation within `2 * |ι| / 2 ^ p` in `L2Operator` norm. -/
@[expose] noncomputable def fpRoundMatrix (p : ℕ) (A : Matrix m n ℂ) : Matrix m n GaussianInt :=
  A.map fun z => ⟨⌊z.re * (2 : ℝ) ^ p⌋, ⌊z.im * (2 : ℝ) ^ p⌋⟩

/-- `fpRoundMatrix p A` approximates `A` within `2 * |ι| / 2 ^ p` in `L2Operator` norm. -/
theorem l2_opNorm_fpRoundMatrix_sub_le [Fintype ι] [DecidableEq ι] (p : ℕ) (A : Matrix ι ι ℂ) :
    ‖fpMatDecode p (fpRoundMatrix p A) - A‖ ≤ 2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h := l2_opNorm_le_card_mul_of_entry_le (A := fpMatDecode p (fpRoundMatrix p A) - A)
    (b := 2 / (2 : ℝ) ^ p) fun i j => ?_
  · exact h.trans_eq (by ring)
  · have hfl (x : ℝ) : |((2 : ℝ) ^ p)⁻¹ * (⌊x * (2 : ℝ) ^ p⌋ : ℝ) - x| ≤ 1 / (2 : ℝ) ^ p := by
      have h1 : (⌊x * (2 : ℝ) ^ p⌋ : ℝ) ≤ x * (2 : ℝ) ^ p := Int.floor_le _
      have h2 : x * (2 : ℝ) ^ p < (⌊x * (2 : ℝ) ^ p⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have heq : ((2 : ℝ) ^ p)⁻¹ * (⌊x * (2 : ℝ) ^ p⌋ : ℝ) - x =
          ((⌊x * (2 : ℝ) ^ p⌋ : ℝ) - x * (2 : ℝ) ^ p) / (2 : ℝ) ^ p := by
        field_simp [h2p.ne']
      rw [heq, abs_div, abs_of_pos h2p]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h2p.le
    have hre : ((fpMatDecode p (fpRoundMatrix p A) - A) i j).re =
        ((2 : ℝ) ^ p)⁻¹ * (⌊(A i j).re * (2 : ℝ) ^ p⌋ : ℝ) - (A i j).re := by
      simp only [Matrix.sub_apply, Complex.sub_re, fpMatDecode_apply, fpRoundMatrix,
        Matrix.map_apply, Complex.real_smul, Complex.re_ofReal_mul, GaussianInt.re_toComplex]
    have him : ((fpMatDecode p (fpRoundMatrix p A) - A) i j).im =
        ((2 : ℝ) ^ p)⁻¹ * (⌊(A i j).im * (2 : ℝ) ^ p⌋ : ℝ) - (A i j).im := by
      simp only [Matrix.sub_apply, Complex.sub_im, fpMatDecode_apply, fpRoundMatrix,
        Matrix.map_apply, Complex.real_smul, Complex.im_ofReal_mul, GaussianInt.im_toComplex]
    have htri := Complex.norm_le_abs_re_add_abs_im ((fpMatDecode p (fpRoundMatrix p A) - A) i j)
    rw [hre, him] at htri
    have hsum : 1 / (2 : ℝ) ^ p + 1 / (2 : ℝ) ^ p = 2 / (2 : ℝ) ^ p := by ring
    linarith [hfl (A i j).re, hfl (A i j).im]

end Rounding

/-! ### Computable Trace Normalization, Truncated Exponential, and Newton–Schulz -/

section Algorithms

variable {ι : Type*}

/-- Integer scalar multiplication preserves Hermiticity. -/
theorem isHermitian_zsmul {R : Type*} [AddGroup R] [StarAddMonoid R] {A : Matrix ι ι R} (k : ℤ)
    (hA : A.IsHermitian) : (k • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_zsmul, hA.eq]

/-- Computable `p`-bit trace normalization of a `GaussianInt` matrix: returns `0` when
`W.trace.re ≤ 0`, and otherwise divides `2^p • W` entrywise by `W.trace.re` via `fpMatDiv`. -/
@[expose] def fpTraceNormalize [Fintype ι] (p : ℕ) (W : Matrix ι ι GaussianInt) :
    Matrix ι ι GaussianInt :=
  let tr := W.trace.re
  if tr ≤ 0 then 0 else fpMatDiv tr ((((2 : ℕ) ^ p : ℤ)) • W)

/-- `fpTraceNormalize` preserves Hermiticity. -/
theorem isHermitian_fpTraceNormalize [Fintype ι] (p : ℕ) {W : Matrix ι ι GaussianInt}
    (hW : W.IsHermitian) : (fpTraceNormalize p W).IsHermitian := by
  unfold fpTraceNormalize
  dsimp only
  split_ifs
  · exact Matrix.isHermitian_zero
  · exact isHermitian_fpMatDiv _ (isHermitian_zsmul _ hW)

/-- Whenever `(fpMatDecode p W).trace.re > 0`, `fpTraceNormalize p W` approximates
`traceNormalize (fpMatDecode p W)` within `2 * |ι| / 2 ^ p` in `L2Operator` norm. -/
theorem l2_opNorm_fpTraceNormalize_sub_le [Fintype ι] [DecidableEq ι] (p : ℕ)
    {W : Matrix ι ι GaussianInt} (htr : 0 < (fpMatDecode p W).trace.re) :
    ‖fpMatDecode p (fpTraceNormalize p W) - traceNormalize (fpMatDecode p W)‖ ≤
      2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have htr_pos_R : (0 : ℝ) < (W.trace.re : ℝ) := by
    rw [re_trace_fpMatDecode] at htr
    exact pos_of_mul_pos_right htr (by positivity)
  have htr_pos : (0 : ℤ) < W.trace.re := Int.cast_pos.mp htr_pos_R
  have hnotle : ¬ W.trace.re ≤ 0 := not_le.mpr htr_pos
  have heq : ((W.trace.re : ℝ)⁻¹ : ℝ) • fpMatDecode p ((((2 : ℕ) ^ p : ℤ)) • W) =
      traceNormalize (fpMatDecode p W) := by
    rw [fpMatDecode_zsmul, smul_smul, traceNormalize, re_trace_fpMatDecode]
    have hsc : (W.trace.re : ℝ)⁻¹ * ((((2 : ℕ) ^ p : ℤ) : ℝ)) =
        (((2 : ℝ) ^ p)⁻¹ * (W.trace.re : ℝ))⁻¹ := by
      push_cast
      field_simp [h2p.ne', htr_pos_R.ne']
    rw [hsc]
    ext i j
    simp [Complex.real_smul]
  rw [fpTraceNormalize]
  dsimp only
  rw [ite_eq_right hnotle, ← heq]
  exact l2_opNorm_fpMatDiv_sub_le p htr_pos ((((2 : ℕ) ^ p : ℤ)) • W)

/-- Running state of the fixed-point Taylor matrix exponential: term index `idx`, current
fixed-point term `term ≈ H ^ idx / idx!`, and partial sum `acc ≈ ∑ j < idx, H ^ j / j!`. -/
structure FpExpState (ι : Type*) where
  /-- Next term index to accumulate. -/
  idx : ℕ
  /-- Current fixed-point Taylor term at scale `2 ^ (-p)`. -/
  term : Matrix ι ι GaussianInt
  /-- Running partial sum at scale `2 ^ (-p)`. -/
  acc : Matrix ι ι GaussianInt

/-- Initial state `(0, 2 ^ p • 1, 0)` for `fpExpTrunc`. -/
@[expose] def fpExpTruncInit [DecidableEq ι] (p : ℕ) : FpExpState ι :=
  ⟨0, (((2 : ℕ) ^ p : ℤ)) • (1 : Matrix ι ι GaussianInt), 0⟩

/-- One Hermitian-preserving step of the fixed-point Taylor matrix exponential at scale
`2 ^ (-p)`. -/
@[expose] def fpExpTruncStep [Fintype ι] (p : ℕ) (H : Matrix ι ι GaussianInt)
    (st : FpExpState ι) : FpExpState ι :=
  let nextTerm := fpMatDiv (2 * ((st.idx + 1 : ℕ) : ℤ) * ((2 : ℕ) ^ p : ℤ))
    (H * st.term + st.term * H)
  ⟨st.idx + 1, nextTerm, st.acc + st.term⟩

/-- Computable `K`-term fixed-point truncated matrix exponential at scale `2 ^ (-p)`. -/
@[expose] def fpExpTrunc [Fintype ι] [DecidableEq ι] (p K : ℕ)
    (H : Matrix ι ι GaussianInt) : Matrix ι ι GaussianInt :=
  ((fpExpTruncStep p H)^[K] (fpExpTruncInit p)).acc

/-- After `k` iterations of `fpExpTruncStep`, the state index equals `k`. -/
theorem fpExpTruncStep_idx [Fintype ι] [DecidableEq ι]
    (p : ℕ) (H : Matrix ι ι GaussianInt) (k : ℕ) :
    ((fpExpTruncStep p H)^[k] (fpExpTruncInit p)).idx = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; simp [fpExpTruncStep, ih]

/-- After `k` iterations of `fpExpTruncStep`, the accumulator equals the sum of the first `k`
terms. -/
theorem fpExpTruncStep_acc [Fintype ι] [DecidableEq ι]
    (p : ℕ) (H : Matrix ι ι GaussianInt) (k : ℕ) :
    ((fpExpTruncStep p H)^[k] (fpExpTruncInit p)).acc =
      ∑ r ∈ range k, ((fpExpTruncStep p H)^[r] (fpExpTruncInit p)).term := by
  induction k with
  | zero => simp [fpExpTruncInit]
  | succ k ih => rw [Function.iterate_succ_apply', sum_range_succ, ← ih]; rfl

/-- One-step recurrence for the `term` component of iterated `fpExpTruncStep`. -/
theorem fpExpTruncStep_term_succ [Fintype ι] [DecidableEq ι]
    (p : ℕ) (H : Matrix ι ι GaussianInt) (k : ℕ) :
    ((fpExpTruncStep p H)^[k + 1] (fpExpTruncInit p)).term =
      fpMatDiv (2 * ((k + 1 : ℕ) : ℤ) * ((2 : ℕ) ^ p : ℤ))
        (H * ((fpExpTruncStep p H)^[k] (fpExpTruncInit p)).term +
          ((fpExpTruncStep p H)^[k] (fpExpTruncInit p)).term * H) := by
  rw [Function.iterate_succ_apply']
  simp [fpExpTruncStep, fpExpTruncStep_idx]

private noncomputable def expErrSum (r : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, r ^ j * ((k - j).factorial : ℝ) / (k.factorial : ℝ)

private theorem expErrSum_succ (r : ℝ) (k : ℕ) :
    expErrSum r (k + 1) = 1 + (r / ((k + 1 : ℕ) : ℝ)) * expErrSum r k := by
  rw [expErrSum, Finset.sum_range_succ', pow_zero, Nat.sub_zero, one_mul,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), add_comm, expErrSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.succ_sub_succ, pow_succ', Nat.factorial_succ, Nat.cast_mul]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk, hf]

private theorem expErrSum_le_exp {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    expErrSum r k ≤ Real.exp r := by
  refine (Finset.sum_le_sum fun j hj => ?_).trans (Real.sum_le_exp_of_nonneg hr k)
  have hjk : j ≤ k := (Finset.mem_range.mp hj).le
  have hfac : j.factorial * (k - j).factorial ≤ k.factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial hjk
    have hpos : 1 ≤ k.choose j := Nat.choose_pos hjk
    nlinarith [Nat.factorial_pos j, Nat.factorial_pos (k - j)]
  have hrat : ((k - j).factorial : ℝ) / (k.factorial : ℝ) ≤ 1 / (j.factorial : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))
      (Nat.cast_pos.mpr (Nat.factorial_pos j)), one_mul]
    exact_mod_cast (mul_comm (k - j).factorial j.factorial) ▸ hfac
  have hmul := mul_le_mul_of_nonneg_left hrat (pow_nonneg hr j)
  rwa [mul_div_assoc', mul_one_div] at hmul

private theorem fpExpTruncStep_next_err [Fintype ι] [DecidableEq ι] (p k : ℕ)
    {H T : Matrix ι ι GaussianInt} {r : ℝ}
    (hHr : ‖fpMatDecode p H‖ ≤ r) :
    let H' := fpMatDecode p H
    let d : ℤ := 2 * ((k + 1 : ℕ) : ℤ) * ((2 : ℕ) ^ p : ℤ)
    ‖fpMatDecode p (fpMatDiv d (H * T + T * H)) - (((k + 1).factorial : ℝ)⁻¹ • H' ^ (k + 1))‖ ≤
      2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p +
        (r / ((k + 1 : ℕ) : ℝ)) * ‖fpMatDecode p T - ((k.factorial : ℝ)⁻¹ • H' ^ k)‖ := by
  intro H' d
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  set E := fpMatDecode p T - ((k.factorial : ℝ)⁻¹ • H' ^ k)
  have hdec : ((d : ℝ)⁻¹ : ℝ) • fpMatDecode p (H * T + T * H) =
      ((2 * ((k + 1 : ℕ) : ℝ))⁻¹ : ℝ) • (H' * fpMatDecode p T + fpMatDecode p T * H') := by
    rw [fpMatDecode_add, fpMatDecode_mul, fpMatDecode_mul, ← smul_add, smul_smul]
    congr 1
    dsimp only [d]
    push_cast
    field_simp [h2p.ne', hk1.ne']
  have hexact : (((k + 1).factorial : ℝ)⁻¹ : ℝ) • H' ^ (k + 1) =
      ((2 * ((k + 1 : ℕ) : ℝ))⁻¹ : ℝ) •
        (H' * ((k.factorial : ℝ)⁻¹ • H' ^ k) + ((k.factorial : ℝ)⁻¹ • H' ^ k) * H') := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ, ← smul_add, smul_smul,
      ← two_smul ℝ (H' ^ (k + 1)), smul_smul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hk1.ne', hfac.ne']
  have hdiff : ((d : ℝ)⁻¹ : ℝ) • fpMatDecode p (H * T + T * H) -
      (((k + 1).factorial : ℝ)⁻¹ : ℝ) • H' ^ (k + 1) =
      ((2 * ((k + 1 : ℕ) : ℝ))⁻¹ : ℝ) • (H' * E + E * H') := by
    rw [hdec, hexact, ← smul_sub]
    congr 1
    simp only [E, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hnorm_lin : ‖((d : ℝ)⁻¹ : ℝ) • fpMatDecode p (H * T + T * H) -
      (((k + 1).factorial : ℝ)⁻¹ : ℝ) • H' ^ (k + 1)‖ ≤
      (r / ((k + 1 : ℕ) : ℝ)) * ‖E‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖H' * E + E * H'‖ ≤ 2 * (r * ‖E‖) := by
      have ha : ‖H' * E‖ ≤ r * ‖E‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hHr (norm_nonneg _))
      have hb : ‖E * H'‖ ≤ r * ‖E‖ :=
        (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hHr (norm_nonneg _)).trans_eq
          (mul_comm _ _))
      linarith [norm_add_le (H' * E) (E * H')]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp [hk1.ne']
  have hdiv := l2_opNorm_fpMatDiv_sub_le p hd (H * T + T * H)
  linarith [norm_sub_le_norm_sub_add_norm_sub (fpMatDecode p (fpMatDiv d (H * T + T * H)))
    (((d : ℝ)⁻¹ : ℝ) • fpMatDecode p (H * T + T * H)) ((((k + 1).factorial : ℝ)⁻¹) • H' ^ (k + 1))]

private theorem fpExpTruncStep_isHermitian [Fintype ι] [DecidableEq ι] (p : ℕ)
    {H : Matrix ι ι GaussianInt} (hHh : H.IsHermitian) :
    ∀ k : ℕ,
      let st := (fpExpTruncStep p H)^[k] (fpExpTruncInit p)
      st.term.IsHermitian ∧ st.acc.IsHermitian
  | 0 => ⟨isHermitian_zsmul _ isHermitian_one, Matrix.isHermitian_zero⟩
  | k + 1 => by
      obtain ⟨hth, hah⟩ := fpExpTruncStep_isHermitian p hHh k
      rw [Function.iterate_succ_apply']
      refine ⟨isHermitian_fpMatDiv _ ?_, hah.add hth⟩
      rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hHh.eq, hth.eq,
        add_comm]

private theorem fpExpTruncStep_inv [Fintype ι] [DecidableEq ι] (p : ℕ)
    {H : Matrix ι ι GaussianInt} {r : ℝ} (hHr : ‖fpMatDecode p H‖ ≤ r) :
    let H' := fpMatDecode p H
    let δ := 2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p
    ∀ k : ℕ,
      let st := (fpExpTruncStep p H)^[k] (fpExpTruncInit p)
      st.idx = k ∧
        ‖fpMatDecode p st.term - ((k.factorial : ℝ)⁻¹ • H' ^ k)‖ ≤ δ * expErrSum r k ∧
        ‖fpMatDecode p st.acc - expTrunc k H'‖ ≤ (k : ℝ) * δ * Real.exp r
  | 0 => by
      simp only [Function.iterate_zero, id_eq, fpExpTruncInit, Nat.factorial_zero, Nat.cast_one,
        inv_one, pow_zero, one_smul, fpMatDecode_scale_one, sub_self, norm_zero,
        fpMatDecode_zero, expTrunc, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
      exact ⟨trivial, by simp [expErrSum], le_rfl⟩
  | k + 1 => by
      have hr0 : 0 ≤ r := (norm_nonneg _).trans hHr
      have hδ0 : 0 ≤ 2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p := by positivity
      obtain ⟨hidx, hte, hae⟩ := fpExpTruncStep_inv p hHr k
      set st := (fpExpTruncStep p H)^[k] (fpExpTruncInit p)
      rw [Function.iterate_succ_apply']
      dsimp only [fpExpTruncStep]
      rw [hidx]
      have hnext := fpExpTruncStep_next_err p k (T := st.term) hHr
      have hnext_le : ‖fpMatDecode p (fpMatDiv (2 * ((k + 1 : ℕ) : ℤ) * ((2 : ℕ) ^ p : ℤ))
            (H * st.term + st.term * H)) -
            (((k + 1).factorial : ℝ)⁻¹ • (fpMatDecode p H) ^ (k + 1))‖ ≤
          (2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p) * expErrSum r (k + 1) := by
        have hstep_mul := mul_le_mul_of_nonneg_left hte
          (div_nonneg hr0 (Nat.cast_pos.mpr (Nat.succ_pos k)).le)
        rw [expErrSum_succ]
        linarith
      have hacc_le : ‖fpMatDecode p (st.acc + st.term) - expTrunc (k + 1) (fpMatDecode p H)‖ ≤
          ((k + 1 : ℕ) : ℝ) * (2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p) * Real.exp r := by
        rw [fpMatDecode_add, expTrunc, Finset.sum_range_succ, ← expTrunc]
        have hre : fpMatDecode p st.acc + fpMatDecode p st.term -
            (expTrunc k (fpMatDecode p H) + ((k.factorial : ℝ)⁻¹ • (fpMatDecode p H) ^ k)) =
            (fpMatDecode p st.acc - expTrunc k (fpMatDecode p H)) +
            (fpMatDecode p st.term - ((k.factorial : ℝ)⁻¹ • (fpMatDecode p H) ^ k)) := by abel
        rw [hre]
        have hexp := mul_le_mul_of_nonneg_left (expErrSum_le_exp hr0 k) hδ0
        have htri := norm_add_le (fpMatDecode p st.acc - expTrunc k (fpMatDecode p H))
          (fpMatDecode p st.term - ((k.factorial : ℝ)⁻¹ • (fpMatDecode p H) ^ k))
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact ⟨rfl, hnext_le, hacc_le⟩

/-- `fpExpTrunc p K H` is Hermitian whenever `H` is Hermitian. -/
theorem isHermitian_fpExpTrunc [Fintype ι] [DecidableEq ι] (p K : ℕ)
    {H : Matrix ι ι GaussianInt} (hH : H.IsHermitian) :
    (fpExpTrunc p K H).IsHermitian :=
  (fpExpTruncStep_isHermitian p hH K).2

/-- `L2Operator`-norm error bound for `fpExpTrunc p K H` relative to `expTrunc K (fpMatDecode p H)`
whenever `‖fpMatDecode p H‖ ≤ r`. -/
theorem l2_opNorm_fpExpTrunc_sub_le [Fintype ι] [DecidableEq ι] (p K : ℕ)
    {H : Matrix ι ι GaussianInt} {r : ℝ} (hHr : ‖fpMatDecode p H‖ ≤ r) :
    ‖fpMatDecode p (fpExpTrunc p K H) - expTrunc K (fpMatDecode p H)‖ ≤
      (K : ℝ) * (2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p) * Real.exp r :=
  (fpExpTruncStep_inv p hHr K).2.2

/-- Intermediate-state `L2Operator`-norm bounds for every step `k` of `fpExpTrunc`: both the
running Taylor term and partial sum remain bounded by `(1 + max 1 k * δ) * Real.exp r`. -/
theorem l2_opNorm_fpExpTrunc_state_le [Fintype ι] [DecidableEq ι] (p k : ℕ)
    {H : Matrix ι ι GaussianInt} {r : ℝ} (hHr : ‖fpMatDecode p H‖ ≤ r) :
    let st := (fpExpTruncStep p H)^[k] (fpExpTruncInit p)
    let δ := 2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p
    ‖fpMatDecode p st.term‖ ≤ (1 + δ) * Real.exp r ∧
      ‖fpMatDecode p st.acc‖ ≤ (1 + (k : ℝ) * δ) * Real.exp r := by
  intro st δ
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hHr
  have hδ0 : 0 ≤ δ := by positivity
  obtain ⟨_, hte, hae⟩ := fpExpTruncStep_inv p hHr k
  have hterm_exact : ‖((k.factorial : ℝ)⁻¹ : ℝ) • (fpMatDecode p H) ^ k‖ ≤ Real.exp r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans
      (Real.pow_div_factorial_le_exp r hr0 k)
    cases k with
    | zero => simpa using (IsStarProjection.one (R := Matrix ι ι ℂ)).norm_le
    | succ k => exact (norm_pow_le' _ k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hHr _)
  have hacc_exact : ‖expTrunc k (fpMatDecode p H)‖ ≤ Real.exp r := by
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ => ?_).trans
      (Real.sum_le_exp_of_nonneg hr0 k)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    cases j with
    | zero => simpa using (IsStarProjection.one (R := Matrix ι ι ℂ)).norm_le
    | succ j => exact (norm_pow_le' _ j.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hHr _)
  have h1 := norm_sub_norm_le (fpMatDecode p st.term)
    (((k.factorial : ℝ)⁻¹) • (fpMatDecode p H) ^ k)
  have h2 := norm_sub_norm_le (fpMatDecode p st.acc) (expTrunc k (fpMatDecode p H))
  have hexp := mul_le_mul_of_nonneg_left (expErrSum_le_exp hr0 k) hδ0
  exact ⟨by linarith, by linarith⟩

/-- One Hermitian-preserving fixed-point Newton–Schulz matrix-sign step at scale `2 ^ (-p)`. -/
@[expose] def fpNewtonSchulzStep [Fintype ι] (p : ℕ) (Z : Matrix ι ι GaussianInt) :
    Matrix ι ι GaussianInt :=
  fpMatDiv ((2 : ℕ) ^ (2 * p + 1) : ℤ) ((3 * ((2 : ℕ) ^ (2 * p) : ℤ)) • Z - Z * Z * Z)

/-- `m`-fold fixed-point Newton–Schulz matrix-sign iteration at scale `2 ^ (-p)`. -/
@[expose] def fpNewtonSchulzSign [Fintype ι] (p m : ℕ) (A : Matrix ι ι GaussianInt) :
    Matrix ι ι GaussianInt :=
  (fpNewtonSchulzStep p)^[m] A

/-- `fpNewtonSchulzStep` preserves Hermiticity. -/
theorem isHermitian_fpNewtonSchulzStep [Fintype ι] (p : ℕ) {Z : Matrix ι ι GaussianInt}
    (hZ : Z.IsHermitian) : (fpNewtonSchulzStep p Z).IsHermitian := by
  have hcube : (Z * Z * Z).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hZ.eq, Matrix.mul_assoc]
  exact isHermitian_fpMatDiv _ ((isHermitian_zsmul _ hZ).sub hcube)

/-- `fpNewtonSchulzSign` preserves Hermiticity. -/
theorem isHermitian_fpNewtonSchulzSign [Fintype ι] (p m : ℕ) {A : Matrix ι ι GaussianInt}
    (hA : A.IsHermitian) : (fpNewtonSchulzSign p m A).IsHermitian := by
  induction m with
  | zero => exact hA
  | succ m ih =>
      rw [fpNewtonSchulzSign, Function.iterate_succ_apply']
      exact isHermitian_fpNewtonSchulzStep p ih

/-- `L2Operator`-norm rounding error of one `fpNewtonSchulzStep p Z` relative to exact
`newtonSchulzStep (fpMatDecode p Z)`. -/
theorem l2_opNorm_fpNewtonSchulzStep_sub_le [Fintype ι] [DecidableEq ι] (p : ℕ)
    (Z : Matrix ι ι GaussianInt) :
    ‖fpMatDecode p (fpNewtonSchulzStep p Z) - newtonSchulzStep (fpMatDecode p Z)‖ ≤
      2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ p := by
  set d : ℤ := ((2 : ℕ) ^ (2 * p + 1) : ℤ)
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hmatch : ((d : ℝ)⁻¹ : ℝ) •
      fpMatDecode p ((3 * ((2 : ℕ) ^ (2 * p) : ℤ)) • Z - Z * Z * Z) =
      newtonSchulzStep (fpMatDecode p Z) := by
    set Z' := fpMatDecode p Z
    have hcube : fpMatDecode p (Z * Z * Z) = ((2 : ℝ) ^ (2 * p)) • (Z' * Z' * Z') := by
      have h1 : Z' * Z' = ((2 : ℝ) ^ p)⁻¹ • fpMatDecode p (Z * Z) := fpMatDecode_mul p Z Z
      have h2 : Z' * Z' * Z' = ((2 : ℝ) ^ p)⁻¹ • (((2 : ℝ) ^ p)⁻¹ • fpMatDecode p (Z * Z * Z)) := by
        rw [h1, Matrix.smul_mul, fpMatDecode_mul]
      rw [h2, smul_smul, smul_smul]
      have hpow : (2 : ℝ) ^ (2 * p) * ((2 : ℝ) ^ p)⁻¹ * ((2 : ℝ) ^ p)⁻¹ = 1 := by
        rw [two_mul, pow_add]
        field_simp [h2p.ne']
      rw [hpow, one_smul]
    rw [fpMatDecode_sub, fpMatDecode_zsmul, hcube, smul_sub, smul_smul, smul_smul]
    have hc1 : (d : ℝ)⁻¹ * ((3 * ((2 : ℕ) ^ (2 * p) : ℤ) : ℤ) : ℝ) = (2 : ℝ)⁻¹ * 3 := by
      dsimp only [d]
      push_cast
      rw [pow_succ]
      field_simp [h2p.ne']
    have hc2 : (d : ℝ)⁻¹ * (2 : ℝ) ^ (2 * p) = (2 : ℝ)⁻¹ := by
      dsimp only [d]
      push_cast
      rw [pow_succ]
      field_simp [h2p.ne']
    rw [hc1, hc2, newtonSchulzStep, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub,
      smul_smul, ← Matrix.mul_assoc]
  rw [fpNewtonSchulzStep, ← hmatch]
  exact l2_opNorm_fpMatDiv_sub_le p hd _

end Algorithms

end Cslib.Matrix.GaussianDyadic
