/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.IcosahedralRep
public import CslibFrontier.Foundations.GroupTheory.SL2F4
public import CslibFrontier.Foundations.GroupTheory.SL2F4Fourier
public import CslibFrontier.Foundations.RepresentationTheory.GroupL2Convolution
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import CslibFrontier.Foundations.GroupTheory.SL2F4Steinberg
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Abelian Harmonic Analysis and Gowers Quasirandomness on `SL₂(𝔽₄)`

This module instantiates the generic finite-group `UnitaryFourierSystem`, Weyl unitarization,
Peter–Weyl / Plancherel, and Gowers mixing framework from
`CslibFrontier.Foundations.RepresentationTheory.GroupL2Convolution` (and the underlying zero-`Real`
convolution/Fourier algebra from
`CslibFrontier.Foundations.RepresentationTheory.MatrixFourierConvolution`) on `SL₂(𝔽₄) ≅ A₅`,
establishing exact Peter–Weyl inversion, Plancherel / Parseval identities, the sharp minimum
nontrivial representation dimension `d_min = 3` over fields of characteristic `≠ 2`, Gowers (2008)
convolution flattening and quasirandom mixing (in both sharp centered-variance and normalized `L²`
forms), the product-free subset ceiling `#A ≤ 24`, and the Babai–Nikolov–Pyber (2008)
triple-product coverage theorem.

1. **Real Frobenius bounds and re-exported convolution/Fourier foundation:**
   Re-exports `Cslib.fourierMat`, `Cslib.groupConv`, `Cslib.frobNormSq`, `Cslib.convPow`,
   `Cslib.UnitaryFourierSystem`, and `Cslib.unitarizeMatrixRep` from `GroupL2Convolution` /
   `MatrixFourierConvolution`, and provides the real Frobenius bounds `Cslib.frobNormSq_mul_le` and
   `Cslib.trace_mul_transpose_sq_le`.
2. **Orthonormal real irreducible representations of `SL₂(𝔽₄)`:**
   `Cslib.GF4.icosahedralRepSL2` (`ρ₃`) and `Cslib.GF4.icosahedralConjRepSL2` (`ρ₃'`) are already
   orthogonal in `SO(3, ℝ)`. Because `stdPermRep4` and `symTracelessRep5` in
   `CslibFrontier.Foundations.GroupTheory.SL2F4Fourier` use pure-integer non-orthonormal bases, we
   obtain their orthogonal equivalents `Cslib.GF4.stdPermRep4OrthSL2` and
   `Cslib.GF4.symTracelessRep5OrthSL2` via Weyl unitarization (`Cslib.unitarizeMatrixRep`),
   inheriting orthogonality and pointwise character agreement directly.
3. **Canonical `UnitaryFourierSystem`, Peter–Weyl inversion, Plancherel, and Parseval on
   `SL₂(𝔽₄)`:**
   Packaging `{1, ρ₃, ρ₃', ρ₄, ρ₅}` with `Cslib.regularChar_a5` builds
   `Cslib.GF4.sl2GF4UnitaryFourierSystem` (`1² + 3² + 3² + 4² + 5² = 60`), whose generic theorems
   immediately specialize to `Cslib.GF4.peterWeyl_inversion_sl2GF4`,
   `Cslib.GF4.plancherel_inner_sl2GF4`, and `Cslib.GF4.parseval_sl2GF4`.
4. **Quasirandomness (`d_min = 3`), product-free bound (`#A ≤ 24`), and triple products:**
   * `Cslib.GF4.three_le_dim_of_nontrivial_rep_sl2GF4`: by simplicity of `A₅` and
     `Cslib.GF4.not_exists_injective_hom_sl2GF4_gl_of_char_ne_two`, every nontrivial homomorphism
     `GF4.SL2 →* Matrix (Fin d) (Fin d) K` over a field `K` with `2 ≠ 0` has `3 ≤ d`.
   * `Cslib.GF4.gowers_conv_l2_sq_le_sl2GF4`, `Cslib.GF4.gowers_mixing_centered_sq_sl2GF4`, and
     `Cslib.GF4.gowers_mixing_sl2GF4`: convolution flattening, sharp centered-variance, and
     normalized `L²` trilinear mixing bounds with constant `d_min = 3`.
   * `Cslib.GF4.card_mul_le_of_disjoint_mul_sl2GF4`: disjointness of `A * B` and `C` forces
     `3 * A.card * B.card * C.card ≤ (60 - A.card) * (60 - B.card) * (60 - C.card)`.
   * `Cslib.GF4.card_le_twentyFour_of_productFree_sl2GF4`: every product-free subset `A` of
     `SL₂(𝔽₄)` satisfies `A.card ≤ 24` (since `3 * 25³ = 46875 > 42875 = 35³`).
   * `Cslib.GF4.mul_triple_eq_univ_sl2GF4` and
     `Cslib.GF4.mul_triple_eq_univ_of_card_ge_twentyFive_sl2GF4`: Babai–Nikolov–Pyber triple-product
     coverage (`A * B * C = SL₂(𝔽₄)` whenever `(60 - #A)(60 - #B)(60 - #C) < 3 #A #B #C`, and in
     particular whenever `25 ≤ #A, #B, #C`).

## Main definitions

* `Cslib.GF4.stdPermRep4OrthSL2`: orthogonal 4D standard permutation representation of `SL₂(𝔽₄)`.
* `Cslib.GF4.symTracelessRep5OrthSL2`: orthogonal 5D traceless symmetric adjoint representation of
  `SL₂(𝔽₄)`.
* `Cslib.GF4.sl2GF4IrrepDim`, `Cslib.GF4.sl2GF4IrrepRep`,
  `Cslib.GF4.sl2GF4UnitaryFourierSystem`: canonical real orthogonal Fourier system of `SL₂(𝔽₄)`.

## Main results

* `Cslib.frobNormSq_mul_le`, `Cslib.trace_mul_transpose_sq_le`: real Frobenius Cauchy–Schwarz and
  submultiplicativity bounds.
* `Cslib.GF4.stdPermRep4OrthSL2_orthogonal`, `Cslib.GF4.trace_stdPermRep4OrthSL2`,
  `Cslib.GF4.symTracelessRep5OrthSL2_orthogonal`, `Cslib.GF4.trace_symTracelessRep5OrthSL2`:
  orthogonality and character agreement for the 4D and 5D representations.
* `Cslib.GF4.peterWeyl_inversion_sl2GF4`, `Cslib.GF4.plancherel_inner_sl2GF4`,
  `Cslib.GF4.parseval_sl2GF4`: exact non-Abelian Fourier inversion, Plancherel, and Parseval on
  `SL₂(𝔽₄)`.
* `Cslib.GF4.three_le_dim_of_nontrivial_rep_sl2GF4`: sharp minimum nontrivial representation
  dimension `3 ≤ d` over any field of characteristic `≠ 2`.
* `Cslib.GF4.gowers_conv_l2_sq_le_sl2GF4`, `Cslib.GF4.gowers_mixing_centered_sq_sl2GF4`,
  `Cslib.GF4.gowers_mixing_sl2GF4`: Gowers convolution flattening and quasirandom mixing
  inequalities on `SL₂(𝔽₄)`.
* `Cslib.GF4.card_mul_le_of_disjoint_mul_sl2GF4`,
  `Cslib.GF4.card_le_twentyFour_of_productFree_sl2GF4`: centered Gowers avoidance bound and
  `#A ≤ 24` product-free ceiling on `SL₂(𝔽₄)` (tight for the centered Gowers cubic inequality
  `3 * k ^ 3 ≤ (60 - k) ^ 3`: `3 * 24³ = 41472 ≤ 46656 = 36³` vs.
  `3 * 25³ = 46875 > 42875 = 35³`; the exact maximum product-free size in `SL₂(𝔽₄)` is not proved
  here, with a size-`12` witness in tests).
* `Cslib.GF4.mul_triple_eq_univ_sl2GF4`,
  `Cslib.GF4.mul_triple_eq_univ_of_card_ge_twentyFive_sl2GF4`: Babai–Nikolov–Pyber triple-product
  coverage on `SL₂(𝔽₄)`.
-/

public section

namespace Cslib

open Matrix Finset

/-! ### Section 1: Real Frobenius submultiplicativity and Cauchy–Schwarz -/

/-- **Frobenius submultiplicativity over `ℝ`:** `‖A * B‖_F² ≤ ‖A‖_F² * ‖B‖_F²`. -/
theorem frobNormSq_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  simpa only [frobNormSq, Real.norm_eq_abs, sq, abs_mul_abs_self] using sum_norm_mul_sq_le A B

/-- **Frobenius Cauchy–Schwarz inequality over `ℝ`:** `(A * Bᵀ).trace² ≤ ‖A‖_F² * ‖B‖_F²`. -/
theorem trace_mul_transpose_sq_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * Bᵀ).trace ^ 2 ≤ frobNormSq A * frobNormSq B := by
  simpa only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, frobNormSq, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun p : Fin d × Fin d => A p.1 p.2)
      (fun p : Fin d × Fin d => B p.1 p.2)

/-! ### Section 2: Orthonormalized 4D and 5D real irreps of `SL₂(𝔽₄)` -/

namespace GF4

/-- **Orthogonal 4D standard permutation representation of `SL₂(𝔽₄)`**, obtained by Weyl
unitarization (`Cslib.unitarizeMatrixRep`) of `stdPermRep4SL2`. -/
noncomputable def stdPermRep4OrthSL2 : GF4.SL2 →* Matrix (Fin 4) (Fin 4) ℝ :=
  unitarizeMatrixRep ((Units.coeHom (Matrix (Fin 4) (Fin 4) ℝ)).comp stdPermRep4SL2)

/-- Every matrix in the image of `stdPermRep4OrthSL2` is orthogonal (`Mᵀ * M = 1`). -/
theorem stdPermRep4OrthSL2_orthogonal (g : GF4.SL2) :
    (stdPermRep4OrthSL2 g)ᵀ * stdPermRep4OrthSL2 g = 1 :=
  unitarizeMatrixRep_unitary _ g

/-- `stdPermRep4OrthSL2` has the same character as `stdPermRep4SL2`. -/
theorem trace_stdPermRep4OrthSL2 (g : GF4.SL2) :
    (stdPermRep4OrthSL2 g).trace = (stdPermRep4SL2 g).val.trace :=
  trace_unitarizeMatrixRep _ g

/-- **Orthogonal 5D symmetric traceless adjoint representation of `SL₂(𝔽₄)`**, obtained by Weyl
unitarization (`Cslib.unitarizeMatrixRep`) of `symTracelessRep5SL2`. -/
noncomputable def symTracelessRep5OrthSL2 : GF4.SL2 →* Matrix (Fin 5) (Fin 5) ℝ :=
  unitarizeMatrixRep ((Units.coeHom (Matrix (Fin 5) (Fin 5) ℝ)).comp symTracelessRep5SL2)

/-- Every matrix in the image of `symTracelessRep5OrthSL2` is orthogonal (`Mᵀ * M = 1`). -/
theorem symTracelessRep5OrthSL2_orthogonal (g : GF4.SL2) :
    (symTracelessRep5OrthSL2 g)ᵀ * symTracelessRep5OrthSL2 g = 1 :=
  unitarizeMatrixRep_unitary _ g

/-- `symTracelessRep5OrthSL2` has the same character as `symTracelessRep5SL2`. -/
theorem trace_symTracelessRep5OrthSL2 (g : GF4.SL2) :
    (symTracelessRep5OrthSL2 g).trace = (symTracelessRep5SL2 g).val.trace :=
  trace_unitarizeMatrixRep _ g

/-! ### Section 3: Canonical `UnitaryFourierSystem`, Peter–Weyl, Plancherel, and Parseval -/

/-- Representation dimensions `{1, 3, 3, 4, 5}` of `SL₂(𝔽₄) ≅ A₅`. -/
@[expose] def sl2GF4IrrepDim : Fin 5 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 4
  | 4 => 5

/-- Complete real orthogonal irreducible representations `{1, ρ₃, ρ₃', ρ₄, ρ₅}` of `SL₂(𝔽₄)`. -/
@[expose] noncomputable def sl2GF4IrrepRep :
    ∀ i : Fin 5, GF4.SL2 →* Matrix (Fin (sl2GF4IrrepDim i)) (Fin (sl2GF4IrrepDim i)) ℝ
  | 0 => 1
  | 1 => Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2
  | 2 => Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2
  | 3 => stdPermRep4OrthSL2
  | 4 => symTracelessRep5OrthSL2

private theorem sl2GF4_regularChar_eq (g : GF4.SL2) :
    (∑ i : Fin 5, (sl2GF4IrrepDim i : ℝ) * (sl2GF4IrrepRep i g).trace) =
      if g = 1 then 60 else 0 := by
  rw [Fin.sum_univ_five]
  have htr0 : (sl2GF4IrrepRep 0 g).trace = 1 := by
    change (1 : Matrix (Fin 1) (Fin 1) ℝ).trace = 1
    simp
  have htr1 : (sl2GF4IrrepRep 1 g).trace = (icosahedralRepSL2 g).val.trace := rfl
  have htr2 : (sl2GF4IrrepRep 2 g).trace = (icosahedralConjRepSL2 g).val.trace := rfl
  have htr3 : (sl2GF4IrrepRep 3 g).trace = (stdPermRep4SL2 g).val.trace :=
    trace_stdPermRep4OrthSL2 g
  have htr4 : (sl2GF4IrrepRep 4 g).trace = (symTracelessRep5SL2 g).val.trace :=
    trace_symTracelessRep5OrthSL2 g
  rw [htr0, htr1, htr2, htr3, htr4]
  simp only [sl2GF4IrrepDim, Nat.cast_one, Nat.cast_ofNat, one_mul, icosahedralRepSL2,
    icosahedralConjRepSL2, stdPermRep4SL2, symTracelessRep5SL2, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  rw [regularChar_a5]
  simp only [map_eq_one_iff _ sl2GF4EquivAlternatingGroup.injective]

/-- Canonical real `UnitaryFourierSystem` on `SL₂(𝔽₄)` (`1² + 3² + 3² + 4² + 5² = 60`). -/
@[expose] noncomputable def sl2GF4UnitaryFourierSystem :
    UnitaryFourierSystem GF4.SL2 ℝ (Fin 5) sl2GF4IrrepDim where
  rep := sl2GF4IrrepRep
  weight := fun i => (sl2GF4IrrepDim i : ℝ)
  unitary i g := by
    match i with
    | 0 =>
      change (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1
      rw [Matrix.transpose_one, Matrix.one_mul]
    | 1 => exact icosahedralRepSL2_orthogonal g
    | 2 => exact icosahedralConjRep_orthogonal (sl2GF4EquivAlternatingGroup g)
    | 3 => exact stdPermRep4OrthSL2_orthogonal g
    | 4 => exact symTracelessRep5OrthSL2_orthogonal g
  regularChar_one := by
    have hcard : (Fintype.card GF4.SL2 : ℝ) = 60 := by
      rw [card_SL2]
      norm_num
    rw [hcard]
    simpa only [↓reduceIte] using sl2GF4_regularChar_eq 1
  regularChar_ne_one g hg := by
    simpa only [hg, ↓reduceIte] using sl2GF4_regularChar_eq g

/-- **Peter–Weyl Fourier inversion on `SL₂(𝔽₄)`:** every real function `f : GF4.SL2 → ℝ` is
reconstructed pointwise from its matrix Fourier coefficients at the five orthogonal real irreps
`{1, ρ₃, ρ₃', ρ₄, ρ₅}` (`1² + 3² + 3² + 4² + 5² = 60`). -/
theorem peterWeyl_inversion_sl2GF4 (f : GF4.SL2 → ℝ) (g : GF4.SL2) :
    60 * f g =
      (∑ x : GF4.SL2, f x) +
      3 * (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f *
        (icosahedralRepSL2 g).valᵀ).trace +
      3 * (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f *
        (icosahedralConjRepSL2 g).valᵀ).trace +
      4 * (fourierMat stdPermRep4OrthSL2 f * (stdPermRep4OrthSL2 g)ᵀ).trace +
      5 * (fourierMat symTracelessRep5OrthSL2 f * (symTracelessRep5OrthSL2 g)ᵀ).trace := by
  have h := sl2GF4UnitaryFourierSystem.peterWeyl_inversion f g
  rw [Fin.sum_univ_five] at h
  have h0 : sl2GF4UnitaryFourierSystem.weight 0 *
      (fourierMat (sl2GF4UnitaryFourierSystem.rep 0) f *
        (sl2GF4UnitaryFourierSystem.rep 0 g)ᴴ).trace = ∑ x : GF4.SL2, f x := by
    change ((1 : ℕ) : ℝ) * (fourierMat (1 : GF4.SL2 →* Matrix (Fin 1) (Fin 1) ℝ) f *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴴ).trace = _
    simp [MatrixFourier.fourierMat_one_rep]
  rw [h0] at h
  simp only [card_SL2, sl2GF4UnitaryFourierSystem, sl2GF4IrrepDim, sl2GF4IrrepRep,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  norm_num at h
  exact h

/-- **Plancherel inner-product identity on `SL₂(𝔽₄)`.** -/
theorem plancherel_inner_sl2GF4 (f h : GF4.SL2 → ℝ) :
    60 * ∑ g : GF4.SL2, f g * h g =
      (∑ x : GF4.SL2, f x) * (∑ y : GF4.SL2, h y) +
      3 * (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f *
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) h)ᵀ).trace +
      3 * (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f *
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) h)ᵀ).trace +
      4 * (fourierMat stdPermRep4OrthSL2 f * (fourierMat stdPermRep4OrthSL2 h)ᵀ).trace +
      5 * (fourierMat symTracelessRep5OrthSL2 f *
        (fourierMat symTracelessRep5OrthSL2 h)ᵀ).trace := by
  have hp := sl2GF4UnitaryFourierSystem.plancherel_convInner h f
  rw [Fin.sum_univ_five] at hp
  have h0 : sl2GF4UnitaryFourierSystem.weight 0 *
      frobInner (fourierMat (sl2GF4UnitaryFourierSystem.rep 0) h)
        (fourierMat (sl2GF4UnitaryFourierSystem.rep 0) f) =
      (∑ x : GF4.SL2, f x) * (∑ y : GF4.SL2, h y) := by
    change ((1 : ℕ) : ℝ) * frobInner (fourierMat (1 : GF4.SL2 →* Matrix (Fin 1) (Fin 1) ℝ) h)
      (fourierMat (1 : GF4.SL2 →* Matrix (Fin 1) (Fin 1) ℝ) f) = _
    simp [frobInner_eq_sum, MatrixFourier.fourierMat_one_rep, mul_comm]
  have hcomm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : frobInner B A = (A * Bᵀ).trace := by
    rw [frobInner, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
  rw [show convInner h f = ∑ g : GF4.SL2, f g * h g by simp [convInner, mul_comm], h0] at hp
  simp only [card_SL2, hcomm, sl2GF4UnitaryFourierSystem, sl2GF4IrrepDim, sl2GF4IrrepRep] at hp
  norm_num at hp
  exact hp

/-- **Parseval identity on `SL₂(𝔽₄)`.** -/
theorem parseval_sl2GF4 (f : GF4.SL2 → ℝ) :
    60 * ∑ g : GF4.SL2, f g ^ 2 =
      (∑ x : GF4.SL2, f x) ^ 2 +
      3 * frobNormSq
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f) +
      3 * frobNormSq
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f) +
      4 * frobNormSq (fourierMat stdPermRep4OrthSL2 f) +
      5 * frobNormSq (fourierMat symTracelessRep5OrthSL2 f) := by
  simpa only [sq, frobNormSq_eq_trace_mul_transpose] using plancherel_inner_sl2GF4 f f

/-! ### Section 4: Minimum nontrivial representation dimension `d_min = 3` -/

/-- **Minimum nontrivial linear representation dimension of `SL₂(𝔽₄)` over fields of characteristic
`≠ 2`:** by simplicity of `A₅ ≅ SL₂(𝔽₄)` and
`Cslib.GF4.not_exists_injective_hom_sl2GF4_gl_of_char_ne_two`, every nontrivial homomorphism
`GF4.SL2 →* Matrix (Fin d) (Fin d) K` has `3 ≤ d` (sharp over `ℝ` via `icosahedralRepSL2`). -/
theorem three_le_dim_of_nontrivial_rep_sl2GF4
    {K : Type*} [Field K] [NeZero (2 : K)] {d : ℕ}
    (ρ : GF4.SL2 →* Matrix (Fin d) (Fin d) K) (hρ : ∃ g : GF4.SL2, ρ g ≠ 1) :
    3 ≤ d := by
  by_contra hlt
  let φ : GF4.SL2 →* Matrix.GeneralLinearGroup (Fin d) K := MonoidHom.toHomUnits ρ
  let ψ : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin d) K :=
    φ.comp sl2GF4EquivAlternatingGroup.symm.toMonoidHom
  have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have hker : ψ.ker = ⊥ := (hsimp.eq_bot_or_eq_top_of_normal ψ.ker).resolve_right fun htop => by
    obtain ⟨g, hg⟩ := hρ
    have hmem : ψ (sl2GF4EquivAlternatingGroup g) = 1 :=
      MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top _)
    exact hg (by
      simpa only [ψ, φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply, MonoidHom.coe_toHomUnits, Units.val_one] using
        congrArg Units.val hmem)
  have hφ_inj : Function.Injective φ := fun a b hab => sl2GF4EquivAlternatingGroup.injective
    ((MonoidHom.ker_eq_bot_iff ψ).mp hker (by simpa only [ψ, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hab))
  exact not_exists_injective_hom_sl2GF4_gl_of_char_ne_two K d (by omega) ⟨φ, hφ_inj⟩

/-! ### Section 5: Gowers (2008) quasirandomness and Babai–Nikolov–Pyber triple products -/

private theorem sl2GF4_nontrivial_weight_ge_three (i : Fin 5) (hi : i ≠ 0) :
    (3 : ℝ) ≤ sl2GF4UnitaryFourierSystem.weight i := by
  match i with
  | 0 => exact absurd rfl hi
  | 1 | 2 | 3 | 4 => norm_num [sl2GF4UnitaryFourierSystem, sl2GF4IrrepDim]

/-- **Gowers convolution flattening on `SL₂(𝔽₄)`** (`d_min = 3`):
for every mean-zero `f : GF4.SL2 → ℝ` and every `h : GF4.SL2 → ℝ`,
`3 * ∑ x, (groupConv f h x)² ≤ 60 * (∑ x, f x²) * (∑ x, h x²)`. -/
theorem gowers_conv_l2_sq_le_sl2GF4 {f : GF4.SL2 → ℝ} (hf : ∑ g : GF4.SL2, f g = 0)
    (h : GF4.SL2 → ℝ) :
    3 * ∑ x : GF4.SL2, groupConv f h x ^ 2 ≤
      60 * (∑ x : GF4.SL2, f x ^ 2) * (∑ x : GF4.SL2, h x ^ 2) := by
  have hbound := plancherel_conv_l2_sq_le_of_orthSystem sl2GF4UnitaryFourierSystem 0
    (fun _ => rfl) (by norm_num [sl2GF4UnitaryFourierSystem, sl2GF4IrrepDim])
    (by norm_num) sl2GF4_nontrivial_weight_ge_three hf h
  simpa only [card_SL2, Nat.cast_ofNat] using hbound

/-- **Sharp centered-variance Gowers mixing inequality on `SL₂(𝔽₄)` (`d_min = 3`):**
`3 * (60 * ∑ x y, f x * g y * h (x * y) - (∑ f)(∑ g)(∑ h))² ≤ Var(f) * Var(g) * Var(h)`, where
`Var(u) = 60 * ∑ x, u x ^ 2 - (∑ x, u x) ^ 2`. -/
theorem gowers_mixing_centered_sq_sl2GF4 (f g h : GF4.SL2 → ℝ) :
    3 * (60 * (∑ x : GF4.SL2, ∑ y : GF4.SL2, f x * g y * h (x * y)) -
          (∑ x : GF4.SL2, f x) * (∑ y : GF4.SL2, g y) * (∑ z : GF4.SL2, h z)) ^ 2 ≤
      (60 * (∑ x : GF4.SL2, f x ^ 2) - (∑ x : GF4.SL2, f x) ^ 2) *
      (60 * (∑ y : GF4.SL2, g y ^ 2) - (∑ y : GF4.SL2, g y) ^ 2) *
      (60 * (∑ z : GF4.SL2, h z ^ 2) - (∑ z : GF4.SL2, h z) ^ 2) := by
  have hbound := plancherel_gowers_mixing_centered_sq_of_orthSystem sl2GF4UnitaryFourierSystem 0
    (fun _ => rfl) sl2GF4_nontrivial_weight_ge_three f g h
  simpa only [card_SL2, Nat.cast_ofNat] using hbound

/-- **Normalized `L²` Gowers (2008) mixing inequality on `SL₂(𝔽₄)` (`d_min = 3`):**
`|𝔼_{x,y}[f(x)g(y)h(xy)] - 𝔼[f]𝔼[g]𝔼[h]| ≤ ‖f‖₂ ‖g‖₂ ‖h‖₂ / √3`. -/
theorem gowers_mixing_sl2GF4 (f g h : GF4.SL2 → ℝ) :
    |(∑ x : GF4.SL2, ∑ y : GF4.SL2, f x * g y * h (x * y)) / 60 ^ 2 -
        ((∑ x : GF4.SL2, f x) / 60) * ((∑ y : GF4.SL2, g y) / 60) *
          ((∑ z : GF4.SL2, h z) / 60)| ≤
      Real.sqrt ((∑ x : GF4.SL2, f x ^ 2) / 60) *
        Real.sqrt ((∑ y : GF4.SL2, g y ^ 2) / 60) *
        Real.sqrt ((∑ z : GF4.SL2, h z ^ 2) / 60) / Real.sqrt 3 := by
  have hvar (u : GF4.SL2 → ℝ) :
      0 ≤ 60 * (∑ x : GF4.SL2, u x ^ 2) - (∑ x : GF4.SL2, u x) ^ 2 ∧
      60 * (∑ x : GF4.SL2, u x ^ 2) - (∑ x : GF4.SL2, u x) ^ 2 ≤ 60 * (∑ x : GF4.SL2, u x ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset GF4.SL2) (fun _ => (1 : ℝ)) u
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, card_SL2, nsmul_eq_mul,
      mul_one, Nat.cast_ofNat] at hcs
    exact ⟨by linarith, by linarith [sq_nonneg (∑ x : GF4.SL2, u x)]⟩
  have hsq (u : GF4.SL2 → ℝ) : 0 ≤ ∑ x : GF4.SL2, u x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have huncent := (gowers_mixing_centered_sq_sl2GF4 f g h).trans (mul_le_mul
    (mul_le_mul (hvar f).2 (hvar g).2 (hvar g).1 (mul_nonneg (by norm_num) (hsq f)))
    (hvar h).2 (hvar h).1
    (mul_nonneg (mul_nonneg (by norm_num) (hsq f)) (mul_nonneg (by norm_num) (hsq g))))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg (hsq f) (by norm_num)),
    Real.sq_sqrt (div_nonneg (hsq g) (by norm_num)),
    Real.sq_sqrt (div_nonneg (hsq h) (by norm_num)),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- **Centered Gowers avoidance bound on `SL₂(𝔽₄)`:** if `A * B` is disjoint from `C`, then
`3 * #A * #B * #C ≤ (60 - #A) * (60 - #B) * (60 - #C)`. -/
theorem card_mul_le_of_disjoint_mul_sl2GF4 (A B C : Finset GF4.SL2)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C) :
    3 * A.card * B.card * C.card ≤ (60 - A.card) * (60 - B.card) * (60 - C.card) := by
  by_cases hzero : A.card = 0 ∨ B.card = 0 ∨ C.card = 0
  · rcases hzero with h | h | h <;> simp [h]
  push Not at hzero
  obtain ⟨hA0, hB0, hC0⟩ := hzero
  let ind (S : Finset GF4.SL2) (x : GF4.SL2) : ℝ := if x ∈ S then 1 else 0
  have hind_sum (S : Finset GF4.SL2) : (∑ x : GF4.SL2, ind S x) = (S.card : ℝ) := by
    simp only [ind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hind_sq (S : Finset GF4.SL2) : (∑ x : GF4.SL2, ind S x ^ 2) = (S.card : ℝ) := by
    simpa only [ind, apply_ite (· ^ 2), one_pow, zero_pow two_ne_zero] using hind_sum S
  have htriple : (∑ x : GF4.SL2, ∑ y : GF4.SL2, ind A x * ind B y * ind C (x * y)) = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      dsimp only [ind]
      split_ifs with hx hy hxy <;> first | exact absurd hxy (hdisj x hx y hy) | norm_num
  have hmix := gowers_mixing_centered_sq_sl2GF4 (ind A) (ind B) (ind C)
  rw [htriple, hind_sum, hind_sum, hind_sum, hind_sq, hind_sq, hind_sq] at hmix
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by positivity
  have hle (S : Finset GF4.SL2) : S.card ≤ 60 := (Finset.card_le_univ S).trans_eq card_SL2
  have hreal : (3 * A.card * B.card * C.card : ℝ) ≤
      (60 - A.card : ℝ) * (60 - B.card : ℝ) * (60 - C.card : ℝ) := by nlinarith
  exact_mod_cast (by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (hle A), Nat.cast_sub (hle B),
      Nat.cast_sub (hle C)] using hreal :
      ((3 * A.card * B.card * C.card : ℕ) : ℝ) ≤
        (((60 - A.card) * (60 - B.card) * (60 - C.card) : ℕ) : ℝ))

/-- **Centered Gowers product-free bound on `SL₂(𝔽₄)`:** every product-free subset `A` of
`SL₂(𝔽₄)` has cardinality at most `24` (`3 * 25³ = 46875 > 42875 = 35³`). -/
theorem card_le_twentyFour_of_productFree_sl2GF4 (A : Finset GF4.SL2)
    (hpf : ∀ a ∈ A, ∀ b ∈ A, a * b ∉ A) :
    A.card ≤ 24 := by
  have h := card_mul_le_of_disjoint_mul_sl2GF4 A A A hpf
  by_contra hgt
  have hlhs : 3 * 25 * 25 * 25 ≤ 3 * A.card * A.card * A.card := by gcongr <;> omega
  have hrhs : (60 - A.card) * (60 - A.card) * (60 - A.card) ≤ 35 * 35 * 35 := by gcongr <;> omega
  omega

/-- **Babai–Nikolov–Pyber (2008) triple-product coverage on `SL₂(𝔽₄)`:** whenever
`(60 - #A) * (60 - #B) * (60 - #C) < 3 * #A * #B * #C`, every element of `SL₂(𝔽₄)` factors as
`a * b * c` with `a ∈ A`, `b ∈ B`, `c ∈ C`. -/
theorem mul_triple_eq_univ_sl2GF4 {A B C : Finset GF4.SL2}
    (hcard : (60 - A.card) * (60 - B.card) * (60 - C.card) <
      3 * A.card * B.card * C.card)
    (g : GF4.SL2) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a * b * c = g := by
  by_contra hno
  push Not at hno
  let C' : Finset GF4.SL2 := C.image fun c => g * c⁻¹
  have hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C' := by
    intro a ha b hb hab
    obtain ⟨c, hc, hcg⟩ := Finset.mem_image.mp hab
    exact hno a ha b hb c hc (by rw [← hcg, inv_mul_cancel_right])
  have hle := card_mul_le_of_disjoint_mul_sl2GF4 A B C' hdisj
  rw [Finset.card_image_of_injective C fun _ _ h => inv_injective (mul_left_cancel h)] at hle
  omega

/-- **Symmetric threshold form of Babai–Nikolov–Pyber on `SL₂(𝔽₄)`:** any three subsets of size at
least `25` satisfy `A * B * C = SL₂(𝔽₄)`. -/
theorem mul_triple_eq_univ_of_card_ge_twentyFive_sl2GF4 {A B C : Finset GF4.SL2}
    (hA : 25 ≤ A.card) (hB : 25 ≤ B.card) (hC : 25 ≤ C.card) (g : GF4.SL2) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a * b * c = g := by
  refine mul_triple_eq_univ_sl2GF4 ?_ g
  have hlhs : (60 - A.card) * (60 - B.card) * (60 - C.card) ≤ 35 * 35 * 35 := by gcongr <;> omega
  have hrhs : 3 * 25 * 25 * 25 ≤ 3 * A.card * B.card * C.card := by gcongr
  omega

end GF4

end Cslib
