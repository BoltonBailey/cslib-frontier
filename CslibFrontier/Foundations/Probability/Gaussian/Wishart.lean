/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, Wishart distributions and block Gaussian regression)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurPosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.Probability.Gaussian.PiDensity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-!
# Matrix-Gaussian rows and Wishart distributions

For a finite index type `ι` and a positive semidefinite covariance matrix `S : Matrix ι ι ℝ`,
`gaussianVec S` pushes Mathlib's centered `multivariateGaussian 0 S` from `EuclideanSpace ℝ ι`
to `ι → ℝ`, `gaussianRows ρ S` is the law of a `ρ × ι` matrix whose rows are independent copies
of `gaussianVec S`, and `wishartLaw R S` is the Wishart distribution of `Zᵀ * Z` for `Z` drawn
from `gaussianRows (Fin R) S` (with `R` degrees of freedom and scale/covariance matrix `S`).
Rescaling `S = (2 * π)⁻¹ • H` recovers the Gaussian-width convention `D_{√H}` and `𝒲_R(H)` used
in lattice cryptography.

Adapted natively to Mathlib's `ProbabilityTheory.multivariateGaussian`, `Matrix.PosDef`, and
`CFC.sqrt` from `anthropics/formal-math` (commit `6bb031d7`, Paper 4, §2.3, Definition 2.7,
Lemma 2.8(a)–(b), and §3.4).

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.gaussianVec`: centered Gaussian measure on `ι → ℝ` with
  covariance `S`.
* `Cslib.ForMathlib.ProbabilityTheory.gaussianRows`: law on `Matrix ρ ι ℝ` with independent
  `gaussianVec S` rows.
* `Cslib.ForMathlib.ProbabilityTheory.wishartLaw`: Wishart distribution of `Zᵀ * Z` for
  `Z ∼ gaussianRows (Fin R) S`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.gaussianVec_map`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianVec_fromBlocks`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianVec_add`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianVec_blockRegress`: linear transformations, block
  independence, convolution, and conditional block regression for `gaussianVec`.
* `Cslib.ForMathlib.ProbabilityTheory.gaussianRows_map_mul_transpose`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianRows_left_mul`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianRows_fromRows`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianRows_blockRegress`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianRows_ortho_split`: right linear action, left
  orthogonal invariance, row concatenation, block regression, and Cochran-type orthogonal
  projection splitting.
* `Cslib.ForMathlib.ProbabilityTheory.ae_posDef_wishart`: almost-sure positive definiteness when
  `card ι ≤ R` and `S.PosDef`.
* `Cslib.ForMathlib.ProbabilityTheory.wishartLaw_map_conj`,
  `Cslib.ForMathlib.ProbabilityTheory.wishartLaw_map_conj_of_surjective`,
  `Cslib.ForMathlib.ProbabilityTheory.wishartLaw_submatrix`: congruence invariance of Wishart laws
  (Lemma 2.8(a)).
* `Cslib.ForMathlib.ProbabilityTheory.wishartLaw_blockLDL`: joint independence and marginals of the
  block `LDLᵀ` components `(Ω₁₁, Ω₁₁^(1/2) (X - β), Ω♭)` (Lemma 2.8(b)).
* `Cslib.ForMathlib.ProbabilityTheory.wishartLaw_blockSchur`: marginal Wishart law of any block
  Schur complement.
-/

public section

open MeasureTheory Matrix ProbabilityTheory Real
open Cslib.ForMathlib.Matrix (blockRegr blockSchur blockSchur_eq_schurComplement blockShear
  eq_blockShear_conj posSemidef_schurComplement schurComplement)
open scoped MatrixOrder Kronecker RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

private def vecMat {ι ρ : Type*} (M : Matrix ρ ι ℝ) : ρ × ι → ℝ := fun p => M p.1 p.2

private def unvecMat {ι ρ : Type*} (x : ρ × ι → ℝ) : Matrix ρ ι ℝ :=
  Matrix.of fun r i => x (r, i)

@[local fun_prop]
private theorem measurable_vecMat {α ι ρ : Type*} [MeasurableSpace α]
    {f : α → Matrix ρ ι ℝ} (hf : Measurable f) : Measurable fun a => vecMat (f a) :=
  .of_eval fun _ => hf.eval_matrix

@[local fun_prop]
private theorem measurable_unvecMat {α ι ρ : Type*} [MeasurableSpace α]
    {f : α → ρ × ι → ℝ} (hf : Measurable f) : Measurable fun a => unvecMat (f a) :=
  .of_eval_matrix _ fun _ _ => hf.eval

@[local fun_prop]
private theorem measurable_matrix_transpose {α ι κ : Type*} [MeasurableSpace α]
    {f : α → Matrix ι κ ℝ} (hf : Measurable f) : Measurable fun a => (f a)ᵀ :=
  .of_eval_matrix _ fun _ _ => hf.eval_matrix

@[local fun_prop]
private theorem measurable_matrix_mul {α ι κ ρ : Type*} [MeasurableSpace α] [Fintype κ]
    {f : α → Matrix ι κ ℝ} {g : α → Matrix κ ρ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => f a * g a :=
  .of_eval_matrix _ fun _ _ => by
    simpa only [Matrix.mul_apply, Pi.mul_apply] using Finset.measurable_sum _ fun _ _ =>
      hf.eval_matrix.mul hg.eval_matrix

@[local fun_prop]
private theorem measurable_matrix_add {α ι κ : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι κ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => f a + g a :=
  .of_eval_matrix _ fun _ _ => hf.eval_matrix.add hg.eval_matrix

@[local fun_prop]
private theorem measurable_matrix_sub {α ι κ : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι κ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => f a - g a :=
  .of_eval_matrix _ fun _ _ => hf.eval_matrix.sub hg.eval_matrix

@[local fun_prop]
private theorem measurable_matrix_submatrix {α ι κ ρ ρ' : Type*} [MeasurableSpace α]
    {f : α → Matrix ι κ ℝ} (hf : Measurable f) (e₁ : ρ → ι) (e₂ : ρ' → κ) :
    Measurable fun a => (f a).submatrix e₁ e₂ :=
  .of_eval_matrix _ fun _ _ => hf.eval_matrix

@[local fun_prop]
private theorem measurable_fromRows {α ι ρ ρ' : Type*} [MeasurableSpace α]
    {f : α → Matrix ρ ι ℝ} {g : α → Matrix ρ' ι ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => fromRows (f a) (g a) :=
  .of_eval_matrix _ fun r _ => Sum.casesOn r (fun _ => hf.eval_matrix) (fun _ => hg.eval_matrix)

@[local fun_prop]
private theorem measurable_fromCols {α ι κ ρ : Type*} [MeasurableSpace α]
    {f : α → Matrix ρ ι ℝ} {g : α → Matrix ρ κ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => fromCols (f a) (g a) :=
  .of_eval_matrix _ fun _ j => Sum.casesOn j (fun _ => hf.eval_matrix) (fun _ => hg.eval_matrix)

@[local fun_prop]
private theorem measurable_sum_elim {α ι κ : Type*} [MeasurableSpace α]
    {f : α → ι → ℝ} {g : α → κ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => Sum.elim (f a) (g a) :=
  .of_eval fun i => Sum.casesOn i (fun _ => hf.eval) (fun _ => hg.eval)

@[local fun_prop]
private theorem measurable_matrix_inv {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] {f : α → Matrix ι ι ℝ} (hf : Measurable f) :
    Measurable fun a => (f a)⁻¹ :=
  (Measurable.of_eval_matrix (fun A : Matrix ι ι ℝ => A⁻¹) fun i j => by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (continuous_id.matrix_det.measurable.inv).mul
      continuous_id.matrix_adjugate.measurable.eval_matrix).comp hf

open scoped Matrix.Norms.L2Operator in
@[local fun_prop]
private theorem measurable_matrix_sqrt {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {f : α → Matrix ι ι ℝ} (hf : Measurable f) :
    open scoped Classical in
    Measurable fun a => CFC.sqrt (f a) := by
  classical
  exact CFC.measurable_sqrt.comp hf

private theorem transpose_sqrt {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    open scoped Classical in
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm.eq

private theorem submatrix_one_mul_mul_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (e : κ → ι) :
    (1 : Matrix ι ι ℝ).submatrix e id * M * ((1 : Matrix ι ι ℝ).submatrix e id)ᵀ =
      M.submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem isUnit_det_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) :
    IsUnit (CFC.sqrt A).det := by
  have hsq : (CFC.sqrt A).det * (CFC.sqrt A).det = A.det := by
    rw [← det_mul, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  exact isUnit_iff_ne_zero.mpr fun h0 => hA.det_pos.ne' (by rw [← hsq, h0, zero_mul])

section GaussianVec

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Centered multivariate Gaussian measure on `ι → ℝ` with covariance matrix `S`. -/
@[expose] noncomputable def gaussianVec (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian 0 S).map WithLp.ofLp

instance isProbabilityMeasure_gaussianVec (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (gaussianVec S) := by
  unfold gaussianVec
  infer_instance

private theorem integral_cexp_gaussianVec {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (t : ι → ℝ) :
    ∫ x, Complex.exp ((t ⬝ᵥ x : ℝ) * Complex.I) ∂gaussianVec S =
      Complex.exp (-((t ⬝ᵥ S *ᵥ t : ℝ) / 2)) := by
  rw [gaussianVec, integral_map (by fun_prop) (by fun_prop)]
  simpa [charFun_apply, EuclideanSpace.inner_eq_star_dotProduct] using
    charFun_multivariateGaussian (μ := 0) hS (WithLp.toLp 2 t)

private theorem eq_gaussianVec {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (h : ∀ t : ι → ℝ, ∫ x, Complex.exp ((t ⬝ᵥ x : ℝ) * Complex.I) ∂μ =
      Complex.exp (-((t ⬝ᵥ S *ᵥ t : ℝ) / 2))) :
    μ = gaussianVec S := by
  have heq : μ.map (WithLp.toLp 2) = multivariateGaussian 0 S := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
      charFun_multivariateGaussian (μ := 0) hS]
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using h t.ofLp
  have h1 := congrArg (Measure.map WithLp.ofLp) heq
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h1
  simpa [gaussianVec, Function.comp_def] using h1

/-- Standard Gaussian coordinates on `ι → ℝ` coincide with `gaussianVec 1`. -/
theorem gaussianVec_one :
    gaussianVec (1 : Matrix ι ι ℝ) = Measure.pi fun _ : ι => gaussianReal 0 1 := by
  rw [gaussianVec, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

/-- Linear pushforward of a centered Gaussian vector. -/
theorem gaussianVec_map {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (E : Matrix κ ι ℝ) :
    (gaussianVec S).map (E *ᵥ ·) = gaussianVec (E * S * Eᵀ) := by
  refine eq_gaussianVec
    (by simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same E)
    fun t => ?_
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hdot (x : ι → ℝ) : t ⬝ᵥ E *ᵥ x = (Eᵀ *ᵥ t) ⬝ᵥ x := by
    rw [dotProduct_mulVec, mulVec_transpose]
  simp_rw [hdot]
  rw [integral_cexp_gaussianVec hS (Eᵀ *ᵥ t), Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    hdot]

/-- Marginal of `gaussianVec S` along an index map `e`. -/
theorem gaussianVec_comp {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (e : κ → ι) :
    (gaussianVec S).map (· ∘ e) = gaussianVec (S.submatrix e e) := by
  have hfun : (fun x : ι → ℝ => x ∘ e) = ((1 : Matrix ι ι ℝ).submatrix e id *ᵥ ·) := by
    ext x i
    simp only [Function.comp_apply, mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hfun, gaussianVec_map hS, submatrix_one_mul_mul_transpose]

/-- Independent Gaussian blocks form a block-diagonal Gaussian vector. -/
theorem gaussianVec_fromBlocks {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    ((gaussianVec A).prod (gaussianVec D)).map (fun p => Sum.elim p.1 p.2) =
      gaussianVec (fromBlocks A 0 0 D) := by
  refine eq_gaussianVec (fromBlocks_posSemidef_diagonal _ _ hA hD) fun t => ?_
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [show ∀ x y, Complex.exp ((t ⬝ᵥ Sum.elim x y : ℝ) * Complex.I) =
      Complex.exp (((t ∘ Sum.inl) ⬝ᵥ x : ℝ) * Complex.I) *
        Complex.exp (((t ∘ Sum.inr) ⬝ᵥ y : ℝ) * Complex.I) from
    fun _ _ => by simp [dotProduct, Fintype.sum_sum_type, add_mul, Complex.exp_add]]
  rw [integral_prod_mul (f := fun x => Complex.exp (((t ∘ Sum.inl) ⬝ᵥ x : ℝ) * Complex.I))
      (g := fun y => Complex.exp (((t ∘ Sum.inr) ⬝ᵥ y : ℝ) * Complex.I)),
    integral_cexp_gaussianVec hA, integral_cexp_gaussianVec hD, ← Complex.exp_add]
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Complex.ofReal_add]
  congr 1
  ring

/-- The sum of two independent centered Gaussian vectors adds their covariance matrices. -/
theorem gaussianVec_add {S₁ S₂ : Matrix ι ι ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    ((gaussianVec S₁).prod (gaussianVec S₂)).map (fun p => p.1 + p.2) =
      gaussianVec (S₁ + S₂) := by
  refine eq_gaussianVec (h₁.add h₂) fun t => ?_
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [dotProduct_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (f := fun x => Complex.exp ((t ⬝ᵥ x : ℝ) * Complex.I))
      (g := fun y => Complex.exp ((t ⬝ᵥ y : ℝ) * Complex.I)),
    integral_cexp_gaussianVec h₁, integral_cexp_gaussianVec h₂, ← Complex.exp_add,
    add_mulVec, dotProduct_add, Complex.ofReal_add]
  congr 1
  ring

/-- Block Gaussian regression (Paper 4, §2.3): for `y = (y₁, y₂) ∼ gaussianVec S` with
`S.PosSemidef` and `S.toBlocks₁₁.PosDef`, `y₂ = (blockRegr S)ᵀ *ᵥ y₁ + z` with independent
`y₁ ∼ gaussianVec S₁₁` and `z ∼ gaussianVec (schurComplement S)`. -/
theorem gaussianVec_blockRegress {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (h11 : S.toBlocks₁₁.PosDef) :
    ((gaussianVec S.toBlocks₁₁).prod (gaussianVec (schurComplement S))).map
      (fun y => Sum.elim y.1 ((blockRegr S)ᵀ *ᵥ y.1 + y.2)) = gaussianVec S := by
  have h₁ : S.toBlocks₁₁.PosSemidef := h11.posSemidef
  have h₂ : (schurComplement S).PosSemidef := posSemidef_schurComplement hS h11
  have himg := gaussianVec_map (fromBlocks_posSemidef_diagonal _ _ h₁ h₂) (blockShear (blockRegr S))
  rw [← eq_blockShear_conj hS.isHermitian.isSymm h11.det_pos.ne'.isUnit,
    ← gaussianVec_fromBlocks h₁ h₂, Measure.map_map (by fun_prop) (by fun_prop)] at himg
  refine Eq.trans (congrArg (Measure.map · _) (funext fun y => ?_)) himg
  ext (i | j) <;> simp [blockShear, fromBlocks_mulVec, add_comm]

end GaussianVec

section GaussianRows

variable {ι κ ρ ρ' : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype ρ']
  [DecidableEq ι] [DecidableEq κ]

/-- Matrix law on `Matrix ρ ι ℝ` whose rows are independent copies of `gaussianVec S`. -/
@[expose] noncomputable def gaussianRows (ρ : Type*) [Fintype ρ] (S : Matrix ι ι ℝ) :
    Measure (Matrix ρ ι ℝ) :=
  (Measure.pi fun _ : ρ => gaussianVec S).map Matrix.of

instance isProbabilityMeasure_gaussianRows (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (gaussianRows ρ S) := by
  unfold gaussianRows
  infer_instance

private theorem gaussianRows_vec [DecidableEq ρ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (gaussianRows ρ S).map vecMat = gaussianVec ((1 : Matrix ρ ρ ℝ) ⊗ₖ S) := by
  refine eq_gaussianVec (PosSemidef.one.kronecker hS) fun t => ?_
  rw [integral_map (by fun_prop) (by fun_prop), gaussianRows,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [show ∀ Z : ρ → ι → ℝ, Complex.exp ((t ⬝ᵥ vecMat (Matrix.of Z) : ℝ) * Complex.I) =
      ∏ r, Complex.exp (((fun i => t (r, i)) ⬝ᵥ Z r : ℝ) * Complex.I) from
    fun _ => by simp [dotProduct, vecMat, Fintype.sum_prod_type, Finset.sum_mul, Complex.exp_sum]]
  rw [integral_fintype_prod_eq_prod
      (f := fun r x => Complex.exp (((fun i => t (r, i)) ⬝ᵥ x : ℝ) * Complex.I))]
  simp_rw [integral_cexp_gaussianVec hS]
  rw [← Complex.exp_sum]
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum]
  congr 4
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [Finset.sum_comm]
  simp

private theorem gaussianRows_eq_map_unvec [DecidableEq ρ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    gaussianRows ρ S = (gaussianVec ((1 : Matrix ρ ρ ℝ) ⊗ₖ S)).map unvecMat := by
  rw [← gaussianRows_vec hS, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id.symm

/-- Right multiplication by `Eᵀ` transforms row covariance `S` to `E * S * Eᵀ`. -/
theorem gaussianRows_map_mul_transpose {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (E : Matrix κ ι ℝ) :
    (gaussianRows ρ S).map (· * Eᵀ) = gaussianRows ρ (E * S * Eᵀ) := by
  rw [gaussianRows, gaussianRows, ← gaussianVec_map hS,
    ← Measure.pi_map_pi fun _ => (by fun_prop : Measurable (E *ᵥ ·)).aemeasurable,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext Z r j
  simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

/-- A matrix with `gaussianVec S` rows is `G * √S` for a standard Gaussian matrix `G`. -/
theorem gaussianRows_eq_map_sqrt {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    gaussianRows ρ S = (gaussianRows ρ 1).map (· * CFC.sqrt S) := by
  have h := gaussianRows_map_mul_transpose (ρ := ρ) PosSemidef.one (CFC.sqrt S)
  rw [Matrix.mul_one, transpose_sqrt, CFC.sqrt_mul_sqrt_self S hS.nonneg] at h
  exact h.symm

/-- Left multiplication by a matrix with orthonormal rows preserves the row distribution. -/
theorem gaussianRows_left_mul [DecidableEq ρ'] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {U : Matrix ρ' ρ ℝ} (hU : U * Uᵀ = 1) :
    (gaussianRows ρ S).map (U * ·) = gaussianRows ρ' S := by
  classical
  have h := gaussianVec_map (PosSemidef.one.kronecker hS) (U ⊗ₖ (1 : Matrix ι ι ℝ))
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hU,
    transpose_one, Matrix.mul_one, Matrix.one_mul] at h
  rw [gaussianRows_eq_map_unvec hS, gaussianRows_eq_map_unvec hS, ← h,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x r i
  simp only [Function.comp_apply, unvecMat, Matrix.mul_apply, of_apply, mulVec, dotProduct,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem gaussianRows_transpose_one [DecidableEq ρ] :
    (gaussianRows ρ (1 : Matrix ι ι ℝ)).map transpose = gaussianRows ι (1 : Matrix ρ ρ ℝ) := by
  have hc := gaussianVec_comp (PosSemidef.one (n := ρ × ι) (R := ℝ)) (Equiv.prodComm ι ρ)
  have hsub : (1 : Matrix (ρ × ι) (ρ × ι) ℝ).submatrix (Equiv.prodComm ι ρ) (Equiv.prodComm ι ρ) =
      1 := by
    ext ⟨i, r⟩ ⟨i', r'⟩
    simp [Matrix.submatrix_apply, Matrix.one_apply, Prod.mk.injEq, and_comm]
  rw [hsub] at hc
  rw [gaussianRows_eq_map_unvec PosSemidef.one, gaussianRows_eq_map_unvec PosSemidef.one,
    one_kronecker_one, one_kronecker_one, ← hc, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Stacking independent row blocks yields independent Gaussian rows on `ρ ⊕ ρ'`. -/
theorem gaussianRows_fromRows (S : Matrix ι ι ℝ) :
    ((gaussianRows ρ S).prod (gaussianRows ρ' S)).map (fun p => fromRows p.1 p.2) =
      gaussianRows (ρ ⊕ ρ') S := by
  rw [gaussianRows, gaussianRows, gaussianRows,
    ← (measurePreserving_sumPiEquivProdPi_symm fun _ : ρ ⊕ ρ' => gaussianVec S).map_eq,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem gaussianRows_join {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} {S : Matrix ι' ι' ℝ}
    {f : (ι → ℝ) × (κ → ℝ) → ι' → ℝ} (hf : Measurable f)
    (h : ((gaussianVec A).prod (gaussianVec D)).map f = gaussianVec S) :
    ((gaussianRows ρ A).prod (gaussianRows ρ D)).map
        (fun p => Matrix.of fun r => f (p.1 r, p.2 r)) =
      gaussianRows ρ S := by
  have hm : Measurable fun p : Matrix ρ ι ℝ × Matrix ρ κ ℝ =>
      Matrix.of fun r => f (p.1 r, p.2 r) :=
    .of_eval fun r => hf.comp (measurable_fst.eval.prodMk measurable_snd.eval)
  rw [gaussianRows, gaussianRows, gaussianRows, ← h,
    ← Measure.pi_map_pi fun _ => hf.aemeasurable,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← (measurePreserving_arrowProdEquivProdArrow _ _ ρ (fun _ => gaussianVec A)
      (fun _ => gaussianVec D)).map_eq,
    Measure.map_map hm (by fun_prop), Measure.map_map (hm.comp (by fun_prop)) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Row-wise block Gaussian regression: `Z = fromCols Z₁ (Z₁ * blockRegr S + Y)` with independent
`Z₁ ∼ gaussianRows ρ S₁₁` and `Y ∼ gaussianRows ρ (schurComplement S)` has law
`gaussianRows ρ S`. -/
theorem gaussianRows_blockRegress {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (h11 : S.toBlocks₁₁.PosDef) :
    ((gaussianRows ρ S.toBlocks₁₁).prod (gaussianRows ρ (schurComplement S))).map
      (fun p => fromCols p.1 (p.1 * blockRegr S + p.2)) = gaussianRows ρ S := by
  refine Eq.trans (congrArg (Measure.map · _) (funext fun p => ?_))
    (gaussianRows_join (by fun_prop) (gaussianVec_blockRegress hS h11))
  ext r (i | j)
  · rfl
  · simp [mulVec_transpose, Matrix.mul_apply, vecMul, dotProduct]

end GaussianRows

section Wishart

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Wishart distribution `𝒲_R(S)` on `Matrix ι ι ℝ` with `R` degrees of freedom and scale matrix
`S`: the law of `Zᵀ * Z` for `Z ∼ gaussianRows (Fin R) S` (Paper 4, §2.3, Definition 2.7). -/
@[expose] noncomputable def wishartLaw (R : ℕ) (S : Matrix ι ι ℝ) : Measure (Matrix ι ι ℝ) :=
  (gaussianRows (Fin R) S).map fun Z => Zᵀ * Z

instance isProbabilityMeasure_wishartLaw (R : ℕ) (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (wishartLaw R S) := by
  unfold wishartLaw
  infer_instance

private theorem measurableSet_posDef {α : Type*} [Finite α] :
    MeasurableSet {A : Matrix α α ℝ | A.PosDef} := by
  have := Fintype.ofFinite α
  classical
  rw [show {A : Matrix α α ℝ | A.PosDef} = {A | A.PosSemidef} ∩ {A | A.det ≠ 0} from
    Set.ext fun _ => ⟨fun h => ⟨h.posSemidef, h.det_pos.ne'⟩,
      fun ⟨h1, h2⟩ => h1.posDef_iff_det_ne_zero.mpr h2⟩]
  exact isClosed_setOfPred_posSemidef.measurableSet.inter
    (isOpen_ne_fun continuous_id.matrix_det continuous_const).measurableSet

private theorem ae_linearIndependent {ρ : Type*} [Fintype ρ] {μ : Measure (ρ → ℝ)}
    [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    ∀ n ≤ Fintype.card ρ, ∀ᵐ v ∂Measure.pi fun _ : Fin n => μ, LinearIndependent ℝ v
  | 0, _ => .of_forall fun _ => linearIndependent_empty_type
  | n + 1, hn => by
    have hm :=
      (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := ρ → ℝ) (ι := Fin (n + 1))).measurableSet
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm.comp
      Measure.measurePreserving_swap
    rw [← hp.map_eq, ae_map_iff hp.aemeasurable hm]
    refine (Measure.ae_prod_iff_ae_ae (hp.measurable hm)).2 ?_
    filter_upwards [ae_linearIndependent hμ n (by omega)] with v hv
    have h0 : volume (Submodule.span ℝ (Set.range v) : Set (ρ → ℝ)) = 0 :=
      Measure.addHaar_submodule _ _ fun e => by
        have hfr := finrank_span_eq_card hv
        rw [e, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfr
        omega
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hμ h0)] with x hx
    simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] using hv.finCons hx

private theorem ae_posDef_rows_one {ρ : Type*} [Fintype ρ] (h : Fintype.card ι ≤ Fintype.card ρ) :
    ∀ᵐ Z ∂gaussianRows ρ (1 : Matrix ι ι ℝ), (Zᵀ * Z).PosDef := by
  classical
  have hv : gaussianVec (1 : Matrix ρ ρ ℝ) ≪ volume := by
    rw [gaussianVec_one,
      Cslib.Probability.pi_gaussianReal_eq_withDensity (fun _ : ρ => (0 : ℝ)) one_ne_zero]
    exact withDensity_absolutelyContinuous _ _
  have hp := measurePreserving_piCongrLeft (fun _ : ι => gaussianVec (1 : Matrix ρ ρ ℝ))
    (Fintype.equivFin ι).symm
  have hZ : ∀ᵐ Z ∂(gaussianRows ρ (1 : Matrix ι ι ℝ)).map transpose, (Z * Zᵀ).PosDef := by
    rw [gaussianRows_transpose_one, gaussianRows, ← hp.map_eq,
      Measure.map_map (by fun_prop) hp.measurable]
    refine (ae_map_iff ((by fun_prop : Measurable Matrix.of).comp hp.measurable).aemeasurable
        (measurableSet_posDef.preimage (by fun_prop))).mpr ?_
    filter_upwards [ae_linearIndependent hv _ h] with v hv
    simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self
      (Matrix.of (MeasurableEquiv.piCongrLeft _ (Fintype.equivFin ι).symm v))ᵀ
      (mulVec_injective_iff.2 (by
        simpa [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft', Function.swap,
          Function.comp_def] using hv.comp (Fintype.equivFin ι) (Fintype.equivFin ι).injective))
  simpa using (ae_map_iff (by fun_prop) (measurableSet_posDef.preimage (by fun_prop))).mp hZ

private theorem ae_posDef_rows {ρ : Type*} [Fintype ρ] (h : Fintype.card ι ≤ Fintype.card ρ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∀ᵐ Z ∂gaussianRows ρ S, (Zᵀ * Z).PosDef := by
  have hunit : IsUnit (CFC.sqrt S) := (isUnit_iff_isUnit_det _).mpr (isUnit_det_sqrt hS)
  rw [gaussianRows_eq_map_sqrt hS.posSemidef]
  refine (ae_map_iff (by fun_prop) (measurableSet_posDef.preimage (by fun_prop))).mpr ?_
  filter_upwards [ae_posDef_rows_one h] with Z hZ
  have hpos := hZ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hunit)
  simpa [conjTranspose_eq_transpose_of_trivial, transpose_sqrt, Matrix.mul_assoc] using hpos

/-- A Wishart matrix with at least as many degrees of freedom as dimension and positive-definite
scale is almost surely positive definite (Paper 4, §2.3, Lemma 2.8). -/
theorem ae_posDef_wishart {R : ℕ} (hR : Fintype.card ι ≤ R) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∀ᵐ Ω ∂wishartLaw R S, Ω.PosDef := by
  rw [wishartLaw, ae_map_iff (by fun_prop) measurableSet_posDef]
  exact ae_posDef_rows (by simpa using hR) hS

/-- Congruence invariance of Wishart distributions for arbitrary `E` and `S ⪰ 0`
(Paper 4, §2.3, Lemma 2.8(a)). -/
theorem wishartLaw_map_conj (R : ℕ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (E : Matrix κ ι ℝ) :
    (wishartLaw R S).map (fun Ω => E * Ω * Eᵀ) = wishartLaw R (E * S * Eᵀ) := by
  rw [wishartLaw, wishartLaw, ← gaussianRows_map_mul_transpose hS E,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext Z
  simp [Matrix.mul_assoc]

/-- Congruence invariance for surjective `E` preserving `card κ ≤ R` and positive definiteness
(Paper 4, §2.3, Lemma 2.8(a)). -/
theorem wishartLaw_map_conj_of_surjective {R : ℕ} (hR : Fintype.card ι ≤ R)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {E : Matrix κ ι ℝ} (hE : E.mulVec.Surjective) :
    Fintype.card κ ≤ R ∧ (E * S * Eᵀ).PosDef ∧
      (wishartLaw R S).map (fun Ω => E * Ω * Eᵀ) = wishartLaw R (E * S * Eᵀ) := by
  have hrows : Function.Injective (· ᵥ* E) := fun v w hvw => funext fun i => by
    obtain ⟨x, hx⟩ := hE (Pi.single i 1)
    simpa only [← dotProduct_mulVec, hx, dotProduct_single_one] using congrArg (· ⬝ᵥ x) hvw
  have hcard := LinearMap.finrank_le_finrank_of_surjective (f := E.mulVecLin) hE
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hcard
  refine ⟨hcard.trans hR, ?_, wishartLaw_map_conj R hS.posSemidef E⟩
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same hrows

/-- Principal submatrix marginal of a Wishart matrix. -/
theorem wishartLaw_submatrix (R : ℕ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (e : κ → ι) :
    (wishartLaw R S).map (·.submatrix e e) = wishartLaw R (S.submatrix e e) := by
  simpa only [submatrix_one_mul_mul_transpose] using
    wishartLaw_map_conj R hS ((1 : Matrix ι ι ℝ).submatrix e id)

private theorem exists_orthonormal_complement {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (h : Fintype.card ρ = Fintype.card (ι ⊕ κ)) {Q : Matrix ρ ι ℝ} (hQ : Qᵀ * Q = 1) :
    ∃ Q' : Matrix ρ κ ℝ,
      fromRows Qᵀ Q'ᵀ * (fromRows Qᵀ Q'ᵀ)ᵀ = 1 ∧ Q' * Q'ᵀ = 1 - Q * Qᵀ := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (finrank_euclideanSpace.trans h)
    (v := Sum.elim (fun i => WithLp.toLp 2 (Qᵀ i)) 0) (s := Set.range Sum.inl) (by
      rw [orthonormal_iff_ite]
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      simpa [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm, Subtype.ext_iff] using
        congrFun₂ hQ i j)
  let Q' : Matrix ρ κ ℝ := Matrix.of fun r j => b (Sum.inr j) r
  have he : fromRows Qᵀ Q'ᵀ = Matrix.of fun a r => b a r := by
    ext (a | a) r
    · simp [hb _ ⟨a, rfl⟩]
    · rfl
  have horth : fromRows Qᵀ Q'ᵀ * (fromRows Qᵀ Q'ᵀ)ᵀ = 1 := by
    rw [he]
    ext a a'
    simpa [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm] using
      orthonormal_iff_ite.1 b.orthonormal a a'
  refine ⟨Q', horth, eq_sub_of_add_eq' ?_⟩
  simpa [transpose_fromRows, fromCols_mul_fromRows] using
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ h.symm).mp horth

/-- Orthogonal splitting of Gaussian rows (Cochran-type step of Paper 4, Lemma 2.8(b)): for `Q`
with orthonormal columns (`Qᵀ * Q = 1`), `Qᵀ * Y` and `Yᵀ * (1 - Q * Qᵀ) * Y` are independent
with laws `gaussianRows ι D` and `wishartLaw (R - card ι) D`. -/
theorem gaussianRows_ortho_split {R : ℕ} {Q : Matrix (Fin R) ι ℝ} (hQ : Qᵀ * Q = 1)
    {D : Matrix κ κ ℝ} (hD : D.PosSemidef) :
    (gaussianRows (Fin R) D).map (fun Y => (Qᵀ * Y, Yᵀ * (1 - Q * Qᵀ) * Y)) =
      (gaussianRows ι D).prod (wishartLaw (R - Fintype.card ι) D) := by
  have hR : Fintype.card ι ≤ R := by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective
      (Function.LeftInverse.injective (f := Q.mulVecLin) (g := Qᵀ.mulVecLin) fun v => by
        simp only [mulVecLin_apply, mulVec_mulVec, hQ, one_mulVec])
  obtain ⟨Q', horth, hproj⟩ := exists_orthonormal_complement (κ := Fin (R - Fintype.card ι))
    (by simp [hR]) hQ
  have hm : Measurable fun Z : Matrix (ι ⊕ Fin (R - Fintype.card ι)) κ ℝ =>
      (Z.toRows₁, Z.toRows₂ᵀ * Z.toRows₂) := by
    unfold toRows₁ toRows₂
    fun_prop
  have h := congrArg (Measure.map fun Z => (Z.toRows₁, Z.toRows₂ᵀ * Z.toRows₂))
    ((gaussianRows_left_mul hD horth).trans (gaussianRows_fromRows D).symm)
  rw [Measure.map_map hm (by fun_prop), Measure.map_map hm (by fun_prop)] at h
  rw [wishartLaw, ← Measure.map_id (μ := gaussianRows ι D),
    Measure.map_prod_map _ _ measurable_id (by fun_prop)]
  convert h using 2 <;> funext _ <;> simp [← hproj, fromRows_mul, Matrix.mul_assoc, Prod.map]

private theorem map_prod_skew {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μa : Measure α} {μc : Measure γ}
    [SFinite μc] {ν : Measure δ} [SFinite ν]
    {f : α → β} {g : α → γ → δ} (hf : Measurable f) (hg : Measurable (Function.uncurry g))
    (hLaw : ∀ᵐ a ∂μa, μc.map (g a) = ν) :
    (μa.prod μc).map (fun p => (f p.1, g p.1 p.2)) = (μa.map f).prod ν := by
  have hfg : Measurable fun p : α × γ => (f p.1, g p.1 p.2) :=
    (hf.comp measurable_fst).prodMk hg
  ext s hs
  rw [Measure.map_apply hfg hs, Measure.prod_apply (hfg hs), Measure.prod_apply hs,
    lintegral_map (measurable_measure_prodMk_left hs) hf]
  refine lintegral_congr_ae (hLaw.mono fun a ha => ?_)
  dsimp only
  rw [← ha, Measure.map_apply hg.of_uncurry_left (hs.preimage (by fun_prop))]
  rfl

omit [Fintype κ] [DecidableEq κ] in
private theorem regr_gram_identity {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {Z₁ : Matrix ρ ι ℝ} (hA : (Z₁ᵀ * Z₁).PosDef) (β : Matrix ι κ ℝ) (Y : Matrix ρ κ ℝ) :
    let Ω := (fromCols Z₁ (Z₁ * β + Y))ᵀ * fromCols Z₁ (Z₁ * β + Y)
    let Q := Z₁ * (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹
    Ω.toBlocks₁₁ = Z₁ᵀ * Z₁ ∧ blockRegr Ω = β + (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹ * (Qᵀ * Y) ∧
      schurComplement Ω = Yᵀ * (1 - Q * Qᵀ) * Y := by
  intro Ω Q
  have hunit := hA.det_pos.ne'.isUnit
  have hinv : (Z₁ᵀ * Z₁)⁻¹ = (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹ * (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg]
  have hQT : Qᵀ = (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹ * Z₁ᵀ := by
    rw [transpose_mul, transpose_nonsing_inv, transpose_sqrt]
  have hproj : Q * Qᵀ = Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ) := by
    rw [hQT, hinv, Matrix.mul_assoc, Matrix.mul_assoc]
  have hbeta : (Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * (Z₁ * β)) = β := by
    rw [← Matrix.mul_assoc Z₁ᵀ, nonsing_inv_mul_cancel_left _ _ hunit]
  have hcancel : Z₁ᵀ * (Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Y))) = Z₁ᵀ * Y := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hunit]
  simp only [Ω, blockRegr, schurComplement, transpose_fromCols, fromRows_mul_fromCols,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    true_and, Matrix.mul_add, hbeta, hproj]
  refine ⟨by rw [hQT, hinv, Matrix.mul_assoc, Matrix.mul_assoc], ?_⟩
  simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, hbeta, hcancel]
  abel

private theorem inv_sqrt_conj {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
  have hunit := isUnit_det_sqrt hA
  nth_rw 2 [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  rw [nonsing_inv_mul_cancel_left _ _ hunit, mul_nonsing_inv _ hunit]

/-- Joint distribution of the block `LDLᵀ` components of a Wishart matrix
(Paper 4, §2.3, Lemma 2.8(b)): `Ω₁₁ ∼ 𝒲_R(S₁₁)`, `Ω₁₁^(1/2) (X - β) ∼ gaussianRows ι S♭`,
and `Ω♭ ∼ 𝒲_{R - r₁}(S♭)` are mutually independent. -/
theorem wishartLaw_blockLDL {R : ℕ} (hR : Fintype.card ι ≤ R)
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) (h11 : S.toBlocks₁₁.PosDef) :
    (wishartLaw R S).map
        (fun Ω => (Ω.toBlocks₁₁, CFC.sqrt Ω.toBlocks₁₁ * (blockRegr Ω - blockRegr S),
          schurComplement Ω)) =
      (wishartLaw R S.toBlocks₁₁).prod
        ((gaussianRows ι (schurComplement S)).prod
          (wishartLaw (R - Fintype.card ι) (schurComplement S))) := by
  have h₂ := posSemidef_schurComplement hS h11
  let Q (Z₁ : Matrix (Fin R) ι ℝ) : Matrix (Fin R) ι ℝ := Z₁ * (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹
  have hinv := ae_posDef_rows (ρ := Fin R) (by simpa using hR) h11
  have horth {Z₁ : Matrix (Fin R) ι ℝ} (hA : (Z₁ᵀ * Z₁).PosDef) : (Q Z₁)ᵀ * Q Z₁ = 1 := by
    simpa only [Q, transpose_mul, transpose_nonsing_inv, transpose_sqrt, Matrix.mul_assoc] using
      inv_sqrt_conj hA
  have hldl : Measurable fun Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ =>
      (Ω.toBlocks₁₁, CFC.sqrt Ω.toBlocks₁₁ * (blockRegr Ω - blockRegr S), schurComplement Ω) := by
    unfold blockRegr schurComplement toBlocks₁₁ toBlocks₁₂ toBlocks₂₁ toBlocks₂₂
    fun_prop
  have hskew := map_prod_skew (f := fun Z₁ : Matrix (Fin R) ι ℝ => Z₁ᵀ * Z₁) (by fun_prop)
    (g := fun Z₁ (Y : Matrix (Fin R) κ ℝ) => ((Q Z₁)ᵀ * Y, Yᵀ * (1 - Q Z₁ * (Q Z₁)ᵀ) * Y))
    (by
      unfold Function.uncurry Q
      fun_prop)
    (hinv.mono fun Z₁ hA => gaussianRows_ortho_split (horth hA) h₂)
  rw [wishartLaw, wishartLaw, ← gaussianRows_blockRegress hS h11,
    Measure.map_map hldl (by fun_prop), Measure.map_map (hldl.comp (by fun_prop)) (by fun_prop)]
  refine Eq.trans (Measure.map_congr ?_) hskew
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hinv] with ⟨Z₁, Y⟩ hA
  obtain ⟨hblock, hcoeff, hflat⟩ := regr_gram_identity hA (blockRegr S) Y
  simp only [Function.comp_apply, hblock, hcoeff, hflat, add_sub_cancel_left, Q,
    mul_nonsing_inv_cancel_left _ _ (isUnit_det_sqrt hA)]

/-- Any block Schur complement of a Wishart matrix is again Wishart with degrees of freedom
reduced by the eliminated block size (Paper 4, §3.4). -/
theorem wishartLaw_blockSchur {R : ℕ} (hR : Fintype.card ι ≤ R) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {e : κ → ι} (he : e.Injective) :
    (wishartLaw R S).map (blockSchur e) =
      wishartLaw (R - (Fintype.card ι - Fintype.card κ)) (blockSchur e S) := by
  let σ : {i : ι // i ∉ Set.range e} ⊕ κ ≃ ι :=
    ((Equiv.refl _).sumCongr (Equiv.ofInjective e he)).trans
      ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range e)))
  have hσ {Ω : Matrix ι ι ℝ} (h : Ω.PosDef) :
      schurComplement (Ω.submatrix σ σ) = blockSchur e Ω :=
    (blockSchur_eq_schurComplement h σ).symm
  have hcard : Fintype.card {i : ι // i ∉ Set.range e} + Fintype.card κ = Fintype.card ι := by
    simpa [Fintype.card_sum] using Fintype.card_congr σ
  have hSσ := hS.submatrix σ.injective
  have h := congrArg (Measure.map (Prod.snd ∘ Prod.snd))
    (wishartLaw_blockLDL (R := R) (by omega) hSσ.posSemidef (hSσ.submatrix Sum.inl_injective))
  have hldl : Measurable fun Ω : Matrix ({i : ι // i ∉ Set.range e} ⊕ κ) _ ℝ =>
      (Ω.toBlocks₁₁, CFC.sqrt Ω.toBlocks₁₁ * (blockRegr Ω - blockRegr (S.submatrix σ σ)),
        schurComplement Ω) := by
    unfold blockRegr schurComplement toBlocks₁₁ toBlocks₁₂ toBlocks₂₁ toBlocks₂₂
    fun_prop
  rw [← wishartLaw_submatrix R hS.posSemidef σ, Measure.map_map (by fun_prop) hldl,
    Measure.map_map ((measurable_snd.comp measurable_snd).comp hldl) (by fun_prop),
    ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_snd_prod, measure_univ, one_smul, hσ hS] at h
  rw [← hcard, Nat.add_sub_cancel, ← h]
  exact Measure.map_congr ((ae_posDef_wishart hR hS).mono fun Ω hΩ => (hσ hΩ).symm)

private example :
    (∀ᵐ Ω ∂wishartLaw 2 (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ), Ω.PosDef) ∧
      (wishartLaw 2 (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)).map (blockSchur Sum.inr) =
        wishartLaw 1 (blockSchur Sum.inr (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)) :=
  ⟨ae_posDef_wishart (by decide) PosDef.one,
    wishartLaw_blockSchur (by decide) PosDef.one Sum.inr_injective⟩

end Wishart

end Cslib.ForMathlib.ProbabilityTheory
