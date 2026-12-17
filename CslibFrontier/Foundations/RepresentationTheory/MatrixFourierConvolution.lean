/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Non-Abelian Matrix Fourier Transform and Group Convolution

Zero-`Real`, zero-`Complex` foundation for finite-group non-Abelian Fourier analysis over
arbitrary commutative semirings, rings, and fields, covering Mathlib `Representation`,
`MonoidAlgebra`, bilinear/Hermitian matrix duality, inhomogeneous list convolution, base-change
functoriality, and pushforward product-domain weight convolution.

## Main definitions

* `Cslib.fourierMat`: finite-group matrix Fourier transform `f̂(ρ) = ∑ g : G, f g • ρ g`.
* `Cslib.groupConv`: non-Abelian finite-group convolution `(f * h)(x) = ∑ y : G, f y * h (y⁻¹ * x)`.
* `Cslib.frobNormSq`: algebraic Frobenius norm squared `∑ i, ∑ j, M i j * M i j`.
* `Cslib.MatrixFourier.groupConvList`: iterated convolution of a list of group functions.
* `Cslib.MatrixFourier.conjMatrixRep`: conjugation of a matrix representation by `P : GL_d(K)`.
* `Cslib.MatrixFourier.blockDiagMatrixRep`: block-diagonal direct sum of two matrix representations.
* `Cslib.MatrixFourier.groupAlgebraOfFun`: canonical `K`-linear identification `(G → K) → K[G]`.
* `Cslib.MatrixFourier.fourierEnd`: endomorphism Fourier transform `∑ g : G, f g • ρ g` on
  `Module.End K V`.
* `Cslib.MatrixFourier.matrixRepOfBasis`, `Cslib.MatrixFourier.matrixRepStd`: matrix
  representation associated to `ρ : Representation K G V` and a finite basis `b` (and the standard
  basis `Pi.basisFun K (Fin d)`).
* `Cslib.MatrixFourier.evalWeightDist`: pushforward weight distribution of `eval : X → G` on a
  finite domain `X`.

## Main results

* `Cslib.fourierMat_groupConv`, `Cslib.frobNormSq_eq_trace_mul_transpose`: core matrix Fourier
  convolution homomorphism and Frobenius trace identity.
* `Cslib.MatrixFourier.sum_groupConv`, `Cslib.MatrixFourier.groupConv_assoc`,
  `Cslib.MatrixFourier.groupConv_delta_one_left`, `Cslib.MatrixFourier.groupConv_delta_one_right`,
  `Cslib.MatrixFourier.groupConv_single_mul_single`, `Cslib.MatrixFourier.groupConv_rev`,
  `Cslib.MatrixFourier.groupConv_comm_of_isConjInvariant`,
  `Cslib.MatrixFourier.groupConvList_append`: associative unital convolution algebra laws,
  reversal anti-automorphism, class-function centrality, and iterated list convolution.
* `Cslib.MatrixFourier.fourierMat_groupConvList`, `Cslib.MatrixFourier.fourierMat_single`,
  `Cslib.MatrixFourier.fourierMat_delta_one`, `Cslib.MatrixFourier.fourierMat_mul_left`,
  `Cslib.MatrixFourier.fourierMat_mul_right`, `Cslib.MatrixFourier.fourierMat_map_ringHom`,
  `Cslib.MatrixFourier.fourierMat_conj`, `Cslib.MatrixFourier.fourierMat_fromBlocks`:
  iterated convolution homomorphism, translation equivariance, base-change functoriality,
  conjugation, and block-diagonal compatibility of the matrix Fourier transform.
* `Cslib.MatrixFourier.mul_fourierMat_rev_of_bilin_inv`,
  `Cslib.MatrixFourier.mul_fourierMat_starRev_of_hermitian_inv`,
  `Cslib.MatrixFourier.fourierMat_rev_transpose`,
  `Cslib.MatrixFourier.fourierMat_starRev_conjTranspose`: general form-invariant and
  orthogonal/unitary reversal dualities.
* `Cslib.MatrixFourier.trace_fourierMat`,
  `Cslib.MatrixFourier.commute_fourierMat_of_isConjInvariant`: trace extraction and class-function
  centrality.
* `Cslib.MatrixFourier.groupAlgebraOfFun_groupConv`,
  `Cslib.MatrixFourier.fourierMat_eq_monoidAlgebra_lift`,
  `Cslib.MatrixFourier.fourierEnd_eq_asAlgebraHom`, `Cslib.MatrixFourier.fourierEnd_groupConv`,
  `Cslib.MatrixFourier.fourierMat_matrixRepOfBasis`,
  `Cslib.MatrixFourier.trace_matrixRepOfBasis`,
  `Cslib.MatrixFourier.fourierEnd_classFunction_eq_smul_id`: group-algebra convolution isomorphism,
  `Module.End` Fourier transform, basis bridge, and `finrank End_G(ρ) = 1` Schur scalar collapse
  without algebraic closure.
* `Cslib.MatrixFourier.fourierMat_evalWeightDist`, `Cslib.MatrixFourier.evalWeightDist_mul_prod`,
  `Cslib.MatrixFourier.fourierMat_evalWeightDist_mul_prod`: pushforward weight distribution and
  product-domain matrix Fourier factorization.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib

open Matrix Finset
open scoped BigOperators

/-! ### Section 1: Core matrix Fourier transform, group convolution, and Frobenius norm -/

/-- Finite-group matrix Fourier transform `f̂(ρ) = ∑ g : G, f g • ρ g`. -/
@[expose] def fourierMat {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ} {K : Type*} [Semiring K]
    (ρ : G →* Matrix (Fin d) (Fin d) K) (f : G → K) : Matrix (Fin d) (Fin d) K :=
  ∑ g : G, f g • ρ g

/-- Non-Abelian finite-group convolution `(f * h)(x) = ∑ y : G, f y * h (y⁻¹ * x)`. -/
@[expose] def groupConv {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K]
    (f h : G → K) (x : G) : K :=
  ∑ y : G, f y * h (y⁻¹ * x)

/-- Algebraic Frobenius norm squared `‖M‖_F² = ∑ i, ∑ j, M i j * M i j`. -/
@[expose] def frobNormSq {d : ℕ} {K : Type*} [Semiring K]
    (M : Matrix (Fin d) (Fin d) K) : K :=
  ∑ i : Fin d, ∑ j : Fin d, M i j * M i j

/-- `frobNormSq M = (M * Mᵀ).trace` over any semiring. -/
theorem frobNormSq_eq_trace_mul_transpose {d : ℕ} {K : Type*} [Semiring K]
    (M : Matrix (Fin d) (Fin d) K) :
    frobNormSq M = (M * Mᵀ).trace := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- **Matrix Fourier convolution theorem:** the matrix Fourier transform converts group convolution
into matrix multiplication. -/
theorem fourierMat_groupConv {G : Type*} [Group G] [Fintype G] {d : ℕ} {K : Type*}
    [CommSemiring K] (ρ : G →* Matrix (Fin d) (Fin d) K) (f h : G → K) :
    fourierMat ρ (groupConv f h) = fourierMat ρ f * fourierMat ρ h := by
  simp only [fourierMat, groupConv, Finset.sum_smul]
  rw [Finset.sum_comm, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x => ?_
  simp only [Equiv.coe_mulLeft, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul,
    mul_inv_cancel_left, mul_comm (f y)]

namespace MatrixFourier

/-! ### Section 1b: Group convolution algebra laws and inhomogeneous list convolution -/

/-- Total mass of a convolution equals the product of total masses over any semiring. -/
theorem sum_groupConv {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K]
    (f h : G → K) :
    (∑ z : G, groupConv f h z) = (∑ x : G, f x) * (∑ y : G, h y) := by
  simp only [groupConv]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ => rfl

/-- Left zero annihilation for `groupConv`. -/
@[simp] theorem groupConv_zero_left {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K]
    (h : G → K) : groupConv (0 : G → K) h = 0 := by
  funext x
  simp only [groupConv, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Right zero annihilation for `groupConv`. -/
@[simp] theorem groupConv_zero_right {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K]
    (f : G → K) : groupConv f (0 : G → K) = 0 := by
  funext x
  simp only [groupConv, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Left additivity of `groupConv`. -/
theorem groupConv_add_left {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K]
    (f₁ f₂ h : G → K) :
    groupConv (f₁ + f₂) h = groupConv f₁ h + groupConv f₂ h := by
  funext x
  simp only [groupConv, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `groupConv`. -/
theorem groupConv_add_right {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K]
    (f h₁ h₂ : G → K) :
    groupConv f (h₁ + h₂) = groupConv f h₁ + groupConv f h₂ := by
  funext x
  simp only [groupConv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar linearity of `groupConv` over any semiring. -/
theorem groupConv_smul_left {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K]
    (c : K) (f h : G → K) :
    groupConv (c • f) h = c • groupConv f h := by
  funext x
  simp only [groupConv, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Right scalar linearity of `groupConv` over any commutative semiring. -/
theorem groupConv_smul_right {G : Type*} [Group G] [Fintype G] {K : Type*} [CommSemiring K]
    (c : K) (f h : G → K) :
    groupConv f (c • h) = c • groupConv f h := by
  funext x
  simp only [groupConv, Pi.smul_apply, smul_eq_mul, mul_left_comm (f _), ← Finset.mul_sum]

/-- Associativity of non-Abelian finite-group convolution over any semiring. -/
theorem groupConv_assoc {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K]
    (f g h : G → K) :
    groupConv (groupConv f g) h = groupConv f (groupConv g h) := by
  funext x
  simp only [groupConv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun b => ?_
  simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- Point mass at `1` is a left identity for `groupConv`. -/
@[simp] theorem groupConv_delta_one_left {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (f : G → K) :
    groupConv (Pi.single (1 : G) (1 : K)) f = f := by
  funext x
  simp only [groupConv]
  rw [Finset.sum_eq_single (1 : G)]
  · simp only [Pi.single_eq_same, one_mul, inv_one]
  · intro y _ hy
    simp only [Pi.single_eq_of_ne hy, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Point mass at `1` is a right identity for `groupConv`. -/
@[simp] theorem groupConv_delta_one_right {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (f : G → K) :
    groupConv f (Pi.single (1 : G) (1 : K)) = f := by
  funext x
  simp only [groupConv]
  rw [Finset.sum_eq_single x]
  · simp only [inv_mul_cancel, Pi.single_eq_same, mul_one]
  · intro y _ hy
    have hne : y⁻¹ * x ≠ 1 := fun h => hy (inv_mul_eq_one.mp h)
    simp only [Pi.single_eq_of_ne hne, mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- Convolution of two Dirac point masses shifts by group multiplication. -/
theorem groupConv_single_mul_single {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (a b : G) (c₁ c₂ : K) :
    groupConv (Pi.single a c₁) (Pi.single b c₂) = Pi.single (a * b) (c₁ * c₂) := by
  funext x
  simp only [groupConv]
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same]
    by_cases h : x = a * b
    · subst h
      simp only [inv_mul_cancel_left, Pi.single_eq_same]
    · have hne : a⁻¹ * x ≠ b := fun hb => h (eq_mul_of_inv_mul_eq hb)
      simp only [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne, mul_zero]
  · intro y _ hy
    simp only [Pi.single_eq_of_ne hy, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Reversal `g ↦ f g⁻¹` is an anti-automorphism for `groupConv` over any commutative semiring. -/
theorem groupConv_rev {G : Type*} [Group G] [Fintype G] {K : Type*} [CommSemiring K]
    (f h : G → K) (x : G) :
    groupConv f h x⁻¹ = groupConv (fun y => h y⁻¹) (fun y => f y⁻¹) x := by
  simp only [groupConv]
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => ?_
  simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_left, mul_comm]

/-- Any conjugacy-invariant (class) function commutes with every function under `groupConv`. -/
theorem groupConv_comm_of_isConjInvariant {G : Type*} [Group G] [Fintype G] {K : Type*}
    [CommSemiring K] (f h : G → K) (hf : ∀ g x : G, f (g * x * g⁻¹) = f x) :
    groupConv f h = groupConv h f := by
  funext x
  simp only [groupConv]
  symm
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft x)) _ _ fun z => ?_
  have hconj : f (x * z⁻¹) = f (z⁻¹ * x) := by
    have h1 := hf x⁻¹ (x * z⁻¹)
    simpa only [mul_assoc, inv_mul_cancel_left, inv_inv] using h1.symm
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, _root_.mul_inv_rev, inv_inv,
    mul_assoc, inv_mul_cancel, mul_one, hconj, mul_comm (h z)]

/-- Iterated non-Abelian group convolution of an inhomogeneous list of functions `List (G → K)`. -/
@[expose] def groupConvList {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] : List (G → K) → (G → K)
  | [] => Pi.single 1 1
  | f :: fs => groupConv f (groupConvList fs)

/-- Empty list convolution equals the identity point mass `Pi.single 1 1`. -/
@[simp] theorem groupConvList_nil {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] :
    groupConvList ([] : List (G → K)) = Pi.single 1 1 := rfl

/-- Recursive step of `groupConvList`. -/
@[simp] theorem groupConvList_cons {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (f : G → K) (fs : List (G → K)) :
    groupConvList (f :: fs) = groupConv f (groupConvList fs) := rfl

/-- Singleton list convolution returns its sole element. -/
theorem groupConvList_singleton {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (f : G → K) :
    groupConvList [f] = f := by
  simp only [groupConvList_cons, groupConvList_nil, groupConv_delta_one_right]

/-- Iterated list convolution converts list concatenation into `groupConv`. -/
theorem groupConvList_append {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (fs gs : List (G → K)) :
    groupConvList (fs ++ gs) = groupConv (groupConvList fs) (groupConvList gs) := by
  induction fs with
  | nil => simp only [List.nil_append, groupConvList_nil, groupConv_delta_one_left]
  | cons f fs ih => simp only [List.cons_append, groupConvList_cons, ih, groupConv_assoc]

/-! ### Section 2: Matrix Fourier transform linearity, equivariance, base-change, and duality -/

/-- Matrix Fourier transform of the zero function is zero. -/
@[simp] theorem fourierMat_zero {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ} {K : Type*}
    [Semiring K] (ρ : G →* Matrix (Fin d) (Fin d) K) :
    fourierMat ρ (0 : G → K) = 0 := by
  simp only [fourierMat, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-- Additivity of `fourierMat`. -/
@[simp] theorem fourierMat_add {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ} {K : Type*}
    [Semiring K] (ρ : G →* Matrix (Fin d) (Fin d) K) (f h : G → K) :
    fourierMat ρ (f + h) = fourierMat ρ f + fourierMat ρ h := by
  simp only [fourierMat, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Subtraction compatibility of `fourierMat`. -/
@[simp] theorem fourierMat_sub {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ} {K : Type*}
    [Ring K] (ρ : G →* Matrix (Fin d) (Fin d) K) (f h : G → K) :
    fourierMat ρ (f - h) = fourierMat ρ f - fourierMat ρ h := by
  simp only [fourierMat, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Negation compatibility of `fourierMat`. -/
@[simp] theorem fourierMat_neg {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ} {K : Type*}
    [Ring K] (ρ : G →* Matrix (Fin d) (Fin d) K) (f : G → K) :
    fourierMat ρ (-f) = -fourierMat ρ f := by
  simp only [fourierMat, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- Scalar linearity of `fourierMat` over any semiring. -/
@[simp] theorem fourierMat_smul {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ} {K : Type*}
    [Semiring K] (ρ : G →* Matrix (Fin d) (Fin d) K) (c : K) (f : G → K) :
    fourierMat ρ (c • f) = c • fourierMat ρ f := by
  simp only [fourierMat, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- Matrix Fourier transform of a scaled Dirac point mass at `g`. -/
@[simp] theorem fourierMat_single {G : Type*} [MulOneClass G] [Fintype G] [DecidableEq G]
    {d : ℕ} {K : Type*} [Semiring K] (ρ : G →* Matrix (Fin d) (Fin d) K) (g : G) (c : K) :
    fourierMat ρ (Pi.single g c) = c • ρ g := by
  simp only [fourierMat]
  rw [Finset.sum_eq_single g]
  · simp only [Pi.single_eq_same]
  · intro x _ hx
    simp only [Pi.single_eq_of_ne hx, zero_smul]
  · intro h; exact absurd (mem_univ _) h

/-- Matrix Fourier transform of the identity point mass `Pi.single 1 1` is the identity matrix. -/
theorem fourierMat_delta_one {G : Type*} [MulOneClass G] [Fintype G] [DecidableEq G]
    {d : ℕ} {K : Type*} [Semiring K] (ρ : G →* Matrix (Fin d) (Fin d) K) :
    fourierMat ρ (Pi.single (1 : G) (1 : K)) = 1 := by
  rw [fourierMat_single, one_smul, map_one]

/-- Iterated inhomogeneous list convolution maps to the ordered matrix product of Fourier
transforms `f̂₁(ρ) * f̂₂(ρ) * ... * f̂ₖ(ρ)`. -/
theorem fourierMat_groupConvList {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} {K : Type*} [CommSemiring K] (ρ : G →* Matrix (Fin d) (Fin d) K)
    (fs : List (G → K)) :
    fourierMat ρ (groupConvList fs) = (fs.map (fourierMat ρ)).prod := by
  induction fs with
  | nil => simp only [groupConvList_nil, fourierMat_delta_one, List.map_nil, List.prod_nil]
  | cons f fs ih =>
      simp only [groupConvList_cons, List.map_cons, List.prod_cons, fourierMat_groupConv, ih]

/-- Base-change functoriality: applying a ring homomorphism entrywise commutes with `fourierMat`. -/
theorem fourierMat_map_ringHom {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ} {K L : Type*}
    [Semiring K] [Semiring L] (φ : K →+* L)
    (ρ : G →* Matrix (Fin d) (Fin d) K) (f : G → K) :
    φ.mapMatrix (fourierMat ρ f) =
      fourierMat (φ.mapMatrix.toMonoidHom.comp ρ) (fun g => φ (f g)) := by
  ext i j
  simp only [fourierMat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, map_sum, map_mul]

/-- Left-translation equivariance of `fourierMat`. -/
theorem fourierMat_mul_left {G : Type*} [Group G] [Fintype G] {d : ℕ} {K : Type*} [CommSemiring K]
    (ρ : G →* Matrix (Fin d) (Fin d) K) (a : G) (f : G → K) :
    fourierMat ρ (fun x => f (a⁻¹ * x)) = ρ a * fourierMat ρ f := by
  simp only [fourierMat, Matrix.mul_sum, Matrix.mul_smul]
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun x => ?_
  simp only [Equiv.coe_mulLeft, ← map_mul, mul_inv_cancel_left]

/-- Right-translation equivariance of `fourierMat` over any semiring. -/
theorem fourierMat_mul_right {G : Type*} [Group G] [Fintype G] {d : ℕ} {K : Type*} [Semiring K]
    (ρ : G →* Matrix (Fin d) (Fin d) K) (a : G) (f : G → K) :
    fourierMat ρ (fun x => f (x * a⁻¹)) = fourierMat ρ f * ρ a := by
  simp only [fourierMat, Matrix.sum_mul, Matrix.smul_mul]
  refine Fintype.sum_equiv (Equiv.mulRight a⁻¹) _ _ fun x => ?_
  simp only [Equiv.coe_mulRight, ← map_mul, inv_mul_cancel_right]

/-- Matrix Fourier transform of the trivial `d`-dimensional representation. -/
theorem fourierMat_one_rep {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ} {K : Type*} [Semiring K]
    (f : G → K) :
    fourierMat (1 : G →* Matrix (Fin d) (Fin d) K) f =
      (∑ g : G, f g) • (1 : Matrix (Fin d) (Fin d) K) := by
  simp only [fourierMat, MonoidHom.one_apply, Finset.sum_smul]

/-- Conjugation of a matrix representation by an invertible matrix `P : GL_d(K)`. -/
@[expose] def conjMatrixRep {G : Type*} [Monoid G] {d : ℕ} {K : Type*} [CommRing K]
    (P : Matrix.GeneralLinearGroup (Fin d) K) (ρ : G →* Matrix (Fin d) (Fin d) K) :
    G →* Matrix (Fin d) (Fin d) K where
  toFun g := P.val * ρ g * P⁻¹.val
  map_one' := by
    have hinv : P.val * P⁻¹.val = 1 := by
      have := congrArg Units.val (mul_inv_cancel P)
      simpa only [Units.val_mul, Units.val_one] using this
    rw [map_one, Matrix.mul_one, hinv]
  map_mul' g h := by
    have hinv : P⁻¹.val * P.val = 1 := by
      have := congrArg Units.val (inv_mul_cancel P)
      simpa only [Units.val_mul, Units.val_one] using this
    rw [map_mul]
    calc P.val * (ρ g * ρ h) * P⁻¹.val
        = P.val * ρ g * 1 * ρ h * P⁻¹.val := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = P.val * ρ g * (P⁻¹.val * P.val) * ρ h * P⁻¹.val := by
            rw [hinv]
      _ = (P.val * ρ g * P⁻¹.val) * (P.val * ρ h * P⁻¹.val) := by
            simp only [Matrix.mul_assoc]

/-- Conjugating a representation conjugates its matrix Fourier transform. -/
theorem fourierMat_conj {G : Type*} [Monoid G] [Fintype G] {d : ℕ} {K : Type*} [CommRing K]
    (P : Matrix.GeneralLinearGroup (Fin d) K) (ρ : G →* Matrix (Fin d) (Fin d) K) (f : G → K) :
    fourierMat (conjMatrixRep P ρ) f = P.val * fourierMat ρ f * P⁻¹.val := by
  simp only [fourierMat, conjMatrixRep, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Block-diagonal direct sum of two matrix representations. -/
@[expose] def blockDiagMatrixRep {G : Type*} [Monoid G] {d₁ d₂ : ℕ} {K : Type*} [Semiring K]
    (ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) K) (ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) K) :
    G →* Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) K where
  toFun g := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g))
  map_one' := by
    apply Matrix.ext
    intro i j
    simp only [map_one, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ((finSumFinEquiv.symm).injective h₁) h₂
    · exact absurd (congrArg finSumFinEquiv.symm h₂) h₁
    · rfl
  map_mul' g h := by
    simp only [map_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- The matrix Fourier transform decomposes blockwise on a direct sum of representations. -/
theorem fourierMat_fromBlocks {G : Type*} [Monoid G] [Fintype G] {d₁ d₂ : ℕ} {K : Type*}
    [Semiring K] (ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) K) (ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) K)
    (f : G → K) :
    fourierMat (blockDiagMatrixRep ρ₁ ρ₂) f =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (fourierMat ρ₁ f) 0 0 (fourierMat ρ₂ f)) := by
  apply Matrix.ext
  intro i j
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rcases i' with i' | i' <;> rcases j' with j' | j' <;>
    simp only [fourierMat, blockDiagMatrixRep, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Shared intertwining identity `H * ρ g = op (ρ g⁻¹) * H` deduced from
`op (ρ g) * H * ρ g = H`. -/
private theorem mul_eq_op_mul_of_inv {G : Type*} [Group G] {d : ℕ} {K : Type*} [Semiring K]
    (op : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K)
    (ρ : G →* Matrix (Fin d) (Fin d) K) (H : Matrix (Fin d) (Fin d) K)
    (hH : ∀ g : G, op (ρ g) * H * ρ g = H) (g : G) :
    H * ρ g = op (ρ g⁻¹) * H := by
  calc H * ρ g
      = (op (ρ g⁻¹) * H * ρ g⁻¹) * ρ g := by rw [hH g⁻¹]
    _ = op (ρ g⁻¹) * H * (ρ g⁻¹ * ρ g) := by simp only [Matrix.mul_assoc]
    _ = op (ρ g⁻¹) * H := by rw [← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]

/-- General bilinear-form invariance duality: if `(ρ g)ᵀ * H * ρ g = H` for all `g`, then
`H * fourierMat ρ (fun g => f g⁻¹) = (fourierMat ρ f)ᵀ * H`. -/
theorem mul_fourierMat_rev_of_bilin_inv {G : Type*} [Group G] [Fintype G] {d : ℕ} {K : Type*}
    [CommSemiring K] (ρ : G →* Matrix (Fin d) (Fin d) K) (H : Matrix (Fin d) (Fin d) K)
    (hH : ∀ g : G, (ρ g)ᵀ * H * ρ g = H) (f : G → K) :
    H * fourierMat ρ (fun g => f g⁻¹) = (fourierMat ρ f)ᵀ * H := by
  simp only [fourierMat, Matrix.mul_sum, Matrix.mul_smul, Matrix.transpose_sum,
    Matrix.transpose_smul, Matrix.sum_mul, Matrix.smul_mul]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by
    simp only [Equiv.inv_apply, mul_eq_op_mul_of_inv Matrix.transpose ρ H hH g]

/-- Orthogonal reversal duality: if `∀ g, ρ g⁻¹ = (ρ g)ᵀ`, then `f̃` maps to `(f̂(ρ))ᵀ`. -/
theorem fourierMat_rev_transpose {G : Type*} [Group G] [Fintype G] {d : ℕ} {K : Type*}
    [CommSemiring K] (ρ : G →* Matrix (Fin d) (Fin d) K)
    (hOrth : ∀ g : G, ρ g⁻¹ = (ρ g)ᵀ) (f : G → K) :
    fourierMat ρ (fun g => f g⁻¹) = (fourierMat ρ f)ᵀ := by
  have hH : ∀ g : G, (ρ g)ᵀ * (1 : Matrix (Fin d) (Fin d) K) * ρ g = 1 := fun g => by
    rw [Matrix.mul_one, ← hOrth g, ← map_mul, inv_mul_cancel, map_one]
  simpa only [Matrix.one_mul, Matrix.mul_one] using mul_fourierMat_rev_of_bilin_inv ρ 1 hH f

/-- General Hermitian/sesquilinear invariance duality over any `[CommSemiring K] [StarRing K]`:
if `(ρ g)ᴴ * H * ρ g = H` for all `g`, then
`H * fourierMat ρ (fun g => star (f g⁻¹)) = (fourierMat ρ f)ᴴ * H`. -/
theorem mul_fourierMat_starRev_of_hermitian_inv {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {K : Type*} [CommSemiring K] [StarRing K] (ρ : G →* Matrix (Fin d) (Fin d) K)
    (H : Matrix (Fin d) (Fin d) K) (hH : ∀ g : G, (ρ g)ᴴ * H * ρ g = H) (f : G → K) :
    H * fourierMat ρ (fun g => star (f g⁻¹)) = (fourierMat ρ f)ᴴ * H := by
  have hconj_sum : (fourierMat ρ f)ᴴ = ∑ g : G, star (f g) • (ρ g)ᴴ := by
    ext i j
    simp only [fourierMat, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, star_sum, star_mul, mul_comm (star (f _))]
  rw [hconj_sum]
  simp only [fourierMat, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by
    simp only [Equiv.inv_apply, mul_eq_op_mul_of_inv Matrix.conjTranspose ρ H hH g]

/-- Unitary star-reversal duality: if `∀ g, ρ g⁻¹ = (ρ g)ᴴ`, then `g ↦ star (f g⁻¹)` maps
to `(f̂(ρ))ᴴ`. -/
theorem fourierMat_starRev_conjTranspose {G : Type*} [Group G] [Fintype G] {d : ℕ} {K : Type*}
    [CommSemiring K] [StarRing K] (ρ : G →* Matrix (Fin d) (Fin d) K)
    (hUnit : ∀ g : G, ρ g⁻¹ = (ρ g)ᴴ) (f : G → K) :
    fourierMat ρ (fun g => star (f g⁻¹)) = (fourierMat ρ f)ᴴ := by
  have hH : ∀ g : G, (ρ g)ᴴ * (1 : Matrix (Fin d) (Fin d) K) * ρ g = 1 := fun g => by
    rw [Matrix.mul_one, ← hUnit g, ← map_mul, inv_mul_cancel, map_one]
  simpa only [Matrix.one_mul, Matrix.mul_one] using
    mul_fourierMat_starRev_of_hermitian_inv ρ 1 hH f

/-- Trace of a matrix Fourier transform equals the weighted character sum. -/
theorem trace_fourierMat {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ} {K : Type*} [Semiring K]
    (ρ : G →* Matrix (Fin d) (Fin d) K) (f : G → K) :
    (fourierMat ρ f).trace = ∑ g : G, f g * (ρ g).trace := by
  simp only [fourierMat, Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The matrix Fourier transform of any conjugacy-invariant function lies in the centralizer of
`ρ(G)`. -/
theorem commute_fourierMat_of_isConjInvariant {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {K : Type*} [CommSemiring K] (ρ : G →* Matrix (Fin d) (Fin d) K) (f : G → K)
    (hf : ∀ g x : G, f (g * x * g⁻¹) = f x) (g : G) :
    ρ g * fourierMat ρ f = fourierMat ρ f * ρ g := by
  have hconj : ρ g * fourierMat ρ f * ρ g⁻¹ = fourierMat ρ f := by
    simp only [fourierMat, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun y => ?_
    change f y • (ρ g * ρ y * ρ g⁻¹) = f (g * y * g⁻¹) • ρ (g * y * g⁻¹)
    rw [hf g y, map_mul, map_mul]
  calc ρ g * fourierMat ρ f
      = (ρ g * fourierMat ρ f * ρ g⁻¹) * ρ g := by
          simp only [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
    _ = fourierMat ρ f * ρ g := by rw [hconj]

/-! ### Section 3: Group-algebra convolution isomorphism and `Representation K G V` -/

/-- Canonical embedding of `f : G → K` into the group/monoid algebra `K[G]`. -/
@[expose] noncomputable def groupAlgebraOfFun (K G : Type*) [Semiring K] [Fintype G]
    (f : G → K) : MonoidAlgebra K G :=
  ∑ g : G, MonoidAlgebra.single g (f g)

/-- Coefficient evaluation of `groupAlgebraOfFun`. -/
@[simp] theorem coeff_groupAlgebraOfFun {K G : Type*} [Semiring K] [Fintype G]
    (f : G → K) (g : G) :
    (groupAlgebraOfFun K G f).coeff g = f g := by
  classical
  simp only [groupAlgebraOfFun, MonoidAlgebra.coeff_sum, FunLike.coe_sum,
    Finset.sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single g]
  · simp only [↓reduceIte]
  · intro x _ hx
    exact ite_eq_right fun h => absurd h.symm hx
  · intro h; exact absurd (mem_univ _) h

/-- `groupAlgebraOfFun` maps `Pi.single 1 1` to `1` in `K[G]`. -/
@[simp] theorem groupAlgebraOfFun_delta_one (K G : Type*) [Semiring K] [One G] [Fintype G]
    [DecidableEq G] :
    groupAlgebraOfFun K G (Pi.single (1 : G) (1 : K)) = 1 := by
  simp only [groupAlgebraOfFun, MonoidAlgebra.one_def]
  rw [Finset.sum_eq_single (1 : G)]
  · simp only [Pi.single_eq_same]
  · intro g _ hg
    simp only [Pi.single_eq_of_ne hg, MonoidAlgebra.single_zero]
  · intro h; exact absurd (mem_univ _) h

/-- `groupAlgebraOfFun` converts `groupConv` into multiplication in `K[G]` over any semiring. -/
theorem groupAlgebraOfFun_groupConv {K G : Type*} [Semiring K] [Group G] [Fintype G]
    (f h : G → K) :
    groupAlgebraOfFun K G (groupConv f h) =
      groupAlgebraOfFun K G f * groupAlgebraOfFun K G h := by
  classical
  refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  change (groupAlgebraOfFun K G (groupConv f h)).coeff x =
    (groupAlgebraOfFun K G f * groupAlgebraOfFun K G h).coeff x
  rw [coeff_groupAlgebraOfFun]
  simp only [groupAlgebraOfFun, groupConv]
  simp_rw [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]
  simp only [MonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (y⁻¹ * x)]
  · simp only [mul_inv_cancel_left, ↓reduceIte]
  · intro z _ hz
    exact ite_eq_right fun heq => absurd (eq_inv_mul_of_mul_eq heq.symm) hz
  · intro hmem; exact absurd (mem_univ _) hmem

/-- `fourierMat ρ f` is the image of `groupAlgebraOfFun K G f` under `MonoidAlgebra.lift`. -/
theorem fourierMat_eq_monoidAlgebra_lift {G : Type*} [Monoid G] [Fintype G] {d : ℕ}
    {K : Type*} [CommSemiring K] (ρ : G →* Matrix (Fin d) (Fin d) K) (f : G → K) :
    fourierMat ρ f =
      MonoidAlgebra.lift K (Matrix (Fin d) (Fin d) K) G ρ (groupAlgebraOfFun K G f) := by
  simp only [fourierMat, groupAlgebraOfFun, map_sum, MonoidAlgebra.lift_single]

/-- Endomorphism Fourier transform `∑ g : G, f g • ρ g` of a Mathlib representation
`ρ : Representation K G V`. -/
@[expose] noncomputable def fourierEnd {K G V : Type*} [CommSemiring K] [Monoid G] [Fintype G]
    [AddCommMonoid V] [Module K V] (ρ : Representation K G V) (f : G → K) : Module.End K V :=
  ∑ g : G, f g • ρ g

/-- `fourierEnd ρ f` agrees with Mathlib's `ρ.asAlgebraHom` evaluated on `groupAlgebraOfFun`. -/
theorem fourierEnd_eq_asAlgebraHom {K G V : Type*} [CommSemiring K] [Monoid G] [Fintype G]
    [AddCommMonoid V] [Module K V] (ρ : Representation K G V) (f : G → K) :
    fourierEnd ρ f = ρ.asAlgebraHom (groupAlgebraOfFun K G f) := by
  simp only [fourierEnd, groupAlgebraOfFun, map_sum, Representation.asAlgebraHom_single]

/-- `fourierEnd` sends `Pi.single 1 1` to the identity endomorphism. -/
@[simp] theorem fourierEnd_delta_one {K G V : Type*} [CommSemiring K] [Monoid G] [Fintype G]
    [DecidableEq G] [AddCommMonoid V] [Module K V] (ρ : Representation K G V) :
    fourierEnd ρ (Pi.single (1 : G) (1 : K)) = 1 := by
  rw [fourierEnd_eq_asAlgebraHom, groupAlgebraOfFun_delta_one, map_one]

/-- `fourierEnd` converts non-Abelian group convolution into composition of endomorphisms. -/
theorem fourierEnd_groupConv {K G V : Type*} [CommSemiring K] [Group G] [Fintype G]
    [AddCommMonoid V] [Module K V] (ρ : Representation K G V) (f h : G → K) :
    fourierEnd ρ (groupConv f h) = fourierEnd ρ f * fourierEnd ρ h := by
  rw [fourierEnd_eq_asAlgebraHom, groupAlgebraOfFun_groupConv, map_mul,
    ← fourierEnd_eq_asAlgebraHom, ← fourierEnd_eq_asAlgebraHom]

/-- Matrix representation associated to a Mathlib representation `ρ : Representation K G V` and a
finite `K`-basis `b`. -/
@[expose] noncomputable def matrixRepOfBasis {K G V : Type*} [CommSemiring K] [Monoid G]
    [AddCommMonoid V] [Module K V] {d : ℕ} (b : Module.Basis (Fin d) K V)
    (ρ : Representation K G V) : G →* Matrix (Fin d) (Fin d) K :=
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ

/-- Matrix representation of `ρ : Representation K G (Fin d → K)` in the standard basis
`Pi.basisFun K (Fin d)`. -/
noncomputable abbrev matrixRepStd {K G : Type*} [CommSemiring K] [Monoid G] {d : ℕ}
    (ρ : Representation K G (Fin d → K)) : G →* Matrix (Fin d) (Fin d) K :=
  matrixRepOfBasis (Pi.basisFun K (Fin d)) ρ

/-- The trace of `matrixRepOfBasis b ρ g` coincides with `ρ.character g`. -/
@[simp] theorem trace_matrixRepOfBasis {K G V : Type*} [Field K] [Monoid G]
    [AddCommGroup V] [Module K V] {d : ℕ} (b : Module.Basis (Fin d) K V)
    (ρ : Representation K G V) (g : G) :
    (matrixRepOfBasis b ρ g).trace = ρ.character g :=
  (LinearMap.trace_eq_matrix_trace K b (ρ g)).symm

/-- Matrix representation Fourier transform equals the `toMatrixAlgEquiv` matrix of
`fourierEnd ρ f`. -/
theorem fourierMat_matrixRepOfBasis {K G V : Type*} [CommSemiring K] [Monoid G] [Fintype G]
    [AddCommMonoid V] [Module K V] {d : ℕ} (b : Module.Basis (Fin d) K V)
    (ρ : Representation K G V) (f : G → K) :
    fourierMat (matrixRepOfBasis b ρ) f = LinearMap.toMatrixAlgEquiv b (fourierEnd ρ f) := by
  simp only [fourierMat, fourierEnd, matrixRepOfBasis, MonoidHom.comp_apply, map_sum, map_smul]
  rfl

/-- **Class-function Schur scalar collapse (no `[IsAlgClosed K]`):** if `f : G → K` is conjugacy
invariant, `Module.finrank K (ρ.IntertwiningMap ρ) = 1`, and `(Module.finrank K V : K) ≠ 0`,
then `fourierEnd ρ f` is the scalar operator `((dim V)⁻¹ * ∑ g, f g * χ_ρ(g)) • 1`. -/
theorem fourierEnd_classFunction_eq_smul_id {K G V : Type*} [Field K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V)
    (hDim : (Module.finrank K V : K) ≠ 0)
    (hEnd : Module.finrank K (ρ.IntertwiningMap ρ) = 1)
    (f : G → K) (hf : ∀ g x : G, f (g * x * g⁻¹) = f x) :
    fourierEnd ρ f =
      ((Module.finrank K V : K)⁻¹ * ∑ g : G, f g * ρ.character g) • (1 : Module.End K V) := by
  have hcomm : ∀ g : G, (fourierEnd ρ f).comp (ρ g) = (ρ g).comp (fourierEnd ρ f) := fun g => by
    have hconj : ρ g * fourierEnd ρ f * ρ g⁻¹ = fourierEnd ρ f := by
      simp only [fourierEnd, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, mul_assoc, ← map_mul]
      refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun y => ?_
      change f y • ρ (g * (y * g⁻¹)) = f (g * y * g⁻¹) • ρ (g * y * g⁻¹)
      rw [hf g y, mul_assoc]
    have hmul : ρ g * fourierEnd ρ f = fourierEnd ρ f * ρ g := by
      calc ρ g * fourierEnd ρ f
          = (ρ g * fourierEnd ρ f) * (ρ g⁻¹ * ρ g) := by
              rw [← map_mul, inv_mul_cancel, map_one, mul_one]
        _ = (ρ g * fourierEnd ρ f * ρ g⁻¹) * ρ g := by simp only [mul_assoc]
        _ = fourierEnd ρ f * ρ g := by rw [hconj]
    exact hmul.symm
  let T : ρ.IntertwiningMap ρ := ⟨fourierEnd ρ f, hcomm⟩
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, ne_eq, not_true_eq_false] at hDim
  have hid_ne : Representation.IntertwiningMap.id ρ ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv0 : (Representation.IntertwiningMap.id ρ) v = (0 : V) := by
      rw [h0, Representation.IntertwiningMap.coe_zero, Pi.zero_apply]
    exact hv (by simpa only [Representation.IntertwiningMap.id_apply] using hv0)
  obtain ⟨u, _, hu⟩ := _root_.finrank_eq_one_iff'.mp hEnd
  obtain ⟨c0, hc0⟩ := hu (Representation.IntertwiningMap.id ρ)
  obtain ⟨cT, hcT⟩ := hu T
  have hc0_ne : c0 ≠ 0 := fun h0 => hid_ne (by rw [← hc0, h0, zero_smul])
  let c : K := cT * c0⁻¹
  have hT_eq : T = c • Representation.IntertwiningMap.id ρ := by
    calc T = cT • u := hcT.symm
      _ = (cT * c0⁻¹) • (c0 • u) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc0_ne, mul_one]
      _ = c • Representation.IntertwiningMap.id ρ := by rw [hc0]
  have hlin : fourierEnd ρ f = c • (1 : Module.End K V) :=
    congrArg Representation.IntertwiningMap.toLinearMap hT_eq
  have htr : LinearMap.trace K V (fourierEnd ρ f) = c * (Module.finrank K V : K) := by
    rw [hlin, map_smul, LinearMap.trace_one, smul_eq_mul]
  have htr_sum : LinearMap.trace K V (fourierEnd ρ f) = ∑ g : G, f g * ρ.character g := by
    simp only [fourierEnd, map_sum, map_smul, smul_eq_mul, Representation.character]
  have hc_val : c = (Module.finrank K V : K)⁻¹ * ∑ g : G, f g * ρ.character g := by
    rw [← htr_sum, htr, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hDim, one_mul]
  rw [hlin, hc_val]

/-! ### Section 4: Pushforward weight distributions and product-domain convolution -/

/-- Pushforward weight distribution of `eval : X → G` on a finite domain `X`. -/
@[expose] def evalWeightDist {X G K : Type*} [Fintype X] [DecidableEq G] [Semiring K]
    (w : X → K) (eval : X → G) (g : G) : K :=
  ∑ x : X, if eval x = g then w x else 0

/-- Total mass of `evalWeightDist w eval` equals `∑ x, w x`. -/
theorem sum_evalWeightDist {X G K : Type*} [Fintype X] [Fintype G] [DecidableEq G] [Semiring K]
    (w : X → K) (eval : X → G) :
    (∑ g : G, evalWeightDist w eval g) = ∑ x : X, w x := by
  simp only [evalWeightDist]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (eval x)]
  · simp only [↓reduceIte]
  · intro g _ hg
    exact ite_eq_right fun h => absurd h.symm hg
  · intro h; exact absurd (mem_univ _) h

/-- Subset-indicator sum of `evalWeightDist w eval` equals the weighted accepting sum over `X`. -/
theorem sum_evalWeightDist_indicator {X G K : Type*} [Fintype X] [DecidableEq G] [Semiring K]
    (w : X → K) (eval : X → G) (S : Finset G) :
    (∑ g ∈ S, evalWeightDist w eval g) = ∑ x : X, if eval x ∈ S then w x else 0 := by
  simp only [evalWeightDist]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : eval x ∈ S
  · rw [Finset.sum_eq_single (eval x)]
    · simp only [hx, ↓reduceIte]
    · intro g _ hg
      exact ite_eq_right fun h => absurd h.symm hg
    · intro h; exact absurd hx h
  · rw [ite_eq_right (fun h => absurd h hx)]
    refine Finset.sum_eq_zero fun g hg => ite_eq_right fun heq => ?_
    subst heq
    exact hx hg

/-- The matrix Fourier transform of `evalWeightDist w eval` equals the weighted sum of
`ρ (eval x)`. -/
theorem fourierMat_evalWeightDist {X G : Type*} [Fintype X] [MulOneClass G] [Fintype G]
    [DecidableEq G] {d : ℕ} {K : Type*} [Semiring K]
    (ρ : G →* Matrix (Fin d) (Fin d) K) (w : X → K) (eval : X → G) :
    fourierMat ρ (evalWeightDist w eval) = ∑ x : X, w x • ρ (eval x) := by
  simp only [fourierMat, evalWeightDist, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (eval x)]
  · simp only [↓reduceIte]
  · intro g _ hg
    simp only [ite_eq_right (fun h : eval x = g => absurd h.symm hg), zero_smul]
  · intro h; exact absurd (mem_univ _) h

/-- Product-domain group multiplication maps product weights to group convolution `groupConv`. -/
theorem evalWeightDist_mul_prod {X₁ X₂ G K : Type*} [Fintype X₁] [Fintype X₂]
    [Group G] [Fintype G] [DecidableEq G] [Semiring K]
    (w₁ : X₁ → K) (w₂ : X₂ → K) (eval₁ : X₁ → G) (eval₂ : X₂ → G) :
    evalWeightDist (fun p : X₁ × X₂ => w₁ p.1 * w₂ p.2)
        (fun p : X₁ × X₂ => eval₁ p.1 * eval₂ p.2) =
      groupConv (evalWeightDist w₁ eval₁) (evalWeightDist w₂ eval₂) := by
  funext g
  simp only [evalWeightDist, groupConv, Fintype.sum_prod_type]
  symm
  calc ∑ y : G, (∑ x₁ : X₁, if eval₁ x₁ = y then w₁ x₁ else 0) *
        (∑ x₂ : X₂, if eval₂ x₂ = y⁻¹ * g then w₂ x₂ else 0)
      = ∑ y : G, ∑ x₁ : X₁, ∑ x₂ : X₂,
          (if eval₁ x₁ = y then w₁ x₁ else 0) *
            (if eval₂ x₂ = y⁻¹ * g then w₂ x₂ else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : G,
          (if eval₁ x₁ = y then w₁ x₁ else 0) *
            (if eval₂ x₂ = y⁻¹ * g then w₂ x₂ else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
    _ = ∑ x₁ : X₁, ∑ x₂ : X₂,
          if eval₁ x₁ * eval₂ x₂ = g then w₁ x₁ * w₂ x₂ else 0 := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single (eval₁ x₁)]
          · by_cases h : eval₁ x₁ * eval₂ x₂ = g
            · have h2 : eval₂ x₂ = (eval₁ x₁)⁻¹ * g := eq_inv_mul_of_mul_eq h
              simp only [h2, mul_inv_cancel_left, ↓reduceIte]
            · have h2 : eval₂ x₂ ≠ (eval₁ x₁)⁻¹ * g := fun heq => h (mul_eq_of_eq_inv_mul heq)
              simp only [ite_eq_right (fun heq => absurd heq h),
                ite_eq_right (fun heq => absurd heq h2), mul_zero]
          · intro y _ hy
            simp only [ite_eq_right (fun (heq : eval₁ x₁ = y) => absurd heq.symm hy), zero_mul]
          · intro h; exact absurd (mem_univ _) h

/-- Product-domain matrix Fourier factorization: independent factor evaluations multiply in
matrix Fourier space. -/
theorem fourierMat_evalWeightDist_mul_prod {X₁ X₂ G : Type*} [Fintype X₁] [Fintype X₂]
    [Group G] [Fintype G] [DecidableEq G] {d : ℕ} {K : Type*} [CommSemiring K]
    (ρ : G →* Matrix (Fin d) (Fin d) K)
    (w₁ : X₁ → K) (w₂ : X₂ → K) (eval₁ : X₁ → G) (eval₂ : X₂ → G) :
    fourierMat ρ (evalWeightDist (fun p : X₁ × X₂ => w₁ p.1 * w₂ p.2)
        (fun p : X₁ × X₂ => eval₁ p.1 * eval₂ p.2)) =
      fourierMat ρ (evalWeightDist w₁ eval₁) * fourierMat ρ (evalWeightDist w₂ eval₂) := by
  rw [evalWeightDist_mul_prod, fourierMat_groupConv]

end MatrixFourier

end Cslib
