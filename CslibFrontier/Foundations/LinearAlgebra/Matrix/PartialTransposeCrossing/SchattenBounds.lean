/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.Triality
public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frobenius and Schatten-`∞` Crossing Lower Bounds and Projector Saturation

This module develops the real and complex (`[RCLike 𝕜]`) metric lower bounds for partial-transpose
crossing decompositions `X + partialTransposeRight Y = 1` with `X.rank ≤ RA`, `Y.rank ≤ RB`:

* **Trace–norm inequalities**: for any square matrix `A` over `ℝ` or `ℂ`,
  `‖A.trace‖ ≤ A.rank * opNorm A` (`norm_trace_le_rank_mul_opNorm`) and
  `‖A.trace‖ ^ 2 ≤ A.rank * frobSq A` (`norm_trace_sq_le_rank_mul_frobSq`).
* **Operator-norm (Schatten-`∞`) lower bounds**:
  `dX * dY ≤ RA * opNorm X + RB * opNorm Y ≤ max RA RB * (opNorm X + opNorm Y)`
  (`mul_le_rank_mul_opNorm_add`, `mul_le_max_mul_opNorm_add`).
* **Frobenius lower bound and exact saturation characterization**:
  `(dX * dY) ^ 2 ≤ (RA + RB) * (frobSq X + frobSq Y)` (`sq_mul_le_add_mul_frobSq_add`), with
  equality (for `0 < dX`, `0 < dY`) if and only if `X` and `Y` are `((dX * dY) / (RA + RB))` times
  Hermitian orthogonal projectors of ranks `RA` and `RB` (`sq_mul_eq_add_mul_frobSq_add_iff`).
* **Scaled orthogonal outer-product families**: `scaledOrthogonalOuterSum_props` packages all
  spectral, rank, trace, Frobenius, and operator-norm identities for sums of orthogonal rank-one
  outer products into the `Prop`-valued structure `IsScaledProjectorSpec`.

## Main definitions

* `Cslib.Matrix.PartialTransposeCrossing.frobSq`: squared Frobenius (Hilbert–Schmidt) norm.
* `Cslib.Matrix.PartialTransposeCrossing.opNorm`: Euclidean operator (Schatten-`∞`) norm.
* `Cslib.Matrix.PartialTransposeCrossing.IsHermitianProjector`: predicate that a square matrix is a
  Hermitian idempotent of a given rank.
* `Cslib.Matrix.PartialTransposeCrossing.scaledOrthogonalOuterSum`: scaled sum of rank-one
  Hermitian outer products `(s : 𝕜) • ∑ a, vecMulVec (v a) (star (v a))`.
* `Cslib.Matrix.PartialTransposeCrossing.IsScaledProjectorSpec`: bundled PSD, Hermiticity,
  scaled-idempotence, trace, Frobenius, rank, and operator-norm specification.

## Main results

* `Cslib.Matrix.PartialTransposeCrossing.norm_trace_le_rank_mul_opNorm`,
  `Cslib.Matrix.PartialTransposeCrossing.norm_trace_sq_le_rank_mul_frobSq`:
  trace–operator-norm and trace–Frobenius Cauchy–Schwarz inequalities.
* `Cslib.Matrix.PartialTransposeCrossing.mul_le_rank_mul_opNorm_add`,
  `Cslib.Matrix.PartialTransposeCrossing.mul_le_max_mul_opNorm_add`:
  asymmetric and symmetric Schatten-`∞` crossing lower bounds.
* `Cslib.Matrix.PartialTransposeCrossing.sq_mul_le_add_mul_frobSq_add`,
  `Cslib.Matrix.PartialTransposeCrossing.sq_mul_eq_add_mul_frobSq_add_iff`:
  Frobenius lower bound and exact Hermitian-projector saturation characterization.
* `Cslib.Matrix.PartialTransposeCrossing.scaledOrthogonalOuterSum_props`:
  exact spectral specification of scaled orthogonal outer-product sums.

## Implementation notes

Trace and Frobenius norms are evaluated in an orthonormal basis of `EuclideanSpace 𝕜 ι` adapted to
`range A.toEuclideanLin ⊕ (range A.toEuclideanLin)ᗮ`, keeping proofs uniform over `ℝ` and `ℂ` via
`[RCLike 𝕜]`. Bundled `Prop`-valued structures (`IsHermitianProjector`, `IsScaledProjectorSpec`)
replace nested conjunction tuples so saturation proofs project fields by name.
-/

public section

namespace Cslib.Matrix.PartialTransposeCrossing

open Finset
open scoped BigOperators ComplexOrder _root_.Matrix

/-! ### Section 1: Frobenius norm, operator norm, and projector predicates -/

section Norms

variable {ι κ 𝕜 : Type*} [RCLike 𝕜]

/-- Squared Frobenius (Hilbert–Schmidt) norm `∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
@[expose] noncomputable def frobSq [Fintype ι] [Fintype κ] (A : Matrix ι κ 𝕜) : ℝ :=
  ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2

/-- Euclidean operator norm (Schatten-`∞` norm) `‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖`. -/
@[expose] noncomputable def opNorm [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖

/-- Scaled sum of rank-one Hermitian outer products
`(s : 𝕜) • ∑ a : Fin r, vecMulVec (v a) (star (v a))`. -/
@[expose] def scaledOrthogonalOuterSum {r : ℕ} (s : ℝ) (v : Fin r → ι → 𝕜) : Matrix ι ι 𝕜 :=
  (s : 𝕜) • ∑ a : Fin r, Matrix.vecMulVec (v a) (star (v a))

@[simp] theorem scaledOrthogonalOuterSum_apply {r : ℕ} (s : ℝ) (v : Fin r → ι → 𝕜) (x y : ι) :
    scaledOrthogonalOuterSum s v x y = (s : 𝕜) * ∑ a : Fin r, v a x * star (v a y) := by
  simp only [scaledOrthogonalOuterSum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]

/-- A square matrix `P` over `ℝ` or `ℂ` is a Hermitian orthogonal projector of rank `r` when
`Pᴴ = P`, `P * P = P`, and `P.rank = r`. -/
structure IsHermitianProjector [Fintype ι] (P : Matrix ι ι 𝕜) (r : ℕ) : Prop where
  /-- `P` is Hermitian (`Pᴴ = P`). -/
  isHermitian : P.IsHermitian
  /-- `P` is idempotent (`P * P = P`). -/
  mul_self : P * P = P
  /-- `P` has matrix rank `r`. -/
  rank_eq : P.rank = r

/-- Spectral, rank, trace, Frobenius, and operator-norm specification of a positive-semidefinite
matrix `M` equal to `μ` times a rank-`r` Hermitian orthogonal projector. -/
structure IsScaledProjectorSpec [Fintype ι] [DecidableEq ι] (M : Matrix ι ι 𝕜) (r : ℕ) (μ : ℝ) :
    Prop where
  /-- `M` is positive semidefinite. -/
  posSemidef : M.PosSemidef
  /-- `M` is Hermitian. -/
  isHermitian : M.IsHermitian
  /-- `M` satisfies the scaled-idempotent equation `M * M = μ • M`. -/
  mul_self : M * M = (μ : 𝕜) • M
  /-- `M.trace = r * μ`. -/
  trace_eq : M.trace = (((r : ℝ) * μ : ℝ) : 𝕜)
  /-- `frobSq M = r * μ ^ 2`. -/
  frobSq_eq : frobSq M = (r : ℝ) * μ ^ 2
  /-- `M` has matrix rank `r`. -/
  rank_eq : M.rank = r
  /-- When `0 < r`, the Euclidean operator norm of `M` equals `μ`. -/
  opNorm_eq : 0 < r → opNorm M = μ

theorem frobSq_nonneg [Fintype ι] [Fintype κ] (A : Matrix ι κ 𝕜) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem opNorm_nonneg [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    0 ≤ opNorm A :=
  norm_nonneg _

theorem frobSq_eq_zero_iff [Fintype ι] [Fintype κ] (A : Matrix ι κ 𝕜) :
    frobSq A = 0 ↔ A = 0 := by
  rw [← Matrix.ext_iff]
  simp [frobSq, Finset.sum_eq_zero_iff_of_nonneg, sq_nonneg, Finset.sum_nonneg]

theorem frobSq_eq_re_trace_conjTranspose_mul_self [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) :
    frobSq A = RCLike.re (Aᴴ * A).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum, ← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact Finset.sum_comm

end Norms

/-! ### Section 2: Orthonormal-basis trace and Frobenius inequalities -/

section TraceInequalities

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Trace of `A : Matrix ι ι 𝕜` equals `∑ k, inner 𝕜 (b k) (A.toEuclideanLin (b k))` for any
orthonormal basis `b` of `EuclideanSpace 𝕜 ι`. -/
private theorem trace_eq_sum_inner_orthonormalBasis [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α]
    (b : OrthonormalBasis α 𝕜 (EuclideanSpace 𝕜 ι)) (A : Matrix ι ι 𝕜) :
    A.trace = ∑ k : α, inner 𝕜 (b k) (A.toEuclideanLin (b k)) := by
  classical
  have h1 : A.trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 ι) A.toEuclideanLin := by
    rw [show A.toEuclideanLin = Matrix.toLin (EuclideanSpace.basisFun ι 𝕜).toBasis
        (EuclideanSpace.basisFun ι 𝕜).toBasis A from
      congrFun (congrArg DFunLike.coe Matrix.toEuclideanLin_eq_toLin_orthonormal) A,
      LinearMap.trace_eq_matrix_trace 𝕜 (EuclideanSpace.basisFun ι 𝕜).toBasis,
      LinearMap.toMatrix_toLin]
  rw [h1, LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

/-- Squared Frobenius norm equals `∑ k, ‖A.toEuclideanLin (b k)‖ ^ 2` for any orthonormal
basis `b`. -/
private theorem frobSq_eq_sum_norm_sq_orthonormalBasis [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α]
    (b : OrthonormalBasis α 𝕜 (EuclideanSpace 𝕜 ι)) (A : Matrix ι ι 𝕜) :
    frobSq A = ∑ k : α, ‖A.toEuclideanLin (b k)‖ ^ 2 := by
  classical
  rw [frobSq_eq_re_trace_conjTranspose_mul_self, trace_eq_sum_inner_orthonormalBasis b, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (Aᴴ * A).toEuclideanLin (b k) = Aᴴ.toEuclideanLin (A.toEuclideanLin (b k)) from
      WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec (b k).ofLp Aᴴ A).symm,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq]

/-- Helper constructing an orthonormal basis of `range A.toEuclideanLin` together with the
restricted trace identity and Frobenius-norm lower bound via `range A ⊕ (range A)ᗮ`. -/
private theorem exists_orthonormalBasis_range [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    ∃ b₁ : OrthonormalBasis (Fin A.rank) 𝕜 (LinearMap.range A.toEuclideanLin),
      A.trace = ∑ i : Fin A.rank, inner 𝕜 (b₁ i : EuclideanSpace 𝕜 ι) (A.toEuclideanLin (b₁ i)) ∧
      ∑ i : Fin A.rank, ‖A.toEuclideanLin (b₁ i)‖ ^ 2 ≤ frobSq A := by
  set S := LinearMap.range A.toEuclideanLin
  have hrank : Module.finrank 𝕜 S = A.rank := by
    set e : (ι → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 ι := (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
    have hcomp : A.toEuclideanLin = e.toLinearMap.comp (A.mulVecLin.comp e.symm.toLinearMap) :=
      LinearMap.ext fun _ => rfl
    rw [show S = (LinearMap.range A.mulVecLin).map e.toLinearMap by
        rw [show S = LinearMap.range A.toEuclideanLin from rfl, hcomp, LinearMap.range_comp,
          LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.symm)],
      LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin]
  set b₁ := (stdOrthonormalBasis 𝕜 S).reindex (finCongr hrank)
  set b₂ := stdOrthonormalBasis 𝕜 Sᗮ
  set v : Fin A.rank ⊕ Fin (Module.finrank 𝕜 Sᗮ) → EuclideanSpace 𝕜 ι :=
    Sum.elim (fun i => (b₁ i : EuclideanSpace 𝕜 ι)) (fun j => (b₂ j : EuclideanSpace 𝕜 ι))
  have horth : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simpa only [v, Sum.elim_inl, Sum.inl.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp b₁.orthonormal i i'
    · simpa only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte] using
        Submodule.inner_right_of_mem_orthogonal (b₁ i).property (b₂ j').property
    · simpa only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte] using
        Submodule.inner_left_of_mem_orthogonal (b₁ i').property (b₂ j).property
    · simpa only [v, Sum.elim_inr, Sum.inr.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp b₂.orthonormal j j'
  have hspan : ⊤ ≤ Submodule.span 𝕜 (Set.range v) :=
    (Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, ← hrank, Submodule.finrank_add_finrank_orthogonal]).ge
  set b := (Module.Basis.mk horth.linearIndependent hspan).toOrthonormalBasis
    (by simpa only [Module.Basis.coe_mk] using horth)
  have hb : ∀ x, b x = v x := fun x => by
    simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk]
  refine ⟨b₁, ?_, ?_⟩
  · rw [trace_eq_sum_inner_orthonormalBasis b, Fintype.sum_sum_type]
    simp only [hb, v, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_zero fun j _ =>
        Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) (b₂ j).property,
      add_zero]
  · rw [frobSq_eq_sum_norm_sq_orthonormalBasis b, Fintype.sum_sum_type]
    simp only [hb, v, Sum.elim_inl]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Trace–operator-norm inequality**: `‖A.trace‖ ≤ A.rank * opNorm A` for any square matrix
over `ℝ` or `ℂ`. -/
theorem norm_trace_le_rank_mul_opNorm [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    ‖A.trace‖ ≤ (A.rank : ℝ) * opNorm A := by
  obtain ⟨b₁, htr, _⟩ := exists_orthonormalBasis_range A
  rw [htr]
  calc ‖∑ i : Fin A.rank, inner 𝕜 (b₁ i : EuclideanSpace 𝕜 ι) (A.toEuclideanLin (b₁ i))‖
      ≤ ∑ i : Fin A.rank, ‖inner 𝕜 (b₁ i : EuclideanSpace 𝕜 ι) (A.toEuclideanLin (b₁ i))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin A.rank, opNorm A := Finset.sum_le_sum fun i _ => by
        calc ‖inner 𝕜 (b₁ i : EuclideanSpace 𝕜 ι) (A.toEuclideanLin (b₁ i))‖
            ≤ ‖(b₁ i : EuclideanSpace 𝕜 ι)‖ * ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) A) (b₁ i)‖ :=
              norm_inner_le_norm _ _
          _ ≤ ‖(b₁ i : EuclideanSpace 𝕜 ι)‖ * (opNorm A * ‖(b₁ i : EuclideanSpace 𝕜 ι)‖) := by
              gcongr
              exact (Matrix.toEuclideanCLM (𝕜 := 𝕜) A).le_opNorm _
          _ = opNorm A := by
              rw [Submodule.norm_coe, b₁.orthonormal.1 i]
              ring
    _ = (A.rank : ℝ) * opNorm A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Trace–Frobenius Cauchy–Schwarz inequality**: `‖A.trace‖ ^ 2 ≤ A.rank * frobSq A` for any
square matrix over `ℝ` or `ℂ`. -/
theorem norm_trace_sq_le_rank_mul_frobSq [Fintype ι] (A : Matrix ι ι 𝕜) :
    ‖A.trace‖ ^ 2 ≤ (A.rank : ℝ) * frobSq A := by
  classical
  obtain ⟨b₁, htr, hfrob⟩ := exists_orthonormalBasis_range A
  rw [htr]
  calc ‖∑ i : Fin A.rank, inner 𝕜 (b₁ i : EuclideanSpace 𝕜 ι) (A.toEuclideanLin (b₁ i))‖ ^ 2
      ≤ (∑ i : Fin A.rank, ‖inner 𝕜 (b₁ i : EuclideanSpace 𝕜 ι) (A.toEuclideanLin (b₁ i))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (A.rank : ℝ) * ∑ i : Fin A.rank,
          ‖inner 𝕜 (b₁ i : EuclideanSpace 𝕜 ι) (A.toEuclideanLin (b₁ i))‖ ^ 2 := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun i : Fin A.rank =>
              ‖inner 𝕜 (b₁ i : EuclideanSpace 𝕜 ι) (A.toEuclideanLin (b₁ i))‖)
    _ ≤ (A.rank : ℝ) * ∑ i : Fin A.rank, ‖A.toEuclideanLin (b₁ i)‖ ^ 2 := by
        gcongr with i _
        simpa only [Submodule.norm_coe, b₁.orthonormal.1 i, one_mul] using
          norm_inner_le_norm (𝕜 := 𝕜) (b₁ i : EuclideanSpace 𝕜 ι) (A.toEuclideanLin (b₁ i))
    _ ≤ (A.rank : ℝ) * frobSq A := by gcongr

/-- Monotone rank bound `‖A.trace‖ ^ 2 ≤ R * frobSq A` from `A.rank ≤ R`. -/
private theorem norm_trace_sq_le_of_rank_le [Fintype ι] {R : ℕ}
    {A : Matrix ι ι 𝕜} (hA : A.rank ≤ R) :
    ‖A.trace‖ ^ 2 ≤ (R : ℝ) * frobSq A :=
  (norm_trace_sq_le_rank_mul_frobSq A).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (frobSq_nonneg A))

end TraceInequalities

/-! ### Section 3: Crossing lower bounds and scaled orthogonal outer sums -/

section CrossingBounds

variable {𝕜 : Type*} [RCLike 𝕜] {dX dY RA RB : ℕ}

/-- Trace identity for `X + partialTransposeRight Y = 1`: `X.trace + Y.trace = dX * dY`. -/
theorem trace_add_trace_of_partialTranspose_eq_one
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hEq : X + partialTransposeRight Y = 1) :
    X.trace + Y.trace = ((dX * dY : ℕ) : 𝕜) := by
  simpa only [Matrix.trace_add, partialTransposeRight_trace, Matrix.trace_one, Fintype.card_prod,
    Fintype.card_fin] using congrArg Matrix.trace hEq

/-- Triangle-inequality bound `dX * dY ≤ ‖X.trace‖ + ‖Y.trace‖` from `X + Y^{T₂} = 1`. -/
private theorem mul_le_norm_trace_add_norm_trace
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ≤ ‖X.trace‖ + ‖Y.trace‖ := by
  rw [← RCLike.norm_natCast (K := 𝕜), ← trace_add_trace_of_partialTranspose_eq_one hEq]
  exact norm_add_le _ _

/-- **Asymmetric operator-norm (Schatten-`∞`) lower bound**:
if `X + partialTransposeRight Y = 1` over `ℝ` or `ℂ` with `X.rank ≤ RA`, `Y.rank ≤ RB`, then
`dX * dY ≤ RA * opNorm X + RB * opNorm Y`. -/
theorem mul_le_rank_mul_opNorm_add
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ≤ (RA : ℝ) * opNorm X + (RB : ℝ) * opNorm Y := by
  have := opNorm_nonneg X
  have := opNorm_nonneg Y
  calc ((dX * dY : ℕ) : ℝ) ≤ ‖X.trace‖ + ‖Y.trace‖ := mul_le_norm_trace_add_norm_trace hEq
    _ ≤ (X.rank : ℝ) * opNorm X + (Y.rank : ℝ) * opNorm Y :=
        add_le_add (norm_trace_le_rank_mul_opNorm X) (norm_trace_le_rank_mul_opNorm Y)
    _ ≤ (RA : ℝ) * opNorm X + (RB : ℝ) * opNorm Y := by gcongr

/-- **Operator-norm (Schatten-`∞`) lower bound**:
`dX * dY ≤ max RA RB * (opNorm X + opNorm Y)` whenever `X + partialTransposeRight Y = 1`
with `X.rank ≤ RA` and `Y.rank ≤ RB`. -/
theorem mul_le_max_mul_opNorm_add
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ≤ (max RA RB : ℝ) * (opNorm X + opNorm Y) := by
  have := opNorm_nonneg X
  have := opNorm_nonneg Y
  have hA : (RA : ℝ) ≤ max (RA : ℝ) (RB : ℝ) := le_max_left _ _
  have hB : (RB : ℝ) ≤ max (RA : ℝ) (RB : ℝ) := le_max_right _ _
  have := mul_le_rank_mul_opNorm_add hX hY hEq
  nlinarith

/-- Cross-term AM–GM/Cauchy–Schwarz bound `2 * a * b ≤ r₁ * f₂ + r₂ * f₁` without square roots. -/
private theorem two_mul_le_add_of_sq_le {a b r₁ r₂ f₁ f₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h1 : a ^ 2 ≤ r₁ * f₁) (h2 : b ^ 2 ≤ r₂ * f₂) :
    2 * a * b ≤ r₁ * f₂ + r₂ * f₁ := by
  have hprod : a ^ 2 * b ^ 2 ≤ (r₁ * f₁) * (r₂ * f₂) :=
    mul_le_mul h1 h2 (sq_nonneg b) (mul_nonneg hr₁ hf₁)
  have hcross_sq : (2 * a * b) ^ 2 ≤ (r₁ * f₂ + r₂ * f₁) ^ 2 := by
    nlinarith [sq_nonneg (r₁ * f₂ - r₂ * f₁)]
  nlinarith [mul_nonneg hr₁ hf₂, mul_nonneg hr₂ hf₁]

/-- Elementary two-term Cauchy–Schwarz inequality without square roots. -/
private theorem sq_add_le_add_mul_add {a b r₁ r₂ f₁ f₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h1 : a ^ 2 ≤ r₁ * f₁) (h2 : b ^ 2 ≤ r₂ * f₂) :
    (a + b) ^ 2 ≤ (r₁ + r₂) * (f₁ + f₂) := by
  have hcross := two_mul_le_add_of_sq_le hr₁ hr₂ hf₁ hf₂ h1 h2
  nlinarith

/-- **Frobenius lower bound**:
`(dX * dY) ^ 2 ≤ (RA + RB) * (frobSq X + frobSq Y)` whenever `X + partialTransposeRight Y = 1`
with `X.rank ≤ RA` and `Y.rank ≤ RB`. -/
theorem sq_mul_le_add_mul_frobSq_add
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ^ 2 ≤ ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y) := by
  have hnorm := mul_le_norm_trace_add_norm_trace hEq
  have hsq := sq_add_le_add_mul_add (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (frobSq_nonneg _) (frobSq_nonneg _)
    (norm_trace_sq_le_of_rank_le hX) (norm_trace_sq_le_of_rank_le hY)
  rw [Nat.cast_add]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hnorm 2).trans hsq

end CrossingBounds

/-! ### Section 4: Scaled orthogonal outer sums and projector saturation -/

section ProjectorSaturation

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- General properties of a scaled orthogonal outer-product sum
`scaledOrthogonalOuterSum s v = (s : 𝕜) • ∑ a : Fin r, vecMulVec (v a) (star (v a))` when the
vectors `v a` are pairwise orthogonal with constant squared norm `c > 0`. -/
theorem scaledOrthogonalOuterSum_props [Fintype ι] [DecidableEq ι] {r : ℕ}
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (v : Fin r → ι → 𝕜)
    (horth : ∀ a b : Fin r, ∑ x : ι, star (v a x) * v b x = if a = b then (c : 𝕜) else 0) :
    IsScaledProjectorSpec (scaledOrthogonalOuterSum s v) r (s * c) := by
  set M : Matrix ι ι 𝕜 := scaledOrthogonalOuterSum s v
  set C : Matrix ι (Fin r) 𝕜 := Matrix.of fun x a => ((Real.sqrt s : ℝ) : 𝕜) * v a x
  have hsq : ((Real.sqrt s : ℝ) : 𝕜) * ((Real.sqrt s : ℝ) : 𝕜) = (s : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hs.le]
  have hM_eq_CC : M = C * Cᴴ := by
    ext x y
    simp only [M, C, scaledOrthogonalOuterSum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, RCLike.star_def, map_mul, RCLike.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hsq]
    ring
  have hpsd : M.PosSemidef := hM_eq_CC ▸ Matrix.posSemidef_self_mul_conjTranspose C
  have hherm : M.IsHermitian := hpsd.isHermitian
  have hCtC : Cᴴ * C = ((s * c : ℝ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
    ext a b
    have hsum : ∑ x : ι, (Cᴴ) a x * C x b = (s : 𝕜) * ∑ x : ι, star (v a x) * v b x := by
      simp only [C, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_mul,
        RCLike.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hsq]
      ring
    simp only [Matrix.mul_apply, hsum, horth a b, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      RCLike.ofReal_mul]
    split_ifs <;> ring
  have hmul : M * M = ((s * c : ℝ) : 𝕜) • M := by
    rw [hM_eq_CC, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hCtC, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have htr : M.trace = (((r : ℝ) * (s * c) : ℝ) : 𝕜) := by
    rw [show M = scaledOrthogonalOuterSum s v from rfl, scaledOrthogonalOuterSum, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul]
    simp only [show ∀ a : Fin r, (Matrix.vecMulVec (v a) (star (v a))).trace = (c : 𝕜) from
      fun a => by
        simpa only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          ↓reduceIte, mul_comm] using horth a a]
    simp
    ring
  have hfrob : frobSq M = (r : ℝ) * (s * c) ^ 2 := by
    rw [frobSq_eq_re_trace_conjTranspose_mul_self, hherm.eq, hmul, Matrix.trace_smul, htr,
      smul_eq_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    ring
  have hrank : M.rank = r := by
    refine le_antisymm (hM_eq_CC ▸ (Matrix.rank_mul_le_left C Cᴴ).trans
      (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width C)) ?_
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Nat.zero_le _
    · have hcs := norm_trace_sq_le_rank_mul_frobSq M
      rw [htr, hfrob, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at hcs
      exact Nat.cast_le.mp (by nlinarith [show 0 < (r : ℝ) * (s * c) ^ 2 by positivity] :
        (r : ℝ) ≤ M.rank)
  have hop : 0 < r → opNorm M = s * c := fun hr => le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
      have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ ^ 2 =
          (s * c) * RCLike.re (inner 𝕜 u ((Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u)) := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
        change RCLike.re (inner 𝕜 (M.toEuclideanLin u) (M.toEuclideanLin u)) = _
        rw [← LinearMap.adjoint_inner_right M.toEuclideanLin,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hherm.eq,
          show M.toEuclideanLin (M.toEuclideanLin u) =
              ((s * c : ℝ) : 𝕜) • (Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u from
            WithLp.ofLp_injective 2 (by
              change M *ᵥ (M *ᵥ u.ofLp) = _
              rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec]
              rfl),
          inner_smul_right, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
      have hcs := (RCLike.re_le_norm (K := 𝕜) _).trans
        (norm_inner_le_norm (𝕜 := 𝕜) u ((Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u))
      have hle : ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ ^ 2 ≤
          (s * c) * ‖u‖ * ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ := by
        nlinarith [mul_nonneg hs.le hc.le]
      nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u),
        mul_nonneg (mul_nonneg hs.le hc.le) (norm_nonneg u)])
    (by
      have htr_le := norm_trace_le_rank_mul_opNorm M
      rw [htr, hrank, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at htr_le
      nlinarith [Nat.cast_pos (α := ℝ).mpr hr])
  exact ⟨hpsd, hherm, hmul, htr, hfrob, hrank, hop⟩

/-- Equality condition for the two-term Cauchy–Schwarz inequality. -/
private theorem sq_add_eq_add_mul_add_imp {a b r₁ r₂ f₁ f₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h1 : a ^ 2 ≤ r₁ * f₁) (h2 : b ^ 2 ≤ r₂ * f₂)
    (heq : (a + b) ^ 2 = (r₁ + r₂) * (f₁ + f₂)) :
    r₁ * f₂ = r₂ * f₁ ∧ a ^ 2 = r₁ * f₁ ∧ b ^ 2 = r₂ * f₂ := by
  have := two_mul_le_add_of_sq_le hr₁ hr₂ hf₁ hf₂ h1 h2
  have hdiff : (r₁ * f₂ - r₂ * f₁) ^ 2 = 0 := by nlinarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff), by linarith, by linarith⟩

/-- Any matrix with `A.rank ≤ R`, `Re(tr A) = R * c`, and `frobSq A = R * c ^ 2` (`c > 0`) is
`c` times a rank-`R` Hermitian orthogonal projector. -/
private theorem eq_smul_projector_of_rank_trace_frobSq [Fintype ι]
    {R : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix ι ι 𝕜}
    (hA_rk : A.rank ≤ R) (hA_re : RCLike.re A.trace = (R : ℝ) * c)
    (hA_frob : frobSq A = (R : ℝ) * c ^ 2) :
    ∃ P : Matrix ι ι 𝕜, IsHermitianProjector P R ∧ A = (c : 𝕜) • P := by
  classical
  have hRk_eq : A.rank = R := by
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · exact Nat.le_zero.mp hA_rk
    · have hsqA : ((R : ℝ) * c) ^ 2 ≤ (A.rank : ℝ) * ((R : ℝ) * c ^ 2) :=
        (pow_le_pow_left₀ (by positivity) (hA_re ▸ RCLike.re_le_norm A.trace) 2).trans
          (hA_frob ▸ norm_trace_sq_le_rank_mul_frobSq A)
      exact le_antisymm hA_rk (Nat.cast_le.mp
        (by nlinarith [show 0 < (R : ℝ) * c ^ 2 by positivity] : (R : ℝ) ≤ A.rank))
  obtain ⟨b₁, _, _⟩ := exists_orthonormalBasis_range A
  set v : Fin A.rank → ι → 𝕜 := fun i => (b₁ i : EuclideanSpace 𝕜 ι).ofLp
  have horth : ∀ a b : Fin A.rank,
      ∑ x, star (v a x) * v b x = if a = b then ((1 : ℝ) : 𝕜) else 0 := fun a b => by
    simpa only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, ← starRingEnd_apply,
      RCLike.ofReal_one, v, mul_comm] using orthonormal_iff_ite.mp b₁.orthonormal a b
  have hPprops := scaledOrthogonalOuterSum_props zero_lt_one zero_lt_one v horth
  set P : Matrix ι ι 𝕜 := scaledOrthogonalOuterSum 1 v
  have hP_proj : IsHermitianProjector P R :=
    ⟨hPprops.isHermitian,
      by simpa only [mul_one, RCLike.ofReal_one, one_smul] using hPprops.mul_self,
      hPprops.rank_eq.trans hRk_eq⟩
  have hPA : P * A = A := by
    ext p q
    set colS : LinearMap.range A.toEuclideanLin :=
      ⟨_, LinearMap.mem_range_self _ (EuclideanSpace.single q 1)⟩
    have hcol_at : ∀ r : ι, (colS : EuclideanSpace 𝕜 ι).ofLp r = A r q := fun r => by
      change (A *ᵥ (EuclideanSpace.single q (1 : 𝕜)).ofLp) r = A r q
      simp only [PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]
    have hrep := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val (b₁.sum_repr' colS))) p
    simp only [hcol_at p, Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_inner, PiLp.inner_apply,
      RCLike.inner_apply, hcol_at] at hrep
    rw [← hrep]
    simp only [P, Matrix.mul_apply, scaledOrthogonalOuterSum_apply, RCLike.ofReal_one, one_mul, v,
      Finset.sum_mul, RCLike.star_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdiff0 : frobSq (A - (c : 𝕜) • P) = 0 := by
    have hAP : RCLike.re (Aᴴ * P).trace = RCLike.re A.trace := by
      have h2 : (Aᴴ * P).trace = star A.trace := by
        rw [← star_star (Aᴴ * P).trace, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hP_proj.isHermitian.eq, hPA]
      rw [h2, RCLike.star_def, RCLike.conj_re]
    have hP_frob : frobSq P = (R : ℝ) := by
      simpa only [mul_one, one_pow, hRk_eq] using hPprops.frobSq_eq
    rw [frobSq_eq_re_trace_conjTranspose_mul_self, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, map_sub, map_sub, map_sub,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← RCLike.ofReal_mul, ← sq,
      ← RCLike.real_smul_eq_coe_mul, ← RCLike.real_smul_eq_coe_mul, ← RCLike.real_smul_eq_coe_mul,
      RCLike.smul_re, RCLike.smul_re, RCLike.smul_re,
      ← frobSq_eq_re_trace_conjTranspose_mul_self A,
      ← frobSq_eq_re_trace_conjTranspose_mul_self P, hP_proj.isHermitian.eq, hPA, hAP, hA_re,
      hA_frob, hP_frob]
    ring
  exact ⟨P, hP_proj, sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp hdiff0)⟩

/-- For any Hermitian orthogonal projector `P` of rank `r` and real scalar `c`,
`frobSq (c • P) = r * c ^ 2`. -/
private theorem frobSq_smul_projector [Fintype ι] {r : ℕ}
    {P : Matrix ι ι 𝕜} (hP : IsHermitianProjector P r) (c : ℝ) :
    frobSq ((c : 𝕜) • P) = (r : ℝ) * c ^ 2 := by
  classical
  have hPh := hP.isHermitian
  have hf1 : frobSq ((c : 𝕜) • P) = c ^ 2 * frobSq P := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      mul_pow, sq_abs, ← Finset.mul_sum]
  have heig : ∀ i, hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := fun i => by
    have hv := hPh.mulVec_eigenvectorBasis i
    have hsub : (hPh.eigenvalues i - hPh.eigenvalues i ^ 2) •
        (⇑(hPh.eigenvectorBasis i) : ι → 𝕜) = 0 := by
      rw [sub_smul, sq, mul_smul, ← hv, ← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec,
        hP.mul_self, sub_self]
    have h0 := (smul_eq_zero.mp hsub).resolve_right
      ((WithLp.ofLp_eq_zero 2).ne.mpr (hPh.eigenvectorBasis.orthonormal.ne_zero i))
    rcases mul_eq_zero.mp (by linarith : hPh.eigenvalues i * (1 - hPh.eigenvalues i) = 0) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [hf1, frobSq_eq_re_trace_conjTranspose_mul_self, hPh.eq, hP.mul_self,
    hPh.trace_eq_sum_eigenvalues, map_sum, ← hP.rank_eq, hPh.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype, ← Finset.sum_filter_ne_zero]
  simp only [RCLike.ofReal_re]
  rw [Finset.sum_congr rfl fun i hi => (heig i).resolve_left (Finset.mem_filter.mp hi).2,
    Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm]

/-- **Exact projector-saturation characterization of the Frobenius lower bound**:
for `0 < dX`, `0 < dY`, `X.rank ≤ RA`, `Y.rank ≤ RB`, and `X + partialTransposeRight Y = 1` over
`ℝ` or `ℂ`, equality `(dX * dY) ^ 2 = (RA + RB) * (frobSq X + frobSq Y)` holds iff `X` and `Y`
are `((dX * dY) / (RA + RB))` times Hermitian orthogonal projectors of ranks `RA` and `RB`. -/
theorem sq_mul_eq_add_mul_frobSq_add_iff {dX dY RA RB : ℕ}
    (hdX : 0 < dX) (hdY : 0 < dY)
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ^ 2 = ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y) ↔
      ∃ PX PY : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜,
        IsHermitianProjector PX RA ∧ IsHermitianProjector PY RB ∧
        X = ((((dX * dY : ℕ) : ℝ) / ((RA + RB : ℕ) : ℝ) : ℝ) : 𝕜) • PX ∧
        Y = ((((dX * dY : ℕ) : ℝ) / ((RA + RB : ℕ) : ℝ) : ℝ) : 𝕜) • PY := by
  have hd_pos : (0 : ℝ) < ((dX * dY : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hdX hdY)
  have htr := trace_add_trace_of_partialTranspose_eq_one hEq
  have hR_posR : (0 : ℝ) < ((RA + RB : ℕ) : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) <| fun h0 => by
    have hsq := sq_mul_le_add_mul_frobSq_add hX hY hEq
    rw [← h0, zero_mul] at hsq
    nlinarith
  set c : ℝ := ((dX * dY : ℕ) : ℝ) / ((RA + RB : ℕ) : ℝ)
  have hc_pos : 0 < c := div_pos hd_pos hR_posR
  have hcR : ((RA : ℝ) + (RB : ℝ)) * c = ((dX * dY : ℕ) : ℝ) := by
    rw [← Nat.cast_add]
    exact mul_div_cancel₀ _ hR_posR.ne'
  constructor
  · intro heq
    have hXsq := norm_trace_sq_le_of_rank_le hX
    have hYsq := norm_trace_sq_le_of_rank_le hY
    have hre_sum : RCLike.re X.trace + RCLike.re Y.trace = ((dX * dY : ℕ) : ℝ) := by
      simpa only [map_add, RCLike.natCast_re] using congrArg RCLike.re htr
    have hcs := sq_add_le_add_mul_add (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (frobSq_nonneg _) (frobSq_nonneg _) hXsq hYsq
    rw [Nat.cast_add] at heq hR_posR
    have hreX := RCLike.re_le_norm X.trace
    have hreY := RCLike.re_le_norm Y.trace
    have hnorm_eq : ‖X.trace‖ + ‖Y.trace‖ = ((dX * dY : ℕ) : ℝ) := by
      nlinarith [norm_nonneg X.trace, norm_nonneg Y.trace]
    obtain ⟨hcross_eq, hX_sq_eq, hY_sq_eq⟩ := sq_add_eq_add_mul_add_imp
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (frobSq_nonneg _) (frobSq_nonneg _)
      hXsq hYsq (by rw [hnorm_eq, heq])
    have hfrob_sum : frobSq X + frobSq Y = ((RA : ℝ) + (RB : ℝ)) * c ^ 2 := by nlinarith
    have hfrobX : frobSq X = (RA : ℝ) * c ^ 2 := by nlinarith
    have hfrobY : frobSq Y = (RB : ℝ) * c ^ 2 := by linarith
    have hnormX : ‖X.trace‖ = (RA : ℝ) * c := by
      nlinarith [norm_nonneg X.trace, Nat.cast_nonneg (α := ℝ) RA]
    have hnormY : ‖Y.trace‖ = (RB : ℝ) * c := by
      nlinarith [norm_nonneg Y.trace, Nat.cast_nonneg (α := ℝ) RB]
    obtain ⟨PX, hPX, hXeq⟩ :=
      eq_smul_projector_of_rank_trace_frobSq hc_pos hX (by linarith) hfrobX
    obtain ⟨PY, hPY, hYeq⟩ :=
      eq_smul_projector_of_rank_trace_frobSq hc_pos hY (by linarith) hfrobY
    exact ⟨PX, PY, hPX, hPY, hXeq, hYeq⟩
  · rintro ⟨PX, PY, hPX, hPY, rfl, rfl⟩
    rw [frobSq_smul_projector hPX c, frobSq_smul_projector hPY c, ← hcR, Nat.cast_add]
    ring

end ProjectorSaturation

end Cslib.Matrix.PartialTransposeCrossing
