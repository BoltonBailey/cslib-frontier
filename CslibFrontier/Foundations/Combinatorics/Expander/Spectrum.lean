/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral

/-!
# Spectral theory of the walk operator on regular graphs

The walk operator `G.walk` of a regular multigraph `G` is self-adjoint for the uniform inner
product `𝔼 v, f v * g v`, and therefore defines a symmetric linear endomorphism `G.walkEuclidean`
on `EuclideanSpace ℝ V` (`isSymmetric_walkEuclidean`). It preserves the subspace
`orthogonalSubmodule V` of functions orthogonal to the constants—equivalently, of expectation zero
(`mem_orthogonalSubmodule_iff`)—and restricts to a symmetric endomorphism `G.orthogonalWalk` on
that subspace (`isSymmetric_orthogonalWalk`).

By the finite-dimensional spectral theorem (`LinearMap.IsSymmetric.eigenvectorBasis`), the spectral
expansion `λ(G)` (`spectralExpansion`) and the second eigenvalue `λ₂(G)` (`secondEigenvalue`),
which are defined in `Expander.Basic` and `Expander.Cheeger` without spectral theory, agree with the
eigenvalue quantities they name:

* `λ(G)` is the operator norm of `G.orthogonalWalk` (`spectralExpansion_eq_norm_orthogonalWalk`)
  and the maximum absolute value of its eigenvalues (`spectralExpansion_eq_ciSup_abs_eigenvalues`).
* When `V` has at least two vertices, `λ₂(G)` is the maximum eigenvalue of `G.orthogonalWalk`
  (`secondEigenvalue_eq_ciSup_eigenvalues`, `secondEigenvalue_eq_orthogonalWalk_eigenvalues_zero`).
* On the full space `EuclideanSpace ℝ V`, every eigenvalue of `G.walkEuclidean` lies in `[-1, 1]`
  (`abs_walkEuclidean_eigenvalues_le_one`); for a graph of positive degree, the largest eigenvalue
  is `1` (`walkEuclidean_eigenvalues_zero`) and the second largest eigenvalue counted with
  multiplicity is `λ₂(G)` (`secondEigenvalue_eq_walkEuclidean_eigenvalues_one`).

## Main definitions

* `Cslib.RotationMap.walkEuclidean`: the walk operator on `EuclideanSpace ℝ V`.
* `Cslib.RotationMap.orthogonalSubmodule`: the subspace of `EuclideanSpace ℝ V` orthogonal to the
  constant functions.
* `Cslib.RotationMap.orthogonalWalk`: the restriction of `G.walkEuclidean` to
  `orthogonalSubmodule V`.

## Main results

* `Cslib.RotationMap.norm_walkEuclidean_le`: the walk operator is a contraction.
* `Cslib.RotationMap.isSymmetric_walkEuclidean`, `Cslib.RotationMap.isSymmetric_orthogonalWalk`:
  `G.walkEuclidean` and `G.orthogonalWalk` are symmetric.
* `Cslib.RotationMap.mem_orthogonalSubmodule_iff`: `WithLp.toLp 2 f ∈ orthogonalSubmodule V`
  iff `𝔼 v, f v = 0`.
* `Cslib.RotationMap.spectralExpansion_eq_norm_orthogonalWalk`: `λ(G)` is the operator norm of
  `G.orthogonalWalk`.
* `Cslib.RotationMap.abs_orthogonalWalk_eigenvalues_le`,
  `Cslib.RotationMap.orthogonalWalk_eigenvalues_le_secondEigenvalue`: every eigenvalue of
  `G.orthogonalWalk` has absolute value at most `λ(G)` and is at most `λ₂(G)`.
* `Cslib.RotationMap.spectralExpansion_eq_ciSup_abs_eigenvalues`: `λ(G)` is the supremum of the
  absolute values of the eigenvalues of `G.orthogonalWalk`.
* `Cslib.RotationMap.secondEigenvalue_eq_ciSup_eigenvalues`,
  `Cslib.RotationMap.secondEigenvalue_eq_orthogonalWalk_eigenvalues_zero`: on at least two
  vertices, `λ₂(G)` is the largest eigenvalue of `G.orthogonalWalk`.
* `Cslib.RotationMap.abs_walkEuclidean_eigenvalues_le_one`,
  `Cslib.RotationMap.walkEuclidean_eigenvalues_zero`,
  `Cslib.RotationMap.secondEigenvalue_eq_walkEuclidean_eigenvalues_one`: the eigenvalues of
  `G.walkEuclidean` lie in `[-1, 1]`, with top eigenvalue `1` and second eigenvalue `λ₂(G)`.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators RealInnerProductSpace

variable {V D : Type*} [Fintype D] (G : RotationMap V D)

/-- The walk operator of `G` transported to `EuclideanSpace ℝ V`. -/
noncomputable def walkEuclidean : Module.End ℝ (EuclideanSpace ℝ V) :=
  G.walk.withLpMap 2

/-- Applying `G.walkEuclidean` to `WithLp.toLp 2 f` applies `G.walk` to `f`. -/
@[simp]
theorem walkEuclidean_toLp (f : V → ℝ) :
    G.walkEuclidean (WithLp.toLp 2 f) = WithLp.toLp 2 (G.walk f) :=
  rfl

/-- Applying `G.walkEuclidean` and projecting from `EuclideanSpace ℝ V` applies `G.walk`. -/
@[simp]
theorem ofLp_walkEuclidean (x : EuclideanSpace ℝ V) :
    (G.walkEuclidean x).ofLp = G.walk x.ofLp :=
  rfl

variable [Fintype V]

/-- The Euclidean inner product on `EuclideanSpace ℝ V` is the expectation of the pointwise product
scaled by `|V|`. -/
private theorem card_mul_expect_mul (x y : EuclideanSpace ℝ V) :
    (Fintype.card V : ℝ) * 𝔼 v, x.ofLp v * y.ofLp v = ⟪x, y⟫ := by
  rw [Fintype.card_mul_expect, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The walk operator does not increase the Euclidean norm. -/
theorem norm_walkEuclidean_le (x : EuclideanSpace ℝ V) : ‖G.walkEuclidean x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← WithLp.toLp_ofLp 2 x, walkEuclidean_toLp, ← card_mul_expect_sq, ← card_mul_expect_sq]
  exact mul_le_mul_of_nonneg_left (G.expect_walk_sq_le x.ofLp) (Nat.cast_nonneg _)

/-- The walk operator on `EuclideanSpace ℝ V` is symmetric. -/
theorem isSymmetric_walkEuclidean : G.walkEuclidean.IsSymmetric := fun x y ↦ by
  simp only [← card_mul_expect_mul, ofLp_walkEuclidean, G.expect_mul_walk_comm]

/-- The walk operator preserves `orthogonalSubmodule V`. -/
theorem walkEuclidean_mem_orthogonalSubmodule {x : EuclideanSpace ℝ V}
    (hx : x ∈ orthogonalSubmodule V) :
    G.walkEuclidean x ∈ orthogonalSubmodule V := by
  rw [← WithLp.toLp_ofLp 2 (G.walkEuclidean x), ofLp_walkEuclidean, mem_orthogonalSubmodule_iff]
  exact G.expect_walk_eq_zero ((mem_orthogonalSubmodule_iff x.ofLp).1 (by rwa [WithLp.toLp_ofLp]))

/-- The restriction of `G.walkEuclidean` to the subspace `orthogonalSubmodule V` of functions of
expectation zero. -/
noncomputable def orthogonalWalk : orthogonalSubmodule V →ₗ[ℝ] orthogonalSubmodule V :=
  G.walkEuclidean.restrict fun _ hx ↦ G.walkEuclidean_mem_orthogonalSubmodule hx

/-- Coercing `G.orthogonalWalk u` to `EuclideanSpace ℝ V` applies `G.walkEuclidean` to `u`. -/
@[simp]
theorem coe_orthogonalWalk (u : orthogonalSubmodule V) :
    (G.orthogonalWalk u : EuclideanSpace ℝ V) = G.walkEuclidean u :=
  rfl

/-- The restricted walk operator `G.orthogonalWalk` is symmetric. -/
theorem isSymmetric_orthogonalWalk : G.orthogonalWalk.IsSymmetric :=
  G.isSymmetric_walkEuclidean.restrict_invariant _

/-- The spectral expansion `λ(G)` is the operator norm of the restricted walk operator
`G.orthogonalWalk` on `orthogonalSubmodule V`. -/
theorem spectralExpansion_eq_norm_orthogonalWalk :
    G.spectralExpansion = ‖G.orthogonalWalk.toContinuousLinearMap‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G.orthogonalWalk.toContinuousLinearMap)
      (ContinuousLinearMap.le_opNorm _))
    (ContinuousLinearMap.opNorm_le_bound _ G.spectralExpansion_nonneg
      (ContinuousLinearMap.le_opNorm _))

section SpectralDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : Module.End ℝ E} (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n)

/-- In the eigenvector basis of a symmetric operator, the squared norm is the sum of squared
coordinates. -/
private theorem norm_sq_eq_sum_eigenvectorBasis_repr (u : E) :
    ‖u‖ ^ 2 = ∑ i : Fin n, (hT.eigenvectorBasis hn).repr u i ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.norm_map u, EuclideanSpace.real_norm_sq_eq]

/-- In the eigenvector basis of a symmetric operator, the squared norm of `T u` is the sum of
squared coordinates weighted by the squared eigenvalues. -/
private theorem norm_apply_sq_eq_sum_eigenvalues (u : E) :
    ‖T u‖ ^ 2 =
      ∑ i : Fin n, hT.eigenvalues hn i ^ 2 * (hT.eigenvectorBasis hn).repr u i ^ 2 := by
  rw [norm_sq_eq_sum_eigenvectorBasis_repr hT hn (T u)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [hT.eigenvectorBasis_apply_self_apply hn u i, RCLike.ofReal_real_eq_id, id_eq, mul_pow]

/-- In the eigenvector basis of a symmetric operator, the quadratic form `⟪u, T u⟫` is the sum of
squared coordinates weighted by the eigenvalues. -/
private theorem inner_self_eq_sum_eigenvalues (u : E) :
    ⟪u, T u⟫ = ∑ i : Fin n, hT.eigenvalues hn i * (hT.eigenvectorBasis hn).repr u i ^ 2 := by
  simpa only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs] using
    hT.re_inner_apply_self_eq_sum_eigenvalues hn u

end SpectralDecomposition

omit [Fintype V] in
/-- On a nonempty vertex set, the constant-one vector in `EuclideanSpace ℝ V` is nonzero. -/
private theorem oneVec_ne_zero [Nonempty V] :
    (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) : EuclideanSpace ℝ V) ≠ 0 := fun h ↦
  let ⟨v₀⟩ := (inferInstance : Nonempty V)
  one_ne_zero (congrFun (congrArg WithLp.ofLp h) v₀)

omit [Fintype V] in
/-- On positive degree, `G.walkEuclidean` fixes the constant-one vector. -/
private theorem walkEuclidean_oneVec [Nonempty D] :
    G.walkEuclidean (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))) = WithLp.toLp 2 (fun _ ↦ 1) :=
  WithLp.ofLp_injective 2 (G.walk_const 1)

/-- On a nonempty vertex set, `orthogonalSubmodule V` has codimension `1`. -/
private theorem finrank_orthogonalSubmodule [Nonempty V] :
    Module.finrank ℝ (orthogonalSubmodule V) + 1 = Fintype.card V := by
  have h := (ℝ ∙ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) :
    EuclideanSpace ℝ V)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (oneVec_ne_zero (V := V)), finrank_euclideanSpace, add_comm] at h
  rwa [orthogonalSubmodule]

/-- Equivalence between a Euclidean quadratic-form bound `⟪f, walk f⟫ ≤ μ ‖f‖ ^ 2` and uniform
expectations. -/
private theorem expect_mul_walk_le_iff [Nonempty V] {f : V → ℝ} {μ : ℝ} :
    𝔼 v, f v * G.walk f v ≤ μ * 𝔼 v, f v ^ 2 ↔
      ⟪WithLp.toLp 2 f, G.walkEuclidean (WithLp.toLp 2 f)⟫ ≤
        μ * ‖(WithLp.toLp 2 f : EuclideanSpace ℝ V)‖ ^ 2 := by
  rw [← card_mul_expect_mul, ← card_mul_expect_sq, ofLp_walkEuclidean, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.2 Fintype.card_pos)).symm

section OrthogonalSpectrum

variable {n : ℕ} (hn : Module.finrank ℝ (orthogonalSubmodule V) = n)

/-- The `i`-th eigenvector of `G.orthogonalWalk`, as a function on `V`, has expectation zero, a
positive second moment, and Rayleigh quotient equal to its eigenvalue. -/
private theorem exists_orthogonalWalk_eigenfunction (i : Fin n) :
    ∃ f : V → ℝ, 𝔼 v, f v = 0 ∧ 0 < 𝔼 v, f v ^ 2 ∧
      𝔼 v, f v * G.walk f v = G.isSymmetric_orthogonalWalk.eigenvalues hn i * 𝔼 v, f v ^ 2 := by
  set f : V → ℝ := (G.isSymmetric_orthogonalWalk.eigenvectorBasis hn i).val.ofLp
  have hwalk : G.walk f = G.isSymmetric_orthogonalWalk.eigenvalues hn i • f :=
    congrArg (fun w : orthogonalSubmodule V ↦ w.val.ofLp)
      (G.isSymmetric_orthogonalWalk.apply_eigenvectorBasis hn i)
  refine ⟨f, (mem_orthogonalSubmodule_iff f).1 (by simp [f]), Fintype.expect_sq_pos fun h ↦
    (G.isSymmetric_orthogonalWalk.eigenvectorBasis hn).toBasis.ne_zero i
      (Subtype.ext (WithLp.ofLp_injective 2 h)), ?_⟩
  rw [hwalk, mul_expect]
  exact expect_congr rfl fun v _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, sq]

/-- Every eigenvalue of `G.orthogonalWalk` has absolute value at most `λ(G)`. -/
theorem abs_orthogonalWalk_eigenvalues_le (i : Fin n) :
    |G.isSymmetric_orthogonalWalk.eigenvalues hn i| ≤ G.spectralExpansion := by
  obtain ⟨f, hf, hpos, hmul⟩ := G.exists_orthogonalWalk_eigenfunction hn i
  exact le_of_mul_le_mul_right
    (by simpa only [hmul, abs_mul, abs_of_pos hpos] using G.abs_expect_mul_walk_le hf) hpos

/-- Every eigenvalue of `G.orthogonalWalk` is at most `λ₂(G)`. -/
theorem orthogonalWalk_eigenvalues_le_secondEigenvalue (i : Fin n) :
    G.isSymmetric_orthogonalWalk.eigenvalues hn i ≤ G.secondEigenvalue := by
  obtain ⟨f, hf, hpos, hmul⟩ := G.exists_orthogonalWalk_eigenfunction hn i
  exact le_of_mul_le_mul_right (hmul ▸ G.expect_mul_walk_le_secondEigenvalue_mul hf) hpos

/-- The spectral expansion `λ(G)` is the supremum of the absolute values of the eigenvalues of
`G.orthogonalWalk`. -/
theorem spectralExpansion_eq_ciSup_abs_eigenvalues :
    G.spectralExpansion = ⨆ i : Fin n, |G.isSymmetric_orthogonalWalk.eigenvalues hn i| := by
  refine le_antisymm (G.spectralExpansion_eq_norm_orthogonalWalk ▸
    ContinuousLinearMap.opNorm_le_bound _ (Real.iSup_nonneg fun _ ↦ abs_nonneg _) fun u ↦
      (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
        (norm_nonneg _)) two_ne_zero).1 ?_)
    (Real.iSup_le (G.abs_orthogonalWalk_eigenvalues_le hn) G.spectralExpansion_nonneg)
  rw [LinearMap.coe_toContinuousLinearMap', mul_pow,
    norm_apply_sq_eq_sum_eigenvalues G.isSymmetric_orthogonalWalk hn u,
    norm_sq_eq_sum_eigenvectorBasis_repr G.isSymmetric_orthogonalWalk hn u, mul_sum]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (sq_abs (G.isSymmetric_orthogonalWalk.eigenvalues hn i) ▸ pow_le_pow_left₀ (abs_nonneg _)
      (le_ciSup (f := fun j : Fin n ↦ |G.isSymmetric_orthogonalWalk.eigenvalues hn j|)
        (Finite.bddAbove_range _) i) 2) (sq_nonneg _)

/-- When `orthogonalSubmodule V` has positive dimension `n`, the second eigenvalue `λ₂(G)` is the
largest eigenvalue of `G.orthogonalWalk`. -/
theorem secondEigenvalue_eq_orthogonalWalk_eigenvalues_zero (h0 : 0 < n) :
    G.secondEigenvalue = G.isSymmetric_orthogonalWalk.eigenvalues hn ⟨0, h0⟩ := by
  have : Nonempty V := Fintype.card_pos_iff.1
    (by linarith [Submodule.finrank_le (orthogonalSubmodule V),
      finrank_euclideanSpace (𝕜 := ℝ) (ι := V)])
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1
    (by linarith [finrank_orthogonalSubmodule (V := V)])
  refine le_antisymm (G.secondEigenvalue_le_iff.2 fun f hf ↦ G.expect_mul_walk_le_iff.2 ?_)
    (G.orthogonalWalk_eigenvalues_le_secondEigenvalue hn ⟨0, h0⟩)
  let u : orthogonalSubmodule V := ⟨WithLp.toLp 2 f, (mem_orthogonalSubmodule_iff f).2 hf⟩
  change ⟪u, G.orthogonalWalk u⟫ ≤ _ * ‖u‖ ^ 2
  rw [inner_self_eq_sum_eigenvalues G.isSymmetric_orthogonalWalk hn u,
    norm_sq_eq_sum_eigenvectorBasis_repr G.isSymmetric_orthogonalWalk hn u, mul_sum]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (G.isSymmetric_orthogonalWalk.eigenvalues_antitone hn (Nat.zero_le i.val)) (sq_nonneg _)

/-- On at least two vertices, the second eigenvalue `λ₂(G)` is the supremum of the eigenvalues of
`G.orthogonalWalk`. -/
theorem secondEigenvalue_eq_ciSup_eigenvalues [Nontrivial V] :
    G.secondEigenvalue = ⨆ i : Fin n, G.isSymmetric_orthogonalWalk.eigenvalues hn i := by
  have h0 : 0 < n := by
    linarith [finrank_orthogonalSubmodule (V := V), Fintype.one_lt_card (α := V)]
  have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
  rw [G.secondEigenvalue_eq_orthogonalWalk_eigenvalues_zero hn h0]
  exact le_antisymm (le_ciSup (Finite.bddAbove_range _) (⟨0, h0⟩ : Fin n))
    (ciSup_le fun i ↦ G.isSymmetric_orthogonalWalk.eigenvalues_antitone hn (Nat.zero_le i.val))

end OrthogonalSpectrum

section FullSpectrum

variable {m : ℕ} (hm : Module.finrank ℝ (EuclideanSpace ℝ V) = m)

/-- Every eigenvalue of `G.walkEuclidean` on `EuclideanSpace ℝ V` has absolute value at most `1`. -/
theorem abs_walkEuclidean_eigenvalues_le_one (i : Fin m) :
    |G.isSymmetric_walkEuclidean.eigenvalues hm i| ≤ 1 := by
  have h := G.norm_walkEuclidean_le (G.isSymmetric_walkEuclidean.eigenvectorBasis hm i)
  rwa [G.isSymmetric_walkEuclidean.apply_eigenvectorBasis, norm_smul, Real.norm_eq_abs,
    (G.isSymmetric_walkEuclidean.eigenvectorBasis hm).orthonormal.1, mul_one] at h

/-- On a nonempty vertex set and positive degree, the largest eigenvalue of `G.walkEuclidean` is
`1`. -/
theorem walkEuclidean_eigenvalues_zero [Nonempty D] (hm0 : 0 < m) :
    G.isSymmetric_walkEuclidean.eigenvalues hm ⟨0, hm0⟩ = 1 := by
  refine le_antisymm (le_of_abs_le (G.abs_walkEuclidean_eigenvalues_le_one hm ⟨0, hm0⟩)) ?_
  have : Nonempty V := Fintype.card_pos_iff.1 (by rwa [← finrank_euclideanSpace (𝕜 := ℝ), hm])
  obtain ⟨i, hi⟩ := G.isSymmetric_walkEuclidean.exists_eigenvalues_eq hm
    (Module.End.hasEigenvalue_of_hasEigenvector (μ := 1) ⟨by
      simp [G.walkEuclidean_oneVec], oneVec_ne_zero⟩)
  exact hi ▸ G.isSymmetric_walkEuclidean.eigenvalues_antitone hm (Nat.zero_le i.val)

/-- On at least two vertices and positive degree, `G.secondEigenvalue` is at most the second
eigenvalue of `G.walkEuclidean`. -/
private theorem secondEigenvalue_le_walkEuclidean_eigenvalues_one [Nonempty D] (hm1 : 1 < m) :
    G.secondEigenvalue ≤ G.isSymmetric_walkEuclidean.eigenvalues hm ⟨1, hm1⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1
    (by rwa [← finrank_euclideanSpace (𝕜 := ℝ), hm])
  set hS := G.isSymmetric_walkEuclidean
  let b := hS.eigenvectorBasis hm
  let i₀ : Fin m := ⟨0, by omega⟩
  rcases (le_of_abs_le (G.abs_walkEuclidean_eigenvalues_le_one hm ⟨1, hm1⟩)).eq_or_lt with h1 | hlt
  · exact h1 ▸ G.secondEigenvalue_le_one
  have hμ {i : Fin m} (hi : i ≠ i₀) : hS.eigenvalues hm i ≤ hS.eigenvalues hm ⟨1, hm1⟩ :=
    hS.eigenvalues_antitone hm (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_of_ne hi))
  let oneVec : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ 1)
  have hone : oneVec = ⟪b i₀, oneVec⟫ • b i₀ := (b.sum_repr' oneVec).symm.trans
    (Fintype.sum_eq_single (f := fun i ↦ ⟪b i, oneVec⟫ • b i) i₀ fun i hi ↦ by
      have h := hS (hS.eigenvectorBasis hm i) oneVec
      simp only [hS.apply_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left,
        show G.walkEuclidean oneVec = oneVec from G.walkEuclidean_oneVec] at h
      rw [show ⟪b i, oneVec⟫ = 0 by nlinarith [hμ hi], zero_smul])
  refine G.secondEigenvalue_le_iff.2 fun f hf ↦ G.expect_mul_walk_le_iff.2 ?_
  have hxi₀ : (hS.eigenvectorBasis hm).repr (WithLp.toLp 2 f) i₀ = 0 :=
    (mul_eq_zero.1 (by
      rw [OrthonormalBasis.repr_apply_apply, ← real_inner_smul_left, ← hone, ← card_mul_expect_mul]
      simp [oneVec, hf])).resolve_left fun c0 ↦ oneVec_ne_zero (hone.trans (by simp [c0]))
  rw [inner_self_eq_sum_eigenvalues hS hm, norm_sq_eq_sum_eigenvectorBasis_repr hS hm, mul_sum]
  exact sum_le_sum fun i _ ↦ (eq_or_ne i i₀).elim (fun h ↦ by simp [h, hxi₀])
    fun hi ↦ mul_le_mul_of_nonneg_right (hμ hi) (sq_nonneg _)

/-- On at least two vertices, the second eigenvalue of `G.walkEuclidean` is at most
`G.secondEigenvalue`. -/
private theorem walkEuclidean_eigenvalues_one_le_secondEigenvalue (hm1 : 1 < m) :
    G.isSymmetric_walkEuclidean.eigenvalues hm ⟨1, hm1⟩ ≤ G.secondEigenvalue := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1
    (by rwa [← finrank_euclideanSpace (𝕜 := ℝ), hm])
  set hS := G.isSymmetric_walkEuclidean
  let b := hS.eigenvectorBasis hm
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm1⟩
  obtain ⟨α, β, hne, hlin⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * 𝔼 v, (b i₀).ofLp v + β * 𝔼 v, (b i₁).ofLp v = 0 :=
    (em (𝔼 v, (b i₁).ofLp v = 0)).elim (fun ha ↦ ⟨0, 1, Or.inr one_ne_zero, by simp [ha]⟩)
      fun ha ↦ ⟨𝔼 v, (b i₁).ofLp v, -(𝔼 v, (b i₀).ofLp v), Or.inl ha, by ring⟩
  let u : EuclideanSpace ℝ V := α • b i₀ + β • b i₁
  have hrepr (i : Fin m) : (hS.eigenvectorBasis hm).repr u i =
      (if i = i₀ then α else 0) + (if i = i₁ then β else 0) := by
    simp [u, b]
  have hle : hS.eigenvalues hm i₁ * ‖u‖ ^ 2 ≤ ⟪u, G.walkEuclidean u⟫ := by
    rw [inner_self_eq_sum_eigenvalues hS hm u,
      norm_sq_eq_sum_eigenvectorBasis_repr hS hm u, mul_sum]
    exact sum_le_sum fun i _ ↦ if hi : i.val ≤ 1 then
      mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hm hi) (sq_nonneg _)
    else by simp [hrepr i, Fin.ext_iff, i₀, i₁, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
  refine le_of_mul_le_mul_right (hle.trans ?_) (sq_pos_of_pos (norm_pos_iff.2 fun h ↦ hne.elim
    (fun hα ↦ hα (by simpa [h, i₀, i₁] using (hrepr i₀).symm))
    (fun hβ ↦ hβ (by simpa [h, i₀, i₁] using (hrepr i₁).symm))))
  simpa only [WithLp.toLp_ofLp] using G.expect_mul_walk_le_iff.1
    (G.expect_mul_walk_le_secondEigenvalue_mul (f := u.ofLp) (by
      simpa only [u, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        expect_add_distrib, ← mul_expect] using hlin))

/-- On at least two vertices and positive degree, the second largest eigenvalue of
`G.walkEuclidean` counted with multiplicity is `G.secondEigenvalue`. -/
theorem secondEigenvalue_eq_walkEuclidean_eigenvalues_one [Nonempty D] (hm1 : 1 < m) :
    G.secondEigenvalue = G.isSymmetric_walkEuclidean.eigenvalues hm ⟨1, hm1⟩ :=
  le_antisymm (G.secondEigenvalue_le_walkEuclidean_eigenvalues_one hm hm1)
    (G.walkEuclidean_eigenvalues_one_le_secondEigenvalue hm hm1)

end FullSpectrum

end Cslib.RotationMap
