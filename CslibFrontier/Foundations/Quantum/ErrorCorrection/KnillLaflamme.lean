/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Knill-Laflamme quantum error-correction characterization

This module formalizes finite-dimensional quantum error-correcting codes as orthogonal projectors
`P : Matrix ι ι ℂ` (`IsCodeProjector`), completely positive trace-preserving (CPTP) Kraus channels
(`krausApply`, `IsCPTP`), and the bidirectional **Knill-Laflamme (1997)** characterization
(`knillLaflamme_iff_exists_recovery`) showing that a CPTP error channel `E` is recoverable on a
code `P` if and only if there exists a complex matrix `c` such that
`P * (E a)ᴴ * E b * P = c a b • P` for all `a, b`.

We also define multi-qudit operator support (`liftOp`, `IsSupportedOn`, `oneLocalOp`), code
distance (`HasDistance`), and transversal tensor-product operators (`transversalMatrix`) used by
the Quantum Singleton, Quantum Hamming, and Eastin-Knill modules.

## Main definitions

* `Cslib.Quantum.ErrorCorrection.IsCodeProjector`: Hermitian idempotent matrix defining a code.
* `Cslib.Quantum.ErrorCorrection.codeSubspace`, `Cslib.Quantum.ErrorCorrection.codeDim`: the code
  subspace `range P` and its complex dimension `K`.
* `Cslib.Quantum.ErrorCorrection.IsCodeState`: density matrix supported on the code subspace.
* `Cslib.Quantum.ErrorCorrection.krausApply`, `Cslib.Quantum.ErrorCorrection.IsCPTP`: Kraus
  channel action and trace-preservation condition.
* `Cslib.Quantum.ErrorCorrection.KnillLaflammeCondition`,
  `Cslib.Quantum.ErrorCorrection.ExistsRecoveryChannel`: the algebraic Knill-Laflamme condition
  and existence of a CPTP recovery channel.
* `Cslib.Quantum.ErrorCorrection.configSplitEquiv`, `Cslib.Quantum.ErrorCorrection.liftOp`,
  `Cslib.Quantum.ErrorCorrection.IsSupportedOn`, `Cslib.Quantum.ErrorCorrection.oneLocalOp`,
  `Cslib.Quantum.ErrorCorrection.HasDistance`, `Cslib.Quantum.ErrorCorrection.transversalMatrix`,
  `Cslib.Quantum.ErrorCorrection.ActsTriviallyOnCode`: multi-qudit bipartitions, locality, code
  distance, and transversal operators.

## Main results

* `Cslib.Quantum.ErrorCorrection.IsCodeProjector.trace_eq_codeDim`: `Tr(P) = codeDim P`.
* `Cslib.Quantum.ErrorCorrection.IsCodeProjector.exists_orthonormalBasis`: orthonormal basis of
  the code subspace decomposing `P = ∑ r, |ψ_r⟩⟨ψ_r|`.
* `Cslib.Quantum.ErrorCorrection.exists_smul_of_forall_unit_eigenvector`: a matrix whose action
  scales every unit code vector acts as a single scalar multiple on `P`.
* `Cslib.Quantum.ErrorCorrection.knillLaflamme_matrix_linear_comb`: linear recombination of Kraus
  operators conjugates the Knill-Laflamme matrix `c` to `Mᴴ * c * M`.
* `Cslib.Quantum.ErrorCorrection.posSemidef_of_knillLaflamme`,
  `Cslib.Quantum.ErrorCorrection.isDensityMatrix_of_knillLaflamme`: on a nonzero code, the
  Knill-Laflamme matrix is positive semidefinite, and a density matrix when `E` is CPTP.
* `Cslib.Quantum.ErrorCorrection.exists_diagonalized_kraus`: spectral diagonalization of a CPTP
  Knill-Laflamme error channel into an equivalent Kraus family with diagonal correlation matrix.
* `Cslib.Quantum.ErrorCorrection.knillLaflamme_of_exists_recovery`: recovery implies the
  Knill-Laflamme condition.
* `Cslib.Quantum.ErrorCorrection.exists_recovery_linear_of_knillLaflamme`: the Knill-Laflamme
  condition for a CPTP error channel yields an explicit CPTP recovery channel via spectral
  diagonalization and polar partial isometries.
* `Cslib.Quantum.ErrorCorrection.knillLaflamme_iff_exists_recovery`: the exact bidirectional
  Knill-Laflamme theorem ([Nielsen and Chuang][NielsenChuang2010], Theorem 10.1).

## References

* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010],
  §10.3.1, Theorem 10.1
-/

public section

namespace Cslib.Quantum.ErrorCorrection

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

section CodeProjector

variable {ι ι' : Type*}

/-- An orthogonal projector `P` defining a finite-dimensional quantum code subspace. -/
structure IsCodeProjector [Fintype ι] (P : Matrix ι ι ℂ) : Prop where
  /-- A code projector is Hermitian. -/
  isHermitian : P.IsHermitian
  /-- A code projector is idempotent. -/
  idempotent : P * P = P

/-- The code subspace `range P` inside `EuclideanSpace ℂ ι`. -/
noncomputable def codeSubspace [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  LinearMap.range (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P).toLinearMap

/-- The complex dimension `K = dim_ℂ(range P)` of a quantum code. -/
noncomputable def codeDim [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : ℕ :=
  Module.finrank ℂ (codeSubspace P)

theorem codeDim_eq_rank [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    codeDim P = P.rank := by
  rw [codeDim, ← Matrix.finrank_range_mulVecLin]
  let e : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := EuclideanSpace.equiv ι ℂ
  have hmap : Submodule.map e.toLinearMap (codeSubspace P) = LinearMap.range P.mulVecLin := by
    ext v
    simp only [Submodule.mem_map, codeSubspace, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      exact ⟨φ.ofLp, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P (WithLp.toLp 2 w),
        ⟨WithLp.toLp 2 w, rfl⟩, rfl⟩
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq e (codeSubspace P)).symm

namespace IsCodeProjector

theorem posSemidef [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) : P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.isHermitian.eq, hP.idempotent]
  rw [h]
  exact posSemidef_conjTranspose_mul_self P

theorem conjTranspose_eq [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) : Pᴴ = P :=
  hP.isHermitian.eq

theorem mem_codeSubspace_iff [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ codeSubspace P ↔ P *ᵥ ψ.ofLp = ψ.ofLp := by
  rw [codeSubspace, LinearMap.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    change P *ᵥ (P *ᵥ φ.ofLp) = P *ᵥ φ.ofLp
    rw [mulVec_mulVec, hP.idempotent]
  · intro hψ
    refine ⟨ψ, ?_⟩
    ext i
    exact congrFun hψ i

theorem mulVec_of_mem_codeSubspace [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) {ψ : EuclideanSpace ℂ ι} (hψ : ψ ∈ codeSubspace P) :
    P *ᵥ ψ.ofLp = ψ.ofLp :=
  (hP.mem_codeSubspace_iff ψ).mp hψ

private theorem eigenvalues_eq_zero_or_one [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) (i : ι) :
    hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 := by
  set v := hP.isHermitian.eigenvectorBasis i
  set μ := hP.isHermitian.eigenvalues i
  have hv : P *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := hP.isHermitian.mulVec_eigenvectorBasis i
  have hv_ne : v.ofLp ≠ 0 := fun h0 =>
    hP.isHermitian.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
  have hsq : ((μ * μ : ℝ) : ℂ) • v.ofLp = (μ : ℂ) • v.ofLp := by
    rw [Complex.ofReal_mul, ← smul_smul, ← hv, ← mulVec_smul, ← hv, mulVec_mulVec, hP.idempotent]
  have hμ : μ * μ = μ := Complex.ofReal_injective (smul_left_injective ℂ hv_ne hsq)
  rcases mul_eq_zero.mp (show μ * (μ - 1) = 0 by linarith) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- The trace of an orthogonal code projector equals the dimension of its code subspace. -/
theorem trace_eq_codeDim [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) : P.trace = (codeDim P : ℂ) := by
  rw [hP.isHermitian.trace_eq_sum_eigenvalues, codeDim_eq_rank P,
    hP.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hP.eigenvalues_eq_zero_or_one i with h | h <;> simp [h]

theorem ne_zero_iff_codeDim_pos [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) : P ≠ 0 ↔ 0 < codeDim P := by
  constructor
  · intro hne
    by_contra h0
    have hdim : codeDim P = 0 := Nat.eq_zero_of_not_pos h0
    have htr : P.trace = 0 := by rw [hP.trace_eq_codeDim, hdim, Nat.cast_zero]
    exact hne ((hP.posSemidef.trace_eq_zero_iff).mp htr)
  · intro hpos h0
    have htr : (codeDim P : ℂ) = 0 := by rw [← hP.trace_eq_codeDim, h0, trace_zero]
    exact Nat.ne_of_gt hpos (Nat.cast_eq_zero.mp htr)

theorem one_sub [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) :
    IsCodeProjector (1 - P) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP.conjTranspose_eq]
  idempotent := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      hP.idempotent]
    ext i j
    simp

theorem mul_of_commute [Fintype ι] {P Q : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    (hQ : IsCodeProjector Q) (hPQ : P * Q = Q * P) : IsCodeProjector (P * Q) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_mul, hP.conjTranspose_eq, hQ.conjTranspose_eq, hPQ]
  idempotent := by
    calc (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * (P * Q) * Q := by rw [hPQ]
      _ = (P * P) * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = P * Q := by rw [hP.idempotent, hQ.idempotent]

/-- `(1 + g) / 2` is an orthogonal code projector for any Hermitian involution `g`. -/
theorem of_hermitian_involution [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℂ}
    (hgH : g.IsHermitian) (hg2 : g * g = 1) :
    IsCodeProjector (((2 : ℂ)⁻¹) • (1 + g)) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hgH.eq]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [h2]
  idempotent := by
    rw [smul_mul_smul_comm, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hg2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring

/-- A finite sum of pairwise orthogonal code projectors is a code projector. -/
theorem sum_orthogonal [Fintype ι] {α : Type*} (s : Finset α) (P : α → Matrix ι ι ℂ)
    (hP : ∀ a ∈ s, IsCodeProjector (P a))
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → P a * P b = 0) :
    IsCodeProjector (∑ a ∈ s, P a) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun a ha => (hP a ha).conjTranspose_eq
  idempotent := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single a]
    · exact (hP a ha).idempotent
    · intro b hb hba
      exact horth a ha b hb (Ne.symm hba)
    · intro ha'; exact absurd ha ha'

/-- The pure-state projector `|v⟩⟨v|` of a unit vector `v` is a code projector. -/
theorem of_pureState [Fintype ι] {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    IsCodeProjector (pureState v) :=
  ⟨(isDensityMatrix_pureState hv).posSemidef.isHermitian, pureState_mul_self_of_norm_eq_one v hv⟩

/-- Conjugating a code projector by a unitary matrix yields a code projector. -/
theorem conj_unitary [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    IsCodeProjector (U * P * Uᴴ) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hP.conjTranspose_eq, Matrix.mul_assoc]
  idempotent := by
    have hU'U : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    calc (U * P * Uᴴ) * (U * P * Uᴴ)
        = U * P * ((Uᴴ * U) * (P * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = U * (P * P) * Uᴴ := by
          rw [hU'U, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = U * P * Uᴴ := by rw [hP.idempotent]

/-- Reindexing a code projector by an equivalence yields a code projector. -/
theorem submatrix_equiv [Fintype ι] [Fintype ι'] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    (e : ι' ≃ ι) :
    IsCodeProjector (P.submatrix e e) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_submatrix, hP.conjTranspose_eq]
  idempotent := by
    rw [Matrix.submatrix_mul_equiv P P e e e, hP.idempotent]

/-- If two code projectors satisfy `P * Q * P = P`, then every vector fixed by `P` is also fixed
by `Q`. -/
theorem mulVec_eq_self_of_proj_sandwich [Fintype ι] {P Q : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) (hQ : IsCodeProjector Q) (hPQP : P * Q * P = P)
    {v : ι → ℂ} (hv : P *ᵥ v = v) :
    Q *ᵥ v = v := by
  classical
  have hdot : star v ⬝ᵥ ((1 - Q) *ᵥ v) = 0 := by
    have hQP : star v ⬝ᵥ (Q *ᵥ v) = star v ⬝ᵥ v := by
      calc star v ⬝ᵥ (Q *ᵥ v)
          = star (P *ᵥ v) ⬝ᵥ (Q *ᵥ (P *ᵥ v)) := by rw [hv]
        _ = (star v ᵥ* Pᴴ) ⬝ᵥ (Q *ᵥ (P *ᵥ v)) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ ((P * Q * P) *ᵥ v) := by
            rw [hP.conjTranspose_eq, ← dotProduct_mulVec]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star v ⬝ᵥ v := by rw [hPQP, hv]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hQP, sub_self]
  have h0 : (1 - Q) *ᵥ v = 0 := hQ.one_sub.posSemidef.dotProduct_mulVec_zero_iff.mp hdot
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  exact h0.symm

/-- Every code projector `P` admits an orthonormal basis of its code subspace
`v : Fin (codeDim P) → EuclideanSpace ℂ ι` such that `P = ∑ r, pureState (v r)`. -/
theorem exists_orthonormalBasis [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) :
    ∃ v : Fin (codeDim P) → EuclideanSpace ℂ ι,
      Orthonormal ℂ v ∧ (∀ r, P *ᵥ (v r).ofLp = (v r).ofLp) ∧
        P = ∑ r, pureState (v r) := by
  let S : Finset ι := Finset.univ.filter (fun i => hP.isHermitian.eigenvalues i ≠ 0)
  have hcard : S.card = codeDim P := by
    rw [codeDim_eq_rank P, hP.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  let e : Fin (codeDim P) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let v : Fin (codeDim P) → EuclideanSpace ℂ ι := fun r =>
    hP.isHermitian.eigenvectorBasis (e r).val
  have heig_one : ∀ k : S, hP.isHermitian.eigenvalues k.val = 1 := fun k =>
    (hP.eigenvalues_eq_zero_or_one k.val).resolve_left (Finset.mem_filter.mp k.property).2
  refine ⟨v, hP.isHermitian.eigenvectorBasis.orthonormal.comp (fun r => (e r).val)
      (Subtype.val_injective.comp e.injective),
    fun r => by simpa [v, heig_one (e r)] using hP.isHermitian.mulVec_eigenvectorBasis (e r).val,
    ?_⟩
  conv_lhs => rw [hermitian_eq_sum_pureState hP.isHermitian]
  rw [← Finset.sum_filter_of_ne (p := fun k => hP.isHermitian.eigenvalues k ≠ 0)
      (fun k _ hk h0 => hk (by simp [h0])),
    ← Finset.sum_attach S]
  refine Fintype.sum_equiv e.symm _ _ fun k => ?_
  simp [v, heig_one k]

end IsCodeProjector

/-- A density matrix supported on the code subspace `range P`. -/
structure IsCodeState [Fintype ι] (P ρ : Matrix ι ι ℂ) : Prop where
  /-- The sandwich identity describes support for an orthogonal projector. -/
  projector : IsCodeProjector P
  /-- A code state is a density matrix. -/
  isDensityMatrix : IsDensityMatrix ρ
  /-- A code state is supported on the code subspace. -/
  supported : P * ρ * P = ρ

theorem isCodeState_pureState [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hmem : P *ᵥ ψ.ofLp = ψ.ofLp) :
    IsCodeState P (pureState ψ) where
  projector := hP
  isDensityMatrix := isDensityMatrix_pureState hψ
  supported := by
    calc P * pureState ψ * P = P * pureState ψ * Pᴴ := by rw [hP.conjTranspose_eq]
      _ = pureState (WithLp.toLp 2 (P *ᵥ ψ.ofLp)) := mul_pureState_mul_conjTranspose P ψ
      _ = pureState ψ := by rw [hmem]

/-- For a unit vector `ψ` in `EuclideanSpace ℂ ι`, `star ψ.ofLp ⬝ᵥ ψ.ofLp = 1`. -/
theorem star_dotProduct_self_eq_one [Fintype ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
  rw [Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq, hψ, Complex.ofReal_one,
    one_pow]

/-- Entries of the Gram matrix of an orthonormal family `v : α → EuclideanSpace ℂ ι` in
`star`-`dotProduct` form: `star (v i).ofLp ⬝ᵥ (v j).ofLp = if i = j then 1 else 0`. -/
theorem orthonormal_star_dotProduct [Fintype ι] {α : Type*} [DecidableEq α]
    {v : α → EuclideanSpace ℂ ι} (hv : Orthonormal ℂ v) (i j : α) :
    star (v i).ofLp ⬝ᵥ (v j).ofLp = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    exact star_dotProduct_self_eq_one (hv.1 i)
  · simp only [hij, ite_false]
    have h : inner ℂ (v i) (v j) = 0 := hv.2 hij
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm] using h

/-- Action of a pure-state projector `|ψ⟩⟨ψ|` on a vector `v`:
`(|ψ⟩⟨ψ|) *ᵥ v = (star ψ.ofLp ⬝ᵥ v) • ψ.ofLp`. -/
theorem pureState_mulVec [Fintype ι] (ψ : EuclideanSpace ℂ ι) (v : ι → ℂ) :
    pureState ψ *ᵥ v = (star ψ.ofLp ⬝ᵥ v) • ψ.ofLp := by
  ext i
  sum_ring [mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]

/-- If every unit vector in the code subspace `range P` is an eigenvector of `M`, then `M` acts as
a single scalar multiple of the identity on `range P`, i.e., `M * P = μ • P`. -/
theorem exists_smul_of_forall_unit_eigenvector [Fintype ι] {P M : Matrix ι ι ℂ}
    (hP : IsCodeProjector P)
    (heig : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → P *ᵥ ψ.ofLp = ψ.ofLp →
      ∃ c : ℂ, M *ᵥ ψ.ofLp = c • ψ.ofLp) :
    ∃ μ : ℂ, M * P = μ • P := by
  classical
  by_cases h0 : P = 0
  · exact ⟨0, by simp [h0]⟩
  · have hvec : ∀ ψ : EuclideanSpace ℂ ι, P *ᵥ ψ.ofLp = ψ.ofLp →
        ∃ c : ℂ, M *ᵥ ψ.ofLp = c • ψ.ofLp := by
      intro ψ hψ
      by_cases hψ0 : ψ = 0
      · exact ⟨0, by simp [hψ0]⟩
      · have hn : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ0
        let a : ℂ := (‖ψ‖ : ℂ)
        have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hn
        let u : EuclideanSpace ℂ ι := a⁻¹ • ψ
        obtain ⟨c, hc⟩ := heig u (by simp [u, a, norm_smul, inv_mul_cancel₀ hn])
          (by simp only [u, WithLp.ofLp_smul, mulVec_smul, hψ])
        refine ⟨c, ?_⟩
        have hψ_eq : ψ = a • u := (smul_inv_smul₀ ha ψ).symm
        rw [hψ_eq, WithLp.ofLp_smul, mulVec_smul, hc, smul_comm]
    obtain ⟨v, hv_orth, hv_mem, hP_eq⟩ := hP.exists_orthonormalBasis
    let r0 : Fin (codeDim P) := ⟨0, hP.ne_zero_iff_codeDim_pos.mp h0⟩
    obtain ⟨μ, hμ⟩ := hvec (v r0) (hv_mem r0)
    have hsame : ∀ r : Fin (codeDim P), M *ᵥ (v r).ofLp = μ • (v r).ofLp := by
      intro r
      by_cases hrr0 : r = r0
      · exact hrr0 ▸ hμ
      · obtain ⟨cr, hcr⟩ := hvec (v r) (hv_mem r)
        obtain ⟨cs, hcs⟩ := hvec (v r0 + v r) (by simp [mulVec_add, hv_mem r0, hv_mem r])
        have hlin : (cs - μ) • v r0 + (cs - cr) • v r = 0 := by
          apply WithLp.ofLp_injective 2
          have h1 : cs • ((v r0).ofLp + (v r).ofLp) = μ • (v r0).ofLp + cr • (v r).ofLp := by
            rw [← hμ, ← hcr, ← mulVec_add]
            simpa [WithLp.ofLp_add] using hcs.symm
          ext k
          have hk := congrFun h1 k
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
          linear_combination hk
        have hcoeff := (linearIndependent_iff'.mp hv_orth.linearIndependent) {r0, r}
          (fun k => if k = r0 then cs - μ else cs - cr)
          (by simp [Finset.sum_pair (Ne.symm hrr0), hrr0, hlin])
        have hcs_μ : cs = μ := sub_eq_zero.mp (by simpa using hcoeff r0 (by simp))
        have hcs_cr : cs = cr := sub_eq_zero.mp (by simpa [hrr0] using hcoeff r (by simp))
        rw [hcr, ← hcs_cr, hcs_μ]
    refine ⟨μ, ?_⟩
    rw [hP_eq, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ext i j
    calc (M * pureState (v r)) i j
        = (M *ᵥ (v r).ofLp) i * star ((v r).ofLp j) := by
            simp only [Matrix.mul_apply, pureState_apply, mulVec, dotProduct, Finset.sum_mul,
              mul_assoc]
      _ = (μ • pureState (v r)) i j := by simp [hsame r, pureState_apply, mul_assoc]

end CodeProjector

/-! ### Kraus channels and CPTP maps -/

section Kraus

variable {ι ι' ι'' α β : Type*}

/-- Application of a `Fintype`-indexed Kraus family `E` to a matrix `ρ`:
`∑ a, E a * ρ * (E a)ᴴ`.

API boundary note: `Cslib.Quantum.krausApply` in
`CslibFrontier.Foundations.Quantum.DensityMatrix.QRACApplications` takes an explicit `Finset β`
index set and lives in a leaf QRAC/Holevo application module; we keep this `Fintype`-indexed
specialization in `ErrorCorrection` so the QECC foundations remain directly atop
`Cslib.Quantum.DensityMatrix` without importing Holevo/QRAC machinery. -/
@[expose] def krausApply [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix ι' ι' ℂ :=
  ∑ a, E a * ρ * (E a)ᴴ

/-- Trace-preservation (completeness) condition for a Kraus family: `∑ a, (E a)ᴴ * E a = 1`. -/
@[expose] def IsCPTP [DecidableEq ι] [Fintype ι'] [Fintype α] (E : α → Matrix ι' ι ℂ) : Prop :=
  ∑ a, (E a)ᴴ * E a = 1

theorem krausApply_add [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ) (ρ σ : Matrix ι ι ℂ) :
    krausApply E (ρ + σ) = krausApply E ρ + krausApply E σ := by
  simp only [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem krausApply_smul [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ) (c : ℂ)
    (ρ : Matrix ι ι ℂ) :
    krausApply E (c • ρ) = c • krausApply E ρ := by
  simp only [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem krausApply_zero [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ) : krausApply E 0 = 0 := by
  simp [krausApply]

theorem posSemidef_krausApply [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (krausApply E ρ).PosSemidef :=
  posSemidef_sum _ fun a _ => hρ.mul_mul_conjTranspose_same (E a)

theorem trace_krausApply_of_isCPTP [Fintype ι] [DecidableEq ι] [Fintype ι'] [Fintype α]
    {E : α → Matrix ι' ι ℂ} (hE : IsCPTP E) (ρ : Matrix ι ι ℂ) :
    (krausApply E ρ).trace = ρ.trace := by
  calc (krausApply E ρ).trace
      = ∑ a, (E a * ρ * (E a)ᴴ).trace := by rw [krausApply, trace_sum]
    _ = ∑ a, ((E a)ᴴ * E a * ρ).trace := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ a, (E a)ᴴ * E a) * ρ).trace := by rw [← trace_sum, Matrix.sum_mul]
    _ = ρ.trace := by rw [hE, Matrix.one_mul]

/-- A `Fintype`-indexed CPTP Kraus channel maps density matrices to density matrices (mirroring
`Cslib.Quantum.isDensityMatrix_krausApply` for the `Fintype`-indexed `krausApply` API). -/
theorem IsCPTP.isDensityMatrix [Fintype ι] [DecidableEq ι] [Fintype ι'] [Fintype α]
    {E : α → Matrix ι' ι ℂ} (hE : IsCPTP E) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (krausApply E ρ) :=
  ⟨posSemidef_krausApply E hρ.posSemidef, by rw [trace_krausApply_of_isCPTP hE, hρ.trace_eq_one]⟩

theorem krausApply_comp [Fintype ι] [Fintype ι'] [Fintype α] [Fintype β]
    (R : β → Matrix ι'' ι' ℂ) (E : α → Matrix ι' ι ℂ) (ρ : Matrix ι ι ℂ) :
    krausApply R (krausApply E ρ) =
      ∑ k : β, ∑ a : α, (R k * E a) * ρ * (R k * E a)ᴴ := by
  simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- Unitary recombination of Kraus operators defines the exact same quantum channel. -/
theorem krausApply_unitary_recombine [Fintype ι] [Fintype α] [DecidableEq α]
    (E : α → Matrix ι' ι ℂ) {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    (ρ : Matrix ι ι ℂ) :
    krausApply (fun k => ∑ a, U a k • E a) ρ = krausApply E ρ := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hU)
  simp only [krausApply, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ a : α, (∑ k : α, (star (U b k) * U a k) • (E a * ρ * (E b)ᴴ)) =
      (if a = b then (1 : ℂ) else 0) • (E a * ρ * (E b)ᴴ) := by
    intro a
    rw [← Finset.sum_smul]
    congr 1
    have h := congrFun (congrFun hUU a) b
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp_rw [hinner]
  simp

end Kraus

/-! ### The Knill-Laflamme theorem -/

section KnillLaflamme

variable {ι α : Type*}

/-- The **Knill-Laflamme condition** for a code projector `P` and error family `E`:
there exists a matrix `c` such that `P * (E a)ᴴ * E b * P = c a b • P` for all `a, b`. -/
@[expose] def KnillLaflammeCondition [Fintype ι] (P : Matrix ι ι ℂ) (E : α → Matrix ι ι ℂ) :
    Prop :=
  ∃ c : Matrix α α ℂ, ∀ a b, P * (E a)ᴴ * E b * P = c a b • P

/-- Existence of a CPTP recovery channel `R` inverting `E` on all code states of `P`. -/
@[expose] def ExistsRecoveryChannel [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : Matrix ι ι ℂ) (E : α → Matrix ι ι ℂ) : Prop :=
  IsCodeProjector P ∧ ∃ (β : Type) (_ : Fintype β) (R : β → Matrix ι ι ℂ),
    IsCPTP R ∧ ∀ ρ, IsCodeState P ρ → krausApply R (krausApply E ρ) = ρ

/-- Existence of a CPTP recovery channel `R` inverting `E` on all matrices supported on `P`. -/
@[expose] def ExistsRecoveryChannelLinear [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : Matrix ι ι ℂ) (E : α → Matrix ι ι ℂ) : Prop :=
  IsCodeProjector P ∧ ∃ (β : Type) (_ : Fintype β) (R : β → Matrix ι ι ℂ),
    IsCPTP R ∧ ∀ ρ, P * ρ * P = ρ → krausApply R (krausApply E ρ) = ρ

/-- Linear recombination `F j = ∑ a, M a j • E a` of Kraus operators satisfying the Knill-Laflamme
relation with matrix `c` satisfies the Knill-Laflamme relation with the congruent matrix
`Mᴴ * c * M`. -/
theorem knillLaflamme_matrix_linear_comb [Fintype ι] [Fintype α] {β : Type*}
    {P : Matrix ι ι ℂ} {E : α → Matrix ι ι ℂ} {c : Matrix α α ℂ}
    (hc : ∀ a b, P * (E a)ᴴ * E b * P = c a b • P) (M : Matrix α β ℂ) (j k : β) :
    P * (∑ a, M a j • E a)ᴴ * (∑ b, M b k • E b) * P = (Mᴴ * c * M) j k • P := by
  simp only [conjTranspose_sum, conjTranspose_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm (a b : α) : (M b k * star (M a j)) • (P * (E a)ᴴ * E b * P) =
      (star (M a j) * c a b * M b k) • P := by
    rw [hc a b, smul_smul]
    congr 1; ring
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  sum_ring [Matrix.mul_apply, conjTranspose_apply]

/-- The Knill-Laflamme condition is closed under taking finite linear combinations of errors. -/
theorem knillLaflamme_linear_span [Fintype ι] [Fintype α] {β : Type*} {P : Matrix ι ι ℂ}
    {E : α → Matrix ι ι ℂ} (hKL : KnillLaflammeCondition P E)
    (M : β → α → ℂ) : KnillLaflammeCondition P (fun j => ∑ a, M j a • E a) := by
  obtain ⟨c, hc⟩ := hKL
  exact ⟨(Matrix.transpose M)ᴴ * c * Matrix.transpose M,
    knillLaflamme_matrix_linear_comb hc (Matrix.transpose M)⟩

/-- Quadratic form of a conjugated pure state: `φ† (M |ψ⟩⟨ψ| Mᴴ) φ = ‖φ† (M ψ)‖²`. -/
private theorem pureState_conj_quadForm [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (φ : ι → ℂ) :
    star φ ⬝ᵥ ((M * pureState ψ * Mᴴ) *ᵥ φ) =
      ((‖star φ ⬝ᵥ (M *ᵥ ψ.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_pureState_mul_conjTranspose, pureState_mulVec, dotProduct_smul, smul_eq_mul,
    WithLp.ofLp_toLp]
  have hconj : star (M *ᵥ ψ.ofLp) ⬝ᵥ φ = star (star φ ⬝ᵥ (M *ᵥ ψ.ofLp)) := by
    simp [dotProduct, mul_comm]
  rw [hconj, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- **Necessity of Knill-Laflamme**: if a CPTP recovery channel `R` recovers all code states of
`P` after `E`, then `E` satisfies the Knill-Laflamme condition on `P`. -/
theorem knillLaflamme_of_exists_recovery [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} {E : α → Matrix ι ι ℂ}
    (hrec : ExistsRecoveryChannel P E) : KnillLaflammeCondition P E := by
  obtain ⟨hP, β, _, R, hR_cptp, hR_rec⟩ := hrec
  have hscalar : ∀ (k : β) (a : α), ∃ μ : ℂ, (R k * E a) * P = μ • P := by
    intro k a
    refine exists_smul_of_forall_unit_eigenvector hP fun ψ hψ hmem => ?_
    have hrecψ := hR_rec (pureState ψ) (isCodeState_pureState hP hψ hmem)
    rw [krausApply_comp] at hrecψ
    let w : ι → ℂ := (R k * E a) *ᵥ ψ.ofLp
    have horth : ∀ φ : ι → ℂ, star φ ⬝ᵥ ψ.ofLp = 0 → star φ ⬝ᵥ w = 0 := by
      intro φ hφ
      have h0 : star φ ⬝ᵥ (pureState ψ *ᵥ φ) = 0 := by
        rw [pureState_mulVec, dotProduct_smul, hφ, smul_zero]
      rw [← hrecψ] at h0
      simp only [sum_mulVec, dotProduct_sum, pureState_conj_quadForm,
        ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h0
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h0 k (Finset.mem_univ k)
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hk0 a
        (Finset.mem_univ a)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
    let c : ℂ := star ψ.ofLp ⬝ᵥ w
    let r : ι → ℂ := w - c • ψ.ofLp
    have hr_orth : star r ⬝ᵥ ψ.ofLp = 0 := by
      have h1 : star ψ.ofLp ⬝ᵥ r = 0 := by
        simp [r, c, dotProduct_sub, dotProduct_smul, star_dotProduct_self_eq_one hψ]
      have h2 : star r ⬝ᵥ ψ.ofLp = star (star ψ.ofLp ⬝ᵥ r) := by simp [dotProduct, mul_comm]
      rw [h2, h1, star_zero]
    have hrr : star r ⬝ᵥ r = 0 := by
      simp only [r, dotProduct_sub, dotProduct_smul, horth r hr_orth, hr_orth, smul_zero, sub_self]
    exact ⟨c, sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hrr)⟩
  choose μ hμ using hscalar
  refine ⟨fun a b => ∑ k : β, star (μ k a) * μ k b, fun a b => ?_⟩
  have hsum : ∑ k : β, (R k * E a * P)ᴴ * (R k * E b * P) = P * (E a)ᴴ * E b * P := by
    calc ∑ k : β, (R k * E a * P)ᴴ * (R k * E b * P)
        = ∑ k : β, P * (E a)ᴴ * ((R k)ᴴ * R k) * E b * P :=
            Finset.sum_congr rfl fun k _ => by
              simp only [conjTranspose_mul, hP.conjTranspose_eq, Matrix.mul_assoc]
      _ = P * (E a)ᴴ * (∑ k : β, (R k)ᴴ * R k) * E b * P := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = P * (E a)ᴴ * E b * P := by rw [hR_cptp, Matrix.mul_one]
  rw [← hsum]
  simp_rw [hμ]
  simp only [conjTranspose_smul, hP.conjTranspose_eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hP.idempotent, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- On a nonzero code projector `P`, any matrix `c` witnessing the Knill-Laflamme condition
`P * (E a)ᴴ * E b * P = c a b • P` is positive semidefinite (it is the Gram matrix of
`a ↦ E a *ᵥ ψ` for any unit code vector `ψ`). -/
theorem posSemidef_of_knillLaflamme [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    (hP0 : P ≠ 0) {E : α → Matrix ι ι ℂ} {c : Matrix α α ℂ}
    (hc : ∀ a b, P * (E a)ᴴ * E b * P = c a b • P) : c.PosSemidef := by
  classical
  obtain ⟨v, hv_orth, hv_mem, _⟩ := hP.exists_orthonormalBasis
  let ψ := v ⟨0, hP.ne_zero_iff_codeDim_pos.mp hP0⟩
  have hψ_norm : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := star_dotProduct_self_eq_one (hv_orth.1 _)
  have hψ_mem : P *ᵥ ψ.ofLp = ψ.ofLp := hv_mem _
  let A : Matrix ι α ℂ := fun i a => (E a *ᵥ ψ.ofLp) i
  have hc_eq : c = Aᴴ * A := by
    ext a b
    have hab := congrArg (fun M : Matrix ι ι ℂ => star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)) (hc a b)
    simp only [smul_mulVec, dotProduct_smul, hψ_mem, smul_eq_mul, hψ_norm, mul_one,
      Matrix.mul_assoc, ← mulVec_mulVec] at hab
    rw [← hab, dotProduct_mulVec, ← hP.conjTranspose_eq, ← star_mulVec, hψ_mem,
      dotProduct_mulVec, ← star_mulVec]
    rfl
  exact hc_eq ▸ posSemidef_conjTranspose_mul_self A

/-- For a CPTP error channel `E` on a nonzero code projector `P`, any Knill-Laflamme matrix `c` is
a density matrix (`c.PosSemidef` and `c.trace = 1`). -/
theorem isDensityMatrix_of_knillLaflamme [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) (hP0 : P ≠ 0)
    {E : α → Matrix ι ι ℂ} (hE : IsCPTP E) {c : Matrix α α ℂ}
    (hc : ∀ a b, P * (E a)ᴴ * E b * P = c a b • P) : IsDensityMatrix c := by
  refine ⟨posSemidef_of_knillLaflamme hP hP0 hc, ?_⟩
  have hsum : c.trace • P = P := by
    calc c.trace • P = ∑ a : α, c a a • P := by rw [trace, Finset.sum_smul]; rfl
      _ = ∑ a : α, P * (E a)ᴴ * E a * P := Finset.sum_congr rfl fun a _ => (hc a a).symm
      _ = P * (∑ a : α, (E a)ᴴ * E a) * P := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = P := by rw [hE, Matrix.mul_one, hP.idempotent]
  have hsub : (c.trace - 1) • P = 0 := by rw [sub_smul, one_smul, hsum, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hP0)

/-- Any CPTP error channel `E` satisfying the Knill-Laflamme condition on a nonzero code `P` admits
a unitarily equivalent Kraus representation `F` whose Knill-Laflamme matrix is diagonal with
nonnegative real eigenvalues `d` summing to `1`. -/
theorem exists_diagonalized_kraus [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) (hP0 : P ≠ 0)
    {E : α → Matrix ι ι ℂ} (hE : IsCPTP E) (hKL : KnillLaflammeCondition P E) :
    ∃ (F : α → Matrix ι ι ℂ) (d : α → ℝ),
      (∀ ρ, krausApply F ρ = krausApply E ρ) ∧
      (∀ k, 0 ≤ d k) ∧
      ∑ k, d k = 1 ∧
      (∀ k l, P * (F k)ᴴ * F l * P = (if k = l then (d k : ℂ) else 0) • P) := by
  obtain ⟨c, hc⟩ := hKL
  have hc_dm := isDensityMatrix_of_knillLaflamme hP hP0 hE hc
  let hH := hc_dm.posSemidef.isHermitian
  let U : Matrix α α ℂ := hH.eigenvectorUnitary
  let d : α → ℝ := hH.eigenvalues
  have hdiag : Uᴴ * c * U = diagonal (fun k => (d k : ℂ)) := by
    simpa [U, d, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose, Function.comp_def]
      using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hd_sum : ∑ k, d k = 1 := by
    apply Complex.ofReal_injective
    simpa only [d, Complex.ofReal_sum, Complex.ofReal_one, RCLike.ofReal_eq_complex_ofReal] using
      hH.trace_eq_sum_eigenvalues.symm.trans hc_dm.trace_eq_one
  refine ⟨fun k => ∑ a, U a k • E a, d,
    fun ρ => krausApply_unitary_recombine E hH.eigenvectorUnitary.property ρ,
    hc_dm.posSemidef.eigenvalues_nonneg, hd_sum,
    fun k l => by rw [knillLaflamme_matrix_linear_comb hc U k l, hdiag, diagonal_apply]⟩

/-- Polar partial isometry `W_k = d_k^{-1/2} F_k P` (or `0` when `d_k ≤ 0`) mapping the code
subspace `range P` isometrically onto the `k`-th error syndrome subspace. -/
private noncomputable def klPolarIsometry [Fintype ι] (P : Matrix ι ι ℂ)
    (F : α → Matrix ι ι ℂ) (d : α → ℝ) (k : α) : Matrix ι ι ℂ :=
  if 0 < d k then (((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) • (F k * P) else 0

/-- Canonical Nielsen-Chuang recovery Kraus family `{Q_⊥, W_kᴴ}` built from the polar partial
isometries `W_k` of a diagonalized error family `(F, d)`. -/
private noncomputable def klRecoveryKraus [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : Matrix ι ι ℂ) (F : α → Matrix ι ι ℂ) (d : α → ℝ) : Option α → Matrix ι ι ℂ
  | none => 1 - ∑ k : α, klPolarIsometry P F d k * (klPolarIsometry P F d k)ᴴ
  | some k => (klPolarIsometry P F d k)ᴴ

private theorem klPolarIsometry_conjTranspose_mul [Fintype ι] [DecidableEq α] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) {F : α → Matrix ι ι ℂ} {d : α → ℝ}
    (hF : ∀ k l, P * (F k)ᴴ * F l * P = (if k = l then (d k : ℂ) else 0) • P) (k l : α) :
    (klPolarIsometry P F d k)ᴴ * klPolarIsometry P F d l = if k = l ∧ 0 < d k then P else 0 := by
  by_cases hk : 0 < d k <;> by_cases hl : 0 < d l
  · simp only [klPolarIsometry, hk, hl, ite_true, conjTranspose_smul, conjTranspose_mul,
      hP.conjTranspose_eq, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    rw [show P * (F k)ᴴ * (F l * P) = P * (F k)ᴴ * F l * P by simp only [Matrix.mul_assoc],
      hF k l, smul_smul]
    by_cases hkl : k = l
    · subst hkl
      have hsq : (((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) *
          (d k : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (le_of_lt hk), inv_mul_cancel₀ (ne_of_gt hk), Complex.ofReal_one]
      simp only [ite_true, and_self, hsq, one_smul]
    · simp [hkl]
  · have hne : k ≠ l := fun h => hl (h ▸ hk)
    simp [klPolarIsometry, hk, hl, hne]
  · simp [klPolarIsometry, hk, hl]
  · simp [klPolarIsometry, hk, hl]

private theorem klPolarIsometry_mul_proj [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    (F : α → Matrix ι ι ℂ) (d : α → ℝ) (k : α) :
    klPolarIsometry P F d k * P = klPolarIsometry P F d k := by
  by_cases hk : 0 < d k <;> simp [klPolarIsometry, hk, Matrix.mul_assoc, hP.idempotent]

private theorem klPolarIsometry_partial_isometry [Fintype ι] [DecidableEq α] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) {F : α → Matrix ι ι ℂ} {d : α → ℝ}
    (hF : ∀ k l, P * (F k)ᴴ * F l * P = (if k = l then (d k : ℂ) else 0) • P) (k : α) :
    klPolarIsometry P F d k * (klPolarIsometry P F d k)ᴴ * klPolarIsometry P F d k =
      klPolarIsometry P F d k := by
  rw [Matrix.mul_assoc, klPolarIsometry_conjTranspose_mul hP hF k k]
  by_cases hk : 0 < d k
  · simp [hk, klPolarIsometry_mul_proj hP F d k]
  · simp [hk, klPolarIsometry]

private theorem mul_proj_eq_sqrt_smul_klPolarIsometry [Fintype ι] [DecidableEq α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) {F : α → Matrix ι ι ℂ} {d : α → ℝ}
    (hd : ∀ k, 0 ≤ d k)
    (hF : ∀ k l, P * (F k)ᴴ * F l * P = (if k = l then (d k : ℂ) else 0) • P) (l : α) :
    F l * P = ((Real.sqrt (d l) : ℝ) : ℂ) • klPolarIsometry P F d l := by
  by_cases hl : 0 < d l
  · simp only [klPolarIsometry, hl, ite_true, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hl), Complex.ofReal_one,
      one_smul]
  · have hdl0 : d l = 0 := le_antisymm (not_lt.mp hl) (hd l)
    have hM : (F l * P)ᴴ * (F l * P) = 0 := by
      have hassoc : (F l * P)ᴴ * (F l * P) = P * (F l)ᴴ * F l * P := by
        rw [conjTranspose_mul, hP.conjTranspose_eq]
        simp only [Matrix.mul_assoc]
      rw [hassoc, hF l l]
      simp [hdl0]
    rw [conjTranspose_mul_self_eq_zero.mp hM, hdl0]
    simp

/-- If `M * P = s • P` on a Hermitian matrix `P`, then conjugation by `M` scales any `P`-supported
matrix `ρ` (`P * ρ * P = ρ`) by `s * star s`. -/
private theorem mul_conjTranspose_of_mul_proj_eq_smul [Fintype ι] {P M ρ : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hρ : P * ρ * P = ρ) {s : ℂ} (hM : M * P = s • P) :
    M * ρ * Mᴴ = (s * star s) • ρ := by
  have hMH : P * Mᴴ = star s • P := by
    simpa only [conjTranspose_mul, hP.eq, conjTranspose_smul] using congrArg conjTranspose hM
  calc M * ρ * Mᴴ = (M * P) * ρ * (P * Mᴴ) := by
        conv_lhs => rw [← hρ]
        simp only [Matrix.mul_assoc]
    _ = (s • P) * ρ * (star s • P) := by rw [hM, hMH]
    _ = (s * star s) • (P * ρ * P) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    _ = (s * star s) • ρ := by rw [hρ]

private theorem klRecoveryKraus_isCPTP [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) {F : α → Matrix ι ι ℂ} {d : α → ℝ}
    (hF : ∀ k l, P * (F k)ᴴ * F l * P = (if k = l then (d k : ℂ) else 0) • P) :
    IsCPTP (klRecoveryKraus P F d) := by
  let W := klPolarIsometry P F d
  let Q : α → Matrix ι ι ℂ := fun k => W k * (W k)ᴴ
  have hQ_proj : ∀ k, IsCodeProjector (Q k) := fun k =>
    ⟨by simp [Q, IsHermitian, conjTranspose_mul], by
      simp only [Q, W, ← Matrix.mul_assoc, klPolarIsometry_partial_isometry hP hF k]⟩
  have hQ_orth : ∀ k l, k ≠ l → Q k * Q l = 0 := fun k l hkl => by
    simp only [Q, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W k)ᴴ, klPolarIsometry_conjTranspose_mul hP hF k l]
    simp [hkl]
  have hQperp : IsCodeProjector (1 - ∑ k : α, Q k) :=
    (IsCodeProjector.sum_orthogonal Finset.univ Q (fun k _ => hQ_proj k)
      (fun k _ l _ hkl => hQ_orth k l hkl)).one_sub
  rw [IsCPTP, Fintype.sum_option]
  change (1 - ∑ k : α, Q k)ᴴ * (1 - ∑ k : α, Q k) + ∑ k : α, (W k)ᴴᴴ * (W k)ᴴ = 1
  rw [hQperp.conjTranspose_eq, hQperp.idempotent]
  simp only [conjTranspose_conjTranspose]
  exact sub_add_cancel 1 (∑ k : α, Q k)

private theorem krausApply_klRecoveryKraus [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) {F : α → Matrix ι ι ℂ}
    {d : α → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : ∑ k, d k = 1)
    (hF : ∀ k l, P * (F k)ᴴ * F l * P = (if k = l then (d k : ℂ) else 0) • P)
    {ρ : Matrix ι ι ℂ} (hρ : P * ρ * P = ρ) :
    krausApply (klRecoveryKraus P F d) (krausApply F ρ) = ρ := by
  let W := klPolarIsometry P F d
  have hW_orth : ∀ k l, (W k)ᴴ * W l = if k = l ∧ 0 < d k then P else 0 :=
    klPolarIsometry_conjTranspose_mul hP hF
  have hQperp_W : ∀ l : α, (1 - ∑ k : α, W k * (W k)ᴴ) * W l = 0 := fun l => by
    have hsum : (∑ k : α, W k * (W k)ᴴ) * W l = W l := by
      rw [Matrix.sum_mul, Finset.sum_eq_single l]
      · exact klPolarIsometry_partial_isometry hP hF l
      · intro k _ hkl
        simp only [Matrix.mul_assoc, hW_orth k l, hkl, false_and, ite_false, Matrix.mul_zero]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [Matrix.sub_mul, Matrix.one_mul, hsum, sub_self]
  rw [krausApply_comp, Fintype.sum_option]
  have hnone : ∑ l : α, (klRecoveryKraus P F d none * F l) * ρ *
      (klRecoveryKraus P F d none * F l)ᴴ = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    have hstep : (klRecoveryKraus P F d none * F l) * P = (0 : ℂ) • P := by
      rw [klRecoveryKraus, Matrix.mul_assoc,
        mul_proj_eq_sqrt_smul_klPolarIsometry hP hd_nonneg hF l, Matrix.mul_smul,
        hQperp_W l, smul_zero, zero_smul]
    simpa using mul_conjTranspose_of_mul_proj_eq_smul hP.isHermitian hρ hstep
  have hsome : ∀ k l : α, (klRecoveryKraus P F d (some k) * F l) * ρ *
      (klRecoveryKraus P F d (some k) * F l)ᴴ = (if k = l then (d l : ℂ) else 0) • ρ := by
    intro k l
    have hstep : (klRecoveryKraus P F d (some k) * F l) * P =
        (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) • P := by
      rw [klRecoveryKraus, Matrix.mul_assoc,
        mul_proj_eq_sqrt_smul_klPolarIsometry hP hd_nonneg hF l, Matrix.mul_smul, hW_orth k l]
      by_cases hkl : k = l
      · subst hkl
        by_cases hk : 0 < d k
        · simp [hk]
        · have hdk0 : d k = 0 := le_antisymm (not_lt.mp hk) (hd_nonneg k)
          simp [hdk0]
      · simp [hkl]
    rw [mul_conjTranspose_of_mul_proj_eq_smul hP.isHermitian hρ hstep]
    congr 1
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hd_nonneg l)]
    · simp
  rw [hnone, zero_add]
  simp_rw [hsome, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hd_sum, Complex.ofReal_one, one_smul]

/-- **Sufficiency of Knill-Laflamme**: for any CPTP error channel `E` satisfying the
Knill-Laflamme condition on a code projector `P`, there exists an explicit CPTP recovery channel
`R` (constructed via spectral diagonalization of `c`) recovering every matrix supported on `P`. -/
theorem exists_recovery_linear_of_knillLaflamme [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {E : α → Matrix ι ι ℂ} (hE : IsCPTP E) (hKL : KnillLaflammeCondition P E) :
    ExistsRecoveryChannelLinear P E := by
  classical
  refine ⟨hP, ?_⟩
  by_cases hP0 : P = 0
  · refine ⟨Unit, inferInstance, fun _ => 1, by simp [IsCPTP], fun ρ hρ => ?_⟩
    have hρ0 : ρ = 0 := by rw [← hρ, hP0, Matrix.zero_mul, Matrix.zero_mul]
    simp [hρ0, krausApply]
  · obtain ⟨F, d, hF_eq, hd_nonneg, hd_sum, hF_kl⟩ := exists_diagonalized_kraus hP hP0 hE hKL
    let R₀ := klRecoveryKraus P F d
    let eOpt : Fin (Fintype.card (Option α)) ≃ Option α := (Fintype.equivFin (Option α)).symm
    refine ⟨Fin (Fintype.card (Option α)), inferInstance, fun j => R₀ (eOpt j), ?_, ?_⟩
    · have hsum : ∑ j : Fin (Fintype.card (Option α)), (R₀ (eOpt j))ᴴ * R₀ (eOpt j) =
          ∑ x : Option α, (R₀ x)ᴴ * R₀ x :=
        Fintype.sum_equiv eOpt _ _ (fun _ => rfl)
      rw [IsCPTP, hsum]
      exact klRecoveryKraus_isCPTP hP hF_kl
    · intro ρ hρ
      have hkraus : krausApply (fun j => R₀ (eOpt j)) (krausApply E ρ) =
          krausApply R₀ (krausApply E ρ) :=
        Fintype.sum_equiv eOpt _ _ (fun _ => rfl)
      rw [hkraus, ← hF_eq ρ]
      exact krausApply_klRecoveryKraus hP hd_nonneg hd_sum hF_kl hρ

/-- **Knill-Laflamme (1997) QECC characterization** ([Nielsen and Chuang][NielsenChuang2010],
Theorem 10.1): a CPTP error channel `E` is recoverable on a code projector `P` if and only if
there exists a scalar matrix `c` such that `P * (E a)ᴴ * E b * P = c a b • P` for all `a, b`. -/
theorem knillLaflamme_iff_exists_recovery [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {E : α → Matrix ι ι ℂ} (hE : IsCPTP E) :
    KnillLaflammeCondition P E ↔ ExistsRecoveryChannel P E := by
  constructor
  · intro hKL
    obtain ⟨-, β, hβ, R, hR_cptp, hR_lin⟩ := exists_recovery_linear_of_knillLaflamme hP hE hKL
    exact ⟨hP, β, hβ, R, hR_cptp, fun ρ hρ => hR_lin ρ hρ.supported⟩
  · exact knillLaflamme_of_exists_recovery

/-- Bidirectional Knill-Laflamme equivalence with recovery on all matrices supported on `P`. -/
theorem knillLaflamme_iff_exists_recovery_linear [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {E : α → Matrix ι ι ℂ} (hE : IsCPTP E) :
    KnillLaflammeCondition P E ↔ ExistsRecoveryChannelLinear P E := by
  constructor
  · exact exists_recovery_linear_of_knillLaflamme hP hE
  · rintro ⟨-, β, hβ, R, hR_cptp, hR_lin⟩
    exact knillLaflamme_of_exists_recovery
      ⟨hP, β, hβ, R, hR_cptp, fun ρ hρ => hR_lin ρ hρ.supported⟩

end KnillLaflamme

/-! ### Multi-qudit registers, support, distance, and transversal operators -/

section QuditRegister

variable {n q : ℕ}

/-- Computational basis configurations of `n` qudits of local dimension `q`. -/
abbrev QuditConfig (n q : ℕ) := Fin n → Fin q

/-- Linear operators on the `n`-qudit state space `(ℂ^q)^{⊗ n}`. -/
abbrev QuditOp (n q : ℕ) := Matrix (QuditConfig n q) (QuditConfig n q) ℂ

/-- Canonical splitting of `n`-qudit computational basis configurations along a subset `S ⊆ Fin n`
and its complement `Sᶜ`. -/
@[expose] def configSplitEquiv (S : Finset (Fin n)) :
    QuditConfig n q ≃ (S → Fin q) × ((Sᶜ : Finset (Fin n)) → Fin q) where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun p i := if h : i ∈ S then p.fst ⟨i, h⟩ else p.snd ⟨i, Finset.mem_compl.mpr h⟩
  left_inv x := by
    funext i
    by_cases h : i ∈ S <;> simp [h]
  right_inv p := by
    ext i
    · simp [i.property]
    · have hi : i.val ∉ S := Finset.mem_compl.mp i.property
      simp [hi]

/-- Lift an operator `A` on the subsystem `S ⊆ Fin n` to the full `n`-qudit register by acting
as the identity outside `S`. -/
@[expose] def liftOp (S : Finset (Fin n)) (A : Matrix (S → Fin q) (S → Fin q) ℂ) :
    QuditOp n q :=
  fun x y => if ∀ i, i ∉ S → x i = y i then A (fun i => x i.val) (fun i => y i.val) else 0

/-- An operator `O` is supported on a subset `S ⊆ Fin n` of qudits if it is `A_S ⊗ I_{Sᶜ}` for
some operator `A_S` on `S`. -/
@[expose] def IsSupportedOn (S : Finset (Fin n)) (O : QuditOp n q) : Prop :=
  ∃ A : Matrix (S → Fin q) (S → Fin q) ℂ, O = liftOp S A

/-- A single-qudit operator `A` placed on site `i : Fin n` (acting as `I` on all `j ≠ i`). -/
@[expose] def oneLocalOp (i : Fin n) (A : Matrix (Fin q) (Fin q) ℂ) : QuditOp n q :=
  fun x y => if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0

/-- A transversal (tensor-product) operator `⨂_{i : Fin n} U i` on `n` qudits. -/
@[expose] def transversalMatrix (U : Fin n → Matrix (Fin q) (Fin q) ℂ) : QuditOp n q :=
  fun x y => ∏ i : Fin n, U i (x i) (y i)

/-- Algebraic error-detection identity for supports of size below `d`. An arbitrary
matrix can satisfy this identity without representing a physical code. -/
@[expose] def DetectsBelow (P : QuditOp n q) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d → ∀ O : QuditOp n q, IsSupportedOn S O →
    ∃ c : ℂ, P * O * P = c • P

/-- An orthogonal code projector of dimension at least two has distance **at least** `d`
when it detects every error on fewer than `d` qudits. The dimension condition excludes
rank-zero and rank-one codes, for which the sandwich criterion is automatic. -/
structure HasDistance (P : QuditOp n q) (d : ℕ) : Prop where
  /-- The code is specified by an orthogonal projector. -/
  projector : IsCodeProjector P
  /-- The code encodes a nontrivial logical system. -/
  nontrivial : 2 ≤ codeDim P
  /-- The detection criterion for small supports. -/
  detects : DetectsBelow P d

/-- A unitary (or general) operator `U` acts trivially on the code subspace `P` up to a unit
global phase if `U * P = z • P` for some `z : ℂ` with `‖z‖ = 1`. -/
@[expose] def ActsTriviallyOnCode {ι : Type*} [Fintype ι] (P U : Matrix ι ι ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ U * P = z • P

theorem liftOp_apply (S : Finset (Fin n)) (A : Matrix (S → Fin q) (S → Fin q) ℂ)
    (x y : QuditConfig n q) :
    liftOp S A x y =
      if ∀ i, i ∉ S → x i = y i then A (fun i => x i.val) (fun i => y i.val) else 0 := by
  rfl

theorem liftOp_add (S : Finset (Fin n)) (A B : Matrix (S → Fin q) (S → Fin q) ℂ) :
    liftOp S (A + B) = liftOp S A + liftOp S B := by
  ext x y; simp only [liftOp_apply, Matrix.add_apply]; split_ifs <;> simp

theorem liftOp_smul (S : Finset (Fin n)) (c : ℂ) (A : Matrix (S → Fin q) (S → Fin q) ℂ) :
    liftOp S (c • A) = c • liftOp S A := by
  ext x y; simp only [liftOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem liftOp_one (S : Finset (Fin n)) : liftOp S (1 : Matrix (S → Fin q) (S → Fin q) ℂ) = 1 := by
  ext x y
  simp only [liftOp_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hout : ∀ i, i ∉ S → x i = y i
    · have hin : (fun i : S => x i.val) ≠ (fun i : S => y i.val) := by
        intro h
        apply hxy; funext i
        by_cases hi : i ∈ S
        · exact congrFun h ⟨i, hi⟩
        · exact hout i hi
      simp only [hxy, hin, ite_false, ite_self]
    · simp only [hout, hxy, ite_false]

theorem liftOp_conjTranspose (S : Finset (Fin n)) (A : Matrix (S → Fin q) (S → Fin q) ℂ) :
    (liftOp S A)ᴴ = liftOp S Aᴴ := by
  ext x y
  dsimp only [conjTranspose_apply, liftOp]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun i hi => (h1 i hi).symm) h2
  · exact absurd (fun i hi => (h2 i hi).symm) h1
  · exact star_zero _

theorem liftOp_mul (S : Finset (Fin n)) (A B : Matrix (S → Fin q) (S → Fin q) ℂ) :
    liftOp S A * liftOp S B = liftOp S (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, liftOp_apply]
  by_cases hout : ∀ i, i ∉ S → x i = y i
  · split_ifs
    let emb : (S → Fin q) → QuditConfig n q := fun w i =>
      if h : i ∈ S then w ⟨i, h⟩ else x i
    have hemb_inj : Function.Injective emb := by
      intro w₁ w₂ h
      funext ⟨i, hi⟩
      have := congrFun h i
      simpa [emb, hi] using this
    let T : Finset (QuditConfig n q) := Finset.univ.image emb
    have hzero : ∀ z ∈ Finset.univ, z ∉ T →
        (if ∀ i, i ∉ S → x i = z i then A (fun i => x i.val) (fun i => z i.val) else 0) *
        (if ∀ i, i ∉ S → z i = y i then B (fun i => z i.val) (fun i => y i.val) else 0) = 0 := by
      intro z _ hzT
      have hne : ¬ ∀ i, i ∉ S → x i = z i := by
        intro hz
        apply hzT
        rw [Finset.mem_image]
        refine ⟨fun i => z i.val, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : i ∈ S
        · simp [emb, hi]
        · simp [emb, hi, hz i hi]
      simp only [hne, ite_false, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ T) hzero]
    rw [Finset.sum_image (fun w₁ _ w₂ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : ∀ i, i ∉ S → x i = emb w i := fun i hi => by simp [emb, hi]
    have h2 : ∀ i, i ∉ S → emb w i = y i := fun i hi => by simp [emb, hi, hout i hi]
    have h3 : (fun i : S => emb w i.val) = w := by funext ⟨i, hi⟩; simp [emb, hi]
    split_ifs
    rw [h3]
  · simp only [hout, ite_false]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ i, i ∉ S → x i = z i
    · have h2 : ¬ ∀ i, i ∉ S → z i = y i := by
        intro h2; exact hout fun i hi => (h1 i hi).trans (h2 i hi)
      simp only [h2, ite_false, mul_zero]
    · simp only [h1, ite_false, zero_mul]

theorem isSupportedOn_mono {S T : Finset (Fin n)} (hST : S ⊆ T) {O : QuditOp n q}
    (hO : IsSupportedOn S O) : IsSupportedOn T O := by
  obtain ⟨A, rfl⟩ := hO
  refine ⟨fun u v => if ∀ i : T, i.val ∉ S → u i = v i then
      A (fun i => u ⟨i.val, hST i.property⟩) (fun i => v ⟨i.val, hST i.property⟩) else 0, ?_⟩
  ext x y
  dsimp only [liftOp]
  split_ifs with hS hT hTS hT' hTS'
  · rfl
  · exact absurd (fun (i : T) hi => hS i.val hi) hTS
  · exact absurd (fun i hi => hS i fun h => hi (hST h)) hT
  · exfalso
    apply hS
    intro i hi
    by_cases hiT : i ∈ T
    · exact hTS' ⟨i, hiT⟩ hi
    · exact hT' i hiT
  · rfl
  · rfl

theorem isSupportedOn_conjTranspose {S : Finset (Fin n)} {O : QuditOp n q}
    (hO : IsSupportedOn S O) : IsSupportedOn S Oᴴ := by
  obtain ⟨A, rfl⟩ := hO
  exact ⟨Aᴴ, liftOp_conjTranspose S A⟩

theorem isSupportedOn_mul {S T : Finset (Fin n)} {O₁ O₂ : QuditOp n q}
    (h₁ : IsSupportedOn S O₁) (h₂ : IsSupportedOn T O₂) :
    IsSupportedOn (S ∪ T) (O₁ * O₂) := by
  obtain ⟨A, hA⟩ := isSupportedOn_mono (T := S ∪ T) Finset.subset_union_left h₁
  obtain ⟨B, hB⟩ := isSupportedOn_mono (T := S ∪ T) Finset.subset_union_right h₂
  rw [hA, hB]
  exact ⟨A * B, liftOp_mul (S ∪ T) A B⟩

/-- Evaluation at the single site `i` identifies configurations on `{i}` with `Fin q`. -/
private def singletonSiteEquiv (i : Fin n) : (({i} : Finset (Fin n)) → Fin q) ≃ Fin q where
  toFun u := u ⟨i, Finset.mem_singleton_self i⟩
  invFun a _ := a
  left_inv u := funext fun ⟨j, hj⟩ => by
    have hji : j = i := Finset.mem_singleton.mp hj
    subst hji; rfl
  right_inv _ := rfl

private theorem oneLocalOp_eq_liftOp (i : Fin n) (A : Matrix (Fin q) (Fin q) ℂ) :
    oneLocalOp i A =
      liftOp {i} (A.submatrix (singletonSiteEquiv i) (singletonSiteEquiv i)) := by
  ext x y
  simp only [oneLocalOp, liftOp_apply, submatrix_apply, singletonSiteEquiv, Equiv.coe_fn_mk,
    Finset.mem_singleton]

theorem oneLocalOp_isSupportedOn (i : Fin n) (A : Matrix (Fin q) (Fin q) ℂ) :
    IsSupportedOn {i} (oneLocalOp i A) :=
  ⟨_, oneLocalOp_eq_liftOp i A⟩

theorem oneLocalOp_add (i : Fin n) (A B : Matrix (Fin q) (Fin q) ℂ) :
    oneLocalOp i (A + B) = oneLocalOp i A + oneLocalOp i B := by
  rw [oneLocalOp_eq_liftOp, oneLocalOp_eq_liftOp, oneLocalOp_eq_liftOp, ← liftOp_add]
  rfl

theorem oneLocalOp_conjTranspose (i : Fin n) (A : Matrix (Fin q) (Fin q) ℂ) :
    (oneLocalOp i A)ᴴ = oneLocalOp i Aᴴ := by
  rw [oneLocalOp_eq_liftOp, liftOp_conjTranspose, oneLocalOp_eq_liftOp]
  rfl

theorem oneLocalOp_mul (i : Fin n) (A B : Matrix (Fin q) (Fin q) ℂ) :
    oneLocalOp i A * oneLocalOp i B = oneLocalOp i (A * B) := by
  rw [oneLocalOp_eq_liftOp, oneLocalOp_eq_liftOp, oneLocalOp_eq_liftOp, liftOp_mul,
    submatrix_mul_equiv]

theorem oneLocalOp_one (i : Fin n) :
    oneLocalOp i (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
  rw [oneLocalOp_eq_liftOp, submatrix_one_equiv, liftOp_one]

theorem transversalMatrix_one :
    transversalMatrix (fun _ : Fin n => (1 : Matrix (Fin q) (Fin q) ℂ)) = 1 := by
  ext x y
  simp only [transversalMatrix, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ite_false]
    have hex : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem transversalMatrix_mul (U V : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    transversalMatrix U * transversalMatrix V = transversalMatrix (fun i => U i * V i) := by
  ext x y
  simp only [Matrix.mul_apply, transversalMatrix]
  calc ∑ z : QuditConfig n q, (∏ i, U i (x i) (z i)) * ∏ i, V i (z i) (y i)
      = ∑ z : QuditConfig n q, ∏ i, U i (x i) (z i) * V i (z i) (y i) := by
        refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin n, ∑ k : Fin q, U i (x i) k * V i k (y i) := by
        rw [Fintype.prod_sum]

theorem transversalMatrix_conjTranspose (U : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (transversalMatrix U)ᴴ = transversalMatrix (fun i => (U i)ᴴ) := by
  ext x y
  simp [conjTranspose_apply, transversalMatrix]

theorem transversalMatrix_mem_unitaryGroup {U : Fin n → Matrix (Fin q) (Fin q) ℂ}
    (hU : ∀ i, U i ∈ unitaryGroup (Fin q) ℂ) :
    transversalMatrix U ∈ unitaryGroup (QuditConfig n q) ℂ := by
  rw [mem_unitaryGroup_iff']
  rw [star_eq_conjTranspose, transversalMatrix_conjTranspose, transversalMatrix_mul]
  have h1 : (fun i => (U i)ᴴ * U i) = fun _ => 1 := by
    funext i
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (hU i)
  rw [h1, transversalMatrix_one]

theorem HasDistance.mono {P : QuditOp n q} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (hd : HasDistance P d₂) :
    HasDistance P d₁ :=
  ⟨hd.projector, hd.nontrivial, fun S hS O hO => hd.detects S (lt_of_lt_of_le hS h) O hO⟩

theorem HasDistance.one {P : QuditOp n q} (hP : IsCodeProjector P) (hdim : 2 ≤ codeDim P) :
    HasDistance P 1 := by
  refine ⟨hP, hdim, fun S hS O hO => ?_⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hS)
  obtain ⟨A, rfl⟩ := hO
  let e : (∅ : Finset (Fin n)) → Fin q := fun i => (Finset.notMem_empty i.val i.property).elim
  refine ⟨A e e, ?_⟩
  have hA : liftOp (∅ : Finset (Fin n)) A = A e e • (1 : QuditOp n q) := by
    ext x y
    simp only [liftOp_apply, Finset.notMem_empty, not_false_eq_true, forall_const,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      have hfun : (fun i : (∅ : Finset (Fin n)) => x i.val) = e :=
        funext fun ⟨_, hi⟩ => (Finset.notMem_empty _ hi).elim
      simp [hfun]
    · simp [hxy, show ¬ ∀ i, x i = y i from fun h => hxy (funext h)]
  rw [hA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.idempotent]

theorem HasDistance.knillLaflamme_of_support_union_lt {α : Type*} {P : QuditOp n q} {d : ℕ}
    (hd : HasDistance P d) (S : α → Finset (Fin n)) (E : α → QuditOp n q)
    (hsupp : ∀ a, IsSupportedOn (S a) (E a))
    (hcard : ∀ a b, (S a ∪ S b).card < d) :
    KnillLaflammeCondition P E := by
  have h : ∀ a b, ∃ c : ℂ, P * (E a)ᴴ * E b * P = c • P := fun a b => by
    have hprod : IsSupportedOn (S a ∪ S b) ((E a)ᴴ * E b) :=
      isSupportedOn_mul (isSupportedOn_conjTranspose (hsupp a)) (hsupp b)
    simpa only [Matrix.mul_assoc] using hd.detects (S a ∪ S b) (hcard a b) _ hprod
  choose c hc using h
  exact ⟨c, hc⟩

theorem HasDistance.proj_mul_oneLocal_mul_proj {P : QuditOp n q} {d : ℕ}
    (hd : HasDistance P d) (hd2 : 2 ≤ d) (i : Fin n) (A : Matrix (Fin q) (Fin q) ℂ) :
    ∃ c : ℂ, P * oneLocalOp i A * P = c • P :=
  hd.detects {i} (by rw [Finset.card_singleton]; omega) (oneLocalOp i A)
    (oneLocalOp_isSupportedOn i A)

end QuditRegister

end Cslib.Quantum.ErrorCorrection
