/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance

/-!
# Mixed-state no-cloning under Kraus channels

A completely positive trace-preserving (CPTP) map from `ℂ^ι` to `ℂ^{ι'}` given in Kraus form by a
finite family `{Kⱼ}_{j ∈ s}` with `∑_{j ∈ s} Kⱼᴴ Kⱼ = 1` acts on density matrices by
`ρ ↦ ∑_{j ∈ s} Kⱼ ρ Kⱼᴴ`. Using the finite-dimensional Uhlmann purification characterization of
`Cslib.Quantum.rootFidelity`
(`CslibFrontier/Foundations/Quantum/DensityMatrix/PurificationOverlap.lean`), this file
establishes:

* **Extremal characterizations of root fidelity**
  (`Cslib.Quantum.rootFidelity_eq_zero_iff_mul_eq_zero`,
  `Cslib.Quantum.rootFidelity_eq_one_iff_eq`): for positive semidefinite `ρ, σ`,
  `rootFidelity ρ σ = 0` iff `ρ * σ = 0` (orthogonal supports), and for density matrices `ρ, σ`,
  `0 ≤ rootFidelity ρ σ ≤ 1` with `rootFidelity ρ σ = 1` iff `ρ = σ`.
* **Multiplicativity under Kronecker products** (`Cslib.Quantum.rootFidelity_kronecker`): for
  positive semidefinite matrices, `rootFidelity (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
  rootFidelity ρ₁ σ₁ * rootFidelity ρ₂ σ₂`.
* **Monotonicity under CPTP Kraus channels** (`Cslib.Quantum.rootFidelity_le_of_kraus`): for
  positive semidefinite `ρ, σ` and `∑_{j ∈ s} Kⱼᴴ Kⱼ = 1`, Stinespring dilation into `ι' × (s × ι)`
  preserves purification inner products and yields
  `rootFidelity ρ σ ≤ rootFidelity (∑_{j ∈ s} Kⱼ ρ Kⱼᴴ) (∑_{j ∈ s} Kⱼ σ Kⱼᴴ)`.
* **Mixed-state CPTP no-cloning** (`Cslib.Quantum.mul_eq_zero_or_eq_of_kraus_clone`,
  `Cslib.Quantum.not_exists_kraus_clone`): if a CPTP Kraus channel maps two density matrices `ρ, σ`
  to their two-copy product states `ρ ⊗ₖ ρ` and `σ ⊗ₖ σ`, then
  `rootFidelity ρ σ ≤ (rootFidelity ρ σ)²`, forcing `rootFidelity ρ σ ∈ {0, 1}` and hence
  `ρ * σ = 0 ∨ ρ = σ`. Consequently, for `|ι| ≥ 2`, no CPTP Kraus channel clones every density
  matrix on `ℂ^ι`.

Scope: this file treats **mixed-state cloning** `ρ ↦ ρ ⊗ₖ ρ` (two independent copies). The weaker
notion of **broadcasting** (`Tr_1 ℰ(ρ) = Tr_2 ℰ(ρ) = ρ`, allowing correlations between the output
registers, which is possible iff `ρ * σ = σ * ρ`) is not formalized here. All results are original
formulations over the library's matrix and fidelity API.

## Main results

* `Cslib.Quantum.rootFidelity_nonneg`, `Cslib.Quantum.rootFidelity_le_one`: `rootFidelity` of
  density matrices lies in `[0, 1]`.
* `Cslib.Quantum.rootFidelity_eq_zero_iff_mul_eq_zero`: `rootFidelity ρ σ = 0 ↔ ρ * σ = 0` for
  positive semidefinite `ρ, σ`.
* `Cslib.Quantum.rootFidelity_eq_one_iff_eq`: `rootFidelity ρ σ = 1 ↔ ρ = σ` for density matrices.
* `Cslib.Quantum.rootFidelity_kronecker`: multiplicativity of `rootFidelity` under `⊗ₖ`.
* `Cslib.Quantum.rootFidelity_le_of_kraus`: monotonicity of `rootFidelity` under Kraus channels.
* `Cslib.Quantum.mul_eq_zero_or_eq_of_kraus_clone`: a CPTP Kraus channel cloning two density
  matrices `ρ, σ` forces `ρ * σ = 0 ∨ ρ = σ`.
* `Cslib.Quantum.not_exists_kraus_clone`: if `|ι| ≥ 2`, no CPTP Kraus channel clones every density
  matrix on `ℂ^ι`.
-/

public section

namespace Cslib.Quantum

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Extremal root fidelity -/

section Extremal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Root fidelity is nonnegative for arbitrary square matrices. -/
theorem rootFidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ rootFidelity ρ σ :=
  Matrix.traceNorm_nonneg _

/-- Root fidelity of two density matrices is at most `1`. -/
theorem rootFidelity_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    rootFidelity ρ σ ≤ 1 := by
  obtain ⟨U, _, hsq⟩ := exists_localUnitary_norm_sub_sq_eq
    (matrixPurification (CFC.sqrt ρ)) (matrixPurification (CFC.sqrt σ))
    (norm_sqrtPurification hρ) (norm_sqrtPurification hσ)
  rw [partialTraceRight_pureState_sqrtPurification hρ.posSemidef,
    partialTraceRight_pureState_sqrtPurification hσ.posSemidef] at hsq
  have hnn : 0 ≤ 2 * (1 - rootFidelity ρ σ) := hsq ▸ sq_nonneg _
  linarith

/-- Two positive semidefinite matrices have zero root fidelity if and only if their matrix product
is zero (equivalently, their supports are orthogonal). -/
theorem rootFidelity_eq_zero_iff_mul_eq_zero {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ = 0 ↔ ρ * σ = 0 := by
  let P := CFC.sqrt ρ
  let Q := CFC.sqrt σ
  have hP2 : P * P = ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hQ2 : Q * Q = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  unfold rootFidelity
  rw [traceNorm_eq_zero_iff]
  refine ⟨fun hPQ => ?_, fun hρσ => ?_⟩
  · calc ρ * σ = P * (P * Q) * Q := by simp only [← hP2, ← hQ2, Matrix.mul_assoc]
      _ = 0 := by rw [hPQ, Matrix.mul_zero, Matrix.zero_mul]
  · apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    have htr : ((P * Q)ᴴ * (P * Q)).trace = (ρ * σ).trace := by
      rw [conjTranspose_mul, (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq,
        (CFC.sqrt_nonneg σ).posSemidef.isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc P P Q,
        hP2, trace_mul_comm Q, Matrix.mul_assoc, hQ2]
    rw [htr, hρσ, trace_zero]

/-- Two density matrices have root fidelity `1` if and only if they are equal. -/
theorem rootFidelity_eq_one_iff_eq {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    rootFidelity ρ σ = 1 ↔ ρ = σ := by
  refine ⟨fun hf => ?_, fun h => ?_⟩
  · obtain ⟨U, hU, hsq⟩ := exists_localUnitary_norm_sub_sq_eq
      (matrixPurification (CFC.sqrt ρ)) (matrixPurification (CFC.sqrt σ))
      (norm_sqrtPurification hρ) (norm_sqrtPurification hσ)
    rw [partialTraceRight_pureState_sqrtPurification hρ.posSemidef,
      partialTraceRight_pureState_sqrtPurification hσ.posSemidef, hf, sub_self, mul_zero] at hsq
    have heq := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hpt := congrArg (fun x => partialTraceRight (pureState x)) heq
    rwa [partialTraceRight_pureState_one_kronecker hU,
      partialTraceRight_pureState_sqrtPurification hρ.posSemidef,
      partialTraceRight_pureState_sqrtPurification hσ.posSemidef] at hpt
  · subst h
    rw [rootFidelity, CFC.sqrt_mul_sqrt_self _ hρ.posSemidef.nonneg,
      hρ.posSemidef.traceNorm_eq_trace_re, hρ.trace_eq_one, Complex.one_re]

end Extremal

/-! ### Multiplicativity under Kronecker products and monotonicity under Kraus channels -/

section KroneckerAndKraus

open Classical in
private theorem sqrt_kronecker {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₂ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
  apply CFC.sqrt_unique _
    ((CFC.sqrt_nonneg A).posSemidef.kronecker (CFC.sqrt_nonneg B).posSemidef).nonneg
  rw [← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self _ hA.nonneg,
    CFC.sqrt_mul_sqrt_self _ hB.nonneg]

private theorem traceNorm_kronecker_square {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  unfold Matrix.traceNorm
  rw [conjTranspose_kronecker, ← mul_kronecker_mul,
    sqrt_kronecker (posSemidef_conjTranspose_mul_self A) (posSemidef_conjTranspose_mul_self B),
    trace_kronecker, Complex.mul_re,
    ← (Complex.nonneg_iff.mp (CFC.sqrt_nonneg (Aᴴ * A)).posSemidef.trace_nonneg).2,
    ← (Complex.nonneg_iff.mp (CFC.sqrt_nonneg (Bᴴ * B)).posSemidef.trace_nonneg).2,
    mul_zero, sub_zero]

/-- **Multiplicativity of root fidelity** under Kronecker products of positive semidefinite
matrices. -/
theorem rootFidelity_kronecker {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {ρ₁ σ₁ : Matrix ι₁ ι₁ ℂ} {ρ₂ σ₂ : Matrix ι₂ ι₂ ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef)
    (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef) :
    rootFidelity (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) = rootFidelity ρ₁ σ₁ * rootFidelity ρ₂ σ₂ := by
  unfold rootFidelity
  rw [sqrt_kronecker hρ₁ hρ₂, sqrt_kronecker hσ₁ hσ₂, ← mul_kronecker_mul,
    traceNorm_kronecker_square]

/-- **Monotonicity of root fidelity under CPTP Kraus channels**: for positive semidefinite
matrices `ρ, σ` and a Kraus family `{Kⱼ}_{j ∈ s}` with `∑_{j ∈ s} Kⱼᴴ Kⱼ = 1`, applying the
channel `τ ↦ ∑_{j ∈ s} Kⱼ τ Kⱼᴴ` cannot decrease root fidelity. -/
theorem rootFidelity_le_of_kraus {ι ι' α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (s : Finset α) (K : α → Matrix ι' ι ℂ)
    (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤
      rootFidelity (∑ j ∈ s, K j * ρ * (K j)ᴴ) (∑ j ∈ s, K j * σ * (K j)ᴴ) := by
  classical
  obtain ⟨U, hU, hoverlap⟩ :=
    exists_localUnitary_inner_re_eq_rootFidelity
      (matrixPurification (CFC.sqrt ρ)) (matrixPurification (CFC.sqrt σ))
  rw [partialTraceRight_pureState_sqrtPurification hρ,
    partialTraceRight_pureState_sqrtPurification hσ] at hoverlap
  let A : Matrix ι ι ℂ := CFC.sqrt ρ * Uᵀ
  let B : Matrix ι ι ℂ := CFC.sqrt σ
  let lift (M : Matrix ι ι ℂ) : Matrix ι' (↥s × ι) ℂ := fun p ⟨j, k⟩ => (K j.val * M) p k
  have hpt (M : Matrix ι ι ℂ) :
      partialTraceRight (pureState (matrixPurification (lift M))) =
        ∑ j ∈ s, K j * (M * Mᴴ) * (K j)ᴴ := by
    rw [partialTraceRight_pureState_matrixPurification]
    ext p₁ p₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      ← Finset.sum_coe_sort s (fun j => (K j * (M * Mᴴ) * (K j)ᴴ) p₁ p₂)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (K j.val * M) * (K j.val * M)ᴴ = K j.val * (M * Mᴴ) * (K j.val)ᴴ := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [← hj, Matrix.mul_apply]
    rfl
  have hinner :
      inner ℂ (matrixPurification (lift A)) (matrixPurification (lift B)) =
        inner ℂ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ
          (matrixPurification (CFC.sqrt ρ)).ofLp)) (matrixPurification (CFC.sqrt σ)) := by
    rw [inner_matrixPurification, inner_eq_trace_coefficients, coefficients_one_kronecker,
      coefficients_matrixPurification, coefficients_matrixPurification]
    calc ((lift A)ᴴ * lift B).trace
        = ∑ j : ↥s, ((K j.val * A)ᴴ * (K j.val * B)).trace := by
          rw [Matrix.trace, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.trace]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [diag_apply, diag_apply, Matrix.mul_apply, Matrix.mul_apply]
          rfl
      _ = (Aᴴ * (∑ j ∈ s, (K j)ᴴ * K j) * B).trace := by
          rw [Finset.sum_coe_sort s (fun j => ((K j * A)ᴴ * (K j * B)).trace), ← trace_sum,
            Matrix.mul_sum, Matrix.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = (Aᴴ * B).trace := by rw [hK, Matrix.mul_one]
  have hAA : A * Aᴴ = ρ := by
    have hUU : Uᵀ * Uᵀᴴ = 1 := (mem_unitaryGroup_iff).mp (transpose_mem_unitaryGroup_iff.mpr hU)
    dsimp only [A]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUU, Matrix.one_mul,
      (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ hρ.nonneg]
  have hBB : B * Bᴴ = σ := by
    dsimp only [B]
    rw [(CFC.sqrt_nonneg σ).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ hσ.nonneg]
  have hub := inner_localUnitary_re_le_rootFidelity
    (matrixPurification (lift A)) (matrixPurification (lift B)) 1 (one_mem _)
  rw [one_kronecker_one, one_mulVec, hinner, hpt A, hpt B, hAA, hBB] at hub
  exact hoverlap ▸ hub

end KroneckerAndKraus

/-! ### Mixed-state CPTP no-cloning -/

section MixedNoCloning

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- **Mixed-state no-cloning, dichotomy form**: if a CPTP Kraus channel `{Kⱼ}_{j ∈ s}`
(`∑_{j ∈ s} Kⱼᴴ Kⱼ = 1`) from `ℂ^ι` to `ℂ^{ι × ι}` clones two density matrices `ρ` and `σ`
(`∑_{j ∈ s} Kⱼ ρ Kⱼᴴ = ρ ⊗ₖ ρ` and `∑_{j ∈ s} Kⱼ σ Kⱼᴴ = σ ⊗ₖ σ`), then `ρ * σ = 0` (orthogonal
supports) or `ρ = σ`. -/
theorem mul_eq_zero_or_eq_of_kraus_clone (s : Finset α) (K : α → Matrix (ι × ι) ι ℂ)
    (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hρ_clone : ∑ j ∈ s, K j * ρ * (K j)ᴴ = ρ ⊗ₖ ρ)
    (hσ_clone : ∑ j ∈ s, K j * σ * (K j)ᴴ = σ ⊗ₖ σ) :
    ρ * σ = 0 ∨ ρ = σ := by
  have hmono := rootFidelity_le_of_kraus s K hK hρ.posSemidef hσ.posSemidef
  rw [hρ_clone, hσ_clone,
    rootFidelity_kronecker hρ.posSemidef hσ.posSemidef hρ.posSemidef hσ.posSemidef] at hmono
  have hnn := rootFidelity_nonneg ρ σ
  have hle1 := rootFidelity_le_one hρ hσ
  have hprod : rootFidelity ρ σ * (1 - rootFidelity ρ σ) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact Or.inl ((rootFidelity_eq_zero_iff_mul_eq_zero hρ.posSemidef hσ.posSemidef).mp h0)
  · exact Or.inr ((rootFidelity_eq_one_iff_eq hρ hσ).mp (by linarith))

/-- **Mixed-state no-cloning**: if `|ι| ≥ 2`, no CPTP Kraus channel `{Kⱼ}_{j ∈ s}`
(`∑_{j ∈ s} Kⱼᴴ Kⱼ = 1`) maps every density matrix `ρ` on `ℂ^ι` to `ρ ⊗ₖ ρ`. -/
theorem not_exists_kraus_clone [Nontrivial ι] (s : Finset α) :
    ¬ ∃ K : α → Matrix (ι × ι) ι ℂ, (∑ j ∈ s, (K j)ᴴ * K j = 1) ∧
      ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → ∑ j ∈ s, K j * ρ * (K j)ᴴ = ρ ⊗ₖ ρ := by
  rintro ⟨K, hK, hclone⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have : Nonempty ι := ⟨i⟩
  let ρ : Matrix ι ι ℂ := pureState (ket i)
  let σ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ket i)
  have hσ : IsDensityMatrix σ := isDensityMatrix_invCard_smul_one
  have hc0 : (Fintype.card ι : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rcases mul_eq_zero_or_eq_of_kraus_clone s K hK hρ hσ (hclone ρ hρ) (hclone σ hσ) with h0 | heq
  · have hii := congrFun (congrFun h0 i) i
    simp only [ρ, σ, Matrix.mul_smul, Matrix.smul_apply, pureState_apply,
      ket_apply, ↓reduceIte, star_one, mul_one, smul_eq_mul, Matrix.zero_apply] at hii
    exact hc0 hii
  · have hjj := congrFun (congrFun heq j) j
    simp only [ρ, σ, pureState_apply, ket_apply, hij.symm, ↓reduceIte, zero_mul,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one] at hjj
    exact hc0 hjj.symm

end MixedNoCloning

end Cslib.Quantum
