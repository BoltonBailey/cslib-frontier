/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix

/-!
# Pairing with a partial trace

Multiplication by an operator that acts only on the retained system passes through
the partial trace on either side. Under the matrix trace pairing, tensoring with
the identity is therefore adjoint to discarding the traced-out system.

## Main definitions

* `stinespringIsometry`: the Stinespring dilation isometry `Matrix (ι' × ↥s) ι ℂ` of a Kraus
  operator family.

## Main results

* `partialTraceRight_kronecker_one_mul`, `partialTraceRight_mul_kronecker_one`:
  multiplication on the retained system commutes with discarding the second system.
* `trace_kronecker_one_mul`, `trace_one_kronecker_mul`: the resulting trace pairing identities
  for the first and second systems.
* `partialTraceRight_kronecker_conj_unitary`, `partialTraceLeft_kronecker_conj_unitary`:
  local product-unitary conjugation acts only on the retained marginal.
* `conjTranspose_stinespringIsometry_mul`, `partialTraceRight_stinespringIsometry_conj`,
  `IsDensityMatrix.kraus`: Stinespring isometric dilation and density-matrix preservation for
  trace-preserving Kraus channels.
* `sum_conjTranspose_single_mul_self`, `sum_single_mul_conj_eq_single_trace`: completeness and
  trace-channel action of single-rank quantum-to-classical Kraus families.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Kronecker

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [CommSemiring R]

/-- Left multiplication by an operator on the retained system passes through the partial trace. -/
theorem partialTraceRight_kronecker_one_mul (X : Matrix ι ι R)
    (A : Matrix (ι × κ) (ι × κ) R) :
    partialTraceRight ((X ⊗ₖ (1 : Matrix κ κ R)) * A) = X * partialTraceRight A := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true]
  rw [sum_comm]
  simp_rw [← mul_sum]

/-- Right multiplication by an operator on the retained system passes through the partial trace. -/
theorem partialTraceRight_mul_kronecker_one (X : Matrix ι ι R)
    (A : Matrix (ι × κ) (ι × κ) R) :
    partialTraceRight (A * (X ⊗ₖ (1 : Matrix κ κ R))) = partialTraceRight A * X := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true]
  rw [sum_comm]
  simp_rw [← sum_mul]

omit [DecidableEq κ] in
/-- An operator on the discarded system can cycle through a partial trace. -/
theorem partialTraceRight_one_kronecker_mul [DecidableEq ι] (K : Matrix κ κ R)
    (A : Matrix (ι × κ) (ι × κ) R) :
    partialTraceRight (((1 : Matrix ι ι R) ⊗ₖ K) * A) =
      partialTraceRight (A * ((1 : Matrix ι ι R) ⊗ₖ K)) := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  rw [sum_comm]
  simp only [mul_comm]

/-- Tensoring an operator with the identity and taking its trace pairing with a joint
matrix is equivalent to pairing it with the retained marginal. -/
theorem trace_kronecker_one_mul (X : Matrix ι ι R) (A : Matrix (ι × κ) (ι × κ) R) :
    ((X ⊗ₖ (1 : Matrix κ κ R)) * A).trace = (X * partialTraceRight A).trace := by
  rw [← trace_partialTraceRight ((X ⊗ₖ (1 : Matrix κ κ R)) * A),
    partialTraceRight_kronecker_one_mul]

omit [DecidableEq κ] [Fintype κ] in
/-- Swapping the two factors exchanges the two partial traces. -/
theorem partialTraceRight_reindex_prodComm (A : Matrix (ι × κ) (ι × κ) R) :
    partialTraceRight (reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) A) =
      partialTraceLeft A := by
  ext i j
  simp only [partialTraceRight_apply, partialTraceLeft_apply, reindex_apply, submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply]
  rfl

omit [DecidableEq κ] in
/-- Tensoring the identity with an operator on the second system and taking its trace pairing
with a joint matrix is equivalent to pairing it with the second marginal. -/
theorem trace_one_kronecker_mul [DecidableEq ι] (X : Matrix κ κ R)
    (A : Matrix (ι × κ) (ι × κ) R) :
    (((1 : Matrix ι ι R) ⊗ₖ X) * A).trace = (X * partialTraceLeft A).trace := by
  let e := Equiv.prodComm ι κ
  have htrace : (reindex e e (((1 : Matrix ι ι R) ⊗ₖ X) * A)).trace =
      (((1 : Matrix ι ι R) ⊗ₖ X) * A).trace := by
    simp only [trace, diag_apply, reindex_apply, submatrix_apply]
    exact Equiv.sum_comp e.symm (fun p => (((1 : Matrix ι ι R) ⊗ₖ X) * A) p p)
  have hswap : reindex e e (((1 : Matrix ι ι R) ⊗ₖ X) * A) =
      (X ⊗ₖ (1 : Matrix ι ι R)) * reindex e e A := by
    rw [reindex_apply, ← submatrix_mul_equiv _ _ _ e.symm]
    congr 1
    ext ⟨k, i⟩ ⟨k', i'⟩
    exact mul_comm _ _
  rw [← htrace, hswap, trace_kronecker_one_mul, partialTraceRight_reindex_prodComm]

/-- A trace-preserving Kraus operation on the second system leaves the first marginal unchanged.
This is `partialTraceLeft_kraus` after exchanging the two systems. -/
theorem partialTraceRight_kraus [DecidableEq ι] {α : Type*} (s : Finset α)
    (K : α → Matrix κ κ ℂ) (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight
      (∑ a ∈ s, ((1 : Matrix ι ι ℂ) ⊗ₖ K a) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ K a)ᴴ) =
      partialTraceRight ρ := by
  let e := reindexAlgEquiv ℂ ℂ (Equiv.prodComm ι κ)
  have htrace (A : Matrix (ι × κ) (ι × κ) ℂ) :
      partialTraceLeft (e A) = partialTraceRight A := by
    simp only [← partialTraceRight_reindex_prodComm]
    rfl
  have hswap (A : Matrix κ κ ℂ) : e ((1 : Matrix ι ι ℂ) ⊗ₖ A) =
      A ⊗ₖ (1 : Matrix ι ι ℂ) := by
    ext i j
    exact mul_comm _ _
  have hstar (A : Matrix (ι × κ) (ι × κ) ℂ) : e Aᴴ = (e A)ᴴ := rfl
  rw [← htrace, ← htrace ρ, map_sum]
  simp only [map_mul, hstar, hswap]
  exact partialTraceLeft_kraus s K hK (e ρ)

omit [Fintype κ] [DecidableEq κ] [CommSemiring R] in
/-- Partial trace over the first system preserves subtraction. -/
theorem partialTraceLeft_sub {S : Type*} [AddCommGroup S] (ρ σ : Matrix (ι × κ) (ι × κ) S) :
    partialTraceLeft (ρ - σ) = partialTraceLeft ρ - partialTraceLeft σ := by
  ext k k'
  simp only [partialTraceLeft_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

omit [Fintype ι] [DecidableEq κ] [CommSemiring R] in
/-- Partial trace over the second system preserves subtraction. -/
theorem partialTraceRight_sub {S : Type*} [AddCommGroup S] (ρ σ : Matrix (ι × κ) (ι × κ) S) :
    partialTraceRight (ρ - σ) = partialTraceRight ρ - partialTraceRight σ := by
  ext i i'
  simp only [partialTraceRight_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

omit [Fintype ι] [DecidableEq κ] [CommSemiring R] in
/-- Partial trace over the second system commutes with real scalar multiplication. -/
theorem partialTraceRight_real_smul (c : ℝ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (c • ρ) = c • partialTraceRight ρ := by
  simpa only [Complex.coe_smul] using partialTraceRight_smul (c : ℂ) ρ

omit [Fintype ι] [DecidableEq κ] [CommSemiring R] in
/-- Partial trace over the second system preserves Hermiticity. -/
theorem isHermitian_partialTraceRight {S : Type*} [AddCommMonoid S] [StarAddMonoid S]
    {ρ : Matrix (ι × κ) (ι × κ) S} (hρ : ρ.IsHermitian) :
    (partialTraceRight ρ).IsHermitian := by
  ext i j
  simp only [partialTraceRight_apply, conjTranspose_apply, star_sum]
  exact Finset.sum_congr rfl fun k _ => by
    simpa only [conjTranspose_apply] using congr_fun (congr_fun hρ.eq (i, k)) (j, k)

omit [CommSemiring R] in
/-- Conjugating by a product operator with a unitary second factor conjugates the right partial
trace by the first factor. -/
theorem partialTraceRight_kronecker_conj_unitary (U : Matrix ι ι ℂ) {W : Matrix κ κ ℂ}
    (hW : W ∈ unitaryGroup κ ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight ((U ⊗ₖ W) * ρ * (U ⊗ₖ W)ᴴ) = U * partialTraceRight ρ * Uᴴ := by
  classical
  have hstep : U ⊗ₖ W = (U ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ W) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have heq : (U ⊗ₖ W) * ρ * (U ⊗ₖ W)ᴴ =
      (U ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (((1 : Matrix ι ι ℂ) ⊗ₖ W) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ W)ᴴ) *
        (Uᴴ ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    rw [hstep, conjTranspose_mul, conjTranspose_kronecker U (1 : Matrix κ κ ℂ),
      conjTranspose_one]
    simp only [Matrix.mul_assoc]
  have htrW : partialTraceRight
      (((1 : Matrix ι ι ℂ) ⊗ₖ W) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ W)ᴴ) = partialTraceRight ρ := by
    simpa only [Finset.sum_singleton] using partialTraceRight_kraus {()} (fun _ => W)
      (by simpa only [Finset.sum_singleton, star_eq_conjTranspose] using
        (mem_unitaryGroup_iff').mp hW) ρ
  rw [heq, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul, htrW]

omit [DecidableEq κ] [CommSemiring R] in
/-- Conjugating by a product operator with a unitary first factor conjugates the left partial trace
by the second factor. -/
theorem partialTraceLeft_kronecker_conj_unitary [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (W : Matrix κ κ ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft ((U ⊗ₖ W) * ρ * (U ⊗ₖ W)ᴴ) = W * partialTraceLeft ρ * Wᴴ := by
  let f := reindexAlgEquiv ℂ ℂ (Equiv.prodComm ι κ)
  have hf_kr (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : f (A ⊗ₖ B) = B ⊗ₖ A := by
    ext ⟨_, _⟩ ⟨_, _⟩
    exact mul_comm _ _
  have hfρ : f ((U ⊗ₖ W) * ρ * (U ⊗ₖ W)ᴴ) = (W ⊗ₖ U) * f ρ * (W ⊗ₖ U)ᴴ := by
    rw [map_mul, map_mul, show f (U ⊗ₖ W)ᴴ = (f (U ⊗ₖ W))ᴴ from rfl, hf_kr]
  rw [← partialTraceRight_reindex_prodComm, show reindex (Equiv.prodComm ι κ)
      (Equiv.prodComm ι κ) ((U ⊗ₖ W) * ρ * (U ⊗ₖ W)ᴴ) = f ((U ⊗ₖ W) * ρ * (U ⊗ₖ W)ᴴ) from rfl,
    hfρ, partialTraceRight_kronecker_conj_unitary W hU (f ρ),
    show f ρ = reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ from rfl,
    partialTraceRight_reindex_prodComm]

/-! ### Stinespring dilation and quantum-to-classical Kraus channels -/

/-- The **Stinespring dilation isometry** `V : Matrix (ι' × ↥s) ι ℂ` stacking a Kraus operator
family `{Kⱼ}_{j ∈ s}` across an environment register `↥s`. -/
@[expose] def stinespringIsometry {α ι ι' : Type*} (s : Finset α) (K : α → Matrix ι' ι ℂ) :
    Matrix (ι' × ↥s) ι ℂ :=
  Matrix.of fun p j => K p.2.val p.1 j

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [CommSemiring R] in
/-- A trace-preserving Kraus family (`∑ j ∈ s, (K j)ᴴ * K j = 1`) induces a rectangular
Stinespring isometry `Vᴴ * V = 1`. -/
theorem conjTranspose_stinespringIsometry_mul {α ι' : Type*} [Fintype ι'] [DecidableEq ι]
    (s : Finset α) (K : α → Matrix ι' ι ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) :
    (stinespringIsometry s K)ᴴ * stinespringIsometry s K = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  calc ∑ a : ↥s, ∑ i' : ι', (stinespringIsometry s K)ᴴ i (i', a) *
        stinespringIsometry s K (i', a) j
      = ∑ a : ↥s, ((K a.val)ᴴ * K a.val) i j := by
        refine sum_congr rfl fun a _ => ?_
        simp only [Matrix.mul_apply, conjTranspose_apply, stinespringIsometry, of_apply]
    _ = (∑ a ∈ s, (K a)ᴴ * K a) i j := by
        rw [Finset.sum_coe_sort s (fun a => ((K a)ᴴ * K a) i j), Matrix.sum_apply]
    _ = (1 : Matrix ι ι ℂ) i j := by rw [hK]

omit [Fintype κ] [DecidableEq κ] [CommSemiring R] in
/-- Tracing out the environment register `↥s` of the Stinespring dilation recovers the Kraus
channel `A ↦ ∑ j ∈ s, K j * A * (K j)ᴴ`. -/
theorem partialTraceRight_stinespringIsometry_conj {α ι' : Type*}
    (s : Finset α) (K : α → Matrix ι' ι ℂ) (A : Matrix ι ι ℂ) :
    partialTraceRight (stinespringIsometry s K * A * (stinespringIsometry s K)ᴴ) =
      ∑ j ∈ s, K j * A * (K j)ᴴ := by
  ext i' j'
  rw [partialTraceRight_apply, Matrix.sum_apply,
    ← Finset.sum_coe_sort s (fun a => (K a * A * (K a)ᴴ) i' j')]
  refine sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, stinespringIsometry, of_apply]

omit [Fintype κ] [DecidableEq κ] [CommSemiring R] in
/-- A trace-preserving Kraus channel sends density matrices to density matrices. -/
theorem IsDensityMatrix.kraus {α ι' : Type*} [Fintype ι'] [DecidableEq ι]
    (s : Finset α) (K : α → Matrix ι' ι ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (∑ j ∈ s, K j * ρ * (K j)ᴴ) := by
  rw [← partialTraceRight_stinespringIsometry_conj s K ρ]
  exact (hρ.conj_isometry (conjTranspose_stinespringIsometry_mul s K hK)).partialTraceRight

omit [Fintype κ] [DecidableEq κ] [CommSemiring R] in
/-- Completeness sum for single-rank quantum-to-classical Kraus operators `single b i 1 * A`:
summing `(single b i 1 * A)ᴴ * (single b i 1 * A)` over `i` recovers `Aᴴ * A`. -/
theorem sum_conjTranspose_single_mul_self {β ι' : Type*} [Fintype β] [DecidableEq β]
    [DecidableEq ι] (b : β) (A : Matrix ι ι' ℂ) :
    ∑ i : ι, (single b i (1 : ℂ) * A)ᴴ * (single b i (1 : ℂ) * A) = Aᴴ * A := by
  have hterm (i : ι) :
      (single b i (1 : ℂ) * A)ᴴ * (single b i (1 : ℂ) * A) = Aᴴ * single i i (1 : ℂ) * A := by
    rw [conjTranspose_mul, conjTranspose_single, star_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc (single i b (1 : ℂ)), single_mul_single_same, one_mul, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_single_one, Matrix.mul_one]

omit [Fintype κ] [DecidableEq κ] [CommSemiring R] in
/-- Channel action of single-rank quantum-to-classical Kraus operators `single b i 1 * A`:
conjugating `X` and summing over `i` places `Tr(A * X * Aᴴ)` in entry `(b, b)`. -/
theorem sum_single_mul_conj_eq_single_trace {β ι' : Type*} [Fintype ι'] [DecidableEq β]
    [DecidableEq ι] (b : β) (A : Matrix ι ι' ℂ) (X : Matrix ι' ι' ℂ) :
    ∑ i : ι, (single b i (1 : ℂ) * A) * X * (single b i (1 : ℂ) * A)ᴴ =
      single b b (A * X * Aᴴ).trace := by
  have hterm (i : ι) :
      (single b i (1 : ℂ) * A) * X * (single b i (1 : ℂ) * A)ᴴ =
        single b b ((A * X * Aᴴ) i i) := by
    rw [conjTranspose_mul, conjTranspose_single, star_one,
      show single b i (1 : ℂ) * A * X * (Aᴴ * single i b (1 : ℂ)) =
        single b i (1 : ℂ) * (A * X * Aᴴ) * single i b (1 : ℂ) by simp only [Matrix.mul_assoc],
      Matrix.single_mul_mul_single, one_mul, mul_one]
  simp_rw [hterm]
  ext p q
  rw [Matrix.sum_apply]
  by_cases hpq : b = p ∧ b = q
  · rcases hpq with ⟨rfl, rfl⟩
    simp only [single_apply_same, Matrix.trace, diag_apply]
  · simp only [single_apply, hpq, ↓reduceIte, Finset.sum_const_zero]

end Cslib.Quantum
