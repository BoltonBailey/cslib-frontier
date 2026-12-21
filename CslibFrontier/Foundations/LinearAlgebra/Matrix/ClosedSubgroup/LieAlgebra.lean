/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lie algebra of a closed subgroup of the unitary group

This file develops the foundational real-linear and analytic theory of closed subgroups of the
complex unitary group `Matrix.unitaryGroup ι ℂ`:

* the real subspaces of skew-Hermitian and Hermitian matrices;
* closedness and compactness of `Matrix.unitaryGroup ι ℂ`;
* continuity and differentiability of the matrix exponential;
* the Lie algebra `lieAlgebra G hG` of a closed subgroup `G ≤ Matrix.unitaryGroup ι ℂ`, proved to
  be a real subspace of skew-Hermitian matrices (using `Matrix.tendsto_lieTrotter` from
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.Exponential` for additivity) closed under
  `G`-conjugation and the matrix commutator `[A, B] = A * B - B * A`.

## Main definitions

* `Cslib.Matrix.ClosedSubgroup.skewHermitianSubspace`: real subspace `{A | Aᴴ = -A}`.
* `Cslib.Matrix.ClosedSubgroup.hermitianSubspace`: real subspace `{H | Hᴴ = H}`.
* `Cslib.Matrix.ClosedSubgroup.lieAlgebraSet`: one-parameter-subgroup generators of `G`.
* `Cslib.Matrix.ClosedSubgroup.lieAlgebra`: the real Lie algebra of a closed subgroup
  `G ≤ Matrix.unitaryGroup ι ℂ`.

## Main results

* `Cslib.Matrix.ClosedSubgroup.isCompact_unitaryGroup` and
  `Cslib.Matrix.ClosedSubgroup.compactSpace_unitaryGroup`: compactness of the unitary group.
* `Cslib.Matrix.ClosedSubgroup.lieAlgebra_le_skewHermitian`: every generator in `lieAlgebra G hG`
  is skew-Hermitian.
* `Cslib.Matrix.ClosedSubgroup.conj_mem_lieAlgebra` and
  `Cslib.Matrix.ClosedSubgroup.commutator_mem_lieAlgebra`: closure under adjoint action and
  commutators.

## References

* [B. C. Hall, *Lie Groups, Lie Algebras, and Representations*][Hall2015]
* [J. von Neumann, *Über die analytischen Eigenschaften von Gruppen linearer Transformationen und
  ihrer Darstellungen*][vonNeumann1929]
-/

public section

open scoped Matrix Topology

namespace Cslib.Matrix.ClosedSubgroup

/-! ### Skew-Hermitian and Hermitian real subspaces -/

/-- The real subspace of skew-Hermitian complex matrices `{A | Aᴴ = -A}` [Hall2015], promoting
Mathlib's `AddSubgroup` `skewAdjoint (Matrix ι ι ℂ)` to a `Submodule ℝ` for orthogonal
decomposition. -/
def skewHermitianSubspace (ι : Type*) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {A | Aᴴ = -A}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_zero, neg_zero]
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.conjTranspose_add, hA, hB, neg_add]
  smul_mem' := fun c {A} hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.conjTranspose_smul, star_trivial, hA, smul_neg]

@[simp]
theorem mem_skewHermitianSubspace {ι : Type*}
    {A : Matrix ι ι ℂ} : A ∈ skewHermitianSubspace ι ↔ Aᴴ = -A :=
  Iff.rfl

/-- The real subspace of Hermitian complex matrices `{H | Hᴴ = H}` [Hall2015], promoting Mathlib's
`AddSubgroup` `selfAdjoint (Matrix ι ι ℂ)` to a `Submodule ℝ`. -/
def hermitianSubspace (ι : Type*) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {H | Hᴴ = H}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_zero]
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.conjTranspose_add, hA, hB]
  smul_mem' := fun c {A} hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.conjTranspose_smul, star_trivial, hA]

@[simp]
theorem mem_hermitianSubspace {ι : Type*}
    {H : Matrix ι ι ℂ} : H ∈ hermitianSubspace ι ↔ Hᴴ = H :=
  Iff.rfl

/-! ### Topology and compactness of the unitary group -/

/-- The unitary group `Matrix.unitaryGroup ι ℂ` is closed in `Matrix ι ι ℂ` [Hall2015]. -/
theorem isClosed_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) :=
  (Set.ext fun _ => Unitary.mem_iff : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) =
      {U | star U * U = 1} ∩ {U | U * star U = 1}) ▸
    (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)

/-- The unitary group `Matrix.unitaryGroup ι ℂ` is compact in `Matrix ι ι ℂ` [Hall2015]. -/
theorem isCompact_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  open scoped Matrix.Norms.Elementwise in
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_unitaryGroup ι,
      isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hU => entrywise_sup_norm_bound_of_unitary hU⟩⟩

/-- The unitary group `Matrix.unitaryGroup ι ℂ` is a compact topological space [Hall2015]. -/
theorem compactSpace_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CompactSpace (Matrix.unitaryGroup ι ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup ι)

/-- The image of a closed subgroup of `Matrix.unitaryGroup ι ℂ` in `Matrix ι ι ℂ` is closed. -/
theorem isClosed_val_image_of_isClosed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)}
    (hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))) :
    IsClosed (Subtype.val '' (G : Set (Matrix.unitaryGroup ι ℂ))) :=
  (isClosed_unitaryGroup ι).isClosedEmbedding_subtypeVal.isClosedMap _ hG

/-! ### Continuity and differentiability of the matrix exponential -/

/-- The matrix exponential `NormedSpace.exp` is continuous on `Matrix ι ι ℂ` [Hall2015]. -/
theorem continuous_matrix_exp (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Continuous (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  exact NormedSpace.exp_continuous

/-- The exponential of a skew-Hermitian matrix is unitary [Hall2015]. -/
theorem exp_mem_unitaryGroup_of_skewHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A ∈ skewHermitianSubspace ι) :
    NormedSpace.exp A ∈ Matrix.unitaryGroup ι ℂ := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact mem_skewHermitianSubspace.mp hA)

/-- Entrywise derivative of the one-parameter curve `s ↦ exp (s • A)` [Hall2015]. -/
theorem hasDerivAt_exp_smul_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t : ℝ) (a b : ι) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) a b)
      ((A * NormedSpace.exp (t • A)) a b) t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let eval : Matrix ι ι ℂ →L[ℝ] ℂ :=
    { toLinearMap := ⟨⟨fun M => M a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      cont := (continuous_apply b).comp (continuous_apply a) }
  convert (eval.hasFDerivAt.comp t (hasDerivAt_exp_smul_const' A t).hasFDerivAt).hasDerivAt using 1
  · rfl
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl

/-! ### Lie algebra of a closed subgroup of the unitary group -/

/-- The set of Lie algebra generators of a subgroup `G ≤ Matrix.unitaryGroup ι ℂ`
[Hall2015, vonNeumann1929]. -/
@[expose]
def lieAlgebraSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix.unitaryGroup ι ℂ)) : Set (Matrix ι ι ℂ) :=
  {A | ∀ t : ℝ, NormedSpace.exp (t • A) ∈ Subtype.val '' (G : Set (Matrix.unitaryGroup ι ℂ))}

/-- Every generator in `lieAlgebraSet G` is skew-Hermitian [Hall2015]. -/
theorem mem_skewHermitian_of_mem_lieAlgebraSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)} {A : Matrix ι ι ℂ}
    (hA : A ∈ lieAlgebraSet G) : A ∈ skewHermitianSubspace ι := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  have hconst : (fun t : ℝ => NormedSpace.exp (t • A) * NormedSpace.exp (t • Aᴴ)) = fun _ => 1 :=
    funext fun t => by
      obtain ⟨g, _, hg⟩ := hA t
      rw [show NormedSpace.exp (t • Aᴴ) = (NormedSpace.exp (t • A))ᴴ by
        rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial], ← hg]
      exact Unitary.mul_star_self_of_mem g.property
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) * NormedSpace.exp (t • Aᴴ))
      (A + Aᴴ) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul] using
      (hasDerivAt_exp_smul_const' A (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const' Aᴴ (0 : ℝ))
  exact eq_neg_of_add_eq_zero_right (hd.unique (hconst ▸ hasDerivAt_const 0 1))

/-- The real Lie algebra of a closed subgroup `G ≤ Matrix.unitaryGroup ι ℂ`
[Hall2015, vonNeumann1929]. -/
noncomputable def lieAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix.unitaryGroup ι ℂ))
    (hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := lieAlgebraSet G
  zero_mem' := by
    intro t
    refine ⟨1, G.one_mem, ?_⟩
    simp only [smul_zero, NormedSpace.exp_zero, OneMemClass.coe_one]
  add_mem' := by
    intro A B hA hB t
    have htend : Filter.Tendsto
        (fun k : ℕ =>
          (NormedSpace.exp (((k : ℝ)⁻¹) • (t • A)) *
            NormedSpace.exp (((k : ℝ)⁻¹) • (t • B))) ^ k)
        Filter.atTop (nhds (NormedSpace.exp (t • (A + B)))) := by
      simpa only [smul_add] using Matrix.tendsto_lieTrotter (t • A) (t • B)
    have hmem : ∀ k : ℕ,
        (NormedSpace.exp (((k : ℝ)⁻¹) • (t • A)) *
          NormedSpace.exp (((k : ℝ)⁻¹) • (t • B))) ^ k ∈
        Subtype.val '' (G : Set (Matrix.unitaryGroup ι ℂ)) := by
      intro k
      obtain ⟨g, hg, hgv⟩ := hA (((k : ℝ)⁻¹) * t)
      obtain ⟨h, hh, hhv⟩ := hB (((k : ℝ)⁻¹) * t)
      refine ⟨(g * h) ^ k, G.pow_mem (G.mul_mem hg hh) k, ?_⟩
      simp only [smul_smul, ← hgv, ← hhv, SubmonoidClass.coe_pow, Submonoid.coe_mul]
    exact (isClosed_val_image_of_isClosed hG).mem_of_tendsto htend
      (Filter.Eventually.of_forall hmem)
  smul_mem' := by
    intro c A hA t
    rw [smul_smul]
    exact hA (t * c)

@[simp]
theorem mem_lieAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)}
    {hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))}
    {A : Matrix ι ι ℂ} :
    A ∈ lieAlgebra G hG ↔ A ∈ lieAlgebraSet G :=
  Iff.rfl

/-- The Lie algebra of a closed subgroup of `Matrix.unitaryGroup ι ℂ` consists of skew-Hermitian
matrices [Hall2015]. -/
theorem lieAlgebra_le_skewHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix.unitaryGroup ι ℂ))
    (hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))) :
    lieAlgebra G hG ≤ skewHermitianSubspace ι :=
  fun _ hA => mem_skewHermitian_of_mem_lieAlgebraSet hA

/-- The Lie algebra `lieAlgebra G hG` is invariant under conjugation by elements of `G`
[Hall2015]. -/
theorem conj_mem_lieAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)}
    {hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))}
    {g : Matrix.unitaryGroup ι ℂ} (hg : g ∈ G)
    {A : Matrix ι ι ℂ} (hA : A ∈ lieAlgebra G hG) :
    g.val * A * g.valᴴ ∈ lieAlgebra G hG := fun t => by
  have hmul : g.val * g.valᴴ = 1 := Unitary.mul_star_self_of_mem g.property
  obtain ⟨u, hu, huv⟩ := hA t
  refine ⟨g * u * g⁻¹, G.mul_mem (G.mul_mem hg hu) (G.inv_mem hg), ?_⟩
  have hinv : g.val⁻¹ = g.valᴴ := Matrix.inv_eq_right_inv hmul
  rw [← smul_mul_assoc, ← mul_smul_comm, ← hinv,
    Matrix.exp_conj _ _
      (isUnit_iff_exists.mpr ⟨g.valᴴ, hmul, Unitary.star_mul_self_of_mem g.property⟩),
    hinv, ← huv]
  rfl

/-- The Lie algebra `lieAlgebra G hG` is closed under the matrix commutator `A * B - B * A`
[Hall2015, vonNeumann1929]. -/
theorem commutator_mem_lieAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)}
    {hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))}
    {A B : Matrix ι ι ℂ}
    (hA : A ∈ lieAlgebra G hG) (hB : B ∈ lieAlgebra G hG) :
    A * B - B * A ∈ lieAlgebra G hG := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let γ (t : ℝ) : Matrix ι ι ℂ := NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A))
  have hγ_mem (t : ℝ) : γ t ∈ lieAlgebra G hG := by
    obtain ⟨g, hg, hgv⟩ := hA t
    have hstar : g.valᴴ = NormedSpace.exp (t • (-A)) := by
      rw [hgv, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial,
        mem_skewHermitian_of_mem_lieAlgebraSet hA]
    exact (show g.val * B * g.valᴴ = γ t by rw [hstar, hgv]) ▸
      conj_mem_lieAlgebra (hG := hG) hg hB
  have hderiv : HasDerivAt γ (A * B - B * A) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, mul_neg, sub_eq_add_neg] using
      ((hasDerivAt_exp_smul_const' A (0 : ℝ)).mul_const B).fun_mul
        (hasDerivAt_exp_smul_const' (-A) (0 : ℝ))
  have htend : Filter.Tendsto (fun t : ℝ => t⁻¹ • (γ t - B))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A * B - B * A)) := by
    simpa only [γ, zero_add, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using
      hderiv.tendsto_slope_zero_right
  exact (lieAlgebra G hG).isClosed_of_finiteDimensional.mem_of_tendsto htend <|
    Filter.Eventually.of_forall fun t =>
      (lieAlgebra G hG).smul_mem t⁻¹ ((lieAlgebra G hG).sub_mem (hγ_mem t) hB)

end Cslib.Matrix.ClosedSubgroup
