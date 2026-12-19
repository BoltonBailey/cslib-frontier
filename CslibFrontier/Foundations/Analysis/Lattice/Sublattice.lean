/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum

import CslibFrontier.Foundations.Analysis.Lattice.Dual

/-!
# Saturated sublattices, orthogonal quotients, and Gram–Schmidt volume bounds

This module develops basic geometry of arbitrary-rank discrete `ℤ`-submodules `Λ` of a real inner
product space `E`:

* `ZLattice.IsSaturated Λ₁ Λ`: `Λ₁` is a primitive (saturated) sublattice of `Λ`, meaning
  `Λ₁ ≤ Λ` and `Λ ∩ span ℝ Λ₁ = Λ₁`.
* `ZLattice.quotientLattice Λ₁ Λ`: the orthogonal projection of `Λ` along `span ℝ Λ₁`.

To avoid introducing a parallel lattice-determinant definition alongside `ZLattice.covolume`,
volume relations on arbitrary-rank sublattices are stated directly in terms of the Gram–Schmidt
product `∏ i, ‖gramSchmidt ℝ b i‖` of a `ℤ`-basis `b` (which equals `√(det (Matrix.gram ℝ b))` by
`InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq`).

## Main definitions

* `ZLattice.IsSaturated`: saturated (primitive) sublattice predicate.
* `ZLattice.quotientLattice`: orthogonal quotient lattice `Λ / Λ₁`.

## Main results

* `ZLattice.discreteTopology_span_int`: the `ℤ`-span of a finite `ℝ`-linearly independent family
  is discrete.
* `ZLattice.exists_basis_of_discrete`: every discrete `ℤ`-submodule of a finite-dimensional real
  normed space has an `ℝ`-linearly independent `ℤ`-basis of length
  `finrank ℝ (Submodule.span ℝ (Λ : Set E))`.
* `ZLattice.discreteTopology_quotientLattice`, `ZLattice.finrank_span_add_quotientLattice`:
  `quotientLattice Λ₁ Λ` is discrete when `Λ` is discrete and `Λ₁ ≤ Λ`, and its real-span rank
  satisfies `rk(Λ₁) + rk(Λ / Λ₁) = rk(Λ)` for any `Λ₁ ≤ Λ`.
* `ZLattice.prod_norm_gramSchmidt_eq_of_span_eq`,
  `ZLattice.IsSaturated.prod_norm_gramSchmidt_eq_mul`, `ZLattice.prod_norm_gramSchmidt_map_le`,
  `ZLattice.prod_norm_gramSchmidt_quotient_le`: basis invariance, multiplicativity over saturated
  sublattices, bounded-linear-image bounds, and quotient volume bounds.
* `ZLattice.minimum_le_sqrt_mul_prod_gramSchmidt_rpow`: Minkowski's first theorem for an
  arbitrary-rank discrete lattice with basis `b : Fin k → E` (`0 < k`,
  [AnthropicLattices2026P02] Section 2.1, Fact 2.1(e)–(f), p. 20).

## References

* [Anthropic, *Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and
  GapSVP*][AnthropicLattices2026P02], Section 2.1 (Fact 2.1(e)–(f), (h) and Lemma 2.2, pp. 19–21),
  and [Lattices.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/Common/Lattices.lean)
  (Apache-2.0); all proofs here are written natively on `cslib-frontier`'s lattice and
  Gram–Schmidt APIs.
-/

public section

namespace ZLattice

open Module InnerProductSpace MeasureTheory
open scoped Matrix RealInnerProductSpace

section ModuleBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `Λ₁` is a saturated (primitive) sublattice of `Λ`: it lies in `Λ` and contains every vector of
`Λ` that lies in its real span. -/
@[expose] def IsSaturated (Λ₁ Λ : Submodule ℤ E) : Prop :=
  Λ₁ ≤ Λ ∧ ∀ x ∈ Λ, x ∈ Submodule.span ℝ (Λ₁ : Set E) → x ∈ Λ₁

theorem IsSaturated.trans {Λ₁ Λ₂ Λ₃ : Submodule ℤ E} (h₁ : IsSaturated Λ₁ Λ₂)
    (h₂ : IsSaturated Λ₂ Λ₃) : IsSaturated Λ₁ Λ₃ :=
  ⟨h₁.1.trans h₂.1, fun x hx hspan ↦
    h₁.2 x (h₂.2 x hx (Submodule.span_mono (show (Λ₁ : Set E) ⊆ Λ₂ from h₁.1) hspan)) hspan⟩

theorem IsSaturated.of_le {Λ₁ M Λ : Submodule ℤ E} (h : IsSaturated Λ₁ Λ) (h₁ : Λ₁ ≤ M)
    (hM : M ≤ Λ) : IsSaturated Λ₁ M :=
  ⟨h₁, fun x hx hspan ↦ h.2 x (hM hx) hspan⟩

theorem isSaturated_inf (Λ : Submodule ℤ E) (W : Submodule ℝ E) :
    IsSaturated (Λ ⊓ W.restrictScalars ℤ) Λ :=
  ⟨inf_le_left, fun _ hx hspan ↦
    ⟨hx, (Submodule.span_le.2 (show ((Λ ⊓ W.restrictScalars ℤ : Submodule ℤ E) : Set E) ⊆ W from
      fun _ hy ↦ hy.2)) hspan⟩⟩

theorem span_map_restrictScalars {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (f : E →ₗ[ℝ] E') (Λ : Submodule ℤ E) :
    Submodule.span ℝ ((Λ.map (f.restrictScalars ℤ) : Submodule ℤ E') : Set E') =
      (Submodule.span ℝ (Λ : Set E)).map f := by
  change Submodule.span ℝ (f '' (Λ : Set E)) = _
  exact (Submodule.map_span f (Λ : Set E)).symm

theorem IsSaturated.map_injective {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {Λ₁ Λ : Submodule ℤ E} (h : IsSaturated Λ₁ Λ) {f : E →ₗ[ℝ] E'} (hf : Function.Injective f) :
    IsSaturated (Λ₁.map (f.restrictScalars ℤ)) (Λ.map (f.restrictScalars ℤ)) := by
  refine ⟨Submodule.map_mono h.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hspan
  rw [span_map_restrictScalars, Submodule.mem_map] at hspan
  obtain ⟨y, hy, hfy⟩ := hspan
  obtain rfl : y = x := hf hfy
  exact ⟨y, h.2 y hx hy, rfl⟩

/-- Any `ℝ`-linearly independent family generating `Λ` over `ℤ` has length equal to
`finrank ℝ (Submodule.span ℝ (Λ : Set E))`. -/
theorem finrank_span_eq_of_basis {k : ℕ} {b : Fin k → E} (hli : LinearIndependent ℝ b)
    {Λ : Submodule ℤ E} (hspan : Submodule.span ℤ (Set.range b) = Λ) :
    finrank ℝ (Submodule.span ℝ (Λ : Set E)) = k := by
  rw [← hspan, Submodule.span_span_of_tower ℤ ℝ, finrank_span_eq_card hli, Fintype.card_fin]

theorem IsSaturated.eq_of_finrank_span_le [FiniteDimensional ℝ E] {Λ₁ Λ : Submodule ℤ E}
    (hsat : IsSaturated Λ₁ Λ)
    (hrk : finrank ℝ (Submodule.span ℝ (Λ : Set E)) ≤
      finrank ℝ (Submodule.span ℝ (Λ₁ : Set E))) : Λ₁ = Λ := by
  have hsp : Submodule.span ℝ (Λ₁ : Set E) = Submodule.span ℝ (Λ : Set E) :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (show (Λ₁ : Set E) ⊆ Λ from hsat.1)) hrk
  exact le_antisymm hsat.1 fun x hx ↦ hsat.2 x hx (hsp.symm ▸ Submodule.subset_span hx)

end ModuleBasic

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any `ℤ`-span of a finite `ℝ`-linearly independent family is discrete. -/
theorem discreteTopology_span_int {k : ℕ} {b : Fin k → E} (hli : LinearIndependent ℝ b) :
    DiscreteTopology (Submodule.span ℤ (Set.range b)) := by
  let V := Submodule.span ℝ (Set.range b)
  let bV : Basis (Fin k) ℝ V := Basis.span hli
  have hbV_coe (i : Fin k) : (bV i : E) = b i := by simp [bV, V, Basis.span_apply]
  have hmap : Submodule.span ℤ (Set.range b) =
      (Submodule.span ℤ (Set.range bV)).map (V.subtype.restrictScalars ℤ) := by
    rw [Submodule.map_span]
    refine congrArg (Submodule.span ℤ) (Set.ext fun x ↦ ?_)
    simp only [Set.mem_range, Set.mem_image, LinearMap.coe_restrictScalars, Submodule.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨bV i, ⟨i, rfl⟩, (hbV_coe i).trans hi⟩,
      fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, (hbV_coe i).symm.trans hx⟩⟩
  have hdisc : DiscreteTopology (Submodule.span ℤ (Set.range bV)) := inferInstance
  let e : Submodule.span ℤ (Set.range bV) ≃ₜ Submodule.span ℤ (Set.range b) := {
    toFun := fun x ↦ ⟨(x.val : E), hmap ▸ ⟨x.val, x.property, rfl⟩⟩
    invFun := fun y ↦ ⟨⟨y.val, by
      have hy : y.val ∈
          Submodule.span ℝ ((Submodule.span ℤ (Set.range b) : Submodule ℤ E) : Set E) :=
        Submodule.subset_span y.property
      rwa [Submodule.span_span_of_tower ℤ ℝ] at hy⟩, by
      have hy : y.val ∈ (Submodule.span ℤ (Set.range bV)).map (V.subtype.restrictScalars ℤ) :=
        hmap ▸ y.property
      obtain ⟨z, hz, hzy⟩ := hy
      exact (Subtype.ext hzy : z = ⟨y.val, _⟩) ▸ hz⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := continuous_induced_rng.2 (continuous_induced_rng.2 continuous_subtypeVal)
  }
  exact e.discreteTopology_iff.mp hdisc

/-- Every discrete `ℤ`-submodule `Λ` admits an `ℝ`-linearly independent `ℤ`-basis of cardinality
`finrank ℝ (Submodule.span ℝ (Λ : Set E))`. -/
theorem exists_basis_of_discrete [FiniteDimensional ℝ E] (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] :
    ∃ b : Fin (finrank ℝ (Submodule.span ℝ (Λ : Set E))) → E,
      LinearIndependent ℝ b ∧ Submodule.span ℤ (Set.range b) = Λ := by
  classical
  have : DiscreteTopology (restrictToSpan Λ) := discreteTopology_restrictToSpan Λ
  have : IsZLattice ℝ (restrictToSpan Λ) := isZLattice_restrictToSpan Λ
  let V := Submodule.span ℝ (Λ : Set E)
  let bZ := Free.chooseBasis ℤ (restrictToSpan Λ)
  let bR := bZ.ofZLatticeBasis ℝ
  let e : Fin (finrank ℝ V) ≃ Free.ChooseBasisIndex ℤ (restrictToSpan Λ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← finrank_eq_card_basis bR])
  refine ⟨fun i ↦ (bR (e i) : E),
    (bR.linearIndependent.comp e e.injective).map' V.subtype (Submodule.ker_subtype V), ?_⟩
  have hspanV : Submodule.span ℤ (Set.range (bR ∘ e)) = restrictToSpan Λ := by
    rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
    exact bZ.ofZLatticeBasis_span ℝ
  have hmap : Submodule.span ℤ (Set.range fun i ↦ (bR (e i) : E)) =
      (restrictToSpan Λ).map (V.subtype.restrictScalars ℤ) := by
    have h1 := congrArg (Submodule.map (V.subtype.restrictScalars ℤ)) hspanV
    rw [Submodule.map_span] at h1
    rw [← h1]
    refine congrArg (Submodule.span ℤ) (Set.ext fun x ↦ ?_)
    simp only [Set.mem_range, Set.mem_image, LinearMap.coe_restrictScalars, Submodule.coe_subtype,
      Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨bR (e i), ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, hx⟩⟩
  rw [hmap]
  ext x
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩

end Normed

section GramProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem prod_norm_gramSchmidt_eq_sqrt_det_gram {k : ℕ} (b : Fin k → E) :
    ∏ i, ‖gramSchmidt ℝ b i‖ = Real.sqrt (Matrix.gram ℝ b).det := by
  rw [det_gram_eq_prod_norm_gramSchmidt_sq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Finset.prod_pow, Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]

private theorem prod_norm_gramSchmidt_le_of_span_le {k : ℕ} {b u : Fin k → E}
    (hu_li : LinearIndependent ℝ u)
    (hle : Submodule.span ℤ (Set.range u) ≤ Submodule.span ℤ (Set.range b)) :
    ∏ i, ‖gramSchmidt ℝ b i‖ ≤ ∏ i, ‖gramSchmidt ℝ u i‖ := by
  have hcoeff (j : Fin k) : ∃ c : Fin k → ℤ, u j = ∑ i, c i • b i := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
      (hle (Submodule.subset_span ⟨j, rfl⟩))
    exact ⟨c, hc.symm⟩
  choose Z hZ using hcoeff
  let ZI : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j ↦ Z j i
  let ZR : Matrix (Fin k) (Fin k) ℝ := (Int.castRingHom ℝ).mapMatrix ZI
  have hgram : Matrix.gram ℝ u = ZRᵀ * Matrix.gram ℝ b * ZR := by
    ext j l
    rw [Matrix.gram_apply, hZ j, hZ l, sum_inner]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ZR, ZI, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom, Matrix.gram_apply, inner_sum,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdet : (Matrix.gram ℝ u).det = (ZI.det : ℝ) ^ 2 * (Matrix.gram ℝ b).det := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det]
    simp only [Int.coe_castRingHom]
    ring
  have hZne : ZI.det ≠ 0 := fun h0 ↦
    (Matrix.det_gram_ne_zero_iff_linearIndependent.2 hu_li) (by
      rw [hdet, h0]
      simp)
  have h1 : (1 : ℝ) ≤ (ZI.det : ℝ) ^ 2 := by
    have hZ1 : (1 : ℤ) ≤ ZI.det ^ 2 := by nlinarith [Int.one_le_abs hZne, sq_abs ZI.det]
    exact_mod_cast hZ1
  have hgb : 0 ≤ (Matrix.gram ℝ b).det := by
    rw [det_gram_eq_prod_norm_gramSchmidt_sq]
    exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  rw [prod_norm_gramSchmidt_eq_sqrt_det_gram, prod_norm_gramSchmidt_eq_sqrt_det_gram, hdet]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Basis invariance of the Gram–Schmidt product `∏ i, ‖gramSchmidt ℝ b i‖`. -/
theorem prod_norm_gramSchmidt_eq_of_span_eq {k₁ k₂ : ℕ} {b₁ : Fin k₁ → E} {b₂ : Fin k₂ → E}
    (h₁ : LinearIndependent ℝ b₁) (h₂ : LinearIndependent ℝ b₂)
    (heq : Submodule.span ℤ (Set.range b₁) = Submodule.span ℤ (Set.range b₂)) :
    ∏ i, ‖gramSchmidt ℝ b₁ i‖ = ∏ i, ‖gramSchmidt ℝ b₂ i‖ := by
  have hk : k₁ = k₂ := by
    have h1 := finrank_span_eq_of_basis h₁ rfl
    have h2 := finrank_span_eq_of_basis h₂ heq.symm
    omega
  subst hk
  exact le_antisymm (prod_norm_gramSchmidt_le_of_span_le h₂ heq.ge)
    (prod_norm_gramSchmidt_le_of_span_le h₁ heq.le)

variable [FiniteDimensional ℝ E]

/-- The quotient lattice `Λ / Λ₁`: the orthogonal projection of `Λ` along `span ℝ Λ₁`. -/
@[expose] noncomputable def quotientLattice (Λ₁ Λ : Submodule ℤ E) : Submodule ℤ E :=
  Λ.map (((Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)

theorem span_quotientLattice {Λ₁ Λ : Submodule ℤ E} (h : Λ₁ ≤ Λ) :
    Submodule.span ℝ ((quotientLattice Λ₁ Λ : Submodule ℤ E) : Set E) =
      Submodule.span ℝ (Λ : Set E) ⊓ (Submodule.span ℝ (Λ₁ : Set E))ᗮ := by
  set V₁ := Submodule.span ℝ (Λ₁ : Set E)
  set V := Submodule.span ℝ (Λ : Set E)
  rw [quotientLattice, span_map_restrictScalars]
  refine le_antisymm ?_ fun x ⟨hxV, hxO⟩ ↦ ⟨x, hxV, Submodule.starProjection_eq_self_iff.2 hxO⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, Submodule.starProjection_apply_mem _ _⟩
  have hsub : (V₁ᗮ.starProjection : E →ₗ[ℝ] E) x = x - V₁.starProjection x :=
    eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal (K := V₁) x)
  rw [hsub]
  exact V.sub_mem hx (Submodule.span_mono (show (Λ₁ : Set E) ⊆ Λ from h)
    (Submodule.starProjection_apply_mem _ _))

private theorem exists_lift_norm_sq_le {Λ₁ Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (h : Λ₁ ≤ Λ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ q ∈ quotientLattice Λ₁ Λ,
      ∃ y ∈ Λ, (Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection y = q ∧
        ‖y‖ ^ 2 ≤ R ^ 2 + ‖q‖ ^ 2 := by
  have : DiscreteTopology Λ₁ := DiscreteTopology.of_subset inferInstance h
  obtain ⟨b₁, hb₁_li, hb₁_span⟩ := exists_basis_of_discrete Λ₁
  let V₁ := Submodule.span ℝ (Λ₁ : Set E)
  have hV₁ : V₁ = Submodule.span ℝ (Set.range b₁) := by
    simpa [V₁, Submodule.span_span_of_tower ℤ ℝ] using
      congrArg (fun M : Submodule ℤ E ↦ Submodule.span ℝ (M : Set E)) hb₁_span.symm
  let b₁V : Basis (Fin (finrank ℝ V₁)) ℝ V₁ :=
    (Basis.span hb₁_li).map (LinearEquiv.ofEq _ _ hV₁.symm)
  have hb₁V_coe (i : Fin (finrank ℝ V₁)) : (b₁V i : E) = b₁ i := by simp [b₁V, Basis.span_apply]
  let R : ℝ := ∑ i, ‖b₁ i‖
  refine ⟨R, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun q hq ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hq
  let c := b₁V.repr (V₁.orthogonalProjectionOnto x)
  let x₁ : E := ∑ i, ⌊c i⌋ • b₁ i
  have hx₁ : x₁ ∈ Λ₁ := Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (hb₁_span ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hx₁V : x₁ ∈ V₁ := Submodule.subset_span hx₁
  have hproj_x₁ : V₁ᗮ.starProjection x₁ = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff V₁ᗮ).2 (V₁.le_orthogonal_orthogonal hx₁V)
  have hproj_eq : V₁ᗮ.starProjection (x - x₁) = V₁ᗮ.starProjection x := by
    rw [map_sub, hproj_x₁, sub_zero]
  refine ⟨x - x₁, Λ.sub_mem hx (h hx₁), hproj_eq, ?_⟩
  have hpar : V₁.starProjection (x - x₁) = ∑ i, (c i - (⌊c i⌋ : ℝ)) • b₁ i := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.2 hx₁V]
    have hrepr : V₁.starProjection x = ∑ i, c i • b₁ i := by
      have hsum := congrArg Subtype.val (b₁V.sum_repr (V₁.orthogonalProjectionOnto x))
      rw [Submodule.coe_sum] at hsum
      have hterms : ∑ i, (c i • b₁V i : E) = ∑ i, c i • b₁ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hb₁V_coe]
      exact (Submodule.coe_orthogonalProjectionOnto_apply V₁ x).symm.trans
        (hsum.symm.trans hterms)
    rw [hrepr, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_smul, Int.cast_smul_eq_zsmul]
  have hpar_le : ‖V₁.starProjection (x - x₁)‖ ≤ R := by
    rw [hpar]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  have horth : ⟪V₁.starProjection (x - x₁), V₁ᗮ.starProjection (x - x₁)⟫ = 0 :=
    (Submodule.mem_orthogonal V₁ _).1 (Submodule.starProjection_apply_mem _ _) _
      (Submodule.starProjection_apply_mem _ _)
  have hsq : ‖x - x₁‖ ^ 2 =
      ‖V₁.starProjection (x - x₁)‖ ^ 2 + ‖V₁ᗮ.starProjection (x - x₁)‖ ^ 2 := by
    conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := V₁) (x - x₁)]
    rw [norm_add_sq_real, horth]
    ring
  change ‖x - x₁‖ ^ 2 ≤ R ^ 2 + ‖V₁ᗮ.starProjection x‖ ^ 2
  rw [hsq, hproj_eq]
  nlinarith [norm_nonneg (V₁.starProjection (x - x₁)), hpar_le]

/-- If `Λ₁ ≤ Λ` and `Λ` is discrete, the orthogonal quotient lattice `quotientLattice Λ₁ Λ` is
discrete. -/
theorem discreteTopology_quotientLattice {Λ₁ Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (h : Λ₁ ≤ Λ) : DiscreteTopology (quotientLattice Λ₁ Λ) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R, -, hlift⟩ := exists_lift_norm_sq_le h
  let V₁ := Submodule.span ℝ (Λ₁ : Set E)
  have hfin : {q : E | q ∈ quotientLattice Λ₁ Λ ∧ ‖q‖ ≤ 1}.Finite := by
    have hball : {y : E | y ∈ Λ ∧ ‖y‖ ≤ Real.sqrt (R ^ 2 + 1)}.Finite :=
      (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
        (Metric.isBounded_closedBall (x := (0 : E)) (r := Real.sqrt (R ^ 2 + 1)))
        Λ.toAddSubgroup.isClosed_of_discreteTopology).subset fun _ hy ↦
        ⟨by simpa [Metric.mem_closedBall] using hy.2, hy.1⟩
    refine (hball.image (V₁ᗮ.starProjection : E → E)).subset fun q ⟨hq, hq1⟩ ↦ ?_
    obtain ⟨y, hy, hproj, hsq⟩ := hlift q hq
    exact ⟨y, ⟨hy, Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg q])⟩, hproj⟩
  let S : Set E := {q : E | q ∈ quotientLattice Λ₁ Λ ∧ ‖q‖ ≤ 1 ∧ q ≠ 0}
  have hSfin : S.Finite := hfin.subset fun _ hq ↦ ⟨hq.1, hq.2.1⟩
  have hδ : ∃ δ > 0, ∀ q ∈ quotientLattice Λ₁ Λ, ‖q‖ < δ → q = 0 := by
    by_cases hSne : S.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := hSfin.toFinset.exists_min_image norm (by simpa using hSne)
      rw [Set.Finite.mem_toFinset] at hq₀
      refine ⟨min 1 ‖q₀‖, lt_min zero_lt_one (norm_pos_iff.2 hq₀.2.2), fun q hq hlt ↦ ?_⟩
      by_contra hq0
      exact (hlt.trans_le (min_le_right _ _)).not_ge
        (hmin q (hSfin.mem_toFinset.2 ⟨hq, (hlt.trans_le (min_le_left _ _)).le, hq0⟩))
    · exact ⟨1, zero_lt_one, fun q hq hlt ↦ by_contra fun hq0 ↦ hSne ⟨q, hq, hlt.le, hq0⟩⟩
  obtain ⟨δ, hδpos, hδ⟩ := hδ
  refine discreteTopology_iff_isOpen_singleton_zero.2 ?_
  rw [Metric.isOpen_singleton_iff]
  exact ⟨δ, hδpos, fun q hq ↦ Subtype.ext (hδ q q.property (by simpa [dist_zero_right] using hq))⟩

private theorem gramSchmidt_append_right {r₁ r₂ : ℕ} {b₁ : Fin r₁ → E} {c : Fin r₂ → E}
    {V₁ : Submodule ℝ E} (hV₁ : V₁ = Submodule.span ℝ (Set.range b₁)) (j : Fin r₂) :
    gramSchmidt ℝ (Fin.append b₁ c) (Fin.natAdd r₁ j) =
      gramSchmidt ℝ (fun l ↦ V₁ᗮ.starProjection (c l)) j := by
  set q := fun l ↦ V₁ᗮ.starProjection (c l)
  have hV₁_le : V₁ ≤ Submodule.span ℝ (Fin.append b₁ c '' Set.Iio (Fin.natAdd r₁ j)) := by
    rw [hV₁, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Fin.castAdd r₂ i,
      Fin.lt_def.2 (lt_of_lt_of_le i.isLt (Nat.le_add_right r₁ j)), Fin.append_left b₁ c i⟩
  have hspan_iio : Submodule.span ℝ (Fin.append b₁ c '' Set.Iio (Fin.natAdd r₁ j)) =
      V₁ ⊔ Submodule.span ℝ (q '' Set.Iio j) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (sup_le hV₁_le (Submodule.span_le.2 ?_))
    · rintro _ ⟨k, hk, rfl⟩
      refine Fin.addCases (fun i _ ↦ ?_) (fun l hl ↦ ?_) k hk
      · exact Fin.append_left b₁ c i ▸ Submodule.mem_sup_left (hV₁ ▸ Submodule.subset_span ⟨i, rfl⟩)
      · rw [Fin.append_right,
          ← Submodule.starProjection_add_starProjection_orthogonal (K := V₁) (c l)]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
          (Submodule.mem_sup_right (Submodule.subset_span
            ⟨l, Fin.lt_def.2 (Nat.lt_of_add_lt_add_left (n := r₁) hl), rfl⟩))
    · rintro _ ⟨l, hl, rfl⟩
      rw [show q l = c l - V₁.starProjection (c l) from
        eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal (K := V₁) (c l))]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨Fin.natAdd r₁ l,
          Fin.lt_def.2 (Nat.add_lt_add_left hl r₁), Fin.append_right b₁ c l⟩)
        (hV₁_le (Submodule.starProjection_apply_mem _ _))
  refine (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_).symm
  · rw [hspan_iio, Fin.append_right,
      ← Submodule.starProjection_add_starProjection_orthogonal (K := V₁) (c j),
      add_comm (V₁.starProjection (c j)), ← sub_sub]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (gramSchmidt_sub_mem_span_Iio ℝ q j))
      (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
  · rw [hspan_iio, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
    have hq_orth : Submodule.span ℝ (Set.range q) ≤ V₁ᗮ :=
      Submodule.span_le.2 fun _ ⟨l, hl⟩ ↦ hl ▸ Submodule.starProjection_apply_mem _ _
    rw [inner_add_left,
      (Submodule.mem_orthogonal V₁ _).1
        (hq_orth (span_gramSchmidt ℝ q ▸ Submodule.subset_span ⟨j, rfl⟩)) u₁ hu₁,
      (Submodule.mem_orthogonal _ _).1
        (Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio ℝ q j) u₂ hu₂,
      add_zero]

/-- Rank additivity for the orthogonal quotient lattice: `rk(Λ₁) + rk(Λ / Λ₁) = rk(Λ)`. -/
theorem finrank_span_add_quotientLattice {Λ₁ Λ : Submodule ℤ E} (h : Λ₁ ≤ Λ) :
    finrank ℝ (Submodule.span ℝ (Λ₁ : Set E)) +
      finrank ℝ (Submodule.span ℝ ((quotientLattice Λ₁ Λ : Submodule ℤ E) : Set E)) =
    finrank ℝ (Submodule.span ℝ (Λ : Set E)) := by
  rw [span_quotientLattice h, inf_comm]
  exact Submodule.finrank_add_inf_finrank_orthogonal
    (Submodule.span_mono (show (Λ₁ : Set E) ⊆ Λ from h))

/-- Volume multiplicativity for saturated sublattices in terms of Gram–Schmidt products. -/
theorem IsSaturated.prod_norm_gramSchmidt_eq_mul {Λ₁ Λ : Submodule ℤ E}
    (hsat : IsSaturated Λ₁ Λ) {k k₁ k₂ : ℕ} {b : Fin k → E} {b₁ : Fin k₁ → E} {q : Fin k₂ → E}
    (hb_li : LinearIndependent ℝ b) (hb_span : Submodule.span ℤ (Set.range b) = Λ)
    (hb₁_li : LinearIndependent ℝ b₁) (hb₁_span : Submodule.span ℤ (Set.range b₁) = Λ₁)
    (hq_li : LinearIndependent ℝ q)
    (hq_span : Submodule.span ℤ (Set.range q) = quotientLattice Λ₁ Λ) :
    ∏ i, ‖gramSchmidt ℝ b i‖ =
      (∏ i, ‖gramSchmidt ℝ b₁ i‖) * ∏ j, ‖gramSchmidt ℝ q j‖ := by
  set V₁ := Submodule.span ℝ (Λ₁ : Set E)
  choose c hc_mem hc_proj using fun j ↦ (hq_span ▸ Submodule.subset_span ⟨j, rfl⟩ :
    q j ∈ quotientLattice Λ₁ Λ)
  have hc_proj' (j) : V₁ᗮ.starProjection (c j) = q j := hc_proj j
  have ha_span : Submodule.span ℤ (Set.range (Fin.append b₁ c)) = Λ := by
    refine le_antisymm (Submodule.span_le.2 fun _ ⟨m, hm⟩ ↦ hm ▸ Fin.addCases
      (fun i ↦ Fin.append_left b₁ c i ▸ hsat.1 (hb₁_span ▸ Submodule.subset_span ⟨i, rfl⟩))
      (fun j ↦ Fin.append_right b₁ c j ▸ hc_mem j) m) fun x hx ↦ ?_
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (by
      rw [hq_span]
      exact ⟨x, hx, rfl⟩)
    have hker : V₁ᗮ.starProjection (x - ∑ j, z j • c j) = 0 := by
      rw [map_sub, map_sum, Finset.sum_congr rfl (fun j _ ↦ by rw [map_zsmul, hc_proj']), hz]
      exact sub_self _
    have hdiff : x - ∑ j, z j • c j ∈ Submodule.span ℤ (Set.range b₁) := hb₁_span.symm ▸
      hsat.2 _ (Λ.sub_mem hx (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hc_mem j)))
        (by simpa [Submodule.orthogonal_orthogonal] using
          (Submodule.starProjection_apply_eq_zero_iff V₁ᗮ).1 hker)
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hdiff
    rw [eq_add_of_sub_eq hw.symm]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Fin.castAdd _ i, Fin.append_left b₁ c i⟩))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Fin.natAdd _ j, Fin.append_right b₁ c j⟩))
  have ha_li : LinearIndependent ℝ (Fin.append b₁ c) := by
    refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    rw [Fin.sum_univ_add] at hg
    simp only [Fin.append_left, Fin.append_right] at hg
    have hproj := congrArg V₁ᗮ.starProjection hg
    have hL : V₁ᗮ.starProjection (∑ i, g (Fin.castAdd _ i) • b₁ i) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff V₁ᗮ).2 <| by
        rw [Submodule.orthogonal_orthogonal]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (hb₁_span ▸ Submodule.subset_span ⟨i, rfl⟩))
    have hR : V₁ᗮ.starProjection (∑ j, g (Fin.natAdd _ j) • c j) =
        ∑ j, g (Fin.natAdd _ j) • q j :=
      (map_sum V₁ᗮ.starProjection _ _).trans <|
        Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hc_proj']
    rw [map_add, hL, zero_add, hR, map_zero] at hproj
    have hgR : ∀ j, g (Fin.natAdd _ j) = 0 := Fintype.linearIndependent_iff.1 hq_li _ hproj
    simp only [hgR, zero_smul, Finset.sum_const_zero, add_zero] at hg
    exact Fin.addCases (Fintype.linearIndependent_iff.1 hb₁_li _ hg) hgR
  have hV₁ : V₁ = Submodule.span ℝ (Set.range b₁) := by
    simpa [V₁, Submodule.span_span_of_tower ℤ ℝ] using
      congrArg (fun M : Submodule ℤ E ↦ Submodule.span ℝ (M : Set E)) hb₁_span.symm
  rw [prod_norm_gramSchmidt_eq_of_span_eq hb_li ha_li (hb_span.trans ha_span.symm),
    Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ congrArg norm ?_
  · have hlow : IsLowerSet (Set.range (Fin.castAdd k₂ : Fin k₁ → _)) := by
      rintro _ m hm ⟨l, rfl⟩
      exact ⟨⟨m, lt_of_le_of_lt (show (m : ℕ) ≤ l from hm) l.isLt⟩, rfl⟩
    exact (gramSchmidt_comp (𝕜 := ℝ) (e := Fin.castAdd k₂) (Fin.append b₁ c)
      (fun _ _ h ↦ h) hlow i).symm.trans
      (congrArg (fun f ↦ gramSchmidt ℝ f i) (funext (Fin.append_left b₁ c)))
  · exact (gramSchmidt_append_right hV₁ i).trans
      (congrArg (fun f ↦ gramSchmidt ℝ f i) (funext hc_proj'))

omit [FiniteDimensional ℝ E] in
/-- If `‖f y‖ ≤ c · ‖y‖` on `span ℝ (range b)`, then `∏ ‖(f ∘ b)*ᵢ‖ ≤ c^k · ∏ ‖b*ᵢ‖`. -/
theorem prod_norm_gramSchmidt_map_le {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E']
    {k : ℕ} {b : Fin k → E} {f : E →ₗ[ℝ] E'} {c : ℝ}
    (hf : ∀ y ∈ Submodule.span ℝ (Set.range b), ‖f y‖ ≤ c * ‖y‖) :
    ∏ i, ‖gramSchmidt ℝ (f ∘ b) i‖ ≤ c ^ k * ∏ i, ‖gramSchmidt ℝ b i‖ := by
  have hpow : c ^ k = ∏ _i : Fin k, c := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have hgs_mem : gramSchmidt ℝ b i ∈ Submodule.span ℝ (Set.range b) :=
    span_gramSchmidt ℝ b ▸ Submodule.subset_span ⟨i, rfl⟩
  have hdiff : f (gramSchmidt ℝ b i) - (f ∘ b) i ∈ Submodule.span ℝ ((f ∘ b) '' Set.Iio i) := by
    change f (gramSchmidt ℝ b i) - f (b i) ∈ _
    rw [← map_sub]
    have h1 := Submodule.mem_map_of_mem (f := f) (gramSchmidt_sub_mem_span_Iio ℝ b i)
    rwa [Submodule.map_span, ← Set.image_comp] at h1
  exact (Cslib.ForMathlib.InnerProductSpace.norm_gramSchmidt_le_of_sub_mem ℝ hdiff).trans
    (hf _ hgs_mem)

omit [FiniteDimensional ℝ E] in
private theorem exists_pivot_subfamily {k : ℕ} (v : Fin k → E) :
    ∃ (r : ℕ) (σ : Fin r → Fin k),
      LinearIndependent ℝ (v ∘ σ) ∧
      Submodule.span ℝ (Set.range (v ∘ σ)) = Submodule.span ℝ (Set.range v) ∧
      ∀ j : Fin r, Submodule.span ℝ ((v ∘ σ) '' Set.Iio j) =
        Submodule.span ℝ (v '' Set.Iio (σ j)) := by
  induction k with
  | zero => exact ⟨0, Fin.elim0, linearIndependent_empty_type, by simp, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨r, σ, hli, hsp, hpre⟩ := ih (v ∘ Fin.castSucc)
    have hIio_cast (i : Fin k) : v '' Set.Iio i.castSucc = (v ∘ Fin.castSucc) '' Set.Iio i :=
      Set.ext fun x ↦ by
        simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
        exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨⟨a, lt_trans ha i.isLt⟩, ha, hx⟩,
          fun ⟨m, hm, hx⟩ ↦ ⟨m.castSucc, Fin.castSucc_lt_castSucc_iff.2 hm, hx⟩⟩
    by_cases hmem : v (Fin.last k) ∈ Submodule.span ℝ (Set.range (v ∘ Fin.castSucc))
    · refine ⟨r, Fin.castSucc ∘ σ, hli, le_antisymm
        (Submodule.span_mono (Set.range_comp_subset_range _ _)) (by
          rw [show v ∘ (Fin.castSucc ∘ σ) = (v ∘ Fin.castSucc) ∘ σ from rfl, hsp, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact Fin.lastCases hmem (fun l ↦ Submodule.subset_span ⟨l, rfl⟩) i), fun j ↦ ?_⟩
      change Submodule.span ℝ (((v ∘ Fin.castSucc) ∘ σ) '' Set.Iio j) = _
      rw [hpre j, Function.comp_apply, hIio_cast (σ j)]
    · let σ' : Fin (r + 1) → Fin (k + 1) := Fin.snoc (Fin.castSucc ∘ σ) (Fin.last k)
      have hcomp : v ∘ σ' = Fin.snoc ((v ∘ Fin.castSucc) ∘ σ) (v (Fin.last k)) :=
        funext fun j ↦ Fin.lastCases (by simp [σ']) (fun l ↦ by simp [σ']) j
      refine ⟨r + 1, σ', hcomp ▸ linearIndependent_finSnoc.2 ⟨hli, hsp ▸ hmem⟩, ?_, fun j ↦ ?_⟩
      · refine le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _))
          (Submodule.span_le.2 fun _ hi ↦ ?_)
        obtain ⟨i, rfl⟩ := hi
        refine Fin.lastCases (Submodule.subset_span ⟨Fin.last r, by simp [σ']⟩) (fun l ↦ ?_) i
        have hsub : Set.range ((v ∘ Fin.castSucc) ∘ σ) ⊆ Set.range (v ∘ σ') := by
          rintro _ ⟨m, rfl⟩
          exact ⟨m.castSucc, by simp [σ']⟩
        exact Submodule.span_mono hsub (hsp.symm ▸ Submodule.subset_span ⟨l, rfl⟩)
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have h1 : (v ∘ σ') '' Set.Iio (Fin.last r) = Set.range ((v ∘ Fin.castSucc) ∘ σ) :=
            Set.ext fun x ↦ by
              simp only [Set.mem_image, Set.mem_Iio, Set.mem_range, Function.comp_apply]
              exact ⟨fun ⟨a, ha, hx⟩ ↦ Fin.lastCases (fun h ↦ absurd h (lt_irrefl _))
                  (fun m _ h ↦ ⟨m, h ▸ by simp [σ']⟩) a ha hx,
                fun ⟨m, hm⟩ ↦ ⟨m.castSucc, Fin.castSucc_lt_last m, by simp [σ', hm]⟩⟩
          have h2 : v '' Set.Iio (σ' (Fin.last r)) = Set.range (v ∘ Fin.castSucc) :=
            Set.ext fun x ↦ by
              simp only [σ', Fin.snoc_last, Set.mem_image, Set.mem_Iio, Set.mem_range,
                Function.comp_apply]
              exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨⟨a, ha⟩, hx⟩,
                fun ⟨m, hm⟩ ↦ ⟨m.castSucc, Fin.castSucc_lt_last m, hm⟩⟩
          rw [h1, h2, hsp]
        · have h1 : (v ∘ σ') '' Set.Iio j'.castSucc = ((v ∘ Fin.castSucc) ∘ σ) '' Set.Iio j' :=
            Set.ext fun x ↦ by
              simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
              exact ⟨fun ⟨a, ha, hx⟩ ↦ Fin.lastCases
                  (fun h ↦ absurd h (Fin.castSucc_lt_last j').not_gt)
                  (fun m hm h ↦ ⟨m, Fin.castSucc_lt_castSucc_iff.1 hm, h ▸ by simp [σ']⟩)
                  a ha hx,
                fun ⟨m, hm, hx⟩ ↦ ⟨m.castSucc, Fin.castSucc_lt_castSucc_iff.2 hm,
                  by simp [σ', hx]⟩⟩
          rw [h1, show σ' j'.castSucc = (σ j').castSucc by simp [σ'], hIio_cast (σ j'), hpre j']

/-- Quotient volume bound from a basis of `Λ`: if `b` is a `ℤ`-basis of `Λ` with `‖b*ᵢ‖ ≤ M` for
all `i`, then any `ℤ`-basis `q : Fin r → E` of `quotientLattice Λ₁ Λ` satisfies
`∏ j, ‖q*ⱼ‖ ≤ M^r`. -/
theorem prod_norm_gramSchmidt_quotient_le {k r : ℕ} {b : Fin k → E} {q : Fin r → E}
    {Λ₁ Λ : Submodule ℤ E} (hspan : Submodule.span ℤ (Set.range b) = Λ)
    (hq_li : LinearIndependent ℝ q)
    (hq_span : Submodule.span ℤ (Set.range q) = quotientLattice Λ₁ Λ)
    {M : ℝ} (hgs : ∀ i, ‖gramSchmidt ℝ b i‖ ≤ M) :
    ∏ j, ‖gramSchmidt ℝ q j‖ ≤ M ^ r := by
  set π : E →ₗ[ℝ] E := (Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection
  let v : Fin k → E := π ∘ b
  obtain ⟨r', σ, hvσ_li, hvσ_span, hvσ_pre⟩ := exists_pivot_subfamily v
  have hv_span_int : Submodule.span ℤ (Set.range v) = quotientLattice Λ₁ Λ := by
    rw [← hspan, quotientLattice, Submodule.map_span]
    exact congrArg (Submodule.span ℤ) (Set.ext fun x ↦ by simp [v, π])
  have hr_eq : r' = r := by
    have h1 := finrank_span_eq_of_basis hvσ_li rfl
    have h2 := finrank_span_eq_of_basis hq_li hq_span
    have h3 : finrank ℝ (Submodule.span ℝ ((Submodule.span ℤ (Set.range (v ∘ σ)) :
          Submodule ℤ E) : Set E)) =
        finrank ℝ (Submodule.span ℝ ((quotientLattice Λ₁ Λ : Submodule ℤ E) : Set E)) := by
      rw [Submodule.span_span_of_tower ℤ ℝ, hvσ_span, ← hv_span_int,
        Submodule.span_span_of_tower ℤ ℝ]
    omega
  subst hr_eq
  have hle : Submodule.span ℤ (Set.range (v ∘ σ)) ≤ Submodule.span ℤ (Set.range q) := by
    rw [hq_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨b (σ j), hspan ▸ Submodule.subset_span ⟨σ j, rfl⟩, rfl⟩
  calc ∏ j, ‖gramSchmidt ℝ q j‖
      ≤ ∏ j, ‖gramSchmidt ℝ (v ∘ σ) j‖ := prod_norm_gramSchmidt_le_of_span_le hvσ_li hle
    _ ≤ ∏ _j : Fin r', M := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    _ = M ^ r' := by simp
  have hdiff : π (gramSchmidt ℝ b (σ j)) - (v ∘ σ) j ∈
      Submodule.span ℝ ((v ∘ σ) '' Set.Iio j) := by
    change π (gramSchmidt ℝ b (σ j)) - π (b (σ j)) ∈ Submodule.span ℝ ((v ∘ σ) '' Set.Iio j)
    rw [hvσ_pre j, ← map_sub]
    have h1 := Submodule.mem_map_of_mem (f := π) (gramSchmidt_sub_mem_span_Iio ℝ b (σ j))
    rwa [Submodule.map_span, ← Set.image_comp] at h1
  exact (Cslib.ForMathlib.InnerProductSpace.norm_gramSchmidt_le_of_sub_mem ℝ hdiff).trans
    (((Submodule.span ℝ (Λ₁ : Set E))ᗮ.norm_starProjection_apply_le _).trans (hgs (σ j)))

private theorem covolume_eq_prod_norm_gramSchmidt {k : ℕ} [Nonempty (Fin k)]
    {b : Fin k → EuclideanSpace ℝ (Fin k)}
    (hli : LinearIndependent ℝ b) {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    [DiscreteTopology L] [IsZLattice ℝ L] (hspan : Submodule.span ℤ (Set.range b) = L) :
    covolume L volume = ∏ i, ‖gramSchmidt ℝ b i‖ := by
  let bR : Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbR (l : Fin k) : bR l = b l := by simp [bR]
  let bZ : Basis (Fin k) ℤ L :=
    (bR.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ (by simp [← hspan, bR]))
  let u := EuclideanSpace.basisFun (Fin k) ℝ
  have hv : volume.real (ZSpan.fundamentalDomain u.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped u.toBasis volume),
      measureReal_def]
    exact (congrArg ENNReal.toReal u.volume_parallelepiped).trans ENNReal.toReal_one
  have hcov : covolume L volume = |u.toBasis.det bR| := by
    rw [covolume_eq_det_mul_measureReal L volume bZ u.toBasis, hv, mul_one]
    exact congrArg (|u.toBasis.det ·|) (funext fun i ↦ by simp [bZ, bR])
  have hgram : Matrix.gram ℝ b = (u.toBasis.toMatrix bR)ᵀ * u.toBasis.toMatrix bR := by
    ext i j
    rw [Matrix.gram_apply, Matrix.mul_apply, ← hbR i, ← hbR j, ← u.repr.inner_map_map,
      PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp [Matrix.transpose_apply, Basis.toMatrix_apply, mul_comm]
  rw [prod_norm_gramSchmidt_eq_sqrt_det_gram, hcov, hgram, Matrix.det_mul, Matrix.det_transpose,
    ← sq, Real.sqrt_sq_eq_abs, Basis.det_apply]

omit [FiniteDimensional ℝ E] in
/-- Minkowski's first theorem for an arbitrary-rank discrete lattice with `ℤ`-basis
`b : Fin k → E` (`0 < k`): `λ₁(Λ) ≤ √k · (∏ i, ‖b*ᵢ‖)^{1/k}`
([AnthropicLattices2026P02], Section 2.1, Fact 2.1(e)–(f), p. 20). -/
theorem minimum_le_sqrt_mul_prod_gramSchmidt_rpow {k : ℕ} (hk : 0 < k) {b : Fin k → E}
    (hli : LinearIndependent ℝ b) {Λ : Submodule ℤ E}
    (hspan : Submodule.span ℤ (Set.range b) = Λ) :
    minimum Λ ≤ Real.sqrt k * (∏ i, ‖gramSchmidt ℝ b i‖) ^ ((k : ℝ)⁻¹) := by
  let V := Submodule.span ℝ (Λ : Set E)
  have : FiniteDimensional ℝ V := by
    have hV : V = Submodule.span ℝ (Set.range b) := by
      simpa [V, Submodule.span_span_of_tower ℤ ℝ] using
        congrArg (fun M : Submodule ℤ E ↦ Submodule.span ℝ (M : Set E)) hspan.symm
    rw [hV]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr (finrank_span_eq_of_basis hli hspan))).repr
  let bV : Fin k → V := fun i ↦
    ⟨b i, Submodule.subset_span (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)⟩
  let b' : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ e (bV i)
  have hb'_li : LinearIndependent ℝ b' :=
    (LinearIndependent.of_comp V.subtype (show LinearIndependent ℝ (V.subtype ∘ bV) from hli)).map'
      e.toLinearMap (LinearEquiv.ker _)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℤ (Set.range b')
  have : DiscreteTopology L' := discreteTopology_span_int hb'_li
  have : IsZLattice ℝ L' := by
    let bR := basisOfLinearIndependentOfCardEqFinrank hb'_li (by simp)
    refine ⟨?_⟩
    rw [Submodule.span_span_of_tower ℤ ℝ]
    simpa [bR] using bR.span_eq
  have hmem_iff (x : V) : e x ∈ L' ↔ (x : E) ∈ Λ := by
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun ℤ,
      Submodule.mem_span_range_iff_exists_fun ℤ]
    refine exists_congr fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · have := congrArg (fun y ↦ (e.symm y : E)) hc
      simpa [b', bV, map_sum, map_zsmul] using this
    · have hVx : ∑ i, c i • bV i = x := Subtype.ext (by
        rw [Submodule.coe_sum]
        simpa [bV] using hc)
      simpa [b', map_sum, map_zsmul] using congrArg e hVx
  have hmin_eq : minimum L' = minimum Λ := by
    have hΛne : Λ ≠ ⊥ := fun h0 ↦ hli.ne_zero ⟨0, hk⟩ <|
      (Submodule.mem_bot ℤ).1 (h0 ▸ hspan ▸ Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩)
    have hL'ne : L' ≠ ⊥ := fun h0 ↦ hb'_li.ne_zero ⟨0, hk⟩ <|
      (Submodule.mem_bot ℤ).1 (h0 ▸ Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩)
    refine le_antisymm ((le_minimum_iff hΛne).2 fun x hx hx0 ↦ ?_) ((le_minimum_iff hL'ne).2
      fun y hy hy0 ↦ ?_)
    · simpa [e.norm_map] using minimum_le_norm (L := L')
        ((hmem_iff ⟨x, Submodule.subset_span hx⟩).2 hx)
        (fun h ↦ hx0 (congrArg Subtype.val (e.map_eq_zero_iff.1 h)))
    · have hne : (e.symm y : E) ≠ 0 := fun h ↦
        hy0 (by simpa using congrArg e (Subtype.ext (show (e.symm y : E) = (0 : V) from h)))
      exact (minimum_le_norm (L := Λ) ((hmem_iff (e.symm y)).1 (by simpa using hy)) hne).trans_eq
        (e.symm.norm_map y)
  have hcov_eq : covolume L' volume = ∏ i, ‖gramSchmidt ℝ b i‖ := by
    rw [covolume_eq_prod_norm_gramSchmidt hb'_li rfl, prod_norm_gramSchmidt_eq_sqrt_det_gram,
      prod_norm_gramSchmidt_eq_sqrt_det_gram]
    exact congrArg (fun M ↦ Real.sqrt M.det) (Matrix.ext fun i j ↦ e.inner_map_map (bV i) (bV j))
  simpa only [hmin_eq, hcov_eq, Fintype.card_fin] using minimum_le_sqrt_mul_covolume_rpow L'

end GramProduct

section Witnesses

private example :
    IsSaturated (Submodule.span ℤ {EuclideanSpace.basisFun (Fin 2) ℝ 0})
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))) ∧
    ¬ IsSaturated (Submodule.span ℤ {(2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0})
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))) ∧
    quotientLattice (Submodule.span ℤ {EuclideanSpace.basisFun (Fin 2) ℝ 0})
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))) =
      Submodule.span ℤ {EuclideanSpace.basisFun (Fin 2) ℝ 1} := by
  set e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he0 : e 0 ∈ Submodule.span ℤ (Set.range e) := Submodule.subset_span ⟨0, rfl⟩
  have he1 : e 1 ∈ Submodule.span ℤ (Set.range e) := Submodule.subset_span ⟨1, rfl⟩
  have h01 : ⟪e 0, e 1⟫ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have h10 : ⟪e 1, e 0⟫ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have h00 : ⟪e 0, e 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1 0, one_pow]
  have h11 : ⟪e 1, e 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1 1, one_pow]
  set K := Submodule.span ℝ ((Submodule.span ℤ {e 0} : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)))
  set π : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := Kᗮ.starProjection
  have hK : K = Submodule.span ℝ {e 0} := Submodule.span_span_of_tower ℤ ℝ {e 0}
  have hproj1 : π (e 1) = e 1 := Submodule.starProjection_eq_self_iff.2 <| by
    rw [hK, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [real_inner_smul_left, h01, mul_zero]
  refine ⟨⟨(Submodule.span_singleton_le_iff_mem _ _).2 he0, fun x hx hsp ↦ ?_⟩, fun hsat ↦ ?_,
    le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨e 1, he1, hproj1⟩)⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
    rw [Submodule.span_span_of_tower ℤ ℝ] at hsp
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hsp
    have hinner := congrArg (⟪e 1, ·⟫) hr
    rw [Fin.sum_univ_two, real_inner_smul_right, h10, mul_zero, inner_add_right,
      ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
      real_inner_smul_right, h10, h11, mul_zero, mul_one, zero_add] at hinner
    have hc1 : c 1 = 0 := Int.cast_eq_zero.1 hinner.symm
    rw [Fin.sum_univ_two, hc1, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (e 0))
  · have hmem : e 0 ∈ Submodule.span ℤ {(2 : ℝ) • e 0} :=
      hsat.2 (e 0) he0 ((Submodule.span_span_of_tower ℤ ℝ {(2 : ℝ) • e 0}).symm ▸
        Submodule.mem_span_singleton.2 ⟨(2 : ℝ)⁻¹, by
          rw [smul_smul]
          norm_num⟩)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hmem
    have hinner := congrArg (⟪e 0, ·⟫) hk
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, real_inner_smul_right, h00,
      mul_one] at hinner
    have : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
    omega
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
    change π (∑ i, c i • e i) ∈ Submodule.span ℤ {e 1}
    have hproj0 : π (e 0) = 0 := (Submodule.starProjection_apply_eq_zero_iff Kᗮ).2
      (K.le_orthogonal_orthogonal (Submodule.subset_span (Submodule.mem_span_singleton_self (e 0))))
    rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, hproj0, hproj1, smul_zero, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (e 1))

end Witnesses

end ZLattice
