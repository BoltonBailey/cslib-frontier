/-
Copyright (c) 2026 Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.MeasureTheory.Group.FundamentalDomain

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic -- shake: keep
import Mathlib.Topology.Covering.Quotient

/-!
# Measurable Fundamental Domains for Cocompact Quotients and `L¹` Periodization Unfolding

Provides measurable, relatively compact `MeasureTheory.IsFundamentalDomain` /
`MeasureTheory.IsAddFundamentalDomain` witnesses for discrete cocompact subgroups of topological
groups equipped with an `OpensMeasurableSpace` structure (`MeasurableSpace`,
`OpensMeasurableSpace`; local compactness is derived internally from discreteness and
cocompactness), ambient-to-domain `L¹` norm-mass transfer lemmas, and finite measure plus `L¹` Haar
periodization unfolding theorems for countable discrete cocompact subgroups.

Adapted and unified from `AxiomMath/DedekindZetaZeroFree`
(`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0,
`DedekindZetaZeroFree.Geometry.DiscreteCocompactQuotientSlices` and
`DedekindZetaZeroFree.MeasureTheory.{BorelCocompactTransversals,IntegratedNormMassTransfer}`),
generalized to arbitrary topological groups (without commutativity, separation, or an external
`WeaklyLocallyCompactSpace` hypothesis) via right-translation actions, direct quotient subcovers,
and `OpensMeasurableSpace`, with `IsFundamentalDomain` / `IsAddFundamentalDomain` integration,
general normed-group ambient-to-domain `L¹` mass transfer, and finite-covolume `L¹` periodization
unfolding.

## Main results

* `Cslib.ForMathlib.MeasureTheory.exists_measurable_isCompact_closure_isFundamentalDomain`,
  `Cslib.ForMathlib.MeasureTheory.exists_measurable_isCompact_closure_isAddFundamentalDomain`:
  existence of a measurable, relatively compact fundamental domain for any discrete cocompact
  subgroup of a topological group with `OpensMeasurableSpace` and any measure on it.
* `Cslib.ForMathlib.MeasureTheory.summable_setIntegral_norm_prod_of_isFundamentalDomain`,
  `Cslib.ForMathlib.MeasureTheory.summable_setIntegral_norm_prod_of_isAddFundamentalDomain`:
  ambient-to-domain `L¹` norm-mass transfer from an ambient `L¹`-summable family `g : O → X → E`
  over `X` to restricted integrals of `(o, γ) ↦ g o (γ • ·)` (or `γ +ᵥ ·`) over a fundamental
  domain `D`, indexed by `O × Γ`.
* `Cslib.ForMathlib.MeasureTheory.exists_isFundamentalDomain_finiteMeasure_and_periodization`,
  `Cslib.ForMathlib.MeasureTheory.exists_isAddFundamentalDomain_finiteMeasure_and_periodization`:
  for a countable discrete cocompact subgroup and an invariant measure finite on compact sets
  under `OpensMeasurableSpace` and `MeasurableConstSMul` / `MeasurableConstVAdd`, existence of a
  measurable, relatively compact fundamental domain of finite measure over which any `L¹`
  function's orbit series has a.e. summable norms, converges a.e., is integrable, has summable
  restricted `L¹` norms, and integrates to the ambient integral.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Cslib.ForMathlib.MeasureTheory

section BorelFundamentalDomain

open scoped Pointwise in
@[to_additive locallyCompactSpace_of_discrete_addCocompact]
private theorem locallyCompactSpace_of_discrete_cocompact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] :
    LocallyCompactSpace G := by
  have hdisc : IsDiscrete (Γ : Set G) := isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨U₀, hU₀, hU₀_inter⟩ := nhds_inter_eq_singleton_of_mem_discrete hdisc Γ.one_mem
  obtain ⟨e, h1e, heq⟩ :=
    IsQuotientCoveringMap.isLocalHomeomorph _ _ (Γ.isQuotientCoveringMap hdisc) 1
  obtain ⟨V, hV, -, -, hVV⟩ :=
    exists_closed_nhds_one_inv_eq_mul_subset (Filter.inter_mem hU₀ (e.open_source.mem_nhds h1e))
  obtain ⟨W, hW, hWclosed, hWinv, hWW⟩ := exists_closed_nhds_one_inv_eq_mul_subset hV
  have hW_sub : W ⊆ e.source := fun w hw =>
    (mul_one w ▸ hVV (mul_mem_mul (mul_one w ▸ hWW (mul_mem_mul hw (mem_of_mem_nhds hW)))
      (mem_of_mem_nhds hV))).2
  have hWΓ_closed : IsClosed (W * (Γ : Set G)) :=
    isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun x hx => by
      have hNx : IsOpen (interior W * {x}) := isOpen_interior.mul_right
      have hxN : x ∈ interior W * {x} := ⟨1, mem_interior_iff_mem_nhds.mpr hW, x, rfl, one_mul x⟩
      by_cases hne : ((interior W * {x}) ∩ (W * (Γ : Set G))).Nonempty
      · obtain ⟨y₀, ⟨u₀, hu₀, _, hx₀, hy₀⟩, w₀, hw₀, γ₀, hγ₀, hy₀'⟩ := hne
        rw [mem_singleton_iff.mp hx₀] at hy₀
        refine Filter.mem_of_superset
          ((hNx.sdiff (hWclosed.preimage (continuous_mul_const γ₀⁻¹))).mem_nhds
            ⟨hxN, fun hxW => hx ⟨x * γ₀⁻¹, hxW, γ₀, hγ₀, inv_mul_cancel_right x γ₀⟩⟩)
          fun y ⟨⟨u, hu, _, hxu, hyu⟩, hyW⟩ ⟨w, hw, γ, hγ, hyw⟩ => ?_
        rw [mem_singleton_iff.mp hxu] at hyu
        have hy₀_eq : u₀ * x = w₀ * γ₀ := hy₀.trans hy₀'.symm
        have hy_eq : u * x = w * γ := hyu.trans hyw.symm
        have hprod : (w₀⁻¹ * u₀) * (u⁻¹ * w) * γ = γ₀ := by
          rw [mul_assoc (w₀⁻¹ * u₀), mul_assoc u⁻¹, ← hy_eq, inv_mul_cancel_left,
            mul_assoc, hy₀_eq, inv_mul_cancel_left]
        have h1 : (w₀⁻¹ * u₀) * (u⁻¹ * w) = 1 := mem_singleton_iff.mp <| hU₀_inter ▸
          ⟨(hVV (mul_mem_mul (hWW (mul_mem_mul (hWinv ▸ inv_mem_inv.mpr hw₀) (interior_subset hu₀)))
            (hWW (mul_mem_mul (hWinv ▸ inv_mem_inv.mpr (interior_subset hu)) hw)))).1,
            eq_mul_inv_of_mul_eq hprod ▸ Γ.mul_mem hγ₀ (Γ.inv_mem hγ)⟩
        rw [h1, one_mul] at hprod
        exact hyW <| Set.mem_preimage.mpr (by rwa [show y = w * γ from hyw.symm, hprod,
          mul_inv_cancel_right])
      · exact Filter.mem_of_superset (hNx.mem_nhds hxN) fun y hyN hyΓ => hne ⟨y, hyN, hyΓ⟩
  have hW_img : IsCompact ((QuotientGroup.mk : G → G ⧸ Γ) '' W) :=
    IsClosed.isCompact <| (QuotientGroup.isQuotientMap_mk Γ).isClosed_preimage.mp
      (QuotientGroup.preimage_image_mk_eq_mul Γ W ▸ hWΓ_closed)
  have hW_comp : IsCompact W := by
    rw [← e.symm_image_image_of_subset_source hW_sub]
    exact (heq ▸ hW_img).image_of_continuousOn
      (e.continuousOn_symm.mono (e.mapsTo.mono_left hW_sub).image_subset)
  exact hW_comp.locallyCompactSpace_of_mem_nhds_of_group hW

@[to_additive exists_finite_isCompact_closure_addQuotient_slices]
private theorem exists_finite_isCompact_closure_quotient_slices
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] :
    ∃ (n : ℕ) (V : Fin n → Set G),
      (∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧
        Set.InjOn (QuotientGroup.mk : G → G ⧸ Γ) (V i)) ∧
      (⋃ i : Fin n, (QuotientGroup.mk : G → G ⧸ Γ) '' V i) = Set.univ := by
  classical
  have : LocallyCompactSpace G := locallyCompactSpace_of_discrete_cocompact Γ
  have hlocal := (Γ.isQuotientCoveringMap
    (isDiscrete_iff_discreteTopology.mpr inferInstance)).isLocalHomeomorph.isLocallyInjective
  have hslices : ∀ g : G, ∃ U : Set G, IsOpen U ∧ g ∈ U ∧
      IsCompact (closure U) ∧ Set.InjOn (QuotientGroup.mk : G → G ⧸ Γ) U := by
    intro g
    obtain ⟨U, hU, hgU, hinj⟩ := hlocal g
    obtain ⟨T, hT, hgT, hcT⟩ := exists_isOpen_mem_isCompact_closure g
    exact ⟨U ∩ T, hU.inter hT, ⟨hgU, hgT⟩,
      hcT.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_right),
      hinj.mono Set.inter_subset_left⟩
  choose U hopen hmem hcompact hinj using hslices
  have hcover : (Set.univ : Set (G ⧸ Γ)) ⊆
      ⋃ g : G, (QuotientGroup.mk : G → G ⧸ Γ) '' U g := fun x _ => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact Set.mem_iUnion.mpr ⟨g, g, hmem g, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G => (QuotientGroup.mk : G → G ⧸ Γ) '' U g)
    (fun g => QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ (hopen g)) hcover
  let e := s.equivFin
  refine ⟨s.card, fun i => U (e.symm i), fun i => ⟨hopen _, hcompact _, hinj _⟩,
    Set.Subset.antisymm (Set.subset_univ _) fun x _ => ?_⟩
  obtain ⟨g, hgs, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨e ⟨g, hgs⟩, by simpa using hx⟩

@[to_additive exists_measurable_isCompact_closure_addTransversal]
private theorem exists_measurable_isCompact_closure_transversal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] :
    ∃ D : Set G, MeasurableSet D ∧ IsCompact (closure D) ∧
      ∀ y : G, ∃! γ : Γ.op, γ • y ∈ D := by
  classical
  obtain ⟨n, V, hV, hcover⟩ := exists_finite_isCompact_closure_quotient_slices Γ
  set Rem : Fin n → Set G :=
    fun i => ⋃ (j : Fin n) (_ : j < i) (γ : Γ.op), {x : G | γ • x ∈ V j}
  set D : Set G := ⋃ i : Fin n, V i \ Rem i
  have hRem_open : ∀ i : Fin n, IsOpen (Rem i) := fun i =>
    isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_iUnion fun γ =>
      (hV j).1.preimage (continuous_const_smul γ)
  have hmk_smul : ∀ (γ : Γ.op) (x : G),
      (QuotientGroup.mk (γ • x) : G ⧸ Γ) = QuotientGroup.mk x := fun γ x =>
    QuotientGroup.mk_mul_of_mem x (Subgroup.mem_op.mp γ.property)
  refine ⟨D, MeasurableSet.iUnion fun i => (hV i).1.measurableSet.diff (hRem_open i).measurableSet,
    (isCompact_iUnion fun i => (hV i).2.1).of_isClosed_subset isClosed_closure
      (closure_minimal (iUnion_mono fun i => sdiff_subset.trans subset_closure)
        (isClosed_iUnion_of_finite fun _ => isClosed_closure)), fun y => ?_⟩
  have hex : ∃ i : Fin n, (QuotientGroup.mk y : G ⧸ Γ) ∈ QuotientGroup.mk '' V i :=
    mem_iUnion.mp (hcover ▸ mem_univ _)
  let i₀ := Fin.find (fun i : Fin n => (QuotientGroup.mk y : G ⧸ Γ) ∈ QuotientGroup.mk '' V i) hex
  have hi₀min : ∀ j < i₀, (QuotientGroup.mk y : G ⧸ Γ) ∉ QuotientGroup.mk '' V j :=
    fun j hj => Fin.find_min hex hj
  obtain ⟨v, hv, hqv⟩ := Fin.find_spec hex
  let γ₀ : Γ.op := ⟨MulOpposite.op (y⁻¹ * v), Subgroup.mem_op.mpr (QuotientGroup.eq.mp hqv.symm)⟩
  have hγ₀y : γ₀ • y = v := mul_inv_cancel_left y v
  refine ⟨γ₀, mem_iUnion.mpr ⟨i₀, hγ₀y ▸ hv, ?_⟩, fun γ' hγ' => ?_⟩
  · simp only [Rem, mem_iUnion, mem_ofPred_eq, not_exists]
    intro j hj γ hγ
    exact hi₀min j hj ⟨γ • (γ₀ • y), hγ, (hmk_smul γ _).trans (hmk_smul γ₀ y)⟩
  · obtain ⟨i', hi'V, hi'not⟩ := mem_iUnion.mp hγ'
    have hii : i' = i₀ := by
      rcases lt_trichotomy i' i₀ with hlt | rfl | hlt
      · exact (hi₀min i' hlt ⟨γ' • y, hi'V, hmk_smul γ' y⟩).elim
      · rfl
      · exfalso
        refine hi'not (mem_iUnion.mpr ⟨i₀, mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr
          ⟨γ₀ * γ'⁻¹, ?_⟩⟩⟩)
        change (γ₀ * γ'⁻¹) • (γ' • y) ∈ V i₀
        rwa [mul_smul, inv_smul_smul, hγ₀y]
    have hEq : γ' • y = v :=
      (hV i₀).2.2 (hii ▸ hi'V) hv ((hmk_smul γ' y).trans hqv.symm)
    exact Subtype.ext (MulOpposite.unop_injective (mul_left_cancel (hEq.trans hγ₀y.symm)))

/-- Every discrete cocompact subgroup `Γ` of a topological group `G` equipped with an
`OpensMeasurableSpace` structure (`MeasurableSpace G`, `OpensMeasurableSpace G`) admits a
measurable, relatively compact fundamental domain for the right-translation action of `Γ.op`,
with respect to any measure `μ` on `G`. -/
@[to_additive exists_measurable_isCompact_closure_isAddFundamentalDomain
/-- Every discrete cocompact additive subgroup `Γ` of an additive topological group `G` equipped
with an `OpensMeasurableSpace` structure (`MeasurableSpace G`, `OpensMeasurableSpace G`) admits a
measurable, relatively compact additive fundamental domain for the right-translation action of
`Γ.op`, with respect to any measure `μ` on `G`. -/]
theorem exists_measurable_isCompact_closure_isFundamentalDomain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] (μ : Measure G) :
    ∃ D : Set G, MeasurableSet D ∧ IsCompact (closure D) ∧
      IsFundamentalDomain Γ.op D μ := by
  obtain ⟨D, hDmeas, hDcomp, huniq⟩ := exists_measurable_isCompact_closure_transversal Γ
  exact ⟨D, hDmeas, hDcomp, IsFundamentalDomain.mk' hDmeas.nullMeasurableSet huniq⟩

end BorelFundamentalDomain

section AmbientToDomainTransfer

private theorem norm_mass_transfer
    {T₁ T₂ I O E F : Type*} [MeasurableSpace T₁] [MeasurableSpace T₂]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ₁ : Measure T₁) (μ₂ : Measure T₂) (f : I → T₁ → E) (g : O → T₂ → F)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ₁)
    (hg : ∀ o, Integrable (g o) μ₂)
    (hs : Summable (fun o => ∫ t, ‖g o t‖ ∂μ₂))
    (he : (∑' i, ∫⁻ t, ‖f i t‖ₑ ∂μ₁) = ∑' o, ∫⁻ t, ‖g o t‖ₑ ∂μ₂) :
    (∀ i, Integrable (f i) μ₁) ∧
      Summable (fun i => ∫ t, ‖f i t‖ ∂μ₁) ∧
      (∑' i, ∫ t, ‖f i t‖ ∂μ₁) = ∑' o, ∫ t, ‖g o t‖ ∂μ₂ := by
  have hg_nonneg : ∀ o, 0 ≤ ∫ t, ‖g o t‖ ∂μ₂ := fun o => integral_nonneg fun _ => norm_nonneg _
  have hRHS : (∑' o, ∫⁻ t, ‖g o t‖ₑ ∂μ₂) = ENNReal.ofReal (∑' o, ∫ t, ‖g o t‖ ∂μ₂) := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg _)]
    exact (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hs).symm
  have hLHS_ne : (∑' i, ∫⁻ t, ‖f i t‖ₑ ∂μ₁) ≠ ⊤ := by
    rw [he, hRHS]
    exact ENNReal.ofReal_ne_top
  have hfi : ∀ i, Integrable (f i) μ₁ := fun i =>
    ⟨hf i, (le_tsum (fun j => ∫⁻ t, ‖f j t‖ₑ ∂μ₁) i).trans_lt hLHS_ne.lt_top⟩
  have hf_nonneg : ∀ i, 0 ≤ ∫ t, ‖f i t‖ ∂μ₁ := fun i => integral_nonneg fun _ => norm_nonneg _
  have hA : (∑' i, ENNReal.ofReal (∫ t, ‖f i t‖ ∂μ₁)) =
      ENNReal.ofReal (∑' o, ∫ t, ‖g o t‖ ∂μ₂) := by
    simp_rw [ofReal_integral_norm_eq_lintegral_eNorm (hfi _)]
    exact he.trans hRHS
  let v : I → ℝ≥0 := fun i => (∫ t, ‖f i t‖ ∂μ₁).toNNReal
  have hv : Summable v := ENNReal.tsum_coe_ne_top_iff_summable.1 <| by
    change (∑' i, ENNReal.ofReal (∫ t, ‖f i t‖ ∂μ₁)) ≠ ∞
    rw [hA]
    exact ENNReal.ofReal_ne_top
  have ha : Summable (fun i => ∫ t, ‖f i t‖ ∂μ₁) :=
    (NNReal.summable_coe.2 hv).congr fun i => Real.coe_toNNReal _ (hf_nonneg i)
  refine ⟨hfi, ha, (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nonneg)
    (tsum_nonneg hg_nonneg)).1 ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg hf_nonneg ha, hA]

/-- Ambient-to-domain `L¹` norm-mass transfer: given an `L¹`-summable family `g : O → X → E`
integrated over the ambient space `(X, μ)`, unfolds onto a fundamental domain `D`
(`IsFundamentalDomain Γ D μ`), yielding `IntegrableOn` for `(o, γ) ↦ g o (γ • ·)` on `D`, joint
`L¹` norm summability over `O × Γ`, and equality between the summed restricted `L¹` integrals over
`D` indexed by `O × Γ` and the ambient sum `∑' o, ∫ t, ‖g o t‖ ∂μ`. -/
@[to_additive summable_setIntegral_norm_prod_of_isAddFundamentalDomain
/-- Ambient-to-domain `L¹` norm-mass transfer: given an `L¹`-summable family `g : O → X → E`
integrated over the ambient space `(X, μ)`, unfolds onto an additive fundamental domain `D`
(`IsAddFundamentalDomain Γ D μ`), yielding `IntegrableOn` for `(o, γ) ↦ g o (γ +ᵥ ·)` on `D`,
joint `L¹` norm summability over `O × Γ`, and equality between the summed restricted `L¹` integrals
over `D` indexed by `O × Γ` and the ambient sum `∑' o, ∫ t, ‖g o t‖ ∂μ`. -/]
theorem summable_setIntegral_norm_prod_of_isFundamentalDomain
    {Γ X O E : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]
    [NormedAddCommGroup E] [Countable Γ] [MeasurableConstSMul Γ X]
    {μ : Measure X} [SMulInvariantMeasure Γ X μ] {D : Set X}
    (hD : IsFundamentalDomain Γ D μ) (g : O → X → E)
    (hg : ∀ o, Integrable (g o) μ)
    (hs : Summable (fun o => ∫ t, ‖g o t‖ ∂μ)) :
    (∀ p : O × Γ, IntegrableOn (fun t => g p.1 (p.2 • t)) D μ) ∧
      Summable (fun p : O × Γ => ∫ t in D, ‖g p.1 (p.2 • t)‖ ∂μ) ∧
      (∑' p : O × Γ, ∫ t in D, ‖g p.1 (p.2 • t)‖ ∂μ) = ∑' o, ∫ t, ‖g o t‖ ∂μ := by
  refine norm_mass_transfer (μ.restrict D) μ (fun p : O × Γ => fun t => g p.1 (p.2 • t)) g
    (fun p => ((hg p.1).1.comp_quasiMeasurePreserving
      (measurePreserving_smul p.2 μ).quasiMeasurePreserving).restrict)
    hg hs ?_
  rw [tsum_prod']
  exact tsum_congr fun o => (hD.lintegral_eq_tsum'' (fun t => ‖g o t‖ₑ)).symm

end AmbientToDomainTransfer

section Periodization

/-- Classical finite-covolume fundamental domain and `L¹` Haar periodization unfolding:
for a countable discrete cocompact subgroup `Γ` of a topological group `G` equipped with
`OpensMeasurableSpace G` and `MeasurableConstSMul Γ.op G`, any measure `μ` finite on compact sets
(`IsFiniteMeasureOnCompacts μ`) and invariant under right translations by `Γ.op`
(`SMulInvariantMeasure Γ.op G μ`), and any `μ`-integrable function `f : G → E` into a real Banach
space, there exists a measurable, relatively compact fundamental domain `D` of finite measure
`μ D < ⊤` over which each translate `x ↦ f (γ • x)` is integrable on `D` with summable `L¹` norms,
the orbit norms are summable `μ.restrict D`-a.e. (`Summable (fun γ : Γ.op => ‖f (γ • x)‖)`), the
orbit sum `∑' γ : Γ.op, f (γ • x)` is integrable on `D`, and
`∫ x in D, ∑' γ : Γ.op, f (γ • x) ∂μ = ∫ x, f x ∂μ`. -/
@[to_additive exists_isAddFundamentalDomain_finiteMeasure_and_periodization
/-- Classical finite-covolume fundamental domain and `L¹` Haar periodization unfolding:
for a countable discrete cocompact additive subgroup `Γ` of an additive topological group `G`
equipped with `OpensMeasurableSpace G` and `MeasurableConstVAdd Γ.op G`, any measure `μ` finite on
compact sets (`IsFiniteMeasureOnCompacts μ`) and invariant under right translations by `Γ.op`
(`VAddInvariantMeasure Γ.op G μ`), and any `μ`-integrable function `f : G → E` into a real Banach
space, there exists a measurable, relatively compact additive fundamental domain `D` of finite
measure `μ D < ⊤` over which each translate `x ↦ f (γ +ᵥ x)` is integrable on `D` with summable
`L¹` norms, the orbit norms are summable `μ.restrict D`-a.e.
(`Summable (fun γ : Γ.op => ‖f (γ +ᵥ x)‖)`), the orbit sum `∑' γ : Γ.op, f (γ +ᵥ x)` is
integrable on `D`, and `∫ x in D, ∑' γ : Γ.op, f (γ +ᵥ x) ∂μ = ∫ x, f x ∂μ`. -/]
theorem exists_isFundamentalDomain_finiteMeasure_and_periodization
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] [Countable Γ]
    [MeasurableConstSMul Γ.op G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SMulInvariantMeasure Γ.op G μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : G → E) (hf : Integrable f μ) :
    ∃ D : Set G, MeasurableSet D ∧ IsCompact (closure D) ∧ μ D < ⊤ ∧
      IsFundamentalDomain Γ.op D μ ∧
      (∀ γ : Γ.op, IntegrableOn (fun x => f (γ • x)) D μ) ∧
      Summable (fun γ : Γ.op => ∫ x in D, ‖f (γ • x)‖ ∂μ) ∧
      (∀ᵐ x ∂(μ.restrict D), Summable (fun γ : Γ.op => ‖f (γ • x)‖)) ∧
      IntegrableOn (fun x => ∑' γ : Γ.op, f (γ • x)) D μ ∧
      (∫ x in D, ∑' γ : Γ.op, f (γ • x) ∂μ) = ∫ x, f x ∂μ := by
  obtain ⟨D, hDmeas, hDcomp, hD⟩ := exists_measurable_isCompact_closure_isFundamentalDomain Γ μ
  have hDfin : μ D < ⊤ := (measure_mono subset_closure).trans_lt hDcomp.measure_lt_top
  obtain ⟨hIntProd, hSumProd, _⟩ := summable_setIntegral_norm_prod_of_isFundamentalDomain hD
    (fun _ : Unit => f) (fun _ => hf) Summable.of_finite
  have hInt : ∀ γ : Γ.op, IntegrableOn (fun x => f (γ • x)) D μ := fun γ => hIntProd ((), γ)
  have hSumNorm : Summable (fun γ : Γ.op => ∫ x in D, ‖f (γ • x)‖ ∂μ) :=
    hSumProd.comp_injective (i := fun γ => ((), γ)) fun _ _ h => congrArg Prod.snd h
  have hle : ∫⁻ x in D, ∑' γ : Γ.op, ‖f (γ • x)‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum fun γ => (hInt γ).1.eNorm, ← hD.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)]
    exact hf.2
  have hnorm_ae : ∀ᵐ x ∂(μ.restrict D), Summable (fun γ : Γ.op => ‖f (γ • x)‖) :=
    (ae_lt_top' (AEMeasurable.tsum fun γ => (hInt γ).1.eNorm) hle.ne).mono fun _ hx =>
      tsum_eNorm_ne_top_iff_summable_norm.1 hx.ne
  have hSum_ae : ∀ᵐ x ∂(μ.restrict D),
      Filter.Tendsto (fun s : Finset Γ.op => ∑ γ ∈ s, f (γ • x)) Filter.atTop
        (nhds (∑' γ : Γ.op, f (γ • x))) :=
    hnorm_ae.mono fun _ hx => hx.of_norm.hasSum
  have hMeas : AEStronglyMeasurable (fun x => ∑' γ : Γ.op, f (γ • x)) (μ.restrict D) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun s => Finset.aestronglyMeasurable_fun_sum s fun γ _ => (hInt γ).1) hSum_ae
  have hFin : HasFiniteIntegral (fun x => ∑' γ : Γ.op, f (γ • x)) (μ.restrict D) :=
    (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm).trans_lt hle
  refine ⟨D, hDmeas, hDcomp, hDfin, hD, hInt, hSumNorm, hnorm_ae, ⟨hMeas, hFin⟩, ?_⟩
  exact (integral_tsum_of_summable_integral_norm hInt hSumNorm).symm.trans
    (hD.integral_eq_tsum'' f hf).symm

end Periodization

section Examples

-- Discrete cocompact additive subgroup `ℤ ∙ 1` of `ℝ` (`AddCircle 1 = ℝ ⧸ ℤ ∙ 1`):
-- finite-measure measurable fundamental domain and `L¹` periodization unfolding witness.
private example :
    ∃ D : Set ℝ, MeasurableSet D ∧ IsCompact (closure D) ∧ volume D < ⊤ ∧
      IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)).op D volume ∧
      (∫ x in D, ∑' γ : (AddSubgroup.zmultiples (1 : ℝ)).op,
        Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℝ)) (γ +ᵥ x)) = 1 := by
  let g : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℝ))
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (C := (1 : ℝ)) (by simp))
  obtain ⟨D, hDmeas, hDcomp, hDfin, hD, -, -, -, -, hunfold⟩ :=
    exists_isAddFundamentalDomain_finiteMeasure_and_periodization
      (AddSubgroup.zmultiples (1 : ℝ)) (volume : Measure ℝ) g hg
  have hunit : ∫ x, g x = 1 := by
    simp [g, integral_indicator measurableSet_Ico]
  exact ⟨D, hDmeas, hDcomp, hDfin, hD, hunfold.trans hunit⟩

end Examples

end Cslib.ForMathlib.MeasureTheory
