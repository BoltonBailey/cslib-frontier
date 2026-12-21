/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Market.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
import CslibFrontier.Foundations.Analysis.Berge
import CslibFrontier.Foundations.Analysis.Kakutani
import CslibFrontier.Foundations.Topology.NonnegSumCompact
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# The Gale–Nikaido–Debreu lemma

This module defines the shared unit price simplex `priceSimplex G` and proves **intermediate Lean
variants of the Gale–Nikaido–Debreu (GND) lemma** for #8636 (historically credited to [Gale1955],
[Nikaido1956], and [Debreu1956]; primary-source theorem locators and hypothesis mappings remain open
in #8636). For a finite nonempty type of goods `G`, `priceSimplex G = {p : G → ℝ | (∀ g, 0 ≤ p g) ∧
∑ g, p g = 1}` equals the coordinate-weight range of Mathlib's `Convexity.StdSimplex ℝ G`
(`priceSimplex_eq_range_stdSimplex`).

## Main definitions

* `Cslib.GameTheory.Market.priceSimplex`: standard unit price simplex on a finite type `G`.

## Main results

* `Cslib.GameTheory.Market.isCompact_priceSimplex`: compactness (hence closedness) of
  `priceSimplex G`, derived from `Convexity.StdSimplex ℝ G`.
* `Cslib.GameTheory.Market.exists_pos_of_mem_priceSimplex`: every price vector in
  `priceSimplex G` has a strictly positive coordinate.
* `Cslib.GameTheory.Market.exists_excessDemand_le_zero_of_upperHemicontinuousOn`: set-valued Lean
  GND variant for an `UpperHemicontinuousOn` correspondence `Z` on `priceSimplex G` with nonempty,
  compact, convex values satisfying `expenditure p z ≤ 0`, proved via
  `Cslib.Berge.isClosed_graph_argmaxSet_const`,
  `Cslib.Berge.isClosed_graph_of_upperHemicontinuousOn`, and
  `Cslib.Kakutani.exists_mem_of_isClosed_graph`.
* `Cslib.GameTheory.Market.exists_excessDemand_le_zero_of_continuousOn`: single-valued Lean GND
  corollary for `ContinuousOn z (priceSimplex G)` satisfying `expenditure p (z p) ≤ 0`, obtained
  by applying the set-valued theorem to `fun p => {z p}`.

## References

* [D. Gale, *The Law of Supply and Demand*][Gale1955] (primary source mapping open in #8636)
* [H. Nikaido, *On the Classical Multilateral Exchange Problem*][Nikaido1956]
  (primary source mapping open in #8636)
* [G. Debreu, *Market Equilibrium*][Debreu1956] (primary source mapping open in #8636)
-/

public section

namespace Cslib.GameTheory.Market

open Finset Set Filter Topology
open Cslib.ForMathlib (isCompact_nonneg_sum_eq_one)

section PriceSimplex

/-- The standard unit price simplex `{p : G → ℝ | (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1}`, equal to the
coordinate-weight range of Mathlib's `Convexity.StdSimplex ℝ G`
(`priceSimplex_eq_range_stdSimplex`). -/
@[expose] def priceSimplex (G : Type*) [Fintype G] : Set (G → ℝ) :=
  {p | (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1}

/-- `priceSimplex G` coincides with the coordinate-weight image of Mathlib's
`Convexity.StdSimplex ℝ G`. -/
theorem priceSimplex_eq_range_stdSimplex (G : Type*) [Fintype G] :
    priceSimplex G = Set.range (fun t : Convexity.StdSimplex ℝ G => (t.weights : G → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext p
  simp [priceSimplex]

/-- `priceSimplex G` is compact (and hence closed via `IsCompact.isClosed`), inherited from
Mathlib's `Convexity.StdSimplex.compactSpace`. -/
theorem isCompact_priceSimplex (G : Type*) [Fintype G] : IsCompact (priceSimplex G) :=
  isCompact_nonneg_sum_eq_one

/-- Every price vector on `priceSimplex G` has at least one strictly positive coordinate. -/
theorem exists_pos_of_mem_priceSimplex {G : Type*} [Fintype G] {p : G → ℝ}
    (hp : p ∈ priceSimplex G) : ∃ g : G, 0 < p g :=
  Classical.byContradiction fun hall =>
    one_ne_zero (hp.2.symm.trans (Finset.sum_eq_zero fun g _ =>
      le_antisymm (not_lt.mp fun hpos => hall ⟨g, hpos⟩) (hp.1 g)))

private lemma nonempty_priceSimplex {G : Type*} [Fintype G] [Nonempty G] :
    (priceSimplex G).Nonempty :=
  let s : Convexity.StdSimplex ℝ G := .single (Classical.arbitrary G)
  ⟨s.weights, s.weights_nonneg, s.total_of_fintype⟩

private lemma convex_priceSimplex {G : Type*} [Fintype G] :
    Convex ℝ (priceSimplex G) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun g => add_nonneg (mul_nonneg ha (hp.1 g)) (mul_nonneg hb (hq.1 g)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one]
  exact hab

end PriceSimplex

section GaleNikaidoDebreu

private lemma isCompact_biUnion_of_upperHemicontinuousOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {F : X → Set Y}
    (hs : IsCompact s) (hF_comp : ∀ x ∈ s, IsCompact (F x))
    (hF_uhc : UpperHemicontinuousOn F s) :
    IsCompact (⋃ x ∈ s, F x) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have hmem : ∀ x : s, ∃ tₓ : Finset ι, F x.val ⊆ ⋃ i ∈ tₓ, U i := fun x =>
    (hF_comp x.val x.property).elim_finite_subcover U hU fun y hy =>
      hcov (mem_biUnion x.property hy)
  choose tₓ htₓ using hmem
  have hnbhd : ∀ x : s, ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧
      ∀ x' ∈ V ∩ s, F x' ⊆ ⋃ i ∈ tₓ x, U i := by
    intro x
    have hV_nhd : {x' | F x' ⊆ ⋃ i ∈ tₓ x, U i} ∈ 𝓝[s] x.val :=
      (upperHemicontinuousOn_iff_forall_isOpen.mp hF_uhc) x.val x.property
        (⋃ i ∈ tₓ x, U i) (isOpen_biUnion fun _ _ => hU _) (htₓ x)
    obtain ⟨V, hV_open, hxV, hV_sub⟩ := mem_nhdsWithin.mp hV_nhd
    exact ⟨V, hV_open, hxV, fun x' hx' => hV_sub hx'⟩
  choose V hV_open hxV hV_sub using hnbhd
  obtain ⟨t, ht_cov⟩ := hs.elim_finite_subcover V hV_open fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  refine ⟨t.biUnion tₓ, fun y hy => ?_⟩
  obtain ⟨x, hxs, hyFx⟩ := mem_iUnion₂.mp hy
  obtain ⟨x₀, hx₀t, hxVx₀⟩ := mem_iUnion₂.mp (ht_cov hxs)
  obtain ⟨i, hitₓ, hyUi⟩ := mem_iUnion₂.mp (hV_sub x₀ x ⟨hxVx₀, hxs⟩ hyFx)
  exact mem_biUnion (Finset.mem_biUnion.mpr ⟨x₀, hx₀t, hitₓ⟩) hyUi

/-- **Set-valued Lean Gale–Nikaido–Debreu variant** (intermediate result for #8636, historically
credited to [Gale1955], [Nikaido1956], and [Debreu1956]; primary-source theorem mapping open in
#8636): an upper hemicontinuous correspondence `Z` on `priceSimplex G` with nonempty, compact,
convex values satisfying weak Walras's law `expenditure p z ≤ 0` admits `p ∈ priceSimplex G` and
`z ∈ Z p` with `∀ g, z g ≤ 0`. -/
theorem exists_excessDemand_le_zero_of_upperHemicontinuousOn {G : Type*} [Fintype G] [Nonempty G]
    {Z : (G → ℝ) → Set (G → ℝ)}
    (hZ_ne : ∀ p ∈ priceSimplex G, (Z p).Nonempty)
    (hZ_comp : ∀ p ∈ priceSimplex G, IsCompact (Z p))
    (hZ_conv : ∀ p ∈ priceSimplex G, Convex ℝ (Z p))
    (hZ_uhc : UpperHemicontinuousOn Z (priceSimplex G))
    (hwalras : ∀ p ∈ priceSimplex G, ∀ z ∈ Z p, expenditure p z ≤ 0) :
    ∃ p ∈ priceSimplex G, ∃ z ∈ Z p, ∀ g, z g ≤ 0 := by
  classical
  obtain ⟨R, hR⟩ :=
    (isCompact_biUnion_of_upperHemicontinuousOn (isCompact_priceSimplex G) hZ_comp hZ_uhc).isBounded
      |>.subset_closedBall (0 : G → ℝ)
  let K : Set (G → ℝ) := Metric.closedBall 0 (max R 0)
  have hK_ne : K.Nonempty := Metric.nonempty_closedBall.mpr (le_max_right R 0)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (max R 0)
  have hK_conv : Convex ℝ K := convex_closedBall 0 (max R 0)
  have hZ_sub_K : ∀ p ∈ priceSimplex G, Z p ⊆ K := fun p hp =>
    (subset_biUnion_of_mem hp).trans
      (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))
  let S : Set ((G → ℝ) × (G → ℝ)) := priceSimplex G ×ˢ K
  have hS_comp : IsCompact S := (isCompact_priceSimplex G).prod hK_comp
  let u : (G → ℝ) × (G → ℝ) → (G → ℝ) → ℝ := fun pz q => expenditure q pz.2
  have hu_cont : Continuous (fun pq : ((G → ℝ) × (G → ℝ)) × (G → ℝ) => u pq.1 pq.2) :=
    continuous_expenditure.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hu_conc : ∀ pz, ConcaveOn ℝ (priceSimplex G) (u pz) := fun pz =>
    ⟨convex_priceSimplex, fun q₁ _ q₂ _ a b _ _ _ => le_of_eq <| by
      simp only [u, smul_eq_mul, expenditure_add_left, expenditure_smul_left]⟩
  let Φ : (G → ℝ) × (G → ℝ) → Set ((G → ℝ) × (G → ℝ)) := fun pz =>
    Cslib.Berge.argmaxSet (fun _ => priceSimplex G) u pz ×ˢ Z pz.1
  have hΦ_ne : ∀ pz ∈ S, (Φ pz).Nonempty := fun pz hpz =>
    (Cslib.Berge.argmaxSet_nonempty (u := u) nonempty_priceSimplex (isCompact_priceSimplex G)
      (continuous_expenditure_left pz.2).continuousOn).prod (hZ_ne pz.1 hpz.1)
  have hΦ_sub : ∀ pz ∈ S, Φ pz ⊆ S := fun pz hpz _ hmem =>
    ⟨hmem.1.1, hZ_sub_K pz.1 hpz.1 hmem.2⟩
  have hΦ_conv : ∀ pz ∈ S, Convex ℝ (Φ pz) := fun pz hpz =>
    (Cslib.Berge.convex_argmaxSet (Γ := fun _ => priceSimplex G) (u := u)
      convex_priceSimplex (hu_conc pz).quasiconcaveOn).prod (hZ_conv pz.1 hpz.1)
  have hΦ_graph :
      IsClosed {p : ((G → ℝ) × (G → ℝ)) × ((G → ℝ) × (G → ℝ)) | p.1 ∈ S ∧ p.2 ∈ Φ p.1} := by
    have hM := Cslib.Berge.isClosed_graph_argmaxSet_const hS_comp.isClosed
      (isCompact_priceSimplex G).isClosed hu_cont.continuousOn
    have hZ_graph := Cslib.Berge.isClosed_graph_of_upperHemicontinuousOn
      (isCompact_priceSimplex G).isClosed (fun p hp => (hZ_comp p hp).isClosed) hZ_uhc
    convert (hM.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
      (hZ_graph.preimage ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))) using 1
    ext ⟨pz, qv⟩
    simp only [Φ, mem_ofPred_eq, mem_inter_iff, Set.mem_preimage, mem_prod]
    exact ⟨fun ⟨hpz, hq1, hq2⟩ => ⟨⟨hpz, hq1⟩, hpz.1, hq2⟩,
      fun ⟨⟨hpz, hq1⟩, _, hq2⟩ => ⟨hpz, hq1, hq2⟩⟩
  obtain ⟨⟨p, z⟩, ⟨hp, _⟩, ⟨_, hp_max⟩, hz⟩ := Cslib.Kakutani.exists_mem_of_isClosed_graph
    (nonempty_priceSimplex.prod hK_ne) hS_comp (convex_priceSimplex.prod hK_conv)
    hΦ_ne hΦ_sub hΦ_conv hΦ_graph
  refine ⟨p, hp, z, hz, fun g => ?_⟩
  have hle : z g ≤ expenditure p z := by
    simpa [u, expenditure_eq_sum, Pi.single_apply] using
      hp_max (Pi.single g (1 : ℝ)) ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩
  exact hle.trans (hwalras p hp z hz)

/-- **Single-valued Lean Gale–Nikaido–Debreu variant** (intermediate result for #8636,
historically credited to [Gale1955], [Nikaido1956], and [Debreu1956]; primary-source theorem
mapping open in #8636): any excess demand function continuous on `priceSimplex G` satisfying weak
Walras's law `expenditure p (z p) ≤ 0` admits a price `p ∈ priceSimplex G` with `∀ g, z p g ≤ 0`.
-/
theorem exists_excessDemand_le_zero_of_continuousOn {G : Type*} [Fintype G] [Nonempty G]
    {z : (G → ℝ) → (G → ℝ)} (hz_cont : ContinuousOn z (priceSimplex G))
    (hwalras : ∀ p ∈ priceSimplex G, expenditure p (z p) ≤ 0) :
    ∃ p ∈ priceSimplex G, ∀ g, z p g ≤ 0 := by
  obtain ⟨p, hp, _, hz_mem, hle⟩ := exists_excessDemand_le_zero_of_upperHemicontinuousOn
    (Z := fun p => {z p}) (fun _ _ => singleton_nonempty _) (fun _ _ => isCompact_singleton)
    (fun _ _ => convex_singleton _) hz_cont.upperHemicontinuousOn
    fun p hp _ hz => (mem_singleton_iff.mp hz).symm ▸ hwalras p hp
  exact ⟨p, hp, (mem_singleton_iff.mp hz_mem).symm ▸ hle⟩

end GaleNikaidoDebreu

end Cslib.GameTheory.Market
