/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Graphic (Cycle) Matroid of a Finite Simple Graph

Constructs the cycle (graphic) matroid `Cslib.ForMathlib.SimpleGraph.cycleMatroid` of a simple graph
`G` on a finite vertex type `V`, with ground set `G.edgeSet` and independent sets the edge subsets
`I ⊆ G.edgeSet` for which `SimpleGraph.fromEdgeSet I` is acyclic.

For a multigraph given by an endpoint map `ends : E → Sym2 V` (possibly with parallel edges and
self-loops), pull back the complete graph's cycle matroid via
`(Cslib.ForMathlib.SimpleGraph.cycleMatroid (⊤ : SimpleGraph V)).comapOn Set.univ ends` so that the
ground set is `Set.univ` and self-loops remain in the ground set as matroid loops.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.cycleMatroid`: the cycle (graphic) matroid of a finite simple
  graph `G`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.cycleMatroid_isBase_iff`: for a connected finite simple graph `G`,
  the bases of `Cslib.ForMathlib.SimpleGraph.cycleMatroid G` are the edge sets of spanning trees of
  `G`.
* `Cslib.ForMathlib.SimpleGraph.cycleMatroid_eRk`: the rank of any `F : Set (Sym2 V)` in
  `Cslib.ForMathlib.SimpleGraph.cycleMatroid G` equals
  `Nat.card V - Nat.card (fromEdgeSet F ⊓ G).ConnectedComponent`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace SimpleGraph

/-- If `I ⊆ G.edgeSet`, then `SimpleGraph.fromEdgeSet I` is a subgraph of `G`. -/
theorem fromEdgeSet_le_of_subset {V : Type*} {G : SimpleGraph V} {I : Set (Sym2 V)}
    (hI : I ⊆ G.edgeSet) : fromEdgeSet I ≤ G :=
  G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hI)

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

/-- If `I ⊆ G.edgeSet`, then `I` contains no diagonal elements, so
`(SimpleGraph.fromEdgeSet I).edgeSet = I`. -/
theorem edgeSet_fromEdgeSet_of_subset {V : Type*} {G : SimpleGraph V} {I : Set (Sym2 V)}
    (hI : I ⊆ G.edgeSet) : (fromEdgeSet I).edgeSet = I := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  exact fun e heI heD => G.not_isDiag_of_mem_edgeSet (hI heI) heD

variable {V : Type*} [Finite V]

open Classical in
private theorem cycleMatroid_indep_aug (G : SimpleGraph V) (I J : Finset (Sym2 V))
    (hI : (I : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (I : Set (Sym2 V))).IsAcyclic)
    (hJ : (J : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hlt : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧
      ((insert e I : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (fromEdgeSet ((insert e I : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
  let GI := fromEdgeSet (I : Set (Sym2 V))
  let GJ := fromEdgeSet (J : Set (Sym2 V))
  have hcI : I.card + Nat.card GI.ConnectedComponent = Nat.card V := by
    have h := hI.2.ncard_edgeSet_add_card_connectedComponent
    rwa [edgeSet_fromEdgeSet_of_subset hI.1, Set.ncard_coe_finset] at h
  have hcJ : J.card + Nat.card GJ.ConnectedComponent = Nat.card V := by
    have h := hJ.2.ncard_edgeSet_add_card_connectedComponent
    rwa [edgeSet_fromEdgeSet_of_subset hJ.1, Set.ncard_coe_finset] at h
  have hex : ∃ e ∈ J, ∃ u v : V, e = s(u, v) ∧ ¬ GI.Reachable u v := by
    by_contra hnone
    push Not at hnone
    have hreach_imp : ∀ x y : V, GJ.Reachable x y → GI.Reachable x y := by
      intro x y ⟨p⟩
      induction p with
      | nil => exact Reachable.rfl
      | @cons a b _ hadj _ ih =>
        rw [fromEdgeSet_adj] at hadj
        exact (hnone s(a, b) hadj.1 a b rfl).trans ih
    let φ : GJ.ConnectedComponent → GI.ConnectedComponent :=
      Quot.lift GI.connectedComponentMk fun x y hxy =>
        ConnectedComponent.eq.mpr (hreach_imp x y hxy)
    have hsurj : Function.Surjective φ := fun c =>
      c.exists_rep.elim fun x hx => ⟨GJ.connectedComponentMk x, hx⟩
    have : Finite GJ.ConnectedComponent :=
      Finite.of_surjective GJ.connectedComponentMk fun c => c.exists_rep
    have hle := Nat.card_le_card_of_surjective φ hsurj
    omega
  obtain ⟨e, heJ, u, v, rfl, hnotreach⟩ := hex
  have huv : u ≠ v := fun h => hnotreach (h ▸ Reachable.rfl)
  have heI : s(u, v) ∉ I := fun hmem => by
    have hadj : GI.Adj u v := by
      rw [fromEdgeSet_adj]
      exact ⟨hmem, huv⟩
    exact hnotreach hadj.reachable
  refine ⟨s(u, v), heJ, heI, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset (hJ.1 heJ) hI.1
  · have hsup : fromEdgeSet ((insert s(u, v) I : Finset (Sym2 V)) : Set (Sym2 V)) =
        GI ⊔ edge u v := by
      rw [Finset.coe_insert, Set.insert_eq, fromEdgeSet_union, sup_comm]
      rfl
    exact hsup ▸ hI.2.sup_edge_of_not_reachable hnotreach

/-- The cycle (graphic) matroid of a finite simple graph `G` on ground set `G.edgeSet`:
an edge set `I : Set (Sym2 V)` is independent iff `I ⊆ G.edgeSet` and
`SimpleGraph.fromEdgeSet I` is acyclic. -/
noncomputable def cycleMatroid (G : SimpleGraph V) : Matroid (Sym2 V) :=
  letI := Classical.decEq V
  (IndepMatroid.ofFinset G.edgeSet
    (fun I : Finset (Sym2 V) =>
      (I : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (I : Set (Sym2 V))).IsAcyclic)
    ⟨by simp, by simp⟩
    (fun _ _ hJ hsub =>
      ⟨(Finset.coe_subset.mpr hsub).trans hJ.1,
        hJ.2.anti (fromEdgeSet_mono (Finset.coe_subset.mpr hsub))⟩)
    (cycleMatroid_indep_aug G)
    (fun _ hI => hI.1)).matroid

/-- The ground set of `cycleMatroid G` is `G.edgeSet`. -/
@[simp] theorem cycleMatroid_ground (G : SimpleGraph V) :
    (cycleMatroid G).E = G.edgeSet := by
  classical
  dsimp only [cycleMatroid]
  rw [IndepMatroid.matroid_E, IndepMatroid.ofFinset_E]

/-- An edge set `I` is independent in `cycleMatroid G` iff `I ⊆ G.edgeSet` and
`SimpleGraph.fromEdgeSet I` is acyclic. -/
@[simp] theorem cycleMatroid_indep_iff (G : SimpleGraph V) {I : Set (Sym2 V)} :
    (cycleMatroid G).Indep I ↔ I ⊆ G.edgeSet ∧ (fromEdgeSet I).IsAcyclic := by
  classical
  dsimp only [cycleMatroid]
  rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep']
  constructor
  · intro h
    have hfin : I.Finite := Set.toFinite I
    simpa only [Set.Finite.coe_toFinset] using h hfin.toFinset (by simp)
  · intro ⟨hsub, hacyc⟩ J hJI
    exact ⟨hJI.trans hsub, hacyc.anti (fromEdgeSet_mono hJI)⟩

private theorem cycleMatroid_isBasis'_iff (G : SimpleGraph V) {I F : Set (Sym2 V)} :
    (cycleMatroid G).IsBasis' I F ↔
      I ⊆ F ∩ G.edgeSet ∧
        Maximal (fun H : SimpleGraph V => H ≤ fromEdgeSet F ⊓ G ∧ H.IsAcyclic)
          (fromEdgeSet I) := by
  rw [Matroid.IsBasis', maximal_subset_iff]
  simp only [cycleMatroid_indep_iff, Set.subset_inter_iff]
  constructor
  · rintro ⟨⟨⟨hIG, hIacyc⟩, hIF⟩, hmax⟩
    refine ⟨⟨hIF, hIG⟩, ⟨le_inf (fromEdgeSet_mono hIF) (fromEdgeSet_le_of_subset hIG), hIacyc⟩, ?_⟩
    intro H ⟨hHle, hHacyc⟩ hIH
    have hHF : H.edgeSet ⊆ F :=
      (edgeSet_mono (hHle.trans inf_le_left)).trans
        (edgeSet_fromEdgeSet F ▸ Set.sdiff_subset)
    have hHG : H.edgeSet ⊆ G.edgeSet := edgeSet_mono (hHle.trans inf_le_right)
    have hsub : I ⊆ H.edgeSet := edgeSet_fromEdgeSet_of_subset hIG ▸ edgeSet_mono hIH
    have hHeq := hmax ⟨⟨hHG, by rwa [fromEdgeSet_edgeSet]⟩, hHF⟩ hsub
    rw [← H.fromEdgeSet_edgeSet, ← hHeq]
  · rintro ⟨⟨hIF, hIG⟩, hmax⟩
    refine ⟨⟨⟨hIG, hmax.prop.2⟩, hIF⟩, fun J ⟨⟨hJG, hJacyc⟩, hJF⟩ hIJ => ?_⟩
    have hle : fromEdgeSet J ≤ fromEdgeSet I :=
      hmax.le_of_ge ⟨le_inf (fromEdgeSet_mono hJF) (fromEdgeSet_le_of_subset hJG), hJacyc⟩
        (fromEdgeSet_mono hIJ)
    have hJI : J ⊆ I := by
      rw [← edgeSet_fromEdgeSet_of_subset hJG, ← edgeSet_fromEdgeSet_of_subset hIG]
      exact edgeSet_mono hle
    exact hIJ.antisymm hJI

/-- For a connected finite simple graph `G`, an edge set `B` is a base of `cycleMatroid G` iff
`B ⊆ G.edgeSet` and `SimpleGraph.fromEdgeSet B` is a spanning tree. -/
theorem cycleMatroid_isBase_iff {G : SimpleGraph V} (hG : G.Connected) {B : Set (Sym2 V)} :
    (cycleMatroid G).IsBase B ↔ B ⊆ G.edgeSet ∧ (fromEdgeSet B).IsTree := by
  rw [← Matroid.isBasis_ground_iff, ← Matroid.isBasis'_iff_isBasis (by rfl),
    cycleMatroid_ground, cycleMatroid_isBasis'_iff, Set.inter_self, fromEdgeSet_edgeSet, inf_idem]
  exact and_congr_right fun hBG =>
    hG.maximal_le_isAcyclic_iff_isTree (fromEdgeSet_le_of_subset hBG)

/-- The rank of an edge set `F` in `cycleMatroid G` equals
`Nat.card V - Nat.card (fromEdgeSet F ⊓ G).ConnectedComponent`. -/
theorem cycleMatroid_eRk (G : SimpleGraph V) (F : Set (Sym2 V)) :
    (cycleMatroid G).eRk F =
      ((Nat.card V - Nat.card (fromEdgeSet F ⊓ G).ConnectedComponent : ℕ) : ℕ∞) := by
  obtain ⟨I, hI⟩ := (cycleMatroid G).exists_isBasis' F
  rw [hI.eRk_eq_encard]
  obtain ⟨hIsub, hmax⟩ := (cycleMatroid_isBasis'_iff G).mp hI
  have hIG : I ⊆ G.edgeSet := hIsub.trans Set.inter_subset_right
  have hreach : (fromEdgeSet I).Reachable = (fromEdgeSet F ⊓ G).Reachable :=
    reachable_eq_of_maximal_isAcyclic (fromEdgeSet I) hmax
  have hcc_eq : Nat.card (fromEdgeSet I).ConnectedComponent =
      Nat.card (fromEdgeSet F ⊓ G).ConnectedComponent := by
    refine Nat.card_congr (Equiv.ofBijective (ConnectedComponent.map (Hom.ofLE hmax.prop.1))
      ⟨?_, ConnectedComponent.surjective_map_ofLE hmax.prop.1⟩)
    intro c₁ c₂
    refine ConnectedComponent.ind₂ (fun u v huv =>
      ConnectedComponent.sound (hreach ▸ ConnectedComponent.exact huv)) c₁ c₂
  have hcard := hmax.prop.2.ncard_edgeSet_add_card_connectedComponent
  rw [edgeSet_fromEdgeSet_of_subset hIG, hcc_eq] at hcard
  rw [← (Set.toFinite I).cast_ncard_eq]
  exact_mod_cast (show I.ncard = Nat.card V - Nat.card (fromEdgeSet F ⊓ G).ConnectedComponent
    by omega)

end Cslib.ForMathlib.SimpleGraph

end
