/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Crown
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range

/-!
# Gallai's Twin Identities, Kőnig–Egerváry Bipartite Duality, and Kőnig's Edge-Coloring Theorem

Develops Gallai's (1959) identities `α(G) + τ(G) = |V|` and isolate-free `ν(G) + ρ(G) = |V|`,
Kőnig–Egerváry bipartite matching–cover duality (`ν(G) = τ(G)` and isolate-free `α(G) = ρ(G)`),
and Kőnig's (1916) bipartite `Δ`-edge-coloring theorem `χ'(G) = Δ(G)`, without `Real` or `Complex`
and with computable public definitions.

## Main definitions

* `Cslib.Combinatorics.GallaiMilgramRobbins.IsFinsetEdgeCover`
* `Cslib.Combinatorics.GallaiMilgramRobbins.minEdgeCoverCard`

## Main results

* `Cslib.Combinatorics.GallaiMilgramRobbins.minEdgeCoverCard_spec`
* `Cslib.Combinatorics.GallaiMilgramRobbins.gallai_indepNum_add_vertexCoverNum`
* `Cslib.Combinatorics.GallaiMilgramRobbins.gallai_maxMatch_add_minEdgeCoverCard`
* `Cslib.Combinatorics.GallaiMilgramRobbins.konig_egervary_bipartite_duality`
* `Cslib.Combinatorics.GallaiMilgramRobbins.konig_bipartite_edgeColorable_and_index`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.GallaiMilgramRobbins

open Cslib.ForMathlib.SimpleGraph (IsMatchingInto IsCrown exists_isCrown_forall_isCrown_eq_empty
  exists_isMatchingInto_or_exists_card_lt exists_isCrown_of_card_lt)
open Cslib.ForMathlib.SimpleGraph.Subgraph (IsMaximumMatching isMaximumMatching_iff_ncard
  IsMatching.ncard_verts_eq_two_mul)

universe u

/-- An edge cover finset of edges of `G` incident to every vertex of `V`. -/
@[expose] def IsFinsetEdgeCover {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ v : V, ∃ e ∈ F, v ∈ e

instance instDecidableIsFinsetEdgeCover {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V)) :
    Decidable (IsFinsetEdgeCover G F) := by
  unfold IsFinsetEdgeCover
  infer_instance

/-- Minimum edge-cover number `ρ(G)` of a finite simple graph (returns the fallback
`G.edgeFinset.card` when `G` has isolated vertices; all public theorems guard
`∀ v, 1 ≤ G.degree v`). -/
def minEdgeCoverCard {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (G.edgeFinset.powerset.filter (IsFinsetEdgeCover G)).fold min
    G.edgeFinset.card Finset.card

private theorem exists_incident_edge {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : 1 ≤ G.degree v) :
    ∃ e ∈ G.edgeFinset, v ∈ e := by
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hv
  rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
  exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v w).mp hw),
    Sym2.mem_mk_left v w⟩

/-- Attainment and extremality of `minEdgeCoverCard G` when `G` is isolate-free. -/
theorem minEdgeCoverCard_spec {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    (∃ F : Finset (Sym2 V), IsFinsetEdgeCover G F ∧ F.card = minEdgeCoverCard G) ∧
      ∀ F : Finset (Sym2 V), IsFinsetEdgeCover G F → minEdgeCoverCard G ≤ F.card := by
  let Fs := G.edgeFinset.powerset.filter (IsFinsetEdgeCover G)
  have hFall : G.edgeFinset ∈ Fs := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.Subset.rfl, fun v =>
      exists_incident_edge (hdeg v)⟩
  obtain ⟨F, hFF, hFmin⟩ := Finset.exists_min_image Fs Finset.card ⟨G.edgeFinset, hFall⟩
  have hFeq : F.card = minEdgeCoverCard G := le_antisymm
    ((Finset.le_fold_min _).mpr ⟨hFmin G.edgeFinset hFall, hFmin⟩)
    ((Finset.fold_min_le _).mpr (Or.inr ⟨F, hFF, le_rfl⟩))
  exact ⟨⟨F, (Finset.mem_filter.mp hFF).right, hFeq⟩, fun F' hF' =>
    (Finset.fold_min_le _).mpr (Or.inr ⟨F',
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF'.left, hF'⟩, le_rfl⟩)⟩

private theorem exists_subgraph_matching_of_isMatchingInto {V : Type u} [Finite V]
    {G : SimpleGraph V} {A B : Finset V} {m : V → V}
    (hm : IsMatchingInto G A B m) (hAB : Disjoint A B) :
    ∃ H : G.Subgraph, H.IsMatching ∧ H.edgeSet.ncard = A.card := by
  obtain ⟨H, hHverts, hHmat⟩ := hm.exists_isMatching hAB
  have hdisj : Disjoint (A : Set V) (m '' (A : Set V)) := Set.disjoint_left.mpr
    fun a ha ⟨b, hb, hba⟩ => Finset.disjoint_left.mp hAB ha (hba ▸ hm.mapsTo b hb)
  have hcard : H.verts.ncard = 2 * A.card := by
    rw [hHverts, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      hm.injOn.ncard_image, Set.ncard_coe_finset, two_mul]
  have h2 := IsMatching.ncard_verts_eq_two_mul hHmat
  exact ⟨H, hHmat, by omega⟩

/-- **Gallai's first identity (1959):** on every finite simple graph `G`,
`α(G) + τ(G) = |V|`. -/
theorem gallai_indepNum_add_vertexCoverNum {V : Type u} [Fintype V] (G : SimpleGraph V) :
    (G.indepNum : ℕ∞) + G.vertexCoverNum = (Fintype.card V : ℕ∞) := by
  classical
  rcases G.exists_isNIndepSet_indepNum with ⟨S, hS⟩
  rcases G.vertexCoverNum_exists with ⟨C, hCcard, hC⟩
  have hS_vc : G.IsVertexCover (S : Set V)ᶜ :=
    G.isIndepSet_compl_iff_isVertexCover.mp ((compl_compl (S : Set V)).symm ▸ hS.isIndepSet)
  have hle1 : (G.indepNum : ℕ∞) + G.vertexCoverNum ≤ (Fintype.card V : ℕ∞) := by
    calc (G.indepNum : ℕ∞) + G.vertexCoverNum
        ≤ (S : Set V).encard + ((S : Set V)ᶜ).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, hS.card_eq]
          gcongr
          exact hS_vc.vertexCoverNum_le
      _ = (Fintype.card V : ℕ∞) := by
          rw [Set.encard_add_encard_compl, ENat.card_eq_coe_fintype_card]
  have hle2 : (Fintype.card V : ℕ∞) ≤ (G.indepNum : ℕ∞) + G.vertexCoverNum := by
    let If : Finset V := (Set.toFinite Cᶜ).toFinset
    have hIf_ind : G.IsIndepSet (If : Set V) := by
      rw [Set.Finite.coe_toFinset]
      exact G.isIndepSet_compl_iff_isVertexCover.mpr hC
    calc (Fintype.card V : ℕ∞) = Cᶜ.encard + C.encard := by
          rw [add_comm, Set.encard_add_encard_compl, ENat.card_eq_coe_fintype_card]
      _ = (If.card : ℕ∞) + G.vertexCoverNum := by
          rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hCcard]
      _ ≤ (G.indepNum : ℕ∞) + G.vertexCoverNum := by
          gcongr
          exact hIf_ind.card_le_indepNum
  exact le_antisymm hle1 hle2

private theorem minEdgeCover_star_prop {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Sym2 V)}
    (hF : IsFinsetEdgeCover G F) (hmin : ∀ F', IsFinsetEdgeCover G F' → F.card ≤ F'.card) :
    ∀ e ∈ F, ∃ v ∈ e, ∀ e' ∈ F, v ∈ e' → e' = e := by
  classical
  intro e heF
  induction e using Sym2.ind with
  | _ u v =>
    by_contra hnone
    push Not at hnone
    rcases hnone u (Sym2.mem_mk_left u v) with ⟨e₁, he₁F, hue₁, he₁ne⟩
    rcases hnone v (Sym2.mem_mk_right u v) with ⟨e₂, he₂F, hve₂, he₂ne⟩
    have herase : IsFinsetEdgeCover G (F.erase s(u, v)) := by
      refine ⟨(Finset.erase_subset _ _).trans hF.left, fun w => ?_⟩
      rcases hF.right w with ⟨f, hfF, hwf⟩
      by_cases hfe : f = s(u, v)
      · subst hfe
        exact (Sym2.mem_iff.mp hwf).elim
          (fun h => ⟨e₁, Finset.mem_erase.mpr ⟨he₁ne, he₁F⟩, h ▸ hue₁⟩)
          (fun h => ⟨e₂, Finset.mem_erase.mpr ⟨he₂ne, he₂F⟩, h ▸ hve₂⟩)
      · exact ⟨f, Finset.mem_erase.mpr ⟨hfe, hfF⟩, hwf⟩
    have hle := hmin _ herase
    finset_card

/-- Vertices incident to at least one edge in `H`. -/
private noncomputable def edgeCoveredVerts {V : Type u} [Fintype V] (H : Finset (Sym2 V)) :
    Finset V :=
  open Classical in Finset.univ.filter fun w : V => ∃ e ∈ H, w ∈ e

private theorem mem_edgeCoveredVerts {V : Type u} [Fintype V] {H : Finset (Sym2 V)} {w : V} :
    w ∈ edgeCoveredVerts H ↔ ∃ e ∈ H, w ∈ e := by
  simp only [edgeCoveredVerts, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_star_covered_le {V : Type u} [Fintype V]
    (v : V) (star : Finset (Sym2 V)) (hstar : ∀ e ∈ star, v ∈ e) :
    (edgeCoveredVerts star).card ≤ star.card + 1 := by
  classical
  have hother (e : Sym2 V) (he : e ∈ star) : ∃ w : V, e = s(v, w) :=
    Sym2.mem_iff_exists.mp (hstar e he)
  let otherOf (e : Sym2 V) : V := if he : e ∈ star then (hother e he).choose else v
  have hsub : edgeCoveredVerts star ⊆ insert v (star.image otherOf) := fun w hw => by
    rcases mem_edgeCoveredVerts.mp hw with ⟨e, he_star, hwe⟩
    by_cases hwv : w = v
    · rw [hwv]
      exact Finset.mem_insert_self v _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, he_star, ?_⟩)
      simp only [otherOf, he_star, ↓reduceDIte]
      have hspec := (hother e he_star).choose_spec
      rw [hspec, Sym2.mem_iff] at hwe
      exact (hwe.resolve_left hwv).symm
  finset_card

private theorem starForest_exists_isMatchingInto {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ H : Finset (Sym2 V), H.card = n →
      H ⊆ G.edgeFinset → (∀ e ∈ H, ∃ v ∈ e, ∀ e' ∈ H, v ∈ e' → e' = e) →
      ∃ (A B : Finset V) (m : V → V), IsMatchingInto G A B m ∧ Disjoint A B ∧
        A ⊆ edgeCoveredVerts H ∧ B ⊆ edgeCoveredVerts H ∧
        (edgeCoveredVerts H).card ≤ H.card + A.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hHcard hHG hHstar
    by_cases hHemp : H = ∅
    · subst hHemp
      exact ⟨∅, ∅, id, ⟨by simp, by simp, by simp⟩, Finset.disjoint_empty_left _,
        Finset.empty_subset _, Finset.empty_subset _, by simp [edgeCoveredVerts]⟩
    · obtain ⟨e₀, he₀H⟩ := Finset.ne_empty_iff_nonempty.mp hHemp
      rcases hHstar e₀ he₀H with ⟨u, hue₀, hu_uniq⟩
      obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue₀
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hHG he₀H)
      set star : Finset (Sym2 V) := H.filter fun e => v ∈ e
      have he₀_star : s(u, v) ∈ star := Finset.mem_filter.mpr ⟨he₀H, Sym2.mem_mk_right u v⟩
      set H' : Finset (Sym2 V) := H \ star
      obtain ⟨A', B', m', hm', hdisj', hcovA', hcovB', hbound'⟩ :=
        ih H'.card (by finset_card) H' rfl (Finset.sdiff_subset.trans hHG) fun e he =>
          let ⟨w, hwe, hw_uniq⟩ := hHstar e (Finset.mem_sdiff.mp he).left
          ⟨w, hwe, fun e' he' hwe' => hw_uniq e' (Finset.mem_sdiff.mp he').left hwe'⟩
      have hu_not_cov : u ∉ edgeCoveredVerts H' := fun h =>
        let ⟨e, he, hue⟩ := mem_edgeCoveredVerts.mp h
        (Finset.mem_sdiff.mp he).right (hu_uniq e (Finset.mem_sdiff.mp he).left hue ▸ he₀_star)
      have hv_not_cov : v ∉ edgeCoveredVerts H' := fun h =>
        let ⟨e, he, hve⟩ := mem_edgeCoveredVerts.mp h
        (Finset.mem_sdiff.mp he).right (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).left, hve⟩)
      obtain ⟨m, hm⟩ := (⟨fun _ _ => Finset.mem_singleton_self v,
          fun a ha => Finset.mem_singleton.mp ha ▸ huv,
          fun a ha b hb _ => (Finset.mem_singleton.mp ha).trans
            (Finset.mem_singleton.mp hb).symm⟩ : IsMatchingInto G {u} {v} (fun _ => v)).union hm'
        (Finset.disjoint_singleton_left.mpr fun h => hv_not_cov (hcovB' h))
      have hdisjAB : Disjoint ({u} ∪ A') ({v} ∪ B') := by
        simp only [Finset.disjoint_union_right, Finset.disjoint_union_left,
          Finset.disjoint_singleton_right, Finset.disjoint_singleton_left,
          Finset.mem_union, Finset.mem_singleton, not_or]
        exact ⟨⟨(G.ne_of_adj huv).symm, fun h => hv_not_cov (hcovA' h)⟩,
          ⟨fun h => hu_not_cov (hcovB' h), hdisj'⟩⟩
      have := card_star_covered_le v star fun _ he => (Finset.mem_filter.mp he).right
      have hcov_mono : edgeCoveredVerts H' ⊆ edgeCoveredVerts H := fun _ hw =>
        let ⟨e, he, hwe⟩ := mem_edgeCoveredVerts.mp hw
        mem_edgeCoveredVerts.mpr ⟨e, Finset.sdiff_subset he, hwe⟩
      have hcov_sub : edgeCoveredVerts H ⊆ edgeCoveredVerts H' ∪ edgeCoveredVerts star :=
        fun _ hw =>
          let ⟨e, heH, hwe⟩ := mem_edgeCoveredVerts.mp hw
          if hes : e ∈ star then Finset.mem_union_right _ (mem_edgeCoveredVerts.mpr ⟨e, hes, hwe⟩)
          else Finset.mem_union_left _
            (mem_edgeCoveredVerts.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heH, hes⟩, hwe⟩)
      refine ⟨{u} ∪ A', {v} ∪ B', m, hm, hdisjAB,
        Finset.union_subset (Finset.singleton_subset_iff.mpr (mem_edgeCoveredVerts.mpr
          ⟨s(u, v), he₀H, Sym2.mem_mk_left u v⟩)) (hcovA'.trans hcov_mono),
        Finset.union_subset (Finset.singleton_subset_iff.mpr (mem_edgeCoveredVerts.mpr
          ⟨s(u, v), he₀H, Sym2.mem_mk_right u v⟩)) (hcovB'.trans hcov_mono), ?_⟩
      have hu_not_A' : u ∉ A' := fun h => hu_not_cov (hcovA' h)
      have hV : (edgeCoveredVerts H).card ≤
          (edgeCoveredVerts H').card + (edgeCoveredVerts star).card := by
        finset_card [edgeCoveredVerts H, edgeCoveredVerts H', edgeCoveredVerts star]
      have hA : ({u} ∪ A').card = A'.card + 1 := by finset_card [A', {u}]
      have hH : H.card = H'.card + star.card := by finset_card [H, star]
      omega

/-- **Gallai's second identity (1959):** on every isolate-free finite simple graph `G`,
`ν(G) + ρ(G) = |V|` for any maximum matching `M` of `G`. -/
theorem gallai_maxMatch_add_minEdgeCoverCard {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 1 ≤ G.degree v)
    {Msub : G.Subgraph} (hMsub : IsMaximumMatching Msub) :
    Msub.edgeSet.ncard + minEdgeCoverCard G = Fintype.card V := by
  classical
  have hspec := minEdgeCoverCard_spec G hdeg
  rcases hspec.left with ⟨F, hF, hFcard⟩
  have hle1 : Msub.edgeSet.ncard + minEdgeCoverCard G ≤ Fintype.card V := by
    let M : Finset (Sym2 V) := (Set.toFinite Msub.edgeSet).toFinset
    let covM : Finset V := (Set.toFinite Msub.verts).toFinset
    let unM : Finset V := Finset.univ \ covM
    have hM_card : M.card = Msub.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hcovM_card : covM.card = 2 * Msub.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
        IsMatching.ncard_verts_eq_two_mul hMsub.isMatching]
    let edgeOf (v : V) : Sym2 V := (exists_incident_edge (hdeg v)).choose
    let F' : Finset (Sym2 V) := M ∪ unM.image edgeOf
    have hF'_cov : IsFinsetEdgeCover G F' := by
      refine ⟨Finset.union_subset (fun e he => SimpleGraph.mem_edgeFinset.mpr
          (Msub.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he)))
        (fun e he => by
          rcases Finset.mem_image.mp he with ⟨w, _, rfl⟩
          exact (exists_incident_edge (hdeg w)).choose_spec.left), fun v => ?_⟩
      by_cases hv : v ∈ covM
      · rcases hMsub.isMatching ((Set.Finite.mem_toFinset _).mp hv) with ⟨w, hvw, _⟩
        exact ⟨s(v, w), Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hvw),
          Sym2.mem_mk_left v w⟩
      · exact ⟨edgeOf v, Finset.mem_union_right _
          (Finset.mem_image_of_mem edgeOf (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)),
          (exists_incident_edge (hdeg v)).choose_spec.right⟩
    have hF'_le := hspec.right F' hF'_cov
    finset_card
  have hle2 : Fintype.card V ≤ Msub.edgeSet.ncard + minEdgeCoverCard G := by
    have hstar := minEdgeCover_star_prop hF (fun F' hF' => hFcard ▸ hspec.right F' hF')
    obtain ⟨A, B, m, hm, hAB, _, _, hbound⟩ :=
      starForest_exists_isMatchingInto F.card F rfl hF.left hstar
    have hcovF : edgeCoveredVerts F = Finset.univ := by
      ext w
      simp only [mem_edgeCoveredVerts, Finset.mem_univ, iff_true]
      exact hF.right w
    rw [hcovF, Finset.card_univ, hFcard] at hbound
    obtain ⟨H', hH', hH'card⟩ := exists_subgraph_matching_of_isMatchingInto hm hAB
    have hAle : A.card ≤ Msub.edgeSet.ncard :=
      hH'card ▸ (isMaximumMatching_iff_ncard.mp hMsub).right H' hH'
    omega
  omega

private theorem matching_le_vertexCoverNum {V : Type u} [Finite V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    (M.edgeSet.ncard : ℕ∞) ≤ G.vertexCoverNum := by
  obtain ⟨S, hScard, hS⟩ := G.vertexCoverNum_exists
  have hcov : ∀ e : M.edgeSet, ∃ v : S, v.val ∈ e.val := fun ⟨e, he⟩ => by
    induction e using Sym2.ind with
    | _ u w =>
      exact (hS (M.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp he))).elim
        (fun hu => ⟨⟨u, hu⟩, Sym2.mem_mk_left u w⟩) fun hw => ⟨⟨w, hw⟩, Sym2.mem_mk_right u w⟩
  choose f hfe using hcov
  have hf_inj : Function.Injective f := fun e₁ e₂ heq => Subtype.ext <| by
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfe e₁)
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp (heq ▸ hfe e₂)
    have h₁ : M.Adj (f e₁).val w₁ := SimpleGraph.Subgraph.mem_edgeSet.mp (hw₁ ▸ e₁.property)
    have h₂ : M.Adj (f e₁).val w₂ := SimpleGraph.Subgraph.mem_edgeSet.mp (hw₂ ▸ e₂.property)
    rcases hM (M.edge_vert h₁) with ⟨_, _, huniq⟩
    exact hw₁.trans <| ((huniq w₁ h₁).trans (huniq w₂ h₂).symm ▸ hw₂.symm)
  calc (M.edgeSet.ncard : ℕ∞) = M.edgeSet.encard := (Set.toFinite _).cast_ncard_eq
    _ = ENat.card M.edgeSet := (ENat.card_coe_set_eq M.edgeSet).symm
    _ ≤ ENat.card S := ENat.card_le_card_of_injective hf_inj
    _ = G.vertexCoverNum := (ENat.card_coe_set_eq S).trans hScard

private theorem bipartite_vertexCoverNum_le_matching {V : Type u} [Finite V]
    {G : SimpleGraph V} (col : G.Coloring (Fin 2))
    {M : G.Subgraph} (hM : IsMaximumMatching M) :
    G.vertexCoverNum ≤ (M.edgeSet.ncard : ℕ∞) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨C, H, hCH, hfree⟩ := exists_isCrown_forall_isCrown_eq_empty (G := G)
  set R : Set V := (↑C ∪ ↑H : Set V)ᶜ
  set G' := G.induce R
  let L' : Finset R := Finset.univ.filter fun v => col v.val = 0
  have hL'_ind : G'.IsIndepSet (L' : Set R) := fun u hu v hv _ huv =>
    col.valid huv ((Finset.mem_filter.mp hu).right.trans (Finset.mem_filter.mp hv).right.symm)
  have hL'_vc : G'.IsVertexCover (L' : Set R) := fun u v huv => by
    have hne : (col u.val).val ≠ (col v.val).val := fun h => col.valid huv (Fin.ext h)
    have huLt := (col u.val).isLt
    have hvLt := (col v.val).isLt
    simp only [L', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      Fin.val_zero]
    omega
  obtain ⟨m', hm'⟩ : ∃ m', IsMatchingInto G' L' L'ᶜ m' :=
    (exists_isMatchingInto_or_exists_card_lt L' L'ᶜ).resolve_right fun ⟨S, hSL', hSlt⟩ => by
      have hN : (S.biUnion fun v => G'.neighborFinset v) ⊆ L'ᶜ := fun w hw => by
        rcases Finset.mem_biUnion.mp hw with ⟨u, huS, huw⟩
        have hadj : G'.Adj u w := (G'.mem_neighborFinset u w).mp huw
        exact Finset.mem_compl.mpr fun hwL => hL'_ind (hSL' huS) hwL hadj.ne hadj
      rw [Finset.inter_eq_left.mpr hN] at hSlt
      obtain ⟨C', H', -, hC'ne, hC'H'⟩ := exists_isCrown_of_card_lt (hL'_ind.mono hSL') hSlt
      exact hC'ne.ne_empty (hfree C' H' hC'H')
  obtain ⟨mH, hmH⟩ := hCH.exists_isMatchingInto
  obtain ⟨m₁, hm₁⟩ := hm'.map_subtype
  have hnotCH : ∀ {X : Finset R} {v : V}, v ∈ X.map (Function.Embedding.subtype _) →
      v ∉ C ∧ v ∉ H := fun hv => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hv
    simpa [R, not_or] using x.property
  obtain ⟨m, hm⟩ := hmH.union hm₁ (Finset.disjoint_left.mpr fun _ hvC hv => (hnotCH hv).left hvC)
  have hHL' : Disjoint H (L'.map (Function.Embedding.subtype _)) :=
    Finset.disjoint_left.mpr fun _ hvH hv => (hnotCH hv).right hvH
  have hdisj : Disjoint (H ∪ L'.map (Function.Embedding.subtype _))
      (C ∪ L'ᶜ.map (Function.Embedding.subtype _)) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hCH.disjoint, Finset.disjoint_left.mpr fun _ hvH hv => (hnotCH hv).right hvH⟩,
      Finset.disjoint_left.mpr fun _ hv hvC => (hnotCH hv).left hvC,
      (Finset.disjoint_map _).mpr disjoint_compl_right⟩
  obtain ⟨M', hM', hM'card⟩ := exists_subgraph_matching_of_isMatchingInto hm hdisj
  calc G.vertexCoverNum = G'.vertexCoverNum + H.card := hCH.vertexCoverNum_eq
    _ ≤ (L' : Set R).encard + H.card := add_le_add hL'_vc.vertexCoverNum_le le_rfl
    _ = ((H ∪ L'.map (Function.Embedding.subtype _)).card : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_union_of_disjoint hHL',
          Finset.card_map, add_comm, Nat.cast_add]
    _ = (M'.edgeSet.ncard : ℕ∞) := by rw [hM'card]
    _ ≤ (M.edgeSet.ncard : ℕ∞) := Nat.cast_le.mpr ((isMaximumMatching_iff_ncard.mp hM).right M' hM')

/-- **Kőnig–Egerváry bipartite duality (1931):** on every finite bipartite simple graph `G`,
every maximum matching `M` satisfies `ν(G) = τ(G)` (derived via crown reduction
`Cslib.ForMathlib.SimpleGraph.IsCrown.vertexCoverNum_eq` and Hall's dichotomy
`Cslib.ForMathlib.SimpleGraph.exists_isMatchingInto_or_exists_card_lt`), and when isolate-free
`α(G) = ρ(G)`. -/
theorem konig_egervary_bipartite_duality {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {M : G.Subgraph} (hM : IsMaximumMatching M) :
    (M.edgeSet.ncard : ℕ∞) = G.vertexCoverNum ∧
      ((∀ v : V, 1 ≤ G.degree v) → G.indepNum = minEdgeCoverCard G) := by
  rcases hbip with ⟨col⟩
  have hmain : (M.edgeSet.ncard : ℕ∞) = G.vertexCoverNum := le_antisymm
    (matching_le_vertexCoverNum hM.isMatching)
    (bipartite_vertexCoverNum_le_matching col hM)
  refine ⟨hmain, fun hdeg => ?_⟩
  have hg1 := gallai_indepNum_add_vertexCoverNum G
  have hg2 := gallai_maxMatch_add_minEdgeCoverCard G hdeg hM
  rw [← hmain, ← Nat.cast_add, ← hg2] at hg1
  have hnat : G.indepNum + M.edgeSet.ncard = M.edgeSet.ncard + minEdgeCoverCard G :=
    Nat.cast_injective hg1
  omega

/-- **Kőnig's exact bipartite edge-coloring theorem (1916):** every finite bipartite simple graph
`G` has `G.lineGraph.Colorable G.maxDegree` and edge-chromatic index
`G.lineGraph.chromaticNumber = G.maxDegree`. -/
theorem konig_bipartite_edgeColorable_and_index {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    G.lineGraph.Colorable G.maxDegree ∧
      G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) ∧
      ∀ k : ℕ, G.lineGraph.Colorable k ↔ G.maxDegree ≤ k := by
  classical
  obtain ⟨c, hc_mem, hc_prop⟩ :=
    Cslib.Combinatorics.Choosability.galvin_simpleGraph_edgeChoosable_maxDegree G hbip
      (fun _ => Finset.range G.maxDegree) (fun _ _ => by rw [Finset.card_range])
  have hcol_Δ : G.lineGraph.Colorable G.maxDegree :=
    ⟨SimpleGraph.Coloring.mk
      (fun e => ⟨c e.val, Finset.mem_range.mp
        (hc_mem e.val (SimpleGraph.mem_edgeFinset.mpr e.property))⟩)
      fun {e₁ e₂} hadj heq => by
        rcases (SimpleGraph.lineGraph_adj_iff_exists).mp hadj with ⟨hne, hsh⟩
        exact hc_prop e₁.val (SimpleGraph.mem_edgeFinset.mpr e₁.property)
          e₂.val (SimpleGraph.mem_edgeFinset.mpr e₂.property)
          (fun h => hne (Subtype.ext h)) hsh (congrArg Fin.val heq)⟩
  have hcol_ge : ∀ k : ℕ, G.lineGraph.Colorable k → G.maxDegree ≤ k := by
    rintro k ⟨col⟩
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let f (w : {w : V // w ∈ G.neighborFinset v}) : Fin k :=
      col ⟨s(v, w.val), (SimpleGraph.mem_neighborFinset G v w.val).mp w.property⟩
    have hf_inj : Function.Injective f := fun w₁ w₂ heq => by_contra fun hne => by
      have hadj : G.lineGraph.Adj
          ⟨s(v, w₁.val), (SimpleGraph.mem_neighborFinset G v w₁.val).mp w₁.property⟩
          ⟨s(v, w₂.val), (SimpleGraph.mem_neighborFinset G v w₂.val).mp w₂.property⟩ := by
        refine (SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨fun h => ?_,
          ⟨v, Sym2.mem_mk_left v w₁.val, Sym2.mem_mk_left v w₂.val⟩⟩
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h12⟩ | ⟨_, h2⟩
        · exact hne (Subtype.ext h12)
        · have hvw1 := (SimpleGraph.mem_neighborFinset G v w₁.val).mp w₁.property
          rw [h2] at hvw1
          exact G.loopless.irrefl v hvw1
      exact col.valid hadj heq
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  have hiff : ∀ k : ℕ, G.lineGraph.Colorable k ↔ G.maxDegree ≤ k := fun k =>
    ⟨hcol_ge k, fun hle => hcol_Δ.mono hle⟩
  exact ⟨hcol_Δ, le_antisymm hcol_Δ.chromaticNumber_le
    (SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun k hk => (hiff k).mp hk), hiff⟩

end Cslib.Combinatorics.GallaiMilgramRobbins
