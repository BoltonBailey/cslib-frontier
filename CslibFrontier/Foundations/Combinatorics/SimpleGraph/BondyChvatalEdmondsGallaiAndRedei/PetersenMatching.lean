/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.MatchingCore

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.EdmondsGallai
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

/-!
# Subgraph Matching Bridges, Petersen's Cubic Matching Theorem, and Sylvester's Sharpness Graph

Zero-`Real` bridges linking the computable `Finset`-based matching and component API of
`MatchingCore` and `EdmondsGallai` directly to Mathlib's `SimpleGraph.Subgraph.IsMatching`,
`SimpleGraph.Subgraph.IsPerfectMatching`,
`Cslib.ForMathlib.SimpleGraph.Subgraph.IsMaximumMatching` (`Berge`), and
`SimpleGraph.ConnectedComponent`, followed by Petersen's (1891) theorem for `3`-regular simple
graphs with at most `2` bridges and Sylvester's `16`-vertex `3`-bridge sharpness graph.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.sylvesterThreeBridgeCubicGraph`: Sylvester's
  `16`-vertex `3`-regular connected graph with `3` bridges and no perfect matching.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.isEdgeMatching_iff_exists_subgraph_isMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.exists_isPerfEdgeMatching_iff_exists_isPerfectMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.isMaximumMatching_ncard_eq_maxMatchingSize`,
  `Cslib.Combinatorics.HamiltonianAndGallai.isMaxEdgeMatching_iff_exists_isMaximumMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.mem_gallaiD_iff_exists_isMaximumMatching`: exact
  equivalences between computable edge matchings and `SimpleGraph.Subgraph` matchings.
* `Cslib.Combinatorics.HamiltonianAndGallai.mem_inducedCompFinsets_iff_exists_connectedComponent`,
  `Cslib.Combinatorics.HamiltonianAndGallai.card_inducedCompFinsets_eq_natCard_connectedComponent`:
  exact support and cardinality bridges to `SimpleGraph.ConnectedComponent`.
* `Cslib.Combinatorics.HamiltonianAndGallai.petersen_perfectMatching_of_bridges_le_two`,
  `Cslib.Combinatorics.HamiltonianAndGallai.petersen_perfectMatching_of_bridgeless`: Petersen's
  (1891) theorem for `3`-regular graphs with at most `2` bridges (and bridgeless cubic graphs).
* `Cslib.Combinatorics.HamiltonianAndGallai.sylvesterThreeBridgeCubicGraph_no_perfectMatching`:
  exact `3`-bridge sharpness of Petersen's theorem (`3`-regular, connected, exactly `3` bridges,
  `maxMatchingSize = 7`, no perfect matching).

## Implementation notes

Petersen's theorem follows directly from `edmonds_gallai_decomposition`: if a `3`-regular graph
lacks a perfect matching, the Tutte–Berge barrier identity gives `|comp(D)| ≥ |A| + 2` (by even
`|V|`), every odd component `K` of `G[D]` sends an odd number of cut edges to `A`, single-edge
cuts are bridges (at most `2` by hypothesis), and double-counting cut edges between `comp(D)` and
`A` produces `3 * |comp(D)| ≤ 3 * |A| + 4`, contradicting `|comp(D)| ≥ |A| + 2`. For Sylvester's
graph, the three isomorphic `5`-vertex subdivided-`K_4` lobes are addressed uniformly via
`sylvesterLobeVert` and `sylvesterLobePred`.

## References

* J. Petersen, *Die Theorie der regulären graphs*, Acta Math. **15** (1891), 193–220.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §24.4b (pp. 423–425).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators
open Cslib.ForMathlib.SimpleGraph.Subgraph (IsMaximumMatching)
open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)

universe u

/-! ### Bridges to `SimpleGraph.Subgraph` matchings (`Berge`) and `ConnectedComponent` -/

section MatchingBridges

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma isPerfEdgeMatching_iff_two_mul_card
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    IsPerfEdgeMatching G M ↔ 2 * M.card = Fintype.card V := by
  constructor
  · rintro ⟨_, hcov⟩
    rw [← matchedFinset_card_eq_two_mul hM, hcov, Finset.card_univ]
  · intro hcard
    refine ⟨hM, Finset.eq_univ_of_card _ ?_⟩
    rw [matchedFinset_card_eq_two_mul hM, hcard]

/-- Bridge between computable edge-finset matchings `IsEdgeMatching G M` and Mathlib's
`SimpleGraph.Subgraph.IsMatching`. -/
theorem isEdgeMatching_iff_exists_subgraph_isMatching
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    IsEdgeMatching G M ↔
      ∃ S : G.Subgraph, S.IsMatching ∧
        S.edgeSet = (M : Set (Sym2 V)) ∧ S.verts = (matchedFinset M : Set V) := by
  constructor
  · intro hM
    let S : G.Subgraph :=
      { verts := (matchedFinset M : Set V)
        Adj := fun u v => s(u, v) ∈ M
        adj_sub := fun h => SimpleGraph.mem_edgeFinset.mp (hM.left h)
        edge_vert := fun {u v} h => Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s(u, v), h, Sym2.mem_mk_left u v⟩)
        symm := ⟨fun _ _ h => Sym2.eq_swap ▸ h⟩ }
    refine ⟨S, ?_, ?_, rfl⟩
    · intro v hv
      have hvM : v ∈ matchedFinset M := Finset.mem_coe.mp hv
      obtain ⟨e, heM, hve⟩ := (Finset.mem_filter.mp hvM).right
      induction e using Sym2.ind with
      | _ x y =>
        have hpartner : ∃ w : V, s(v, w) ∈ M := by
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact ⟨y, heM⟩
          · exact ⟨x, Sym2.eq_swap ▸ heM⟩
        obtain ⟨w, hvw⟩ := hpartner
        refine ⟨w, hvw, fun w' hvw' => ?_⟩
        by_cases heq : s(v, w') = s(v, w)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨hv_eq, _⟩
          · exact h
          · exact False.elim (G.ne_of_adj (S.adj_sub hvw) hv_eq)
        · exact False.elim (hM.right s(v, w') hvw' s(v, w) hvw heq v
            ⟨Sym2.mem_mk_left v w', Sym2.mem_mk_left v w⟩)
    · ext e
      induction e using Sym2.ind with
      | _ x y => exact Iff.rfl
  · rintro ⟨S, hSm, hE, _⟩
    refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr
        (S.edgeSet_subset (hE.symm ▸ Finset.mem_coe.mpr he)),
      fun e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩ => ?_⟩
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hadj1 : S.Adj x₁ y₁ :=
          SimpleGraph.Subgraph.mem_edgeSet.mp (hE.symm ▸ Finset.mem_coe.mpr h1)
        have hadj2 : S.Adj x₂ y₂ :=
          SimpleGraph.Subgraph.mem_edgeSet.mp (hE.symm ▸ Finset.mem_coe.mpr h2)
        have hp1 : ∃ w₁ : V, S.Adj v w₁ ∧ s(x₁, y₁) = s(v, w₁) := by
          rcases Sym2.mem_iff.mp hv1 with rfl | rfl
          · exact ⟨y₁, hadj1, rfl⟩
          · exact ⟨x₁, hadj1.symm, Sym2.eq_swap⟩
        have hp2 : ∃ w₂ : V, S.Adj v w₂ ∧ s(x₂, y₂) = s(v, w₂) := by
          rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · exact ⟨y₂, hadj2, rfl⟩
          · exact ⟨x₂, hadj2.symm, Sym2.eq_swap⟩
        obtain ⟨w₁, hw1, he1⟩ := hp1
        obtain ⟨w₂, hw2, he2⟩ := hp2
        have hw : w₁ = w₂ := hSm.eq_of_adj_left hw1 hw2
        exact hne (he1.trans (hw ▸ he2.symm))

private lemma subgraph_isMatching_to_finset
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : G.Subgraph} (hS : S.IsMatching) :
    ∃ M : Finset (Sym2 V), IsEdgeMatching G M ∧
      S.edgeSet = (M : Set (Sym2 V)) ∧ S.verts = (matchedFinset M : Set V) ∧
      M.card = S.edgeSet.ncard := by
  let M : Finset (Sym2 V) := (Set.toFinite S.edgeSet).toFinset
  have hE : S.edgeSet = (M : Set (Sym2 V)) := (Set.Finite.coe_toFinset _).symm
  have hV : S.verts = (matchedFinset M : Set V) := by
    ext v
    simp only [Finset.mem_coe, matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨w, hvw, _⟩ := hS hv
      exact ⟨s(v, w), Finset.mem_coe.mp (hE ▸ SimpleGraph.Subgraph.mem_edgeSet.mpr hvw),
        Sym2.mem_mk_left v w⟩
    · rintro ⟨e, heM, hve⟩
      have heS : e ∈ S.edgeSet := hE.symm ▸ Finset.mem_coe.mpr heM
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : S.Adj x y := SimpleGraph.Subgraph.mem_edgeSet.mp heS
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact S.edge_vert hadj
        · exact S.edge_vert hadj.symm
  have hM : IsEdgeMatching G M :=
    (isEdgeMatching_iff_exists_subgraph_isMatching G M).mpr ⟨S, hS, hE, hV⟩
  have hcard : M.card = S.edgeSet.ncard := by
    rw [hE, Set.ncard_coe_finset]
  exact ⟨M, hM, hE, hV, hcard⟩

/-- Bridge between computable perfect edge matchings (`IsPerfEdgeMatching`) and Mathlib's
`SimpleGraph.Subgraph.IsPerfectMatching`. -/
theorem exists_isPerfEdgeMatching_iff_exists_isPerfectMatching
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ M : Finset (Sym2 V), IsPerfEdgeMatching G M) ↔
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨M, hM, hcov⟩
    obtain ⟨S, hSm, _, hV⟩ := (isEdgeMatching_iff_exists_subgraph_isMatching G M).mp hM
    refine ⟨S, hSm, fun v => ?_⟩
    rw [hV, hcov, Finset.coe_univ]
    exact Set.mem_univ v
  · rintro ⟨S, hSm, hSp⟩
    obtain ⟨M, hM, _, hV, _⟩ := subgraph_isMatching_to_finset hSm
    refine ⟨M, hM, ?_⟩
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_coe.mp (hV ▸ hSp v)

/-- Every maximum `Subgraph` matching (`Cslib.ForMathlib.SimpleGraph.Subgraph.IsMaximumMatching`)
has edge cardinality equal to `maxMatchingSize G`. -/
theorem isMaximumMatching_ncard_eq_maxMatchingSize
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : G.Subgraph} (hM : IsMaximumMatching M) :
    M.edgeSet.ncard = maxMatchingSize G := by
  obtain ⟨Mf, hMf, _, _, hMfcard⟩ := subgraph_isMatching_to_finset hM.isMatching
  have hle : M.edgeSet.ncard ≤ maxMatchingSize G := hMfcard ▸ matching_card_le_max G hMf
  obtain ⟨N, hNm, hNcard⟩ := exists_isMaxEdgeMatching G
  obtain ⟨S, hSm, hSE, _⟩ := (isEdgeMatching_iff_exists_subgraph_isMatching G N).mp hNm
  have hge : maxMatchingSize G ≤ M.edgeSet.ncard := by
    have hSmax := (SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.mp hM).right S hSm
    rw [hSE, Set.ncard_coe_finset, hNcard] at hSmax
    exact hSmax
  omega

/-- Bridge between computable maximum edge matchings (`IsMaxEdgeMatching`) and
`Cslib.ForMathlib.SimpleGraph.Subgraph.IsMaximumMatching`. -/
theorem isMaxEdgeMatching_iff_exists_isMaximumMatching
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    IsMaxEdgeMatching G M ↔
      ∃ S : G.Subgraph, IsMaximumMatching S ∧
        S.edgeSet = (M : Set (Sym2 V)) ∧ S.verts = (matchedFinset M : Set V) := by
  constructor
  · rintro ⟨hM, hcard⟩
    obtain ⟨S, hSm, hSE, hSV⟩ := (isEdgeMatching_iff_exists_subgraph_isMatching G M).mp hM
    refine ⟨S, SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.mpr ⟨hSm, fun S' hS' => ?_⟩,
      hSE, hSV⟩
    obtain ⟨M', hM', _, _, hM'card⟩ := subgraph_isMatching_to_finset hS'
    rw [hSE, Set.ncard_coe_finset, hcard, ← hM'card]
    exact matching_card_le_max G hM'
  · rintro ⟨S, hSmax, hSE, hSV⟩
    refine ⟨(isEdgeMatching_iff_exists_subgraph_isMatching G M).mpr
      ⟨S, hSmax.isMatching, hSE, hSV⟩, ?_⟩
    rw [← Set.ncard_coe_finset, ← hSE]
    exact isMaximumMatching_ncard_eq_maxMatchingSize hSmax

/-- Bridge characterizing `gallaiD G` via
`Cslib.ForMathlib.SimpleGraph.Subgraph.IsMaximumMatching`: a vertex lies in `gallaiD G` iff some
maximum matching of `G` leaves it uncovered. -/
theorem mem_gallaiD_iff_exists_isMaximumMatching
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ gallaiD G ↔ ∃ M : G.Subgraph, IsMaximumMatching M ∧ v ∉ M.verts := by
  rw [mem_gallaiD_iff]
  constructor
  · rintro ⟨M, hM, hv⟩
    obtain ⟨S, hSmax, _, hSV⟩ := (isMaxEdgeMatching_iff_exists_isMaximumMatching G M).mp hM
    exact ⟨S, hSmax, fun h => hv (Finset.mem_coe.mp (hSV ▸ h))⟩
  · rintro ⟨S, hSmax, hv⟩
    obtain ⟨M, _, hSE, hSV, _⟩ := subgraph_isMatching_to_finset hSmax.isMatching
    exact ⟨M, (isMaxEdgeMatching_iff_exists_isMaximumMatching G M).mpr ⟨S, hSmax, hSE, hSV⟩,
      fun h => hv (hSV ▸ Finset.mem_coe.mpr h)⟩

end MatchingBridges

section ComponentBridges

variable {V : Type u} [DecidableEq V]

/-- Component-support correspondence between `inducedCompFinsets G S` and Mathlib's
`(G.induce (S : Set V)).ConnectedComponent`. -/
theorem mem_inducedCompFinsets_iff_exists_connectedComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] (S K : Finset V) :
    K ∈ inducedCompFinsets G S ↔
      ∃ c : (G.induce (S : Set V)).ConnectedComponent, (K : Set V) = Subtype.val '' c.supp := by
  have hsupp_eq : ∀ (v : V) (hv : v ∈ S),
      ((iterInducedNbh G S S.card {v} : Finset V) : Set V) =
        Subtype.val '' ((G.induce (S : Set V)).connectedComponentMk ⟨v, hv⟩).supp := by
    intro v hv
    ext w
    simp only [Finset.mem_coe, Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor
    · intro hw
      have hwS : w ∈ S :=
        iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hv) hw
      have hreach := (mem_iterInducedNbh_iff_reachable G S hv hwS).mp hw
      exact ⟨⟨w, hwS⟩, SimpleGraph.ConnectedComponent.sound hreach.symm, rfl⟩
    · rintro ⟨⟨w, hwS⟩, hcc, rfl⟩
      have hreach := (SimpleGraph.ConnectedComponent.exact hcc).symm
      exact (mem_iterInducedNbh_iff_reachable G S hv hwS).mpr hreach
  constructor
  · intro hK
    rw [inducedCompFinsets, Finset.mem_image] at hK
    obtain ⟨v, hvS, rfl⟩ := hK
    exact ⟨(G.induce (S : Set V)).connectedComponentMk ⟨v, hvS⟩, hsupp_eq v hvS⟩
  · rintro ⟨c, hc⟩
    obtain ⟨⟨v, hvS⟩, rfl⟩ := c.exists_rep
    have hKeq : K = iterInducedNbh G S S.card {v} :=
      Finset.coe_injective (hc.trans (hsupp_eq v hvS).symm)
    rw [hKeq, inducedCompFinsets]
    exact Finset.mem_image.mpr ⟨v, hvS, rfl⟩

/-- Cardinality bridge between `inducedCompFinsets G S` and Mathlib's
`(G.induce (S : Set V)).ConnectedComponent`. -/
theorem card_inducedCompFinsets_eq_natCard_connectedComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (inducedCompFinsets G S).card = Nat.card (G.induce (S : Set V)).ConnectedComponent := by
  let φ : (G.induce (S : Set V)).ConnectedComponent →
      {K : Finset V // K ∈ inducedCompFinsets G S} :=
    SimpleGraph.ConnectedComponent.lift
      (fun x => ⟨iterInducedNbh G S S.card {x.val}, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩)
      (fun x y hxy _ => Subtype.ext <|
        (iterInducedNbh_eq_of_mem G S x.property
          ((mem_iterInducedNbh_iff_reachable G S x.property y.property).mpr ⟨hxy⟩)).symm)
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ hEq
      obtain ⟨x₁, rfl⟩ := c₁.exists_rep
      obtain ⟨x₂, rfl⟩ := c₂.exists_rep
      have hset : iterInducedNbh G S S.card {x₁.val} = iterInducedNbh G S S.card {x₂.val} :=
        congrArg Subtype.val hEq
      have hx2 : x₂.val ∈ iterInducedNbh G S S.card {x₁.val} := by
        rw [hset]
        exact subset_iterInducedNbh G S S.card {x₂.val} (Finset.mem_singleton_self x₂.val)
      exact SimpleGraph.ConnectedComponent.sound
        ((mem_iterInducedNbh_iff_reachable G S x₁.property x₂.property).mp hx2)
    · rintro ⟨K, hK⟩
      rw [inducedCompFinsets, Finset.mem_image] at hK
      obtain ⟨v, hvS, rfl⟩ := hK
      exact ⟨(G.induce (S : Set V)).connectedComponentMk ⟨v, hvS⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

end ComponentBridges

/-! ### Petersen's cubic matching theorem -/

section PetersenTheorem

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- In a `3`-regular finite simple graph, any odd vertex subset `K` disjoint from `A` whose external
neighbors all lie in `A` sends an odd number of cut edges to `A`. -/
private lemma odd_cut_card_of_cubic_odd_subset
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {K A : Finset V} (hdisj : Disjoint K A) (hodd : Odd K.card)
    (hadjA : ∀ u ∈ K, ∀ w : V, G.Adj u w → w ∉ K → w ∈ A) :
    Odd (G.edgeFinset.filter fun e => ∃ d ∈ K, ∃ a ∈ A, e = s(d, a)).card := by
  classical
  let GK := G.induce (K : Set V)
  have hdeg_split (x : ↥(K : Set V)) :
      G.degree x.val = GK.degree x + (A.filter fun a => G.Adj x.val a).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset x.val) (p := (· ∈ K))]
    congr 1
    · refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
        (fun w hw => (GK.mem_neighborFinset x ⟨w, (Finset.mem_filter.mp hw).2⟩).mpr
          ((G.mem_neighborFinset x.val w).mp (Finset.mem_filter.mp hw).1))
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y hy => ⟨y.val, Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset x.val y.val).mpr ((GK.mem_neighborFinset x y).mp hy),
            y.property⟩, Subtype.ext rfl⟩)
    · congr 1
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨hadj, hwK⟩ => ⟨hadjA x.val x.property w hadj hwK, hadj⟩,
        fun ⟨hwA, hadj⟩ => ⟨hadj, fun hwK => Finset.disjoint_left.mp hdisj hwK hwA⟩⟩
  have hcut_eq : (G.edgeFinset.filter fun e => ∃ d ∈ K, ∃ a ∈ A, e = s(d, a)).card =
      ∑ x : ↥(K : Set V), (A.filter fun a => G.Adj x.val a).card := by
    have hbiU : (G.edgeFinset.filter fun e => ∃ d ∈ K, ∃ a ∈ A, e = s(d, a)) =
        Finset.univ.biUnion fun x : ↥(K : Set V) =>
          (A.filter fun a => G.Adj x.val a).image fun a => s(x.val, a) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨heG, d, hdK, a, haA, rfl⟩
        exact ⟨⟨d, hdK⟩, a, ⟨haA, SimpleGraph.mem_edgeFinset.mp heG⟩, rfl⟩
      · rintro ⟨x, a, ⟨haA, hadj⟩, rfl⟩
        exact ⟨SimpleGraph.mem_edgeFinset.mpr hadj, x.val, x.property, a, haA, rfl⟩
    rw [hbiU, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ fun a₁ a₂ h => ?_
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      refine Finset.disjoint_left.mpr fun _ h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, ha₂, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨_, hx⟩
      · exact hne (Subtype.ext hx.symm)
      · exact Finset.disjoint_left.mp hdisj x₁.property (hx ▸ (Finset.mem_filter.mp ha₂).1)
  have htot : 3 * K.card = 2 * GK.edgeFinset.card +
      (G.edgeFinset.filter fun e => ∃ d ∈ K, ∃ a ∈ A, e = s(d, a)).card := by
    have h1 : ∑ x : ↥(K : Set V), G.degree x.val = 3 * K.card := by
      rw [Finset.sum_congr rfl fun x _ => hreg x.val, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, Nat.mul_comm,
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe]
    rw [← h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges GK, hcut_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hdeg_split x
  obtain ⟨q, hq⟩ := hodd
  exact ⟨3 * q + 1 - GK.edgeFinset.card, by omega⟩

/-- **Petersen's `≤ 2`-bridge theorem** (Petersen 1891; exact locators not verified offline):
every finite `3`-regular simple graph with at most `2` bridges has a perfect matching. -/
theorem petersen_perfectMatching_of_bridges_le_two
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ B : Finset (Sym2 V), B ⊆ G.edgeFinset → (∀ e ∈ B, G.IsBridge e) → B.card ≤ 2) :
    ∃ M : Finset (Sym2 V), IsPerfEdgeMatching G M := by
  classical
  obtain ⟨M, hM⟩ := exists_isMaxEdgeMatching G
  by_cases hperf : 2 * maxMatchingSize G = Fintype.card V
  · exact ⟨M, (isPerfEdgeMatching_iff_two_mul_card hM.left).mpr (by rw [hM.right, hperf])⟩
  exfalso
  have hle_V : 2 * maxMatchingSize G ≤ Fintype.card V := by
    rw [← hM.right, ← matchedFinset_card_eq_two_mul hM.left, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have ⟨⟨hdisjDA, _, _, huniv, hnoDC⟩, hFC, _, hTB⟩ := edmonds_gallai_decomposition G
  have hevenV : Even (Fintype.card V) := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
    rw [Finset.sum_congr rfl fun v _ => hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.mul_comm] at hsum
    exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩
  set t := (inducedCompFinsets G (gallaiD G)).card
  set aCard := (gallaiA G).card
  have hdiff2 : aCard + 2 ≤ t := by obtain ⟨q, hq⟩ := hevenV; omega
  let cutE (K : Finset V) : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e => ∃ d ∈ K, ∃ a ∈ gallaiA G, e = s(d, a)
  have hK_adj_A (K : Finset V) (hK : K ∈ inducedCompFinsets G (gallaiD G))
      (u : V) (hu : u ∈ K) (w : V) (hadj : G.Adj u w) (hwK : w ∉ K) : w ∈ gallaiA G := by
    have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hw_u : w ∈ gallaiD G ∪ gallaiA G ∪ gallaiC G := huniv ▸ Finset.mem_univ w
    rcases Finset.mem_union.mp hw_u with hwDA | hwC
    · rcases Finset.mem_union.mp hwDA with hwD | hwA
      · exact False.elim (hwK (hKprops.closed u hu w hwD hadj))
      · exact hwA
    · exact False.elim (hnoDC u (hKprops.subset hu) w hwC hadj)
  have hcut_odd (K : Finset V) (hK : K ∈ inducedCompFinsets G (gallaiD G)) : Odd (cutE K).card :=
    odd_cut_card_of_cubic_odd_subset G hreg
      (Disjoint.mono_left (mem_inducedCompFinsets_props G (gallaiD G) hK).subset hdisjDA)
      (hFC K hK).right (hK_adj_A K hK)
  have hbridge_of_one (K : Finset V) (hK : K ∈ inducedCompFinsets G (gallaiD G))
      (e : Sym2 V) (hcut : cutE K = {e}) : G.IsBridge e := by
    obtain ⟨_, d, hdK, a, haA, rfl⟩ := Finset.mem_filter.mp (hcut ▸ Finset.mem_singleton_self e)
    have ha_notK : a ∉ K := fun haK => Finset.disjoint_left.mp hdisjDA
      ((mem_inducedCompFinsets_props G (gallaiD G) hK).subset haK) haA
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    refine ha_notK (imp_of_adj hreach (P := (· ∈ K)) (fun u v hadj huK => by_contra fun hvK => ?_)
      hdK)
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact hadj.2 (Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp (hcut ▸ Finset.mem_filter.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr hadj.1, u, huK, v, hK_adj_A K hK u huK v hadj.1 hvK, rfl⟩)))
  have hcutE_disj : (inducedCompFinsets G (gallaiD G) : Set (Finset V)).PairwiseDisjoint cutE := by
    intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint _ _
    refine Finset.disjoint_left.mpr fun _ h1 h2 => ?_
    obtain ⟨d₁, hd₁, _, _, rfl⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨d₂, hd₂, a₂, ha₂, heq⟩ := (Finset.mem_filter.mp h2).2
    rcases Sym2.eq_iff.mp heq with ⟨hd_eq, _⟩ | ⟨hda, _⟩
    · exact Finset.disjoint_left.mp
        (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne) hd₁ (hd_eq ▸ hd₂)
    · exact Finset.disjoint_left.mp hdisjDA
        ((mem_inducedCompFinsets_props G (gallaiD G) hK₁).subset hd₁) (hda ▸ ha₂)
  let S₁ := (inducedCompFinsets G (gallaiD G)).filter fun K => (cutE K).card = 1
  have hS1_le : S₁.card ≤ 2 := by
    let B : Finset (Sym2 V) := S₁.biUnion cutE
    have hB_card : B.card = S₁.card := by
      rw [Finset.card_biUnion (hcutE_disj.subset (Finset.filter_subset ..)),
        Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2, Finset.sum_const,
        smul_eq_mul, mul_one]
    rw [← hB_card]
    refine hbr B (fun _ he => (Finset.mem_filter.mp (Finset.mem_biUnion.mp he).choose_spec.2).1)
      fun e he => ?_
    obtain ⟨K, hKS1, heK⟩ := Finset.mem_biUnion.mp he
    exact hbridge_of_one K (Finset.mem_filter.mp hKS1).1 e
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨heK, fun e' he' =>
        Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp hKS1).2) e' he' e heK⟩)
  have hsum_lb : 3 * t ≤ (∑ K ∈ inducedCompFinsets G (gallaiD G), (cutE K).card) + 2 * S₁.card := by
    have hpt : ∀ K ∈ inducedCompFinsets G (gallaiD G),
        3 ≤ (cutE K).card + if K ∈ S₁ then 2 else 0 := fun K hK => by
      obtain ⟨q, hq⟩ := hcut_odd K hK
      split_ifs with h1
      · omega
      · have : (cutE K).card ≠ 1 := fun h => h1 (Finset.mem_filter.mpr ⟨hK, h⟩)
        omega
    calc
      3 * t = ∑ _K ∈ inducedCompFinsets G (gallaiD G), 3 := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ K ∈ inducedCompFinsets G (gallaiD G), ((cutE K).card + if K ∈ S₁ then 2 else 0) :=
            Finset.sum_le_sum hpt
      _ = (∑ K ∈ inducedCompFinsets G (gallaiD G), (cutE K).card) + 2 * S₁.card := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr (Finset.filter_subset ..), Finset.sum_const, smul_eq_mul,
              Nat.mul_comm]
  have hsum_ub : ∑ K ∈ inducedCompFinsets G (gallaiD G), (cutE K).card ≤ 3 * aCard := by
    rw [← Finset.card_biUnion hcutE_disj]
    have hsub : (inducedCompFinsets G (gallaiD G)).biUnion cutE ⊆
        (gallaiA G).biUnion fun a => (G.neighborFinset a).image fun w => s(a, w) := fun _ he => by
      obtain ⟨_, _, heK⟩ := Finset.mem_biUnion.mp he
      obtain ⟨heG, d, _, a, haA, rfl⟩ := Finset.mem_filter.mp heK
      exact Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_image.mpr
        ⟨d, (G.mem_neighborFinset a d).mpr (SimpleGraph.mem_edgeFinset.mp heG).symm, Sym2.eq_swap⟩⟩
    calc
      ((inducedCompFinsets G (gallaiD G)).biUnion cutE).card
          ≤ ((gallaiA G).biUnion fun a => (G.neighborFinset a).image fun w => s(a, w)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ a ∈ gallaiA G, ((G.neighborFinset a).image fun w => s(a, w)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ a ∈ gallaiA G, (G.neighborFinset a).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = 3 * aCard := by
            rw [Finset.sum_congr rfl fun a _ =>
                (G.card_neighborFinset_eq_degree (v := a)).trans (hreg a),
              Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  omega

/-- **Petersen's theorem** (Petersen 1891): every finite bridgeless `3`-regular simple graph has a
perfect matching. -/
theorem petersen_perfectMatching_of_bridgeless
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ M : Finset (Sym2 V), IsPerfEdgeMatching G M :=
  petersen_perfectMatching_of_bridges_le_two G hreg fun B hsub hB => by
    have hB0 : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
      hbr e (SimpleGraph.mem_edgeFinset.mp (hsub he)) (hB e he)
    rw [hB0, Finset.card_empty]
    exact Nat.zero_le 2

end PetersenTheorem

/-! ### Sylvester's 16-vertex 3-bridge cubic sharpness graph -/

section SylvesterSharpness

/-- Sylvester's `16`-vertex `3`-bridge cubic graph: hub `0` joined to `1, 6, 11` of three
`5`-vertex subdivided-`K_4` lobes `{b, b + 1, b + 2, b + 3, b + 4}` (`b ∈ {1, 6, 11}`). -/
@[expose] def sylvesterThreeBridgeCubicGraph : SimpleGraph (Fin 16) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 6 ∨ v.val = 11)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 6 ∨ u.val = 11)) ∨
    (1 ≤ u.val ∧ 1 ≤ v.val ∧ (u.val - 1) / 5 = (v.val - 1) / 5 ∧ u ≠ v ∧
      let a := (u.val - 1) % 5
      let b := (v.val - 1) % 5
      (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
        (1 ≤ a ∧ 1 ≤ b ∧ ¬ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))))
  symm := ⟨fun _ _ h => by
    rcases h with h | h | ⟨hu, hv, hq, hne, hl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · refine Or.inr (Or.inr ⟨hv, hu, hq.symm, hne.symm, ?_⟩)
      rcases hl with hl | hl | ⟨ha, hb, hnot⟩
      · exact Or.inr (Or.inl hl)
      · exact Or.inl hl
      · refine Or.inr (Or.inr ⟨hb, ha, fun hpair => hnot ?_⟩)
        rcases hpair with hpair | hpair
        · exact Or.inr ⟨hpair.right, hpair.left⟩
        · exact Or.inl ⟨hpair.right, hpair.left⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h0, hv⟩ | ⟨h0, hu⟩ | ⟨_, _, _, hne, _⟩
    · omega
    · omega
    · exact hne rfl⟩

instance instDecidableRelSylvesterThreeBridgeCubicGraphAdj :
    DecidableRel sylvesterThreeBridgeCubicGraph.Adj :=
  fun _ _ => by
    unfold sylvesterThreeBridgeCubicGraph
    dsimp only
    infer_instance

private def sylvesterLobePred (a c : Fin 5) : Prop :=
  (a.val = 0 ∧ (c.val = 1 ∨ c.val = 2)) ∨ (c.val = 0 ∧ (a.val = 1 ∨ a.val = 2)) ∨
    (a ≠ c ∧ 1 ≤ a.val ∧ 1 ≤ c.val ∧ ¬ ((a.val = 1 ∧ c.val = 2) ∨ (a.val = 2 ∧ c.val = 1)))

private instance : DecidableRel sylvesterLobePred :=
  fun _ _ => by
    unfold sylvesterLobePred
    infer_instance

private def sylvesterLobeVert (q : Fin 3) (r : Fin 5) : Fin 16 :=
  ⟨q.val * 5 + 1 + r.val, by
    have hq := q.isLt
    have hr := r.isLt
    omega⟩

private lemma sylvesterLobeVert_adj (q : Fin 3) (a c : Fin 5) (hcond : sylvesterLobePred a c) :
    sylvesterThreeBridgeCubicGraph.Adj (sylvesterLobeVert q a) (sylvesterLobeVert q c) := by
  have hq := q.isLt
  have ha := a.isLt
  have hc := c.isLt
  have hmod_a : (q.val * 5 + 1 + a.val - 1) % 5 = a.val := by omega
  have hmod_c : (q.val * 5 + 1 + c.val - 1) % 5 = c.val := by omega
  have hne_ac : a ≠ c := by
    rcases hcond with ⟨h0, h1 | h1⟩ | ⟨h0, h1 | h1⟩ | ⟨hne, _⟩
    · intro h
      rw [h] at h0
      omega
    · intro h
      rw [h] at h0
      omega
    · intro h
      rw [h] at h1
      omega
    · intro h
      rw [h] at h1
      omega
    · exact hne
  have hne_v : sylvesterLobeVert q a ≠ sylvesterLobeVert q c := by
    intro h
    apply hne_ac
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only [sylvesterLobeVert] at hv
    omega
  refine Or.inr (Or.inr ⟨?_, ?_, ?_, hne_v, ?_⟩)
  · dsimp only [sylvesterLobeVert]
    omega
  · dsimp only [sylvesterLobeVert]
    omega
  · dsimp only [sylvesterLobeVert]
    omega
  · dsimp only [sylvesterLobeVert]
    rw [hmod_a, hmod_c]
    rcases hcond with h | h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The exact bridge set of `sylvesterThreeBridgeCubicGraph` is `{s(0, 1), s(0, 6), s(0, 11)}`. -/
private lemma sylvesterThreeBridgeCubicGraph_isBridge_iff
    (hconn : sylvesterThreeBridgeCubicGraph.Connected) (e : Sym2 (Fin 16)) :
    sylvesterThreeBridgeCubicGraph.IsBridge e ↔
      e ∈ ({s(0, 1), s(0, 6), s(0, 11)} : Finset (Sym2 (Fin 16))) := by
  let B : Finset (Sym2 (Fin 16)) := {s(0, 1), s(0, 6), s(0, 11)}
  induction e using Sym2.ind with
  | _ u v =>
    have hbr_spoke (b : Fin 16) (hb : b = 1 ∨ b = 6 ∨ b = 11) :
        sylvesterThreeBridgeCubicGraph.IsBridge s(0, b) := by
      rw [SimpleGraph.isBridge_iff]
      intro hreach
      let L : Finset (Fin 16) := Finset.univ.filter fun x =>
        1 ≤ x.val ∧ (x.val - 1) / 5 = (b.val - 1) / 5
      have h0notL : (0 : Fin 16) ∉ L := fun h => by
        have := (Finset.mem_filter.mp h).2.1
        omega
      have hbL : b ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rcases hb with rfl | rfl | rfl <;> decide, rfl⟩
      refine imp_of_adj hreach (P := (· ∉ L)) (fun x1 x2 hadj hx1 hx2 => ?_) h0notL hbL
      rw [SimpleGraph.deleteEdges_adj] at hadj
      have hx2L := (Finset.mem_filter.mp hx2).2
      rcases hadj.1 with ⟨hx1_0, hx2_hub⟩ | ⟨hx2_0, _⟩ | ⟨hx1_1, _, hq, _, _⟩
      · have hmod (z : Fin 16) (hz : z.val = 1 ∨ z.val = 6 ∨ z.val = 11) :
            z.val = 5 * ((z.val - 1) / 5) + 1 := by
          rcases hz with h | h | h <;> simp [h]
        have hbval : b.val = 1 ∨ b.val = 6 ∨ b.val = 11 := by
          rcases hb with rfl | rfl | rfl <;> simp
        have hx2_eq : x2 = b := Fin.ext (by rw [hmod x2 hx2_hub, hmod b hbval, hx2L.2])
        exact hadj.2 (Set.mem_singleton_iff.mpr (by rw [(Fin.ext hx1_0 : x1 = 0), hx2_eq]))
      · omega
      · exact hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1_1, hq.trans hx2L.2⟩)
    have hnot_br_lobe (x y : Fin 16) (hxy : sylvesterThreeBridgeCubicGraph.Adj x y)
        (hnotB : s(x, y) ∉ B) : ¬ sylvesterThreeBridgeCubicGraph.IsBridge s(x, y) := by
      intro hbr_xy
      rw [SimpleGraph.isBridge_iff] at hbr_xy
      have h0_mem (z : Fin 16) (hz : z.val = 1 ∨ z.val = 6 ∨ z.val = 11) : s(0, z) ∈ B := by
        rcases hz with h | h | h
        · rw [(Fin.ext h : z = 1)]
          simp [B]
        · rw [(Fin.ext h : z = 6)]
          simp [B]
        · rw [(Fin.ext h : z = 11)]
          simp [B]
      have hne0 : x ≠ 0 ∧ y ≠ 0 := ⟨fun hx0 => by
        subst hx0
        rcases hxy with ⟨_, hz⟩ | ⟨h0, _⟩ | ⟨h1, _⟩
        · exact hnotB (h0_mem y hz)
        · omega
        · omega,
      fun hy0 => by
        subst hy0
        rcases hxy with ⟨h0, _⟩ | ⟨_, hz⟩ | ⟨_, h1, _⟩
        · omega
        · exact hnotB (Sym2.eq_swap ▸ h0_mem x hz)
        · omega⟩
      rcases hxy with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨hx1, hy1, hq, hne_xy, hl⟩
      · exact hne0.1 (Fin.ext h0)
      · exact hne0.2 (Fin.ext h0)
      have hxlt := x.isLt
      have hylt := y.isLt
      let q : Fin 3 := ⟨(x.val - 1) / 5, by clear hl; omega⟩
      let a : Fin 5 := ⟨(x.val - 1) % 5, Nat.mod_lt _ (by decide)⟩
      let c : Fin 5 := ⟨(y.val - 1) % 5, Nat.mod_lt _ (by decide)⟩
      have hxa : x = sylvesterLobeVert q a := Fin.ext (by
        clear hl
        dsimp [sylvesterLobeVert, q, a]
        omega)
      have hyc : y = sylvesterLobeVert q c := Fin.ext (by
        clear hl
        dsimp [sylvesterLobeVert, q, c]
        omega)
      have hne_ac : a ≠ c := fun h => hne_xy (by rw [hxa, hyc, h])
      have hv_inj : Function.Injective (sylvesterLobeVert q) := fun r1 r2 h => Fin.ext (by
        clear hl
        have := congrArg Fin.val h
        dsimp [sylvesterLobeVert] at this
        omega)
      have hstep (r1 r2 : Fin 5)
          (hadj : sylvesterThreeBridgeCubicGraph.Adj (sylvesterLobeVert q r1)
            (sylvesterLobeVert q r2)) (hne : s(r1, r2) ≠ s(a, c)) :
          (sylvesterThreeBridgeCubicGraph.deleteEdges {s(x, y)}).Reachable
            (sylvesterLobeVert q r1) (sylvesterLobeVert q r2) :=
        SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun heq =>
          hne (Sym2.map.injective hv_inj (by
            have h := Set.mem_singleton_iff.mp heq
            rwa [hxa, hyc] at h))⟩)
      have hbypass (a0 c0 : Fin 5) (hlt : a0.val < c0.val) (hadj0 : sylvesterLobePred a0 c0)
          (hst : ∀ r1 r2 : Fin 5,
            sylvesterThreeBridgeCubicGraph.Adj (sylvesterLobeVert q r1) (sylvesterLobeVert q r2) →
            s(r1, r2) ≠ s(a0, c0) →
            (sylvesterThreeBridgeCubicGraph.deleteEdges {s(x, y)}).Reachable
              (sylvesterLobeVert q r1) (sylvesterLobeVert q r2)) :
          (sylvesterThreeBridgeCubicGraph.deleteEdges {s(x, y)}).Reachable
            (sylvesterLobeVert q a0) (sylvesterLobeVert q c0) := by
        have h01 := sylvesterLobeVert_adj q 0 1 (by decide)
        have h02 := sylvesterLobeVert_adj q 0 2 (by decide)
        have h13 := sylvesterLobeVert_adj q 1 3 (by decide)
        have h14 := sylvesterLobeVert_adj q 1 4 (by decide)
        have h23 := sylvesterLobeVert_adj q 2 3 (by decide)
        have h24 := sylvesterLobeVert_adj q 2 4 (by decide)
        have h34 := sylvesterLobeVert_adj q 3 4 (by decide)
        have hcases := (by decide : ∀ a0 c0 : Fin 5, a0.val < c0.val → sylvesterLobePred a0 c0 →
          (a0 = 0 ∧ c0 = 1) ∨ (a0 = 0 ∧ c0 = 2) ∨ (a0 = 1 ∧ c0 = 3) ∨
          (a0 = 1 ∧ c0 = 4) ∨ (a0 = 2 ∧ c0 = 3) ∨ (a0 = 2 ∧ c0 = 4) ∨ (a0 = 3 ∧ c0 = 4))
          a0 c0 hlt hadj0
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ((hst 0 2 h02 (by decide)).trans (hst 2 3 h23 (by decide))).trans
            (hst 3 1 h13.symm (by decide))
        · exact ((hst 0 1 h01 (by decide)).trans (hst 1 3 h13 (by decide))).trans
            (hst 3 2 h23.symm (by decide))
        · exact (hst 1 4 h14 (by decide)).trans (hst 4 3 h34.symm (by decide))
        · exact (hst 1 3 h13 (by decide)).trans (hst 3 4 h34 (by decide))
        · exact (hst 2 4 h24 (by decide)).trans (hst 4 3 h34.symm (by decide))
        · exact (hst 2 3 h23 (by decide)).trans (hst 3 4 h34 (by decide))
        · exact (hst 3 1 h13.symm (by decide)).trans (hst 1 4 h14 (by decide))
      have hadj_ac : sylvesterLobePred a c := by
        rcases hl with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hne_ac, h⟩)
      have hreach : (sylvesterThreeBridgeCubicGraph.deleteEdges {s(x, y)}).Reachable
          (sylvesterLobeVert q a) (sylvesterLobeVert q c) := by
        rcases lt_or_gt_of_ne (fun h => hne_ac (Fin.ext h)) with hlt | hgt
        · exact hbypass a c hlt hadj_ac hstep
        · refine (hbypass c a hgt ?_ fun r1 r2 hadj hne =>
            hstep r1 r2 hadj (fun h => hne (h.trans Sym2.eq_swap))).symm
          rcases hadj_ac with h | h | ⟨hne, ha, hc, hnot⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨hne.symm, hc, ha, fun hpair =>
              hnot (hpair.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
                (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩)
      rw [← hxa, ← hyc] at hreach
      exact hbr_xy hreach
    constructor
    · intro hbr_uv
      by_contra hnotB
      by_cases hadj : sylvesterThreeBridgeCubicGraph.Adj u v
      · exact hnot_br_lobe u v hadj hnotB hbr_uv
      · have hdelEq : sylvesterThreeBridgeCubicGraph.deleteEdges {s(u, v)} =
            sylvesterThreeBridgeCubicGraph := by
          ext x y
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨fun h => h.1, fun h => ⟨h, fun heq => ?_⟩⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj h
          · exact hadj h.symm
        rw [SimpleGraph.isBridge_iff, hdelEq] at hbr_uv
        exact hbr_uv (hconn u v)
    · intro hmemB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemB
      rcases hmemB with h | h | h
      · exact h ▸ hbr_spoke 1 (Or.inl rfl)
      · exact h ▸ hbr_spoke 6 (Or.inr (Or.inl rfl))
      · exact h ▸ hbr_spoke 11 (Or.inr (Or.inr rfl))

/-- `sylvesterThreeBridgeCubicGraph` has maximum matching size exactly `7`: an explicit `7`-matching
meets the Tutte–Berge upper bound from deleting the hub `0` to expose three `5`-vertex lobes. -/
private lemma sylvesterThreeBridgeCubicGraph_maxMatchingSize :
    maxMatchingSize sylvesterThreeBridgeCubicGraph = 7 := by
  let M7 : Finset (Sym2 (Fin 16)) :=
    {s(0, 1), s(2, 4), s(3, 5), s(6, 7), s(8, 9), s(11, 12), s(13, 14)}
  have hM7_sub : M7 ⊆ sylvesterThreeBridgeCubicGraph.edgeFinset := fun e he => by
    simp only [M7, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact SimpleGraph.mem_edgeFinset.mpr (by decide)
  have hM7_disj : ∀ e₁ ∈ M7, ∀ e₂ ∈ M7, e₁ ≠ e₂ → ∀ v : Fin 16, ¬ (v ∈ e₁ ∧ v ∈ e₂) := by
    let edgeOf : Fin 16 → Sym2 (Fin 16) := fun v =>
      match v.val with
      | 0 | 1 => s(0, 1)
      | 2 | 4 => s(2, 4)
      | 3 | 5 => s(3, 5)
      | 6 | 7 => s(6, 7)
      | 8 | 9 => s(8, 9)
      | 11 | 12 => s(11, 12)
      | 13 | 14 => s(13, 14)
      | _ => s(0, 0)
    have hedgeOf : ∀ e ∈ M7, ∀ v ∈ e, edgeOf v = e := fun e he v hv => by
      simp only [M7, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rfl)
    intro e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
    exact hne ((hedgeOf e₁ h1 v hv1).symm.trans (hedgeOf e₂ h2 v hv2))
  have hge7 : 7 ≤ maxMatchingSize sylvesterThreeBridgeCubicGraph := by
    have hM7_card : M7.card = 7 := by decide
    rw [← hM7_card]
    exact matching_card_le_max sylvesterThreeBridgeCubicGraph ⟨hM7_sub, hM7_disj⟩
  have hle7 : maxMatchingSize sylvesterThreeBridgeCubicGraph ≤ 7 := by
    obtain ⟨M, hM⟩ := exists_isMaxEdgeMatching sylvesterThreeBridgeCubicGraph
    rw [← hM.right]
    let L (q : Fin 3) : Finset (Fin 16) :=
      Finset.univ.filter fun v => 1 ≤ v.val ∧ (v.val - 1) / 5 = q.val
    have hL_card (q : Fin 3) : (L q).card = 5 := by fin_cases q <;> decide
    have hL_unm (q : Fin 3) (hno0 : ∀ v ∈ L q, s(0, v) ∉ M) :
        ∃ u ∈ L q, u ∉ matchedFinset M := by
      by_contra hall
      push Not at hall
      let Mq := M.filter fun e => ∀ w ∈ e, w ∈ L q
      have hcov : matchedFinset Mq = L q := by
        ext v
        simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Mq]
        refine ⟨fun ⟨_, ⟨_, hall'⟩, hve⟩ => hall' v hve, fun hvL => ?_⟩
        obtain ⟨e, heM, hve⟩ := (Finset.mem_filter.mp (hall v hvL)).2
        induction e using Sym2.ind with
        | _ x y =>
          have hxy := SimpleGraph.mem_edgeFinset.mp (hM.left.left heM)
          have ⟨w, hvwM, hvw⟩ : ∃ w : Fin 16, s(v, w) ∈ M ∧
              sylvesterThreeBridgeCubicGraph.Adj v w := by
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact ⟨y, heM, hxy⟩
            · exact ⟨x, Sym2.eq_swap ▸ heM, hxy.symm⟩
          have hvL' := (Finset.mem_filter.mp hvL).2
          have hwL : w ∈ L q := by
            rcases hvw with ⟨h0, _⟩ | ⟨hw0, _⟩ | ⟨_, hw1, hq_eq, _, _⟩
            · omega
            · exact False.elim (hno0 v hvL (by
                rw [(Fin.ext hw0 : w = 0), Sym2.eq_swap] at hvwM
                exact hvwM))
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hq_eq.symm.trans hvL'.2⟩
          refine ⟨s(v, w), ⟨hvwM, fun z hz => ?_⟩, Sym2.mem_mk_left v w⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hvL
          · exact hwL
      have hMq_m : IsEdgeMatching sylvesterThreeBridgeCubicGraph Mq :=
        edgeMatching_subset hM.left (Finset.filter_subset ..)
      have h2 := matchedFinset_card_eq_two_mul hMq_m
      rw [hcov, hL_card q] at h2
      omega
    let hit := (Finset.univ : Finset (Fin 3)).filter fun q => ∃ v ∈ L q, s(0, v) ∈ M
    have hhit_le : hit.card ≤ 1 := Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => by
      obtain ⟨v₁, hv₁, hm₁⟩ := (Finset.mem_filter.mp hq₁).2
      obtain ⟨v₂, hv₂, hm₂⟩ := (Finset.mem_filter.mp hq₂).2
      have hv_eq : v₁ = v₂ := edgeMatching_eq_of_mk_mem hM.left hm₁ hm₂
      subst hv_eq
      exact Fin.ext ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
    let miss := (Finset.univ : Finset (Fin 3)) \ hit
    have hmiss_card : 2 ≤ miss.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hit)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      change 2 ≤ ((Finset.univ : Finset (Fin 3)) \ hit).card
      omega
    have hunm_ge2 : 2 ≤ (Finset.univ \ matchedFinset M).card := by
      have hdisj : (miss : Set (Fin 3)).PairwiseDisjoint fun q => L q \ matchedFinset M := by
        intro q₁ _ q₂ _ hne
        change Disjoint _ _
        refine Finset.disjoint_left.mpr fun v h1 h2 => hne (Fin.ext ?_)
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.2
      calc
        2 ≤ miss.card := hmiss_card
        _ = ∑ _q ∈ miss, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ q ∈ miss, (L q \ matchedFinset M).card := Finset.sum_le_sum fun q hq => by
              obtain ⟨u, huL, huM⟩ := hL_unm q fun v hv hm =>
                (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ q, v, hv, hm⟩)
              exact Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huL, huM⟩⟩
        _ = (miss.biUnion fun q => L q \ matchedFinset M).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ \ matchedFinset M).card := Finset.card_le_card fun v hv => by
              obtain ⟨_, _, hvq⟩ := Finset.mem_biUnion.mp hv
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hvq).2⟩
    have hMcard := matchedFinset_card_eq_two_mul hM.left
    finset_card [matchedFinset M]
  exact le_antisymm hle7 hge7

/-- **Exact `3`-bridge sharpness of Petersen's (1891) theorem:** `sylvesterThreeBridgeCubicGraph`
is `3`-regular, connected, has exactly `3` bridges, has `maxMatchingSize = 7`, and admits no
perfect matching. -/
theorem sylvesterThreeBridgeCubicGraph_no_perfectMatching :
    sylvesterThreeBridgeCubicGraph.IsRegularOfDegree 3 ∧
      sylvesterThreeBridgeCubicGraph.Connected ∧
      (∃ B : Finset (Sym2 (Fin 16)), B.card = 3 ∧
        ∀ e : Sym2 (Fin 16), sylvesterThreeBridgeCubicGraph.IsBridge e ↔ e ∈ B) ∧
      maxMatchingSize sylvesterThreeBridgeCubicGraph = 7 ∧
      ¬ ∃ M, IsPerfEdgeMatching sylvesterThreeBridgeCubicGraph M := by
  have hreg : sylvesterThreeBridgeCubicGraph.IsRegularOfDegree 3 := fun v => by
    fin_cases v <;> decide
  have hconn : sylvesterThreeBridgeCubicGraph.Connected := by
    have h0 (v : Fin 16) : sylvesterThreeBridgeCubicGraph.Reachable 0 v := by
      by_cases hv0 : v = 0
      · subst hv0
        exact SimpleGraph.Reachable.refl 0
      have hvlt := v.isLt
      have hvpos : 1 ≤ v.val := Nat.pos_of_ne_zero fun h => hv0 (Fin.ext h)
      let q : Fin 3 := ⟨(v.val - 1) / 5, by omega⟩
      let r : Fin 5 := ⟨(v.val - 1) % 5, Nat.mod_lt _ (by decide)⟩
      rw [(Fin.ext (by dsimp [sylvesterLobeVert, q, r]; omega) : v = sylvesterLobeVert q r)]
      have h0_lv0 : sylvesterThreeBridgeCubicGraph.Reachable 0 (sylvesterLobeVert q 0) :=
        SimpleGraph.Adj.reachable
          (Or.inl ⟨rfl, by dsimp [sylvesterLobeVert]; have := q.isLt; omega⟩)
      have h01 :=
        h0_lv0.trans (SimpleGraph.Adj.reachable (sylvesterLobeVert_adj q 0 1 (by decide)))
      have hreach_r : ∀ r0 : Fin 5,
          sylvesterThreeBridgeCubicGraph.Reachable 0 (sylvesterLobeVert q r0) := fun r0 => by
        fin_cases r0
        · exact h0_lv0
        · exact h01
        · exact h0_lv0.trans
            (SimpleGraph.Adj.reachable (sylvesterLobeVert_adj q 0 2 (by decide)))
        · exact h01.trans (SimpleGraph.Adj.reachable (sylvesterLobeVert_adj q 1 3 (by decide)))
        · exact h01.trans (SimpleGraph.Adj.reachable (sylvesterLobeVert_adj q 1 4 (by decide)))
      exact hreach_r r
    exact { preconnected := fun u v => (h0 u).symm.trans (h0 v), nonempty := ⟨0⟩ }
  have hnu7 := sylvesterThreeBridgeCubicGraph_maxMatchingSize
  refine ⟨hreg, hconn, ⟨{s(0, 1), s(0, 6), s(0, 11)}, by decide,
    sylvesterThreeBridgeCubicGraph_isBridge_iff hconn⟩, hnu7, ?_⟩
  rintro ⟨M, hM⟩
  have h2 := (isPerfEdgeMatching_iff_two_mul_card hM.left).mp hM
  rw [Fintype.card_fin] at h2
  have hle := matching_card_le_max sylvesterThreeBridgeCubicGraph hM.left
  omega

end SylvesterSharpness

end Cslib.Combinatorics.HamiltonianAndGallai
