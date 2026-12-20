/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Tutte
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Matching estimates under vertex deletion

Deleting a set of vertices destroys at most one matched edge per deletion. In the remaining
graph, assign one unit to each component in a given set, two more to each odd component,
and allow two units of slack for each isolate. We can cover this total by retaining at most
three vertices per component in the given set and at most two elsewhere. These two estimates
let us apply Tutte–Berge to the crossing graph of a subcube partition.

## Main results

* `Cslib.ForMathlib.SimpleGraph.ncard_isolated_univ` preserves isolated vertex count under full-set
  induction.
* `Cslib.ForMathlib.SimpleGraph.isolated_supp_eq` characterizes the component of an isolated vertex.
* `Cslib.ForMathlib.SimpleGraph.Subgraph.IsMatching.exists_subset_compl` retains a large matching.
* `Cslib.ForMathlib.SimpleGraph.exists_small_components_subset` retains a large subset with small
  components.
-/

public section

open SimpleGraph Finset

namespace Cslib.ForMathlib.SimpleGraph

/-- Restricting to the full vertex set leaves the number of isolated vertices unchanged. -/
theorem ncard_isolated_univ {V : Type*} (G : SimpleGraph V) :
    {i | (G.induce Set.univ).IsIsolated i}.ncard = {i | G.IsIsolated i}.ncard := by
  apply Set.ncard_congr (fun i _ => i.val)
  · exact fun i hi j => hi ⟨j, trivial⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun i hi => ⟨⟨i, trivial⟩, fun j => hi j, rfl⟩

/-- The component of an isolated vertex consists just of that vertex. -/
theorem isolated_supp_eq {V : Type*} {G : SimpleGraph V} {i : V} (hi : G.IsIsolated i) :
    (G.connectedComponentMk i).supp = {i} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, ?_⟩
  intro j hj
  by_contra hne
  obtain ⟨k, hk⟩ := (SimpleGraph.ConnectedComponent.exact hj).nonempty_neighborSet_right hne
  exact hi k hk

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Removing a vertex set destroys at most one edge of a matching per removed vertex. -/
theorem Subgraph.IsMatching.exists_subset_compl {M : G.Subgraph} (h : M.IsMatching) (S : Set V) :
    ∃ N : G.Subgraph, N.IsMatching ∧ N.verts ⊆ Sᶜ ∧
      M.edgeSet.ncard ≤ N.edgeSet.ncard + S.ncard := by
  classical
  let N : G.Subgraph :=
    { verts := {x | x ∉ S ∧ ∃ y ∉ S, M.Adj x y}
      Adj := fun x y => x ∉ S ∧ y ∉ S ∧ M.Adj x y
      adj_sub := fun hxy => M.adj_sub hxy.2.2
      edge_vert := fun hxy => ⟨hxy.1, _, hxy.2⟩
      symm := ⟨fun _ _ hxy => ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩⟩ }
  have hn : N.IsMatching := by
    rintro v ⟨hv, w, hw, ha⟩
    exact ⟨w, ⟨hv, hw, ha⟩, fun y hy => h.eq_of_adj_left hy.2.2 ha⟩
  refine ⟨N, hn, fun _ hx => hx.1, ?_⟩
  -- A covered vertex lost outside S has its unique partner in S.
  let partner (x : V) := if hx : x ∈ M.verts then (h hx).exists.choose else x
  have hsub : M.verts ⊆ N.verts ∪ (S ∪ partner '' S) := by
    intro x hx
    by_cases hxs : x ∈ S
    · exact Or.inr (Or.inl hxs)
    obtain ⟨y, hy, -⟩ := h hx
    by_cases hys : y ∈ S
    · have hm := M.edge_vert hy.symm
      refine Or.inr (Or.inr ⟨y, hys, ?_⟩)
      dsimp only [partner]
      rw [dite_eq_left hm]
      exact h.eq_of_adj_left (h hm).exists.choose_spec hy.symm
    exact Or.inl ⟨hxs, y, hys, hy⟩
  have := Set.ncard_le_ncard hsub
  have := Set.ncard_union_le N.verts (S ∪ partner '' S)
  have := Set.ncard_union_le S (partner '' S)
  have := Set.ncard_image_le (f := partner) (s := S)
  have := Subgraph.IsMatching.ncard_verts_eq_two_mul hn
  have := Subgraph.IsMatching.ncard_verts_eq_two_mul h
  omega

private theorem singleton_components_le (G : SimpleGraph V) :
    {c : G.ConnectedComponent | c.supp.ncard = 1}.ncard ≤
      {v : V | G.IsIsolated v}.ncard := by
  classical
  choose v hv using fun c : G.ConnectedComponent => c.nonempty_supp
  refine Set.ncard_le_ncard_of_injOn v (fun c hc w hw => ?_)
    (fun c _ d _ h => ConnectedComponent.eq_of_common_vertex (hv c) (h.symm ▸ hv d))
    (Set.toFinite _)
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hc
  have hvx := hv c
  have hwx := (c.mem_supp_congr_adj hw).mp hvx
  rw [hx, Set.mem_singleton_iff] at hvx hwx
  exact hw.ne (hvx.trans hwx.symm)

/-- An odd component other than a singleton has at least three vertices. An even component
contributes at most one unit, depending on whether it belongs to `E`. -/
private theorem oddComponents_add_components_le_sum (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (E : Set G.ConnectedComponent) [DecidablePred (· ∈ E)] :
    2 * G.oddComponents.ncard + E.ncard ≤
      (∑ c : G.ConnectedComponent, min (if c ∈ E then 3 else 2) c.supp.ncard) +
        2 * {v : V | G.IsIsolated v}.ncard := by
  classical
  have bound (c : G.ConnectedComponent) :
      2 * (if c ∈ G.oddComponents then 1 else 0) + (if c ∈ E then 1 else 0) ≤
        min (if c ∈ E then 3 else 2) c.supp.ncard +
          2 * (if c.supp.ncard = 1 then 1 else 0) := by
    have := (Set.ncard_pos (Set.toFinite _)).mpr c.nonempty_supp
    simp only [oddComponents, Set.mem_ofPred_eq, Nat.odd_iff]
    split_ifs <;> omega
  have count (p : Set G.ConnectedComponent) [DecidablePred (· ∈ p)] :
      (∑ c, if c ∈ p then 1 else 0 : ℕ) = p.ncard := by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    simp
  have hs := sum_le_sum (s := univ) fun c _ => bound c
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, count, count] at hs
  have hsing := count {c : G.ConnectedComponent | c.supp.ncard = 1}
  simp only [Set.mem_ofPred_eq] at hsing
  rw [hsing] at hs
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (singleton_components_le G)) _)

omit [Finite V] in
/-- Retain up to three vertices per component in `E`, and at most two per component
outside `E`. Each retained triple contains every retained vertex in its original component. -/
theorem exists_small_components_subset (G : SimpleGraph V) (S : Set V) [Finite S]
    (E : Set (G.induce S).ConnectedComponent) :
    ∃ U : Finset V, (U : Set V) ⊆ S ∧
      (∀ i ∈ U, ∃ T : Finset V, T ⊆ U ∧ i ∈ T ∧ T.card ≤ 3 ∧
        (∀ j ∈ T, ∀ k ∈ U, G.Adj j k → k ∈ T) ∧
        (T.card = 3 → ∃ c ∈ E, (T : Set V) ⊆ Subtype.val '' c.supp ∧
          ∀ j ∈ U, j ∉ T → ∀ x : S, x ∈ c.supp → x.val ≠ j)) ∧
      2 * (G.induce S).oddComponents.ncard + E.ncard ≤
        U.card + 2 * {v | (G.induce S).IsIsolated v}.ncard := by
  classical
  let H := G.induce S
  let := Fintype.ofFinite H.ConnectedComponent
  let r (c : H.ConnectedComponent) := if c ∈ E then 3 else 2
  have ex (c : H.ConnectedComponent) :
      ∃ T : Finset V, (T : Set V) ⊆ Subtype.val '' c.supp ∧
        T.card = min (r c) c.supp.ncard := by
    obtain ⟨t, ht, hcard⟩ := Set.exists_subset_card_eq (min_le_right (r c) c.supp.ncard)
    refine ⟨(t.toFinite.image Subtype.val).toFinset, ?_, ?_⟩
    · rw [Set.Finite.coe_toFinset]
      exact Set.image_mono ht
    · rw [← Set.ncard_eq_toFinset_card _ (t.toFinite.image Subtype.val),
        Set.ncard_image_of_injective _ Subtype.val_injective, hcard]
  choose T hT hs using ex
  have hd : (↑(univ : Finset H.ConnectedComponent) : Set _).PairwiseDisjoint T := by
    intro c _ d _ hne
    apply Finset.disjoint_left.mpr
    intro v hc hd
    obtain ⟨x, hx, rfl⟩ := hT c hc
    obtain ⟨y, hy, he⟩ := hT d hd
    have : y = x := Subtype.ext he
    subst y
    exact hne (ConnectedComponent.eq_of_common_vertex hx hy)
  refine ⟨univ.biUnion T, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨c, _, hic⟩ := mem_biUnion.mp hi
    obtain ⟨x, _, rfl⟩ := hT c hic
    exact x.property
  · intro i hi
    obtain ⟨c, hc, hic⟩ := mem_biUnion.mp hi
    have hlim := (hs c).trans_le (min_le_left ..)
    refine ⟨T c, fun j hj => mem_biUnion.mpr ⟨c, hc, hj⟩, hic, ?_, ?_, ?_⟩
    · exact hlim.trans (by unfold r; split <;> decide)
    · intro j hj k hk ha
      obtain ⟨d, _, hkd⟩ := mem_biUnion.mp hk
      obtain ⟨x, hx, rfl⟩ := hT c hj
      obtain ⟨y, hy, rfl⟩ := hT d hkd
      have hyc := (c.mem_supp_congr_adj (show H.Adj x y from ha)).mp hx
      rwa [ConnectedComponent.eq_of_common_vertex hyc hy]
    · intro hthree
      refine ⟨c, ?_, hT c, ?_⟩
      · by_contra he
        simp [r, he, hthree] at hlim
      intro j hj hjT x hx he
      subst j
      obtain ⟨d, _, hxd⟩ := mem_biUnion.mp hj
      obtain ⟨y, hy, he⟩ := hT d hxd
      have : y = x := Subtype.ext he
      subst y
      apply hjT
      rwa [ConnectedComponent.eq_of_common_vertex hx hy]
  · rw [card_biUnion hd]
    simp_rw [hs]
    exact oddComponents_add_components_le_sum H E

end Cslib.ForMathlib.SimpleGraph
