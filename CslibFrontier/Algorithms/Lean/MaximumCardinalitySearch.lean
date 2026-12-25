/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PerfectElimination
public import CslibFrontier.Init
public import Mathlib.Data.List.MinMax

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs.Dirac
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.ConnectedSetCount
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Maximum cardinality search

Maximum cardinality search visits the vertices of a graph one at a time. The next vertex is always
one with the most visited neighbors. On a chordal graph, the reverse of the visiting order is a
perfect elimination order: the neighbors that a vertex has among those visited before it form a
clique. The search is due to Tarjan and Yannakakis [TarjanYannakakis1984]. The incremental algorithm
of [PlankenDeWeerdtYorkeSmith2010] visits the vertices of a constraint graph in such an order (its
Lemma 1).

Visited vertices are listed with the last one first, so that the list is itself the elimination
order. Lexicographic breadth-first search (`CslibFrontier.Algorithms.Lean.LexBFS.Basic`) gives
elimination orders too, with a finer rule for the next vertex. No running time is claimed: the
search recounts the visited neighbors in every step.

## Proof

The proof is by induction on the visits, for a stronger statement: for every connected set `K` of
unvisited vertices, the visited neighbors of `K` form a clique `Q`. Since the graph is chordal, some
vertex of `K` is adjacent to all of `Q`. This follows from Dirac's theorem on simplicial vertices,
by removing simplicial vertices of `K` one at a time. So a vertex of `K` with the most visited
neighbors is adjacent to all of `Q`, and visiting it keeps the statement true.

## Main definitions

* `Cslib.Algorithms.Lean.MaximumCardinalitySearch.count`: the number of visited neighbors.
* `Cslib.Algorithms.Lean.MaximumCardinalitySearch.IsSearchOrder`: the orders that the search can
  produce, for all ways to break ties and all first vertices.
* `Cslib.Algorithms.Lean.MaximumCardinalitySearch.search`: the search, continued from given visits.

## Main results

* `Cslib.Algorithms.Lean.MaximumCardinalitySearch.IsSearchOrder.isPerfectEliminationOrder`: search
  orders of chordal graphs are perfect elimination orders.
* `Cslib.Algorithms.Lean.MaximumCardinalitySearch.isSearchOrder_search`: the search visits every
  vertex, in a search order.

## References

* [R. E. Tarjan and M. Yannakakis, *Simple linear-time algorithms to test chordality of graphs, test
  acyclicity of hypergraphs, and selectively reduce acyclic hypergraphs*][TarjanYannakakis1984]
* [L. R. Planken, M. M. de Weerdt and N. Yorke-Smith, *Incrementally Solving STNs by Enforcing
  Partial Path Consistency*][PlankenDeWeerdtYorkeSmith2010], Lemma 1
-/

public section

namespace Cslib.Algorithms.Lean.MaximumCardinalitySearch

open SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.Combinatorics.ChordalAndPerfectGraphs

variable {V : Type*} {G : SimpleGraph V}

/-! ### A vertex that sees a whole clique -/

/-- Removing a simplicial vertex does not split a set. -/
private theorem connected_induce_erase [DecidableEq V] {K : Finset V}
    (hK : (G.induce (K : Set V)).Connected) {s : V} (hne : (K.erase s).Nonempty)
    (hs : ∀ x ∈ K, ∀ y ∈ K, G.Adj s x → G.Adj s y → x ≠ y → G.Adj x y) :
    (G.induce ((K.erase s : Finset V) : Set V)).Connected := by
  refine connected_induce_of_forall_exists_adj G hne fun A hA hne hAK => ?_
  replace hK := fun P => exists_adj_of_connected_induce G (P := P) hK
  by_contra! hno
  have hAK' : A ⊆ K := hA.trans (Finset.erase_subset _ _)
  have hsA : s ∉ A := fun h => (Finset.mem_erase.mp (hA h)).1 rfl
  obtain ⟨c, hcK, hcA⟩ := Finset.exists_of_ssubset (hA.ssubset_of_ne hAK)
  obtain ⟨hcs, hcK⟩ := Finset.mem_erase.mp hcK
  by_cases hsK : s ∈ K
  · obtain ⟨a, haA, b, hbK, hbA, hab⟩ := hK A hAK' hne fun h => hsA (h ▸ hsK)
    obtain rfl : b = s := by
      by_contra hbs
      exact hno a haA b (Finset.mem_erase.mpr ⟨hbs, hbK⟩) hbA hab
    obtain ⟨x, hx, y, hyK, hy, hxy⟩ := hK (insert b A) (Finset.insert_subset hsK hAK')
      (Finset.insert_nonempty _ _) fun h => by
        have := h ▸ hcK
        simp [hcs, hcA] at this
    simp only [Finset.mem_insert, not_or] at hx hy
    have hy' : y ∈ K.erase b := Finset.mem_erase.mpr ⟨hy.1, hyK⟩
    rcases hx with rfl | hx
    · exact hno a haA y hy' hy.2
        (hs a (hAK' haA) y hyK hab.symm hxy fun h => hy.2 (h ▸ haA))
    · exact hno x hx y hy' hy.2 hxy
  · rw [Finset.erase_eq_of_notMem hsK] at hno hAK
    obtain ⟨a, haA, b, hbK, hbA, hab⟩ := hK A hAK' hne hAK
    exact hno a haA b hbK hbA hab

/-- In a chordal graph, if every vertex of a clique `Q` has a neighbor in a connected set `K`, then
some vertex of `K` is adjacent to all of `Q`. -/
private theorem exists_forall_adj (hG : IsChordal G) {Q : Finset V}
    (hQ : G.IsClique (Q : Set V)) (K : Finset V) (hne : K.Nonempty) (hdisj : Disjoint K Q)
    (hK : (G.induce (K : Set V)).Connected) (hQK : ∀ q ∈ Q, ∃ k ∈ K, G.Adj k q) :
    ∃ k ∈ K, ∀ q ∈ Q, G.Adj k q := by
  classical
  induction K using Finset.strongInduction with
  | H K ih =>
  by_cases hcl : G.IsClique ((K ∪ Q : Finset V) : Set V)
  · obtain ⟨k, hk⟩ := hne
    exact ⟨k, hk, fun q hq => hcl (by simp [hk]) (by simp [hq])
      fun h => Finset.disjoint_left.mp hdisj hk (h ▸ hq)⟩
  obtain ⟨s, hsK, hs⟩ : ∃ s ∈ K, IsSimplicialIn G (K ∪ Q) s := by
    obtain ⟨x, y, hxy, hnot, hx, hy⟩ := dirac_two_nonadj_simplicial_in hG hcl
    by_cases hxK : x ∈ K
    · exact ⟨x, hxK, hx⟩
    by_cases hyK : y ∈ K
    · exact ⟨y, hyK, hy⟩
    exact (hnot (hQ ((Finset.mem_union.mp hx.1).resolve_left hxK)
      ((Finset.mem_union.mp hy.1).resolve_left hyK) hxy)).elim
  by_cases hone : K = {s}
  · refine ⟨s, hsK, fun q hq => ?_⟩
    obtain ⟨k, hk, hkq⟩ := hQK q hq
    rw [hone, Finset.mem_singleton] at hk
    exact hk ▸ hkq
  obtain ⟨s', hs', b, hbK, hbs, hsb⟩ := exists_adj_of_connected_induce G hK (P := {s})
    (by simpa using hsK) (by simp) (Ne.symm hone)
  obtain rfl := Finset.mem_singleton.mp hs'
  have hbs : b ≠ s' := by simpa using hbs
  have hne' : (K.erase s').Nonempty := ⟨b, Finset.mem_erase.mpr ⟨hbs, hbK⟩⟩
  obtain ⟨k, hk, hkQ⟩ := ih (K.erase s') (Finset.erase_ssubset hsK)
    hne' (hdisj.mono_left (Finset.erase_subset _ _))
    (connected_induce_erase hK hne' fun x hx y hy => hs.2 x (by simp [hx]) y (by simp [hy]))
    fun q hq => by
      obtain ⟨k, hk, hkq⟩ := hQK q hq
      by_cases hks : k = s'
      · subst hks
        exact ⟨b, Finset.mem_erase.mpr ⟨hbs, hbK⟩, hs.2 b (by simp [hbK]) q (by simp [hq]) hsb hkq
          fun h => Finset.disjoint_left.mp hdisj hbK (h ▸ hq)⟩
      · exact ⟨k, Finset.mem_erase.mpr ⟨hks, hk⟩, hkq⟩
  exact ⟨k, Finset.mem_of_mem_erase hk, hkQ⟩

/-! ### Search orders -/

variable [DecidableRel G.Adj]

variable (G) in
/-- The number of neighbors of `v` among the visited vertices `vis`. -/
@[expose] def count (vis : List V) (v : V) : ℕ :=
  vis.countP fun u => G.Adj v u

variable (G) in
/-- `vis` lists distinct vertices, the last visited one first, and each of them had, when it was
visited, at least as many visited neighbors as every other unvisited vertex. The search need not be
complete. -/
@[expose] def IsSearchOrder : List V → Prop
  | [] => True
  | v :: vis => v ∉ vis ∧ (∀ u, u ∉ vis → count G vis u ≤ count G vis v) ∧ IsSearchOrder vis

/-- A search visits no vertex twice. -/
theorem IsSearchOrder.nodup : ∀ {vis : List V}, IsSearchOrder G vis → vis.Nodup
  | [], _ => .nil
  | _ :: _, h => List.nodup_cons.mpr ⟨h.1, h.2.2.nodup⟩

/-- The search may start with the two ends of any edge. -/
theorem isSearchOrder_pair {a b : V} (h : G.Adj b a) : IsSearchOrder G [b, a] := by
  refine ⟨by simpa using h.ne, fun u _ => ?_, by simp, by simp [count], trivial⟩
  rw [show count G [a] b = 1 by simp [count, h]]
  exact List.countP_le_length

/-- The visited neighbors of a connected set of unvisited vertices form a clique. -/
private def AttachesToCliques (G : SimpleGraph V) (vis : List V) : Prop :=
  ∀ K : Finset V, (G.induce (K : Set V)).Connected → (∀ v ∈ K, v ∉ vis) →
    ∀ p ∈ vis, ∀ q ∈ vis, (∃ x ∈ K, G.Adj x p) → (∃ y ∈ K, G.Adj y q) → p ≠ q → G.Adj p q

/-- A vertex with the most visited neighbors sees every visited neighbor of a connected set of
unvisited vertices that contains it. -/
private theorem AttachesToCliques.adj (hG : IsChordal G) {vis : List V} (hnd : vis.Nodup)
    (h : AttachesToCliques G vis) {v : V} (hmax : ∀ u, u ∉ vis → count G vis u ≤ count G vis v)
    {K : Finset V} (hK : (G.induce (K : Set V)).Connected) (hKv : ∀ u ∈ K, u ∉ vis) (hv : v ∈ K)
    {q : V} (hq : q ∈ vis) (hKq : ∃ y ∈ K, G.Adj y q) : G.Adj v q := by
  classical
  let Q := vis.toFinset.filter fun q => ∃ y ∈ K, G.Adj y q
  have hQ {x : V} : x ∈ Q ↔ x ∈ vis ∧ ∃ y ∈ K, G.Adj y x := by simp [Q]
  obtain ⟨k, hk, hkQ⟩ := exists_forall_adj hG (Q := Q)
    (fun p hp q hq hpq => h K hK hKv p (hQ.mp hp).1 q (hQ.mp hq).1 (hQ.mp hp).2 (hQ.mp hq).2 hpq)
    K ⟨v, hv⟩ (Finset.disjoint_left.mpr fun x hx hx' => hKv x hx (hQ.mp hx').1) hK
    fun q hq => (hQ.mp hq).2
  have hcount (u : V) : count G vis u = (vis.toFinset.filter (G.Adj u)).card := by
    rw [count, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
      List.toFinset_filter]
    simp
  have hsub : vis.toFinset.filter (G.Adj v) ⊆ Q := fun x hx => by
    simp only [Finset.mem_filter, List.mem_toFinset] at hx
    exact hQ.mpr ⟨hx.1, v, hv, hx.2⟩
  have hle := hmax k (hKv k hk)
  rw [hcount, hcount] at hle
  have heq := Finset.eq_of_subset_of_card_le hsub ((Finset.card_le_card fun x hx => by
    simp [(hQ.mp hx).1, hkQ x hx]).trans hle)
  exact (Finset.mem_filter.mp (heq.symm ▸ hQ.mpr ⟨hq, hKq⟩)).2

private theorem IsSearchOrder.attachesToCliques (hG : IsChordal G) :
    ∀ {vis : List V}, IsSearchOrder G vis → AttachesToCliques G vis
  | [], _ => fun _ _ _ _ hp => by simp at hp
  | v :: vis, h => by
    classical
    have ih := h.2.2.attachesToCliques hG
    have key {K : Finset V} (hK : (G.induce (K : Set V)).Connected)
        (hKv : ∀ u ∈ K, u ∉ v :: vis) {q : V}
        (hq : q ∈ vis) (hv : ∃ x ∈ K, G.Adj x v) (hKq : ∃ y ∈ K, G.Adj y q) : G.Adj v q := by
      obtain ⟨x, hx, hxv⟩ := hv
      obtain ⟨y, hy, hyq⟩ := hKq
      have hK' : (G.induce ((insert v K : Finset V) : Set V)).Connected := by
        have := induce_union_connected (induce_pair_connected_of_adj hxv.symm).preconnected
          hK.preconnected ⟨x, by simp, hx⟩
        rwa [Set.insert_union, Set.singleton_union, Set.insert_eq_of_mem (a := x) (by exact hx),
          ← Finset.coe_insert] at this
      refine ih.adj hG h.2.2.nodup h.2.1 hK' (fun u hu => ?_) (by simp) hq
        ⟨y, by simp [hy], hyq⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact h.1
      · exact fun h' => hKv u hu (List.mem_cons_of_mem _ h')
    intro K hK hKv p hp q hq hKp hKq hpq
    rcases List.mem_cons.mp hp with hp | hp <;> rcases List.mem_cons.mp hq with hq | hq
    · exact (hpq (hp.trans hq.symm)).elim
    · exact hp ▸ key hK hKv hq (hp ▸ hKp) hKq
    · exact hq ▸ (key hK hKv hp (hq ▸ hKq) hKp).symm
    · exact ih K hK (fun u hu h' => hKv u hu (List.mem_cons_of_mem _ h')) p hp q hq hKp hKq hpq

/-- **Maximum cardinality search eliminates chordal graphs**: in a chordal graph, a search order,
last visit first, is a perfect elimination order. -/
theorem IsSearchOrder.isPerfectEliminationOrder (hG : IsChordal G) :
    ∀ {vis : List V}, IsSearchOrder G vis → IsPerfectEliminationOrder G vis
  | [], _ => ⟨.nil, fun i => i.elim0⟩
  | v :: vis, h => by
    refine (h.2.2.isPerfectEliminationOrder hG).cons h.1 fun p hp q hq hvp hvq hpq => ?_
    exact h.2.2.attachesToCliques hG {v}
      (by rw [Finset.coe_singleton, induce_singleton_eq_top]; exact connected_top)
      (by simpa using h.1) p hp q hq
      ⟨v, by simp, hvp⟩ ⟨v, by simp, hvq⟩ hpq

/-! ### The search -/

variable [DecidableEq V]

variable (G) in
/-- **Maximum cardinality search**, continued after the visits `vis`: visit the first vertex of
`rem` with the most visited neighbors, remove all its copies from `rem`, and repeat until `rem` is
empty. The result lists the last visit first. -/
@[expose] def search (vis rem : List V) : List V :=
  match _h : rem.argmax (count G vis) with
  | none => vis
  | some v => search (v :: vis) (rem.filter fun u => u ≠ v)
termination_by rem.length
decreasing_by
  rw [List.unattach_filter (g := fun u => decide (u ≠ v)) (hf := fun _ _ => rfl),
    List.unattach_attach]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨v, List.argmax_mem _h, by simp⟩

/-- If `rem` lists the unvisited vertices, the search continues a search order `vis` to a search
order of all vertices. -/
theorem isSearchOrder_search (vis rem : List V) (hvis : IsSearchOrder G vis)
    (hmem : ∀ v, v ∈ rem ↔ v ∉ vis) :
    IsSearchOrder G (search G vis rem) ∧ vis <:+ search G vis rem ∧ ∀ v, v ∈ search G vis rem := by
  rw [search]
  split
  next h =>
    rw [List.argmax_eq_none] at h
    exact ⟨hvis, List.suffix_rfl, fun v => by simpa [h] using hmem v⟩
  next v h =>
    have hv := List.argmax_mem h
    obtain ⟨h₁, h₂, h₃⟩ := isSearchOrder_search (v :: vis) (rem.filter fun u => u ≠ v)
      ⟨(hmem v).mp hv, fun u hu => List.le_of_mem_argmax ((hmem u).mpr hu) h, hvis⟩
      fun u => by simp [hmem, and_comm]
    exact ⟨h₁, (List.suffix_cons _ _).trans h₂, h₃⟩
termination_by rem.length
decreasing_by
  exact List.length_filter_lt_length_iff_exists.mpr ⟨_, hv, by simp⟩

end Cslib.Algorithms.Lean.MaximumCardinalitySearch
