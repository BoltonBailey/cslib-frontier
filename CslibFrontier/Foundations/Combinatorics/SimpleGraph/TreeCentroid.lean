/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide
public import CslibFrontier.Init

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Inseparable

/-!
# Tree centroid decomposition and running-intersection separation

Graph-theoretic lemmas on `SimpleGraph.IsTree` and `SimpleGraph.TreeDecomposition`
([CyganEtAl2015]):

1. **Tree centroid decomposition (`exists_subtree_centroid`):**
   every finite connected subtree `S` of a tree `T` contains a centroid `c ∈ S` whose
   removal partitions `S.erase c` into connected subtrees `subtreeSide hT S u c` each of
   cardinality at most `S.card / 2` (derived from `SimpleGraph.exists_weighted_tree_centroid`).
2. **Running-intersection edge separation (`mem_bag_of_mem_treeSide_and_notMem`):**
   along any tree edge `D.tree.Adj c u` of a tree decomposition `D`, any vertex appearing in
   bags on both sides of the edge lies in both `D.bag c` and `D.bag u`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.subtreeSide`: vertices of `S` strictly closer to `u` than to `c` in
  `T`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.exists_subtree_centroid`
* `Cslib.ForMathlib.SimpleGraph.mem_bag_of_mem_treeSide_and_notMem`

## References

* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
* [R. Diestel, *Graph Theory*][Diestel2025]
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

/-! ### Part 1: Tree centroid lemma and connected branches -/

section TreeCentroid

variable {ι : Type*} {T : SimpleGraph ι}

open scoped Classical in
/-- Vertices of a finite subset `S` lying strictly closer to `u` than to `c` in tree `T`. -/
noncomputable def subtreeSide (hT : T.IsTree) (S : Finset ι) (u c : ι) : Finset ι :=
  S.filter fun w => w ∈ hT.treeSide u c

/-- Membership characterization for `subtreeSide`. -/
theorem mem_subtreeSide_iff (hT : T.IsTree) {S : Finset ι} {u c w : ι} :
    w ∈ subtreeSide hT S u c ↔ w ∈ S ∧ w ∈ hT.treeSide u c := by
  classical
  simp only [subtreeSide, Finset.mem_filter]

/-- When `c ≠ u` and `u ∈ S`, `u` lies in `subtreeSide hT S u c`. -/
theorem self_mem_subtreeSide (hT : T.IsTree) {S : Finset ι} {c u : ι} (hu : u ∈ S)
    (hcu : c ≠ u) : u ∈ subtreeSide hT S u c := by
  refine (mem_subtreeSide_iff hT).mpr ⟨hu, ?_⟩
  rw [SimpleGraph.IsTree.mem_treeSide, hT.pathTo_self, SimpleGraph.Walk.length_nil]
  cases hT.pathTo u c <;> first | exact absurd rfl hcu | exact Nat.succ_pos _

/-- `c` does not lie in `subtreeSide hT S u c`. -/
theorem notMem_subtreeSide_self (hT : T.IsTree) {S : Finset ι} {c u : ι} :
    c ∉ subtreeSide hT S u c := fun hc =>
  Nat.not_lt_zero _ <| by
    simpa only [SimpleGraph.IsTree.mem_treeSide, SimpleGraph.IsTree.pathTo_self,
      SimpleGraph.Walk.length_nil] using ((mem_subtreeSide_iff hT).mp hc).2

/-- `subtreeSide hT S u c ⊆ S.erase c`. -/
theorem subtreeSide_subset_erase [DecidableEq ι] (hT : T.IsTree) {S : Finset ι} {c u : ι} :
    subtreeSide hT S u c ⊆ S.erase c := fun _ hw =>
  Finset.mem_erase.mpr
    ⟨fun h => notMem_subtreeSide_self hT (h ▸ hw), ((mem_subtreeSide_iff hT).mp hw).1⟩

/-- Distinct neighbors `u ≠ u'` of `c` determine disjoint `subtreeSide`s in `S`. -/
theorem disjoint_subtreeSide (hT : T.IsTree) {S : Finset ι} {c u u' : ι} (hu : T.Adj c u)
    (hu' : T.Adj c u') (hne : u ≠ u') :
    Disjoint (subtreeSide hT S u c) (subtreeSide hT S u' c) :=
  Finset.disjoint_left.mpr fun _ hwu hwu' =>
    Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj hu hu' hne)
      ((mem_subtreeSide_iff hT).mp hwu).2 ((mem_subtreeSide_iff hT).mp hwu').2

/-- Any walk in `T.induce S` crossing from `hT.treeSide u c` to its complement witnesses
`u, c ∈ S`. -/
private theorem mem_of_induce_walk_crosses_treeSide (hT : T.IsTree) {S : Set ι} {u c : ι}
    (huc : T.Adj u c) {a b : S} (p : (T.induce S).Walk a b)
    (ha : a.val ∈ hT.treeSide u c) (hb : b.val ∉ hT.treeSide u c) :
    u ∈ S ∧ c ∈ S := by
  induction p with
  | nil => exact absurd ha hb
  | @cons x y _ hxy _ ih =>
    by_cases hy : y.val ∈ hT.treeSide u c
    · exact ih hy hb
    · obtain ⟨hxu, hyc⟩ := hT.eq_of_mem_treeSide_of_adj_notMem huc ha hy hxy
      exact ⟨hxu ▸ x.property, hyc ▸ y.property⟩

/-- For a connected vertex subset `S`, every `w ∈ S` with `w ≠ c ∈ S` lies in
`subtreeSide hT S u c` for some neighbor `u ∈ S` of `c`. -/
theorem exists_adj_mem_subtreeSide (hT : T.IsTree) {S : Finset ι}
    (hconn : (T.induce (S : Set ι)).Preconnected) {c w : ι} (hc : c ∈ S) (hw : w ∈ S)
    (hwc : w ≠ c) :
    ∃ u ∈ S, T.Adj c u ∧ w ∈ subtreeSide hT S u c := by
  have hcu : T.Adj c (hT.parent w c) := hT.adj_parent w hwc.symm
  have hw_side : w ∈ hT.treeSide (hT.parent w c) c := by
    have := hT.length_pathTo_parent w hwc.symm
    rw [SimpleGraph.IsTree.mem_treeSide]
    omega
  obtain ⟨p⟩ := hconn ⟨w, hw⟩ ⟨c, hc⟩
  exact ⟨_, (mem_of_induce_walk_crosses_treeSide hT hcu.symm p hw_side
    (hT.not_mem_treeSide_other hcu.symm)).1, hcu, (mem_subtreeSide_iff hT).mpr ⟨hw, hw_side⟩⟩

/-- In a tree, a simple path whose endpoints both lie in `hT.treeSide u c` stays entirely inside
`hT.treeSide u c`. -/
private theorem isPath_subset_treeSide (hT : T.IsTree) {u c a b : ι}
    {p : T.Walk a b} (hp : p.IsPath) (ha : a ∈ hT.treeSide u c) (hb : b ∈ hT.treeSide u c) :
    ∀ x ∈ p.support, x ∈ hT.treeSide u c := by
  classical
  have hmem (x : ι) : x ∈ hT.treeSide u c ↔ (hT.pathTo u x).length < (hT.pathTo c x).length := by
    have h (r : ι) : (hT.pathTo x r).length = (hT.pathTo r x).length := by
      rw [← SimpleGraph.Walk.length_reverse, hT.eq_pathTo r (hT.isPath_pathTo x r).reverse]
    rw [SimpleGraph.IsTree.mem_treeSide, h u, h c]
  have hparent {y : ι} (hy : y ∈ hT.treeSide u c) : hT.parent u y ∈ hT.treeSide u c := by
    rcases eq_or_ne y u with rfl | hyu
    · rw [SimpleGraph.IsTree.parent_self]
      exact hy
    · have hu := hT.length_pathTo_parent u hyu
      rcases (hT.adj_iff_parent c).mp (hT.adj_parent u hyu) with ⟨h, hp⟩ | ⟨h, hp⟩ <;>
        have := hp ▸ hT.length_pathTo_parent c h <;>
        rw [hmem] at hy ⊢ <;> omega
  have hpathTo : ∀ {x r : ι} (q : T.Walk x r), u = r → q.IsPath → x ∈ hT.treeSide u c →
      ∀ z ∈ q.support, z ∈ hT.treeSide u c := fun q => by
    induction q with
    | nil => exact fun _ _ hx _ hz => List.mem_singleton.mp hz ▸ hx
    | @cons x y _ hxy _ ih =>
      rintro rfl hq hx z hz
      have hy : hT.parent u x = y :=
        (((hT.adj_iff_parent u).mp hxy).resolve_right fun ⟨hyu, hp⟩ => by
          have := hp ▸ hT.length_pathTo_parent u hyu
          rw [← hT.eq_pathTo u hq, ← hT.eq_pathTo u hq.of_cons, SimpleGraph.Walk.length_cons]
            at this
          omega).2
      exact (List.mem_cons.mp hz).elim (· ▸ hx) (ih rfl hq.of_cons (hy ▸ hparent hx) z)
  let w := (hT.pathTo u a).append (hT.pathTo u b).reverse
  intro x hx
  rcases List.mem_append.mp (SimpleGraph.Walk.support_append _ _ ▸
      SimpleGraph.Walk.support_toPath_subset_support w
        ((hT.existsUnique_path a b).unique hp w.toPath.property ▸ hx)) with h | h
  · exact hpathTo (hT.pathTo u a) rfl (hT.isPath_pathTo u a) ha x h
  · exact hpathTo (hT.pathTo u b) rfl (hT.isPath_pathTo u b) hb x
      (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse _ ▸ List.mem_of_mem_tail h))

/-- When `S` is connected, `subtreeSide hT S u c` is again connected. -/
theorem subtreeSide_preconnected (hT : T.IsTree) {S : Finset ι}
    (hconn : (T.induce (S : Set ι)).Preconnected) {c u : ι} :
    (T.induce (subtreeSide hT S u c : Set ι)).Preconnected := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨p⟩ :=
    hconn ⟨a, ((mem_subtreeSide_iff hT).mp ha).1⟩ ⟨b, ((mem_subtreeSide_iff hT).mp hb).1⟩
  let q := (p.map (SimpleGraph.Embedding.induce (S : Set ι)).toHom).toPath
  refine ⟨q.val.induce (subtreeSide hT S u c : Set ι) fun x hx => (mem_subtreeSide_iff hT).mpr ⟨?_,
    isPath_subset_treeSide hT q.property ((mem_subtreeSide_iff hT).mp ha).2
      ((mem_subtreeSide_iff hT).mp hb).2 x hx⟩⟩
  obtain ⟨⟨_, hxS⟩, _, rfl⟩ := List.mem_map.mp <|
    SimpleGraph.Walk.support_map _ _ ▸ SimpleGraph.Walk.support_toPath_subset_support _ hx
  exact hxS

/-- **Tree centroid theorem (subtree form):** every finite connected subtree `S` of a tree `T`
contains a centroid vertex `c ∈ S` such that for every neighbor `u` of `c` in `T`, the branch
`subtreeSide hT S u c` has cardinality at most `S.card / 2`. -/
theorem exists_subtree_centroid (hT : T.IsTree) {S : Finset ι}
    (hconn : (T.induce (S : Set ι)).Connected) :
    ∃ c ∈ S, ∀ u : ι, T.Adj c u → (subtreeSide hT S u c).card ≤ S.card / 2 := by
  classical
  let emb := SimpleGraph.Embedding.induce (G := T) (S : Set ι)
  have hemb : Function.Injective emb.toHom := emb.injective
  have hT' : (T.induce (S : Set ι)).IsTree := ⟨hconn, fun _ _ hp => hT.isAcyclic _ (hp.map hemb)⟩
  have hlen (a b : ↥(S : Set ι)) : (hT'.pathTo a b).length = (hT.pathTo a.val b.val).length :=
    (SimpleGraph.Walk.length_map emb.toHom _).symm.trans <|
      congrArg SimpleGraph.Walk.length (hT.eq_pathTo a.val ((hT'.isPath_pathTo a b).map hemb))
  obtain ⟨c, hc⟩ := exists_weighted_tree_centroid hT' (fun _ => 1)
  refine ⟨c.val, c.property, fun u hcu => ?_⟩
  by_cases huS : u ∈ S
  · have hbound := hc ⟨u, huS⟩ hcu
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Finset.coe_sort_coe,
      Fintype.card_coe] at hbound
    suffices 2 * (subtreeSide hT S u c.val).card ≤ S.card by omega
    convert hbound using 2
    exact Finset.card_bij (fun w hw => ⟨w, ((mem_subtreeSide_iff hT).mp hw).1⟩)
      (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [SimpleGraph.IsTree.mem_treeSide, hlen] using
          ((mem_subtreeSide_iff hT).mp hw).2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun x hx => ⟨x.val, (mem_subtreeSide_iff hT).mpr ⟨x.property, by
        simpa only [SimpleGraph.IsTree.mem_treeSide, hlen] using (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  · suffices subtreeSide hT S u c.val = ∅ by
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
    exact Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
      let ⟨p⟩ := hconn ⟨w, ((mem_subtreeSide_iff hT).mp hw).1⟩ c
      huS (mem_of_induce_walk_crosses_treeSide hT hcu.symm p ((mem_subtreeSide_iff hT).mp hw).2
        (hT.not_mem_treeSide_other hcu.symm)).1

end TreeCentroid

/-! ### Part 2: Running-intersection edge separation -/

section BagSeparation

variable {V ι : Type*} {G : SimpleGraph V}

/-- Running-intersection separator lemma: along any tree edge `D.tree.Adj c u`, every graph
vertex appearing in both `hT.treeSide u c` and its complement lies in `D.bag c` and `D.bag u`. -/
theorem mem_bag_of_mem_treeSide_and_notMem (D : G.TreeDecomposition ι) {c u a b : ι} {v : V}
    (hcu : D.tree.Adj c u) (ha : a ∈ D.isTree.treeSide u c) (hb : b ∉ D.isTree.treeSide u c)
    (hva : v ∈ D.bag a) (hvb : v ∈ D.bag b) :
    v ∈ D.bag c ∧ v ∈ D.bag u := by
  obtain ⟨p⟩ := D.preconnected_bag v ⟨a, hva⟩ ⟨b, hvb⟩
  exact (mem_of_induce_walk_crosses_treeSide D.isTree hcu.symm p ha hb).symm

end BagSeparation

end Cslib.ForMathlib.SimpleGraph
