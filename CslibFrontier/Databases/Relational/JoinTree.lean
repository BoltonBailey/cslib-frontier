/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeCentroid
import Mathlib.Basic.Finite.Sum

/-!
# Rooted join trees

A *join tree* of a nonempty family of finite attribute sets (*bags*) is a tree on the members of
the family with the *running-intersection property*: for every attribute, the nodes whose bags
contain it induce a subgraph that is empty or connected. Here a full conjunctive query is called
*acyclic* when the family of its relation schemas has a join tree. This is a definition; no
equivalence with another notion of acyclicity is proved. A join tree has at least one node, so the
query with no relations is excluded.

`JoinTree R S` presents a join tree inductively, with root bag `R` and union of bags `S`, so that
algorithms can recurse on it. A tree is a single bag, or arises by attaching a child subtree to the
root of a tree; attaching needs only the local condition that attributes shared by the two parts
lie in both endpoint bags. Nodes are relation occurrences, so a bag may be repeated.

The local condition is equivalent to running intersection: the underlying graph of a `JoinTree` is
a tree with that property, and every finite tree with that property, rooted at any node, is the
underlying graph of a `JoinTree` with the same bags.

## Relation to tree decompositions

`SimpleGraph.TreeDecomposition` and its rooted form `SimpleGraph.RootedTreeDecomposition` also
consist of a tree with finite bags satisfying this condition. They decompose a graph on the
elements of the bags, and their bags must cover the whole vertex type, whereas a query has no such
graph and need not use every attribute. `JoinTree` is a separate inductive type because the type
of each table depends on its bag, and because the algorithm recurses on the tree. The proof of
`JoinTree.exists_iso_of_isTree` shares the edge-splitting lemmas for trees
(`SimpleGraph.IsTree.treeSide`) used for tree decompositions.

## Main definitions

* `JoinTree`: rooted join trees.
* `JoinTree.Node`, `JoinTree.bag`, `JoinTree.graph`: the nodes, their bags, and the tree on them.

## Main results

* `JoinTree.isTree_graph`, `JoinTree.preconnected_bag`: the underlying graph is a tree with the
  running-intersection property.
* `JoinTree.exists_iso_of_isTree`: every finite rooted tree with the running-intersection property
  is presented by a `JoinTree`.
-/

public section

namespace Cslib.Database

open Cslib.ForMathlib.SimpleGraph

variable {Attr : Type*} [DecidableEq Attr]

/-- A rooted join tree, indexed by its root bag and the union of all its bags. -/
inductive JoinTree : Finset Attr → Finset Attr → Type _ where
  /-- A single relation occurrence. -/
  | leaf (S : Finset Attr) : JoinTree S S
  /-- Attach the root of `right` as a child of the root of `left`. Attributes shared by the two
  parts must lie in both endpoint bags. -/
  | attach {R S T U : Finset Attr} (left : JoinTree R S) (right : JoinTree T U)
      (separator : S ∩ U ⊆ R ∩ T) : JoinTree R (S ∪ U)

namespace JoinTree

variable {R S T U : Finset Attr}

/-- The nodes of a join tree, one for each relation occurrence. -/
@[expose] def Node : {R S : Finset Attr} → JoinTree R S → Type
  | _, _, .leaf _ => Unit
  | _, _, .attach p q _ => p.Node ⊕ q.Node

/-- The root node. -/
@[expose] def rootNode : {R S : Finset Attr} → (p : JoinTree R S) → p.Node
  | _, _, .leaf _ => ()
  | _, _, .attach p _ _ => Sum.inl p.rootNode

/-- The attribute set of a node. -/
@[expose] def bag : {R S : Finset Attr} → (p : JoinTree R S) → p.Node → Finset Attr
  | _, _, .leaf S => fun _ => S
  | _, _, .attach p q _ => Sum.elim p.bag q.bag

/-- The underlying graph, with an edge between each child and its parent. -/
@[expose] def graph : {R S : Finset Attr} → (p : JoinTree R S) → SimpleGraph p.Node
  | _, _, .leaf _ => ⊥
  | _, _, .attach p q _ =>
      (p.graph ⊕g q.graph) ⊔ SimpleGraph.edge (.inl p.rootNode) (.inr q.rootNode)

instance finite_node (p : JoinTree R S) : Finite p.Node := by
  induction p with
  | leaf => exact inferInstanceAs (Finite Unit)
  | attach p q _ ihp ihq => exact inferInstanceAs (Finite (p.Node ⊕ q.Node))

@[simp] theorem bag_rootNode (p : JoinTree R S) : p.bag p.rootNode = R := by
  induction p with
  | leaf => rfl
  | attach p q _ ih _ => exact ih

/-- Every bag is contained in the full schema. -/
theorem bag_subset (p : JoinTree R S) (x : p.Node) : p.bag x ⊆ S := by
  induction p with
  | leaf => exact Finset.Subset.refl _
  | attach p q _ ihp ihq =>
    cases x with
    | inl x => exact (ihp x).trans Finset.subset_union_left
    | inr y => exact (ihq y).trans Finset.subset_union_right

/-- The root bag is contained in the full schema. -/
theorem root_subset (p : JoinTree R S) : R ⊆ S := by
  simpa only [bag_rootNode] using p.bag_subset p.rootNode

/-- Every attribute of the full schema occurs in some bag. -/
theorem exists_mem_bag (p : JoinTree R S) {a : Attr} (ha : a ∈ S) : ∃ x, a ∈ p.bag x := by
  induction p with
  | leaf => exact ⟨(), ha⟩
  | attach p q _ ihp ihq =>
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨x, hx⟩ := ihp ha
      exact ⟨.inl x, hx⟩
    · obtain ⟨y, hy⟩ := ihq ha
      exact ⟨.inr y, hy⟩

/-! ### The underlying graph is a join tree -/

/-- The underlying graph of a join tree is a tree. -/
theorem isTree_graph (p : JoinTree R S) : p.graph.IsTree := by
  induction p with
  | leaf => exact @SimpleGraph.IsTree.of_subsingleton Unit _ _ _
  | attach p q _ ihp ihq =>
    refine SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨ihp.connected.sum_sup_edge ihq.connected, ?_⟩
    have hp := (SimpleGraph.isTree_iff_connected_and_card.mp ihp).2
    have hq := (SimpleGraph.isTree_iff_connected_and_card.mp ihq).2
    have hsum := Nat.card_congr (SimpleGraph.edgeSetSumEquiv (G := p.graph) (H := q.graph))
    have hedge : Nat.card ((p.graph ⊕g q.graph) ⊔
        SimpleGraph.edge (Sum.inl p.rootNode) (Sum.inr q.rootNode)).edgeSet =
        Nat.card (p.graph ⊕g q.graph).edgeSet + 1 := by
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne Sum.inl_ne_inr,
        Set.union_singleton]
      exact Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)
    have hnode : Nat.card (p.Node ⊕ q.Node) = Nat.card p.Node + Nat.card q.Node := Nat.card_sum
    rw [Nat.card_sum] at hsum
    change Nat.card ((p.graph ⊕g q.graph) ⊔
        SimpleGraph.edge (Sum.inl p.rootNode) (Sum.inr q.rootNode)).edgeSet + 1 =
      Nat.card (p.Node ⊕ q.Node)
    omega

/-- Running intersection: the nodes whose bags contain a given attribute induce a subgraph that is
empty (when the attribute is outside the schema) or connected. -/
theorem preconnected_bag (p : JoinTree R S) (a : Attr) :
    (p.graph.induce {x | a ∈ p.bag x}).Preconnected := by
  induction p with
  | leaf => exact fun x y => by rw [Subsingleton.elim (α := {x : Unit // _}) x y]
  | attach p q sep ihp ihq =>
    let G := (attach p q sep).graph.induce {x | a ∈ (attach p q sep).bag x}
    let f : p.graph.induce {x | a ∈ p.bag x} →g G :=
      { toFun := fun x => ⟨.inl x.val, x.property⟩
        map_rel' := fun h => Or.inl h }
    let g : q.graph.induce {x | a ∈ q.bag x} →g G :=
      { toFun := fun y => ⟨.inr y.val, y.property⟩
        map_rel' := fun h => Or.inl h }
    have cross (x : {x | a ∈ p.bag x}) (y : {y | a ∈ q.bag y}) : G.Reachable (f x) (g y) := by
      have h := Finset.mem_inter.mp
        (sep (Finset.mem_inter.mpr ⟨p.bag_subset _ x.property, q.bag_subset _ y.property⟩))
      have hp : a ∈ p.bag p.rootNode := by simpa only [bag_rootNode] using h.1
      have hq : a ∈ q.bag q.rootNode := by simpa only [bag_rootNode] using h.2
      have hadj : G.Adj (f ⟨_, hp⟩) (g ⟨_, hq⟩) :=
        Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, Sum.inl_ne_inr⟩)
      exact ((ihp x ⟨_, hp⟩).map f).trans (hadj.reachable.trans ((ihq ⟨_, hq⟩ y).map g))
    rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩
    · exact (ihp ⟨x, hx⟩ ⟨y, hy⟩).map f
    · exact cross ⟨x, hx⟩ ⟨y, hy⟩
    · exact (cross ⟨y, hy⟩ ⟨x, hx⟩).symm
    · exact (ihq ⟨x, hx⟩ ⟨y, hy⟩).map g

/-! ### Every finite join tree is presented -/

private theorem adj_inl_inl {p : JoinTree R S} {q : JoinTree T U} {sep : S ∩ U ⊆ R ∩ T}
    {x y : p.Node} : (attach p q sep).graph.Adj (.inl x) (.inl y) ↔ p.graph.Adj x y := by
  change ((p.graph ⊕g q.graph) ⊔ SimpleGraph.edge _ _).Adj _ _ ↔ _
  simp [SimpleGraph.edge_adj]

private theorem adj_inr_inr {p : JoinTree R S} {q : JoinTree T U} {sep : S ∩ U ⊆ R ∩ T}
    {x y : q.Node} : (attach p q sep).graph.Adj (.inr x) (.inr y) ↔ q.graph.Adj x y := by
  change ((p.graph ⊕g q.graph) ⊔ SimpleGraph.edge _ _).Adj _ _ ↔ _
  simp [SimpleGraph.edge_adj]

private theorem adj_inl_inr {p : JoinTree R S} {q : JoinTree T U} {sep : S ∩ U ⊆ R ∩ T}
    {x : p.Node} {y : q.Node} :
    (attach p q sep).graph.Adj (.inl x) (.inr y) ↔ x = p.rootNode ∧ y = q.rootNode := by
  change ((p.graph ⊕g q.graph) ⊔ SimpleGraph.edge _ _).Adj _ _ ↔ _
  simp [SimpleGraph.edge_adj]

private theorem adj_inr_inl {p : JoinTree R S} {q : JoinTree T U} {sep : S ∩ U ⊆ R ∩ T}
    {x : p.Node} {y : q.Node} :
    (attach p q sep).graph.Adj (.inr y) (.inl x) ↔ x = p.rootNode ∧ y = q.rootNode :=
  (SimpleGraph.adj_comm ..).trans adj_inl_inr

/-- Every finite tree with the running-intersection property, rooted at any node, is presented by
a `JoinTree` with the same bags. -/
theorem exists_iso_of_isTree {ι : Type*} [Finite ι] {T : SimpleGraph ι} (hT : T.IsTree)
    (bag : ι → Finset Attr) (hbag : ∀ a, (T.induce {i | a ∈ bag i}).Preconnected) (r : ι) :
    ∃ (S : Finset Attr) (p : JoinTree (bag r) S) (e : p.graph ≃g T),
      (∀ x, p.bag x = bag (e x)) ∧ e p.rootNode = r := by
  classical
  induction hN : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | ind N ih =>
    have := Fintype.ofFinite ι
    rcases subsingleton_or_nontrivial ι with hs | hs
    · let e : Unit ≃ ι := ⟨fun _ => r, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩
      exact ⟨_, leaf (bag r), ⟨e, iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)⟩,
        fun _ => rfl, rfl⟩
    -- Each side of an edge is a smaller tree with running intersection.
    have side {u v : ι} (huv : T.Adj u v) :
        ∃ (S : Finset Attr) (p : JoinTree (bag u) S) (e : p.graph ≃g T.induce (hT.treeSide u v)),
          (∀ x, p.bag x = bag (e x)) ∧ (e p.rootNode).val = u := by
      have hconn (B : Set ι) (hB : (T.induce B).Preconnected) :
          ((T.induce (hT.treeSide u v)).induce {i | i.val ∈ B}).Preconnected := by
        have h := subtreeSide_preconnected hT (S := B.toFinset) (by rwa [Set.coe_toFinset])
          (c := v) (u := u)
        have hm {i : ι} : i ∈ subtreeSide hT B.toFinset u v ↔ i ∈ B ∧ i ∈ hT.treeSide u v := by
          rw [mem_subtreeSide_iff, Set.mem_toFinset]
        exact h.map ⟨fun i => ⟨⟨i.val, (hm.mp i.property).2⟩, (hm.mp i.property).1⟩, fun h => h⟩
          fun i => ⟨⟨i.val.val, hm.mpr ⟨i.property, i.val.property⟩⟩, rfl⟩
      have hside : (T.induce (hT.treeSide u v)).Preconnected :=
        (hconn Set.univ ((SimpleGraph.induceUnivIso T).symm.preconnected_iff.mp
          hT.connected.preconnected)).map (SimpleGraph.Embedding.induce _).toHom
          fun i => ⟨⟨i, trivial⟩, rfl⟩
      obtain ⟨S, p, e, hb, hr⟩ := ih (Nat.card (hT.treeSide u v))
        (hN ▸ Set.ncard_univ ι ▸ Set.ncard_lt_ncard
          (Set.ssubset_univ_iff.mpr fun h => hT.not_mem_treeSide_other huv (h ▸ trivial)))
        ⟨(SimpleGraph.connected_iff _).mpr ⟨hside, ⟨u, hT.self_mem_treeSide_of_adj huv⟩⟩,
          hT.isAcyclic.induce _⟩
        (fun i => bag i.val) (fun a => hconn _ (hbag a)) ⟨u, hT.self_mem_treeSide_of_adj huv⟩ rfl
      exact ⟨S, p, e, hb, congrArg Subtype.val hr⟩
    -- Split at an edge from the root to a child `c`, and attach the two sides.
    obtain ⟨c, hc⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
    obtain ⟨S, p, e, hb, hr⟩ := side hc
    obtain ⟨U, q, f, hb', hr'⟩ := side hc.symm
    have hnot (y : q.Node) : (f y).val ∉ hT.treeSide r c :=
      Set.mem_compl_iff .. |>.mp (hT.treeSide_compl_of_adj hc ▸ (f y).property)
    have sep : S ∩ U ⊆ bag r ∩ bag c := fun a ha => by
      obtain ⟨x, hx⟩ := p.exists_mem_bag (Finset.mem_inter.mp ha).1
      obtain ⟨y, hy⟩ := q.exists_mem_bag (Finset.mem_inter.mp ha).2
      obtain ⟨w⟩ := hbag a ⟨(e x).val, (hb x).subset hx⟩ ⟨(f y).val, (hb' y).subset hy⟩
      exact Finset.mem_inter.mpr
        (mem_of_induce_walk_crosses_treeSide hT hc w (e x).property (hnot y))
    let E : p.Node ⊕ q.Node ≃ ι :=
      (e.toEquiv.sumCongr (f.toEquiv.trans (Equiv.subtypeEquivRight
        (Set.ext_iff.mp (hT.treeSide_compl_of_adj hc))))).trans (Equiv.Set.sumCompl _)
    have cross (x : p.Node) (y : q.Node) :
        T.Adj (e x) (f y) ↔ x = p.rootNode ∧ y = q.rootNode := by
      rw [← e.injective.eq_iff, ← f.injective.eq_iff, Subtype.ext_iff, Subtype.ext_iff, hr, hr']
      exact ⟨hT.eq_of_mem_treeSide_of_adj_notMem hc (e x).property (hnot y),
        fun h => by rwa [h.1, h.2]⟩
    refine ⟨_, attach p q sep, ⟨E, fun {a b} => ?_⟩, Sum.rec hb hb', hr⟩
    rcases a with x | x <;> rcases b with y | y
    · exact e.map_rel_iff.trans adj_inl_inl.symm
    · exact (cross x y).trans adj_inl_inr.symm
    · exact (T.adj_comm _ _).trans ((cross y x).trans adj_inr_inl.symm)
    · exact f.map_rel_iff.trans adj_inr_inr.symm

end JoinTree
end Cslib.Database
