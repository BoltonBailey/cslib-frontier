/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: candidate

public import CslibFrontier.Databases.Relational.Basic
public import CslibFrontier.Databases.Relational.JoinTree

/-!
# Yannakakis' algorithm for acyclic full conjunctive queries

Given a join tree and one finite table for each of its nodes, the algorithm

1. filters every parent table by its reduced children, from the leaves to the root (`bottomUp`);
2. filters every child table by its reduced parent, from the root to the leaves (`topDown`);
3. joins the reduced tables along the tree (`evaluate`).

A row over all attributes is an answer to the query when its restriction to each node's bag lies in
that node's table. The algorithm returns exactly the answers, and after the two passes no table has
a dangling row: the table at each node is the projection of the set of answers. The second
statement needs running intersection; the first does not.

The join tree is an input. `JoinTree.exists_iso_of_isTree` shows that every finite join tree in the
graph-theoretic sense can be supplied. Nothing is claimed about running time or about the size of
the intermediate joins.

The algorithm is due to Yannakakis [Yannakakis1981]. The definitions and theorems here are this
library's own formulation of it. The text of the paper was not consulted, so no statement below is
presented as a particular theorem of the paper.

## Main definitions

* `JoinTree.Tables`: the input of a query, one table for each node. `JoinTree.Tables.leaf` and
  `JoinTree.Tables.attach` build it along the tree.
* `JoinTree.bottomUp`, `JoinTree.topDown`, `JoinTree.reduce`: the semijoin passes.
* `JoinTree.evaluate`: the join along the tree.

## Main results

* `JoinTree.evaluate_reduce`: the semijoin passes preserve the full join.
* `JoinTree.mem_evaluate_reduce`: the algorithm returns exactly the answers to the query.
* `JoinTree.table_reduce`: the semijoin passes are a full reducer: each reduced table is the
  projection of the full join.

## References

* [M. Yannakakis, *Algorithms for Acyclic Database Schemes*][Yannakakis1981]
-/

public section

namespace Cslib.Database.JoinTree

variable {Attr : Type*} [DecidableEq Attr] {D : Attr → Type*} {R S T U : Finset Attr}

/-- A database instance for the query of a join tree: one finite table for each node, over the
attributes of that node's bag. -/
structure Tables (D : Attr → Type*) (p : JoinTree R S) where
  /-- The table at a node. -/
  table : (x : p.Node) → Table D (p.bag x)

namespace Tables

variable {p : JoinTree R S} {q : JoinTree T U} {sep : S ∩ U ⊆ R ∩ T}

/-- The instance of a single relation. -/
@[expose] def leaf (A : Table D S) : Tables D (.leaf S) where
  table _ := A

/-- Combine instances of the two parts of a join tree. -/
@[expose] def attach (d : Tables D p) (e : Tables D q) : Tables D (p.attach q sep) where
  table := Sum.rec d.table e.table

/-- The instance on the part of the tree that contains the root. -/
private def parent (d : Tables D (p.attach q sep)) : Tables D p where
  table x := d.table (.inl x)

/-- The instance on the attached subtree. -/
private def child (d : Tables D (p.attach q sep)) : Tables D q where
  table y := d.table (.inr y)

private theorem parent_attach (d : Tables D p) (e : Tables D q) :
    (d.attach (sep := sep) e).parent = d := rfl

private theorem child_attach (d : Tables D p) (e : Tables D q) :
    (d.attach (sep := sep) e).child = e := rfl

end Tables

/-- The table at the root. -/
@[expose] def root : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables D → Table D R
  | _, _, .leaf _, d => d.table ()
  | _, _, .attach p _ _, d => p.root ⟨fun x => d.table (.inl x)⟩

/-- Replace the table at the root. -/
private def replaceRoot : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables D → Table D R →
    p.Tables D
  | _, _, .leaf _, _, A => .leaf A
  | _, _, .attach p _ _, d, A => (p.replaceRoot d.parent A).attach d.child

private theorem root_replaceRoot (p : JoinTree R S) (d : p.Tables D) (A : Table D R) :
    p.root (p.replaceRoot d A) = A := by
  induction p with
  | leaf => rfl
  | attach p q _ ih _ => exact ih d.parent A

variable [∀ a, DecidableEq (D a)]

/-- Join the tables along the tree. -/
def evaluate : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables D → Table D S
  | _, _, .leaf _, d => d.table ()
  | _, _, .attach p q _, d => join (p.evaluate d.parent) (q.evaluate d.child)

/-- The bottom-up pass: filter every parent by its reduced children. -/
def bottomUp : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables D → p.Tables D
  | _, _, .leaf _, d => d
  | _, _, .attach p q _, d =>
      let l := p.bottomUp d.parent
      let r := q.bottomUp d.child
      (p.replaceRoot l (semijoin (p.root l) (q.root r))).attach r

/-- The top-down pass, with `A` as the new root table: filter every child by its reduced parent. -/
def topDown : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables D → Table D R →
    p.Tables D
  | _, _, .leaf _, _, A => .leaf A
  | _, _, .attach p q _, d, A =>
      (p.topDown d.parent A).attach (q.topDown d.child (semijoin (q.root d.child) A))

/-- The bottom-up pass followed by the top-down pass. -/
def reduce (p : JoinTree R S) (d : p.Tables D) : p.Tables D :=
  let u := p.bottomUp d
  p.topDown u (p.root u)

/-! ### Correctness of the result -/

/-- The join along the tree consists of the rows whose restriction to every bag lies in the table
at that node. -/
@[simp] theorem mem_evaluate (p : JoinTree R S) (d : p.Tables D) (t : Row D S) :
    t ∈ p.evaluate d ↔ ∀ x, Finset.restrict₂ (p.bag_subset x) t ∈ d.table x := by
  induction p with
  | leaf => exact ⟨fun h _ => h, fun h => h ()⟩
  | attach p q _ ihp ihq =>
    refine mem_join.trans <| (and_congr (ihp d.parent _) (ihq d.child _)).trans ?_
    exact ⟨fun h => Sum.rec h.1 h.2, fun h => ⟨fun x => h (.inl x), fun y => h (.inr y)⟩⟩

private theorem root_mem_of_mem_evaluate (p : JoinTree R S) (d : p.Tables D) {t : Row D S}
    (ht : t ∈ p.evaluate d) : Finset.restrict₂ p.root_subset t ∈ p.root d := by
  induction p with
  | leaf => exact ht
  | attach p q _ ih _ => exact ih d.parent (mem_join.mp ht).1

private theorem mem_evaluate_replaceRoot (p : JoinTree R S) (d : p.Tables D) {A : Table D R}
    (hA : A ⊆ p.root d) (t : Row D S) :
    t ∈ p.evaluate (p.replaceRoot d A) ↔
      t ∈ p.evaluate d ∧ Finset.restrict₂ p.root_subset t ∈ A := by
  induction p with
  | leaf => exact ⟨fun h => ⟨hA h, h⟩, fun h => h.2⟩
  | attach p q _ ih _ =>
    simp only [evaluate, replaceRoot, Tables.parent_attach, Tables.child_attach, mem_join,
      ih d.parent hA]
    exact and_right_comm

/-- The bottom-up pass preserves the full join. -/
theorem evaluate_bottomUp (p : JoinTree R S) (d : p.Tables D) :
    p.evaluate (p.bottomUp d) = p.evaluate d := by
  induction p with
  | leaf => rfl
  | attach p q _ ihp ihq =>
    ext t
    simp only [bottomUp, evaluate, Tables.parent_attach, Tables.child_attach, mem_join,
      mem_evaluate_replaceRoot p _ (semijoin_subset _ _), ← ihp d.parent, ← ihq d.child]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hp, hq⟩ => ⟨⟨hp, mem_semijoin.mpr ?_⟩, hq⟩⟩
    exact ⟨p.root_mem_of_mem_evaluate _ hp, _, q.root_mem_of_mem_evaluate _ hq,
      compatible_restrict (p.root_subset.trans Finset.subset_union_left)
        (q.root_subset.trans Finset.subset_union_right) t⟩

/-- The top-down pass keeps exactly the results whose root row lies in the new root table. -/
theorem mem_evaluate_topDown (p : JoinTree R S) (d : p.Tables D) {A : Table D R}
    (hA : A ⊆ p.root d) (t : Row D S) :
    t ∈ p.evaluate (p.topDown d A) ↔
      t ∈ p.evaluate d ∧ Finset.restrict₂ p.root_subset t ∈ A := by
  induction p with
  | leaf => exact ⟨fun h => ⟨hA h, h⟩, fun h => h.2⟩
  | attach p q _ ihp ihq =>
    simp only [topDown, evaluate, Tables.parent_attach, Tables.child_attach, mem_join,
      ihp d.parent hA, ihq d.child (semijoin_subset _ _)]
    refine ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
      fun ⟨⟨hp, hq⟩, ha⟩ => ⟨⟨hp, ha⟩, hq, mem_semijoin.mpr ?_⟩⟩
    exact ⟨q.root_mem_of_mem_evaluate _ hq, _, ha,
      compatible_restrict (q.root_subset.trans Finset.subset_union_right)
        (p.root_subset.trans Finset.subset_union_left) t⟩

/-- The two semijoin passes preserve the full join. -/
theorem evaluate_reduce (p : JoinTree R S) (d : p.Tables D) :
    p.evaluate (p.reduce d) = p.evaluate d := by
  rw [← p.evaluate_bottomUp d]
  ext t
  exact (p.mem_evaluate_topDown _ (Finset.Subset.refl _) t).trans
    (and_iff_left_of_imp (p.root_mem_of_mem_evaluate _))

/-- **Correctness of the algorithm.** Joining the reduced tables along the tree returns exactly
the rows whose restriction to every bag lies in the input table at that node. -/
theorem mem_evaluate_reduce (p : JoinTree R S) (d : p.Tables D) (t : Row D S) :
    t ∈ p.evaluate (p.reduce d) ↔
      ∀ x, Finset.restrict₂ (p.bag_subset x) t ∈ d.table x := by
  rw [evaluate_reduce, mem_evaluate]

/-! ### The semijoin passes are a full reducer -/

/-- Every row of `A` agrees with some row of `B`. -/
private def Supports (A : Table D R) (B : Table D T) : Prop :=
  ∀ r ∈ A, ∃ s ∈ B, Compatible r s

/-- Every parent row agrees with some row of each child. -/
private def UpwardConsistent : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables D → Prop
  | _, _, .leaf _, _ => True
  | _, _, .attach p q _, d =>
      p.UpwardConsistent d.parent ∧ q.UpwardConsistent d.child ∧
        Supports (p.root d.parent) (q.root d.child)

/-- Along every edge, each row of either table agrees with some row of the other. -/
private def PairwiseConsistent : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables D → Prop
  | _, _, .leaf _, _ => True
  | _, _, .attach p q _, d =>
      p.PairwiseConsistent d.parent ∧ q.PairwiseConsistent d.child ∧
        Supports (p.root d.parent) (q.root d.child) ∧ Supports (q.root d.child) (p.root d.parent)

private theorem root_topDown (p : JoinTree R S) (d : p.Tables D) (A : Table D R) :
    p.root (p.topDown d A) = A := by
  induction p with
  | leaf => rfl
  | attach p q _ ih _ => exact ih d.parent A

omit [∀ a, DecidableEq (D a)] in
private theorem UpwardConsistent.replaceRoot {p : JoinTree R S} {d : p.Tables D}
    (hd : p.UpwardConsistent d) {A : Table D R} (hA : A ⊆ p.root d) :
    p.UpwardConsistent (p.replaceRoot d A) := by
  induction p with
  | leaf => trivial
  | attach p q _ ih _ =>
    refine ⟨ih hd.1 hA, hd.2.1, fun r hr => hd.2.2 r (hA ?_)⟩
    simpa only [JoinTree.replaceRoot, Tables.parent_attach, root_replaceRoot] using hr

private theorem upwardConsistent_bottomUp (p : JoinTree R S) (d : p.Tables D) :
    p.UpwardConsistent (p.bottomUp d) := by
  induction p with
  | leaf => trivial
  | attach p q _ ihp ihq =>
    refine ⟨(ihp d.parent).replaceRoot (semijoin_subset _ _), ihq d.child, fun r hr => ?_⟩
    simp only [bottomUp, Tables.parent_attach, root_replaceRoot, mem_semijoin] at hr
    exact hr.2

private theorem UpwardConsistent.topDown {p : JoinTree R S} {d : p.Tables D}
    (hd : p.UpwardConsistent d) {A : Table D R} (hA : A ⊆ p.root d) :
    p.PairwiseConsistent (p.topDown d A) := by
  induction p with
  | leaf => trivial
  | attach p q _ ihp ihq =>
    refine ⟨ihp hd.1 hA, ihq hd.2.1 (semijoin_subset _ _), fun r hr => ?_, fun s hs => ?_⟩
    · simp only [JoinTree.topDown, Tables.parent_attach, Tables.child_attach, root_topDown,
        mem_semijoin] at hr ⊢
      obtain ⟨s, hs, hc⟩ := hd.2.2 r (hA hr)
      exact ⟨s, ⟨hs, r, hr, hc.symm⟩, hc⟩
    · simp only [JoinTree.topDown, Tables.parent_attach, Tables.child_attach, root_topDown,
        mem_semijoin] at hs ⊢
      exact hs.2

omit [∀ a, DecidableEq (D a)] in
/-- Running intersection lifts agreement of root rows to agreement of rows over the subtrees. -/
private theorem compatible_of_separator (sep : S ∩ U ⊆ R ∩ T) (hR : R ⊆ S) (hT : T ⊆ U)
    {u : Row D S} {v : Row D U}
    (h : Compatible (Finset.restrict₂ hR u) (Finset.restrict₂ hT v)) : Compatible u v := by
  intro a ha hb
  obtain ⟨ha', hb'⟩ := Finset.mem_inter.mp (sep (Finset.mem_inter.mpr ⟨ha, hb⟩))
  exact h a ha' hb'

private theorem PairwiseConsistent.exists_mem_evaluate {p : JoinTree R S} {d : p.Tables D}
    (hd : p.PairwiseConsistent d) :
    (∀ r ∈ p.root d, ∃ t ∈ p.evaluate d, Finset.restrict₂ p.root_subset t = r) ∧
      ∀ x, ∀ r ∈ d.table x, ∃ t ∈ p.evaluate d, Finset.restrict₂ (p.bag_subset x) t = r := by
  induction p with
  | leaf => exact ⟨fun r hr => ⟨r, hr, rfl⟩, fun _ r hr => ⟨r, hr, rfl⟩⟩
  | attach p q sep ihp ihq =>
    obtain ⟨hp, hq, hpq, hqp⟩ := hd
    have glue {u v} (hu : u ∈ p.evaluate d.parent) (hv : v ∈ q.evaluate d.child)
        (hc : Compatible (Finset.restrict₂ p.root_subset u) (Finset.restrict₂ q.root_subset v)) :
        ∃ t ∈ (attach p q sep).evaluate d, Finset.restrict₂ Finset.subset_union_left t = u ∧
          Finset.restrict₂ Finset.subset_union_right t = v := by
      have hl := restrict_combine_left u v
      have hr := restrict_combine_right
        (compatible_of_separator sep p.root_subset q.root_subset hc)
      exact ⟨combine u v, mem_join.mpr ⟨hl.symm ▸ hu, hr.symm ▸ hv⟩, hl, hr⟩
    have left (u) (hu : u ∈ p.evaluate d.parent) : ∃ t ∈ (attach p q sep).evaluate d,
        Finset.restrict₂ Finset.subset_union_left t = u := by
      obtain ⟨s, hs, hc⟩ := hpq _ (p.root_mem_of_mem_evaluate _ hu)
      obtain ⟨v, hv, rfl⟩ := (ihq hq).1 s hs
      obtain ⟨t, ht, h, -⟩ := glue hu hv hc
      exact ⟨t, ht, h⟩
    have right (v) (hv : v ∈ q.evaluate d.child) : ∃ t ∈ (attach p q sep).evaluate d,
        Finset.restrict₂ Finset.subset_union_right t = v := by
      obtain ⟨s, hs, hc⟩ := hqp _ (q.root_mem_of_mem_evaluate _ hv)
      obtain ⟨u, hu, rfl⟩ := (ihp hp).1 s hs
      obtain ⟨t, ht, -, h⟩ := glue hu hv hc.symm
      exact ⟨t, ht, h⟩
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := (ihp hp).1 r hr
      obtain ⟨t, ht, rfl⟩ := left u hu
      exact ⟨t, ht, rfl⟩
    · rintro (x | x) r hr
      · obtain ⟨u, hu, rfl⟩ := (ihp hp).2 x r hr
        obtain ⟨t, ht, rfl⟩ := left u hu
        exact ⟨t, ht, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := (ihq hq).2 x r hr
        obtain ⟨t, ht, rfl⟩ := right v hv
        exact ⟨t, ht, rfl⟩

/-- Every row left in the table at any node is the restriction of a row of the full join of the
input. -/
private theorem exists_mem_evaluate_of_mem_table_reduce (p : JoinTree R S) (d : p.Tables D)
    (x : p.Node) {r : Row D (p.bag x)} (hr : r ∈ (p.reduce d).table x) :
    ∃ t ∈ p.evaluate d, Finset.restrict₂ (p.bag_subset x) t = r := by
  rw [← evaluate_reduce]
  exact ((p.upwardConsistent_bottomUp d).topDown (Finset.Subset.refl _)).exists_mem_evaluate.2
    x r hr

/-- **The two semijoin passes are a full reducer.** The reduced table at each node is the
projection of the full join of the input to that node's bag. -/
theorem table_reduce (p : JoinTree R S) (d : p.Tables D) (x : p.Node) :
    (p.reduce d).table x = project (p.bag_subset x) (p.evaluate d) := by
  ext r
  rw [mem_project]
  refine ⟨p.exists_mem_evaluate_of_mem_table_reduce d x, ?_⟩
  rintro ⟨t, ht, rfl⟩
  rw [← p.evaluate_reduce] at ht
  exact (p.mem_evaluate _ _).mp ht x

end Cslib.Database.JoinTree
