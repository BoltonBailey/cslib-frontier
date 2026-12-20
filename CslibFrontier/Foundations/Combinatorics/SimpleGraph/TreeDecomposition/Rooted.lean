/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/TreeDecomposition/Rooted.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.Sort

/-!
# Rooted tree decompositions

A `SimpleGraph.RootedTreeDecomposition G n` is a tree decomposition whose nodes are `Fin (n + 1)`
and whose tree is given by a parent array: `parent 0 = 0` and `parent i < i` for `i ≠ 0`, so the
root is `0` and every parent precedes its children. This is the input format of dynamic
programming over tree decompositions: processing the nodes in decreasing order handles every
child before its parent.

Instead of the connectivity condition, the structure asks that each vertex `v` have a unique
*topmost* node: a node whose bag contains `v` and which is the root or whose parent's bag does not
contain `v`. This condition is decidable for concrete data and is equivalent to connectivity
(`SimpleGraph.RootedTreeDecomposition.preconnected_bag` and
`SimpleGraph.RootedTreeDecomposition.ofPreconnected`).

Every finite tree decomposition can be rooted and renumbered into this form with the same bags,
along a bijection of nodes that preserves tree adjacency
(`SimpleGraph.TreeDecomposition.exists_rooted`). As an application, every finite clique lies in a
single bag (`SimpleGraph.TreeDecomposition.exists_subset_bag_of_isClique`).

## Main definitions

* `SimpleGraph.RootedTreeDecomposition G n`: a tree decomposition given by a parent array on
  `Fin (n + 1)`.
* `SimpleGraph.RootedTreeDecomposition.top`: the topmost node whose bag contains a vertex.
* `SimpleGraph.RootedTreeDecomposition.toTreeDecomposition`: the underlying tree decomposition.

## Main results

* `SimpleGraph.TreeDecomposition.exists_rooted`: every finite tree decomposition is isomorphic,
  as a tree with bags, to a rooted one.
* `SimpleGraph.treewidth_le_iff_exists_rooted`: `G` has treewidth at most `k` if and only if it
  has a rooted decomposition of width at most `k`.
* `SimpleGraph.TreeDecomposition.exists_subset_bag_of_isClique`: every finite clique lies in some
  bag.
* `SimpleGraph.RootedTreeDecomposition.exists_forall_of_extend`: local assignments that extend
  from each parent bag to its children glue to one global assignment.
* `SimpleGraph.TreeDecomposition.card_le_width_add_one_of_isClique`: so a decomposition has width
  at least the size of any clique minus one.

## References

* [N. Robertson and P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986]
* [M. Cygan et al., *Parameterized Algorithms*, Section 7.2][CyganEtAl2015]
-/

public section

namespace SimpleGraph

universe uV uι

variable {V : Type uV} {ι : Type uι} {G : SimpleGraph V}

/-- A rooted tree decomposition of `G` on the nodes `Fin (n + 1)`, given by a parent array with
root `0` in which every parent precedes its children. Each vertex has a unique topmost node: a
node whose bag contains it and which is the root or whose parent's bag does not contain it. -/
structure RootedTreeDecomposition (G : SimpleGraph V) (n : ℕ) where
  /-- The parent of each node; the root `0` is its own parent. -/
  parent : Fin (n + 1) → Fin (n + 1)
  /-- The root is its own parent. -/
  parent_zero : parent 0 = 0
  /-- Parents precede their children. -/
  parent_lt (i : Fin (n + 1)) : i ≠ 0 → parent i < i
  /-- The bag of vertices at each node. -/
  bag : Fin (n + 1) → Finset V
  /-- Every vertex lies in some bag. -/
  exists_mem_bag (v : V) : ∃ i, v ∈ bag i
  /-- Both endpoints of every edge lie in a common bag. -/
  exists_adj_mem_bag ⦃u v : V⦄ : G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  /-- Each vertex has at most one topmost node. -/
  top_unique (v : V) (i j : Fin (n + 1)) :
    v ∈ bag i → (i = 0 ∨ v ∉ bag (parent i)) →
    v ∈ bag j → (j = 0 ∨ v ∉ bag (parent j)) → i = j

namespace RootedTreeDecomposition

variable {n : ℕ} (R : G.RootedTreeDecomposition n)

/-- `i` is a topmost node for `v`: its bag contains `v`, and it is the root or its parent's bag
does not contain `v`. -/
def IsTop (v : V) (i : Fin (n + 1)) : Prop :=
  v ∈ R.bag i ∧ (i = 0 ∨ v ∉ R.bag (R.parent i))

theorem isTop_iff_mem {v : V} {i : Fin (n + 1)} :
    R.IsTop v i ↔ v ∈ R.bag i ∧ (i = 0 ∨ v ∉ R.bag (R.parent i)) :=
  Iff.rfl

theorem parent_le (i : Fin (n + 1)) : R.parent i ≤ i :=
  (eq_or_ne i 0).elim (fun h => h ▸ R.parent_zero.le) fun h => (R.parent_lt i h).le

theorem parent_iterate_le (a : ℕ) (i : Fin (n + 1)) : R.parent^[a] i ≤ i :=
  Function.iterate_le_id_of_le_id R.parent_le a i

theorem parent_iterate_antitone (i : Fin (n + 1)) {a b : ℕ} (hab : a ≤ b) :
    R.parent^[b] i ≤ R.parent^[a] i :=
  Function.antitone_iterate_of_le_id R.parent_le hab i

/-- Climbing from a node whose bag contains `v` reaches a topmost node for `v` through bags that
all contain `v`. -/
theorem exists_isTop_of_mem {v : V} {i : Fin (n + 1)} (hi : v ∈ R.bag i) :
    ∃ a, R.IsTop v (R.parent^[a] i) ∧ ∀ b ≤ a, v ∈ R.bag (R.parent^[b] i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases htop : i = 0 ∨ v ∉ R.bag (R.parent i)
    · exact ⟨0, ⟨hi, htop⟩, fun b hb => Nat.le_zero.1 hb ▸ hi⟩
    · push Not at htop
      obtain ⟨a, ha, hle⟩ := ih (R.parent i) (R.parent_lt i htop.1) htop.2
      exact ⟨a + 1, by rwa [Function.iterate_succ_apply], fun
        | 0, _ => hi
        | b + 1, hb =>
          Function.iterate_succ_apply R.parent b i ▸ hle b (Nat.le_of_succ_le_succ hb)⟩

theorem isTop_unique {v : V} {i j : Fin (n + 1)} (hi : R.IsTop v i) (hj : R.IsTop v j) :
    i = j :=
  R.top_unique v i j hi.1 hi.2 hj.1 hj.2

theorem exists_isTop (v : V) : ∃ i, R.IsTop v i :=
  let ⟨_, hi⟩ := R.exists_mem_bag v
  let ⟨_, ha, _⟩ := R.exists_isTop_of_mem hi
  ⟨_, ha⟩

/-- The topmost node whose bag contains `v`. -/
noncomputable def top (v : V) : Fin (n + 1) := (R.exists_isTop v).choose

theorem isTop_top (v : V) : R.IsTop v (R.top v) := (R.exists_isTop v).choose_spec

theorem isTop_iff {v : V} {i : Fin (n + 1)} : R.IsTop v i ↔ i = R.top v :=
  ⟨fun h => R.isTop_unique h (R.isTop_top v), fun h => h ▸ R.isTop_top v⟩

theorem mem_bag_top (v : V) : v ∈ R.bag (R.top v) := (R.isTop_top v).1

theorem exists_iterate_eq_top {v : V} {s : Fin (n + 1)} (hs : v ∈ R.bag s) :
    ∃ a, R.parent^[a] s = R.top v :=
  let ⟨a, ha, _⟩ := R.exists_isTop_of_mem hs
  ⟨a, R.isTop_iff.1 ha⟩

theorem top_le_of_mem {v : V} {s : Fin (n + 1)} (hs : v ∈ R.bag s) : R.top v ≤ s :=
  let ⟨a, ha⟩ := R.exists_iterate_eq_top hs
  ha ▸ R.parent_iterate_le a s

/-- Climbing from a node whose bag contains `v`, every bag up to the topmost node for `v`
contains `v`. -/
theorem mem_bag_parent_iterate {v : V} {s : Fin (n + 1)} (hs : v ∈ R.bag s) {a : ℕ}
    (ha : R.parent^[a] s = R.top v) {b : ℕ} (hb : b ≤ a) :
    v ∈ R.bag (R.parent^[b] s) := by
  obtain ⟨a', ha', hle⟩ := R.exists_isTop_of_mem hs
  rcases le_or_gt b a' with hba' | hba'
  · exact hle b hba'
  · exact le_antisymm (R.isTop_iff.1 ha' ▸ R.parent_iterate_antitone s hba'.le)
      (ha ▸ R.parent_iterate_antitone s hb) ▸ R.mem_bag_top v

/-- If `u` and `w` are adjacent and the topmost node for `w` is numbered no later than the topmost
node for `u`, then the bag at the topmost node for `u` contains `w`. -/
theorem mem_bag_top_of_adj {u w : V} (huw : G.Adj u w) (h : R.top w ≤ R.top u) :
    w ∈ R.bag (R.top u) := by
  obtain ⟨s, hus, hws⟩ := R.exists_adj_mem_bag huw
  obtain ⟨a, ha⟩ := R.exists_iterate_eq_top hus
  obtain ⟨b, hb⟩ := R.exists_iterate_eq_top hws
  rcases le_or_gt a b with hab | hab
  · exact ha ▸ R.mem_bag_parent_iterate hws hb hab
  · exact le_antisymm (ha ▸ hb ▸ R.parent_iterate_antitone s hab.le) h ▸ R.mem_bag_top w

/-- Every finite clique lies in some bag of a rooted tree decomposition: the topmost node of the
clique vertex whose topmost node is numbered last. -/
theorem exists_subset_bag_of_isClique {K : Finset V} (hK : G.IsClique (K : Set V)) :
    ∃ i, K ⊆ R.bag i := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, Finset.empty_subset _⟩
  obtain ⟨u, huK, hu⟩ := K.exists_max_image R.top hne
  exact ⟨R.top u, fun w hwK => (eq_or_ne w u).elim (· ▸ R.mem_bag_top u) fun hwu =>
    R.mem_bag_top_of_adj (hK huK hwK hwu.symm) (hu w hwK)⟩

/-- A vertex in the bag of a node other than its topmost node also lies in the parent's bag. -/
theorem mem_bag_parent_of_top_ne {v : V} {i : Fin (n + 1)} (hi : v ∈ R.bag i)
    (hne : R.top v ≠ i) : v ∈ R.bag (R.parent i) :=
  by_contra fun h => hne (R.isTop_iff.1 ⟨hi, Or.inr h⟩).symm

/-- Gluing local assignments top-down along a rooted tree decomposition. If the root bag admits an
assignment satisfying `P`, and every assignment satisfying `P` at a parent extends to one at each
child that agrees on the vertices the two bags share, then one global assignment satisfies `P` at
every bag. -/
theorem exists_forall_of_extend {β : Sort*} {P : ∀ i, (R.bag i → β) → Prop}
    (hroot : ∃ f, P 0 f)
    (hstep : ∀ i ≠ 0, ∀ f, P (R.parent i) f → ∃ f', P i f' ∧
      ∀ v (hi : v ∈ R.bag i) (hp : v ∈ R.bag (R.parent i)), f' ⟨v, hi⟩ = f ⟨v, hp⟩) :
    ∃ g : V → β, ∀ i, P i fun v => g v := by
  -- Build `g` on the vertices whose topmost node precedes `m`, one node at a time.
  suffices h : ∀ m ≤ n + 1, ∃ g : ∀ v, (R.top v).val < m → β,
      ∀ i (hi : i.val < m), P i fun v => g v (Nat.lt_of_le_of_lt (R.top_le_of_mem v.property) hi) by
    obtain ⟨g, hg⟩ := h (n + 1) le_rfl
    exact ⟨fun v => g v (R.top v).isLt, fun i => hg i i.isLt⟩
  intro m hm
  induction m with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih (by omega)
    obtain ⟨f, hf, hfg⟩ : ∃ f, P ⟨m, hm⟩ f ∧
        ∀ v (hi : v ∈ R.bag ⟨m, hm⟩) (hlt : (R.top v).val < m), f ⟨v, hi⟩ = g v hlt := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · obtain ⟨f, hf⟩ := hroot
        exact ⟨f, hf, fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
      · have hne : (⟨m, hm⟩ : Fin (n + 1)) ≠ 0 := Fin.ne_of_gt hm0
        obtain ⟨f, hf, hfg⟩ := hstep ⟨m, hm⟩ hne _ (hg _ (R.parent_lt ⟨m, hm⟩ hne))
        exact ⟨f, hf, fun v hi hlt =>
          hfg v hi (R.mem_bag_parent_of_top_ne hi (Fin.ne_of_lt hlt))⟩
    have htop {v} (hv : (R.top v).val < m + 1) (h : ¬(R.top v).val < m) : v ∈ R.bag ⟨m, hm⟩ :=
      (Fin.ext (show (R.top v).val = m by omega) : R.top v = ⟨m, hm⟩) ▸ R.mem_bag_top v
    refine ⟨fun v hv => if h : (R.top v).val < m then g v h else f ⟨v, htop hv h⟩,
      fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · convert hg i hi using 2 with v
      exact dite_eq_left _
    · obtain rfl : i = ⟨m, hm⟩ := Fin.ext hi
      convert hf using 2 with v
      dsimp only
      split_ifs with h
      · exact (hfg v v.property h).symm
      · rfl

/-- The index tree of a rooted tree decomposition. -/
def tree : SimpleGraph (Fin (n + 1)) := parentTree R.parent

theorem tree_eq : R.tree = parentTree R.parent := by rw [tree]

theorem reachable_top {v : V} {i : Fin (n + 1)} (hi : v ∈ R.bag i) :
    (R.tree.induce {j | v ∈ R.bag j}).Reachable ⟨i, hi⟩ ⟨R.top v, R.mem_bag_top v⟩ := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases htop : i = 0 ∨ v ∉ R.bag (R.parent i)
    · exact R.isTop_iff.1 ⟨hi, htop⟩ ▸ .rfl
    · push Not at htop
      exact (Adj.reachable (G := R.tree.induce {j | v ∈ R.bag j})
        (R.tree_eq ▸ parentTree_adj_self R.parent_lt htop.1)).trans
        (ih _ (R.parent_lt i htop.1) htop.2)

/-- The nodes whose bags contain a given vertex induce a connected subtree. -/
theorem preconnected_bag (v : V) : (R.tree.induce {j | v ∈ R.bag j}).Preconnected :=
  fun ⟨_, hi⟩ ⟨_, hj⟩ => (R.reachable_top hi).trans (R.reachable_top hj).symm

/-- The tree decomposition underlying a rooted tree decomposition. -/
def toTreeDecomposition : G.TreeDecomposition (Fin (n + 1)) where
  tree := R.tree
  isTree := R.tree_eq ▸ parentTree_isTree R.parent_lt
  bag := R.bag
  exists_mem_bag := R.exists_mem_bag
  exists_adj_mem_bag := R.exists_adj_mem_bag
  preconnected_bag := R.preconnected_bag

@[simp] theorem toTreeDecomposition_bag : R.toTreeDecomposition.bag = R.bag := by
  dsimp [toTreeDecomposition]

@[simp] theorem toTreeDecomposition_tree : R.toTreeDecomposition.tree = parentTree R.parent := by
  dsimp [toTreeDecomposition]
  exact R.tree_eq

/-- Build a rooted tree decomposition from the connectivity condition of tree decompositions in
place of the uniqueness of topmost nodes. -/
def ofPreconnected (parent : Fin (n + 1) → Fin (n + 1)) (parent_zero : parent 0 = 0)
    (parent_lt : ∀ i, i ≠ 0 → parent i < i) (bag : Fin (n + 1) → Finset V)
    (exists_mem_bag : ∀ v, ∃ i, v ∈ bag i)
    (exists_adj_mem_bag : ∀ ⦃u v⦄, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i)
    (preconnected_bag : ∀ v, ((parentTree parent).induce {i | v ∈ bag i}).Preconnected) :
    G.RootedTreeDecomposition n where
  parent := parent
  parent_zero := parent_zero
  parent_lt := parent_lt
  bag := bag
  exists_mem_bag := exists_mem_bag
  exists_adj_mem_bag := exists_adj_mem_bag
  top_unique v _ _ hi hit hj hjt :=
    eq_of_preconnected_parentTree parent_zero parent_lt (preconnected_bag v) hi hit hj hjt

/-- The width of a rooted tree decomposition: the largest bag size minus one. -/
def width : ℕ := R.toTreeDecomposition.width

@[simp] theorem width_toTreeDecomposition : R.toTreeDecomposition.width = R.width := by
  rw [width]

theorem width_le_iff {k : ℕ} : R.width ≤ k ↔ ∀ i, (R.bag i).card ≤ k + 1 := by
  rw [← width_toTreeDecomposition, TreeDecomposition.width_le_iff, toTreeDecomposition_bag]

theorem card_bag_le (i : Fin (n + 1)) : (R.bag i).card ≤ R.width + 1 :=
  R.width_le_iff.1 le_rfl i

/-- In every nonempty finite vertex set `S` some vertex `u` has at most `width` neighbours in `S`:
`u` and its neighbours in `S` all lie in one bag. Take `u ∈ S` whose topmost node is numbered
last. -/
theorem exists_card_filter_adj_le_width [DecidableRel G.Adj] {S : Finset V}
    (hS : S.Nonempty) : ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ R.width := by
  classical
  obtain ⟨u, huS, hu⟩ := S.exists_max_image R.top hS
  have hsub : insert u (S.filter (G.Adj u)) ⊆ R.bag (R.top u) :=
    Finset.insert_subset (R.mem_bag_top u) fun w hw =>
      R.mem_bag_top_of_adj (Finset.mem_filter.1 hw).2 (hu w (Finset.mem_filter.1 hw).1)
  have hnot : u ∉ S.filter (G.Adj u) := fun h => G.loopless.irrefl u (Finset.mem_filter.1 h).2
  exact ⟨u, huS, by finset_card [R.card_bag_le (R.top u)]⟩

end RootedTreeDecomposition

/-- **Numbering a finite tree by depth.** The nodes of a finite tree `T` can be numbered
`0, …, n` so that `T` becomes a parent-array tree: root `T` at the node numbered `0` and number the
nodes by depth, breaking ties arbitrarily; parents then precede their children. -/
private theorem IsTree.exists_equiv_parentTree [Finite ι] {T : SimpleGraph ι} (hT : T.IsTree) :
    ∃ (n : ℕ) (e : Fin (n + 1) ≃ ι) (parent : Fin (n + 1) → Fin (n + 1)),
      parent 0 = 0 ∧ (∀ i, i ≠ 0 → parent i < i) ∧
        ∀ i j, (parentTree parent).Adj i j ↔ T.Adj (e i) (e j) := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := hT.connected.nonempty
  obtain ⟨r⟩ := hT.connected.nonempty
  -- Order the nodes by depth, breaking ties by an arbitrary enumeration.
  let key : ι → ℕ ×ₗ Fin (Fintype.card ι) := fun t =>
    toLex ((hT.pathTo r t).length, Fintype.equivFin ι t)
  have hkey : Function.Injective key := fun _ _ h =>
    (Fintype.equivFin ι).injective (congrArg (fun x => (ofLex x).2) h)
  let _ : LinearOrder ι := LinearOrder.lift' key hkey
  have hpar (t : ι) (ht : t ≠ r) : hT.parent r t < t :=
    Prod.Lex.toLex_lt_toLex.2 <| Or.inl (hT.length_pathTo_parent r ht ▸ Nat.lt_succ_self _)
  have hr_le (t : ι) : r ≤ t :=
    (eq_or_ne t r).elim (· ▸ le_rfl) fun ht =>
      le_of_lt <| Prod.Lex.toLex_lt_toLex.2 <|
        Or.inl (hT.pathTo_self r ▸ hT.length_pathTo_parent r ht ▸ Nat.succ_pos _)
  -- Number the nodes in this order; the root gets `0`.
  let e : Fin (Fintype.card ι - 1 + 1) ≃o ι :=
    monoEquivOfFin ι (Nat.sub_add_cancel Fintype.card_pos).symm
  have he0 : e 0 = r :=
    le_antisymm ((e.monotone (Fin.zero_le _)).trans_eq (e.apply_symm_apply r)) (hr_le _)
  have he_iff (i : _) : i = 0 ↔ e i = r := by rw [← he0, e.injective.eq_iff]
  let parent : Fin _ → Fin _ := fun i => e.symm (hT.parent r (e i))
  have parent_lt (i : _) (hi : i ≠ 0) : parent i < i := by
    simpa [parent] using e.symm.strictMono (hpar (e i) (mt (he_iff i).2 hi))
  refine ⟨_, e.toEquiv, parent, e.symm_apply_eq.mpr (he0 ▸ hT.parent_self r), parent_lt,
    fun i j => ?_⟩
  rw [parentTree_adj parent_lt, hT.adj_iff_parent r]
  simp only [parent, ne_eq, he_iff, OrderIso.symm_apply_eq, OrderIso.coe_toEquiv]

/-! ### Rooting a tree decomposition -/

namespace TreeDecomposition

/-- Every tree decomposition with finitely many nodes can be rooted and renumbered: there is a
rooted tree decomposition with the same bags whose parent-array tree corresponds to the index tree
along a bijection of nodes. -/
theorem exists_rooted [Finite ι] (D : G.TreeDecomposition ι) :
    ∃ n, ∃ R : G.RootedTreeDecomposition n, ∃ e : Fin (n + 1) ≃ ι,
      (∀ i, R.bag i = D.bag (e i)) ∧ ∀ i j, R.tree.Adj i j ↔ D.tree.Adj (e i) (e j) := by
  classical
  -- Renumber the index tree as a parent-array tree and carry the bags along.
  obtain ⟨n, e, parent, parent_zero, parent_lt, hadj⟩ := D.isTree.exists_equiv_parentTree
  refine ⟨n, RootedTreeDecomposition.ofPreconnected parent parent_zero parent_lt
    (fun i => D.bag (e i))
    (fun v => let ⟨t, ht⟩ := D.exists_mem_bag v; ⟨e.symm t, by simpa using ht⟩)
    (fun _ _ huv => let ⟨t, ht⟩ := D.exists_adj_mem_bag huv; ⟨e.symm t, by simpa using ht⟩)
    (fun v => ?_), e, fun _ => rfl, hadj⟩
  let f : D.tree.induce {t | v ∈ D.bag t} →g
      (parentTree parent).induce {i | v ∈ D.bag (e i)} :=
    ⟨fun t => ⟨e.symm t, by
      rw [Set.mem_ofPred_eq, e.apply_symm_apply]
      exact t.property⟩, fun h => by simpa [hadj] using h⟩
  exact (D.preconnected_bag v).map f fun ⟨i, hi⟩ =>
    ⟨⟨e i, hi⟩, Subtype.ext (e.symm_apply_apply i)⟩

/-- Every tree decomposition with finitely many nodes has a rooted one of the same width. -/
theorem exists_rooted_width_eq [Fintype ι] (D : G.TreeDecomposition ι) :
    ∃ n, ∃ R : G.RootedTreeDecomposition n, R.width = D.width := by
  obtain ⟨n, R, e, he, -⟩ := D.exists_rooted
  exact ⟨n, R, le_antisymm (R.width_le_iff.2 fun i => he i ▸ D.card_bag_le _)
    (D.width_le_iff.2 fun t => by simpa [he] using R.card_bag_le (e.symm t))⟩

/-- Every finite clique lies in a single bag of a tree decomposition with finitely many nodes. -/
theorem exists_subset_bag_of_isClique [Finite ι] (D : G.TreeDecomposition ι) {K : Finset V}
    (hK : G.IsClique (K : Set V)) : ∃ t, K ⊆ D.bag t :=
  let ⟨_, R, e, he, _⟩ := D.exists_rooted
  let ⟨i, hi⟩ := R.exists_subset_bag_of_isClique hK
  ⟨e i, he i ▸ hi⟩

/-- In every nonempty finite vertex set `S` some vertex has at most `width` neighbours in `S`. -/
theorem exists_card_filter_adj_le_width [Fintype ι] [DecidableRel G.Adj]
    (D : G.TreeDecomposition ι) {S : Finset V} (hS : S.Nonempty) :
    ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ D.width :=
  let ⟨_, R, hR⟩ := D.exists_rooted_width_eq
  let ⟨u, huS, hu⟩ := R.exists_card_filter_adj_le_width hS
  ⟨u, huS, hR ▸ hu⟩

/-- A tree decomposition has width at least the size of any finite clique minus one. -/
theorem card_le_width_add_one_of_isClique [Fintype ι] (D : G.TreeDecomposition ι) {K : Finset V}
    (hK : G.IsClique (K : Set V)) : K.card ≤ D.width + 1 :=
  let ⟨t, ht⟩ := D.exists_subset_bag_of_isClique hK
  (Finset.card_le_card ht).trans (D.card_bag_le t)

end TreeDecomposition

/-- A graph on a finite vertex type has treewidth at most `k` if and only if it has a rooted tree
decomposition of width at most `k`. -/
theorem treewidth_le_iff_exists_rooted [Finite V] {k : ℕ} :
    G.treewidth ≤ k ↔ ∃ n, ∃ R : G.RootedTreeDecomposition n, R.width ≤ k := by
  refine ⟨fun h => ?_, fun ⟨_, R, hR⟩ => (treewidth_le_width R.toTreeDecomposition).trans hR⟩
  obtain ⟨_, D, hD⟩ := treewidth_le_iff.1 h
  obtain ⟨n, R, hR⟩ := D.exists_rooted_width_eq
  exact ⟨n, R, hR.trans_le hD⟩

end SimpleGraph
