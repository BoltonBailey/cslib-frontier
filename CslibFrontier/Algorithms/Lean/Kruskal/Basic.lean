/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.Spec
public import CslibFrontier.DataStructure.StateTransition.Resource
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Kruskal's Minimum Spanning Forest and Tree Algorithm

This module formalizes Kruskal's greedy algorithm for minimum-weight spanning forests and minimum
spanning trees on finite multigraphs over `Fin n`, together with its functional correctness,
global optimality, distinct-weight uniqueness, and `Cslib.DataStructure` disjoint-set client
specification. Machine-level Word-RAM running-time bounds live in
`CslibFrontier.Algorithms.WordRAM.Kruskal`.

## Mathematical model and source mapping

An input multigraph on `n` vertices is represented as a finite list `es : List (WeightedEdge n W)`
of undirected weighted edges `(u, v, weight)` with `u v : Fin n` (allowing parallel edges,
self-loops, disconnected graphs, and negative or duplicate weights). Connectivity is tracked via
`Cslib.DataStructure.DisjointSet.Partition n`:

* `edgePartitionFrom p es` folds `Partition.merge` across `es` starting from `p`, and
  `edgePartition es := edgePartitionFrom (Partition.discrete n) es` is the induced
  connected-component partition on `Fin n`.
* `IsAcyclic F` states the exact component-edge conservation law
  `(edgePartition F).numComponents + F.length = n`: starting from `n` isolated vertices, every edge
  in `F` merges two previously distinct connected components. The companion module
  `CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph` bridges `IsAcyclic`, `IsSpanningForest`, and
  `IsSpanningTree` to Mathlib's `SimpleGraph.IsAcyclic`, maximal acyclic subgraphs, and
  `SimpleGraph.IsTree`.
* `IsSpanningForest es F` requires `F.Subperm es`, `IsAcyclic F`, and
  `edgePartition F = edgePartition es` (matching maximal forest subgraphs of `es`).

Primary-source correspondence:

* **[Cormen et al., Chapter 23, Section 23.1 (Theorem 23.1, pp. 626–628, and Corollary 23.2,
  p. 628) and Section 23.2 (`MST-KRUSKAL`, pp. 631–633)][CLRS2009]**: `[CLRS2009]` formulates
  Theorem 23.1 and `MST-KRUSKAL` for connected, simple undirected graphs with real-valued edge
  weights. Here `kruskalEdges` sorts `es` in nondecreasing weight order via `List.mergeSort` and
  scans the sorted list, accepting each edge whose endpoints lie in distinct components;
  `kruskalEdges_isMinSpanningForest` generalizes global weight optimality to arbitrary finite
  multigraphs (connected or disconnected, with parallel edges, self-loops, and negative or equal
  weights) over any `[AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]`, and
  `kruskalEdges_isMinSpanningTree` specializes to connected inputs
  (`(edgePartition es).numComponents = 1`).
* **[Kruskal, Opening paragraph, Construction A, and uniqueness proof, pp. 48–50][Kruskal1956]**:
  Kruskal's original paper assumes a finite connected graph with distinct positive real edge lengths
  and proves (`T = A_{n-1}`, p. 50) that Construction A yields the unique shortest spanning subtree.
  Here `perm_kruskalEdges_of_isMinSpanningForest_of_nodup_weights` generalizes uniqueness (up to
  list permutation, hence exact edge-multiset equality) to arbitrary finite multigraphs (connected
  or disconnected) with distinct weights in any `[AddCancelCommMonoid W] [LinearOrder W]
  [IsOrderedCancelAddMonoid W]`.
* `realized_kruskal` decouples Kruskal's cycle-filtering pass from any particular disjoint-set
  realization: for any `Cslib.DataStructure.StateTransitionImpl` and `Cslib.DataStructure.Bound`
  for `DisjointSet.spec n` there is an execution of `kruskalClient (sortEdges es)` returning
  `kruskalEdges es` whose total cost is at most the certificate's total charge.

## Main definitions

* `WeightedEdge`, `totalWeight`: weighted undirected multigraph edges on `Fin n` and edge-list
  weight sum.
* `edgePartitionFrom`, `edgePartition`: connected-component partitions induced by an edge list.
* `IsAcyclicFrom`, `IsAcyclic`, `IsSpanningForest`, `IsSpanningTree`, `IsMinSpanningForest`,
  `IsMinSpanningTree`: forest, spanning-forest, spanning-tree, and minimum-weight predicates.
* `kruskalScan`, `sortEdges`, `kruskalEdges`: pure Kruskal scan, weight merge-sort, and Kruskal's
  algorithm.
* `kruskalClient`: `DisjointSet.spec n` client for the Kruskal cycle-filtering pass.

## Main results

* `rel_edgePartitionFrom_iff_eqvGen`, `rel_edgePartition_iff_eqvGen`: exact `Relation.EqvGen`
  characterization of edge-induced partitions.
* `numComponents_le_edgePartitionFrom_add_length`, `isAcyclicFrom_cons`: component-count lower bound
  and inductive characterization of relative acyclicity.
* `kruskalEdges_isSpanningForest`, `kruskalEdges_isMinSpanningForest`,
  `kruskalEdges_isMinSpanningTree`: Kruskal's algorithm computes a minimum-weight spanning forest
  (and a minimum spanning tree when connected).
* `perm_kruskalEdges_of_isMinSpanningForest_of_nodup_weights`: uniqueness of the minimum spanning
  forest up to permutation when edge weights are pairwise distinct.
* `realized_kruskal`: for any realization of `DisjointSet.spec n` with a resource bound, existence
  of a `Cslib.DataStructure` execution of the Kruskal client that returns `kruskalEdges es` within
  that bound.

## References

* [J. B. Kruskal, Jr., *On the Shortest Spanning Subtree of a Graph and the Traveling Salesman
  Problem*][Kruskal1956]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 23][CLRS2009]
-/

public section

namespace Cslib.Algorithms.Lean.Kruskal

open Cslib.DataStructure Cslib.DataStructure.DisjointSet

/-! ### Weighted edges and edge-induced partitions -/

/-- A weighted undirected edge on `Fin n` (allowing parallel edges and self-loops). -/
structure WeightedEdge (n : ℕ) (W : Type) where
  /-- First endpoint. -/
  u : Fin n
  /-- Second endpoint. -/
  v : Fin n
  /-- Edge weight. -/
  weight : W
  deriving Repr

namespace WeightedEdge

variable {n : ℕ} {W : Type}

instance instDecidableEq [DecidableEq W] : DecidableEq (WeightedEdge n W) := fun a b =>
  if hu : a.u = b.u then
    if hv : a.v = b.v then
      if hw : a.weight = b.weight then
        isTrue (by cases a; cases b; subst hu hv hw; rfl)
      else
        isFalse fun h => hw (congrArg weight h)
    else
      isFalse fun h => hv (congrArg v h)
  else
    isFalse fun h => hu (congrArg u h)

/-- Endpoint pair `(e.u, e.v)` forgetting the weight, for interoperability with unweighted
`DisjointSet.spanningForestEdges`. -/
@[expose] def endpoints (e : WeightedEdge n W) : Fin n × Fin n :=
  (e.u, e.v)

@[simp]
theorem endpoints_fst (e : WeightedEdge n W) : e.endpoints.1 = e.u := rfl

@[simp]
theorem endpoints_snd (e : WeightedEdge n W) : e.endpoints.2 = e.v := rfl

end WeightedEdge

/-- Total weight of an edge list. -/
@[expose] def totalWeight {n : ℕ} {W : Type} [AddCommMonoid W]
    (es : List (WeightedEdge n W)) : W :=
  (es.map WeightedEdge.weight).sum

@[simp]
theorem totalWeight_nil {n : ℕ} {W : Type} [AddCommMonoid W] :
    totalWeight ([] : List (WeightedEdge n W)) = 0 := rfl

@[simp]
theorem totalWeight_cons {n : ℕ} {W : Type} [AddCommMonoid W]
    (e : WeightedEdge n W) (es : List (WeightedEdge n W)) :
    totalWeight (e :: es) = e.weight + totalWeight es := by
  simp [totalWeight]

@[simp]
theorem totalWeight_append {n : ℕ} {W : Type} [AddCommMonoid W]
    (es₁ es₂ : List (WeightedEdge n W)) :
    totalWeight (es₁ ++ es₂) = totalWeight es₁ + totalWeight es₂ := by
  simp [totalWeight]

/-- Permuting an edge list preserves its total weight. -/
theorem Perm.totalWeight_eq {n : ℕ} {W : Type} [AddCommMonoid W]
    {es₁ es₂ : List (WeightedEdge n W)} (h : es₁.Perm es₂) :
    totalWeight es₁ = totalWeight es₂ :=
  (h.map WeightedEdge.weight).sum_eq

/-- Deleting edges of nonnegative weight does not increase the total weight. -/
theorem Sublist.totalWeight_le {n : ℕ} {W : Type}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {es₁ es₂ : List (WeightedEdge n W)} (h : es₁.Sublist es₂)
    (hnonneg : ∀ e ∈ es₂, 0 ≤ e.weight) :
    totalWeight es₁ ≤ totalWeight es₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => exact le_add_of_nonneg_of_le (hnonneg _ (by simp)) (ih (hnonneg · <| .tail _ ·))
  | cons_cons _ _ ih => exact add_le_add le_rfl (ih (hnonneg · <| .tail _ ·))

/-- Partition obtained by merging the endpoints of every edge in `es` starting from `p`. -/
@[expose] def edgePartitionFrom {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) : Partition n :=
  es.foldl (fun acc e => acc.merge e.u e.v) p

/-- Connected-component partition of `Fin n` induced by `es`. -/
@[expose] def edgePartition {n : ℕ} {W : Type} (es : List (WeightedEdge n W)) : Partition n :=
  edgePartitionFrom (Partition.discrete n) es

@[simp]
theorem edgePartitionFrom_nil {n : ℕ} {W : Type} (p : Partition n) :
    edgePartitionFrom p ([] : List (WeightedEdge n W)) = p := rfl

@[simp]
theorem edgePartitionFrom_cons {n : ℕ} {W : Type} (p : Partition n)
    (e : WeightedEdge n W) (es : List (WeightedEdge n W)) :
    edgePartitionFrom p (e :: es) = edgePartitionFrom (p.merge e.u e.v) es := rfl

@[simp]
theorem edgePartitionFrom_append {n : ℕ} {W : Type} (p : Partition n)
    (es₁ es₂ : List (WeightedEdge n W)) :
    edgePartitionFrom p (es₁ ++ es₂) = edgePartitionFrom (edgePartitionFrom p es₁) es₂ := by
  simp [edgePartitionFrom]

@[simp]
theorem edgePartition_nil {n : ℕ} {W : Type} :
    edgePartition ([] : List (WeightedEdge n W)) = Partition.discrete n := rfl

/-- `edgePartitionFrom p es` is the final partition reached by
`DisjointSet.spanningForestEdges WeightedEdge.endpoints es`. -/
theorem edgePartitionFrom_eq_eval_spanningForestEdges {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    edgePartitionFrom p es =
      (eval (DisjointSet.spec n)
        (DisjointSet.spanningForestEdges WeightedEdge.endpoints es) p).2 := by
  induction es generalizing p <;> simp_all

/-- Exact equivalence-closure characterization of `edgePartitionFrom p es`. -/
theorem rel_edgePartitionFrom_iff_eqvGen {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) (a b : Fin n) :
    (edgePartitionFrom p es).rel a b = true ↔
      Relation.EqvGen (fun x y => p.rel x y = true ∨ ∃ e ∈ es, x = e.u ∧ y = e.v) a b :=
  edgePartitionFrom_eq_eval_spanningForestEdges p es ▸ spanningForestEdges_rel_iff_eqvGen _ es p a b

/-- Two vertices are in the same component of `edgePartition es` iff they are connected by the
equivalence closure of the edges in `es`. -/
theorem rel_edgePartition_iff_eqvGen {n : ℕ} {W : Type}
    (es : List (WeightedEdge n W)) (a b : Fin n) :
    (edgePartition es).rel a b = true ↔
      Relation.EqvGen (fun x y => ∃ e ∈ es, x = e.u ∧ y = e.v) a b :=
  (rel_edgePartitionFrom_iff_eqvGen _ es a b).trans ⟨Relation.eqvGen_le (fun x y h =>
    h.elim (Partition.rel_discrete_eq_true.mp · ▸ .refl x) (fun he => .rel x y he)) _ _,
    (·.mono fun _ _ => .inr)⟩

/-- Every edge in `es` relates its endpoints in `edgePartitionFrom p es`. -/
theorem rel_edgePartitionFrom_of_mem {n : ℕ} {W : Type} (p : Partition n)
    {e : WeightedEdge n W} {es : List (WeightedEdge n W)} (he : e ∈ es) :
    (edgePartitionFrom p es).rel e.u e.v = true :=
  (rel_edgePartitionFrom_iff_eqvGen p es e.u e.v).mpr (.rel _ _ (.inr ⟨e, he, rfl, rfl⟩))

/-- `edgePartitionFrom` is invariant under edge-list permutations. -/
theorem Perm.edgePartitionFrom_eq {n : ℕ} {W : Type}
    {es₁ es₂ : List (WeightedEdge n W)} (h : es₁.Perm es₂) (p : Partition n) :
    edgePartitionFrom p es₁ = edgePartitionFrom p es₂ :=
  Partition.ext fun _ _ => Bool.eq_iff_iff.mpr <| by
    simp only [rel_edgePartitionFrom_iff_eqvGen, h.mem_iff]

/-- `edgePartition` is invariant under edge-list permutations. -/
theorem Perm.edgePartition_eq {n : ℕ} {W : Type}
    {es₁ es₂ : List (WeightedEdge n W)} (h : es₁.Perm es₂) :
    edgePartition es₁ = edgePartition es₂ :=
  Perm.edgePartitionFrom_eq h (Partition.discrete n)

/-- Merging `(x, y)` before folding `es` is equal to folding `es` and then merging `(x, y)`. -/
theorem edgePartitionFrom_merge {n : ℕ} {W : Type} (p : Partition n) (x y : Fin n)
    (es : List (WeightedEdge n W)) :
    edgePartitionFrom (p.merge x y) es = (edgePartitionFrom p es).merge x y := by
  simpa [edgePartitionFrom, List.foldl_map] using Perm.edgePartitionFrom_eq
    (List.perm_append_singleton (.mk x y ()) (es.map fun e => .mk e.u e.v ())).symm p

/-- Each edge reduces the number of connected components by at most `1`. -/
theorem numComponents_le_edgePartitionFrom_add_length {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    p.numComponents ≤ (edgePartitionFrom p es).numComponents + es.length :=
  (edgePartitionFrom_eq_eval_spanningForestEdges p es ▸
    spanningForestEdges_numComponents_add_length WeightedEdge.endpoints es p).symm.trans_le <|
    Nat.add_le_add_left (spanningForestEdges_sublist _ es p).length_le _

/-! ### Relative acyclicity, spanning forests, and spanning trees -/

/-- `F` is acyclic relative to an initial partition `p` when every edge in `F` merges two distinct
components, decreasing the component count by `F.length`. -/
@[expose] def IsAcyclicFrom {n : ℕ} {W : Type} (p : Partition n)
    (F : List (WeightedEdge n W)) : Prop :=
  (edgePartitionFrom p F).numComponents + F.length = p.numComponents

/-- An edge list `F` on `Fin n` is acyclic (a forest) when each edge merges two distinct connected
components starting from `Partition.discrete n`, i.e.,
`(edgePartition F).numComponents + F.length = n`. -/
@[expose] def IsAcyclic {n : ℕ} {W : Type} (F : List (WeightedEdge n W)) : Prop :=
  IsAcyclicFrom (Partition.discrete n) F

instance instDecidableIsAcyclicFrom {n : ℕ} {W : Type} (p : Partition n)
    (F : List (WeightedEdge n W)) : Decidable (IsAcyclicFrom p F) :=
  inferInstanceAs
    (Decidable ((edgePartitionFrom p F).numComponents + F.length = p.numComponents))

instance instDecidableIsAcyclic {n : ℕ} {W : Type} (F : List (WeightedEdge n W)) :
    Decidable (IsAcyclic F) :=
  instDecidableIsAcyclicFrom (Partition.discrete n) F

@[simp]
theorem isAcyclicFrom_nil {n : ℕ} {W : Type} (p : Partition n) :
    IsAcyclicFrom p ([] : List (WeightedEdge n W)) := by
  simp [IsAcyclicFrom]

@[simp]
theorem isAcyclic_nil {n : ℕ} {W : Type} :
    IsAcyclic ([] : List (WeightedEdge n W)) := by
  simp [IsAcyclic]

theorem isAcyclic_iff {n : ℕ} {W : Type} (F : List (WeightedEdge n W)) :
    IsAcyclic F ↔ (edgePartition F).numComponents + F.length = n := by
  simp [IsAcyclic, IsAcyclicFrom, edgePartition]

attribute [local grind =] edgePartitionFrom_nil edgePartitionFrom_cons

/-- Inductive characterization of relative acyclicity: `e :: F` is acyclic over `p` iff `e`'s
endpoints lie in distinct classes of `p` and `F` is acyclic over `p.merge e.u e.v`. -/
theorem isAcyclicFrom_cons {n : ℕ} {W : Type} {p : Partition n} {e : WeightedEdge n W}
    {F : List (WeightedEdge n W)} :
    IsAcyclicFrom p (e :: F) ↔ p.rel e.u e.v = false ∧ IsAcyclicFrom (p.merge e.u e.v) F := by
  have := numComponents_le_edgePartitionFrom_add_length p F
  cases hr : p.rel e.u e.v <;>
    grind [IsAcyclicFrom, Partition.numComponents_merge_of_not_rel, Partition.merge_of_rel]

/-- Relative acyclicity is invariant under edge-list permutations. -/
theorem Perm.isAcyclicFrom_iff {n : ℕ} {W : Type} {p : Partition n}
    {F₁ F₂ : List (WeightedEdge n W)} (h : F₁.Perm F₂) :
    IsAcyclicFrom p F₁ ↔ IsAcyclicFrom p F₂ := by
  simp only [IsAcyclicFrom, Perm.edgePartitionFrom_eq h p, h.length_eq]

/-- Acyclicity is invariant under edge-list permutations. -/
theorem Perm.isAcyclic_iff {n : ℕ} {W : Type} {F₁ F₂ : List (WeightedEdge n W)}
    (h : F₁.Perm F₂) : IsAcyclic F₁ ↔ IsAcyclic F₂ :=
  Perm.isAcyclicFrom_iff h

/-- Every acyclic edge list on `Fin n` has at most `n` edges (and at most `n - 1` when `0 < n`). -/
theorem IsAcyclic.length_le {n : ℕ} {W : Type} {F : List (WeightedEdge n W)}
    (hF : IsAcyclic F) : F.length ≤ n :=
  Nat.le_of_add_left_le ((isAcyclic_iff F).mp hF).le

theorem IsAcyclic.length_le_pred {n : ℕ} {W : Type} {F : List (WeightedEdge n W)}
    (hn : 0 < n) (hF : IsAcyclic F) : F.length + 1 ≤ n := by
  grind [isAcyclic_iff, Partition.numComponents_pos hn (edgePartition F)]

/-- No self-loop belongs to an acyclic edge list. -/
theorem IsAcyclic.ne_of_mem {n : ℕ} {W : Type} {F : List (WeightedEdge n W)}
    (hF : IsAcyclic F) {e : WeightedEdge n W} (he : e ∈ F) : e.u ≠ e.v := fun heq =>
  (List.append_of_mem he).elim fun _ ⟨_, hF'⟩ => absurd heq <| by
    simpa using (isAcyclicFrom_cons.mp ((Perm.isAcyclic_iff (hF' ▸ List.perm_middle)).mp hF)).1

/-- Redundant-edge extraction: if `L` has exactly one redundant merge over `p`, removing that
redundant edge yields a sub-list `L'` (`L.Perm (f :: L')`) with the same final partition and
`IsAcyclicFrom p L'`. -/
private theorem exists_perm_cons_of_numComponents_add_length_eq_succ {n : ℕ} {W : Type}
    {p : Partition n} {L : List (WeightedEdge n W)}
    (h : (edgePartitionFrom p L).numComponents + L.length = p.numComponents + 1) :
    ∃ f L', L.Perm (f :: L') ∧
      edgePartitionFrom p L' = edgePartitionFrom p L ∧
      IsAcyclicFrom p L' := by
  induction L generalizing p with
  | nil => grind
  | cons e L₀ ih => cases hr : p.rel e.u e.v with
    | false =>
      obtain ⟨f, L₁, hp, hpt, ha⟩ := ih (p := p.merge e.u e.v)
        (by grind [Partition.numComponents_merge_of_not_rel hr])
      exact ⟨f, e :: L₁, (hp.cons e).trans (.swap ..), hpt, isAcyclicFrom_cons.mpr ⟨hr, ha⟩⟩
    | true => exact ⟨e, L₀, .refl _, by grind [Partition.merge_of_rel hr],
        by grind [IsAcyclicFrom, Partition.merge_of_rel hr]⟩

/-- Relative spanning forest of `es` starting from partition `p`. -/
@[expose] def IsSpanningForestFrom {n : ℕ} {W : Type} (p : Partition n)
    (es F : List (WeightedEdge n W)) : Prop :=
  F.Subperm es ∧ IsAcyclicFrom p F ∧ edgePartitionFrom p F = edgePartitionFrom p es

/-- `F` is a spanning forest of the multigraph `es` when `F` is a sub-multiset (`Subperm`) of `es`,
`F` is acyclic, and `F` induces the exact same connected components as `es`. -/
@[expose] def IsSpanningForest {n : ℕ} {W : Type}
    (es F : List (WeightedEdge n W)) : Prop :=
  F.Subperm es ∧ IsAcyclic F ∧ edgePartition F = edgePartition es

/-- `T` is a spanning tree of `es` when `T` is a sub-multiset of `es`, `T` is acyclic, and `T`
connects `Fin n` into a single component (`numComponents = 1`). -/
@[expose] def IsSpanningTree {n : ℕ} {W : Type}
    (es T : List (WeightedEdge n W)) : Prop :=
  T.Subperm es ∧ IsAcyclic T ∧ (edgePartition T).numComponents = 1

/-- `F` is a minimum-weight spanning forest of `es` when `F` is a spanning forest of `es` of
minimum `totalWeight`. -/
@[expose] def IsMinSpanningForest {n : ℕ} {W : Type} [AddCommMonoid W] [LE W]
    (es F : List (WeightedEdge n W)) : Prop :=
  IsSpanningForest es F ∧ ∀ F', IsSpanningForest es F' → totalWeight F ≤ totalWeight F'

/-- `T` is a minimum-weight spanning tree of `es` when `T` is a spanning tree of `es` of minimum
`totalWeight`. -/
@[expose] def IsMinSpanningTree {n : ℕ} {W : Type} [AddCommMonoid W] [LE W]
    (es T : List (WeightedEdge n W)) : Prop :=
  IsSpanningTree es T ∧ ∀ T', IsSpanningTree es T' → totalWeight T ≤ totalWeight T'

theorem isSpanningForest_iff_from_discrete {n : ℕ} {W : Type}
    (es F : List (WeightedEdge n W)) :
    IsSpanningForest es F ↔ IsSpanningForestFrom (Partition.discrete n) es F :=
  Iff.rfl

/-- Every spanning tree on a connected multigraph `(edgePartition es).numComponents = 1` is a
spanning forest, and vice versa. -/
theorem isSpanningTree_iff_isSpanningForest_of_connected {n : ℕ} {W : Type}
    {es T : List (WeightedEdge n W)} (hconn : (edgePartition es).numComponents = 1) :
    IsSpanningTree es T ↔ IsSpanningForest es T :=
  and_congr_right fun _ => and_congr_right fun _ => ⟨fun hcomp => Partition.ext fun x y =>
    let hall {q : Partition n} (hq : q.numComponents = 1) := Partition.classOf_eq_iff.mp <|
      Finset.card_le_one_iff.mp hq.le (q.classOf_mem_components x) (q.classOf_mem_components y)
    (hall hcomp).trans (hall hconn).symm, (·.symm ▸ hconn)⟩

/-- Every spanning tree on `Fin n` has `n - 1` edges (`T.length + 1 = n`). -/
theorem IsSpanningTree.length_add_one {n : ℕ} {W : Type} {es T : List (WeightedEdge n W)}
    (hT : IsSpanningTree es T) : T.length + 1 = n := by
  grind [IsSpanningTree, isAcyclic_iff]

/-- All spanning forests of the same multigraph `es` have the exact same cardinality
`n - (edgePartition es).numComponents`. -/
theorem IsSpanningForest.length_eq {n : ℕ} {W : Type} {es F₁ F₂ : List (WeightedEdge n W)}
    (h₁ : IsSpanningForest es F₁) (h₂ : IsSpanningForest es F₂) :
    F₁.length = F₂.length := by
  grind [IsSpanningForest, isAcyclic_iff]

/-! ### Pure Kruskal scan, merge-sort, optimality, and uniqueness -/

/-- Greedy Kruskal scan starting from partition `p`: inspect edges in order, accepting an edge iff
its endpoints currently lie in distinct classes of `p`. -/
@[expose] def kruskalScan {n : ℕ} {W : Type} (p : Partition n) :
    List (WeightedEdge n W) → List (WeightedEdge n W)
  | [] => []
  | e :: es =>
    if !p.rel e.u e.v then
      e :: kruskalScan (p.merge e.u e.v) es
    else
      kruskalScan p es

@[simp]
theorem kruskalScan_nil {n : ℕ} {W : Type} (p : Partition n) :
    kruskalScan p ([] : List (WeightedEdge n W)) = [] := rfl

@[simp]
theorem kruskalScan_cons {n : ℕ} {W : Type} (p : Partition n) (e : WeightedEdge n W)
    (es : List (WeightedEdge n W)) :
    kruskalScan p (e :: es) =
      if !p.rel e.u e.v then e :: kruskalScan (p.merge e.u e.v) es else kruskalScan p es := rfl

attribute [local grind =] kruskalScan_nil kruskalScan_cons
  DisjointSet.eval_spanningForestEdges_nil DisjointSet.eval_spanningForestEdges_cons
  WeightedEdge.endpoints_fst WeightedEdge.endpoints_snd

/-- `kruskalScan p es` is the edge list returned by
`DisjointSet.spanningForestEdges WeightedEdge.endpoints es`. -/
theorem kruskalScan_eq_eval_spanningForestEdges {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    kruskalScan p es =
      (eval (DisjointSet.spec n)
        (DisjointSet.spanningForestEdges WeightedEdge.endpoints es) p).1 := by
  induction es generalizing p <;> grind [Partition.merge_of_rel]

/-- `kruskalScan p es` is an order-preserving sublist of `es`. -/
theorem kruskalScan_sublist {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    (kruskalScan p es).Sublist es :=
  kruskalScan_eq_eval_spanningForestEdges p es ▸ DisjointSet.spanningForestEdges_sublist _ es p

/-- `kruskalScan p es` preserves the final partition `edgePartitionFrom p es`. -/
theorem edgePartitionFrom_kruskalScan {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    edgePartitionFrom p (kruskalScan p es) = edgePartitionFrom p es := by
  simp only [edgePartitionFrom_eq_eval_spanningForestEdges, kruskalScan_eq_eval_spanningForestEdges,
    DisjointSet.spanningForestEdges_idempotent_partition]

/-- `kruskalScan p es` is acyclic relative to `p`. -/
theorem kruskalScan_isAcyclicFrom {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    IsAcyclicFrom p (kruskalScan p es) := by
  rw [IsAcyclicFrom, edgePartitionFrom_kruskalScan, edgePartitionFrom_eq_eval_spanningForestEdges,
    kruskalScan_eq_eval_spanningForestEdges]
  exact DisjointSet.spanningForestEdges_numComponents_add_length WeightedEdge.endpoints es p

/-- `kruskalScan p es` is a relative spanning forest of `es` over `p`. -/
theorem kruskalScan_isSpanningForestFrom {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    IsSpanningForestFrom p es (kruskalScan p es) :=
  ⟨(kruskalScan_sublist ..).subperm, kruskalScan_isAcyclicFrom .., edgePartitionFrom_kruskalScan ..⟩

/-- A relative spanning forest `H` of `e :: es` over `p` is one of `es` when `e`'s endpoints are
already related in `p`: an acyclic `H` cannot use the redundant edge `e`. -/
private theorem isSpanningForestFrom_of_cons_of_rel {n : ℕ} {W : Type} {p : Partition n}
    {e : WeightedEdge n W} {es H : List (WeightedEdge n W)} (hrel : p.rel e.u e.v = true)
    (hH : IsSpanningForestFrom p (e :: es) H) : IsSpanningForestFrom p es H := by
  rcases hH with ⟨⟨_, hlH, _ | ⟨_, hsl⟩ | _⟩, hacyc, hpart⟩
  · exact ⟨hlH.symm.subperm.trans hsl.subperm, hacyc,
      by simpa [Partition.merge_of_rel hrel] using hpart⟩
  · grind [isAcyclicFrom_cons.mp ((Perm.isAcyclicFrom_iff hlH.symm).mp hacyc)]

/-- Exchange step shared by Kruskal's optimality and uniqueness proofs: when `e`'s endpoints lie in
distinct classes of `p`, a relative spanning forest `H` of `e :: es` over `p` is a permutation of
some `f :: H'` with `H'` a relative spanning forest of `es` over `p.merge e.u e.v`, where `f` is
either `e` or an edge of `es`. -/
private theorem exists_perm_cons_isSpanningForestFrom_merge {n : ℕ} {W : Type}
    {p : Partition n} {e : WeightedEdge n W} {es H : List (WeightedEdge n W)}
    (hrel : p.rel e.u e.v = false) (hH : IsSpanningForestFrom p (e :: es) H) :
    ∃ f H', H.Perm (f :: H') ∧ (f = e ∨ f ∈ es) ∧
      IsSpanningForestFrom (p.merge e.u e.v) es H' := by
  rcases hH with ⟨⟨_, hlH, _ | ⟨_, hsl⟩ | ⟨_, hsl⟩⟩, hacyc, hpart⟩
  · have hp' := (edgePartitionFrom_merge p e.u e.v H).trans <|
      Partition.merge_of_rel (hpart ▸ rel_edgePartitionFrom_of_mem p List.mem_cons_self)
    obtain ⟨f, H', hp, hpt, ha⟩ := exists_perm_cons_of_numComponents_add_length_eq_succ
      (hp' ▸ hacyc.trans (Partition.numComponents_merge_of_not_rel hrel).symm)
    have hsub := hp.symm.subperm.trans (hlH.symm.subperm.trans hsl.subperm)
    exact ⟨f, H', hp, .inr (hsub.subset List.mem_cons_self),
      (List.sublist_cons_self f H').subperm.trans hsub, ha, (hpt.trans hp').trans hpart⟩
  · exact ⟨e, _, hlH.symm, .inl rfl, hsl.subperm,
      (isAcyclicFrom_cons.mp ((Perm.isAcyclicFrom_iff hlH.symm).mp hacyc)).2,
      (Perm.edgePartitionFrom_eq hlH.symm p).symm.trans hpart⟩

/-- Core exchange-inductive optimality of `kruskalScan` on weight-sorted inputs: for any initial
partition `p` and any relative spanning forest `H` of `sorted` over `p`, `kruskalScan p sorted` has
total weight at most `totalWeight H`. -/
theorem totalWeight_kruskalScan_le {n : ℕ} {W : Type}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    (p : Partition n) {sorted H : List (WeightedEdge n W)}
    (hsorted : sorted.Pairwise (fun a b => a.weight ≤ b.weight))
    (hH : IsSpanningForestFrom p sorted H) :
    totalWeight (kruskalScan p sorted) ≤ totalWeight H := by
  induction sorted generalizing p H with
  | nil => simp [List.subperm_nil.mp hH.1]
  | cons e es ih =>
    obtain ⟨hl, hs⟩ := List.pairwise_cons.mp hsorted
    cases hr : p.rel e.u e.v
    · obtain ⟨f, K, hp, hf, hK⟩ := exists_perm_cons_isSpanningForestFrom_merge hr hH
      simpa [hr, Perm.totalWeight_eq hp] using add_le_add (hf.elim (· ▸ le_rfl) (hl f)) (ih _ hs hK)
    · simpa [hr] using ih p hs (isSpanningForestFrom_of_cons_of_rel hr hH)

/-- Uniqueness of the minimum relative spanning forest on weight-sorted inputs with distinct
weights. -/
theorem perm_kruskalScan_of_totalWeight_le_of_nodup_weights {n : ℕ} {W : Type}
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    (p : Partition n) {sorted H : List (WeightedEdge n W)}
    (hsorted : sorted.Pairwise (fun a b => a.weight ≤ b.weight))
    (hnodup : (sorted.map WeightedEdge.weight).Nodup)
    (hH : IsSpanningForestFrom p sorted H)
    (hopt : totalWeight H ≤ totalWeight (kruskalScan p sorted)) :
    H.Perm (kruskalScan p sorted) := by
  induction sorted generalizing p H with
  | nil => simp [List.subperm_nil.mp hH.1]
  | cons e es ih =>
    obtain ⟨he_le, hes⟩ := List.pairwise_cons.mp hsorted
    obtain ⟨he_nm, hnd⟩ := List.nodup_cons.mp hnodup
    cases hr : p.rel e.u e.v
    · obtain ⟨f, H', hp, rfl | hf, hH'⟩ := exists_perm_cons_isSpanningForestFrom_merge hr hH
      · simpa [hr] using hp.trans
          ((ih _ hes hnd hH' (by simpa [hr, Perm.totalWeight_eq hp] using hopt)).cons _)
      · exact absurd (by simpa [hr, Perm.totalWeight_eq hp] using hopt) <| not_le_of_gt <|
          add_lt_add_of_lt_of_le ((he_le f hf).lt_of_ne (he_nm <| · ▸ List.mem_map_of_mem hf))
            (totalWeight_kruskalScan_le _ hes hH')
    · simpa [hr] using
        ih p hes hnd (isSpanningForestFrom_of_cons_of_rel hr hH) (by simpa [hr] using hopt)

/-- Sort an edge list by nondecreasing weight using `List.mergeSort`. -/
@[expose] def sortEdges {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (es : List (WeightedEdge n W)) : List (WeightedEdge n W) :=
  es.mergeSort fun a b => decide (a.weight ≤ b.weight)

@[simp]
theorem sortEdges_nil {n : ℕ} {W : Type} [LE W] [DecidableLE W] :
    sortEdges ([] : List (WeightedEdge n W)) = [] := by
  simp [sortEdges]

@[simp]
theorem sortEdges_singleton {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (e : WeightedEdge n W) :
    sortEdges [e] = [e] := by
  simp [sortEdges]

/-- Balanced-split unfolding step for `sortEdges` on lists of length at least `2`. -/
theorem sortEdges_cons_cons {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (a b : WeightedEdge n W) (es : List (WeightedEdge n W)) :
    sortEdges (a :: b :: es) =
      List.merge (sortEdges ((a :: b :: es).take ((es.length + 3) / 2)))
        (sortEdges ((a :: b :: es).drop ((es.length + 3) / 2)))
        (fun x y => decide (x.weight ≤ y.weight)) := by
  simpa [sortEdges, List.take_append_drop] using List.mergeSort_append
    ((a :: b :: es).take ((es.length + 3) / 2)) ((a :: b :: es).drop ((es.length + 3) / 2))
    (le := fun x y : WeightedEdge n W => decide (x.weight ≤ y.weight)) (by grind) (by grind)

/-- `sortEdges es` is a permutation of `es`. -/
theorem sortEdges_perm {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (es : List (WeightedEdge n W)) :
    (sortEdges es).Perm es :=
  List.mergeSort_perm es _

@[simp]
theorem sortEdges_length {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (es : List (WeightedEdge n W)) :
    (sortEdges es).length = es.length :=
  List.length_mergeSort es

/-- Over a linear order, `sortEdges es` is sorted in nondecreasing weight order. -/
theorem sortEdges_sorted {n : ℕ} {W : Type} [LinearOrder W]
    (es : List (WeightedEdge n W)) :
    (sortEdges es).Pairwise (fun a b => a.weight ≤ b.weight) := by
  simpa only [sortEdges, decide_eq_true_eq] using List.pairwise_mergeSort
    (fun _ _ _ h₁ h₂ => decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂)))
    (fun a b => by rcases le_total a.weight b.weight with h | h <;> simp [h]) es

/-- Kruskal's algorithm: merge-sort edges in nondecreasing weight order and scan from the discrete
partition `Partition.discrete n`, retaining each edge whose endpoints lie in distinct components. -/
@[expose] def kruskalEdges {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (es : List (WeightedEdge n W)) : List (WeightedEdge n W) :=
  kruskalScan (Partition.discrete n) (sortEdges es)

/-- `kruskalEdges es` is sorted in nondecreasing weight order. -/
theorem kruskalEdges_sorted {n : ℕ} {W : Type} [LinearOrder W]
    (es : List (WeightedEdge n W)) :
    (kruskalEdges es).Pairwise (fun a b => a.weight ≤ b.weight) :=
  (sortEdges_sorted es).sublist (kruskalScan_sublist _ _)

/-- `kruskalEdges es` is a sub-multiset (`Subperm`) of `es`. -/
theorem kruskalEdges_subperm {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (es : List (WeightedEdge n W)) :
    (kruskalEdges es).Subperm es :=
  (kruskalScan_sublist _ _).subperm.trans (sortEdges_perm es).subperm

/-- `kruskalEdges es` is acyclic. -/
theorem kruskalEdges_isAcyclic {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (es : List (WeightedEdge n W)) :
    IsAcyclic (kruskalEdges es) :=
  kruskalScan_isAcyclicFrom (Partition.discrete n) (sortEdges es)

/-- `kruskalEdges es` induces the exact same connected-component partition as `es`. -/
theorem edgePartition_kruskalEdges {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (es : List (WeightedEdge n W)) :
    edgePartition (kruskalEdges es) = edgePartition es :=
  (edgePartitionFrom_kruskalScan _ _).trans (Perm.edgePartition_eq (sortEdges_perm es))

/-- `kruskalEdges es` is a spanning forest of `es`. -/
theorem kruskalEdges_isSpanningForest {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    (es : List (WeightedEdge n W)) :
    IsSpanningForest es (kruskalEdges es) :=
  ⟨kruskalEdges_subperm es, kruskalEdges_isAcyclic es, edgePartition_kruskalEdges es⟩

private theorem isSpanningForestFrom_sortEdges {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    {es F : List (WeightedEdge n W)} (hF : IsSpanningForest es F) :
    IsSpanningForestFrom (Partition.discrete n) (sortEdges es) F :=
  ⟨hF.1.trans (sortEdges_perm es).symm.subperm, hF.2.1,
    hF.2.2.trans (Perm.edgePartition_eq (sortEdges_perm es)).symm⟩

/-- **Kruskal's minimum spanning forest theorem** (generalizing [Cormen et al., Section 23.2,
`MST-KRUSKAL`, p. 631][CLRS2009] from connected simple real-weighted graphs to arbitrary finite
multigraphs): for any weighted multigraph `es` on `Fin n` with weights in an ordered additive
commutative monoid, `kruskalEdges es` is a minimum-weight spanning forest of `es`. -/
theorem kruskalEdges_isMinSpanningForest {n : ℕ} {W : Type}
    [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (es : List (WeightedEdge n W)) :
    IsMinSpanningForest es (kruskalEdges es) :=
  ⟨kruskalEdges_isSpanningForest es, fun _ hF =>
    totalWeight_kruskalScan_le _ (sortEdges_sorted es) (isSpanningForestFrom_sortEdges hF)⟩

/-- With nonnegative weights, Kruskal's forest weighs at most its whole input. -/
theorem totalWeight_kruskalEdges_le {n : ℕ} {W : Type}
    [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (es : List (WeightedEdge n W)) (hnonneg : ∀ e ∈ es, 0 ≤ e.weight) :
    totalWeight (kruskalEdges es) ≤ totalWeight es :=
  (Sublist.totalWeight_le (kruskalScan_sublist _ _) fun _ h =>
    hnonneg _ ((sortEdges_perm es).subset h)).trans (Perm.totalWeight_eq (sortEdges_perm es)).le

/-- **Kruskal's minimum spanning tree theorem** ([Cormen et al., Section 23.2, p. 631][CLRS2009]):
when `es` connects `Fin n` into a single component (`(edgePartition es).numComponents = 1`),
`kruskalEdges es` is a minimum-weight spanning tree of `es`. -/
theorem kruskalEdges_isMinSpanningTree {n : ℕ} {W : Type}
    [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    {es : List (WeightedEdge n W)} (hconn : (edgePartition es).numComponents = 1) :
    IsMinSpanningTree es (kruskalEdges es) := by
  simpa only [IsMinSpanningTree, IsMinSpanningForest,
    isSpanningTree_iff_isSpanningForest_of_connected hconn] using
    kruskalEdges_isMinSpanningForest es

/-- **Distinct-weight uniqueness of Kruskal's forest** (generalizing [Kruskal, Opening paragraph,
Construction A, and uniqueness proof, pp. 48–50][Kruskal1956]): when all edges in `es` have pairwise
distinct weights, every minimum-weight spanning forest of `es` is a permutation of `kruskalEdges es`
(i.e., selects the exact same multiset of edges). -/
theorem perm_kruskalEdges_of_isMinSpanningForest_of_nodup_weights {n : ℕ} {W : Type}
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {es F : List (WeightedEdge n W)}
    (hnodup : (es.map WeightedEdge.weight).Nodup)
    (hF : IsMinSpanningForest es F) :
    F.Perm (kruskalEdges es) :=
  perm_kruskalScan_of_totalWeight_le_of_nodup_weights _ (sortEdges_sorted es)
    (((sortEdges_perm es).map _).nodup_iff.mpr hnodup) (isSpanningForestFrom_sortEdges hF.1)
    (hF.2 _ (kruskalEdges_isSpanningForest es))

/-- Distinct-weight uniqueness specialized to connected multigraphs: when edge weights in `es` are
pairwise distinct and `es` is connected, every minimum spanning tree of `es` is a permutation of
`kruskalEdges es`. -/
theorem perm_kruskalEdges_of_isMinSpanningTree_of_nodup_weights {n : ℕ} {W : Type}
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {es T : List (WeightedEdge n W)}
    (hconn : (edgePartition es).numComponents = 1)
    (hnodup : (es.map WeightedEdge.weight).Nodup)
    (hT : IsMinSpanningTree es T) :
    T.Perm (kruskalEdges es) := by
  apply perm_kruskalEdges_of_isMinSpanningForest_of_nodup_weights hnodup
  simpa only [IsMinSpanningForest, IsMinSpanningTree,
    ← isSpanningTree_iff_isSpanningForest_of_connected hconn] using hT

/-! ### `DisjointSet.spec` client and backend-parametric realization -/

/-- `DisjointSet.spec n` client for the Kruskal scan, defined as the `WeightedEdge.endpoints`
specialization of `DisjointSet.spanningForestEdges`. -/
@[expose] def kruskalClient {n : ℕ} {W : Type} (es : List (WeightedEdge n W)) :
    (DisjointSet.spec n).Client (List (WeightedEdge n W)) :=
  DisjointSet.spanningForestEdges WeightedEdge.endpoints es

/-- `eval` view of `kruskalClient`. -/
@[simp]
theorem eval_kruskalClient {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    eval (DisjointSet.spec n) (kruskalClient es) p =
      (kruskalScan p es, edgePartitionFrom p es) :=
  Prod.ext (kruskalScan_eq_eval_spanningForestEdges p es).symm
    (edgePartitionFrom_eq_eval_spanningForestEdges p es).symm

/-- Exact mathematical evaluation and operation history of `kruskalClient`: it computes
`kruskalScan p es`, reaches `edgePartitionFrom p es`, and issues one `Op.union e.u e.v` per edge. -/
theorem runClient_kruskalClient {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    (DisjointSet.spec n).runClient p (kruskalClient es) =
      (kruskalScan p es, edgePartitionFrom p es, es.map fun e => DisjointSet.Op.union e.u e.v) :=
  Prod.ext (kruskalScan_eq_eval_spanningForestEdges ..).symm
    (Prod.ext (edgePartitionFrom_eq_eval_spanningForestEdges ..).symm
      (runClient_spanningForestEdges_history ..))

/-- Projecting endpoints of `kruskalClient` matches unweighted
`DisjointSet.spanningForestEdges id`. -/
theorem kruskalScan_map_endpoints {n : ℕ} {W : Type} (p : Partition n)
    (es : List (WeightedEdge n W)) :
    (kruskalScan p es).map WeightedEdge.endpoints =
      (eval (DisjointSet.spec n)
        (DisjointSet.spanningForestEdges id (es.map WeightedEdge.endpoints)) p).1 := by
  induction es generalizing p <;> grind [Partition.merge_of_rel]

/-- Backend-parametric Kruskal execution: for any `Cslib.DataStructure.StateTransitionImpl` and
`Cslib.DataStructure.Bound` for `DisjointSet.spec n`, from a state representing
`Partition.discrete n` there is an execution of `kruskalClient (sortEdges es)` that returns
`kruskalEdges es`, ends in a state representing `edgePartition es`, and has total cost at most
the total charge of its `m` `Op.union` calls. -/
theorem realized_kruskal {n : ℕ} {W : Type} [LE W] [DecidableLE W]
    {C τ : Type} {exec : Execution (DisjointSet.spec n) C τ}
    (R : StateTransitionImpl (DisjointSet.spec n) exec)
    {cost : τ → ℕ} {charge : Partition n → DisjointSet.Op n → ℕ}
    (B : Bound R cost charge)
    {s₀ : C} (hr : R.rep (Partition.discrete n) s₀)
    (es : List (WeightedEdge n W)) :
    ∃ s' traces,
      Executes exec (kruskalClient (sortEdges es)) s₀ (kruskalEdges es) s' traces ∧
      R.rep (edgePartition es) s' ∧
      total cost traces ≤
        (DisjointSet.spec n).totalCost charge (Partition.discrete n)
          ((sortEdges es).map fun e => DisjointSet.Op.union e.u e.v) := by
  obtain ⟨s', traces, hexec, hrep, hcost⟩ := Bound.exists_executes B (kruskalClient (sortEdges es))
    hr ((DisjointSet.spec n).validHistory_of_forall_valid (fun _ _ => trivial) _ _)
  simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
    StateTransitionSpec.clientHistory, runClient_kruskalClient] at hexec hrep hcost
  exact ⟨s', traces, hexec, Perm.edgePartition_eq (sortEdges_perm es) ▸ hrep, hcost⟩

end Cslib.Algorithms.Lean.Kruskal
