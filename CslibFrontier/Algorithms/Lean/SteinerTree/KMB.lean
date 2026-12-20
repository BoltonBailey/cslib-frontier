/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SteinerTree.Graph
import CslibFrontier.Algorithms.Lean.Euler.Circuit
import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Linarith

/-!
# Kou–Markowsky–Berman leaf bound and non-terminal leaf pruning for Steiner tree

This module extends `CslibFrontier.Algorithms.Lean.SteinerTree.Metric` and
`CslibFrontier.Algorithms.Lean.SteinerTree.Graph` with two results from the heuristic of Kou,
Markowsky and Berman [KouMarkowskyBerman1981]:

1. **The `2 (1 - 1/ℓ)` leaf bound**: for any Steiner tree `T` connecting the terminals `R` with
   `ℓ = leafCount T` leaves,
   `ℓ · cost(steinerMST δ R) ≤ 2 (ℓ - 1) · cost(T)`
   (`leafCount_mul_edgeCost_steinerMST_le` and `_of_diag`), strictly sharpening the `2 (1 - 1/|R|)`
   bound of `SteinerTree.Metric` whenever some terminals are internal vertices of `T` (`ℓ < |R|`).
   The same leaf bound carries over to `kmbEdges` in edge-weighted graphs
   (`leafCount_mul_sum_kmbEdges_le`).
2. **Non-terminal leaf pruning**: `pruneNonTerminalLeaves R T` iteratively deletes degree-1
   non-terminal vertices and their incident edges. It preserves terminal connectivity
   (`connects_pruneNonTerminalLeaves`), preserves the tree structure
   (`isTreeEdges_pruneNonTerminalLeaves`), never increases edge cost
   (`edgeCost_pruneNonTerminalLeaves_le`), and leaves every remaining degree-1 vertex in `R`
   (`mem_of_degree_pruneNonTerminalLeaves_eq_one`), so `leafCount ≤ |R.dedup| ≤ |R|`.

## Model

* Edge lists `T : List (α × α)` use the connectivity predicate `Connects`, additive cost
  `edgeCost`, and Euler-module vertex degree `Euler.degree` (where a self-loop counts twice).
* `vertices T` is the duplicate-free list of endpoints of edges of `T`, `leaves T` is the list of
  vertices of `T` of degree `1`, and `leafCount T := (leaves T).length`.
* `IsTreeEdges T` characterizes an edge list forming a finite tree (either empty, or connected on
  `vertices T` with `T.length + 1 = (vertices T).length`, which precludes self-loops, parallel
  edges and cycles: on its vertex subtype `T` is then a Mathlib `SimpleGraph.IsTree` by
  `SimpleGraph.isTree_iff_connected_and_card`).

## Proof of the `2 (1 - 1/ℓ)` bound

Given a nonempty tree `T` connecting `R` with `ℓ ≥ 2` leaves, double each edge of `T` and take an
Euler circuit `W` starting at a leaf `l₀`. Every leaf has degree `2` in the doubled tree, so `W`
visits each leaf exactly once (with `l₀` repeated at the end) and splits into `ℓ` edge-disjoint
leaf-to-leaf segments whose costs sum to `2 · cost(T)`. Deleting the heaviest segment leaves an
open walk `W'` of cost at most `2 (1 - 1/ℓ) · cost(T)` that still visits all `ℓ` leaves of `T`.
Because `T` is a tree, removing any internal vertex disconnects its neighbors into components each
containing a leaf of `T`, so `W'` must visit every vertex of `T` — hence every terminal in `R`.
Shortcutting the open walk `W'` to `R` yields a Hamiltonian path on `R` costing at most `W'`,
which upper-bounds `steinerMST δ R`.

## Limitations

The statements are purely about solution cost and structure, with no machine-level running-time
certificate. Primary-source details for [KouMarkowskyBerman1981] come from the abstract and
secondary sources; the full text was not inspected directly.

## Main definitions

* `vertices`, `leaves`, `leafCount`: endpoints and degree-1 vertices of an edge list.
* `IsTreeEdges`: tree predicate for edge lists.
* `pruneNonTerminalLeaves`: iterative pruning of degree-1 non-terminal vertices.

## Main results

* `pruneNonTerminalLeaves_sublist`, `edgeCost_pruneNonTerminalLeaves_le`,
  `connects_pruneNonTerminalLeaves`, `mem_of_degree_pruneNonTerminalLeaves_eq_one`,
  `leafCount_pruneNonTerminalLeaves_le`, `isTreeEdges_pruneNonTerminalLeaves`: specification of
  KMB non-terminal leaf pruning.
* `two_le_leafCount_of_isTreeEdges`: every nonempty finite tree has at least two leaves.
* `leafCount_mul_edgeCost_steinerMST_le`, `leafCount_mul_edgeCost_steinerMST_le_of_diag`:
  `ℓ · cost(steinerMST δ R) ≤ 2 (ℓ - 1) · cost(T)` for every tree `T` connecting `R`.
* `exists_optimal_pruned_steinerTree`: existence of a pruned optimal Steiner tree attaining
  `steinerOpt δ R` with all leaves in `R` and satisfying the `2 (1 - 1/ℓ)` bound.
* `leafCount_mul_sum_kmbEdges_le`: the `2 (1 - 1/ℓ)` leaf bound for `kmbEdges` in graphs.

## References

* [L. Kou, G. Markowsky and L. Berman, *A fast algorithm for Steiner trees*][KouMarkowskyBerman1981]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation
  Algorithms*][WilliamsonShmoys2011], Exercise 2.5.
-/

public section

namespace Cslib.Algorithms.Lean.SteinerTree

open Cslib.DataStructure.DisjointSet Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.TSP
  Cslib.Algorithms.Lean.Euler SimpleGraph
open Cslib.ForMathlib.List (consecutivePairs_cons_cons)

/-! ### Open-walk shortcutting and block splitting (decidability-free helpers) -/

section Helpers

variable {α : Type*}

/-- The cost of an open walk along its consecutive pairs. -/
private def pathCost (δ : α → α → ℕ) (w : List α) : ℕ :=
  (w.consecutivePairs.map fun e => δ e.1 e.2).sum

private theorem pathCost_cons_le_of_sublist (δ : α → α → ℕ)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {l₁ l₂ : List α} (h : l₁.Sublist l₂) (a : α) :
    pathCost δ (a :: l₁) ≤ pathCost δ (a :: l₂) := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons x h ih =>
    rename_i l₁ l₂
    cases l₁ with
    | nil => exact Nat.zero_le _
    | cons y l₁' =>
      have h1 := ih x
      simp only [pathCost, consecutivePairs_cons_cons, List.map_cons, List.sum_cons] at h1 ⊢
      have ht := htri a x y
      omega
  | cons_cons x h ih =>
    have h1 := ih x
    simp only [pathCost, consecutivePairs_cons_cons, List.map_cons, List.sum_cons] at h1 ⊢
    omega

/-- Under the triangle inequality, skipping vertices of an open walk does not increase its cost. -/
private theorem pathCost_le_of_sublist (δ : α → α → ℕ) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {l₁ l₂ : List α} (h : l₁.Sublist l₂) : pathCost δ l₁ ≤ pathCost δ l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons x h ih =>
    refine ih.trans ?_
    rename_i l₁ l₂
    cases l₂ with
    | nil => exact le_rfl
    | cons y l₂' =>
      simp only [pathCost, consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
      omega
  | cons_cons x h _ => exact pathCost_cons_le_of_sublist δ htri h x

/-- Split a nonempty list `a :: rest` starting with `P a = true` into blocks each starting with an
element satisfying `P` and containing no other element satisfying `P`. -/
private theorem exists_leaf_blocks (P : α → Bool) :
    ∀ (u : List α), (∃ a rest, u = a :: rest ∧ P a = true) →
      ∃ segs : List (List α),
        segs.length = (u.filter P).length ∧
        segs.flatten = u ∧
        ∀ s ∈ segs, ∃ l body, s = l :: body ∧ P l = true ∧ ∀ x ∈ body, P x = false := by
  intro u
  rintro ⟨a, rest, rfl, ha⟩
  by_cases hex : ∃ x ∈ rest, P x = true
  · have hsplit : ∀ L : List α, (∃ x ∈ L, P x = true) →
        ∃ body b tail, L = body ++ b :: tail ∧ (∀ x ∈ body, P x = false) ∧ P b = true := by
      intro L ⟨x, hx, hPx⟩
      let Q : α → Bool := fun y => !P y
      have hsplit := List.takeWhile_append_dropWhile (p := Q) (l := L)
      have hbody : ∀ y ∈ L.takeWhile Q, P y = false := fun y hy =>
        (Bool.not_eq_true' _).mp (List.mem_takeWhile_imp (p := Q) hy)
      have hne : L.dropWhile Q ≠ [] := by
        intro hnil
        rw [hnil, List.append_nil] at hsplit
        exact Bool.false_ne_true ((hbody x (hsplit.symm ▸ hx)).symm.trans hPx)
      obtain ⟨b, tail, htail⟩ := List.exists_cons_of_ne_nil hne
      have hb : P b = true := by
        simpa only [htail, List.head?_cons, Q, Bool.not_eq_false'] using
          List.head?_dropWhile_not Q L
      exact ⟨L.takeWhile Q, b, tail, hsplit.symm.trans (congrArg (L.takeWhile Q ++ ·) htail),
        hbody, hb⟩
    obtain ⟨body, b, tail, rfl, hbody, hb⟩ := hsplit rest hex
    obtain ⟨segs', hslen, hsflat, hsspec⟩ := exists_leaf_blocks P (b :: tail) ⟨b, tail, rfl, hb⟩
    have hfilt_body : body.filter P = [] := List.filter_eq_nil_iff.mpr fun x hx => by
      simp [hbody x hx]
    refine ⟨(a :: body) :: segs', ?_, ?_, ?_⟩
    · simp [List.filter_cons, ha, List.filter_append, hfilt_body, hslen]
    · simp [hsflat]
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨a, body, rfl, ha, hbody⟩
      · exact hsspec s hs'
  · push Not at hex
    have hrest : ∀ x ∈ rest, P x = false := fun x hx => Bool.eq_false_iff.mpr (hex x hx)
    have hfilt_rest : rest.filter P = [] := List.filter_eq_nil_iff.mpr fun x hx => by
      simp [hrest x hx]
    exact ⟨[a :: rest], by simp [ha, hfilt_rest], by simp, fun s hs => by
      rw [List.mem_singleton.mp hs]
      exact ⟨a, rest, rfl, ha, hrest⟩⟩
termination_by u => u.length

/-- Splitting a walk `s ++ c ++ [t]` at the head of `c ++ [t]` splits its edges. -/
private theorem consecutivePairs_append_headD (s c : List α) (t : α) :
    (s ++ (c ++ [t])).consecutivePairs =
      (s ++ [c.headD t]).consecutivePairs ++ (c ++ [t]).consecutivePairs := by
  cases c with
  | nil => simp
  | cons x c => simpa using consecutivePairs_append_cons s x (c ++ [t])

/-- Deleting the block `l :: Y` from the closed walk `X ++ l :: Y ++ Z` (back to its head
`X.headD l`) leaves the open walk `Z ++ X ++ [l]`: the edges split into those of the open walk
and those of the block extended to the next vertex. -/
private theorem consecutivePairs_perm_deleteBlock (X Y Z : List α) (l : α) :
    (X ++ l :: Y ++ Z ++ [X.headD l]).consecutivePairs.Perm
      ((Z ++ X ++ [l]).consecutivePairs ++
        (l :: Y ++ [Z.headD (X.headD l)]).consecutivePairs) := by
  have h1 := consecutivePairs_append_headD X (l :: Y ++ Z) (X.headD l)
  have h2 := consecutivePairs_append_headD (l :: Y) Z (X.headD l)
  have h3 := consecutivePairs_append_headD Z X l
  simp only [List.append_assoc, List.cons_append, List.headD_cons] at h1 h2 h3 ⊢
  rw [h1, h2, h3, ← List.append_assoc]
  exact List.perm_append_comm.trans (.of_eq (List.append_assoc _ _ _).symm)

/-- The costs of the blocks of a closed walk `segs.flatten ++ [target]`: each block extended to
the head of the following blocks (or to `target` after the last one). -/
private def segCosts (δ : α → α → ℕ) (target : α) : List (List α) → List ℕ
  | [] => []
  | s :: rest => pathCost δ (s ++ [rest.flatten.headD target]) :: segCosts δ target rest

private theorem length_segCosts (δ : α → α → ℕ) (target : α) (segs : List (List α)) :
    (segCosts δ target segs).length = segs.length := by
  induction segs <;> simp [segCosts, *]

private theorem sum_segCosts (δ : α → α → ℕ) (target : α) (segs : List (List α)) :
    (segCosts δ target segs).sum = pathCost δ (segs.flatten ++ [target]) := by
  induction segs with
  | nil => rfl
  | cons s rest ih =>
    rw [segCosts, List.sum_cons, ih, List.flatten_cons, List.append_assoc, pathCost, pathCost,
      pathCost, consecutivePairs_append_headD, List.map_append, List.sum_append]

private theorem exists_split_of_mem_segCosts {δ : α → α → ℕ} {target : α} {m : ℕ} :
    ∀ {segs : List (List α)}, m ∈ segCosts δ target segs →
      ∃ A s B, segs = A ++ s :: B ∧ m = pathCost δ (s ++ [B.flatten.headD target])
  | s :: rest, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨[], s, rest, rfl, rfl⟩
    · obtain ⟨A, s', B, rfl, rfl⟩ := exists_split_of_mem_segCosts hm
      exact ⟨s :: A, s', B, rfl, rfl⟩

end Helpers

variable {α : Type*} [DecidableEq α]

/-! ### Vertices, leaves, and tree edge lists -/

/-- The duplicate-free list of endpoints of edges in `T`. -/
@[expose] def vertices (T : List (α × α)) : List α :=
  (T.flatMap fun e => [e.1, e.2]).dedup

/-- The degree-1 vertices (leaves) of the edge list `T`. -/
@[expose] def leaves (T : List (α × α)) : List α :=
  (vertices T).filter fun v => decide (Euler.degree T v = 1)

/-- The number of leaves (degree-1 vertices) of the edge list `T`. -/
@[expose] def leafCount (T : List (α × α)) : ℕ :=
  (leaves T).length

/-- `T` is a finite tree: either empty, or connected on its endpoints with `|E| + 1 = |V|`. -/
@[expose] def IsTreeEdges (T : List (α × α)) : Prop :=
  T = [] ∨ (Connects T (vertices T) ∧ T.length + 1 = (vertices T).length)

theorem mem_vertices {T : List (α × α)} {v : α} :
    v ∈ vertices T ↔ ∃ e ∈ T, v = e.1 ∨ v = e.2 := by
  simp [vertices]

theorem nodup_vertices (T : List (α × α)) : (vertices T).Nodup :=
  List.nodup_dedup _

theorem nodup_leaves (T : List (α × α)) : (leaves T).Nodup :=
  (nodup_vertices T).filter _

theorem mem_leaves {T : List (α × α)} {v : α} :
    v ∈ leaves T ↔ Euler.degree T v = 1 := by
  simp only [leaves, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro hdeg
  by_contra hv
  have h0 : Euler.degree T v = 0 := List.sum_eq_zero fun n hn => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
    have h1 : v ≠ e.1 := fun h => hv (mem_vertices.mpr ⟨e, he, Or.inl h⟩)
    have h2 : v ≠ e.2 := fun h => hv (mem_vertices.mpr ⟨e, he, Or.inr h⟩)
    simp [ends, h1, h2]
  omega

theorem degree_pos_of_mem_vertices {T : List (α × α)} {v : α} (hv : v ∈ vertices T) :
    0 < Euler.degree T v := by
  obtain ⟨e, he, hve⟩ := mem_vertices.mp hv
  obtain ⟨A, B, rfl⟩ := List.append_of_mem he
  rw [degree_append, degree_cons]
  rcases hve with rfl | rfl <;> simp [ends]

theorem degree_eq_zero_of_not_mem_vertices {T : List (α × α)} {v : α} (hv : v ∉ vertices T) :
    Euler.degree T v = 0 := by
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
  have h1 : v ≠ e.1 := fun h => hv (mem_vertices.mpr ⟨e, he, Or.inl h⟩)
  have h2 : v ≠ e.2 := fun h => hv (mem_vertices.mpr ⟨e, he, Or.inr h⟩)
  simp [ends, h1, h2]

/-- Two distinct vertices connected by `T` both belong to `vertices T`. -/
private theorem mem_vertices_of_eqvGen_ne {T : List (α × α)} {u v : α}
    (h : Relation.EqvGen (fun x y => (x, y) ∈ T) u v) (hne : u ≠ v) :
    u ∈ vertices T ∧ v ∈ vertices T := by
  induction h with
  | rel x y hxy =>
    exact ⟨mem_vertices.mpr ⟨(x, y), hxy, Or.inl rfl⟩,
      mem_vertices.mpr ⟨(x, y), hxy, Or.inr rfl⟩⟩
  | refl => exact absurd rfl hne
  | symm _ _ _ ih => exact (ih hne.symm).symm
  | trans a b c _ _ ih1 ih2 =>
    by_cases hab : a = b
    · exact hab ▸ ih2 (hab ▸ hne)
    · by_cases hbc : b = c
      · exact hbc ▸ ih1 (hbc ▸ hne)
      · exact ⟨(ih1 hab).1, (ih2 hbc).2⟩

/-! ### The simple graph of a tree edge list -/

/-- The simple graph on the vertices of `T` joining the endpoints of every non-loop edge of `T`. -/
private abbrev treeGraph (T : List (α × α)) : SimpleGraph {v // v ∈ vertices T} :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ T

/-- An edge of `T` as an unordered pair of vertices of `T`. -/
private def liftEdge (T : List (α × α)) (e : {e // e ∈ T}) : Sym2 {v // v ∈ vertices T} :=
  s(⟨e.val.1, mem_vertices.mpr ⟨_, e.property, Or.inl rfl⟩⟩,
    ⟨e.val.2, mem_vertices.mpr ⟨_, e.property, Or.inr rfl⟩⟩)

/-- Every edge of `treeGraph T` is the lift of an edge of `T`. -/
private theorem edgeSet_treeGraph_subset (T : List (α × α)) :
    (treeGraph T).edgeSet ⊆ {x | x ∈ T.attach.map (liftEdge T)} := by
  rintro ⟨u, v⟩ ⟨-, h | h⟩
  · exact List.mem_map.mpr ⟨⟨_, h⟩, List.mem_attach _ _, rfl⟩
  · exact List.mem_map.mpr ⟨⟨_, h⟩, List.mem_attach _ _, Sym2.eq_swap⟩

/-- Vertices joined by `T` are both or neither endpoints of `T`. -/
private theorem eqvGen_mem_vertices_iff {T : List (α × α)} {s t : α}
    (hst : Relation.EqvGen (fun p q => (p, q) ∈ T) s t) :
    s ∈ vertices T ↔ t ∈ vertices T := by
  rcases eq_or_ne s t with rfl | hne
  · rfl
  · exact (mem_vertices_of_eqvGen_ne hst hne).elim iff_of_true

/-- Endpoints of `T` joined by `T` are joined in `treeGraph T`. -/
private theorem reachable_treeGraph_of_eqvGen {T : List (α × α)} {a b : α}
    (h : Relation.EqvGen (fun x y => (x, y) ∈ T) a b) (ha : a ∈ vertices T)
    (hb : b ∈ vertices T) : (treeGraph T).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | rel x y hxy =>
    by_cases hxy' : x = y
    · subst hxy'; rfl
    · exact Adj.reachable ⟨fun h => hxy' (congrArg Subtype.val h), Or.inl hxy⟩
  | refl => rfl
  | symm _ _ _ ih => exact (ih hb ha).symm
  | trans _ y _ hxy _ ih1 ih2 =>
    have hy := (eqvGen_mem_vertices_iff hxy).mp ha
    exact (ih1 ha hy).trans (ih2 hy hb)

/-- For a nonempty `IsTreeEdges T`, `treeGraph T` is a Mathlib tree whose edges are exactly the
(pairwise distinct) edges of `T`. -/
private theorem isTree_treeGraph {T : List (α × α)} (hT : IsTreeEdges T) (hne : T ≠ []) :
    (treeGraph T).IsTree ∧ (treeGraph T).edgeSet = {x | x ∈ T.attach.map (liftEdge T)} ∧
      (T.attach.map (liftEdge T)).Nodup := by
  obtain ⟨hconn, hlen⟩ := hT.resolve_left hne
  set L := T.attach.map (liftEdge T)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil T hne
  have hG : (treeGraph T).Connected :=
    { preconnected := fun u v =>
        reachable_treeGraph_of_eqvGen (hconn _ u.property _ v.property) u.property v.property
      nonempty := ⟨⟨_, mem_vertices.mpr ⟨e, he, Or.inl rfl⟩⟩⟩ }
  have hV : Nat.card {v // v ∈ vertices T} = T.length + 1 :=
    (Nat.card_eq_of_equiv_fin ((nodup_vertices T).getEquiv _).symm).trans hlen.symm
  have hsub : (treeGraph T).edgeSet.ncard ≤ L.toFinset.card := by
    rw [← Set.ncard_coe_finset, List.coe_toFinset]
    exact Set.ncard_le_ncard (edgeSet_treeGraph_subset T) (List.finite_toSet L)
  have hcard := hG.card_vert_le_card_edgeSet_add_one
  rw [hV, Nat.card_coe_set_eq] at hcard
  have hLlen : L.length = T.length := by simp [L]
  have hLcard := L.toFinset_card_le
  refine ⟨isTree_iff_connected_and_card.mpr ⟨hG, by rw [hV, Nat.card_coe_set_eq]; omega⟩,
    Set.eq_of_subset_of_ncard_le (edgeSet_treeGraph_subset T) ?_ (List.finite_toSet L),
    List.nodup_iff_length_dedup_eq.mpr ?_⟩
  · rw [← List.coe_toFinset, Set.ncard_coe_finset]
    omega
  rw [← List.card_toFinset]
  omega

/-- The degree of a vertex in `treeGraph T` is its degree in `T`. -/
private theorem degree_treeGraph {T : List (α × α)} (hT : IsTreeEdges T) (hne : T ≠ [])
    (v : {v // v ∈ vertices T}) [Fintype ((treeGraph T).neighborSet v)] :
    (treeGraph T).degree v = Euler.degree T v.val := by
  classical
  obtain ⟨-, hE, hnd⟩ := isTree_treeGraph hT hne
  have hloop : ∀ e : {e // e ∈ T}, ¬ (liftEdge T e).IsDiag := fun e =>
    (treeGraph T).not_isDiag_of_mem_edgeSet
      (by rw [hE]; exact List.mem_map_of_mem (List.mem_attach _ e))
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, Finset.card_filter,
    show (treeGraph T).edgeFinset = (T.attach.map (liftEdge T)).toFinset by ext; simp [hE],
    List.sum_toFinset _ hnd, List.map_map, Euler.degree,
    show T.map (ends v.val) = T.attach.map (ends v.val ∘ Subtype.val) by
      rw [← List.map_map, List.attach_map_subtype_val]]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  have hab : e.val.1 ≠ e.val.2 := fun h => hloop e (Sym2.mk_isDiag_iff.mpr (Subtype.ext h))
  simp only [Function.comp, liftEdge, Sym2.mem_iff, Subtype.ext_iff, ends]
  grind

/-- Every nonempty finite tree has at least two leaves. -/
theorem two_le_leafCount_of_isTreeEdges {T : List (α × α)} (hT : IsTreeEdges T) (hne : T ≠ []) :
    2 ≤ leafCount T := by
  classical
  obtain ⟨hG, -⟩ := isTree_treeGraph hT hne
  have : Nontrivial {v // v ∈ vertices T} := Finite.one_lt_card_iff_nontrivial.mp <| by
    rw [Nat.card_eq_of_equiv_fin ((nodup_vertices T).getEquiv _).symm,
      ← (hT.resolve_left hne).2]
    exact Nat.lt_add_of_pos_left (List.length_pos_of_ne_nil hne)
  obtain ⟨u, v, huv, hu, hv⟩ := hG.exists_ne_and_degree_eq_one
  rw [degree_treeGraph hT hne] at hu hv
  have hsub : [u.val, v.val] ⊆ leaves T := by simp [mem_leaves, hu, hv]
  have hnd : [u.val, v.val].Nodup := by simpa using fun h => huv (Subtype.ext h)
  exact (hnd.subperm hsub).length_le

/-! ### KMB non-terminal leaf pruning -/

/-- Whether `e` is incident to a degree-1 vertex of `T` outside the terminal list `R`. -/
@[expose] def isPrunableEdge (R : List α) (T : List (α × α)) (e : α × α) : Bool :=
  (decide (e.1 ∉ R) && decide (Euler.degree T e.1 = 1)) ||
    (decide (e.2 ∉ R) && decide (Euler.degree T e.2 = 1))

/-- Iterative pruning loop with fuel `k`. -/
@[expose] def pruneLoop : ℕ → List α → List (α × α) → List (α × α)
  | 0, _, T => T
  | k + 1, R, T =>
    match T.find? (isPrunableEdge R T) with
    | none => T
    | some e => pruneLoop k R (T.erase e)

/-- **Kou–Markowsky–Berman non-terminal leaf pruning**: iteratively remove edges incident to
degree-1 vertices outside `R`. -/
@[expose] def pruneNonTerminalLeaves (R : List α) (T : List (α × α)) : List (α × α) :=
  pruneLoop T.length R T

/-- Collapsing a degree-1 vertex `v` onto its unique neighbor `other v e` maps every `T`-path into
a `(T.erase e)`-path. -/
private theorem eqvGen_collapse_of_degree_eq_one {T : List (α × α)} {e : α × α} {v : α}
    (he : e ∈ T) (ht : touches v e = true) (hdeg : Euler.degree T v = 1) {a b : α}
    (h : Relation.EqvGen (fun x y => (x, y) ∈ T) a b) :
    Relation.EqvGen (fun x y => (x, y) ∈ T.erase e)
      (if a = v then other v e else a) (if b = v then other v e else b) := by
  have hperm := List.perm_cons_erase he
  have hdeg' : Euler.degree (e :: T.erase e) v = 1 := by
    rw [← degree_eq_of_perm (hperm.map undirected)]
    exact hdeg
  rw [degree_cons, ends_of_touches ht] at hdeg'
  have hne_other : v ≠ other v e := by
    intro hveq
    rw [ite_eq_left rfl, ite_eq_left hveq] at hdeg'
    omega
  have hdeg_rest : Euler.degree (T.erase e) v = 0 := by
    rw [ite_eq_left rfl, ite_eq_right hne_other] at hdeg'
    omega
  have hnot_touch : ∀ g ∈ T.erase e, g.1 ≠ v ∧ g.2 ≠ v := by
    intro g hg
    have hg0 : ends v g = 0 :=
      (List.sum_eq_zero_iff.mp hdeg_rest) (ends v g) (List.mem_map_of_mem hg)
    simp only [ends] at hg0
    constructor <;> intro hgv <;> simp [hgv] at hg0
  refine ((Relation.EqvGen.equivalence _).comap
    (fun x => if x = v then other v e else x)).eqvGen_iff.mp <| h.mono ?_
  intro x y hmem
  dsimp only [Function.onFun]
  by_cases hxye : (x, y) = e
  · have hsym : s(x, y) = s(v, other v e) := by
      rw [← undirected_mk, hxye]
      exact undirected_eq_of_touches ht
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hne_other.symm, Relation.EqvGen.refl]
  · have hmem' : (x, y) ∈ T.erase e := (List.mem_erase_of_ne hxye).mpr hmem
    have ⟨hx, hy⟩ := hnot_touch (x, y) hmem'
    rw [ite_eq_right hx, ite_eq_right hy]
    exact .rel _ _ hmem'

/-- Removing the unique edge incident to a degree-1 vertex `v` preserves connectivity among all
other vertices. -/
private theorem eqvGen_erase_of_degree_eq_one {T : List (α × α)} {e : α × α} {v : α}
    (he : e ∈ T) (ht : touches v e = true) (hdeg : Euler.degree T v = 1) {a b : α}
    (ha : a ≠ v) (hb : b ≠ v) (h : Relation.EqvGen (fun x y => (x, y) ∈ T) a b) :
    Relation.EqvGen (fun x y => (x, y) ∈ T.erase e) a b := by
  simpa [ha, hb] using eqvGen_collapse_of_degree_eq_one he ht hdeg h

/-- Removing a degree-1 vertex `v` and its unique incident edge preserves `IsTreeEdges`. -/
private theorem isTreeEdges_erase_of_degree_eq_one {T : List (α × α)} {e : α × α} {v : α}
    (hT : IsTreeEdges T) (he : e ∈ T) (ht : touches v e = true) (hdeg : Euler.degree T v = 1) :
    IsTreeEdges (T.erase e) := by
  by_cases hnil : T.erase e = []
  · exact Or.inl hnil
  right
  have hTne : T ≠ [] := fun h0 => by simp [h0] at he
  obtain ⟨hconn, hlen⟩ := hT.resolve_left hTne
  have hperm := List.perm_cons_erase he
  have hdeg' : Euler.degree (e :: T.erase e) v = 1 := by
    rw [← degree_eq_of_perm (hperm.map undirected)]; exact hdeg
  rw [degree_cons, ends_of_touches ht] at hdeg'
  have hne_other : v ≠ other v e := by
    intro hveq; rw [ite_eq_left rfl, ite_eq_left hveq] at hdeg'; omega
  have hdeg_rest : Euler.degree (T.erase e) v = 0 := by
    rw [ite_eq_left rfl, ite_eq_right hne_other] at hdeg'; omega
  have hv_not_mem : v ∉ vertices (T.erase e) := fun hv => by
    have := degree_pos_of_mem_vertices hv; omega
  have hv_mem : v ∈ vertices T := by
    obtain ⟨a, b⟩ := e
    simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at ht
    exact mem_vertices.mpr ⟨(a, b), he, ht⟩
  have hsub : ∀ x ∈ vertices (T.erase e), x ∈ vertices T := fun x hx => by
    obtain ⟨g, hg, hgx⟩ := mem_vertices.mp hx
    exact mem_vertices.mpr ⟨g, List.mem_of_mem_erase hg, hgx⟩
  have hother_mem : other v e ∈ vertices (T.erase e) := by
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil (T.erase e) hnil
    have hg1_V : g.1 ∈ vertices (T.erase e) := mem_vertices.mpr ⟨g, hg, Or.inl rfl⟩
    have hg1_ne : g.1 ≠ v := fun h => hv_not_mem (h ▸ hg1_V)
    have hreach : Relation.EqvGen (fun x y => (x, y) ∈ T.erase e) g.1 (other v e) := by
      have hc := eqvGen_collapse_of_degree_eq_one he ht hdeg (hconn g.1 (hsub _ hg1_V) v hv_mem)
      simpa [hg1_ne] using hc
    rcases eq_or_ne g.1 (other v e) with hgo | hgo
    · exact hgo ▸ hg1_V
    · exact (mem_vertices_of_eqvGen_ne hreach hgo).2
  have hV_perm : (vertices T).Perm (v :: vertices (T.erase e)) := by
    refine (List.perm_ext_iff_of_nodup (nodup_vertices T)
      (List.nodup_cons.mpr ⟨hv_not_mem, nodup_vertices (T.erase e)⟩)).mpr fun x => ?_
    simp only [List.mem_cons]
    constructor
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        obtain ⟨g, hg, hgx⟩ := mem_vertices.mp hx
        by_cases hge : g = e
        · have hsym := undirected_eq_of_touches ht
          rw [← hge, undirected, undirected_mk, Sym2.eq_iff] at hsym
          rcases hgx with hgx | hgx <;> rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (hgx.trans h1) hxv
          · rw [hgx, h1, hge]; exact hother_mem
          · rw [hgx, h2, hge]; exact hother_mem
          · exact absurd (hgx.trans h2) hxv
        · exact mem_vertices.mpr ⟨g, (List.mem_erase_of_ne hge).mpr hg, hgx⟩
    · rintro (rfl | hx)
      · exact hv_mem
      · exact hsub x hx
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · exact eqvGen_erase_of_degree_eq_one he ht hdeg
      (fun h => hv_not_mem (h ▸ ha)) (fun h => hv_not_mem (h ▸ hb))
      (hconn a (hsub a ha) b (hsub b hb))
  · have hlen_v := hV_perm.length_eq
    rw [List.length_cons] at hlen_v
    rw [List.length_erase_of_mem he]
    have hpos : 0 < T.length := List.length_pos_of_mem he
    omega

private theorem pruneLoop_sublist (k : ℕ) (R : List α) (T : List (α × α)) :
    (pruneLoop k R T).Sublist T := by
  fun_induction pruneLoop k R T with
  | case1 | case2 => exact List.Sublist.refl _
  | case3 k R T e hfind ih => exact ih.trans List.erase_sublist

theorem pruneNonTerminalLeaves_sublist (R : List α) (T : List (α × α)) :
    (pruneNonTerminalLeaves R T).Sublist T :=
  pruneLoop_sublist T.length R T

/-- Non-terminal leaf pruning never increases the edge cost. -/
theorem edgeCost_pruneNonTerminalLeaves_le (δ : α → α → ℕ) (R : List α) (T : List (α × α)) :
    edgeCost δ (pruneNonTerminalLeaves R T) ≤ edgeCost δ T :=
  List.Sublist.sum_le_sum ((pruneNonTerminalLeaves_sublist R T).map _) fun _ _ => Nat.zero_le _

private theorem connects_pruneLoop (k : ℕ) (R : List α) {T : List (α × α)} (hT : Connects T R) :
    Connects (pruneLoop k R T) R := by
  fun_induction pruneLoop k R T with
  | case1 | case2 => exact hT
  | case3 k R T e hfind ih =>
    have he : e ∈ T := List.mem_of_find?_eq_some hfind
    have hp : isPrunableEdge R T e = true := List.find?_some hfind
    simp only [isPrunableEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ih fun a ha b hb => ?_
    rcases hp with ⟨h1, hd1⟩ | ⟨h2, hd2⟩
    · exact eqvGen_erase_of_degree_eq_one he (by simp [touches]) hd1
        (fun h => h1 (h ▸ ha)) (fun h => h1 (h ▸ hb)) (hT a ha b hb)
    · exact eqvGen_erase_of_degree_eq_one he (by simp [touches]) hd2
        (fun h => h2 (h ▸ ha)) (fun h => h2 (h ▸ hb)) (hT a ha b hb)

/-- Non-terminal leaf pruning preserves terminal connectivity. -/
theorem connects_pruneNonTerminalLeaves {R : List α} {T : List (α × α)} (hT : Connects T R) :
    Connects (pruneNonTerminalLeaves R T) R :=
  connects_pruneLoop T.length R hT

private theorem isTreeEdges_pruneLoop (k : ℕ) (R : List α) {T : List (α × α)}
    (hT : IsTreeEdges T) : IsTreeEdges (pruneLoop k R T) := by
  fun_induction pruneLoop k R T with
  | case1 | case2 => exact hT
  | case3 k R T e hfind ih =>
    have he : e ∈ T := List.mem_of_find?_eq_some hfind
    have hp : isPrunableEdge R T e = true := List.find?_some hfind
    simp only [isPrunableEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨_, hd1⟩ | ⟨_, hd2⟩
    · exact ih (isTreeEdges_erase_of_degree_eq_one hT he (by simp [touches]) hd1)
    · exact ih (isTreeEdges_erase_of_degree_eq_one hT he (by simp [touches]) hd2)

/-- Non-terminal leaf pruning preserves the tree structure. -/
theorem isTreeEdges_pruneNonTerminalLeaves (R : List α) {T : List (α × α)} (hT : IsTreeEdges T) :
    IsTreeEdges (pruneNonTerminalLeaves R T) :=
  isTreeEdges_pruneLoop T.length R hT

private theorem mem_of_degree_pruneLoop_eq_one (k : ℕ) (R : List α) {T : List (α × α)}
    (hk : T.length ≤ k) {v : α} (hdeg : Euler.degree (pruneLoop k R T) v = 1) : v ∈ R := by
  fun_induction pruneLoop k R T with
  | case1 R T =>
    obtain rfl : T = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
    simp at hdeg
  | case2 k R T hfind =>
    have hv : v ∈ vertices T := by
      by_contra hnv
      have := degree_eq_zero_of_not_mem_vertices hnv
      omega
    obtain ⟨e, he, hve⟩ := mem_vertices.mp hv
    have hnone := List.find?_eq_none.mp hfind e he
    by_contra hnv
    rcases hve with rfl | rfl
    · simp [isPrunableEdge, hnv, hdeg] at hnone
    · simp [isPrunableEdge, hnv, hdeg] at hnone
  | case3 k R T e hfind ih =>
    have he : e ∈ T := List.mem_of_find?_eq_some hfind
    have hlen : (T.erase e).length ≤ k := by rw [List.length_erase_of_mem he]; omega
    exact ih hlen hdeg

/-- After KMB pruning, every remaining degree-1 vertex is a terminal in `R`. -/
theorem mem_of_degree_pruneNonTerminalLeaves_eq_one (R : List α) (T : List (α × α)) {v : α}
    (hdeg : Euler.degree (pruneNonTerminalLeaves R T) v = 1) : v ∈ R :=
  mem_of_degree_pruneLoop_eq_one T.length R le_rfl hdeg

/-- After KMB pruning, the number of leaves is at most the number of distinct terminals. -/
theorem leafCount_pruneNonTerminalLeaves_le (R : List α) (T : List (α × α)) :
    leafCount (pruneNonTerminalLeaves R T) ≤ R.dedup.length := by
  have hsub : leaves (pruneNonTerminalLeaves R T) ⊆ R.dedup := fun v hv =>
    List.mem_dedup.mpr (mem_of_degree_pruneNonTerminalLeaves_eq_one R T (mem_leaves.mp hv))
  exact ((nodup_leaves _).subperm hsub).length_le

/-! ### The leaf-segment coverage lemma -/

/-- In a finite tree `G`, for every neighbor `x` of `z`, there is a degree-1 vertex (leaf)
reachable from `x` in `G` by a walk avoiding `z`. -/
private theorem exists_leaf_avoiding {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {z x : V} (hxz : G.Adj z x) :
    ∃ l : V, G.degree l = 1 ∧ ∃ p : G.Walk x l, z ∉ p.support := by
  classical
  let A : Finset V := Finset.univ.filter fun u => ∃ p : G.Walk x u, z ∉ p.support
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Walk.nil, by simp [hxz.ne]⟩
  obtain ⟨u, huA, hmax⟩ := A.exists_max_image (fun u => G.dist z u) ⟨x, hxA⟩
  obtain ⟨pxu, hpxu⟩ := (Finset.mem_filter.mp huA).2
  have huz : u ≠ z := fun h => hpxu (h ▸ pxu.end_mem_support)
  obtain ⟨pzu, hpzu, hdist_u⟩ := (hG.connected z u).exists_path_of_dist
  have hnil : ¬ pzu.Nil := Walk.not_nil_of_ne huz.symm
  refine ⟨u, ?_, pxu, hpxu⟩
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨pzu.penultimate, (pzu.adj_penultimate hnil).symm, fun w huw => ?_⟩
  by_contra hne_pen
  have hw_not_supp : w ∉ pzu.support := fun hws =>
    hne_pen (hG.isAcyclic.eq_penultimate_of_adj_end hpzu huw hws)
  have hconcat_path : (pzu.concat huw).IsPath := hpzu.concat hw_not_supp huw
  have hw_dist : G.dist z w = pzu.length + 1 := by
    obtain ⟨pzw, hpzw, hdzw⟩ := (hG.connected z w).exists_path_of_dist
    have heq : pzw = pzu.concat huw :=
      congrArg Subtype.val ((hG.isAcyclic.subsingleton_path z w).elim ⟨pzw, hpzw⟩ ⟨_, hconcat_path⟩)
    rw [← hdzw, heq, Walk.length_concat]
  have hwz : w ≠ z := fun h => hw_not_supp (h ▸ pzu.start_mem_support)
  have hwA : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, pxu.concat huw, by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    exact not_or.mpr ⟨hpxu, hwz.symm⟩⟩
  have hle := hmax w hwA
  omega

/-- Any walk in a tree `T` that visits every leaf of `T` must visit every vertex of `T`. -/
private theorem mem_walk_of_forall_leaves_mem {T : List (α × α)} (hT : IsTreeEdges T) (hne : T ≠ [])
    {w : List α} (hw_edges : ∀ e ∈ w.consecutivePairs, e ∈ T ∨ (e.2, e.1) ∈ T)
    (hw_leaves : ∀ l ∈ leaves T, l ∈ w) {z : α} (hz : z ∈ vertices T) : z ∈ w := by
  classical
  by_contra hzw
  obtain ⟨hG, hE, -⟩ := isTree_treeGraph hT hne
  set G := treeGraph T
  have hleaf : ∀ v, G.degree v = 1 → v.val ∈ w := fun v hv =>
    hw_leaves _ (mem_leaves.mpr (degree_treeGraph hT hne v ▸ hv))
  -- `z` is not a leaf, so it has two distinct neighbours `x₁`, `x₂`, each leading to a leaf.
  have hz2 : 1 < (G.neighborFinset ⟨z, hz⟩).card := by
    have h0 := degree_pos_of_mem_vertices hz
    have h1 : Euler.degree T z ≠ 1 := fun h => hzw (hw_leaves z (mem_leaves.mpr h))
    rw [card_neighborFinset_eq_degree, degree_treeGraph hT hne]
    dsimp only
    omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp hz2
  rw [mem_neighborFinset] at hx₁ hx₂
  obtain ⟨l₁, hl₁, p₁, hp₁⟩ := exists_leaf_avoiding hG hx₁
  obtain ⟨l₂, hl₂, p₂, hp₂⟩ := exists_leaf_avoiding hG hx₂
  -- Read `w` as a walk of `G`; it contains both leaves and avoids `z`.
  have hwV : ∀ y ∈ w, y ∈ vertices T := by
    intro y hy
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hy)
    have hstep : ∀ e ∈ (a :: u).consecutivePairs,
        Relation.EqvGen (fun x y => (x, y) ∈ T) e.1 e.2 := fun e he =>
      (hw_edges e he).elim (fun h => .rel _ _ h) fun h => .symm _ _ (.rel _ _ h)
    exact (eqvGen_mem_vertices_iff (.trans _ _ _
      (.symm _ _ (eqvGen_of_mem_cons hstep _ (hleaf l₁ hl₁))) (eqvGen_of_mem_cons hstep _ hy))).mp
      l₁.property
  have hadj : ∀ e (he : e ∈ T), G.Adj ⟨e.1, mem_vertices.mpr ⟨e, he, Or.inl rfl⟩⟩
      ⟨e.2, mem_vertices.mpr ⟨e, he, Or.inr rfl⟩⟩ := fun e he =>
    G.mem_edgeSet.mp (hE ▸ List.mem_map_of_mem (f := liftEdge T) (List.mem_attach _ ⟨e, he⟩))
  have hchain : (w.pmap Subtype.mk hwV).IsChain G.Adj := by
    rw [List.isChain_pmap, List.isChain_iff_forall_mem_consecutivePairs]
    intro e he
    refine ⟨hwV _ (List.fst_mem_of_mem_consecutivePairs he),
      hwV _ (List.snd_mem_of_mem_consecutivePairs he), ?_⟩
    rcases hw_edges e he with h | h
    · exact hadj e h
    · exact (hadj _ h).symm
  let W := Walk.ofSupport _ (by simpa using List.ne_nil_of_mem (hleaf l₁ hl₁)) hchain
  have hW : ∀ v, v ∈ W.support ↔ v.val ∈ w := fun v => by
    rw [Walk.support_ofSupport, List.mem_pmap]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => ⟨_, h, rfl⟩⟩
  -- Joining `x₁ → l₁ → l₂ → x₂` gives a walk avoiding `z`, contradicting acyclicity.
  let q := ((p₁.append (W.takeUntil l₁ ((hW _).mpr (hleaf l₁ hl₁))).reverse).append
    (W.takeUntil l₂ ((hW _).mpr (hleaf l₂ hl₂)))).append p₂.reverse
  have hq : ⟨z, hz⟩ ∉ q.support := by
    intro h
    simp only [q, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at h
    rcases h with ((h | h) | h) | h
    · exact hp₁ h
    · exact hzw ((hW _).mp (W.support_takeUntil_subset_support _ h))
    · exact hzw ((hW _).mp (W.support_takeUntil_subset_support _ h))
    · exact hp₂ h
  have hx := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
    (p := .cons hx₁.symm .nil) (by simp [hx₁.ne']) q.toPath.property hx₂
    (fun h => hq (q.support_toPath_subset_support h))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  exact hx.elim (fun h => hxne h.symm) fun h => hx₂.ne h.symm

/-! ### The `2 (1 - 1/ℓ)` Kou–Markowsky–Berman leaf bound -/

/-- Deleting the heaviest of `ℓ` leaf-to-leaf segments from an Euler circuit of `2T` produces an
open walk visiting all vertices of `T` whose cost satisfies `ℓ · cost(W') ≤ 2 (ℓ - 1) · cost(T)`. -/
private theorem exists_openWalk_of_isTreeEdges {δ : α → α → ℕ} (hsymm : ∀ x y, δ x y = δ y x)
    {T : List (α × α)} (hT : IsTreeEdges T) (hne : T ≠ []) :
    ∃ w : List α,
      (∀ v ∈ vertices T, v ∈ w) ∧
      leafCount T * pathCost δ w ≤ 2 * (leafCount T - 1) * edgeCost δ T := by
  have hℓ2 : 2 ≤ leafCount T := two_le_leafCount_of_isTreeEdges hT hne
  obtain ⟨l₀, hl₀_mem⟩ := List.exists_mem_of_ne_nil (leaves T)
    (List.ne_nil_of_length_pos (by unfold leafCount at hℓ2; omega))
  have hl₀_V : l₀ ∈ vertices T := (List.mem_filter.mp hl₀_mem).1
  obtain ⟨hconn, _⟩ := hT.resolve_left hne
  -- Double `T` and take an Euler circuit `W = l₀ :: U ++ [l₀]` of cost `2 · cost(T)`.
  set H := T ++ T.map Prod.swap with hH
  have hwE : IsEulerCircuit H l₀ (eulerCircuit H l₀) := isEulerCircuit_double fun e he =>
    hconn e.1 (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩) l₀ hl₀_V
  have hHne : H ≠ [] := fun h0 => hne (List.append_eq_nil_iff.mp h0).1
  have hwCost : pathCost δ (eulerCircuit H l₀) = 2 * edgeCost δ T := by
    rw [pathCost, sum_map_consecutivePairs_eq hsymm hwE, sum_map_double hsymm, smul_eq_mul]
    rfl
  obtain ⟨w', hw'⟩ := List.head?_eq_some_iff.mp hwE.head
  obtain ⟨U, hU⟩ : ∃ U, w' = U ++ [l₀] := by
    cases w' with
    | nil =>
      have hp := hwE.perm
      rw [hw'] at hp
      simp only [List.consecutivePairs_singleton, List.map_nil] at hp
      exact absurd (List.map_eq_nil_iff.mp hp.symm.eq_nil) hHne
    | cons b w'' =>
      exact List.getLast?_eq_some_iff.mp
        (by rw [hw'] at hwE; exact List.getLast?_cons_cons ▸ hwE.getLast)
  have hW_eq : eulerCircuit H l₀ = (l₀ :: U) ++ [l₀] := by simp [hw', hU]
  -- Each leaf has degree `2` in `H`, so it occurs once in `l₀ :: U`.
  have hcount_leaf : ∀ l ∈ leaves T, (l₀ :: U).count l = 1 := by
    intro l hl
    have hdegW := degree_consecutivePairs_cons l₀ (U ++ [l₀]) l
    have hlast : (l₀ :: (U ++ [l₀])).getLast (List.cons_ne_nil _ _) = l₀ := by simp
    have hpermW : Euler.degree (l₀ :: (U ++ [l₀])).consecutivePairs l = Euler.degree H l := by
      rw [← List.cons_append, ← hW_eq]
      exact degree_eq_of_perm hwE.perm l
    rw [hpermW, hH, degree_double, mem_leaves.mp hl, hlast, ← List.cons_append, List.count_append,
      List.count_singleton] at hdegW
    rcases eq_or_ne l l₀ with rfl | hll
    · simp only [↓reduceIte, beq_self_eq_true] at hdegW; omega
    · simp only [ite_eq_right hll, beq_false_of_ne hll.symm, Bool.false_eq_true, ↓reduceIte]
        at hdegW
      omega
  -- Split `l₀ :: U` into `ℓ` leaf-to-leaf blocks and pick the most expensive one.
  let P : α → Bool := fun x => decide (x ∈ leaves T)
  obtain ⟨segs, hsegs_len, hsegs_flat, hsegs_spec⟩ :=
    exists_leaf_blocks P (l₀ :: U) ⟨l₀, U, rfl, decide_eq_true hl₀_mem⟩
  have hfilt_perm : ((l₀ :: U).filter P).Perm (leaves T) := by
    refine List.perm_iff_count.mpr fun x => ?_
    by_cases hx : x ∈ leaves T
    · rw [List.count_filter]
      · rw [hcount_leaf x hx, List.count_eq_one_of_mem (nodup_leaves T) hx]
      · exact decide_eq_true hx
    · rw [List.count_eq_zero.mpr (by simp [P, hx]), List.count_eq_zero.mpr hx]
  set costs := segCosts δ l₀ segs with hcosts
  have hcosts_len : costs.length = leafCount T :=
    (length_segCosts δ l₀ segs).trans (hsegs_len.trans hfilt_perm.length_eq)
  have hcosts_sum : costs.sum = 2 * edgeCost δ T := by
    rw [hcosts, sum_segCosts, hsegs_flat, ← hW_eq, hwCost]
  obtain ⟨m, hm_opt⟩ := Option.isSome_iff_exists.mp
    (List.isSome_max?_of_ne_nil (l := costs) (List.ne_nil_of_length_pos (by omega)))
  obtain ⟨hm_mem, hm_max⟩ := List.max?_eq_some_iff.mp hm_opt
  have hCm : 2 * edgeCost δ T ≤ leafCount T * m := by
    simpa [hcosts_sum, hcosts_len, smul_eq_mul] using List.sum_le_length_nsmul costs m hm_max
  obtain ⟨A, s, B, hsplit, rfl⟩ := exists_split_of_mem_segCosts hm_mem
  obtain ⟨l_i, body, rfl, -, hbody⟩ := hsegs_spec s (by simp [hsplit])
  -- Deleting that block from the circuit leaves the open walk `w`.
  have hx₀ : A.flatten.headD l_i = l₀ := by
    have h := congrArg List.head? hsegs_flat
    rw [hsplit, List.flatten_append, List.flatten_cons] at h
    generalize A.flatten = X at h ⊢
    cases X <;> simp_all
  let w : List α := B.flatten ++ A.flatten ++ [l_i]
  have hperm : (eulerCircuit H l₀).consecutivePairs.Perm
      (w.consecutivePairs ++ (l_i :: body ++ [B.flatten.headD l₀]).consecutivePairs) := by
    have h := consecutivePairs_perm_deleteBlock A.flatten body B.flatten l_i
    rw [hx₀] at h
    rw [hW_eq, ← hsegs_flat, hsplit]
    simpa only [w, List.flatten_append, List.flatten_cons, List.append_assoc, List.cons_append]
      using h
  have hcost_w : pathCost δ w + pathCost δ (l_i :: body ++ [B.flatten.headD l₀]) =
      2 * edgeCost δ T := by
    rw [← hwCost, pathCost, pathCost, pathCost, ← List.sum_append, ← List.map_append]
    exact (hperm.map _).sum_eq.symm
  have hw_edges : ∀ e ∈ w.consecutivePairs, e ∈ T ∨ (e.2, e.1) ∈ T := by
    intro ⟨e1, e2⟩ he
    have hmem := hwE.perm.subset
      (List.mem_map_of_mem (hperm.symm.subset (List.mem_append_left _ he)))
    rw [List.map_append, map_undirected_map_swap, List.mem_append, or_self] at hmem
    obtain ⟨⟨f1, f2⟩, hf, hfe⟩ := List.mem_map.mp hmem
    simp only [undirected_mk, Sym2.eq_iff] at hfe
    rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hf]
  have hw_leaves : ∀ l ∈ leaves T, l ∈ w := by
    intro l hl
    have hl_U : l ∈ l₀ :: U := List.count_pos_iff.mp (by rw [hcount_leaf l hl]; omega)
    rw [← hsegs_flat, hsplit, List.flatten_append, List.flatten_cons, List.mem_append,
      List.mem_append, List.mem_cons] at hl_U
    rcases hl_U with h | (rfl | h) | h
    · simp [w, h]
    · simp [w]
    · simpa [P, hl] using hbody l h
    · simp [w, h]
  refine ⟨w, fun v hv => mem_walk_of_forall_leaves_mem hT hne hw_edges hw_leaves hv, ?_⟩
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', leafCount T = ℓ' + 1 := ⟨leafCount T - 1, by omega⟩
  rw [hℓ'] at hCm ⊢
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- **The Kou–Markowsky–Berman `2 (1 - 1/ℓ)` leaf bound for metric Steiner tree**
([KouMarkowskyBerman1981]): for symmetric `δ` with the triangle inequality, duplicate-free
terminals `R`, and any tree `T` connecting `R`,
`leafCount T · cost(steinerMST δ R) ≤ 2 (leafCount T - 1) · cost(T)`. -/
theorem leafCount_mul_edgeCost_steinerMST_le {δ : α → α → ℕ} (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {R : List α} (hR : R.Nodup)
    {T : List (α × α)} (hT_tree : IsTreeEdges T) (hT_conn : Connects T R) :
    leafCount T * edgeCost δ (steinerMST δ R) ≤ 2 * (leafCount T - 1) * edgeCost δ T := by
  rw [edgeCost_steinerMST]
  rcases Nat.lt_or_ge R.length 2 with hk | hk
  · have hzero : totalWeight (kruskalEdges (completeEdges (terminalCost δ R))) = 0 := by
      have h0 := mul_totalWeight_kruskalEdges_le (terminalCost δ R)
        (List.nodup_finRange R.length) List.mem_finRange
      rcases Nat.eq_zero_or_pos R.length with hR0 | hR1
      · obtain rfl : R = [] := List.eq_nil_of_length_eq_zero hR0
        have hle := (kruskalEdges_isAcyclic (completeEdges (terminalCost δ []))).length_le
        rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)]; rfl
      · have hsub0 : R.length - 1 = 0 := by omega
        rw [hsub0, Nat.zero_mul] at h0
        exact Nat.eq_zero_of_le_zero (by nlinarith)
    simp [hzero]
  have hTne : T ≠ [] := by
    rintro rfl
    have hne : R[0] ≠ R[1] := fun h => nomatch hR.getElem_inj_iff.mp h
    have h01 := hT_conn R[0] (List.getElem_mem (by omega)) R[1] (List.getElem_mem hk)
    exact hne ((Equivalence.eqvGen_iff eq_equivalence).mp
      (h01.mono fun _ _ h => absurd h List.not_mem_nil))
  obtain ⟨w, hw_V, hw_cost⟩ := exists_openWalk_of_isTreeEdges hsymm hT_tree hTne
  have hR_V : ∀ r ∈ R, r ∈ vertices T := by
    intro r hr
    obtain ⟨r', hr', hne'⟩ : ∃ r' ∈ R, r ≠ r' := by
      by_cases h0 : r = R[0]
      · refine ⟨R[1], List.getElem_mem hk, ?_⟩
        rw [h0]
        intro h
        exact nomatch hR.getElem_inj_iff.mp h
      · exact ⟨R[0], List.getElem_mem (by omega), h0⟩
    exact (mem_vertices_of_eqvGen_ne (hT_conn r hr r' hr') hne').1
  set p := w.dedup.filter fun x => decide (x ∈ R) with hp
  have hp_sub : p.Sublist w := List.filter_sublist.trans (List.dedup_sublist w)
  have hp_nd : p.Nodup := (List.nodup_dedup w).filter _
  have hp_R : ∀ x ∈ p, x ∈ R := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hR_p : ∀ r ∈ R, r ∈ p := fun r hr =>
    List.mem_filter.mpr ⟨List.mem_dedup.mpr (hw_V r (hR_V r hr)), decide_eq_true hr⟩
  let q : List (Fin R.length) :=
    p.pmap (fun x hx => ⟨R.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩) hp_R
  have hqp : q.map (fun i => R[i]) = p :=
    (List.map_pmap hp_R).trans (List.pmap_eq_self.mpr fun _ _ => List.getElem_idxOf _)
  have hq_nd : q.Nodup := List.Nodup.of_map (fun i => R[i]) (hqp.symm ▸ hp_nd)
  have hq_cov : ∀ i : Fin R.length, i ∈ q := fun i => by
    obtain ⟨j, hj, hji⟩ := List.mem_map.mp (hqp.symm ▸ hR_p R[i] (List.getElem_mem _))
    exact Fin.ext ((List.Nodup.getElem_inj_iff hR).mp hji) ▸ hj
  have hpath_eq :
      (q.consecutivePairs.map fun e => terminalCost δ R e.1 e.2).sum = pathCost δ p := by
    rw [← hqp, pathCost, List.consecutivePairs_map, List.map_map]
    rfl
  have hmst : totalWeight (kruskalEdges (completeEdges (terminalCost δ R))) ≤ pathCost δ w :=
    calc totalWeight (kruskalEdges (completeEdges (terminalCost δ R)))
        ≤ (q.consecutivePairs.map fun e => terminalCost δ R e.1 e.2).sum :=
          totalWeight_kruskalEdges_le_sum_consecutivePairs (terminalCost δ R) hq_nd hq_cov
      _ = pathCost δ p := hpath_eq
      _ ≤ pathCost δ w := pathCost_le_of_sublist δ htri hp_sub
  exact (Nat.mul_le_mul_left (leafCount T) hmst).trans hw_cost

/-- **The Kou–Markowsky–Berman `2 (1 - 1/ℓ)` leaf bound with zero diagonal**: when
`∀ x, δ x x = 0`, the leaf bound holds for arbitrary terminal lists `R` without assuming
`R.Nodup`. -/
theorem leafCount_mul_edgeCost_steinerMST_le_of_diag {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {R : List α}
    {T : List (α × α)} (hT_tree : IsTreeEdges T) (hT_conn : Connects T R) :
    leafCount T * edgeCost δ (steinerMST δ R) ≤ 2 * (leafCount T - 1) * edgeCost δ T := by
  have hconn_dedup : Connects T R.dedup := fun a ha b hb =>
    hT_conn a (List.mem_dedup.mp ha) b (List.mem_dedup.mp hb)
  have hdedup := leafCount_mul_edgeCost_steinerMST_le hsymm htri (List.nodup_dedup R) hT_tree
    hconn_dedup
  have hmst_le : edgeCost δ (steinerMST δ R) ≤ edgeCost δ (steinerMST δ R.dedup) := by
    rw [edgeCost_steinerMST]
    rcases Nat.eq_zero_or_pos R.length with hR0 | hRpos
    · obtain rfl : R = [] := List.eq_nil_of_length_eq_zero hR0
      have hle := (kruskalEdges_isAcyclic (completeEdges (terminalCost δ []))).length_le
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)]; simp
    · let K := kruskalEdges (completeEdges (terminalCost δ R.dedup))
      let firstIdx (x : α) (hx : x ∈ R) : Fin R.length :=
        ⟨R.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩
      let liftIdx (i : Fin R.dedup.length) :=
        firstIdx R.dedup[i] (List.mem_dedup.mp (List.getElem_mem _))
      let liftedK : List (WeightedEdge R.length ℕ) :=
        K.map fun e => ⟨liftIdx e.u, liftIdx e.v, δ R[liftIdx e.u] R[liftIdx e.v]⟩
      let dupEdges : List (WeightedEdge R.length ℕ) :=
        (List.finRange R.length).map fun (i : Fin R.length) =>
          let j := firstIdx R[i] (List.getElem_mem _)
          ⟨i, j, δ R[i] R[j]⟩
      let H := (liftedK ++ dupEdges).dedup
      have hHw : ∀ e ∈ H, e.weight = terminalCost δ R e.u e.v := by
        intro e he
        rcases List.mem_append.mp (List.mem_dedup.mp he) with he' | he'
        · obtain ⟨f, _, rfl⟩ := List.mem_map.mp he'; rfl
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he'; rfl
      have hHconn : ∀ a b : Fin R.length,
          Relation.EqvGen (fun x y => ∃ e ∈ H, x = e.u ∧ y = e.v) a b := by
        have hdup_rel : ∀ i : Fin R.length,
            Relation.EqvGen (fun x y => ∃ e ∈ H, x = e.u ∧ y = e.v) i
              (firstIdx R[i] (List.getElem_mem _)) := fun i =>
          .rel _ _ ⟨_, List.mem_dedup.mpr (List.mem_append_right _
            (List.mem_map_of_mem (List.mem_finRange i))), rfl, rfl⟩
        intro a b
        let dedupIdx (i : Fin R.length) : Fin R.dedup.length :=
          ⟨R.dedup.idxOf R[i], List.idxOf_lt_length_iff.mpr
            (List.mem_dedup.mpr (List.getElem_mem _))⟩
        have hK := eqvGen_kruskalEdges_completeEdges (terminalCost δ R.dedup)
          (dedupIdx a) (dedupIdx b)
        have hlift : Relation.EqvGen (fun u v => ∃ e ∈ H, u = e.u ∧ v = e.v)
            (liftIdx (dedupIdx a)) (liftIdx (dedupIdx b)) := by
          refine ((Relation.EqvGen.equivalence _).comap liftIdx).eqvGen_iff.mp <| hK.mono ?_
          rintro _ _ ⟨e, he, rfl, rfl⟩
          exact .rel _ _ ⟨_, List.mem_dedup.mpr (List.mem_append_left _
            (List.mem_map_of_mem he)), rfl, rfl⟩
        refine .trans _ _ _ (hdup_rel a) (.trans _ _ _ ?_ (.symm _ _ (hdup_rel b)))
        simpa [liftIdx, dedupIdx, firstIdx, List.getElem_idxOf] using hlift
      have hdup_w : totalWeight dupEdges = 0 := by
        refine List.sum_eq_zero fun n hn => ?_
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        dsimp [firstIdx]
        rw [List.getElem_idxOf]
        exact hdiag _
      have hlifted_w : totalWeight liftedK = edgeCost δ (steinerMST δ R.dedup) := by
        rw [edgeCost_steinerMST]
        unfold totalWeight liftedK
        rw [List.map_map]
        refine congrArg List.sum (List.map_congr_left fun e he => ?_)
        dsimp [liftIdx, firstIdx]
        rw [List.getElem_idxOf, List.getElem_idxOf]
        exact (mem_completeEdges.mp ((kruskalEdges_subperm _).subset he)).symm
      calc totalWeight (kruskalEdges (completeEdges (terminalCost δ R)))
          ≤ totalWeight H :=
            totalWeight_kruskalEdges_completeEdges_le (terminalCost δ R)
              (List.nodup_dedup _) hHw hHconn
        _ ≤ totalWeight (liftedK ++ dupEdges) :=
            Sublist.totalWeight_le (List.dedup_sublist _) fun _ _ => Nat.zero_le _
        _ = totalWeight liftedK + totalWeight dupEdges := totalWeight_append _ _
        _ = edgeCost δ (steinerMST δ R.dedup) := by rw [hlifted_w, hdup_w, Nat.add_zero]
  exact (Nat.mul_le_mul_left (leafCount T) hmst_le).trans hdedup

/-- If `T` connects the terminals `R`, there exists a tree connecting `R` of cost at most
`edgeCost δ T` with every leaf in `R`. -/
theorem exists_pruned_tree_of_connects {δ : α → α → ℕ} {R : List α} {T : List (α × α)}
    (hT : Connects T R) :
    ∃ T' : List (α × α), IsTreeEdges T' ∧ Connects T' R ∧
      edgeCost δ T' ≤ edgeCost δ T ∧ ∀ v, Euler.degree T' v = 1 → v ∈ R := by
  classical
  rcases R with _ | ⟨r₀, R'⟩
  · exact ⟨[], Or.inl rfl, (fun _ h _ _ => nomatch h), Nat.zero_le _, fun _ h => by
      simp [Euler.degree_nil] at h⟩
  · by_cases hall : ∀ r ∈ r₀ :: R', r = r₀
    · refine ⟨[], Or.inl rfl, ?_, Nat.zero_le _, fun _ h => by simp [Euler.degree_nil] at h⟩
      intro a ha b hb
      rw [hall a ha, hall b hb]
      exact .refl _
    · push Not at hall
      obtain ⟨r₁, hr₁, hrne⟩ := hall
      let T₀ := T.filter fun e => decide (Relation.EqvGen (fun x y => (x, y) ∈ T) e.1 r₀)
      have hT₀_cost : edgeCost δ T₀ ≤ edgeCost δ T :=
        List.Sublist.sum_le_sum (List.filter_sublist.map _) fun _ _ => Nat.zero_le _
      have hT₀_conn : Connects T₀ (r₀ :: R') := fun a ha b hb =>
        eqvGen_filter_component (hT a ha b hb) (hT a ha r₀ List.mem_cons_self)
      have hT₀_Vconn : Connects T₀ (vertices T₀) := by
        refine connects_of_forall_eqvGen (c := r₀) fun v hv => ?_
        obtain ⟨e, he, hve⟩ := mem_vertices.mp hv
        have he' := List.mem_filter.mp he
        have he1 : Relation.EqvGen (fun x y => (x, y) ∈ T₀) e.1 r₀ :=
          eqvGen_filter_component (of_decide_eq_true he'.2) (of_decide_eq_true he'.2)
        rcases hve with rfl | rfl
        · exact he1
        · exact .trans _ _ _ (.symm _ _ (.rel _ _ he)) he1
      set V := vertices T₀
      have hother (x : α) : ∃ y ∈ r₀ :: R', x ≠ y := by
        by_cases hx : x = r₀
        · exact ⟨r₁, hr₁, hx ▸ hrne.symm⟩
        · exact ⟨r₀, List.mem_cons_self, hx⟩
      have hR_in_V {x : α} (hx : x ∈ r₀ :: R') : x ∈ V := by
        obtain ⟨y, hy, hxy⟩ := hother x
        exact (mem_vertices_of_eqvGen_ne (hT₀_conn x hx y hy) hxy).1
      -- Every edge endpoint lies in V, where the representative index recovers the vertex.
      have : Nonempty (Fin V.length) := ⟨(List.mem_iff_get.mp (hR_in_V List.mem_cons_self)).choose⟩
      let index := Function.invFun V.get
      have hindex (i : Fin V.length) : index V[i] = i :=
        Function.leftInverse_invFun (nodup_vertices T₀).injective_get i
      have hget {x : α} (hx : x ∈ V) : V[index x] = x :=
        Function.invFun_eq (List.mem_iff_get.mp hx)
      let es := T₀.map fun e => (⟨index e.1, index e.2, δ e.1 e.2⟩ : WeightedEdge V.length ℕ)
      let F := kruskalEdges es
      let T₁ : List (α × α) := F.map fun f => (V[f.u], V[f.v])
      have hes_w : ∀ f ∈ es, f.weight = δ V[f.u] V[f.v] := by
        rintro _ hf
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
        dsimp only
        rw [hget (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩),
          hget (mem_vertices.mpr ⟨e, he, Or.inr rfl⟩)]
      have hes_total : totalWeight es = edgeCost δ T₀ := by
        simp [totalWeight, edgeCost, es, Function.comp_def]
      have hT₁_cost : edgeCost δ T₁ ≤ edgeCost δ T₀ := by
        have h1 : edgeCost δ T₁ = totalWeight F := by
          unfold edgeCost T₁ totalWeight
          rw [List.map_map]
          exact congrArg List.sum (List.map_congr_left fun f hf =>
            (hes_w f ((kruskalEdges_subperm es).subset hf)).symm)
        rw [h1, ← hes_total]
        exact totalWeight_kruskalEdges_le es fun _ _ => Nat.zero_le _
      have hes_conn : ∀ a b : Fin V.length,
          Relation.EqvGen (fun x y => ∃ f ∈ es, x = f.u ∧ y = f.v) a b := by
        intro a b
        rw [← hindex a, ← hindex b]
        refine ((Relation.EqvGen.equivalence _).comap index).eqvGen_iff.mp <|
          (hT₀_Vconn V[a] (List.getElem_mem _) V[b] (List.getElem_mem _)).mono ?_
        exact fun x y hxy => .rel _ _ ⟨_, List.mem_map_of_mem hxy, rfl, rfl⟩
      have hF_conn : ∀ a b : Fin V.length,
          Relation.EqvGen (fun x y => ∃ f ∈ F, x = f.u ∧ y = f.v) a b := by
        intro a b
        rw [← rel_edgePartition_iff_eqvGen, edgePartition_kruskalEdges,
          rel_edgePartition_iff_eqvGen]
        exact hes_conn a b
      have hT₁_connV : Connects T₁ V := by
        intro x hx y hy
        obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hx
        obtain ⟨b, rfl⟩ := List.mem_iff_get.mp hy
        refine ((Relation.EqvGen.equivalence _).comap V.get).eqvGen_iff.mp <|
          (hF_conn a b).mono ?_
        rintro _ _ ⟨e, he, rfl, rfl⟩
        exact .rel _ _ (List.mem_map_of_mem
          (f := fun f : WeightedEdge V.length ℕ => (V[f.u], V[f.v])) he)
      have hT₁_connR : Connects T₁ (r₀ :: R') :=
        fun x hx y hy => hT₁_connV x (hR_in_V hx) y (hR_in_V hy)
      have hT₁_tree : IsTreeEdges T₁ := by
        by_cases hnil : T₁ = []
        · exact Or.inl hnil
        right
        have hV_T₁_perm : (vertices T₁).Perm V := by
          refine (List.perm_ext_iff_of_nodup (nodup_vertices T₁) (nodup_vertices T₀)).mpr
            fun x => ?_
          constructor
          · intro hx
            obtain ⟨e, he, hxe⟩ := mem_vertices.mp hx
            obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
            rcases hxe with rfl | rfl <;> exact List.getElem_mem _
          · intro hx
            obtain ⟨y, hy, hxy⟩ := hother x
            exact (mem_vertices_of_eqvGen_ne (hT₁_connV x hx y (hR_in_V hy)) hxy).1
        have hcomp : (edgePartition F).numComponents = 1 := by
          rw [numComponents_edgePartition_eq_one_iff_connected]
          exact ⟨fun a b => (rel_edgePartition_iff_reachable F a b).mp
            ((rel_edgePartition_iff_eqvGen F a b).mpr (hF_conn a b))⟩
        have hacyc := (isAcyclic_iff F).mp (kruskalEdges_isAcyclic es)
        refine ⟨fun a ha b hb => ?_, ?_⟩
        · exact hT₁_connV a (hV_T₁_perm.subset ha) b (hV_T₁_perm.subset hb)
        · rw [hV_T₁_perm.length_eq]
          simp only [T₁, List.length_map]
          omega
      exact ⟨pruneNonTerminalLeaves (r₀ :: R') T₁,
        isTreeEdges_pruneNonTerminalLeaves _ hT₁_tree,
        connects_pruneNonTerminalLeaves hT₁_connR,
        (edgeCost_pruneNonTerminalLeaves_le δ _ _).trans (hT₁_cost.trans hT₀_cost),
        fun v hv => mem_of_degree_pruneNonTerminalLeaves_eq_one _ _ hv⟩

/-- There exists an optimal pruned Steiner tree attaining `steinerOpt δ R` whose leaves all lie in
`R` and which satisfies the `2 (1 - 1/ℓ)` Kou–Markowsky–Berman leaf bound. -/
theorem exists_optimal_pruned_steinerTree {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (R : List α) :
    ∃ T : List (α × α), IsTreeEdges T ∧ Connects T R ∧ edgeCost δ T = steinerOpt δ R ∧
      (∀ v, Euler.degree T v = 1 → v ∈ R) ∧ leafCount T ≤ R.dedup.length ∧
      leafCount T * edgeCost δ (steinerMST δ R) ≤ 2 * (leafCount T - 1) * steinerOpt δ R := by
  obtain ⟨T₀, hT₀_conn, hT₀_opt⟩ := exists_connects_edgeCost_eq_steinerOpt δ R
  obtain ⟨T, htree, hconn, hle, hleaves⟩ := exists_pruned_tree_of_connects (δ := δ) hT₀_conn
  have heq : edgeCost δ T = steinerOpt δ R :=
    le_antisymm (hle.trans_eq hT₀_opt) (steinerOpt_le hconn)
  have hl_le : leafCount T ≤ R.dedup.length :=
    ((nodup_leaves T).subperm fun v hv =>
      List.mem_dedup.mpr (hleaves v (mem_leaves.mp hv))).length_le
  exact ⟨T, htree, hconn, heq, hleaves, hl_le,
    heq ▸ leafCount_mul_edgeCost_steinerMST_le_of_diag hdiag hsymm htri htree hconn⟩

/-- **The Kou–Markowsky–Berman `2 (1 - 1/ℓ)` leaf bound in edge-weighted graphs**: for any
shortest-walk oracle `P` and any tree edge list `T` of `G` connecting `R`,
`leafCount T · cost(kmbEdges w P R) ≤ 2 (leafCount T - 1) · cost_w(T)`. -/
theorem leafCount_mul_sum_kmbEdges_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℕ} {P : ∀ u v : V, G.Walk u v} (hP : IsShortestWalkOracle w G P)
    (R : List V) {T : List (V × V)} (hT_edges : ∀ e ∈ T, G.Adj e.1 e.2)
    (hT_tree : IsTreeEdges T) (hT_conn : Connects T R) :
    leafCount T * (kmbEdges w P R).sum w ≤
      2 * (leafCount T - 1) * (T.map fun e => w s(e.1, e.2)).sum := by
  set δ : V → V → ℕ := fun u v => walkWeight w (P u v)
  have hcost_le : edgeCost δ T ≤ (T.map fun e => w s(e.1, e.2)).sum :=
    List.sum_le_sum fun e he => hP.le_of_adj (hT_edges e he)
  calc leafCount T * (kmbEdges w P R).sum w
      ≤ leafCount T * edgeCost δ (steinerMST δ R) :=
        Nat.mul_le_mul_left _ (sum_expandEdges_le P _)
    _ ≤ 2 * (leafCount T - 1) * edgeCost δ T :=
        leafCount_mul_edgeCost_steinerMST_le_of_diag hP.walkWeight_self hP.symm hP.triangle
          hT_tree hT_conn
    _ ≤ 2 * (leafCount T - 1) * (T.map fun e => w s(e.1, e.2)).sum :=
        Nat.mul_le_mul_left _ hcost_le

end Cslib.Algorithms.Lean.SteinerTree
