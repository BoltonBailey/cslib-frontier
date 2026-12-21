/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SteinerTree.Graph
import CslibFrontier.Algorithms.Lean.Euler.Handshake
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

open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.TSP Cslib.Algorithms.Lean.Euler
open Cslib.ForMathlib.List (consecutivePairs_cons_cons)

/-! ### Open-walk shortcutting and block splitting (decidability-free helpers) -/

section Helpers

variable {α : Type*}

/-- The cost of an open walk along its consecutive pairs. -/
private def pathCost (δ : α → α → ℕ) (w : List α) : ℕ :=
  (w.consecutivePairs.map fun e => δ e.1 e.2).sum

private theorem pathCost_cons_le_of_sublist (δ : α → α → ℕ)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → ∀ a : α, pathCost δ (a :: l₁) ≤ pathCost δ (a :: l₂)
  | _, _, .slnil, _ => le_rfl
  | [], _, .cons _ _, _ => Nat.zero_le _
  | y :: _, _, .cons x h, a => by
    have h1 := pathCost_cons_le_of_sublist δ htri h x
    have ht := htri a x y
    simp only [pathCost, consecutivePairs_cons_cons, List.map_cons, List.sum_cons] at h1 ⊢
    omega
  | _, _, .cons_cons x h, a => by
    simpa only [pathCost, consecutivePairs_cons_cons, List.map_cons, List.sum_cons,
      Nat.add_le_add_iff_left] using pathCost_cons_le_of_sublist δ htri h x

/-- Under the triangle inequality, skipping vertices of an open walk does not increase its cost. -/
private theorem pathCost_le_of_sublist (δ : α → α → ℕ) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → pathCost δ l₁ ≤ pathCost δ l₂
  | _, _, .slnil => le_rfl
  | _, [_], .cons _ h => show pathCost δ _ ≤ pathCost δ [] from pathCost_le_of_sublist δ htri h
  | _, _ :: _ :: _, .cons _ h => by
    have ih := pathCost_le_of_sublist δ htri h
    simp only [pathCost, consecutivePairs_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | _, _, .cons_cons x h => pathCost_cons_le_of_sublist δ htri h x

/-- Repeating vertices in place along an open walk does not change its `pathCost` whenever either
each vertex appears once or its diagonal cost vanishes. -/
private theorem pathCost_replicate_cons {δ : α → α → ℕ} {x : α} {L : List α} :
    ∀ {k : ℕ}, 0 < k → (k = 1 ∨ δ x x = 0) →
      pathCost δ (List.replicate k x ++ L) = pathCost δ (x :: L)
  | 1, _, _ => rfl
  | k + 2, _, h => by
    have hd : δ x x = 0 := h.resolve_left (by omega)
    simp only [List.replicate_succ, List.cons_append, pathCost, consecutivePairs_cons_cons,
      List.map_cons, List.sum_cons, hd, zero_add]
    exact pathCost_replicate_cons (Nat.succ_pos k) (.inr hd)

private theorem pathCost_flatMap_replicate {δ : α → α → ℕ} (f : α → ℕ) :
    ∀ {p : List α}, (∀ x ∈ p, 0 < f x ∧ (f x = 1 ∨ δ x x = 0)) →
      pathCost δ (p.flatMap fun x => List.replicate (f x) x) = pathCost δ p
  | [], _ => rfl
  | [x], h => by
    simpa [List.flatMap_cons] using
      pathCost_replicate_cons (L := []) (h x List.mem_cons_self).1 (h x List.mem_cons_self).2
  | x :: y :: rest, h => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (h y (by simp)).1.ne'
    have ih := pathCost_flatMap_replicate f (p := y :: rest) fun z hz => h z (.tail _ hz)
    rw [List.flatMap_cons, pathCost_replicate_cons (h x (by simp)).1 (h x (by simp)).2]
    simp only [List.flatMap_cons, hm, List.replicate_succ, List.cons_append, pathCost,
      consecutivePairs_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Split a list into a `P`-false prefix followed by blocks each starting with a `P`-true element
and containing no other `P`-true element. -/
private theorem exists_split_blocks (P : α → Bool) :
    ∀ u : List α, ∃ (pre : List α) (segs : List (List α)),
      (∀ x ∈ pre, P x = false) ∧ pre ++ segs.flatten = u ∧
      segs.length = (u.filter P).length ∧
      ∀ s ∈ segs, ∃ l body, s = l :: body ∧ P l = true ∧ ∀ x ∈ body, P x = false
  | [] => ⟨[], [], by simp⟩
  | x :: u => by
    obtain ⟨pre, segs, hpre, hflat, hlen, hspec⟩ := exists_split_blocks P u
    cases hx : P x
    · exact ⟨x :: pre, segs, by simp_all, by simp [hflat], by simp [hx, hlen], hspec⟩
    · refine ⟨[], (x :: pre) :: segs, by simp, by simp [hflat], by simp [hx, hlen], fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨x, pre, rfl, hx, hpre⟩
      · exact hspec s hs'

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

theorem degree_pos_of_mem_vertices {T : List (α × α)} {v : α} (hv : v ∈ vertices T) :
    0 < Euler.degree T v := by
  obtain ⟨e, he, hve⟩ := mem_vertices.mp hv
  obtain ⟨A, B, rfl⟩ := List.append_of_mem he
  rw [degree_append, degree_cons]
  rcases hve with rfl | rfl <;> simp [ends]

theorem degree_eq_zero_of_not_mem_vertices {T : List (α × α)} {v : α} (hv : v ∉ vertices T) :
    Euler.degree T v = 0 :=
  List.sum_eq_zero fun _ hn => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
    simp [ends, show v ≠ e.1 from fun h => hv (mem_vertices.mpr ⟨e, he, Or.inl h⟩),
      show v ≠ e.2 from fun h => hv (mem_vertices.mpr ⟨e, he, Or.inr h⟩)]

theorem mem_leaves {T : List (α × α)} {v : α} :
    v ∈ leaves T ↔ Euler.degree T v = 1 := by
  simp only [leaves, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro hdeg
  by_contra hv
  have := degree_eq_zero_of_not_mem_vertices hv
  omega

/-- Vertices joined by `T` are either equal or both endpoints of `T`. -/
private theorem eqvGen_eq_or_mem_vertices {T : List (α × α)} {u v : α}
    (h : Relation.EqvGen (fun x y => (x, y) ∈ T) u v) :
    u = v ∨ (u ∈ vertices T ∧ v ∈ vertices T) :=
  h.rec
    (fun _ _ hxy => .inr ⟨mem_vertices.mpr ⟨_, hxy, .inl rfl⟩, mem_vertices.mpr ⟨_, hxy, .inr rfl⟩⟩)
    (fun _ => .inl rfl) (fun _ _ _ ih => ih.imp Eq.symm And.symm)
    (fun _ _ _ _ _ ih1 ih2 => match ih1, ih2 with
      | .inl rfl, h | h, .inl rfl => h
      | .inr h1, .inr h2 => .inr ⟨h1.1, h2.2⟩)

/-! ### Leaf count of a tree -/

/-- Every nonempty finite tree has at least two leaves. -/
theorem two_le_leafCount_of_isTreeEdges {T : List (α × α)} (hT : IsTreeEdges T) (hne : T ≠ []) :
    2 ≤ leafCount T := by
  have hsum := sum_map_degree (nodup_vertices T) fun e he =>
    ⟨mem_vertices.mpr ⟨e, he, .inl rfl⟩, mem_vertices.mpr ⟨e, he, .inr rfl⟩⟩
  have hle : 2 * (vertices T).length ≤ ((vertices T).map (Euler.degree T)).sum + leafCount T := by
    simpa [List.sum_map_add, List.sum_map_ite, leaves, leafCount, Nat.mul_comm] using
      List.sum_le_sum (l := vertices T) (f := fun _ => 2)
        (g := fun v => Euler.degree T v + if Euler.degree T v = 1 then 1 else 0) fun v hv => by
          have := degree_pos_of_mem_vertices hv
          split_ifs <;> omega
  have := (hT.resolve_left hne).2
  omega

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

/-- Erasing the unique incident edge of a degree-1 vertex `v` removes `v` from
`vertices (T.erase e)` and splits every edge of `T` into either the erased edge `{v, other v e}` or
an edge of `T.erase e` avoiding `v`. -/
private theorem erase_of_degree_eq_one {T : List (α × α)} {e : α × α} {v : α}
    (he : e ∈ T) (ht : touches v e = true) (hdeg : Euler.degree T v = 1) :
    v ∉ vertices (T.erase e) ∧
      ∀ {a b : α}, (a, b) ∈ T →
        (a = v ∧ b = other v e ∨ a = other v e ∧ b = v) ∨ a ≠ v ∧ b ≠ v ∧ (a, b) ∈ T.erase e := by
  have hdeg' : Euler.degree (e :: T.erase e) v = 1 :=
    (degree_eq_of_perm ((List.perm_cons_erase he).map undirected) v).symm.trans hdeg
  rw [degree_cons, ends_of_touches ht] at hdeg'
  simp only [↓reduceIte] at hdeg'
  have hv_not : v ∉ vertices (T.erase e) := fun hv => by
    have := degree_pos_of_mem_vertices hv
    split_ifs at hdeg' <;> omega
  refine ⟨hv_not, fun {a b} h => (eq_or_ne (a, b) e).imp (fun hpe => by
    subst hpe
    by_cases h : v = a <;> simp_all [touches, other]) fun hpe => ?_⟩
  have hm := (List.mem_erase_of_ne hpe).mpr h
  exact ⟨fun h0 => hv_not (mem_vertices.mpr ⟨_, hm, .inl h0.symm⟩),
    fun h0 => hv_not (mem_vertices.mpr ⟨_, hm, .inr h0.symm⟩), hm⟩

/-- Collapsing a degree-1 vertex `v` onto its unique neighbor `other v e` maps every `T`-path into
a `(T.erase e)`-path. -/
private theorem eqvGen_collapse_of_degree_eq_one {T : List (α × α)} {e : α × α} {v : α}
    (he : e ∈ T) (ht : touches v e = true) (hdeg : Euler.degree T v = 1) {a b : α}
    (h : Relation.EqvGen (fun x y => (x, y) ∈ T) a b) :
    Relation.EqvGen (fun x y => (x, y) ∈ T.erase e)
      (if a = v then other v e else a) (if b = v then other v e else b) := by
  obtain ⟨-, hedge⟩ := erase_of_degree_eq_one he ht hdeg
  refine ((Relation.EqvGen.equivalence _).comap
    (fun x => if x = v then other v e else x)).eqvGen_iff.mp <| h.mono fun x y hmem => ?_
  dsimp only [Function.onFun]
  rcases hedge hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hx, hy, hm⟩
  · simp [Relation.EqvGen.refl]
  · simp [Relation.EqvGen.refl]
  · simpa [hx, hy] using Relation.EqvGen.rel _ _ hm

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
  obtain ⟨hconn, hlen⟩ := hT.resolve_left (List.ne_nil_of_mem he)
  obtain ⟨hv_not, hedge⟩ := erase_of_degree_eq_one he ht hdeg
  have hv_mem : v ∈ vertices T := (List.mem_filter.mp (mem_leaves.mpr hdeg)).1
  have hsub : ∀ x ∈ vertices (T.erase e), x ∈ vertices T := fun x hx =>
    let ⟨g, hg, hgx⟩ := mem_vertices.mp hx
    mem_vertices.mpr ⟨g, List.mem_of_mem_erase hg, hgx⟩
  have hother_mem : other v e ∈ vertices (T.erase e) := by
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil (T.erase e) hnil
    have hg1 : g.1 ∈ vertices (T.erase e) := mem_vertices.mpr ⟨g, hg, .inl rfl⟩
    exact (eqvGen_eq_or_mem_vertices (show Relation.EqvGen _ g.1 (other v e) by
      simpa [show g.1 ≠ v from fun h => hv_not (h ▸ hg1)] using
        eqvGen_collapse_of_degree_eq_one he ht hdeg (hconn g.1 (hsub _ hg1) v hv_mem))).elim
      (· ▸ hg1) (·.2)
  have hV_perm : (vertices T).Perm (v :: vertices (T.erase e)) :=
    (List.perm_ext_iff_of_nodup (nodup_vertices T)
      (List.nodup_cons.mpr ⟨hv_not, nodup_vertices (T.erase e)⟩)).mpr fun x =>
      ⟨fun hx => (eq_or_ne x v).elim (· ▸ List.mem_cons_self) fun hxv =>
        List.mem_cons_of_mem _ <| by
          obtain ⟨⟨a, b⟩, hg, hgx⟩ := mem_vertices.mp hx
          rcases hedge hg with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨_, _, hm⟩
          · exact (hgx.resolve_left (h1 ▸ hxv) |>.trans h2) ▸ hother_mem
          · exact (hgx.resolve_right (h2 ▸ hxv) |>.trans h1) ▸ hother_mem
          · exact mem_vertices.mpr ⟨(a, b), hm, hgx⟩,
       fun hx => (List.mem_cons.mp hx).elim (· ▸ hv_mem) (hsub x)⟩
  refine ⟨fun a ha b hb => eqvGen_erase_of_degree_eq_one he ht hdeg
      (fun h => hv_not (h ▸ ha)) (fun h => hv_not (h ▸ hb))
      (hconn a (hsub a ha) b (hsub b hb)), ?_⟩
  have := hV_perm.length_eq
  have := List.length_pos_of_mem he
  simp only [List.length_erase_of_mem he, List.length_cons] at *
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
    have he := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [isPrunableEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ih fun a ha b hb => ?_
    rcases hp with ⟨hn, hd⟩ | ⟨hn, hd⟩ <;>
      exact eqvGen_erase_of_degree_eq_one he (by simp [touches]) hd
        (fun h => hn (h ▸ ha)) (fun h => hn (h ▸ hb)) (hT a ha b hb)

/-- Non-terminal leaf pruning preserves terminal connectivity. -/
theorem connects_pruneNonTerminalLeaves {R : List α} {T : List (α × α)} (hT : Connects T R) :
    Connects (pruneNonTerminalLeaves R T) R :=
  connects_pruneLoop T.length R hT

private theorem isTreeEdges_pruneLoop (k : ℕ) (R : List α) {T : List (α × α)}
    (hT : IsTreeEdges T) : IsTreeEdges (pruneLoop k R T) := by
  fun_induction pruneLoop k R T with
  | case1 | case2 => exact hT
  | case3 k R T e hfind ih =>
    have he := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [isPrunableEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨_, hd⟩ | ⟨_, hd⟩ <;>
      exact ih (isTreeEdges_erase_of_degree_eq_one hT he (by simp [touches]) hd)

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
    obtain ⟨e, he, hve⟩ := mem_vertices.mp (List.mem_filter.mp (mem_leaves.mpr hdeg)).1
    have hnone := List.find?_eq_none.mp hfind e he
    by_contra hnv
    rcases hve with rfl | rfl <;> simp [isPrunableEdge, hnv, hdeg] at hnone
  | case3 k R T e hfind ih =>
    exact ih (by rw [List.length_erase_of_mem (List.mem_of_find?_eq_some hfind)]; omega) hdeg

/-- After KMB pruning, every remaining degree-1 vertex is a terminal in `R`. -/
theorem mem_of_degree_pruneNonTerminalLeaves_eq_one (R : List α) (T : List (α × α)) {v : α}
    (hdeg : Euler.degree (pruneNonTerminalLeaves R T) v = 1) : v ∈ R :=
  mem_of_degree_pruneLoop_eq_one T.length R le_rfl hdeg

/-- After KMB pruning, the number of leaves is at most the number of distinct terminals. -/
theorem leafCount_pruneNonTerminalLeaves_le (R : List α) (T : List (α × α)) :
    leafCount (pruneNonTerminalLeaves R T) ≤ R.dedup.length :=
  ((nodup_leaves _).subperm fun _ hv =>
    List.mem_dedup.mpr <|
      mem_of_degree_pruneNonTerminalLeaves_eq_one R T (mem_leaves.mp hv)).length_le

/-! ### The leaf-segment coverage lemma -/

/-- Any walk in a tree `T` (allowing repeated consecutive vertices) that visits every leaf of `T`
must visit every vertex of `T`. -/
private theorem mem_walk_of_forall_leaves_mem {T : List (α × α)} (hT : IsTreeEdges T) (hne : T ≠ [])
    {w : List α} (hw_edges : ∀ e ∈ w.consecutivePairs, e.1 = e.2 ∨ e ∈ T ∨ (e.2, e.1) ∈ T)
    (hw_leaves : ∀ l ∈ leaves T, l ∈ w) {z : α} (hz : z ∈ vertices T) : z ∈ w := by
  have hℓ : 2 ≤ (leaves T).length := two_le_leafCount_of_isTreeEdges hT hne
  set l := (leaves T)[0]
  set l' := (leaves T)[1]
  have hl : l ∈ leaves T := List.getElem_mem _
  have hll' : l ≠ l' := fun h => nomatch (nodup_leaves T).getElem_inj_iff.mp h
  obtain ⟨e, he, hle⟩ := mem_vertices.mp (List.mem_filter.mp hl).1
  have ht : touches l e = true := by rcases hle with h | h <;> simp [touches, h]
  have hdeg : Euler.degree T l = 1 := mem_leaves.mp hl
  obtain ⟨hl_not, hedge⟩ := erase_of_degree_eq_one he ht hdeg
  rcases eq_or_ne z l with rfl | hzl
  · exact hw_leaves l hl
  rcases eq_or_ne z (other l e) with rfl | hzu
  · by_contra hu
    obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (hw_leaves l hl))
    have hnot {a b : α} (h : (a, b) ∈ T) (ha : a ≠ other l e) (hb : b ≠ other l e) :
        a = l ↔ b = l :=
      (hedge h).elim (fun h' => h'.elim (fun ⟨_, h2⟩ => absurd h2 hb) (fun ⟨h1, _⟩ => absurd h1 ha))
        fun ⟨h1, h2, _⟩ => by simp [h1, h2]
    have hp : ∀ p ∈ (a :: r).consecutivePairs,
        Relation.EqvGen (fun x y => x = l ↔ y = l) p.1 p.2 := fun p hp => .rel _ _ <|
      have hp1 : p.1 ≠ other l e := fun h0 => hu (h0 ▸ List.fst_mem_of_mem_consecutivePairs hp)
      have hp2 : p.2 ≠ other l e := fun h0 => hu (h0 ▸ List.snd_mem_of_mem_consecutivePairs hp)
      (hw_edges p hp).elim (· ▸ .rfl) fun h =>
        h.elim (hnot · hp1 hp2) (fun h' => (hnot h' hp2 hp1).symm)
    exact hll' <| (((Relation.EqvGen.trans _ _ _
      (.symm _ _ (eqvGen_of_mem_cons hp l (hw_leaves l hl)))
      (eqvGen_of_mem_cons hp l' (hw_leaves l' (List.getElem_mem _)))).rec
      (motive := fun x y _ => x = l ↔ y = l) (fun _ _ h => h) (fun _ => .rfl)
      (fun _ _ _ => .symm) (fun _ _ _ _ _ => .trans)).mp rfl).symm
  have hz_er : z ∈ vertices (T.erase e) := by
    obtain ⟨⟨a, b⟩, hg, hgz⟩ := mem_vertices.mp hz
    rcases hedge hg with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨_, _, hm⟩
    · exact (hgz.elim (fun h => hzl (h.trans h1)) (fun h => hzu (h.trans h2))).elim
    · exact (hgz.elim (fun h => hzu (h.trans h1)) (fun h => hzl (h.trans h2))).elim
    · exact mem_vertices.mpr ⟨(a, b), hm, hgz⟩
  let f (x : α) : α := if x = l then other l e else x
  have hmap {a b : α} (h : (a, b) ∈ T) : f a = f b ∨ (f a, f b) ∈ T.erase e :=
    (hedge h).elim
      (fun h' => .inl <| h'.elim (fun ⟨h1, h2⟩ => by simp [f, h1, h2])
        fun ⟨h1, h2⟩ => by simp [f, h1, h2])
      fun ⟨h1, h2, hm⟩ => .inr (by simpa [f, h1, h2] using hm)
  have hwf : ∀ q ∈ (w.map f).consecutivePairs,
      q.1 = q.2 ∨ q ∈ T.erase e ∨ (q.2, q.1) ∈ T.erase e := by
    simp only [List.consecutivePairs_map, List.mem_map, forall_exists_index, and_imp]
    rintro _ p hp rfl
    exact (hw_edges p hp).elim (fun h => .inl (congrArg f h))
      fun h => h.elim (fun h' => (hmap h').imp_right .inl) (fun h' => (hmap h').imp Eq.symm .inr)
  have hlf : ∀ v ∈ leaves (T.erase e), v ∈ w.map f := fun v hv => by
    have hvl : v ≠ l := fun h0 => hl_not (h0 ▸ (List.mem_filter.mp hv).1)
    rcases eq_or_ne v (other l e) with rfl | hvu
    · exact List.mem_map.mpr ⟨l, hw_leaves l hl, by simp [f]⟩
    · have hdv : Euler.degree T v = 1 := by
        rw [degree_eq_of_perm ((List.perm_cons_erase he).map undirected), degree_cons,
          ends_of_touches ht, mem_leaves.mp hv]
        simp [hvl, hvu]
      exact List.mem_map.mpr ⟨v, hw_leaves v (mem_leaves.mpr hdv), by simp [f, hvl]⟩
  obtain ⟨y, hyw, hfy⟩ := List.mem_map.mp (mem_walk_of_forall_leaves_mem
    (isTreeEdges_erase_of_degree_eq_one hT he ht hdeg)
    (fun h => by simp [h, vertices] at hz_er) hwf hlf hz_er)
  by_cases hyl : y = l <;> simp_all [f]
termination_by T.length
decreasing_by
  have := List.length_pos_of_mem he
  simp only [List.length_erase_of_mem he]
  omega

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
  obtain ⟨hconn, _⟩ := hT.resolve_left hne
  set H := T ++ T.map Prod.swap with hH
  have hwE : IsEulerCircuit H l₀ (eulerCircuit H l₀) := isEulerCircuit_double fun e he =>
    hconn e.1 (mem_vertices.mpr ⟨e, he, .inl rfl⟩) l₀ (List.mem_filter.mp hl₀_mem).1
  have hwCost : pathCost δ (eulerCircuit H l₀) = 2 * edgeCost δ T := by
    rw [pathCost, sum_map_consecutivePairs_eq hsymm hwE, sum_map_double hsymm, smul_eq_mul]; rfl
  obtain ⟨W, hW⟩ := List.getLast?_eq_some_iff.mp hwE.getLast
  obtain ⟨a, U, rfl⟩ := List.exists_cons_of_ne_nil (show W ≠ [] from fun h => hne
    (List.append_eq_nil_iff.mp <| List.map_eq_nil_iff.mp <|
      (by simpa [hW, h] using hwE.perm : [].Perm (H.map undirected)).symm.eq_nil).1)
  have ha : a = l₀ := by simpa [hW] using hwE.head
  subst a
  have hcount_leaf : ∀ l ∈ leaves T, (l₀ :: U).count l = 1 := fun l hl => by
    have hdegW := degree_consecutivePairs_cons l₀ (U ++ [l₀]) l
    have hpermW : Euler.degree (l₀ :: (U ++ [l₀])).consecutivePairs l = 2 := by
      rw [← List.cons_append, ← hW, degree_eq_of_perm hwE.perm, hH, degree_double, mem_leaves.mp hl]
    rw [hpermW, show (l₀ :: (U ++ [l₀])).getLast (List.cons_ne_nil _ _) = l₀ by simp,
      ← List.cons_append, List.count_append, List.count_singleton] at hdegW
    grind
  let P (x : α) : Bool := decide (x ∈ leaves T)
  obtain ⟨pre, segs, hpre, hsegs_flat, hsegs_len, hsegs_spec⟩ := exists_split_blocks P (l₀ :: U)
  rcases pre with _ | ⟨x, _⟩
  swap
  · exact absurd (hpre x List.mem_cons_self) (by simp [P, (List.cons.inj hsegs_flat).1, hl₀_mem])
  rw [List.nil_append] at hsegs_flat
  have hfilt_perm : ((l₀ :: U).filter P).Perm (leaves T) := List.perm_iff_count.mpr fun x => by
    by_cases hx : x ∈ leaves T
    · simp [P, hx, List.count_filter, hcount_leaf x hx,
        List.count_eq_one_of_mem (nodup_leaves T) hx]
    · rw [List.count_eq_zero.mpr (by simp [P, hx]), List.count_eq_zero.mpr hx]
  have hcosts_len : (segCosts δ l₀ segs).length = leafCount T :=
    (length_segCosts δ l₀ segs).trans (hsegs_len.trans hfilt_perm.length_eq)
  obtain ⟨m, hm_opt⟩ := Option.isSome_iff_exists.mp
    (List.isSome_max?_of_ne_nil (l := segCosts δ l₀ segs) (List.ne_nil_of_length_pos (by omega)))
  obtain ⟨hm_mem, hm_max⟩ := List.max?_eq_some_iff.mp hm_opt
  have hCm : 2 * edgeCost δ T ≤ leafCount T * m := by
    simpa [sum_segCosts, hsegs_flat, ← hW, hwCost, hcosts_len, smul_eq_mul] using
      List.sum_le_length_nsmul _ m hm_max
  obtain ⟨A, s, B, hsplit, rfl⟩ := exists_split_of_mem_segCosts hm_mem
  obtain ⟨l_i, body, rfl, -, hbody⟩ := hsegs_spec s (by simp [hsplit])
  have hx₀ : A.flatten.headD l_i = l₀ := by
    have h := congrArg List.head? hsegs_flat
    cases hA : A.flatten <;> simp_all
  let w : List α := B.flatten ++ A.flatten ++ [l_i]
  have hperm : (eulerCircuit H l₀).consecutivePairs.Perm
      (w.consecutivePairs ++ (l_i :: body ++ [B.flatten.headD l₀]).consecutivePairs) := by
    simpa only [w, hW, ← hsegs_flat, hsplit, hx₀, List.flatten_append, List.flatten_cons,
      List.append_assoc, List.cons_append] using
      consecutivePairs_perm_deleteBlock A.flatten body B.flatten l_i
  have hcost_w : pathCost δ w + pathCost δ (l_i :: body ++ [B.flatten.headD l₀]) =
      2 * edgeCost δ T := by
    simpa only [pathCost, List.map_append, List.sum_append] using
      (hperm.map _).sum_eq.symm.trans hwCost
  have hw_edges : ∀ e ∈ w.consecutivePairs, e.1 = e.2 ∨ e ∈ T ∨ (e.2, e.1) ∈ T :=
    fun ⟨e1, e2⟩ he => by
    have hmem := hwE.perm.subset
      (List.mem_map_of_mem (hperm.symm.subset (List.mem_append_left _ he)))
    simp only [hH, List.map_append, map_undirected_map_swap, List.mem_append, or_self,
      List.mem_map] at hmem
    obtain ⟨⟨f1, f2⟩, hf, hfe⟩ := hmem
    rcases Sym2.eq_iff.mp hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hf]
  have hw_leaves : ∀ l ∈ leaves T, l ∈ w := fun l hl => by
    have hl_U : l ∈ l₀ :: U := List.count_pos_iff.mp (by rw [hcount_leaf l hl]; omega)
    have hnb : l ∉ body := fun h => absurd (hbody l h) (by simp [P, hl])
    simp only [w, ← hsegs_flat, hsplit, List.flatten_append, List.flatten_cons, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hl_U ⊢
    tauto
  refine ⟨w, fun v hv => mem_walk_of_forall_leaves_mem hT hne hw_edges hw_leaves hv, ?_⟩
  nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ leafCount T)]

/-- Unified leaf bound for `steinerMST`: works both when `R.Nodup` (every terminal has a unique
index) and when `∀ x, δ x x = 0` (duplicate indices add zero-cost self-steps). -/
private theorem leafCount_mul_edgeCost_steinerMST_le_aux {δ : α → α → ℕ}
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {R : List α}
    (hdup : ∀ x ∈ R,
      ((List.finRange R.length).filter fun i => decide (R[i] = x)).length = 1 ∨ δ x x = 0)
    {T : List (α × α)} (hT_tree : IsTreeEdges T) (hT_conn : Connects T R) :
    leafCount T * edgeCost δ (steinerMST δ R) ≤ 2 * (leafCount T - 1) * edgeCost δ T := by
  rw [edgeCost_steinerMST]
  by_cases hne : ∃ a ∈ R, ∃ b ∈ R, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hne
    have hR_V : ∀ r ∈ R, r ∈ vertices T := fun r hr =>
      if h : r = a then ((eqvGen_eq_or_mem_vertices (hT_conn r hr b hb)).resolve_left (h ▸ hab)).1
      else ((eqvGen_eq_or_mem_vertices (hT_conn r hr a ha)).resolve_left h).1
    obtain ⟨w, hw_V, hw_cost⟩ := exists_openWalk_of_isTreeEdges hsymm hT_tree
      fun h => absurd (hR_V a ha) (by simp [h, vertices])
    set p := w.dedup.filter fun x => decide (x ∈ R)
    let idx (x : α) := (List.finRange R.length).filter fun i => decide (R[i] = x)
    set q := p.flatMap idx
    have hq_nd : q.Nodup := List.nodup_flatMap.mpr
      ⟨fun _ _ => (List.nodup_finRange _).filter _,
        ((List.nodup_dedup w).filter _).imp fun hxy i hx hy =>
          hxy ((of_decide_eq_true (List.mem_filter.mp hx).2).symm.trans
            (of_decide_eq_true (List.mem_filter.mp hy).2))⟩
    have hq_cov : ∀ i : Fin R.length, i ∈ q := fun i => List.mem_flatMap.mpr
      ⟨R[i], List.mem_filter.mpr ⟨List.mem_dedup.mpr (hw_V _ (hR_V _ (List.getElem_mem _))),
        decide_eq_true (List.getElem_mem _)⟩, by simp [idx]⟩
    have hmst : totalWeight (kruskalEdges (completeEdges (terminalCost δ R))) ≤ pathCost δ w :=
      calc _ ≤ (q.consecutivePairs.map fun e => terminalCost δ R e.1 e.2).sum :=
              totalWeight_kruskalEdges_le_sum_consecutivePairs (terminalCost δ R) hq_nd hq_cov
        _ = pathCost δ (q.map fun i => R[i]) := by
              rw [pathCost, List.consecutivePairs_map, List.map_map]; rfl
        _ = pathCost δ p := by
              rw [show q.map (fun i => R[i]) = p.flatMap fun x => List.replicate (idx x).length x
                from List.map_flatMap.trans (List.flatMap_congr fun x _ =>
                  List.map_eq_replicate_iff.mpr fun _ hj =>
                    of_decide_eq_true (List.mem_filter.mp hj).2)]
              refine pathCost_flatMap_replicate (fun x => (idx x).length) fun x hx => ?_
              obtain ⟨i, hi, rfl⟩ :=
                List.getElem_of_mem (of_decide_eq_true (List.mem_filter.mp hx).2)
              exact ⟨List.length_pos_of_mem (by simp [idx] : (⟨i, hi⟩ : Fin R.length) ∈ _),
                hdup _ (List.getElem_mem hi)⟩
        _ ≤ pathCost δ w :=
              pathCost_le_of_sublist δ htri (List.filter_sublist.trans (List.dedup_sublist w))
    exact (Nat.mul_le_mul_left (leafCount T) hmst).trans hw_cost
  · push Not at hne
    suffices totalWeight (kruskalEdges (completeEdges (terminalCost δ R))) = 0 by simp [this]
    refine List.sum_eq_zero (List.forall_mem_map.mpr fun e he => ?_)
    have heq : R[e.u] = R[e.v] := hne _ (List.getElem_mem _) _ (List.getElem_mem _)
    have hfilt : (List.finRange R.length).filter (fun i => decide (R[i] = R[e.u])) =
        List.finRange R.length :=
      List.filter_eq_self.mpr fun _ _ =>
        decide_eq_true (hne _ (List.getElem_mem _) _ (List.getElem_mem _))
    have := Fin.val_ne_of_ne ((kruskalEdges_isAcyclic _).ne_of_mem he)
    rw [mem_completeEdges.mp ((kruskalEdges_subperm _).subset he), terminalCost, ← heq]
    exact (hdup R[e.u] (List.getElem_mem _)).resolve_left
      (by rw [hfilt, List.length_finRange]; omega)

/-- **The Kou–Markowsky–Berman `2 (1 - 1/ℓ)` leaf bound for metric Steiner tree**
([KouMarkowskyBerman1981]): for symmetric `δ` with the triangle inequality, duplicate-free
terminals `R`, and any tree `T` connecting `R`,
`leafCount T · cost(steinerMST δ R) ≤ 2 (leafCount T - 1) · cost(T)`. -/
theorem leafCount_mul_edgeCost_steinerMST_le {δ : α → α → ℕ} (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {R : List α} (hR : R.Nodup)
    {T : List (α × α)} (hT_tree : IsTreeEdges T) (hT_conn : Connects T R) :
    leafCount T * edgeCost δ (steinerMST δ R) ≤ 2 * (leafCount T - 1) * edgeCost δ T :=
  leafCount_mul_edgeCost_steinerMST_le_aux hsymm htri (fun x hx => .inl <| by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (List.nodup_singleton (⟨i, hi⟩ : Fin R.length))).mpr
      fun j => by simp [Fin.ext_iff, hR.getElem_inj_iff]).length_eq) hT_tree hT_conn

/-- **The Kou–Markowsky–Berman `2 (1 - 1/ℓ)` leaf bound with zero diagonal**: when
`∀ x, δ x x = 0`, the leaf bound holds for arbitrary terminal lists `R` without assuming
`R.Nodup`. -/
theorem leafCount_mul_edgeCost_steinerMST_le_of_diag {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {R : List α}
    {T : List (α × α)} (hT_tree : IsTreeEdges T) (hT_conn : Connects T R) :
    leafCount T * edgeCost δ (steinerMST δ R) ≤ 2 * (leafCount T - 1) * edgeCost δ T :=
  leafCount_mul_edgeCost_steinerMST_le_aux hsymm htri (fun x _ => .inr (hdiag x)) hT_tree hT_conn

/-- If `T` connects the terminals `R`, there exists a tree connecting `R` of cost at most
`edgeCost δ T` with every leaf in `R`. -/
theorem exists_pruned_tree_of_connects {δ : α → α → ℕ} {R : List α} {T : List (α × α)}
    (hT : Connects T R) :
    ∃ T' : List (α × α), IsTreeEdges T' ∧ Connects T' R ∧
      edgeCost δ T' ≤ edgeCost δ T ∧ ∀ v, Euler.degree T' v = 1 → v ∈ R := by
  by_cases hne : ∃ a ∈ R, ∃ b ∈ R, a ≠ b
  swap
  · push Not at hne
    exact ⟨[], .inl rfl, fun a ha b hb => hne a ha b hb ▸ .refl _, Nat.zero_le _, by simp⟩
  obtain ⟨r₀, hr₀, r₁, hr₁, hrne⟩ := hne
  have hr₀_V : r₀ ∈ vertices T :=
    ((eqvGen_eq_or_mem_vertices (hT r₀ hr₀ r₁ hr₁)).resolve_left hrne).1
  have hgrow : ∀ (n : ℕ) (S : List α) (F : List (α × α)),
      (vertices T).length - S.length = n → S.Nodup → (∀ v ∈ S, v ∈ vertices T) → r₀ ∈ S →
      F.Nodup → (∀ e ∈ F, e ∈ T ∧ e.1 ∈ S ∧ e.2 ∈ S) → Connects F S → F.length + 1 = S.length →
      ∃ S' F', S'.Nodup ∧ (∀ a ∈ R, a ∈ S') ∧ F'.Nodup ∧
        (∀ e ∈ F', e ∈ T ∧ e.1 ∈ S' ∧ e.2 ∈ S') ∧ Connects F' S' ∧ F'.length + 1 = S'.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S F rfl hSnd hSsub hr₀S hFnd hFsub hFconn hFlen
      by_cases hcross : ∃ e ∈ T, ∃ u ∈ S, ∃ v ∉ S, e = (u, v) ∨ e = (v, u)
      · obtain ⟨e, heT, u, huS, v, hvS, heuv⟩ := hcross
        have hvV : v ∈ vertices T := by
          rcases heuv with rfl | rfl <;> exact mem_vertices.mpr ⟨_, heT, by simp⟩
        have hSnd' : (v :: S).Nodup := List.nodup_cons.mpr ⟨hvS, hSnd⟩
        have hSsub' : ∀ x ∈ v :: S, x ∈ vertices T := fun x hx =>
          (List.mem_cons.mp hx).elim (· ▸ hvV) (hSsub x)
        have hSlen := (hSnd'.subperm hSsub').length_le
        refine ih _ (by simp only [List.length_cons] at hSlen ⊢; omega) (v :: S) (e :: F) rfl
          hSnd' hSsub' (.tail _ hr₀S)
          (List.nodup_cons.mpr
            ⟨fun h => hvS (by rcases heuv with rfl | rfl <;> simp [hFsub _ h]), hFnd⟩)
          (fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · rcases heuv with rfl | rfl <;> simp [heT, huS]
            · exact ⟨(hFsub g hg').1, .tail _ (hFsub g hg').2.1, .tail _ (hFsub g hg').2.2⟩)
          (connects_of_forall_eqvGen (c := u) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxS
            · rcases heuv with rfl | rfl
              · exact .symm _ _ (.rel _ _ List.mem_cons_self)
              · exact .rel _ _ List.mem_cons_self
            · exact (hFconn x hxS u huS).mono fun _ _ => .tail _)
          (by simp [hFlen])
      · push Not at hcross
        have hinv {x y} (h : Relation.EqvGen (fun a b => (a, b) ∈ T) x y) : x ∈ S ↔ y ∈ S :=
          h.rec (fun a b hab => ⟨fun ha => by_contra fun hb => (hcross _ hab a ha b hb).1 rfl,
            fun hb => by_contra fun ha => (hcross _ hab b hb a ha).2 rfl⟩)
            (fun _ => .rfl) (fun _ _ _ => .symm) (fun _ _ _ _ _ => .trans)
        exact ⟨S, F, hSnd, fun a ha => (hinv (hT a ha r₀ hr₀)).mpr hr₀S, hFnd, hFsub, hFconn, hFlen⟩
  obtain ⟨S, T₁, hSnd, hRS, hT₁_nd, hT₁_sub, hT₁_conn, hT₁_len⟩ :=
    hgrow ((vertices T).length - 1) [r₀] [] rfl (List.nodup_singleton _) (by simp [hr₀_V])
      List.mem_cons_self List.nodup_nil (by simp)
      (fun a ha b hb => by simp_all [Relation.EqvGen.refl]) rfl
  obtain ⟨L, hLp, hLs⟩ := hT₁_nd.subperm fun e he => (hT₁_sub e he).1
  have hV₁_perm : (vertices T₁).Perm S :=
    (List.perm_ext_iff_of_nodup (nodup_vertices T₁) hSnd).mpr fun v =>
      ⟨fun hv => let ⟨e, he, hve⟩ := mem_vertices.mp hv
          hve.elim (· ▸ (hT₁_sub e he).2.1) (· ▸ (hT₁_sub e he).2.2),
       fun hv => if h : v = r₀ then
          ((eqvGen_eq_or_mem_vertices (hT₁_conn v hv r₁ (hRS r₁ hr₁))).resolve_left (h ▸ hrne)).1
        else ((eqvGen_eq_or_mem_vertices (hT₁_conn v hv r₀ (hRS r₀ hr₀))).resolve_left h).1⟩
  exact ⟨pruneNonTerminalLeaves R T₁,
    isTreeEdges_pruneNonTerminalLeaves R <| .inr
      ⟨fun a ha b hb => hT₁_conn a (hV₁_perm.subset ha) b (hV₁_perm.subset hb),
        hT₁_len.trans hV₁_perm.length_eq.symm⟩,
    connects_pruneNonTerminalLeaves fun a ha b hb => hT₁_conn a (hRS a ha) b (hRS b hb),
    (edgeCost_pruneNonTerminalLeaves_le δ R T₁).trans <| (hLp.symm.map _).sum_eq.trans_le <|
      List.Sublist.sum_le_sum (hLs.map _) fun _ _ => Nat.zero_le _,
    fun _ => mem_of_degree_pruneNonTerminalLeaves_eq_one R T₁⟩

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
  exact ⟨T, htree, hconn, heq, hleaves,
    ((nodup_leaves T).subperm fun v hv =>
      List.mem_dedup.mpr (hleaves v (mem_leaves.mp hv))).length_le,
    heq ▸ leafCount_mul_edgeCost_steinerMST_le_of_diag hdiag hsymm htri htree hconn⟩

/-- **The Kou–Markowsky–Berman `2 (1 - 1/ℓ)` leaf bound in edge-weighted graphs**: for any
shortest-walk oracle `P` and any tree edge list `T` of `G` connecting `R`,
`leafCount T · cost(kmbEdges w P R) ≤ 2 (leafCount T - 1) · cost_w(T)`. -/
theorem leafCount_mul_sum_kmbEdges_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℕ} {P : ∀ u v : V, G.Walk u v} (hP : IsShortestWalkOracle w G P)
    (R : List V) {T : List (V × V)} (hT_edges : ∀ e ∈ T, G.Adj e.1 e.2)
    (hT_tree : IsTreeEdges T) (hT_conn : Connects T R) :
    leafCount T * (kmbEdges w P R).sum w ≤
      2 * (leafCount T - 1) * (T.map fun e => w s(e.1, e.2)).sum :=
  calc _ ≤ leafCount T * edgeCost (fun u v => walkWeight w (P u v)) (steinerMST _ R) :=
        Nat.mul_le_mul_left _ (sum_expandEdges_le P _)
    _ ≤ 2 * (leafCount T - 1) * edgeCost (fun u v => walkWeight w (P u v)) T :=
        leafCount_mul_edgeCost_steinerMST_le_of_diag hP.walkWeight_self hP.symm hP.triangle
          hT_tree hT_conn
    _ ≤ _ := Nat.mul_le_mul_left _ (List.sum_le_sum fun e he => hP.le_of_adj (hT_edges e he))

end Cslib.Algorithms.Lean.SteinerTree
