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
import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  edges and cycles via `Kruskal.SimpleGraph`).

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

/-! ### Open-walk shortcutting and block splitting (decidability-free helpers) -/

section Helpers

variable {α : Type*}

/-- The cost of an open walk along its consecutive pairs. -/
private def pathCost (δ : α → α → ℕ) (w : List α) : ℕ :=
  (w.consecutivePairs.map fun e => δ e.1 e.2).sum

private theorem consecutivePairs_map {β : Type*} (f : α → β) :
    ∀ l : List α, (l.map f).consecutivePairs = l.consecutivePairs.map fun e => (f e.1, f e.2)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, List.consecutivePairs_cons_cons,
      List.consecutivePairs_cons_cons, List.map_cons, ← consecutivePairs_map f (b :: l),
      List.map_cons]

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
      simp only [pathCost, List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons] at h1 ⊢
      have ht := htri a x y
      omega
  | cons_cons x h ih =>
    have h1 := ih x
    simp only [pathCost, List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons] at h1 ⊢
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
      simp only [pathCost, List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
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
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    rintro ⟨a, rest, rfl, ha⟩
    by_cases hex : ∃ x ∈ rest, P x = true
    · have hsplit : ∀ L : List α, (∃ x ∈ L, P x = true) →
          ∃ body b tail, L = body ++ b :: tail ∧ (∀ x ∈ body, P x = false) ∧ P b = true := by
        intro L
        induction L with
        | nil => rintro ⟨_, h, _⟩; cases h
        | cons x xs ihL =>
          intro h
          cases hPx : P x
          · have hxs : ∃ y ∈ xs, P y = true := by
              obtain ⟨y, hy, hPy⟩ := h
              rcases List.mem_cons.mp hy with rfl | hy'
              · simp [hPx] at hPy
              · exact ⟨y, hy', hPy⟩
            obtain ⟨body, b, tail, rfl, hbody, hb⟩ := ihL hxs
            exact ⟨x :: body, b, tail, rfl, fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hPx
              · exact hbody y hy', hb⟩
          · exact ⟨[], x, xs, rfl, (fun _ h => nomatch h), hPx⟩
      obtain ⟨body, b, tail, rfl, hbody, hb⟩ := hsplit rest hex
      have hlt : (b :: tail).length < n := by rw [← hlen]; simp
      obtain ⟨segs', hslen, hsflat, hsspec⟩ := ih (b :: tail).length hlt (b :: tail) rfl
        ⟨b, tail, rfl, hb⟩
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

/-- Head of the first nonempty block in a list of blocks, defaulting to `d`. -/
private def nextHead (d : α) : List (List α) → α
  | [] => d
  | [] :: _ => d
  | (b :: _) :: _ => b

/-- Decompose `pathCost δ (segs.flatten ++ [target])` as the list of `pathCost`s of each block
extended by the head of the next block (wrapping to `target` at the end). -/
private def segCosts (δ : α → α → ℕ) (target : α) : List (List α) → List ℕ
  | [] => []
  | [s] => [pathCost δ (s ++ [target])]
  | s :: t :: rest =>
    match t with
    | [] => pathCost δ (s ++ [target]) :: segCosts δ target (t :: rest)
    | b :: _ => pathCost δ (s ++ [b]) :: segCosts δ target (t :: rest)

private theorem length_segCosts (δ : α → α → ℕ) (target : α) (segs : List (List α)) :
    (segCosts δ target segs).length = segs.length := by
  fun_induction segCosts δ target segs <;> simp [*]

private theorem sum_segCosts (δ : α → α → ℕ) (target : α) :
    ∀ (segs : List (List α)), (∀ s ∈ segs, s ≠ []) →
      (segCosts δ target segs).sum = pathCost δ (segs.flatten ++ [target])
  | [], _ => rfl
  | [s], _ => by simp [segCosts]
  | s :: t :: rest, hne => by
    rcases t with _ | ⟨b, bs⟩
    · exact absurd rfl (hne [] (by simp))
    · have ih := sum_segCosts δ target ((b :: bs) :: rest)
        (fun x hx => hne x (List.mem_cons_of_mem _ hx))
      simp only [segCosts, List.sum_cons, List.flatten_cons, List.append_assoc, List.cons_append]
        at ih ⊢
      rw [ih, pathCost, pathCost, pathCost,
        consecutivePairs_append_cons s b (bs ++ (rest.flatten ++ [target])),
        List.map_append, List.sum_append]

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

/-- Every nonempty finite tree has at least two leaves. -/
theorem two_le_leafCount_of_isTreeEdges {T : List (α × α)} (hT : IsTreeEdges T) (hne : T ≠ []) :
    2 ≤ leafCount T := by
  have htree := hT.resolve_left hne
  have hhand : ((vertices T).map (Euler.degree T)).sum = 2 * T.length :=
    Euler.sum_map_degree (nodup_vertices T) fun e he =>
      ⟨mem_vertices.mpr ⟨e, he, Or.inl rfl⟩, mem_vertices.mpr ⟨e, he, Or.inr rfl⟩⟩
  have hbound : ∀ L : List α, (∀ v ∈ L, 0 < Euler.degree T v) →
      2 * L.length ≤ (L.map (Euler.degree T)).sum +
        (L.filter fun v => decide (Euler.degree T v = 1)).length := by
    intro L hpos
    induction L with
    | nil => simp
    | cons v vs ih =>
      have hv := hpos v List.mem_cons_self
      have hvs := ih fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      by_cases h1 : Euler.degree T v = 1
      · simp [h1] at hvs ⊢; omega
      · simp [h1] at hvs ⊢; omega
  have hlb := hbound (vertices T) fun v hv => degree_pos_of_mem_vertices hv
  rw [hhand] at hlb
  change 2 * (vertices T).length ≤ 2 * T.length + leafCount T at hlb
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
  induction h with
  | rel x y hmem =>
    by_cases hxye : (x, y) = e
    · have hsym : s(x, y) = s(v, other v e) := by
        rw [← undirected_mk, hxye]
        exact undirected_eq_of_touches ht
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ite_eq_left rfl, ite_eq_right hne_other.symm]; exact .refl _
      · rw [ite_eq_right hne_other.symm, ite_eq_left rfl]; exact .refl _
    · have hmem' : (x, y) ∈ T.erase e := (List.mem_erase_of_ne hxye).mpr hmem
      have ⟨hx, hy⟩ := hnot_touch (x, y) hmem'
      rw [ite_eq_right hx, ite_eq_right hy]
      exact .rel _ _ hmem'
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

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

/-! ### Tree reindexing and the leaf-segment coverage lemma -/

/-- Reindex an edge list `T` onto `Fin (vertices T).length`. -/
private def indexedEdges (T : List (α × α)) : List (WeightedEdge (vertices T).length ℕ) :=
  T.pmap
    (fun e he =>
      ⟨⟨(vertices T).idxOf e.1, List.idxOf_lt_length_iff.mpr
          (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩)⟩,
       ⟨(vertices T).idxOf e.2, List.idxOf_lt_length_iff.mpr
          (mem_vertices.mpr ⟨e, he, Or.inr rfl⟩)⟩, 0⟩)
    (fun _ h => h)

private theorem length_indexedEdges (T : List (α × α)) :
    (indexedEdges T).length = T.length := by
  simp [indexedEdges]

private theorem mem_indexedEdges {T : List (α × α)}
    {f : WeightedEdge (vertices T).length ℕ} :
    f ∈ indexedEdges T ↔ ∃ e ∈ T,
      (vertices T)[f.u] = e.1 ∧ (vertices T)[f.v] = e.2 ∧ f.weight = 0 := by
  simp only [indexedEdges, List.mem_pmap]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, List.getElem_idxOf _, List.getElem_idxOf _, rfl⟩
  · rintro ⟨e, he, hu, hv, hw⟩
    refine ⟨e, he, ?_⟩
    cases f with
    | mk u v w =>
      dsimp at hu hv hw
      subst hw
      have hu1 : (vertices T)[(vertices T).idxOf e.1]'(List.idxOf_lt_length_iff.mpr
          (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩)) = e.1 := List.getElem_idxOf _
      have hv1 : (vertices T)[(vertices T).idxOf e.2]'(List.idxOf_lt_length_iff.mpr
          (mem_vertices.mpr ⟨e, he, Or.inr rfl⟩)) = e.2 := List.getElem_idxOf _
      congr 1
      · exact Fin.ext ((nodup_vertices T).getElem_inj_iff.mp (hu1.trans hu.symm))
      · exact Fin.ext ((nodup_vertices T).getElem_inj_iff.mp (hv1.trans hv.symm))

/-- Reindexing a nonempty `IsTreeEdges T` produces a Mathlib `SimpleGraph.IsTree` on
`Fin (vertices T).length` whose adjacency and degrees match `T`. -/
private theorem eqvGen_mem_vertices_iff {T : List (α × α)} {s t : α}
    (hst : Relation.EqvGen (fun p q => (p, q) ∈ T) s t) :
    s ∈ vertices T ↔ t ∈ vertices T := by
  induction hst with
  | rel p q hpq =>
    exact ⟨fun _ => mem_vertices.mpr ⟨(p, q), hpq, Or.inr rfl⟩,
      fun _ => mem_vertices.mpr ⟨(p, q), hpq, Or.inl rfl⟩⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem toSimpleGraph_indexedEdges_isTree {T : List (α × α)} (hT : IsTreeEdges T)
    (hne : T ≠ []) :
    (toSimpleGraph (indexedEdges T)).IsTree ∧
    (∀ i j : Fin (vertices T).length,
      (toSimpleGraph (indexedEdges T)).Adj i j ↔
        ((vertices T)[i], (vertices T)[j]) ∈ T ∨ ((vertices T)[j], (vertices T)[i]) ∈ T) ∧
    (∀ i : Fin (vertices T).length,
      (toSimpleGraph (indexedEdges T)).degree i = Euler.degree T (vertices T)[i]) := by
  obtain ⟨hconn, hlen⟩ := hT.resolve_left hne
  have hVpos : 0 < (vertices T).length := by omega
  have hreach : ∀ a b : Fin (vertices T).length,
      Relation.EqvGen (fun x y => ∃ f ∈ indexedEdges T, x = f.u ∧ y = f.v) a b := by
    intro a b
    have hc := hconn (vertices T)[a] (List.getElem_mem _) (vertices T)[b] (List.getElem_mem _)
    suffices ∀ x y, Relation.EqvGen (fun u w => (u, w) ∈ T) x y →
        ∀ (hx : x ∈ vertices T) (hy : y ∈ vertices T),
          Relation.EqvGen (fun i j => ∃ f ∈ indexedEdges T, i = f.u ∧ j = f.v)
            ⟨(vertices T).idxOf x, List.idxOf_lt_length_iff.mpr hx⟩
            ⟨(vertices T).idxOf y, List.idxOf_lt_length_iff.mpr hy⟩ by
      have h1 := this (vertices T)[a] (vertices T)[b] hc (List.getElem_mem _) (List.getElem_mem _)
      have ha : (⟨(vertices T).idxOf (vertices T)[a],
          List.idxOf_lt_length_iff.mpr (List.getElem_mem _)⟩ : Fin (vertices T).length) = a :=
        Fin.ext ((nodup_vertices T).idxOf_getElem a.val a.isLt)
      have hb : (⟨(vertices T).idxOf (vertices T)[b],
          List.idxOf_lt_length_iff.mpr (List.getElem_mem _)⟩ : Fin (vertices T).length) = b :=
        Fin.ext ((nodup_vertices T).idxOf_getElem b.val b.isLt)
      rwa [ha, hb] at h1
    intro x y hxy
    induction hxy with
    | rel u w huw =>
      intro hu hw
      refine .rel _ _ ⟨⟨⟨(vertices T).idxOf u, List.idxOf_lt_length_iff.mpr hu⟩,
        ⟨(vertices T).idxOf w, List.idxOf_lt_length_iff.mpr hw⟩, 0⟩, ?_, rfl, rfl⟩
      exact mem_indexedEdges.mpr ⟨(u, w), huw, List.getElem_idxOf _, List.getElem_idxOf _, rfl⟩
    | refl => intro _ _; exact .refl _
    | symm _ _ _ ih => intro hu hw; exact .symm _ _ (ih hw hu)
    | trans u w z huw _ ih1 ih2 =>
      intro hu hz
      have hw : w ∈ vertices T := (eqvGen_mem_vertices_iff huw).mp hu
      exact .trans _ _ _ (ih1 hu hw) (ih2 hw hz)
  have hcomp : (edgePartition (indexedEdges T)).numComponents = 1 := by
    rw [numComponents_edgePartition_eq_one_iff_connected]
    have : Nonempty (Fin (vertices T).length) := ⟨⟨0, hVpos⟩⟩
    exact ⟨fun a b => (rel_edgePartition_iff_reachable (indexedEdges T) a b).mp
      ((rel_edgePartition_iff_eqvGen (indexedEdges T) a b).mpr (hreach a b))⟩
  have hacyc : Kruskal.IsAcyclic (indexedEdges T) := by
    rw [isAcyclic_iff, hcomp, length_indexedEdges]
    omega
  obtain ⟨hG_acyc, hG_nodup, hG_noloop⟩ := (isAcyclic_iff_toSimpleGraph (indexedEdges T)).mp hacyc
  have hG_conn : (toSimpleGraph (indexedEdges T)).Connected :=
    (numComponents_edgePartition_eq_one_iff_connected (indexedEdges T)).mp hcomp
  have hadj : ∀ i j : Fin (vertices T).length,
      (toSimpleGraph (indexedEdges T)).Adj i j ↔
        ((vertices T)[i], (vertices T)[j]) ∈ T ∨ ((vertices T)[j], (vertices T)[i]) ∈ T := by
    intro i j
    rw [toSimpleGraph_adj]
    constructor
    · rintro ⟨hmem, _⟩
      obtain ⟨f, hf, hsym⟩ := List.mem_map.mp hmem
      obtain ⟨e, he, hu, hv, _⟩ := mem_indexedEdges.mp hf
      rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rwa [hu, hv]
      · right; rwa [hu, hv]
    · intro hmem
      rcases hmem with hmem | hmem
      · let f : WeightedEdge (vertices T).length ℕ := ⟨i, j, 0⟩
        have hf : f ∈ indexedEdges T :=
          mem_indexedEdges.mpr ⟨((vertices T)[i], (vertices T)[j]), hmem, rfl, rfl, rfl⟩
        exact ⟨List.mem_map_of_mem hf, hG_noloop f hf⟩
      · let f : WeightedEdge (vertices T).length ℕ := ⟨j, i, 0⟩
        have hf : f ∈ indexedEdges T :=
          mem_indexedEdges.mpr ⟨((vertices T)[j], (vertices T)[i]), hmem, rfl, rfl, rfl⟩
        refine ⟨?_, (hG_noloop f hf).symm⟩
        have hsf : s(i, j) = f.sym2 := by simp [f, Sym2.eq_swap]
        rw [hsf]
        exact List.mem_map_of_mem hf
  have hdeg : ∀ i : Fin (vertices T).length,
      (toSimpleGraph (indexedEdges T)).degree i = Euler.degree T (vertices T)[i] := by
    intro i
    have hcard_eq : (toSimpleGraph (indexedEdges T)).degree i =
        ((indexedEdges T).filter fun f => decide (f.u = i ∨ f.v = i)).length := by
      have hnb : (toSimpleGraph (indexedEdges T)).neighborFinset i =
          (((indexedEdges T).filter fun f => decide (f.u = i ∨ f.v = i)).map
            fun f => if f.u = i then f.v else f.u).toFinset := by
        ext j
        simp only [SimpleGraph.mem_neighborFinset, toSimpleGraph_adj, List.mem_toFinset,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨f, hf, hsym⟩, hij⟩
          rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hsym
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨f, ⟨hf, Or.inl rfl⟩, by simp⟩
          · exact ⟨f, ⟨hf, Or.inr rfl⟩, by simp [hij.symm]⟩
        · rintro ⟨f, ⟨hf, hfi | hfi⟩, rfl⟩
          · refine ⟨⟨f, hf, ?_⟩, ?_⟩
            · simp [hfi]
            · simp only [hfi, ↓reduceIte]; exact hfi ▸ hG_noloop f hf
          · have hne' : f.u ≠ i := hfi ▸ hG_noloop f hf
            refine ⟨⟨f, hf, ?_⟩, ?_⟩
            · simp [hne', hfi, Sym2.eq_swap]
            · simp only [hne', ↓reduceIte]; exact hne'.symm
      have hnd_map : (((indexedEdges T).filter fun f => decide (f.u = i ∨ f.v = i)).map
          fun f => if f.u = i then f.v else f.u).Nodup := by
        have hnd_filt : (((indexedEdges T).filter fun f => decide (f.u = i ∨ f.v = i)).map
            WeightedEdge.sym2).Nodup := hG_nodup.sublist (List.filter_sublist.map _)
        refine List.Nodup.of_map (fun j => s(i, j)) ?_
        rw [List.map_map]
        have hcongr : List.map ((fun j => s(i, j)) ∘ fun f : WeightedEdge (vertices T).length ℕ =>
              if f.u = i then f.v else f.u)
              ((indexedEdges T).filter fun f => decide (f.u = i ∨ f.v = i)) =
            ((indexedEdges T).filter fun f => decide (f.u = i ∨ f.v = i)).map
              WeightedEdge.sym2 := by
          refine List.map_congr_left fun f hf => ?_
          have hfi := of_decide_eq_true (List.mem_filter.mp hf).2
          rcases hfi with h1 | h2
          · simp [h1]
          · by_cases h1 : f.u = i
            · simp [h1]
            · simp [h1, h2, Sym2.eq_swap]
        rwa [hcongr]
      rw [SimpleGraph.degree, hnb, List.toFinset_card_of_nodup hnd_map, List.length_map]
    rw [hcard_eq]
    have hmap_ends : (indexedEdges T).map (fun f => if f.u = i ∨ f.v = i then (1 : ℕ) else 0) =
        T.map (ends (vertices T)[i]) := by
      refine List.ext_getElem (by simp [indexedEdges]) fun k hk1 hk2 => ?_
      have hkT : k < T.length := by simpa [indexedEdges] using hk1
      simp only [indexedEdges, List.getElem_map, List.getElem_pmap]
      set e := T[k]'hkT
      have he : e ∈ T := List.getElem_mem hkT
      have h1 : (vertices T)[(vertices T).idxOf e.1]'(List.idxOf_lt_length_iff.mpr
          (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩)) = e.1 := List.getElem_idxOf _
      have h2 : (vertices T)[(vertices T).idxOf e.2]'(List.idxOf_lt_length_iff.mpr
          (mem_vertices.mpr ⟨e, he, Or.inr rfl⟩)) = e.2 := List.getElem_idxOf _
      have he_ne : e.1 ≠ e.2 := by
        have hf : (⟨⟨(vertices T).idxOf e.1, List.idxOf_lt_length_iff.mpr
            (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩)⟩,
          ⟨(vertices T).idxOf e.2, List.idxOf_lt_length_iff.mpr
            (mem_vertices.mpr ⟨e, he, Or.inr rfl⟩)⟩, 0⟩ :
            WeightedEdge (vertices T).length ℕ) ∈ indexedEdges T :=
          mem_indexedEdges.mpr ⟨e, he, h1, h2, rfl⟩
        intro heq
        exact hG_noloop _ hf (Fin.ext (by simp [heq]))
      have hidx_eq : ∀ (x : α) (hx : x ∈ vertices T),
          (⟨(vertices T).idxOf x, List.idxOf_lt_length_iff.mpr hx⟩ : Fin (vertices T).length) = i ↔
            (vertices T)[i] = x := by
        intro x hx
        have hget : (vertices T)[(vertices T).idxOf x]'(List.idxOf_lt_length_iff.mpr hx) = x :=
          List.getElem_idxOf _
        exact ⟨fun h => by rw [← h]; exact hget,
          fun h => Fin.ext ((nodup_vertices T).getElem_inj_iff.mp (hget.trans h.symm))⟩
      have eq1 := hidx_eq e.1 (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩)
      have eq2 := hidx_eq e.2 (mem_vertices.mpr ⟨e, he, Or.inr rfl⟩)
      change (if (⟨(vertices T).idxOf e.1, List.idxOf_lt_length_iff.mpr
          (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩)⟩ : Fin (vertices T).length) = i ∨
          (⟨(vertices T).idxOf e.2, List.idxOf_lt_length_iff.mpr
          (mem_vertices.mpr ⟨e, he, Or.inr rfl⟩)⟩ : Fin (vertices T).length) = i
          then 1 else 0) = ends (vertices T)[i] e
      simp only [ends, eq1, eq2]
      by_cases ha : (vertices T)[i.val] = e.1
      · simp [ha, he_ne]
      · by_cases hb : (vertices T)[i.val] = e.2
        · simp [hb, he_ne.symm]
        · simp [ha, hb]
    have hfilt_sum : ∀ L : List (WeightedEdge (vertices T).length ℕ),
        (L.filter fun f => decide (f.u = i ∨ f.v = i)).length =
          (L.map fun f => if f.u = i ∨ f.v = i then 1 else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons f fs ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h : f.u = i ∨ f.v = i
        · simp only [decide_eq_true h, ↓reduceIte, List.length_cons, ite_eq_left h, ih]; omega
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, ite_eq_right h, ih,
            Nat.zero_add]
    rw [hfilt_sum, hmap_ends]
    rfl
  exact ⟨⟨hG_conn, hG_acyc⟩, hadj, hdeg⟩

/-- In a finite tree `G`, for every neighbor `x` of `z`, there is a degree-1 vertex (leaf)
reachable from `x` in `G` by a walk avoiding `z`. -/
private theorem exists_leaf_avoiding {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.IsTree) {z x : Fin n} (hxz : G.Adj z x) :
    ∃ l : Fin n, G.degree l = 1 ∧ ∃ p : G.Walk x l, z ∉ p.support := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun u => ∃ p : G.Walk x u, z ∉ p.support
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
  obtain ⟨hG_tree, hadj, hdeg⟩ := toSimpleGraph_indexedEdges_isTree hT hne
  let G := toSimpleGraph (indexedEdges T)
  have hz_not_leaf : Euler.degree T z ≠ 1 := fun h1 => hzw (hw_leaves z (mem_leaves.mpr h1))
  have hz_pos : 0 < Euler.degree T z := degree_pos_of_mem_vertices hz
  have hz_ge2 : 2 ≤ Euler.degree T z := by omega
  let iz : Fin (vertices T).length := ⟨(vertices T).idxOf z, List.idxOf_lt_length_iff.mpr hz⟩
  have hVz : (vertices T)[iz] = z := List.getElem_idxOf _
  have hGdeg : 2 ≤ G.degree iz := by
    change 2 ≤ (toSimpleGraph (indexedEdges T)).degree iz
    rw [hdeg iz, hVz]
    exact hz_ge2
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp (by
    rw [← SimpleGraph.degree]; omega : 1 < (G.neighborFinset iz).card)
  have hadj1 : G.Adj iz x₁ := (SimpleGraph.mem_neighborFinset G iz x₁).mp hx₁
  have hadj2 : G.Adj iz x₂ := (SimpleGraph.mem_neighborFinset G iz x₂).mp hx₂
  obtain ⟨l₁, hl₁_deg, p₁, hp₁⟩ := exists_leaf_avoiding hG_tree hadj1
  obtain ⟨l₂, hl₂_deg, p₂, hp₂⟩ := exists_leaf_avoiding hG_tree hadj2
  have hl₁_w : (vertices T)[l₁] ∈ w :=
    hw_leaves (vertices T)[l₁] (mem_leaves.mpr (by rw [← hdeg l₁]; exact hl₁_deg))
  have hl₂_w : (vertices T)[l₂] ∈ w :=
    hw_leaves (vertices T)[l₂] (mem_leaves.mpr (by rw [← hdeg l₂]; exact hl₂_deg))
  have hwalk_w : ∀ {u : List α}, (∀ e ∈ u.consecutivePairs, e ∈ T ∨ (e.2, e.1) ∈ T) →
      (∀ y ∈ u, y ∈ vertices T) → z ∉ u →
      ∀ a b : Fin (vertices T).length, (vertices T)[a] ∈ u → (vertices T)[b] ∈ u →
        ∃ q : G.Walk a b, iz ∉ q.support := by
    intro u hu_edges hu_V huz
    induction u with
    | nil => intro _ _ ha; cases ha
    | cons c cs ih =>
      intro a b ha hb
      have hcV : c ∈ vertices T := hu_V c List.mem_cons_self
      let ic : Fin (vertices T).length :=
        ⟨(vertices T).idxOf c, List.idxOf_lt_length_iff.mpr hcV⟩
      have hVc : (vertices T)[ic] = c := List.getElem_idxOf _
      have hic_ne : ic ≠ iz := fun h => huz (by
        have : c = z := by rw [← hVc, h, hVz]
        simp [this])
      have hto_head : ∀ x : Fin (vertices T).length, (vertices T)[x] ∈ c :: cs →
          ∃ q : G.Walk ic x, iz ∉ q.support := by
        intro x hx
        cases cs with
        | nil =>
          have hxc : (vertices T)[x] = c := List.mem_singleton.mp hx
          have hxeq : ic = x :=
            Fin.ext ((nodup_vertices T).getElem_inj_iff.mp (hVc.trans hxc.symm))
          subst hxeq
          exact ⟨Walk.nil, by simp [hic_ne.symm]⟩
        | cons d ds =>
          rcases List.mem_cons.mp hx with hxc | hx'
          · have hxeq : ic = x :=
              Fin.ext ((nodup_vertices T).getElem_inj_iff.mp (hVc.trans hxc.symm))
            subst hxeq
            exact ⟨Walk.nil, by simp [hic_ne.symm]⟩
          · have hdV : d ∈ vertices T := hu_V d (List.mem_cons_of_mem _ List.mem_cons_self)
            let id_ : Fin (vertices T).length :=
              ⟨(vertices T).idxOf d, List.idxOf_lt_length_iff.mpr hdV⟩
            have hVd : (vertices T)[id_] = d := List.getElem_idxOf _
            have hcd_adj : G.Adj ic id_ :=
              (hadj ic id_).mpr (by
                rw [hVc, hVd]
                exact hu_edges (c, d) (by simp))
            obtain ⟨q', hq'⟩ := ih
              (fun e he => hu_edges e (by simp [List.consecutivePairs_cons_cons, he]))
              (fun y hy => hu_V y (List.mem_cons_of_mem _ hy))
              (fun hz' => huz (List.mem_cons_of_mem _ hz'))
              id_ x (hVd.symm ▸ List.mem_cons_self) hx'
            exact ⟨Walk.cons hcd_adj q', by simp [hic_ne.symm, hq']⟩
      obtain ⟨qa, hqa⟩ := hto_head a ha
      obtain ⟨qb, hqb⟩ := hto_head b hb
      exact ⟨qa.reverse.append qb, fun h => by
        rw [Walk.support_append, List.mem_append] at h
        rcases h with h | h
        · exact hqa (by simpa [Walk.support_reverse] using h)
        · exact hqb (List.mem_of_mem_tail h)⟩
  have hw_V : ∀ y ∈ w, y ∈ vertices T := by
    intro y hy
    rcases w with _ | ⟨a, _ | ⟨b, ws⟩⟩
    · cases hy
    · have hl0 := hl₁_w
      rw [List.mem_singleton.mp hy, ← List.mem_singleton.mp hl0]
      exact List.getElem_mem _
    · have hmem_pair : ∃ e ∈ (a :: b :: ws).consecutivePairs, y = e.1 ∨ y = e.2 := by
        clear hw_edges hw_leaves hl₁_w hl₂_w hzw
        induction ws generalizing a b with
        | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          exact ⟨(a, b), by simp, hy⟩
        | cons c ws ih =>
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨(y, b), by simp, Or.inl rfl⟩
          · obtain ⟨e, he, hye⟩ := ih b c hy'
            exact ⟨e, by rw [List.consecutivePairs_cons_cons]; exact List.mem_cons_of_mem _ he, hye⟩
      obtain ⟨e, he, hye⟩ := hmem_pair
      rcases hw_edges e he with h | h
      · exact mem_vertices.mpr ⟨e, h, hye⟩
      · exact mem_vertices.mpr ⟨(e.2, e.1), h, hye.symm⟩
  obtain ⟨q₁₂, hq₁₂⟩ := hwalk_w hw_edges hw_V hzw l₁ l₂ hl₁_w hl₂_w
  let q_avoid : G.Walk x₁ x₂ := (p₁.append q₁₂).append p₂.reverse
  have hq_avoid : iz ∉ q_avoid.support := by
    intro h
    rw [Walk.support_append, List.mem_append] at h
    rcases h with h | h
    · rw [Walk.support_append, List.mem_append] at h
      rcases h with h | h
      · exact hp₁ h
      · exact hq₁₂ (List.mem_of_mem_tail h)
    · exact hp₂ (by simpa [Walk.support_reverse] using List.mem_of_mem_tail h)
  let p_avoid := q_avoid.toPath
  have hp_avoid_no_iz : iz ∉ p_avoid.val.support := fun h =>
    hq_avoid (Walk.support_toPath_subset_support _ h)
  let p_through : G.Walk x₁ x₂ := Walk.cons hadj1.symm (Walk.cons hadj2 Walk.nil)
  have hp_through_path : p_through.IsPath := by
    simp only [p_through, Walk.cons_isPath_iff, Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨Walk.IsPath.nil, hadj2.ne⟩, hadj1.ne.symm, hxne⟩
  have huniq := congrArg Subtype.val
    ((hG_tree.isAcyclic.subsingleton_path x₁ x₂).elim p_avoid ⟨p_through, hp_through_path⟩)
  exact hp_avoid_no_iz (huniq ▸ by simp [p_through])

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
  set H := T ++ T.map Prod.swap with hH
  have hswap : ((T.map Prod.swap).map undirected).Perm (T.map undirected) := by
    rw [List.map_map]
    exact List.Perm.of_eq (List.map_congr_left fun ⟨_, _⟩ _ => Sym2.eq_swap)
  have heven : ∀ x, Even (Euler.degree H x) := fun x => by
    rw [hH, degree_append, degree_eq_of_perm hswap x]; exact ⟨_, rfl⟩
  have hmono : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ T) a b →
      Relation.EqvGen (fun x y => (x, y) ∈ H) a b :=
    fun a b h => h.mono fun _ _ hxy => List.mem_append_left _ hxy
  have hHconn : ∀ e ∈ H, Relation.EqvGen (fun x y => (x, y) ∈ H) e.1 l₀ := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hmono _ _ (hconn e.1 (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩) l₀ hl₀_V)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact .trans _ _ _ (.symm _ _ (.rel _ _ (List.mem_append_left _ hf)))
        (hmono _ _ (hconn f.1 (mem_vertices.mpr ⟨f, hf, Or.inl rfl⟩) l₀ hl₀_V))
  have hwE : IsEulerCircuit H l₀ (eulerCircuit H l₀) := isEulerCircuit_eulerCircuit heven hHconn
  have hHne : H ≠ [] := fun h0 => hne (List.append_eq_nil_iff.mp h0).1
  have hHcost : (H.map fun e => δ e.1 e.2).sum = 2 * edgeCost δ T := by
    simp only [hH, edgeCost, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      Prod.fst_swap, Prod.snd_swap]
    rw [List.map_congr_left (f := fun e : α × α => δ e.2 e.1) fun e _ => hsymm e.2 e.1, ← two_mul]
  have hwCost : pathCost δ (eulerCircuit H l₀) = 2 * edgeCost δ T := by
    rw [pathCost, sum_map_consecutivePairs_eq hsymm hwE, hHcost]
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
  have hcount_leaf : ∀ l ∈ leaves T, (l₀ :: U).count l = 1 := by
    intro l hl
    have hdeg_l : Euler.degree T l = 1 := mem_leaves.mp hl
    have hdegH_l : Euler.degree H l = 2 := by
      rw [hH, degree_append, degree_eq_of_perm hswap l]; omega
    have hdegW := degree_consecutivePairs_cons l₀ (U ++ [l₀]) l
    have hlast : (l₀ :: (U ++ [l₀])).getLast (List.cons_ne_nil _ _) = l₀ := by simp
    have hpermW : Euler.degree (l₀ :: (U ++ [l₀])).consecutivePairs l = Euler.degree H l := by
      rw [← List.cons_append, ← hW_eq]
      exact degree_eq_of_perm hwE.perm l
    rw [hpermW, hdegH_l, hlast, ← List.cons_append, List.count_append, List.count_singleton]
      at hdegW
    rcases eq_or_ne l l₀ with rfl | hll
    · simp only [↓reduceIte, beq_self_eq_true] at hdegW; omega
    · simp only [ite_eq_right hll, beq_false_of_ne hll.symm, Bool.false_eq_true, ↓reduceIte]
        at hdegW
      omega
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
  have hℓ_eq : segs.length = leafCount T := hsegs_len.trans hfilt_perm.length_eq
  have hsegs_ne : ∀ s ∈ segs, s ≠ [] := fun s hs => by
    obtain ⟨l, body, rfl, _, _⟩ := hsegs_spec s hs
    exact List.cons_ne_nil _ _
  have hsegs_head : ∃ b₀ segs', segs = (l₀ :: b₀) :: segs' := by
    cases segs with
    | nil => simp at hℓ_eq; omega
    | cons s segs' =>
      obtain ⟨l, body, rfl, _, _⟩ := hsegs_spec s List.mem_cons_self
      have hflat := hsegs_flat
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
      exact ⟨body, segs', by rw [hflat.1]⟩
  set costs := segCosts δ l₀ segs with hcosts
  have hcosts_len : costs.length = leafCount T := (length_segCosts δ l₀ segs).trans hℓ_eq
  have hcosts_sum : costs.sum = 2 * edgeCost δ T := by
    rw [hcosts, sum_segCosts δ l₀ segs hsegs_ne, hsegs_flat, ← hW_eq, hwCost]
  obtain ⟨m, hm_opt⟩ := Option.isSome_iff_exists.mp
    (List.isSome_max?_of_ne_nil (l := costs) (List.ne_nil_of_length_pos (by omega)))
  obtain ⟨hm_mem, hm_max⟩ := List.max?_eq_some_iff.mp hm_opt
  have hCm : 2 * edgeCost δ T ≤ leafCount T * m := by
    simpa [hcosts_sum, hcosts_len, smul_eq_mul] using List.sum_le_length_nsmul costs m hm_max
  obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hm_mem
  have hi_segs : i < segs.length := by omega
  let A := segs.take i
  let s_i := segs[i]'hi_segs
  let B := segs.drop (i + 1)
  have hsegs_split : segs = A ++ s_i :: B := by
    have h1 := (List.take_append_drop i segs).symm
    have h2 : segs.drop i = s_i :: B := List.drop_eq_getElem_cons hi_segs
    rw [h2] at h1
    exact h1
  have hsi_cons : ∃ l_i body_i, s_i = l_i :: body_i ∧ l_i ∈ leaves T := by
    obtain ⟨l_i, body_i, heq, hPl, _⟩ := hsegs_spec s_i (List.getElem_mem hi_segs)
    exact ⟨l_i, body_i, heq, of_decide_eq_true hPl⟩
  obtain ⟨l_i, body_i, hsi_eq, hli_leaf⟩ := hsi_cons
  let nxt : α := nextHead l₀ B
  let w : List α := B.flatten ++ A.flatten ++ [l_i]
  have hcost_w : pathCost δ w + m = 2 * edgeCost δ T := by
    have hm_seg : m = pathCost δ (s_i ++ [nxt]) := by
      have hget : ∀ (L : List (List α)) (s : List α) (R : List (List α)),
          (segCosts δ l₀ (L ++ s :: R))[L.length]'(by rw [length_segCosts]; simp) =
            pathCost δ (s ++ [nextHead l₀ R]) := by
        intro L s R
        induction L with
        | nil =>
          cases R with
          | nil => rfl
          | cons t R' => cases t <;> rfl
        | cons x xs ihL =>
          cases xs with
          | nil => cases s <;> simpa [segCosts] using ihL
          | cons y ys => cases y <;> simpa [segCosts] using ihL
      have hAlen : A.length = i := List.length_take_of_le (Nat.le_of_lt hi_segs)
      rw [← hi_eq]
      simp only [hcosts]
      have h1 := hget A s_i B
      have h2 : (segCosts δ l₀ segs)[i]'(by rw [length_segCosts]; exact hi_segs) =
          (segCosts δ l₀ (A ++ s_i :: B))[A.length]'(by rw [length_segCosts]; simp) := by
        simp only [hAlen, ← hsegs_split]
      exact h2.trans h1
    have hsplit_W :
        pathCost δ (segs.flatten ++ [l₀]) = pathCost δ w + pathCost δ (s_i ++ [nxt]) := by
      rw [hsegs_split, List.flatten_append, List.flatten_cons, hsi_eq]
      cases hB : B with
      | nil =>
        simp only [w, nxt, hB, nextHead, List.flatten_nil, List.nil_append, List.append_nil,
          List.append_assoc, List.cons_append]
        rw [pathCost, consecutivePairs_append_cons A.flatten l_i (body_i ++ [l₀]),
          List.map_append, List.sum_append]
        rfl
      | cons t B' =>
        have htne : t ≠ [] := hsegs_ne t (hsegs_split ▸ by simp [hB])
        rcases t with _ | ⟨b, bs⟩
        · exact absurd rfl htne
        · obtain ⟨b₀, segs', hsegs_h⟩ := hsegs_head
          cases hA : A with
          | nil =>
            have hli_eq : l_i = l₀ := by
              rw [hsegs_split, hA, List.nil_append, hsi_eq] at hsegs_h
              exact (List.cons.inj (List.cons.inj hsegs_h).1).1
            simp only [w, nxt, hA, hB, nextHead, List.flatten_nil, List.nil_append,
              List.flatten_cons, List.cons_append, List.append_assoc, hli_eq]
            have hre : l₀ :: (body_i ++ b :: (bs ++ (B'.flatten ++ [l₀]))) =
                (l₀ :: body_i) ++ b :: (bs ++ (B'.flatten ++ [l₀])) := rfl
            rw [hre, pathCost,
              consecutivePairs_append_cons (l₀ :: body_i) b (bs ++ (B'.flatten ++ [l₀])),
              List.map_append, List.sum_append, Nat.add_comm]
            rfl
          | cons sA A' =>
            have hAflat_head : ∃ Arest, A.flatten = l₀ :: Arest := by
              rw [hsegs_split, hA, List.cons_append] at hsegs_h
              have hsA : sA = l₀ :: b₀ := (List.cons.inj hsegs_h).1
              exact ⟨b₀ ++ A'.flatten, by simp [hA, hsA]⟩
            obtain ⟨Arest, hArest⟩ := hAflat_head
            have hc1 := consecutivePairs_append_cons A.flatten l_i
              (body_i ++ b :: (bs ++ (B'.flatten ++ [l₀])))
            have hc2 := consecutivePairs_append_cons (l_i :: body_i) b
              (bs ++ (B'.flatten ++ [l₀]))
            have hc3 := consecutivePairs_append_cons (b :: (bs ++ B'.flatten)) l₀
              (Arest ++ [l_i])
            have h1 :
                pathCost δ (A.flatten ++ l_i :: (body_i ++ b :: (bs ++ (B'.flatten ++ [l₀])))) =
                pathCost δ (A.flatten ++ [l_i]) +
                pathCost δ (l_i :: body_i ++ [b]) +
                pathCost δ (b :: (bs ++ (B'.flatten ++ [l₀]))) := by
              simp only [pathCost, hc1, List.map_append, List.sum_append]
              have hre : l_i :: (body_i ++ b :: (bs ++ (B'.flatten ++ [l₀]))) =
                  (l_i :: body_i) ++ b :: (bs ++ (B'.flatten ++ [l₀])) := rfl
              rw [hre, hc2, List.map_append, List.sum_append, Nat.add_assoc]
            have h2 : pathCost δ ((b :: (bs ++ B'.flatten)) ++ A.flatten ++ [l_i]) =
                pathCost δ (b :: (bs ++ (B'.flatten ++ [l₀]))) +
                pathCost δ (A.flatten ++ [l_i]) := by
              have hl : (b :: (bs ++ B'.flatten)) ++ A.flatten ++ [l_i] =
                  (b :: (bs ++ B'.flatten)) ++ l₀ :: (Arest ++ [l_i]) := by
                simp [hArest, List.append_assoc]
              have hr1 : b :: (bs ++ B'.flatten) ++ [l₀] = b :: (bs ++ (B'.flatten ++ [l₀])) := by
                simp [List.append_assoc]
              have hr2 : l₀ :: (Arest ++ [l_i]) = A.flatten ++ [l_i] := by
                rw [hArest, List.cons_append]
              rw [hl, pathCost, hc3, List.map_append, List.sum_append, hr1, hr2]
              rfl
            have hlhs : (A.flatten ++ (l_i :: body_i ++ ((b :: bs) :: B').flatten)) ++ [l₀] =
                A.flatten ++ l_i :: (body_i ++ b :: (bs ++ (B'.flatten ++ [l₀]))) := by
              simp [List.append_assoc]
            have hrhs1 : w = (b :: (bs ++ B'.flatten)) ++ A.flatten ++ [l_i] := by
              simp [w, hB]
            have hrhs2 : l_i :: body_i ++ [nxt] = l_i :: body_i ++ [b] := by
              simp [nxt, hB, nextHead]
            rw [← hA, hlhs, hrhs1, hrhs2, h1, h2]
            omega
    rw [← hwCost, hW_eq, ← hsegs_flat, hsplit_W, hm_seg]
  have hw_edges : ∀ e ∈ w.consecutivePairs, e ∈ T ∨ (e.2, e.1) ∈ T := by
    have hW_edges : ∀ e ∈ (eulerCircuit H l₀).consecutivePairs, e ∈ T ∨ (e.2, e.1) ∈ T := by
      intro ⟨e1, e2⟩ he
      have hmem : undirected (e1, e2) ∈ H.map undirected :=
        hwE.perm.subset (List.mem_map_of_mem he)
      obtain ⟨⟨f1, f2⟩, hf, hfe⟩ := List.mem_map.mp hmem
      simp only [undirected_mk, Sym2.eq_iff] at hfe
      rcases List.mem_append.mp hf with hfT | hfS
      · rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hfT
        · exact Or.inr hfT
      · obtain ⟨⟨g1, g2⟩, hgT, hgf⟩ := List.mem_map.mp hfS
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hgf
        rcases hgf with ⟨rfl, rfl⟩
        rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr hgT
        · exact Or.inl hgT
    have hsub_pairs : ∀ e ∈ w.consecutivePairs, e ∈ (eulerCircuit H l₀).consecutivePairs := by
      intro e he
      rw [hW_eq, ← hsegs_flat, hsegs_split, List.flatten_append, List.flatten_cons, hsi_eq]
      cases hB : B with
      | nil =>
        simp only [w, hB, List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc,
          List.cons_append] at he ⊢
        rw [consecutivePairs_append_cons A.flatten l_i (body_i ++ [l₀])]
        exact List.mem_append_left _ he
      | cons t B' =>
        have htne : t ≠ [] := hsegs_ne t (hsegs_split ▸ by simp [hB])
        rcases t with _ | ⟨b, bs⟩
        · exact absurd rfl htne
        · obtain ⟨b₀, segs', hsegs_h⟩ := hsegs_head
          cases hA : A with
          | nil =>
            have hli_eq : l_i = l₀ := by
              rw [hsegs_split, hA, List.nil_append, hsi_eq] at hsegs_h
              exact (List.cons.inj (List.cons.inj hsegs_h).1).1
            simp only [w, hA, hB, List.flatten_nil, List.nil_append,
              List.flatten_cons, List.cons_append, List.append_assoc, hli_eq] at he ⊢
            have hre : l₀ :: (body_i ++ b :: (bs ++ (B'.flatten ++ [l₀]))) =
                (l₀ :: body_i) ++ b :: (bs ++ (B'.flatten ++ [l₀])) := rfl
            rw [hre, consecutivePairs_append_cons (l₀ :: body_i) b (bs ++ (B'.flatten ++ [l₀]))]
            exact List.mem_append_right _ he
          | cons sA A' =>
            have hAflat_head : ∃ Arest, A.flatten = l₀ :: Arest := by
              rw [hsegs_split, hA, List.cons_append] at hsegs_h
              exact ⟨b₀ ++ A'.flatten, by simp [hA, (List.cons.inj hsegs_h).1]⟩
            obtain ⟨Arest, hArest⟩ := hAflat_head
            have he' :
                e ∈ ((b :: (bs ++ B'.flatten)) ++ l₀ :: (Arest ++ [l_i])).consecutivePairs := by
              simpa [w, hB, hArest, List.append_assoc] using he
            rw [consecutivePairs_append_cons (b :: (bs ++ B'.flatten)) l₀ (Arest ++ [l_i])] at he'
            have hgoal : (A.flatten ++ (l_i :: body_i ++ ((b :: bs) :: B').flatten)) ++ [l₀] =
                A.flatten ++ l_i :: (body_i ++ b :: (bs ++ (B'.flatten ++ [l₀]))) := by
              simp [List.append_assoc]
            rw [← hA, hgoal, consecutivePairs_append_cons A.flatten l_i
              (body_i ++ b :: (bs ++ (B'.flatten ++ [l₀])))]
            rcases List.mem_append.mp he' with hleft | hright
            · apply List.mem_append_right
              have hre : l_i :: (body_i ++ b :: (bs ++ (B'.flatten ++ [l₀]))) =
                  (l_i :: body_i) ++ b :: (bs ++ (B'.flatten ++ [l₀])) := rfl
              rw [hre, consecutivePairs_append_cons (l_i :: body_i) b (bs ++ (B'.flatten ++ [l₀]))]
              exact List.mem_append_right _
                (by simpa [List.append_assoc] using hleft)
            · apply List.mem_append_left
              simpa [hArest] using hright
    exact fun e he => hW_edges e (hsub_pairs e he)
  have hw_leaves : ∀ l ∈ leaves T, l ∈ w := by
    intro l hl
    have hl_U : l ∈ l₀ :: U := List.count_pos_iff.mp (by rw [hcount_leaf l hl]; omega)
    rw [← hsegs_flat, hsegs_split, List.flatten_append, List.flatten_cons, hsi_eq,
      List.mem_append, List.mem_append, List.mem_cons] at hl_U
    rcases hl_U with hA | (rfl | hbody) | hB
    · simp [w, hA]
    · simp [w]
    · obtain ⟨l', body', heq', _, hbody_no⟩ := hsegs_spec s_i (List.getElem_mem hi_segs)
      rw [hsi_eq, List.cons.injEq] at heq'
      have hfalse := hbody_no l (heq'.2 ▸ hbody)
      simp [P, hl] at hfalse
    · simp [w, hB]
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
    have heq : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ ([] : List (α × α))) a b → a = b := by
      intro a b h
      induction h with
      | rel _ _ h => cases h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact hne (heq _ _ h01)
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
    rw [← hqp, pathCost, consecutivePairs_map, List.map_map]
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
      let liftedK : List (WeightedEdge R.length ℕ) :=
        K.map fun e =>
          let u := firstIdx R.dedup[e.u] (List.mem_dedup.mp (List.getElem_mem _))
          let v := firstIdx R.dedup[e.v] (List.mem_dedup.mp (List.getElem_mem _))
          ⟨u, v, δ R[u] R[v]⟩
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
        have haD : R[a] ∈ R.dedup := List.mem_dedup.mpr (List.getElem_mem _)
        have hbD : R[b] ∈ R.dedup := List.mem_dedup.mpr (List.getElem_mem _)
        let ia : Fin R.dedup.length := ⟨R.dedup.idxOf R[a], List.idxOf_lt_length_iff.mpr haD⟩
        let ib : Fin R.dedup.length := ⟨R.dedup.idxOf R[b], List.idxOf_lt_length_iff.mpr hbD⟩
        have hK := eqvGen_kruskalEdges_completeEdges (terminalCost δ R.dedup) ia ib
        have hlift : ∀ x y : Fin R.dedup.length,
            Relation.EqvGen (fun u v => ∃ e ∈ K, u = e.u ∧ v = e.v) x y →
            Relation.EqvGen (fun u v => ∃ e ∈ H, u = e.u ∧ v = e.v)
              (firstIdx R.dedup[x] (List.mem_dedup.mp (List.getElem_mem _)))
              (firstIdx R.dedup[y] (List.mem_dedup.mp (List.getElem_mem _))) := by
          intro x y hxy
          induction hxy with
          | rel u v huv =>
            obtain ⟨e, heK, rfl, rfl⟩ := huv
            exact .rel _ _ ⟨_, List.mem_dedup.mpr (List.mem_append_left _
              (List.mem_map_of_mem heK)), rfl, rfl⟩
          | refl => exact .refl _
          | symm _ _ _ ih => exact .symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
        have h1 := hlift ia ib hK
        have hfa : firstIdx R.dedup[ia] (List.mem_dedup.mp (List.getElem_mem _)) =
            firstIdx R[a] (List.getElem_mem _) := by
          simp [firstIdx, ia, List.getElem_idxOf]
        have hfb : firstIdx R.dedup[ib] (List.mem_dedup.mp (List.getElem_mem _)) =
            firstIdx R[b] (List.getElem_mem _) := by
          simp [firstIdx, ib, List.getElem_idxOf]
        rw [hfa, hfb] at h1
        exact .trans _ _ _ (hdup_rel a) (.trans _ _ _ h1 (.symm _ _ (hdup_rel b)))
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
        dsimp [firstIdx]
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

/-- Any connecting edge list `T` contains a pruned tree `T'` connecting `R` with all leaves in `R`
and cost at most `edgeCost δ T`. -/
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
        have hT₀u : ∀ v ∈ vertices T₀, Relation.EqvGen (fun x y => (x, y) ∈ T₀) v r₀ := by
          intro v hv
          obtain ⟨e, he, hve⟩ := mem_vertices.mp hv
          have he' := List.mem_filter.mp he
          have he1 : Relation.EqvGen (fun x y => (x, y) ∈ T₀) e.1 r₀ :=
            eqvGen_filter_component (of_decide_eq_true he'.2) (of_decide_eq_true he'.2)
          rcases hve with rfl | rfl
          · exact he1
          · exact .trans _ _ _ (.symm _ _ (.rel _ _ he)) he1
        intro a ha b hb
        exact .trans _ _ _ (hT₀u a ha) (.symm _ _ (hT₀u b hb))
      set V := vertices T₀
      let es : List (WeightedEdge V.length ℕ) :=
        T₀.pmap
          (fun e he =>
            ⟨⟨V.idxOf e.1, List.idxOf_lt_length_iff.mpr (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩)⟩,
             ⟨V.idxOf e.2, List.idxOf_lt_length_iff.mpr (mem_vertices.mpr ⟨e, he, Or.inr rfl⟩)⟩,
             δ e.1 e.2⟩)
          (fun _ h => h)
      let F := kruskalEdges es
      let T₁ : List (α × α) := F.map fun f => (V[f.u], V[f.v])
      have hT₀_ne : T₀ ≠ [] := by
        intro h0
        have h := hT₀_conn r₁ hr₁ r₀ List.mem_cons_self
        rw [h0] at h
        have heq : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ ([] : List (α × α))) a b →
            a = b := by
          intro a b h'
          induction h' with
          | rel _ _ hm => cases hm
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact hrne (heq r₁ r₀ h)
      have hVpos : 0 < V.length := by
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil T₀ hT₀_ne
        exact List.length_pos_of_mem (mem_vertices.mpr ⟨e, he, Or.inl rfl⟩)
      have hes_w : ∀ f ∈ es, f.weight = δ V[f.u] V[f.v] := by
        intro f hf
        obtain ⟨e, he, rfl⟩ := List.mem_pmap.mp hf
        dsimp
        rw [List.getElem_idxOf, List.getElem_idxOf]
      have hes_total : totalWeight es = edgeCost δ T₀ := by
        unfold totalWeight es edgeCost
        rw [List.map_pmap]
        exact congrArg List.sum (List.pmap_eq_map _)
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
        have hc := hT₀_Vconn V[a] (List.getElem_mem _) V[b] (List.getElem_mem _)
        suffices ∀ x y, Relation.EqvGen (fun u w => (u, w) ∈ T₀) x y →
            ∀ (hx : x ∈ V) (hy : y ∈ V),
              Relation.EqvGen (fun i j => ∃ f ∈ es, i = f.u ∧ j = f.v)
                ⟨V.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩
                ⟨V.idxOf y, List.idxOf_lt_length_iff.mpr hy⟩ by
          have h1 := this V[a] V[b] hc (List.getElem_mem _) (List.getElem_mem _)
          have ha : (⟨V.idxOf V[a], List.idxOf_lt_length_iff.mpr (List.getElem_mem _)⟩ :
              Fin V.length) = a := Fin.ext ((nodup_vertices T₀).idxOf_getElem a.val a.isLt)
          have hb : (⟨V.idxOf V[b], List.idxOf_lt_length_iff.mpr (List.getElem_mem _)⟩ :
              Fin V.length) = b := Fin.ext ((nodup_vertices T₀).idxOf_getElem b.val b.isLt)
          rwa [ha, hb] at h1
        intro x y hxy
        induction hxy with
        | rel u w huw =>
          intro hu hw
          exact .rel _ _ ⟨_, List.mem_pmap.mpr ⟨(u, w), huw, rfl⟩, rfl, rfl⟩
        | refl => intro _ _; exact .refl _
        | symm _ _ _ ih => intro hu hw; exact .symm _ _ (ih hw hu)
        | trans u w z huw _ ih1 ih2 =>
          intro hu hz
          have hw : w ∈ V := (eqvGen_mem_vertices_iff huw).mp hu
          exact .trans _ _ _ (ih1 hu hw) (ih2 hw hz)
      have hF_conn : ∀ a b : Fin V.length,
          Relation.EqvGen (fun x y => ∃ f ∈ F, x = f.u ∧ y = f.v) a b := by
        intro a b
        rw [← rel_edgePartition_iff_eqvGen, edgePartition_kruskalEdges,
          rel_edgePartition_iff_eqvGen]
        exact hes_conn a b
      have hT₁_connV : ∀ a b : Fin V.length,
          Relation.EqvGen (fun x y => (x, y) ∈ T₁) V[a] V[b] := by
        intro a b
        induction hF_conn a b with
        | rel u v huv =>
          obtain ⟨f, hf, rfl, rfl⟩ := huv
          exact .rel _ _ (List.mem_map_of_mem
            (f := fun g : WeightedEdge V.length ℕ => (V[g.u], V[g.v])) hf)
        | refl => exact .refl _
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      have hR_in_V : ∀ r ∈ r₀ :: R', r ∈ V := by
        intro r hr
        have hne' : ∃ r' ∈ r₀ :: R', r ≠ r' := by
          by_cases h0 : r = r₀
          · exact ⟨r₁, hr₁, h0 ▸ hrne.symm⟩
          · exact ⟨r₀, List.mem_cons_self, h0⟩
        obtain ⟨r', hr', hne''⟩ := hne'
        exact (mem_vertices_of_eqvGen_ne (hT₀_conn r hr r' hr') hne'').1
      have hT₁_connR : Connects T₁ (r₀ :: R') := by
        intro a ha b hb
        have haV := hR_in_V a ha
        have hbV := hR_in_V b hb
        have h := hT₁_connV ⟨V.idxOf a, List.idxOf_lt_length_iff.mpr haV⟩
          ⟨V.idxOf b, List.idxOf_lt_length_iff.mpr hbV⟩
        simpa [List.getElem_idxOf] using h
      have hT₁_tree : IsTreeEdges T₁ := by
        by_cases hnil : T₁ = []
        · exact Or.inl hnil
        right
        have hV_ge2 : 2 ≤ V.length := by
          have hr₀V := hR_in_V r₀ List.mem_cons_self
          have hr₁V := hR_in_V r₁ hr₁
          have hsub : [r₀, r₁] ⊆ V := by simp [hr₀V, hr₁V]
          have hnd : ([r₀, r₁] : List α).Nodup := by simp [hrne.symm]
          simpa using (hnd.subperm hsub).length_le
        have hV_T₁_perm : (vertices T₁).Perm V := by
          refine (List.perm_ext_iff_of_nodup (nodup_vertices T₁) (nodup_vertices T₀)).mpr
            fun x => ?_
          constructor
          · intro hx
            obtain ⟨e, he, hxe⟩ := mem_vertices.mp hx
            obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
            rcases hxe with rfl | rfl <;> exact List.getElem_mem _
          · intro hx
            let ix : Fin V.length := ⟨V.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩
            have hx_ne : ∃ iy : Fin V.length, ix ≠ iy := by
              by_cases h0 : ix = ⟨0, hVpos⟩
              · exact ⟨⟨1, by omega⟩, by intro h; rw [h0] at h; simp at h⟩
              · exact ⟨⟨0, hVpos⟩, h0⟩
            obtain ⟨iy, hne_xy⟩ := hx_ne
            have hboth : ∀ u v : Fin V.length,
                Relation.EqvGen (fun s t => ∃ f ∈ F, s = f.u ∧ t = f.v) u v →
                u ≠ v → V[u] ∈ vertices T₁ ∧ V[v] ∈ vertices T₁ := by
              intro u v huv
              induction huv with
              | rel s t hst =>
                obtain ⟨f, hf, rfl, rfl⟩ := hst
                intro _
                have hfT₁ : (V[f.u], V[f.v]) ∈ T₁ := List.mem_map_of_mem hf
                exact ⟨mem_vertices.mpr ⟨_, hfT₁, Or.inl rfl⟩,
                  mem_vertices.mpr ⟨_, hfT₁, Or.inr rfl⟩⟩
              | refl => intro h; exact absurd rfl h
              | symm _ _ _ ih' => intro h; exact (ih' h.symm).symm
              | trans s t u' _ _ ih1 ih2 =>
                intro hsu
                by_cases hst : s = t
                · exact hst ▸ ih2 (hst ▸ hsu)
                · by_cases htu : t = u'
                  · exact htu ▸ ih1 (htu ▸ hsu)
                  · exact ⟨(ih1 hst).1, (ih2 htu).2⟩
            have h1 := (hboth ix iy (hF_conn ix iy) hne_xy).1
            simpa [ix, List.getElem_idxOf] using h1
        have hcomp : (edgePartition F).numComponents = 1 := by
          rw [numComponents_edgePartition_eq_one_iff_connected]
          have : Nonempty (Fin V.length) := ⟨⟨0, hVpos⟩⟩
          exact ⟨fun a b => (rel_edgePartition_iff_reachable F a b).mp
            ((rel_edgePartition_iff_eqvGen F a b).mpr (hF_conn a b))⟩
        have hacyc := (isAcyclic_iff F).mp (kruskalEdges_isAcyclic es)
        refine ⟨fun a ha b hb => ?_, ?_⟩
        · have haV := hV_T₁_perm.subset ha
          have hbV := hV_T₁_perm.subset hb
          have h := hT₁_connV ⟨V.idxOf a, List.idxOf_lt_length_iff.mpr haV⟩
            ⟨V.idxOf b, List.idxOf_lt_length_iff.mpr hbV⟩
          simpa [List.getElem_idxOf] using h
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
