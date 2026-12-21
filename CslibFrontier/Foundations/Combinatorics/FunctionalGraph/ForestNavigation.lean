/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.CheckpointForest
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.ForestIntervals
public import Mathlib.Order.WellFounded

/-!
# Navigation through a compressed checkpoint forest

For a transient target `y`, an anchor `a` (`ForestAnchor f H L y a`) is either `y` itself when
`y ∈ forestMarks f H`, or the lower endpoint `a` of a compressed edge `IsForestEdge f H a d` of
length `d ≤ 2 * L` whose last-predecessor key `f^[d - 1] a` is reached from `y` within `k ≤ 2 * L`
steps while `transientDepth f y ≤ transientDepth f a`. On `checkpointHull f H`, every vertex has a
unique anchor (`exists_forest_anchor`, `forestAnchor_unique`), and any mark reaching `y` must pass
through `a` (`forest_anchor_contains`).

Combining a short `2 * L`-step prefix check from `x`, a selected prefix mark `h ∈ forestMarks f H`
(sound and complete for hitting `H` within `< 2 * L` steps), an anchor `a` for `y` with a short
`2 * L`-step verification prefix from `a` to `y`, and subtree interval containment
`low a ≤ low h ∧ low h ≤ high a` yields an exact characterization of reachability `∃ t, f^[t] x = y`
(`forest_navigation_spec`).

`ForestEdgeTable` packages the compressed edges of all non-root marks into a finite table of at
most `(forestMarks f H).card` entries with injective last-predecessor keys (`key_injective`),
characterizing `ForestAnchor` by key lookup and depth comparison (`ForestEdgeTable.anchor_iff`).

## Main definitions

* `Cslib.FunctionalGraph.ForestAnchor`: candidate lower endpoint for a target `y`, obtained either
  as a mark `y ∈ forestMarks f H` or via a depth-filtered last-predecessor key of a short
  compressed edge.
* `Cslib.FunctionalGraph.ForestEdgeTable`: finite table storing one short compressed edge per
  non-root mark in `forestMarks f H`.
* `Cslib.FunctionalGraph.ForestEdgeTable.key`: the last predecessor `f^[length j - 1] (start j)` of
  the `j`-th compressed edge.
* `Cslib.FunctionalGraph.ForestDuality.iter`, `FPath`, `Covers`, `Packing`, `Acyclic`: partial
  iteration, directed paths, hitting sets, disjoint packings, and acyclicity in in-forests.

## Main results

* `Cslib.FunctionalGraph.exists_forest_anchor`: every state in `checkpointHull f H` has an anchor.
* `Cslib.FunctionalGraph.forestAnchor_unique`: the anchor of any state in `checkpointHull f H` is
  unique.
* `Cslib.FunctionalGraph.forest_anchor_contains`: on `checkpointHull f H`, an anchor is a mark
  reaching `y` in at most `2 * L` steps through which every mark reaching `y` must pass.
* `Cslib.FunctionalGraph.forest_navigation_spec`: exact transient reachability via two selected
  records, interval labels, and short orbit prefixes.
* `Cslib.FunctionalGraph.exists_forest_edge_table`: existence of `ForestEdgeTable f H L`.
* `Cslib.FunctionalGraph.ForestEdgeTable.key_injective`: the last-predecessor keys of the table
  are pairwise distinct.
* `Cslib.FunctionalGraph.ForestEdgeTable.anchor_iff`: characterization of `ForestAnchor` via table
  keys.
* `Cslib.FunctionalGraph.ForestDuality.packing_card_le_cover`,
  `Cslib.FunctionalGraph.ForestDuality.exists_cover_packing`,
  `Cslib.FunctionalGraph.ForestDuality.forest_duality`: weak, strong, and combined min-max duality
  for required paths in in-forests.

## References

* Adapted from lean/Proofs/{ForestNavigation,ForestDuality}.lean in
  [S. Schlesinger,
  *Square-root circuit bounds for iterated functions*][Schlesinger2026IteratedFunctions].
-/

@[expose] public section

namespace Cslib.FunctionalGraph

universe u
variable {α : Type u} [Finite α] (f : α → α) (H : Finset α) (L : ℕ)

/-- A candidate lower endpoint obtained from a marked target or a depth-filtered edge key. -/
def ForestAnchor (y a : α) : Prop :=
  (y ∈ forestMarks f H ∧ a = y) ∨
    ∃ d k, IsForestEdge f H a d ∧ d ≤ 2 * L ∧ k ≤ 2 * L ∧
      transientDepth f y ≤ transientDepth f a ∧ f^[k] y = f^[d - 1] a

/-- If every orbit repeats among its first `L` states or meets `H` within `2 * L` steps, every
state of `checkpointHull f H` has an anchor. -/
theorem exists_forest_anchor (hL : 0 < L)
    (hcover : ∀ x, Repeats f x L ∨ ∃ t < 2 * L, f^[t] x ∈ H)
    {y : α} (hy : y ∈ checkpointHull f H) : ∃ a, ForestAnchor f H L y a := by
  rcases forest_hull_partition f H hL hcover hy with hm | ⟨a, d, i, h⟩
  · exact ⟨y, Or.inl ⟨hm, rfl⟩⟩
  · obtain ⟨he, hd, hi, hiy⟩ := h
    exact ⟨a, Or.inr ⟨d, d - 1 - i, he, hd, by lia,
      hiy ▸ transientDepth_iterate f a i ▸ Nat.sub_le _ _,
      by rw [← hiy, ← Function.iterate_add_apply, show d - 1 - i + i = d - 1 by lia]⟩⟩

/-- Every state in `checkpointHull f H` has at most one anchor. -/
theorem forestAnchor_unique {y a₁ a₂ : α} (hy : y ∈ checkpointHull f H)
    (h₁ : ForestAnchor f H L y a₁) (h₂ : ForestAnchor f H L y a₂) : a₁ = a₂ := by
  have hmark {a : α} {d i : ℕ} (he : IsForestEdge f H a d) (hi : i < d)
      (hiy : f^[i] a = y) (hm : y ∈ forestMarks f H) : a = y :=
    i.eq_zero_or_pos.elim (fun h0 => by simpa [h0] using hiy)
      fun hp => (he.interior i hp hi (hiy ▸ hm)).elim
  rcases h₁ with ⟨hm, rfl⟩ | ⟨_, _, he₁, h₁'⟩
  · rcases h₂ with ⟨_, rfl⟩ | ⟨_, _, he₂, h₂'⟩
    · rfl
    · obtain ⟨_, _, hd₂, hk₂⟩ := h₂'
      obtain ⟨i, hi, hiy⟩ := forest_segment_contains_of_depth f H he₂ hy hd₂ hk₂
      exact (hmark he₂ hi hiy hm).symm
  · obtain ⟨_, _, hd₁, hk₁⟩ := h₁'
    obtain ⟨i₁, hi₁, hiy₁⟩ := forest_segment_contains_of_depth f H he₁ hy hd₁ hk₁
    rcases h₂ with ⟨hm₂, rfl⟩ | ⟨_, _, he₂, h₂'⟩
    · exact hmark he₁ hi₁ hiy₁ hm₂
    · obtain ⟨_, _, hd₂, hk₂⟩ := h₂'
      obtain ⟨i₂, hi₂, hiy₂⟩ := forest_segment_contains_of_depth f H he₂ hy hd₂ hk₂
      exact (forest_edge_interior_inj f H he₁ he₂ hi₁ hi₂ (hiy₁.trans hiy₂.symm)).1

/-- All eligible keys are safe on hull points; selection need not choose the first key. -/
theorem forest_anchor_contains {y a : α} (hy : y ∈ checkpointHull f H)
    (ha : ForestAnchor f H L y a) :
    a ∈ forestMarks f H ∧ (∃ i ≤ 2 * L, f^[i] a = y) ∧
      ∀ h ∈ forestMarks f H, (∃ t, f^[t] h = y) → ∃ t, f^[t] h = a := by
  rcases ha with ⟨hm, rfl⟩ | ⟨d, k, hedge, hrest⟩
  · exact ⟨hm, ⟨0, Nat.zero_le _, rfl⟩, fun _ _ hr => hr⟩
  · obtain ⟨hd, _, hdepth, he⟩ := hrest
    obtain ⟨i, hi, hiy⟩ := forest_segment_contains_of_depth f H hedge hy hdepth he
    exact ⟨hedge.start_mem, ⟨i, hi.le.trans hd, hiy⟩, fun h hh ⟨t, ht⟩ =>
      forest_reaches_through_edge f H hedge hh hi (ht.trans hiy.symm)⟩

omit [Finite α] in
/-- A target beyond a prefix remains reachable from every state in that prefix. -/
private theorem reaches_from_prefix {x y h : α} (hr : ∃ t, f^[t] x = y)
    (hfar : ∀ i ≤ 2 * L, f^[i] x ≠ y) (hp : ∃ d ≤ 2 * L, f^[d] x = h) :
    ∃ t, f^[t] h = y := by
  obtain ⟨t, ht⟩ := hr
  obtain ⟨d, hd, rfl⟩ := hp
  have hgt : 2 * L < t := not_le.mp fun h => hfar t h ht
  exact ⟨t - d, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by lia)]; exact ht⟩

/-- Exact transient reachability using two selected records and one verification prefix. -/
theorem forest_navigation_spec (hL : 0 < L)
    (hcover : ∀ x, Repeats f x L ∨ ∃ t < 2 * L, f^[t] x ∈ H)
    (low high : α → Fin (Nat.card α))
    (hinterval : ∀ x y, (low y ≤ low x ∧ low x ≤ high y) ↔
      ∃ t ≤ transientDepth f x, f^[t] x = y)
    (x y h a : α) (hy : 0 < transientDepth f y)
    (foundH foundA : Bool)
    (hHsound : foundH = true → h ∈ forestMarks f H ∧ ∃ d ≤ 2 * L, f^[d] x = h)
    (hHcomplete : (∃ d ≤ 2 * L, f^[d] x ∈ forestMarks f H) → foundH = true)
    (hAsound : foundA = true → ForestAnchor f H L y a)
    (hAcomplete : (∃ b, ForestAnchor f H L y b) → foundA = true) :
    (∃ t, f^[t] x = y) ↔ (∃ i ≤ 2 * L, f^[i] x = y) ∨
      (foundH = true ∧ foundA = true ∧ (∃ i ≤ 2 * L, f^[i] a = y) ∧
        low a ≤ low h ∧ low h ≤ high a) := by
  refine ⟨fun hr => ?_, ?_⟩
  · by_cases hshort : ∃ i ≤ 2 * L, f^[i] x = y
    · exact .inl hshort
    have hfar : ∀ i ≤ 2 * L, f^[i] x ≠ y := fun i hi he => hshort ⟨i, hi, he⟩
    obtain ⟨d, hd, hmem, _⟩ := checkpoint_before_distant_target f H hcover hy hr hfar
    have hfound := hHcomplete ⟨d, hd.le, subset_forestMarks f H hmem⟩
    obtain ⟨hh, hprefix⟩ := hHsound hfound
    have hreach := reaches_from_prefix f L hr hfar hprefix
    have hyS := forest_transient_reachable_mem f H (forestMarks_subset_hull f H hh) hy hreach
    have hafound := hAcomplete (exists_forest_anchor f H L hL hcover hyS)
    obtain ⟨_, ⟨i, hiL, hiy⟩, hthrough⟩ := forest_anchor_contains f H L hyS (hAsound hafound)
    obtain ⟨t, ht⟩ := hthrough h hh hreach
    have := hiy ▸ transientDepth_iterate f a i
    have := ht ▸ transientDepth_iterate f h t
    exact .inr ⟨hfound, hafound, ⟨i, hiL, hiy⟩, (hinterval h a).mpr ⟨t, by lia, ht⟩⟩
  · rintro (⟨i, _, hi⟩ | ⟨hfound, _, hi, hlo, hhi⟩)
    · exact ⟨i, hi⟩
    · obtain ⟨i, _, hi⟩ := hi
      obtain ⟨_, d, _, hd⟩ := hHsound hfound
      obtain ⟨t, _, ht⟩ := (hinterval h a).mp ⟨hlo, hhi⟩
      exact ⟨i + t + d, by rw [Function.iterate_add_apply, hd, Function.iterate_add_apply, ht, hi]⟩

/-- The finite table stores one short edge for each nonroot marked vertex. -/
structure ForestEdgeTable where
  /-- Number of stored compressed edges. -/
  count : ℕ
  /-- Lower marked endpoint of each compressed edge. -/
  start : Fin count → α
  /-- Step length of each compressed edge. -/
  length : Fin count → ℕ
  /-- Every entry is a valid compressed edge. -/
  edge : ∀ j, IsForestEdge f H (start j) (length j)
  /-- Every compressed edge has length at most `2 * L`. -/
  short : ∀ j, length j ≤ 2 * L
  /-- Lower endpoints are pairwise distinct. -/
  start_injective : Function.Injective start
  /-- Every non-root mark in `forestMarks f H` appears in the table. -/
  complete : ∀ a ∈ forestMarks f H, 0 < transientDepth f a → ∃ j, start j = a
  /-- The number of edges is at most `(forestMarks f H).card`. -/
  card_le : count ≤ (forestMarks f H).card

/-- If every orbit repeats among its first `L` states or meets `H` within `2 * L` steps, a table
of short compressed edges for the non-root marks exists. -/
theorem exists_forest_edge_table (hL : 0 < L)
    (hcover : ∀ x, Repeats f x L ∨ ∃ t < 2 * L, f^[t] x ∈ H) :
    Nonempty (ForestEdgeTable f H L) := by
  classical
  let S := (forestMarks f H).filter fun a => 0 < transientDepth f a
  choose length hs he using fun j : Fin S.card =>
    have hj := Finset.mem_filter.mp (S.equivFin.symm j).property
    exists_short_forest_edge f H hL hcover hj.1 hj.2
  exact ⟨⟨S.card, fun j => (S.equivFin.symm j).val, length, he, hs,
    fun _ _ hij => S.equivFin.symm.injective (Subtype.ext hij),
    fun a ha hd => ⟨S.equivFin ⟨a, Finset.mem_filter.mpr ⟨ha, hd⟩⟩, by simp⟩,
    Finset.card_le_card (Finset.filter_subset _ _)⟩⟩

namespace ForestEdgeTable

variable {f H L} (table : ForestEdgeTable f H L)

/-- The last predecessor before the upper endpoint of the `j`-th compressed edge. -/
def key (j : Fin table.count) : α := f^[table.length j - 1] (table.start j)

/-- Distinct table entries have distinct last-predecessor keys. -/
theorem key_injective : Function.Injective table.key := fun i j he =>
  table.start_injective (forest_edge_last_injective f H (table.edge i) (table.edge j) he).1

/-- The edge dictionary and the depth filter characterize exactly the edge-anchor candidates. -/
theorem anchor_iff (y a : α) : ForestAnchor f H L y a ↔
    (y ∈ forestMarks f H ∧ a = y) ∨ ∃ j k, table.start j = a ∧ k ≤ 2 * L ∧
      transientDepth f y ≤ transientDepth f a ∧ f^[k] y = table.key j := by
  refine ⟨?_, ?_⟩
  · rintro (hm | ⟨d, k, hedge, hrest⟩)
    · exact .inl hm
    · obtain ⟨_, hk, hdepth, he⟩ := hrest
      obtain ⟨j, hj⟩ := table.complete a hedge.start_mem (hedge.pos.trans_le hedge.le_depth)
      exact .inr ⟨j, k, hj, hk, hdepth,
        by simpa only [key, hj, hedge.unique f H (hj ▸ table.edge j)] using he⟩
  · rintro (hm | ⟨j, k, rfl, hrest⟩)
    · exact .inl hm
    · obtain ⟨hk, hdepth, he⟩ := hrest
      exact .inr ⟨table.length j, k, table.edge j, table.short j, hk, hdepth, he⟩

end ForestEdgeTable

end Cslib.FunctionalGraph

/-! ### Min-max duality for required paths in in-forests -/

namespace Cslib.FunctionalGraph.ForestDuality

universe u
variable {α : Type u} (σ : α → Option α)

/-- Partial iteration of the successor map: `iter σ k u` is the `k`-th successor of `u`. -/
def iter : ℕ → α → Option α
  | 0, u => some u
  | k + 1, u => (iter k u).bind σ

/-- Iterating `a + c` times is iterating `a` times and then, if defined, `c` more times. -/
theorem iter_add (a c : ℕ) (u : α) : iter σ (a + c) u = (iter σ a u).bind (iter σ c) := by
  induction c with
  | zero => cases iter σ a u <;> rfl
  | succ c ih =>
    have h : (iter σ (a + c) u).bind σ = (iter σ a u).bind fun x => (iter σ c x).bind σ := by
      rw [ih]
      cases iter σ a u <;> rfl
    exact h

private theorem iter_add_of_eq {a : ℕ} {u w : α} (h : iter σ a u = some w) (c : ℕ) :
    iter σ (a + c) u = iter σ c w :=
  (iter_add σ a c u).trans (h ▸ rfl)

/-- A directed path in an in-forest, specified by its starting vertex and its number of
vertices. -/
structure FPath (α : Type u) where
  /-- The first vertex of the path. -/
  start : α
  /-- The number of vertices on the path. -/
  len : ℕ
  deriving DecidableEq

variable {σ}

/-- Vertex membership: `v` is one of the first `len` partial iterates from `start`. -/
def FPath.Mem (p : FPath α) (v : α) : Prop :=
  ∃ k < p.len, iter σ k p.start = some v

/-- The path is nonempty and ends at `v`. -/
def FPath.End (p : FPath α) (v : α) : Prop :=
  0 < p.len ∧ iter σ (p.len - 1) p.start = some v

/-- The path is nonempty and its length is at least the requirement `r v` of its last vertex `v`. -/
def FPath.Required (r : α → ℕ) (p : FPath α) : Prop :=
  ∃ v, p.End (σ := σ) v ∧ r v ≤ p.len

/-- Every vertex of the path lies in `S`. -/
def FPath.Within (S : Finset α) (p : FPath α) : Prop :=
  ∀ v, p.Mem (σ := σ) v → v ∈ S

variable (σ)

/-- `H` meets every required path contained in `S`. -/
def Covers (r : α → ℕ) (S H : Finset α) : Prop :=
  ∀ p : FPath α, p.Required (σ := σ) r → p.Within (σ := σ) S → ∃ v ∈ H, p.Mem (σ := σ) v

/-- `P` is a family of pairwise vertex-disjoint required paths contained in `S`. -/
def Packing (r : α → ℕ) (S : Finset α) (P : Finset (FPath α)) : Prop :=
  (∀ p ∈ P, p.Required (σ := σ) r ∧ p.Within (σ := σ) S) ∧
    ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ v, p.Mem (σ := σ) v → ¬ q.Mem (σ := σ) v

/-- Acyclicity: no vertex is its own `k`-th successor for `k > 0`. -/
def Acyclic : Prop :=
  ∀ (v : α) (k : ℕ), 0 < k → iter σ k v ≠ some v

/-- **Weak duality.** Any family of pairwise disjoint required paths in `S` has cardinality at most
that of any hitting set for required paths in `S`. -/
theorem packing_card_le_cover {r : α → ℕ} {S H : Finset α}
    {P : Finset (FPath α)} (hP : Packing σ r S P) (hH : Covers σ r S H) :
    P.card ≤ H.card := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨p0, -⟩
  · simp
  have : Nonempty α := ⟨p0.start⟩
  choose! g hgH hgM using fun p (hp : p ∈ P) => hH p (hP.1 p hp).1 (hP.1 p hp).2
  exact Finset.card_le_card_of_injOn g (fun p hp => hgH p hp) fun p hp q hq he =>
    by_contra fun hne => hP.2 p hp q hq hne (g p) (hgM p hp) (he ▸ hgM q hq)

/-- `w` lies strictly before `v` along a directed path. -/
private def Before (w v : α) : Prop :=
  ∃ k, 0 < k ∧ iter σ k w = some v

private theorem before_wellFounded [Finite α] (hac : Acyclic σ) : WellFounded (Before σ) := by
  have : IsTrans α (Before σ) := ⟨fun _ _ _ ⟨k, hk, hab⟩ ⟨l, hl, hbc⟩ =>
    ⟨k + l, by omega, (iter_add_of_eq σ hab l).trans hbc⟩⟩
  have : Std.Irrefl (Before σ) := ⟨fun a ⟨k, hk, h⟩ => hac a k hk h⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- If a path `q` ending at `w` and a path `W` ending at `v` share a vertex `u`, then either `v`
belongs to `q` or `w` lies strictly before `v`. -/
private theorem shared_vertex {q W : FPath α} {u v w : α} (hqw : q.End (σ := σ) w)
    (hWv : W.End (σ := σ) v) (hqu : q.Mem (σ := σ) u) (hWu : W.Mem (σ := σ) u) :
    q.Mem (σ := σ) v ∨ Before σ w v := by
  obtain ⟨a, ha, hau⟩ := hqu
  obtain ⟨b, hb, hbu⟩ := hWu
  have hv : iter σ (W.len - 1 - b) u = some v := by
    rw [← iter_add_of_eq σ hbu, show b + (W.len - 1 - b) = W.len - 1 by omega]
    exact hWv.2
  have hw : iter σ (q.len - 1 - a) u = some w := by
    rw [← iter_add_of_eq σ hau, show a + (q.len - 1 - a) = q.len - 1 by omega]
    exact hqw.2
  by_cases hle : W.len - 1 - b ≤ q.len - 1 - a
  · exact .inl ⟨a + (W.len - 1 - b), by omega, (iter_add_of_eq σ hau _).trans hv⟩
  · refine .inr ⟨W.len - 1 - b - (q.len - 1 - a), by omega, ?_⟩
    rw [← iter_add_of_eq σ hw, show q.len - 1 - a + (W.len - 1 - b - (q.len - 1 - a)) =
      W.len - 1 - b by omega]
    exact hv

/-- **Strong duality.** On every finite vertex subset `S`, there exist a hitting set `H ⊆ S` and a
disjoint packing `P` of required paths in `S` with equal cardinality. -/
theorem exists_cover_packing [Finite α] (hac : Acyclic σ) (r : α → ℕ) :
    ∀ S : Finset α, ∃ H ⊆ S, ∃ P : Finset (FPath α),
      Covers σ r S H ∧ Packing σ r S P ∧ P.card = H.card := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  let E : Set α := {v | ∃ p : FPath α, p.Required (σ := σ) r ∧ p.Within (σ := σ) S ∧
    p.End (σ := σ) v}
  by_cases hE : ¬ E.Nonempty
  · exact ⟨∅, Finset.empty_subset _, ∅,
      fun p ⟨v, hv, hr⟩ hin => (hE ⟨v, p, ⟨v, hv, hr⟩, hin, hv⟩).elim, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨v, hEv, hmin⟩ := (before_wellFounded σ hac).has_min E (not_not.mp hE)
  obtain ⟨W, hWreq, hWin, hWv⟩ := hEv
  have hWv_mem : W.Mem (σ := σ) v := ⟨W.len - 1, by have := hWv.1; omega, hWv.2⟩
  have hvS : v ∈ S := hWin v hWv_mem
  obtain ⟨H', hH'S, P', hHP⟩ := ih (S.erase v) (Finset.erase_ssubset hvS)
  obtain ⟨hcov, hpack, hcard⟩ := hHP
  have avoid (q : FPath α) (hq : q ∈ P') (u : α) (hqu : q.Mem (σ := σ) u)
      (hWu : W.Mem (σ := σ) u) : False := by
    obtain ⟨⟨w, hqw, hrw⟩, hqin⟩ := hpack.1 q hq
    exact (shared_vertex σ hqw hWv hqu hWu).elim
      (fun hqv => Finset.notMem_erase v S (hqin v hqv)) fun hbef =>
        hmin w ⟨q, ⟨w, hqw, hrw⟩, fun x hx => Finset.mem_of_mem_erase (hqin x hx), hqw⟩ hbef
  refine ⟨insert v H', Finset.insert_subset hvS (hH'S.trans (Finset.erase_subset v S)),
    insert W P', fun q hqreq hqin => ?_, ⟨fun p hp => ?_, fun p hp q hq hne x hpx hqx => ?_⟩, ?_⟩
  · by_cases hqv : q.Mem (σ := σ) v
    · exact ⟨v, Finset.mem_insert_self v H', hqv⟩
    · obtain ⟨x, hx, hqx⟩ := hcov q hqreq fun x hx =>
        Finset.mem_erase.2 ⟨fun h => hqv (h ▸ hx), hqin x hx⟩
      exact ⟨x, Finset.mem_insert_of_mem hx, hqx⟩
  · exact (Finset.mem_insert.1 hp).elim (fun h => h ▸ ⟨hWreq, hWin⟩) fun hp =>
      ⟨(hpack.1 p hp).1, fun x hx => Finset.mem_of_mem_erase ((hpack.1 p hp).2 x hx)⟩
  · rcases Finset.mem_insert.1 hp with rfl | hpP <;> rcases Finset.mem_insert.1 hq with rfl | hqP
    · exact hne rfl
    · exact avoid q hqP x hqx hpx
    · exact avoid p hpP x hpx hqx
    · exact hpack.2 p hpP q hqP hne x hpx hqx
  · rw [Finset.card_insert_of_notMem fun hW => Finset.notMem_erase v S ((hpack.1 W hW).2 v hWv_mem),
      Finset.card_insert_of_notMem fun h => Finset.notMem_erase v S (hH'S h), hcard]

/-- **Min-max duality for required paths in an in-forest.** There exist a hitting set `H` and a
disjoint packing `P` of required paths in `S` with equal cardinality, every hitting set is at least
that large, and every disjoint packing is at most that large. -/
theorem forest_duality [Finite α] (hac : Acyclic σ) (r : α → ℕ)
    (S : Finset α) :
    ∃ H : Finset α, ∃ P : Finset (FPath α),
      Covers σ r S H ∧ Packing σ r S P ∧ P.card = H.card ∧
      (∀ H' : Finset α, Covers σ r S H' → H.card ≤ H'.card) ∧
      (∀ P' : Finset (FPath α), Packing σ r S P' → P'.card ≤ P.card) := by
  obtain ⟨H, -, P, hcov, hrest⟩ := exists_cover_packing σ hac r S
  obtain ⟨hpack, hcard⟩ := hrest
  exact ⟨H, P, hcov, hpack, hcard, fun _ hH' => hcard ▸ packing_card_le_cover σ hpack hH',
    fun _ hP' => hcard.symm ▸ packing_card_le_cover σ hP' hcov⟩

end Cslib.FunctionalGraph.ForestDuality
