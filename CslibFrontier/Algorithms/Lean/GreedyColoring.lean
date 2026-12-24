/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.FirstMissing
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PerfectElimination
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import CslibFrontier.Foundations.Data.List.LookupBEq

/-!
# Greedy coloring along a vertex order

`greedy adj order` colors the tail of `order` first and assigns its head the smallest natural
number absent from its later neighbors. Vertices outside the list retain color zero.
Boolean adjacency need agree with the graph only between listed vertices.
On any list the resulting coloring is proper on its induced subgraph (duplicate occurrences
reproduce the color of the last occurrence in the list). On a perfect elimination order, each
assigned color is smaller than the size of a clique contained in the list: the later neighbors of
that vertex, together with the vertex itself ([Penev2022, Lemmas 13.3.6 and 13.3.9, pp. 216, 218]).
Colors here start at zero rather than one.

## Main definitions

* `Cslib.Algorithms.Lean.GreedyColoring.greedy`: reverse-order greedy coloring.
* `Cslib.Algorithms.Lean.GreedyColoring.coloring`: the proper coloring on the listed vertices.

## Main results

* `Cslib.Algorithms.Lean.GreedyColoring.greedy_eq_zero_of_notMem`: vertices outside the list get
  color zero.
* `Cslib.Algorithms.Lean.GreedyColoring.greedy_eq_dedup`: duplicate earlier entries do not change
  the coloring.
* `Cslib.Algorithms.Lean.GreedyColoring.greedy_valid`: adjacent listed vertices receive distinct
  colors.
* `Cslib.Algorithms.Lean.GreedyColoring.exists_clique`: a clique certificate for each assigned
  color on a perfect elimination order.
* `Cslib.Algorithms.Lean.GreedyColoring.lt_of_coloring`: optimality against any proper coloring
  of the listed induced subgraph.
* `Cslib.Algorithms.Lean.GreedyColoring.lt_cliqueNum`: the finite ambient clique-number bound.

## References

* [I. Penev, *Combinatorics and Graph Theory 1 & 2*][Penev2022], §13.3.3, Lemmas 13.3.6 and
  13.3.9 (pp. 216, 218).
-/

public section

namespace Cslib.Algorithms.Lean.GreedyColoring

open Cslib.ForMathlib.SimpleGraph
open Cslib.ForMathlib.Finset (firstMissing firstMissing_lt firstMissing_notMem
  mem_of_lt_firstMissing)

variable {V : Type*} [DecidableEq V]

/-- Color from the end of `order` to its beginning, choosing the smallest unused neighbor
color at each vertex. Vertices outside `order` have color zero. The coloring table is
materialized in a single bottom-up pass; no running-time bound is proved. -/
@[expose] def greedy (adj : V → V → Bool) (order : List V) : V → ℕ :=
  let table : List (V × ℕ) :=
    order.reverse.foldl (init := []) fun acc v =>
      let seen := acc.foldl (init := Array.replicate (acc.length + 1) false) fun arr p =>
        if adj v p.1 then
          if h : p.2 < arr.size then arr.set p.2 true h else arr
        else arr
      let c := ((List.range (acc.length + 1)).find? fun i => !seen.getD i true).getD 0
      (v, c) :: acc.filter fun p => decide (p.1 ≠ v)
  fun v => (table.find? fun p => decide (p.1 = v)).elim 0 Prod.snd

omit [DecidableEq V] in
private theorem markSeen_spec (adj : V → V → Bool) (v : V) (acc : List (V × ℕ))
    (init : Array Bool) :
    let seen := acc.foldl (init := init) fun arr p =>
      if adj v p.1 then
        if h : p.2 < arr.size then arr.set p.2 true h else arr
      else arr
    seen.size = init.size ∧
      ∀ i < init.size,
        seen.getD i true =
          (init.getD i true || acc.any fun p => adj v p.1 && decide (p.2 = i)) := by
  induction acc generalizing init with
  | nil => exact ⟨rfl, fun _ _ => by simp⟩
  | cons p rest ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hadj hlt
    · obtain ⟨hsz, hget⟩ := ih (init.set p.2 true hlt)
      refine ⟨hsz.trans (Array.size_set _), fun i hi => ?_⟩
      rw [hget i (by simpa using hi), List.any_cons, hadj, Bool.true_and]
      by_cases heq : p.2 = i <;> simp [hi, heq]
    · exact ⟨(ih init).1, fun i hi => by
        rw [(ih init).2 i hi]; simp [hadj, show p.2 ≠ i by omega]⟩
    · exact ⟨(ih init).1, fun i hi => by rw [(ih init).2 i hi]; simp [hadj]⟩

omit [DecidableEq V] in
private theorem find?_markSeen_eq_firstMissing (adj : V → V → Bool) (v : V) (acc : List (V × ℕ)) :
    let seen := acc.foldl (init := Array.replicate (acc.length + 1) false) fun arr p =>
      if adj v p.1 then
        if h : p.2 < arr.size then arr.set p.2 true h else arr
      else arr
    let used : Finset ℕ := ((acc.filter fun p => adj v p.1).map Prod.snd).toFinset
    ((List.range (acc.length + 1)).find? fun i => !seen.getD i true).getD 0 =
      firstMissing used.card used := by
  intro seen used
  have hpred : ∀ i ∈ List.range (acc.length + 1), (!seen.getD i true) = decide (i ∉ used) := by
    intro i hi
    rw [(markSeen_spec adj v acc _).2 i (by simpa using List.mem_range.mp hi), Bool.eq_iff_iff]
    simp [Array.getD, List.mem_range.mp hi, used]
    grind
  have hfind : ∀ l : List ℕ, (∀ i ∈ l, (!seen.getD i true) = decide (i ∉ used)) →
      l.find? (fun i => !seen.getD i true) = l.find? (fun i => decide (i ∉ used)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.find?_cons, hl a List.mem_cons_self,
        ih fun i hi => hl i (List.mem_cons_of_mem _ hi)]
  rw [hfind _ hpred]
  change firstMissing acc.length used = firstMissing used.card used
  have hcard : used.card ≤ acc.length :=
    ((List.toFinset_card_le _).trans_eq (List.length_map _)).trans (List.length_filter_le _ _)
  exact Nat.le_antisymm
    (le_of_not_gt fun h => firstMissing_notMem le_rfl (mem_of_lt_firstMissing h))
    (le_of_not_gt fun h => firstMissing_notMem hcard (mem_of_lt_firstMissing h))

private theorem greedyTable_inv (adj : V → V → Bool) (order : List V) :
    let table : List (V × ℕ) :=
      order.reverse.foldl (init := []) fun acc v =>
        let seen := acc.foldl (init := Array.replicate (acc.length + 1) false) fun arr p =>
          if adj v p.1 then
            if h : p.2 < arr.size then arr.set p.2 true h else arr
          else arr
        let c := ((List.range (acc.length + 1)).find? fun i => !seen.getD i true).getD 0
        (v, c) :: acc.filter fun p => decide (p.1 ≠ v)
    (table.map Prod.fst).Nodup ∧ ∀ w, w ∈ table.map Prod.fst ↔ w ∈ order := by
  induction order with
  | nil => exact ⟨List.nodup_nil, by simp⟩
  | cons v rest ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.map_cons, List.nodup_cons]
    refine ⟨⟨by simp, (List.filter_sublist.map Prod.fst).nodup ih.1⟩, fun w => ?_⟩
    by_cases hwv : w = v <;> simp [hwv, ← ih.2 w]

/-- Recursive specification of `greedy`: prepending `v` updates `greedy adj order` at `v` to
the smallest natural number absent from the colors of `v`'s neighbors in `order`. -/
theorem greedy_cons (adj : V → V → Bool) (v : V) (order : List V) :
    let color := greedy adj order
    let used := (order.toFinset.filter fun w => adj v w).image color
    greedy adj (v :: order) = Function.update color v (firstMissing used.card used) := by
  have hinv := greedyTable_inv adj order
  extract_lets table at hinv
  obtain ⟨hnd, hmem⟩ := hinv
  have hval {p} (hp : p ∈ table) : greedy adj order p.1 = p.2 := by
    change (table.find? fun q => decide (q.1 = p.1)).elim 0 Prod.snd = p.2
    rw [List.find?_eq_some_of_nodup_map hnd hp]
    rfl
  have hused :
      (((table.filter fun p => adj v p.1).map Prod.snd).toFinset : Finset ℕ) =
        (order.toFinset.filter fun w => adj v w).image (greedy adj order) := by
    ext m
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_image,
      Finset.mem_filter]
    refine ⟨fun ⟨p, ⟨hp, ha⟩, hm⟩ => ⟨p.1, ⟨(hmem _).mp (List.mem_map.mpr ⟨p, hp, rfl⟩), ha⟩,
        (hval hp).trans hm⟩, fun ⟨w, ⟨hw, ha⟩, hm⟩ => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hmem _).mpr hw)
    exact ⟨p, ⟨hp, ha⟩, (hval hp).symm.trans hm⟩
  funext u
  conv_lhs => simp only [greedy, List.reverse_cons, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  rw [find?_markSeen_eq_firstMissing adj v table, hused]
  by_cases huv : u = v
  · subst huv
    simp only [Function.update_self, List.find?_cons, decide_true, Option.elim_some]
  · simp only [Function.update_of_ne huv, List.find?_cons, decide_eq_false (Ne.symm huv),
      List.find?_filter]
    refine congrArg (Option.elim · 0 Prod.snd) (congrArg (List.find? · table) ?_)
    funext p
    by_cases hpu : p.1 = u <;> simp [hpu, huv]

/-- Greedy coloring leaves vertices outside its input list at color zero. -/
theorem greedy_eq_zero_of_notMem {adj : V → V → Bool} {order : List V} {v : V}
    (hv : v ∉ order) : greedy adj order v = 0 := by
  induction order with
  | nil => rfl
  | cons w order ih =>
    rw [List.mem_cons, not_or] at hv
    simpa only [greedy_cons, Function.update_of_ne hv.1] using ih hv.2

variable {G : SimpleGraph V} {adj : V → V → Bool}

private theorem greedy_spec :
    ∀ {order : List V}, (∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v) →
      (∀ {u v}, u ∈ order → v ∈ order → G.Adj u v →
        greedy adj order u ≠ greedy adj order v) ∧
      (∀ {u m}, u ∈ order → m < greedy adj order u →
        ∃ w ∈ order, G.Adj u w ∧ greedy adj order w = m) ∧
      greedy adj order = greedy adj order.dedup
  | [], _ => ⟨by simp, by simp, rfl⟩
  | x :: order, hadj => by
    have hadj' : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v :=
      fun u hu v hv => hadj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    obtain ⟨ih_valid, ih_min, ih_dedup⟩ := greedy_spec hadj'
    let used := (order.toFinset.filter fun w => adj x w).image (greedy adj order)
    by_cases hx : x ∈ order
    · have hnot : greedy adj order x ∉ used := fun hmem => by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
        obtain ⟨hwo, haw⟩ := Finset.mem_filter.mp hw
        exact ih_valid (List.mem_toFinset.mp hwo) hx
          ((hadj' x hx w (List.mem_toFinset.mp hwo)).mp haw).symm heq
      have hmin : ∀ m < greedy adj order x, m ∈ used := fun m hm => by
        obtain ⟨w, hwo, hxw, heq⟩ := ih_min hx hm
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hwo, (hadj' x hx w hwo).mpr hxw⟩, heq⟩
      have hfirst : firstMissing used.card used = greedy adj order x := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact firstMissing_notMem le_rfl (hmin _ hlt)
        · exact hnot (mem_of_lt_firstMissing hlt)
      have hstep : greedy adj (x :: order) = greedy adj order := by
        rw [greedy_cons, hfirst, Function.update_eq_self]
      have hmem' {u} (hu : u ∈ x :: order) : u ∈ order :=
        (List.mem_cons.mp hu).elim (· ▸ hx) id
      refine ⟨fun hu hv huv => hstep ▸ ih_valid (hmem' hu) (hmem' hv) huv,
        fun hu hm => by
          obtain ⟨w, hwo, hxw, heq⟩ := ih_min (hmem' hu) (hstep ▸ hm)
          exact ⟨w, List.mem_cons_of_mem _ hwo, hxw, hstep.symm ▸ heq⟩,
        by rw [hstep, ih_dedup, List.dedup_cons_of_mem hx]⟩
    · have hself : greedy adj (x :: order) x = firstMissing used.card used := by
        rw [greedy_cons, Function.update_self]
      have hupd {v} (hv : v ∈ order) : greedy adj (x :: order) v = greedy adj order v := by
        rw [greedy_cons, Function.update_of_ne (show v ≠ x from fun h => hx (h ▸ hv))]
      have hnew_ne {v} (hv : v ∈ order) (hxv : G.Adj x v) :
          firstMissing used.card used ≠ greedy adj order v := fun heq =>
        firstMissing_notMem (used := used) le_rfl (heq ▸ Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,
            (hadj x List.mem_cons_self v (List.mem_cons_of_mem _ hv)).mpr hxv⟩, rfl⟩)
      refine ⟨?_, ?_, ?_⟩
      · intro u v hu hv huv
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact (G.ne_of_adj huv rfl).elim
        · exact hself ▸ hupd hv' ▸ hnew_ne hv' huv
        · exact hupd hu' ▸ hself ▸ (hnew_ne hu' huv.symm).symm
        · exact hupd hu' ▸ hupd hv' ▸ ih_valid hu' hv' huv
      · intro u m hu hm
        rcases List.mem_cons.mp hu with rfl | hu
        · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (mem_of_lt_firstMissing (hself ▸ hm))
          obtain ⟨hwo, haw⟩ := Finset.mem_filter.mp hw
          have hwm := List.mem_toFinset.mp hwo
          exact ⟨w, List.mem_cons_of_mem _ hwm,
            (hadj u List.mem_cons_self w (List.mem_cons_of_mem _ hwm)).mp haw,
            (hupd hwm).trans heq⟩
        · obtain ⟨w, hwo, huw, heq⟩ := ih_min hu (hupd hu ▸ hm)
          exact ⟨w, List.mem_cons_of_mem _ hwo, huw, (hupd hwo).trans heq⟩
      · rw [List.dedup_cons_of_notMem hx]
        simp only [greedy_cons, ← ih_dedup, List.toFinset_dedup]

/-- Earlier duplicate occurrences in `order` do not change the greedy coloring. -/
theorem greedy_eq_dedup {order : List V}
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v) :
    greedy adj order = greedy adj order.dedup :=
  (greedy_spec hadj).2.2

/-- Adjacent vertices in `order` receive distinct colors, without requiring distinctness. -/
theorem greedy_valid {order : List V}
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v)
    {u v : V} (hu : u ∈ order) (hv : v ∈ order) (huv : G.Adj u v) :
    greedy adj order u ≠ greedy adj order v :=
  (greedy_spec hadj).1 hu hv huv

/-- The greedy algorithm gives a proper coloring of the subgraph induced by any vertex list;
neither distinctness nor a perfect elimination order is required for properness. -/
@[expose] def coloring (order : List V)
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v) :
    (G.induce {v | v ∈ order}).Coloring ℕ :=
  SimpleGraph.Coloring.mk (fun v => greedy adj order v)
    (fun {u v} huv => greedy_valid hadj u.property v.property huv)

/-- On a perfect elimination order, every assigned color is smaller than the size of a
clique contained in the listed vertices. -/
theorem exists_clique {order : List V}
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v)
    (horder : IsPerfectEliminationOrder G order) {v : V} (hv : v ∈ order) :
    ∃ s : Finset V, (∀ w ∈ s, w ∈ order) ∧ G.IsClique s ∧ greedy adj order v < s.card := by
  induction order with
  | nil => simp at hv
  | cons w order ih =>
    obtain ⟨hw, -⟩ := List.nodup_cons.mp horder.nodup
    rcases List.mem_cons.mp hv with rfl | hv
    · let neighbors := order.toFinset.filter fun u => adj v u
      have hnv : v ∉ neighbors := fun h => hw (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      have hn (u) : u ∈ neighbors ↔ u ∈ order ∧ G.Adj v u := by
        simp only [neighbors, Finset.mem_filter, List.mem_toFinset]
        exact and_congr_right fun hu =>
          hadj v List.mem_cons_self u (List.mem_cons_of_mem _ hu)
      refine ⟨insert v neighbors, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((hn u).mp hu).1
      · rw [Finset.coe_insert]
        apply SimpleGraph.IsClique.insert
        · intro a ha b hb hab
          exact horder.adj_of_cons ((hn a).mp ha).1 ((hn b).mp hb).1 hab
            ((hn a).mp ha).2 ((hn b).mp hb).2
        · intro u hu _
          exact ((hn u).mp hu).2
      · rw [Finset.card_insert_of_notMem hnv, greedy_cons, Function.update_self]
        exact (firstMissing_lt _ _).trans_le
          (Nat.add_le_add_right Finset.card_image_le 1)
    · obtain ⟨s, hs, hc, hbound⟩ := ih
        (fun u hu v hv => hadj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
        horder.of_cons hv
      refine ⟨s, fun u hu => List.mem_cons_of_mem _ (hs u hu), hc, ?_⟩
      simpa only [greedy_cons, Function.update_of_ne (show v ≠ w from fun h => hw (h ▸ hv))]
        using hbound

/-- Greedy coloring along a perfect elimination order uses fewer than `k` at every listed
vertex whenever the induced subgraph admits a proper coloring with `k` colors. -/
theorem lt_of_coloring {order : List V}
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v)
    (horder : IsPerfectEliminationOrder G order) {k : ℕ}
    (c : (G.induce {v | v ∈ order}).Coloring (Fin k)) {v : V} (hv : v ∈ order) :
    greedy adj order v < k := by
  obtain ⟨s, hs, hc, hbound⟩ := exists_clique hadj horder hv
  have hcard : s.card ≤ k := by
    simpa using c.colorable.card_le_of_pairwise_adj (fun w : s => ⟨w, hs w w.property⟩)
      fun a b hab => hc a.property b.property (Subtype.coe_ne_coe.mpr hab)
  exact hbound.trans_le hcard

/-- On a finite ambient graph, greedy coloring along a perfect elimination order is bounded
by the graph's clique number, even for vertices outside the order. -/
theorem lt_cliqueNum [Finite V] {order : List V}
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v)
    (horder : IsPerfectEliminationOrder G order) (v : V) :
    greedy adj order v < G.cliqueNum := by
  by_cases hv : v ∈ order
  · obtain ⟨s, -, hc, hbound⟩ := exists_clique hadj horder hv
    exact hbound.trans_le hc.card_le_cliqueNum
  · rw [greedy_eq_zero_of_notMem hv]
    exact lt_of_lt_of_le Nat.zero_lt_one (by
      simpa using (show G.IsClique ({v} : Finset V) by simp).card_le_cliqueNum)

/- Positive witnesses: `K_12` reverse-order coloring evaluates via the materialized table,
unlisted vertices keep color zero, and duplicate graph inputs match `order.dedup`. -/
private example :
    let kAdj : ℕ → ℕ → Bool := fun u v => u != v
    greedy kAdj (List.range 12) 0 = 11 ∧
      (List.range 12).map (greedy kAdj (List.range 12)) = (List.range 12).reverse ∧
      greedy (fun _ _ : ℕ => true) [] 0 = 0 ∧
      greedy kAdj [0, 1, 2] 5 = 0 ∧
      (List.range 3).map (greedy kAdj [0, 1, 0, 2]) =
        (List.range 3).map (greedy kAdj [0, 1, 0, 2].dedup) := by
  decide

/- Negative and boundary witnesses:
1. A self-loop violates the simple-graph `hadj` premise of `greedy_eq_dedup`, making
   `greedy adj [1, 0, 1] 1 = 1 ≠ 0 = greedy adj [1, 0, 1].dedup 1`, and overwriting vertex `1`
   removes the stale `(1, 0)` entry so vertex `2` adjacent only to `1` gets color `0`, not `2`.
2. On the 4-vertex path `0 - 1 - 2 - 3` (2-colorable), the non-PEO order `[2, 1, 3, 0]` assigns
   vertex `2` color `2`, refuting `greedy adj order v < 2` without `IsPerfectEliminationOrder`. -/
private example :
    let loopAdj : ℕ → ℕ → Bool := fun u v => (u == 1 && v == 1) || (u == 2 && v == 1)
    let p4Adj : ℕ → ℕ → Bool := fun u v =>
      (u == 0 && v == 1) || (u == 1 && v == 0) ||
      (u == 1 && v == 2) || (u == 2 && v == 1) ||
      (u == 2 && v == 3) || (u == 3 && v == 2)
    greedy loopAdj [1, 0, 1] 1 = 1 ∧
      greedy loopAdj [1, 0, 1].dedup 1 = 0 ∧
      greedy loopAdj [1, 0, 1] ≠ greedy loopAdj [1, 0, 1].dedup ∧
      greedy loopAdj [2, 1, 0, 1] 2 = 0 ∧
      ¬greedy p4Adj [2, 1, 3, 0] 2 < 2 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro h
  have h1 := congrFun h 1
  revert h1
  decide

end Cslib.Algorithms.Lean.GreedyColoring
