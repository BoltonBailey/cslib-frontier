/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation.Defs
import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation.Visit
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
# Structural scan, settle, and step lemmas for label propagation

This module proves the operational, length, lookup, and potential-decrease lemmas for `scan`,
`settle`, `step`, `run`, and `adj` used by both the completeness proof in `Propagation` and the
Word-RAM cost analysis in `PropagationTime`. It imports `Propagation.Visit` privately so that
internal search-progress predicates do not leak into its public interface.

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.scan_nil`, `scan_cons`, `comp_scan_cons`,
  `length_scan`, `length_iterate_scan`, `wpot_scan_add_le`, `potential_start`,
  `iterate_scan_eq_nil`: stack scanning, weighted-potential decrease, and stack termination.
* `Cslib.Complexity.UniqueGames.Propagation.settle_get`, `settle_length`, `settle_isSome`,
  `unvisited_settle`, `settle_get_none`: lookup and preservation properties of `settle`.
* `Cslib.Complexity.UniqueGames.Propagation.step_src`, `length_step`, `foldl_step_isSome`,
  `length_run_table`, `sum_length_adj_le`: outer-step and incidence-list bounds.
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded

/-! ## Scanning the stack -/

section Scan

variable {α : Type} [DecidableEq α]

/-- Scanning an empty stack does nothing. -/
theorem scan_nil (labels : List α) (g : Graph (α → α)) {S : State α} (h : S.stack = []) :
    scan labels g S = S := by
  unfold scan; rw [h]

/-- Scanning pops the top slot and visits its incident edges. -/
theorem scan_cons (labels : List α) (g : Graph (α → α)) {S : State α} {u : ℕ}
    {rest : List ℕ} (h : S.stack = u :: rest) :
    scan labels g S =
      (adj g u).foldl (visit labels) { S with stack := rest, comp := u :: S.comp } := by
  unfold scan; rw [h]

/-- Scanning a non-empty stack prepends the popped slot to `comp`. -/
theorem comp_scan_cons (labels : List α) (g : Graph (α → α)) {S : State α} {u : ℕ}
    {rest : List ℕ} (h : S.stack = u :: rest) :
    (scan labels g S).comp = u :: S.comp := by
  rw [scan_cons labels g h, foldl_visit_comp]

/-- Scanning keeps the number of slots. -/
theorem length_scan (labels : List α) (g : Graph (α → α)) (S : State α) :
    (scan labels g S).table.length = S.table.length := by
  unfold scan
  split <;> first | rfl | exact foldl_visit_length _ _ _

private theorem get_scan (labels : List α) (g : Graph (α → α)) {S : State α} {v : ℕ}
    {f : α → α} (hv : S.get v = some f) : (scan labels g S).get v = some f := by
  unfold scan
  split <;> first | exact hv | exact foldl_visit_get labels _ hv

/-- Repeated scanning keeps the number of slots. -/
theorem length_iterate_scan (labels : List α) (g : Graph (α → α)) (k : ℕ) (S : State α) :
    ((scan labels g)^[k] S).table.length = S.table.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', length_scan, ih]

/-- Repeated scanning keeps the stored tables. -/
private theorem get_iterate_scan (labels : List α) (g : Graph (α → α)) (k : ℕ) {S : State α} {v : ℕ}
    {f : α → α} (hv : S.get v = some f) : ((scan labels g)^[k] S).get v = some f := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact get_scan labels g ih

omit [DecidableEq α] in
/-- For any bound `n ≥ slots g`, the incident edges of any slot have endpoints below `n`. -/
theorem adj_bounds {g : Graph (α → α)} {n : ℕ} (hlen : slots g ≤ n)
    (u : ℕ) : ∀ e ∈ adj g u, e.src < n ∧ e.dst < n := fun _ he =>
  ⟨(src_lt_slots (mem_adj.1 he).1).trans_le hlen,
    (dst_lt_slots (mem_adj.1 he).1).trans_le hlen⟩

/-- Scanning a non-empty stack decreases every weighted potential by at least the popped slot's
weight. -/
theorem wpot_scan_add_le (labels : List α) (g : Graph (α → α)) {S : State α} {u : ℕ}
    {rest : List ℕ} (hlen : slots g ≤ S.table.length) (h : S.stack = u :: rest) (w : ℕ → ℕ) :
    (scan labels g S).wpot w + w u ≤ S.wpot w := by
  rw [scan_cons labels g h]
  have hw := (foldl_visit_step labels (adj g u)
    (S := { S with stack := rest, comp := u :: S.comp }) (adj_bounds hlen u)).wpot w
  change _ ≤ ∑ v ∈ S.unvisited, w v + (rest.map w).sum at hw
  have hS : S.wpot w = ∑ v ∈ S.unvisited, w v + (w u + (rest.map w).sum) := by
    rw [State.wpot, h, List.map_cons, List.sum_cons]
  omega

private theorem potential_scan (labels : List α) (g : Graph (α → α)) {S : State α}
    (hlen : slots g ≤ S.table.length) (hne : S.stack ≠ []) :
    (scan labels g S).potential < S.potential := by
  obtain ⟨u, rest, hst⟩ := List.exists_cons_of_ne_nil hne
  have h := wpot_scan_add_le labels g hlen hst fun _ => 1
  simp only [State.wpot_one] at h
  omega

private theorem iterate_scan_stack (labels : List α) (g : Graph (α → α)) {S : State α}
    (hlen : slots g ≤ S.table.length) (k : ℕ) :
    ((scan labels g)^[k] S).stack = [] ∨ ((scan labels g)^[k] S).potential + k ≤ S.potential := by
  induction k with
  | zero => exact Or.inr le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hne : ((scan labels g)^[k] S).stack = []
    · left; rw [scan_nil labels g hne]; exact hne
    · right
      have hk := ih.resolve_left hne
      have := potential_scan labels g (by rw [length_iterate_scan]; exact hlen) hne
      omega

omit [DecidableEq α] in
/-- Starting a component at an in-range slot gives potential at most `S.table.length`. -/
theorem potential_start {S : State α} {s : ℕ} (hs : s < S.table.length) :
    (start S s).potential ≤ S.table.length := by
  have hself : (start S s).get s = some id := getD_set_self hs
  have hlt : (start S s).unvisited ⊂ Finset.range S.table.length :=
    (Finset.ssubset_iff_of_subset fun v hv => by
      simp only [State.unvisited, Finset.mem_filter, start, List.length_set] at hv
      exact hv.1).2 ⟨s, Finset.mem_range.2 hs, by simp [State.unvisited, hself]⟩
  exact Nat.le_trans (Finset.card_lt_card hlt) (Finset.card_range _).le

/-- Iterating `scan` at least `S.potential` times empties the stack. -/
theorem iterate_scan_eq_nil (labels : List α) (g : Graph (α → α)) {S : State α}
    (hlen : slots g ≤ S.table.length) {k : ℕ} (hk : S.potential ≤ k) :
    ((scan labels g)^[k] S).stack = [] := by
  rcases iterate_scan_stack labels g hlen k with h | h
  · exact h
  · have h0 : ((scan labels g)^[k] S).potential = 0 := by omega
    exact List.length_eq_zero_iff.1 (by unfold State.potential at h0; omega)

end Scan

/-! ## Settling, outer steps, and incidence sums -/

section SettleAndStep

variable {α : Type}

private theorem foldl_freeze_get (c : α) (l : List ℕ) (t : List (Option (α → α))) (v : ℕ) :
    (l.foldl (fun t w => t.set w (freeze c (t.getD w none))) t).getD v none =
      if v ∈ l then freeze c (t.getD v none) else t.getD v none := by
  induction l generalizing t with
  | nil => simp
  | cons w l ih =>
    rw [List.foldl_cons, ih]
    rcases eq_or_ne w v with rfl | hvw
    · by_cases hlt : w < t.length
      · rw [getD_set_self hlt]
        cases t.getD w none <;> split_ifs <;> simp_all [freeze]
      · rw [List.set_eq_of_length_le (by omega), List.getD_eq_default _ _ (by omega)]
        split_ifs <;> rfl
    · rw [getD_set_ne hvw]
      simp [Ne.symm hvw]

private theorem foldl_freeze_length (c : α) (l : List ℕ) (t : List (Option (α → α))) :
    (l.foldl (fun t w => t.set w (freeze c (t.getD w none))) t).length = t.length :=
  l.foldlRecOn (motive := fun t' : List (Option (α → α)) => t'.length = t.length) _ rfl
    fun _ ht _ _ => List.length_set.trans ht

/-- Settling freezes exactly the tables of the component. -/
theorem settle_get [Inhabited α] (labels : List α) (S : State α) (v : ℕ) :
    (settle labels S).get v =
      if v ∈ S.comp then freeze ((labels.find? S.cand).getD default) (S.get v) else S.get v :=
  foldl_freeze_get _ _ _ _

/-- Settling keeps the number of slots. -/
theorem settle_length [Inhabited α] (labels : List α) (S : State α) :
    (settle labels S).table.length = S.table.length :=
  foldl_freeze_length _ _ _

/-- Settling keeps the visited slots. -/
theorem settle_isSome [Inhabited α] (labels : List α) (S : State α) (v : ℕ) :
    ((settle labels S).get v).isSome = (S.get v).isSome := by
  rw [settle_get]
  split_ifs <;> simp [freeze]

/-- Settling keeps the unvisited slots. -/
theorem unvisited_settle [Inhabited α] (labels : List α) (S : State α) :
    (settle labels S).unvisited = S.unvisited := by
  ext v
  simp only [State.unvisited, Finset.mem_filter, Finset.mem_range, settle_length,
    Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, settle_isSome]

/-- Settling keeps unvisited slots unvisited. -/
theorem settle_get_none [Inhabited α] (labels : List α) {S : State α} {v : ℕ}
    (hv : S.get v = none) : (settle labels S).get v = none := by
  rw [settle_get]
  split_ifs <;> simp [hv, freeze]

private theorem get_step [DecidableEq α] [Inhabited α] (labels : List α) (g : Graph (α → α))
    {S : State α} (e : Edge (α → α)) {v : ℕ} (hv : (S.get v).isSome) :
    ((step labels g S e).get v).isSome := by
  unfold step
  cases hs : S.get e.src with
  | some _ => exact hv
  | none =>
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hv
    have hne : e.src ≠ v := by rintro rfl; simp [hs] at hf
    have h1 : (start S e.src).get v = some f := by rw [← hf]; exact getD_set_ne hne
    rw [settle_isSome, get_iterate_scan labels g _ h1]; rfl

/-- After a step on an edge whose source slot is in range, its source slot is visited. -/
theorem step_src [DecidableEq α] [Inhabited α] (labels : List α) (g : Graph (α → α))
    {S : State α} {e : Edge (α → α)} (hlt : e.src < S.table.length) :
    ((step labels g S e).get e.src).isSome := by
  unfold step
  cases hs : S.get e.src with
  | some f => change (S.get e.src).isSome = true; rw [hs]; rfl
  | none =>
    have h1 : (start S e.src).get e.src = some id := getD_set_self hlt
    rw [settle_isSome, get_iterate_scan labels g _ h1]; rfl

/-- A step of the outer loop keeps the number of slots. -/
theorem length_step [DecidableEq α] [Inhabited α] (labels : List α) (g : Graph (α → α))
    (S : State α) (e : Edge (α → α)) : (step labels g S e).table.length = S.table.length := by
  unfold step
  split
  · rfl
  · exact (settle_length _ _).trans ((length_iterate_scan _ _ _ _).trans List.length_set)

/-- Outer steps keep every already-visited slot visited. -/
theorem foldl_step_isSome [DecidableEq α] [Inhabited α] (labels : List α) (g : Graph (α → α))
    (l : List (Edge (α → α))) {S : State α} {v : ℕ} (hv : (S.get v).isSome) :
    ((l.foldl (step labels g) S).get v).isSome := by
  induction l generalizing S with
  | nil => exact hv
  | cons e l ih => exact ih (get_step labels g e hv)

/-- Running the search keeps `slots g` table slots. -/
theorem length_run_table [DecidableEq α] [Inhabited α] (labels : List α) (g : Graph (α → α)) :
    (run labels g).table.length = slots g :=
  g.edges.foldlRecOn (motive := fun S : State α => S.table.length = slots g) _
    List.length_replicate fun S hS e _ => (length_step labels g S e).trans hS

/-- Each edge is incident to at most two vertices, so the adjacency-list lengths summed over any
finite set of slots are at most twice the number of edges. -/
theorem sum_length_adj_le (g : Graph (α → α)) (s : Finset ℕ) :
    ∑ v ∈ s, (adj g v).length ≤ 2 * g.edges.length := by
  dsimp only [adj]
  induction g.edges with
  | nil => simp
  | cons e l ih =>
    have hcount (v : ℕ) : ((e :: l).filter (incident v)).length =
        (l.filter (incident v)).length + if incident v e then 1 else 0 := by
      cases h : incident v e <;> simp [h]
    have h2 : (s.filter fun v => incident v e = true).card ≤ 2 :=
      (Finset.card_le_card (t := {e.src, e.dst}) fun v hv => by
        simp only [Finset.mem_filter, incident, Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv.2 with rfl | rfl <;> simp).trans Finset.card_le_two
    simp only [hcount, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, List.length_cons]
    omega

end SettleAndStep

end Cslib.Complexity.UniqueGames.Propagation
