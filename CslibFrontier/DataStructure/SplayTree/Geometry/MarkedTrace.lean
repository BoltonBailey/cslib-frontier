/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotAccounting
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear

/-!
# Marked row traces and tied-visit amortized counting

This module provides generic geometric trace accounting for BST executions with
amortized tied visits:

1. `colHeightBelow_add_visit`: adding a batch row at time `t` updates the
   column height below `t + 1` to `t` on touched columns and leaves untouched
   columns unchanged.
2. `MarkedRow`, `MarkedRow.Certified`, and `MarkedRow.exists_linear_cost`:
   rowwise certification of weak and amortized strict previous-date records,
   yielding a uniform `O_s(rows.length)` total mark bound on pattern-avoiding
   access sequences of length `n` (allowing repeated keys).

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow`: one recorded operation
  together with the marks eligible to pay for tied visits.
* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow.history`,
  `MarkedRow.Certified`: accumulated trace history and potential-certified
  visibility invariant.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.colHeightBelow_add_visit`:
  single-row column-height update identity.
* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow.height_before`: future rows
  added at or after `t` do not alter column heights strictly below `t`.
* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow.exists_linear_cost`:
  uniform linear mark bound for certified row traces.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Column-height update on batch row insertion -/

/-- Recording one batch row at time `t` sets each visited column's height below
`t + 1` to `t` and preserves every other column's height. -/
theorem colHeightBelow_add_visit {n : ℕ} {past : History n} {t : ℕ}
    (hb : HistoryBelow past t) (marks : Finset (Fin n)) (x : Fin n) :
    colHeightBelow (addRow past marks t) x (t + 1 : ℕ) =
      if x ∈ marks then (t : ℤ) else colHeightBelow past x t := by
  split_ifs with hx
  · exact le_antisymm
      ((Finset.fold_max_le _).mpr ⟨Int.natCast_nonneg _, fun d hd =>
        Int.lt_add_one_iff.mp (mem_colRowsBelow.mp hd).2⟩)
      (le_colHeightBelow_of_mem (mem_addRow.mpr (.inr ⟨hx, rfl⟩)) (by omega))
  · refine congrArg (Finset.fold max 0 id) (Finset.ext fun d => ?_)
    simp only [mem_colRowsBelow, mem_addRow, hx, false_and, or_false]
    exact ⟨fun ⟨hp, _⟩ => ⟨hp, hb _ hp⟩, fun ⟨hp, _⟩ => ⟨hp, by omega⟩⟩

/-! ### Certified marked-row traces -/

/-- A recorded operation together with the keys eligible to pay for a tied visit
on this row. -/
structure MarkedRow (n : ℕ) where
  /-- Key accessed on this row. -/
  request : Fin n
  /-- All columns touched on this row. -/
  marks : Finset (Fin n)
  /-- Subset of columns paying for tied non-representative visits. -/
  charged : Finset (Fin n)

namespace MarkedRow

variable {n : ℕ}

/-- Accumulated 2D grid history produced by a list of marked rows starting from
`past` at row `t`. -/
@[expose] def history (past : History n) (t : ℕ) (rows : List (MarkedRow n)) :
    History n :=
  historyFromTrace past t (rows.map marks)

/-- Rowwise potential-certified visibility invariant: each non-request mark is
a weak previous-date record, and every positive-height untied mark not in
`charged` is a strict previous-date record, while `marks` plus `2 * credit`
pays for `2 * (charged.card + available)`. -/
@[expose] def Certified (past : History n) (t credit : ℕ) :
    List (MarkedRow n) → Prop
  | [] => True
  | r :: rs =>
    (∀ x ∈ r.marks, x ≠ r.request → WeakPreviousRecord past r.request x t) ∧
    (∀ x ∈ r.marks, x ≠ r.request → 0 < colHeightBelow past x t →
      x ∉ r.charged → StrictPreviousRecord past r.request x t) ∧
    ∃ available, 2 * (r.charged.card + available) ≤ r.marks.card + 2 * credit ∧
      Certified (addRow past r.marks t) (t + 1) available rs

/-- Future rows added at or after `t` do not affect column heights strictly below `t`. -/
theorem height_before (past : History n) (t : ℕ) (rows : List (MarkedRow n))
    (x : Fin n) :
    colHeightBelow (history past t rows) x t = colHeightBelow past x t := by
  refine congrArg (Finset.fold max 0 id) (Finset.ext fun d => ?_)
  simp only [mem_colRowsBelow, history, mem_historyFromTrace]
  grind

private theorem records {past : History n} {t credit : ℕ}
    {rows : List (MarkedRow n)} (h : Certified past t credit rows) (k : ℕ)
    (hk : k < rows.length) {x : Fin n} (hx : x ∈ rows[k].marks)
    (hn : x ≠ rows[k].request) :
    let G := history past t rows
    let r := rows[k]
    WeakPreviousRecord G r.request x (t + k : ℕ) ∧
      (0 < colHeightBelow G x (t + k : ℕ) → x ∉ r.charged →
        StrictPreviousRecord G r.request x (t + k : ℕ)) := by
  induction rows generalizing past t k credit with
  | nil => simp at hk
  | cons r rs ih =>
    obtain ⟨hw, hs, _, _, htail⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      simpa only [WeakPreviousRecord, StrictPreviousRecord, height_before past t (r :: rs)] using
        And.intro (hw _ hx hn) (hs _ hx hn)
    | succ k =>
      simpa only [history, List.map_cons, historyFromTrace, List.getElem_cons_succ,
        Nat.add_right_comm t 1 k, Nat.add_assoc] using ih htail k (Nat.lt_of_succ_lt_succ hk) hx hn

/-- Total charged points are at most half of total marks plus initial credit. -/
private theorem charge_budget {past : History n} {t credit : ℕ}
    {rows : List (MarkedRow n)} (h : Certified past t credit rows) :
    2 * (rows.map (fun r => r.charged.card)).sum ≤
      (rows.map (fun r => r.marks.card)).sum + 2 * credit := by
  induction rows generalizing past t credit with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_, _, _, _, htail⟩ := h
    have := ih htail
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Uniform linear mark bound for certified row traces whose request sequence of
length `n` avoids a pattern of size `s` (allowing repeated requests). -/
theorem exists_linear_cost (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {n : ℕ} (rows : List (MarkedRow n)),
      Certified ∅ 1 0 rows → (rows.map request).length = n →
      AvoidsPermutation π (initialGrid (rows.map request)) →
      (rows.map (fun r => r.marks.card)).sum ≤ C * rows.length := by
  obtain ⟨C, hC⟩ := exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s 6
  refine ⟨C, fun π {n} rows h hlen ha => ?_⟩
  let X := rows.map request
  let G := history ∅ 1 rows
  have hG : G.card = (rows.map fun r => r.marks.card).sum := by
    simp only [G, history, card_historyFromTrace (historyBelow_empty n 1), Finset.card_empty,
      zero_add, traceCost, List.map_map, Function.comp_def]
  have hweak : WeaklyVisible X G := fun p hp => by
    obtain ⟨k, hk, hx, ht⟩ :=
      ((mem_historyFromTrace _ _ _ _).mp hp).resolve_left (Finset.notMem_empty _)
    simp only [List.length_map, List.getElem_map] at hk hx
    refine ⟨k, by simpa only [X, List.length_map] using hk, by omega, fun hne => ?_⟩
    simp only [X, List.getElem_map] at hne ⊢
    exact ht ▸ (records h k hk hx hne).1
  have htied : 2 * (tiedMarks X G).card ≤ G.card := by
    have hc := Finset.card_le_card (s := tiedMarks X G)
      (t := historyFromTrace (∅ : History n) 1 (rows.map charged)) fun p hp => by
      obtain ⟨hg, hnot, hpos, hfail⟩ := mem_tiedMarks.mp hp
      obtain ⟨k, hk, hx, ht⟩ :=
        ((mem_historyFromTrace (∅ : History n) 1 (rows.map marks) p).mp hg).resolve_left
          (Finset.notMem_empty _)
      simp only [List.length_map, List.getElem_map] at hk hx
      have ht' : p.2 = ((k + 1 : ℕ) : ℤ) := by omega
      have hkx : k < X.length := by simpa only [X, List.length_map] using hk
      have hn : p.1 ≠ rows[k].request := fun he =>
        hnot (mem_initialGrid_iff.mpr ⟨k, hkx,
          Prod.ext (by simpa only [X, List.getElem_map] using he) ht'⟩)
      have hkc : k < (rows.map charged).length := by simpa only [List.length_map] using hk
      refine (mem_historyFromTrace (∅ : History n) 1 (rows.map charged) p).mpr
        (.inr ⟨k, hkc, ?_, ht⟩)
      rw [List.getElem_map]
      exact by_contra fun hncharge => hfail ⟨k, hkx, ht', by
        simpa only [X, List.getElem_map, ht] using (records h k hk hx hn).2 (ht ▸ hpos) hncharge⟩
    simp only [card_historyFromTrace (historyBelow_empty n 1), Finset.card_empty, zero_add,
      traceCost, List.map_map, Function.comp_def] at hc
    have := charge_budget h
    omega
  have := card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks (X := X)
    fun p hp => (hweak.row_bounds hp).1
  have := card_representatives_le_length_add_twoDirectionProfile_one X G
  have : X.length = n := hlen
  simpa only [hG, X, List.length_map] using hC π n X G hlen hweak ha (by omega)

end MarkedRow

end Cslib.DataStructure.SplayTree.Geometry
