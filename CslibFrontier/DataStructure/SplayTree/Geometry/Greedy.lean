/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.WithBot

/-!
# Geometric Greedy BST: height-frontier execution

This module defines the executable height-profile representation of the online Greedy binary search
tree algorithm in the geometric view of [DemaineHarmonIaconoKanePatrascu2009]. Each key column
`x : Fin n` tracks its highest occupied integer row (`Height := WithBot ℤ`, allowing nonpositive
rows to encode an arbitrary initial BST). On access `a` at sweep row `t`, Greedy touches `a` and
every column `x ≠ a` whose previous top point is a strict outward height record from `a`
(`recordVisible`), updating all touched columns simultaneously.

Exact equivalence with the 2D empty-rectangle rule over complete finite point histories is proved
in `CslibFrontier.DataStructure.SplayTree.Geometry.History`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.keyBetween`: closed interval membership between `a` and
  `x` regardless of order.
* `Cslib.DataStructure.SplayTree.Geometry.Height`,
  `Cslib.DataStructure.SplayTree.Geometry.HeightState`, `emptyHeights`, `rowHeight`, `FreshAt`:
  column height frontier and freshness below the next sweep row.
* `Cslib.DataStructure.SplayTree.Geometry.recordVisible`, `touchSet`, `updateHeights`: one-row
  outward-record selection and simultaneous frontier update.
* `Cslib.DataStructure.SplayTree.Geometry.GreedyStepResult`, `greedyStep`, `GreedyRunResult`,
  `runFrom`: executable single-step and multi-step Greedy sweeps.
* `Cslib.DataStructure.SplayTree.Geometry.traceCost`, `positiveRowCostFrom`, `positiveRowCost`:
  total number of touched points placed on positive access rows.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.keyBetween_comm`: symmetry of `keyBetween` in its
  endpoints.
* `Cslib.DataStructure.SplayTree.Geometry.keyBetween_iff_of_le`: `keyBetween a x z` simplifies to
  `a ≤ z ∧ z ≤ x` whenever `a ≤ x`.
* `Cslib.DataStructure.SplayTree.Geometry.updateHeights_freshAt_succ`: a simultaneous update at
  row `t` preserves freshness below row `t + 1`.

## References

* [E. D. Demaine, D. Harmon, J. Iacono, D. M. Kane, and M. Pătrașcu, *The Geometry of Binary
  Search Trees*, SODA 2009][DemaineHarmonIaconoKanePatrascu2009] (geometric BST view and Greedy).
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-- `z` lies in the closed interval between `a` and `x`, including both endpoints. -/
@[expose] def keyBetween {n : ℕ} (a x z : Fin n) : Prop :=
  min a x ≤ z ∧ z ≤ max a x

/-- `keyBetween` is symmetric in its endpoint arguments. -/
theorem keyBetween_comm {n : ℕ} (a x z : Fin n) :
    keyBetween a x z ↔ keyBetween x a z := by
  simp only [keyBetween, min_comm, max_comm]

/-- When `a ≤ x`, `keyBetween a x z` reduces to `a ≤ z ∧ z ≤ x`. -/
theorem keyBetween_iff_of_le {n : ℕ} {a x z : Fin n} (h : a ≤ x) :
    keyBetween a x z ↔ a ≤ z ∧ z ≤ x := by
  simp only [keyBetween, min_eq_left h, max_eq_right h]

instance instDecidableKeyBetween {n : ℕ} (a x z : Fin n) : Decidable (keyBetween a x z) :=
  inferInstanceAs (Decidable (min a x ≤ z ∧ z ≤ max a x))

/-- Column height: `⊥` for an untouched column, or the greatest occupied integer row.
Integer heights leave nonpositive rows free for encoding an initial BST. -/
abbrev Height := WithBot ℤ

/-- Current highest occupied row in each key column. -/
abbrev HeightState (n : ℕ) := Fin n → Height

/-- Height state with no occupied columns. -/
@[expose] def emptyHeights (n : ℕ) : HeightState n := fun _ => ⊥

/-- Height value of sweep row `t`. -/
@[expose] def rowHeight (t : ℕ) : Height := ((t : ℤ) : Height)

/-- Every occupied point in `h` lies strictly below sweep row `t`. -/
@[expose] def FreshAt {n : ℕ} (h : HeightState n) (t : ℕ) : Prop :=
  ∀ x, h x < rowHeight t

/-- Column `x ≠ a` is *record-visible* from access `a` when it is occupied and strictly higher
than every other column in the closed interval between `a` and `x` (including `a`). -/
@[expose] def recordVisible {n : ℕ} (h : HeightState n) (a x : Fin n) : Prop :=
  x ≠ a ∧ h x ≠ ⊥ ∧ ∀ z, keyBetween a x z → z ≠ x → h z < h x

instance instDecidableRecordVisible {n : ℕ} (h : HeightState n) (a x : Fin n) :
    Decidable (recordVisible h a x) :=
  inferInstanceAs (Decidable (x ≠ a ∧ h x ≠ ⊥ ∧ ∀ z, keyBetween a x z → z ≠ x → h z < h x))

/-- Columns touched by Greedy on access `a`: `a` itself and all strict outward records. -/
@[expose] def touchSet {n : ℕ} (h : HeightState n) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => x = a ∨ recordVisible h a x

@[simp] theorem mem_touchSet {n : ℕ} {h : HeightState n} {a x : Fin n} :
    x ∈ touchSet h a ↔ x = a ∨ recordVisible h a x := by
  simp [touchSet]

/-- The accessed key itself is always touched. -/
theorem self_mem_touchSet {n : ℕ} (h : HeightState n) (a : Fin n) : a ∈ touchSet h a :=
  mem_touchSet.mpr (.inl rfl)

/-- Simultaneously raise every touched column in `h` to sweep row `t`. -/
@[expose] def updateHeights {n : ℕ} (h : HeightState n) (touched : Finset (Fin n)) (t : ℕ) :
    HeightState n :=
  fun x => if x ∈ touched then rowHeight t else h x

/-- Output of one deterministic Greedy sweep row. -/
structure GreedyStepResult (n : ℕ) where
  /-- Set of columns touched on this row. -/
  touched : Finset (Fin n)
  /-- Updated column height frontier after batch insertion. -/
  heights : HeightState n

/-- Execute one deterministic Greedy row at access `a` and time `t`. -/
@[expose] def greedyStep {n : ℕ} (h : HeightState n) (a : Fin n) (t : ℕ) : GreedyStepResult n :=
  let touched := touchSet h a
  { touched := touched, heights := updateHeights h touched t }

@[simp] theorem greedyStep_touched {n : ℕ} (h : HeightState n) (a : Fin n) (t : ℕ) :
    (greedyStep h a t).touched = touchSet h a := rfl

/-- Sweep row heights increase strictly with the step index. -/
theorem rowHeight_lt_succ (t : ℕ) : rowHeight t < rowHeight (t + 1) :=
  WithBot.coe_lt_coe.mpr (by omega)

/-- A simultaneous update on row `t` leaves every column strictly below row `t + 1`. -/
theorem updateHeights_freshAt_succ {n : ℕ} {h : HeightState n} {t : ℕ}
    (touched : Finset (Fin n)) (fresh : FreshAt h t) :
    FreshAt (updateHeights h touched t) (t + 1) := fun x => by
  dsimp only [updateHeights]
  split_ifs
  · exact rowHeight_lt_succ t
  · exact (fresh x).trans (rowHeight_lt_succ t)

/-- Output of a multi-row Greedy sweep. -/
structure GreedyRunResult (n : ℕ) where
  /-- Chronological list of per-row touched column sets. -/
  trace : List (Finset (Fin n))
  /-- Final column height frontier. -/
  heights : HeightState n

/-- Run Greedy from an arbitrary height frontier `h` starting at sweep row `t`. -/
@[expose] def runFrom {n : ℕ} (h : HeightState n) (t : ℕ) : List (Fin n) → GreedyRunResult n
  | [] => { trace := [], heights := h }
  | a :: accesses =>
      let step := greedyStep h a t
      let tail := runFrom step.heights (t + 1) accesses
      { trace := step.touched :: tail.trace, heights := tail.heights }

/-- Total point count of a touched-set trace (one unit per point placed on an access row). -/
@[expose] def traceCost {n : ℕ} (trace : List (Finset (Fin n))) : ℕ :=
  (trace.map Finset.card).sum

@[simp] theorem traceCost_nil {n : ℕ} : traceCost ([] : List (Finset (Fin n))) = 0 := rfl

@[simp] theorem traceCost_cons {n : ℕ} (touched : Finset (Fin n)) (trace : List (Finset (Fin n))) :
    traceCost (touched :: trace) = touched.card + traceCost trace := by
  simp [traceCost]

/-- Greedy's positive-row touch count starting from height frontier `initial` at row `1`. -/
@[expose] def positiveRowCostFrom {n : ℕ} (initial : HeightState n) (accesses : List (Fin n)) : ℕ :=
  traceCost (runFrom initial 1 accesses).trace

/-- Greedy's positive-row touch count starting from the empty initial history. -/
@[expose] def positiveRowCost {n : ℕ} (accesses : List (Fin n)) : ℕ :=
  positiveRowCostFrom (emptyHeights n) accesses

/-- Every access touches at least its own column, so `accesses.length ≤ positiveRowCostFrom`. -/
theorem length_le_positiveRowCostFrom {n : ℕ} (initial : HeightState n)
    (accesses : List (Fin n)) : accesses.length ≤ positiveRowCostFrom initial accesses := by
  suffices ∀ h t (xs : List (Fin n)), xs.length ≤ traceCost (runFrom h t xs).trace from
    this initial 1 accesses
  intro h t xs
  induction xs generalizing h t with
  | nil => simp [runFrom]
  | cons a xs ih =>
    simp only [List.length_cons, runFrom, traceCost_cons, greedyStep_touched]
    have := Finset.card_pos.mpr ⟨a, self_mem_touchSet h a⟩
    have := ih (greedyStep h a t).heights (t + 1)
    omega

end Cslib.DataStructure.SplayTree.Geometry
