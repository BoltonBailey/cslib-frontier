/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Sort.Cole.Layout
public import CslibFrontier.Algorithms.Lean.Sort.Cole.Pivots
public import CslibFrontier.Algorithms.PRAM.Sort.RankWindow
import CslibFrontier.Algorithms.Lean.Sort.Cole.RankWindow
import CslibFrontier.Tactic.Fits

/-!
# Rank cuts for strided samples

A stride selects the keys transmitted by a node. A cut gives the number of
transmitted keys below a pivot. Consecutive cuts bound a search window on
each side of the merge.

## Main results

* `Layout.sampleView_reads` identifies the keys at the strided addresses.
  `Layout.cut_eval` evaluates the two sentinel cases and the stored ranks.
* `Active.pivotWindow` shows that each child sample contributes at most six
  keys between consecutive pivots, independent of the tree height.
-/

public section

namespace Cslib.PRAM.Cole

open Finset (orderedRank)
open Cslib.Algorithms.Cole
open WordRAM (Fits BinOp)

variable {H M P : ℕ}

/-- Ranks at the two virtual endpoints are zero and the full sample size. -/
@[expose] def pivotCut (length count : ℕ) (index : Expr) (readRank : Expr → Expr) : Expr :=
  .select (.equal index (.literal 0)) (.literal 0)
    (.select (.less (.literal length) index) (.literal count)
      (readRank (.bin .sub index (.literal 1))))

/-- A rank load with the two virtual endpoints supplied by `pivotCut`. -/
@[expose] def Layout.cut (layout : Layout H M) (stage node : ℕ) (right : Bool) (i : Expr) : Expr :=
  pivotCut (upCount (heightOf H node) stage)
    (sampleCount (heightOf H (Nat.bit right node)) stage) i
    (Expr.readIndexed (layout.ranksBase stage node right))

/-- The sent sample as a strided view into the current key array. -/
@[expose] def Layout.sampleView (layout : Layout H M) {stage : ℕ} (loc : Active H stage) :
    StridedBlock (sampleCount (heightOf H loc.node) stage) M where
  base := layout.sampleBase stage loc.node
  stride := stride (heightOf H loc.node) stage
  positive := stride_pos _ _
  fits i := by
    let count := upCount (heightOf H loc.node) stage
    let stride := stride (heightOf H loc.node) stage
    have used : count / stride * stride ≤ count := Nat.div_mul_le_self _ _
    have fits := used.trans (Nat.le_add_left _ (layout.keyBase stage loc.node))
    have index := Nat.mul_lt_mul_of_pos_right i.isLt (stride_pos (heightOf H loc.node) stage)
    exact (Nat.add_lt_add_left index _).trans_le
      ((Nat.sub_add_cancel fits).le.trans (layout.keys loc).bounds)

theorem Layout.sampleStride_fits (layout : Layout H M) {stage w : ℕ} (loc : Active H stage)
    (width : M ≤ 2 ^ w) : Fits w (layout.sampleView loc).stride :=
  (layout.rankWidth width).of_le ((stride_le_four _ _).trans (by omega))

theorem Layout.sampleView_reads (layout : Layout H M) {stage w : ℕ}
    (loc : Active H stage) (mem : Memory M w) {array : Finset ℕ}
    (length : array.card = upCount (heightOf H loc.node) stage)
    (stored : ∀ i, (mem ((layout.keys loc).cell i)).val = array.orderEmbOfFin length i) :
    ∀ j, (mem ((layout.sampleView loc).cell j)).val =
      (sample array (stride (heightOf H loc.node) stage) (stride_pos _ _)).orderEmbOfFin
        (by rw [sample_card, length, sampleCount]) j := by
  let d := stride (heightOf H loc.node) stage
  let positive : 0 < d := stride_pos _ _
  intro j
  let size := upCount (heightOf H loc.node) stage
  let index := sampleIndex size d positive j
  have address : (layout.sampleView loc).cell j = (layout.keys loc).cell index := by
    apply Fin.ext
    change layout.keyBase stage loc.node + size - size / d * d + j.val * d =
      layout.keyBase stage loc.node + index.val
    rw [show index.val = _ from sampleIndex_val size d positive j]
    have := Nat.div_mul_le_self size d
    omega
  rw [address, stored]
  exact (sample_entry length positive j).symm

theorem pivotCut_eval {w i t r ts rs : ℕ} {memory : Memory M w}
    {index : Expr} {readRank : Expr → Expr}
    (indexEval : Evaluates memory index i t r) (one : Fits w 1)
    {pivots entries : Finset ℕ} {ceiling : ℕ}
    (allBelow : ∀ x ∈ entries, x < ceiling)
    (pivotsFit : Fits w pivots.card) (entriesFit : Fits w entries.card)
    (read : 0 < i → i ≤ pivots.card →
      Evaluates memory (readRank (.bin .sub index (.literal 1)))
        (orderedRank entries (pivot pivots ceiling i)) ts rs) :
    Evaluates memory (pivotCut pivots.card entries.card index readRank)
      (orderedRank entries (pivot pivots ceiling i)) (2 * t + ts + 7) (r + rs + 3) := by
  let tail : Expr := .select (.less (.literal pivots.card) index) (.literal entries.card)
    (readRank (.bin .sub index (.literal 1)))
  have literalZero := Evaluates.literal memory (show Fits w 0 from Nat.two_pow_pos w)
  have first := Evaluates.equal indexEval literalZero one
  by_cases zero : i = 0
  · have wrote := Evaluates.select (yes := .literal 0) (no := tail) first
      (by simpa only [zero, ite_true, Nat.one_ne_zero, ite_false] using literalZero)
    have widened := Evaluates.mono wrote (show t + 4 ≤ 2 * t + ts + 7 by omega)
      (show max (max r (1 + 1)) 1 ≤ r + rs + 3 by omega)
    simpa only [pivotCut, tail, zero, pivot_zero, rank_zero] using widened
  have test := Evaluates.less (Evaluates.literal memory pivotsFit) indexEval
  have evaluated : Evaluates memory tail (orderedRank entries (pivot pivots ceiling i))
      (t + ts + 4) (r + rs + 2) := by
    by_cases last : pivots.card < i
    · have top : pivot pivots ceiling i = ceiling := by
        simp only [pivot, ite_eq_right zero,
          dite_eq_right (show ¬ i - 1 < pivots.card by omega)]
      have output : Evaluates memory (.literal entries.card)
          (orderedRank entries (pivot pivots ceiling i)) 1 1 := by
        rw [top, rank_at_ceiling allBelow]
        exact Evaluates.literal memory entriesFit
      have eval := Evaluates.select (no := readRank (.bin .sub index (.literal 1))) test
        (by simpa only [last, ite_true, Nat.one_ne_zero, ite_false] using output)
      exact Evaluates.mono eval (by omega) (by omega)
    · have output := read (Nat.pos_of_ne_zero zero) (Nat.le_of_not_gt last)
      have eval := Evaluates.select (yes := .literal entries.card) test
        (by simpa only [last, ite_false, ite_true] using output)
      exact Evaluates.mono eval (by omega) (by omega)
  have output := Evaluates.select (yes := .literal 0) first
    (by simpa only [zero, ite_false, ite_true] using evaluated)
  -- Both selects have already been counted, with the read skipped at a sentinel.
  refine Evaluates.mono output (by omega) (by omega)

theorem Layout.cut_eval (layout : Layout H M) {stage w i t r : ℕ}
    (loc : Active H stage) (right : Bool) {memory : Memory M w}
    {index : Expr} (indexEval : Evaluates memory index i t r)
    (width : M ≤ 2 ^ w)
    {pivots entries : Finset ℕ} {ceiling : ℕ}
    (allBelow : ∀ x ∈ entries, x < ceiling)
    (length : pivots.card = upCount (heightOf H loc.node) stage)
    (size : entries.card = sampleCount (heightOf H (Nat.bit right loc.node)) stage)
    (reads : ∀ k, (memory ((layout.ranks loc right).cell k)).val =
      orderedRank entries (pivots.orderEmbOfFin length k)) :
    Evaluates memory (layout.cut stage loc.node right index)
      (orderedRank entries (pivot pivots ceiling i)) (3 * t + 12) (2 * r + 5) := by
  let len := upCount (heightOf H loc.node) stage
  let column := layout.ranks loc right
  have room := layout.rankWidth width
  have one : Fits w 1 := by fits
  have entriesFit := size.le.trans (loc.childSample_le right)
  have pivotFits : Fits w pivots.card := room.of_le
    ((length.le.trans loc.upCount_le).trans (Nat.le_add_right _ _))
  have produced : Evaluates memory
      (pivotCut pivots.card entries.card index
        (Expr.readIndexed (layout.ranksBase stage loc.node right)))
      (orderedRank entries (pivot pivots ceiling i)) (2 * t + (t + 5) + 7) (r + (r + 2) + 3) := by
    apply pivotCut_eval indexEval one allBelow pivotFits
      (room.of_le (entriesFit.trans (Nat.le_add_right _ _)))
    intro positive within
    let k : Fin len := ⟨i - 1, by have le := within.trans_eq length; omega⟩
    have offset := Evaluates.bin (op := .sub) indexEval (Evaluates.literal memory one)
      (pivotFits.of_le ((Nat.sub_le i 1).trans within))
    have loaded := Evaluates.readIndexed offset
      (show (column.cell k).val = layout.ranksBase stage loc.node right + (i - 1) from rfl)
      (Fin.val_lt_of_le _ width)
    have value : pivot pivots ceiling i = pivots.orderEmbOfFin length k := by
      rw [pivot_entry pivots ceiling positive within]
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [reads, ← value] at loaded
    exact Evaluates.mono loaded (by omega) (by omega)
  -- The index and the one dynamically chosen read are the only variable-cost parts.
  have simplified := Evaluates.mono produced (show 2 * t + (t + 5) + 7 ≤ 3 * t + 12 by omega)
    (show r + (r + 2) + 3 ≤ 2 * r + 5 by omega)
  simpa only [length, size, Layout.cut] using simplified

theorem Layout.sample_eval (layout : Layout H M) {stage w i t r : ℕ}
    (loc : Active H stage) {memory : Memory M w} {index : Expr}
    (indexEval : Evaluates memory index i t r)
    (inside : i < sampleCount (heightOf H loc.node) stage) (width : M ≤ 2 ^ w)
    {keys : Finset ℕ} (length : keys.card = upCount (heightOf H loc.node) stage)
    (stored : ∀ j, (memory ((layout.keys loc).cell j)).val = keys.orderEmbOfFin length j) :
    Evaluates memory (layout.readSample stage loc.node index)
      ((sample keys (stride (heightOf H loc.node) stage) (stride_pos _ _)).orderEmbOfFin
        (by rw [sample_card, length, sampleCount]) ⟨i, inside⟩) (t + 5) (max r 2) := by
  obtain ⟨result, run, val, time, live⟩ := indexEval
  let j := (⟨i, inside⟩ : Fin (sampleCount (heightOf H loc.node) stage))
  have read := (layout.sampleView loc).load_eval run j val (Fin.val_lt_of_le _ width)
    (layout.sampleStride_fits loc width)
  exact ⟨_, read, layout.sampleView_reads loc memory length stored j, by dsimp only; omega,
    by dsimp only; omega⟩

theorem Active.keys_below {stage : ℕ} (loc : Active H stage)
    {key : ℕ → ℕ} {ceiling : ℕ} (bound : ∀ j < 2 ^ H, key j < ceiling) :
    ∀ x ∈ (loc.tree key).keys, x < ceiling := by
  intro x hx
  obtain ⟨j, _, hc, rfl⟩ := (MergeTree.mem_keys_ofInterval _ _ _).mp hx
  exact bound j (hc.trans_le loc.leafBound)

private theorem Active.childWindow {stage low high : ℕ} (loc : Active H stage)
    (merge : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H))) (right : Bool) (ordered : low ≤ high)
    (one : intervalCount ((loc.tree key).up stage) low high ≤ 1) :
    intervalCount (((loc.childView merge right).tree key).send stage) low high ≤ 6 := by
  cases stage with
  | zero =>
    let kid := loc.childView merge right
    change intervalCount ((kid.tree key).send 0) low high ≤ 6
    rw [(kid.tree key).send_initial]
    simp [intervalCount, orderedRank]
  | succ stage =>
    let prev : Active H stage := ⟨loc.node, loc.positive, loc.heap, by have := loc.active; omega⟩
    have priorMerges : stage < 3 * heightOf H prev.node := by
      change stage < 3 * heightOf H loc.node
      omega
    have eq := prev.next_up priorMerges key
    change intervalCount ((prev.tree key).up (stage + 1)) low high ≤ 1 at one
    rw [eq, intervalCount_union (prev.children_disjoint priorMerges unique) ordered] at one
    let prior := prev.childView priorMerges right
    have oldSparse : intervalCount ((prior.tree key).send stage) low high ≤ 1 := by
      cases right <;> dsimp only [prior] <;> omega
    change intervalCount ((prior.tree key).send (stage + 1)) low high ≤ 6
    exact window_size ((prior.tree key).send_density (prior.tree_distinct unique) stage)
      ordered oldSparse

theorem Active.pivotWindow {stage ceiling : ℕ} (loc : Active H stage)
    (merge : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H))) (bound : ∀ i < 2 ^ H, key i < ceiling)
    (side : Bool) (k : ℕ) :
    let pivots := (loc.tree key).up stage
    intervalCount (((loc.childView merge side).tree key).send stage)
      (pivot pivots ceiling k) (pivot pivots ceiling (k + 1)) ≤ 6 := by
  have below (x : ℕ) (mem : x ∈ (loc.tree key).up stage) :=
    loc.keys_below bound x ((loc.tree key).up_subset _ mem)
  exact loc.childWindow merge unique side
    (pivot_monotone (fun x hx => (below x hx).le) (Nat.le_succ _))
    (intervalCount_consecutive_pivots below k)

end Cslib.PRAM.Cole
