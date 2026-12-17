/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalLift
public import CslibFrontier.DataStructure.SplayTree.Geometry.InitialTree
public import CslibFrontier.DataStructure.SplayTree.WilberSecond.ArboralSatisfaction
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotAccounting
import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalRecords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Linear full-deque bounds for live-key geometric Greedy BST

This module defines live-key (eager-deletion) geometric Greedy execution on keyed physical deque
updates (`KeyedOp`, `treeHistory`, `liveHistory`, `Greedy.row`, `Greedy.past`, `Greedy.touches`,
`Greedy.dequeCost`). At each step `i`, `liveHistory s ops i G` retains only points of `G` whose
keys remain continuously live through `before s ops i` (`Physical.Survives`), and `Greedy.row` adds
the accessed key together with every surviving column spanning an empty rectangle in
`liveHistory s ops i G` back to a surviving point (including nonpositive initial-tree rows). Dead
points from already-popped keys are pruned from the empty-rectangle check (`liveHistory_past_succ`),
so `Greedy.row` agrees with standard height-frontier `Geometry.touchSet` on the live sub-history
(`row_eq_touchSet`), preserves `ArborallySatisfied` across every legal deque step
(`arborallySatisfied_liveHistory_past`), and ensures every operation on a nonempty covered state
touches at least one live existing key (`exists_mem_before_touched_of_nonempty`).

Model boundary: `exists_greedy_dequeCost_linear` proves a linear bound for the larger abstract
nonpositive-history row process (`∀ p ∈ H, p.2 ≤ 0`) in which legality (`Physical.Legal s ops`)
and survival (`Physical.Survives`) are governed by the separate live set `s`, not by `H` (for
example, with `s = {0, 1}` and `H = ∅`, both one-step extreme pops `(.popMin, 0)` and
`(.popMax, 1)` yield singleton touch sets `{0}` and `{1}`, which no single fixed initial BST on
`{0, 1}` can realize since one key must lie below the root). The literal full-`Ordered`
initial-BST geometric encoding is recovered by `treeHistory` when `SearchTree.Ordered t` and
`SearchTree.elements t = Finset.univ`, while `treeHistory` itself accepts any
`t : BinaryTree (Fin s.card)` (including every rank in `s` and filling its column from the common
floor through `-SearchTree.depth t k`, the negated zero-based search depth, for both successful
and unsuccessful searches; for `.nil`, all such depths are `0`).

Lifting the drained physical touches to a weakly visible grid on split lifetime columns avoiding
`pattern24315` yields uniform linear bounds for arbitrary nonpositive initial histories
(`exists_greedy_dequeCost_linear`) and arbitrary initial trees
(`exists_greedy_dequeCost_fromTree_linear`), allowing repeated deletion and reinsertion of the
same physical key.

Adapted from [Zhou2026DynamicallySuboptimal]:
https://github.com/orbitingflea/dynamically-suboptimal/blob/cec89367d5137bf8334b522171bdb377db2ac8cf/DynamicallySuboptimal/Abstract.lean
(definitions at lines 24–66, 160–203, and 261–352, theorem `Abstract.greedy_deque_linear` at lines
454–459; generalized to arbitrary starting trees `T : BinaryTree (Fin s.card)` without `IsBST T`
or full key coverage, and arbitrary nonpositive initial histories `H`, with computable
`Greedy.row`/`past`/`touches`/`dequeCost`, and modified from `Abstract.dequeGreedyRow` both by
omitting the `RemainsPresent s ops a d i` guard on the accessed key `a` and by restricting the
empty-rectangle check to `liveHistory s ops i G` so deleted keys cannot block surviving columns).

## Main definitions

* `Cslib.DataStructure.SplayTree.Deque.Greedy.treeHistory`: nonpositive initial-tree point stack
  embedded onto `s : Finset (Fin n)` for any `t : BinaryTree (Fin s.card)`.
* `Cslib.DataStructure.SplayTree.Deque.Greedy.liveHistory`: surviving sub-history of `G` at step
  `i` under `Physical.Survives`.
* `Cslib.DataStructure.SplayTree.Deque.Greedy.row`, `past`, `touches`, `dequeCost`: computable
  live-key geometric Greedy deque execution and total positive-row point cost.

## Main results

* `Cslib.DataStructure.SplayTree.Deque.Greedy.row_eq_touchSet`: `Greedy.row` coincides with
  `Geometry.touchSet` on `heightsOf (liveHistory s ops i G)`.
* `Cslib.DataStructure.SplayTree.Deque.Greedy.liveHistory_past_succ`: exact eager-deletion
  recurrence for `liveHistory` along `past`.
* `Cslib.DataStructure.SplayTree.Deque.Greedy.arborallySatisfied_treeHistory`,
  `Cslib.DataStructure.SplayTree.Deque.Greedy.arborallySatisfied_liveHistory_past`: live-key
  arboral satisfaction of `treeHistory` and every legal deque step.
* `Cslib.DataStructure.SplayTree.Deque.Greedy.exists_mem_before_touched_of_nonempty`: every step on
  a nonempty covered live set touches at least one existing key in `before s ops i`.
* `Cslib.DataStructure.SplayTree.Deque.Greedy.exists_greedy_dequeCost_linear`: uniform linear
  Greedy touch bound from any nonpositive initial history `H`.
* `Cslib.DataStructure.SplayTree.Deque.Greedy.exists_greedy_dequeCost_fromTree_linear`: uniform
  linear Greedy touch bound from any initial `BinaryTree (Fin s.card)` embedded via `treeHistory`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Deque.Greedy

open Cslib.DataStructure.SplayTree.Geometry
open Cslib.DataStructure.SplayTree.Deque.Physical

/-- Embed the nonpositive common-floor history `Geometry.initialStack t` onto the ordered key
subset `s : Finset (Fin n)` for an arbitrary `t : BinaryTree (Fin s.card)`. This matches the
literal initial-BST geometric stack when `SearchTree.Ordered t` and
`SearchTree.elements t = Finset.univ`; for non-full or non-BST `t`, `Geometry.initialStack t`
still includes every rank in `Fin s.card` and fills its column from `Geometry.commonFloor t`
through the negated zero-based search depth `-(SearchTree.depth t k : ℤ)`, including unsuccessful
searches (for `t = .nil`, every depth is `0`). -/
@[expose] noncomputable def treeHistory {n : ℕ} (s : Finset (Fin n))
    (t : BinaryTree (Fin s.card)) : History n :=
  (initialStack t).image fun p => (s.orderEmbOfFin rfl p.1, p.2)

private theorem treeHistory_nonpositive {n : ℕ} (s : Finset (Fin n)) (t : BinaryTree (Fin s.card)) :
    ∀ p ∈ treeHistory s t, p.2 ≤ 0 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact ((mem_initialStack t q).mp hq).2.trans (topRow_nonpositive t q.1)

section Execution

variable {n : ℕ}

/-- Surviving sub-history at step `i`: points of `G` whose keys remain continuously live from their
row through `before s ops i` (`Physical.Survives`). -/
@[expose] def liveHistory (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n)))
    (i : ℕ) (G : History n) : History n :=
  G.filter fun p => Survives s ops p.1 p.2 i

/-- Membership characterization of `liveHistory`. -/
@[simp] theorem mem_liveHistory {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))} {i : ℕ}
    {G : History n} {p : Point n} :
    p ∈ liveHistory s ops i G ↔ p ∈ G ∧ Survives s ops p.1 p.2 i := by
  simp [liveHistory]

private theorem liveHistory_historyBelow (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n)))
    (i : ℕ) (G : History n) : HistoryBelow (liveHistory s ops i G) (i + 1) := by
  intro p hp
  have hlt := (mem_liveHistory.mp hp).2.1
  omega

/-- Touch set added by live-key (eager-deletion) geometric Greedy on row `i` from history `G` and
request `a`: `a` together with every surviving column spanning an empty rectangle in
`liveHistory s ops i G` back to a surviving point. -/
@[expose] def row (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n)))
    (i : ℕ) (G : History n) (a : Fin n) : Finset (Fin n) :=
  let L := liveHistory s ops i G
  Insert.insert a (Finset.univ.filter fun x =>
    ((columnRows L x).filter fun d =>
      historyRectangleEmpty L (i + 1) a x d).Nonempty)

private theorem mem_row {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))} {i : ℕ}
    {G : History n} {a x : Fin n} :
    x ∈ row s ops i G a ↔
      x = a ∨ ∃ d : ℤ, historyRectangleEmpty (liveHistory s ops i G) (i + 1) a x d := by
  rw [row, Finset.mem_insert, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_filter, columnRows,
    Finset.mem_image, Prod.exists]
  constructor
  · rintro (rfl | ⟨d, _, he⟩)
    · exact .inl rfl
    · exact .inr ⟨d, he⟩
  · rintro (rfl | ⟨d, he⟩)
    · exact .inl rfl
    · exact .inr ⟨d, ⟨x, d, ⟨he.1, rfl⟩, rfl⟩, he⟩

/-- `Greedy.row` coincides with standard height-frontier `Geometry.touchSet` evaluated on the
surviving sub-history `liveHistory s ops i G`. -/
theorem row_eq_touchSet (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n)))
    (i : ℕ) (G : History n) (a : Fin n) :
    row s ops i G a = touchSet (heightsOf (liveHistory s ops i G)) a := by
  ext x
  rw [mem_row, mem_touchSet_iff_historyGeometricTouched (represents_heightsOf _)
    (liveHistory_historyBelow s ops i G), historyGeometricTouched]
  by_cases hxa : x = a <;> simp [hxa]

/-- Accumulated history through the first `i` deque updates starting from `H`. -/
@[expose] def past (s : Finset (Fin n)) (H : History n) (ops : List (KeyedOp (Fin n))) :
    ℕ → History n
  | 0 => H
  | i + 1 =>
    let G := past s H ops i
    if hi : i < ops.length then addRow G (row s ops i G ops[i].key) (i + 1) else G

/-- Columns touched by geometric Greedy at operation index `i`. -/
@[expose] def touches (s : Finset (Fin n)) (H : History n) (ops : List (KeyedOp (Fin n)))
    (i : Fin ops.length) : Finset (Fin n) :=
  row s ops i (past s H ops i) ops[i].key

/-- Total positive-row point count added by geometric Greedy across `ops`. -/
@[expose] def dequeCost (s : Finset (Fin n)) (H : History n) (ops : List (KeyedOp (Fin n))) : ℕ :=
  ∑ i : Fin ops.length, (touches s H ops i).card

variable {s : Finset (Fin n)} {H : History n} {ops : List (KeyedOp (Fin n))}

private theorem raw_mem (i : Fin ops.length) : ops[i].key ∈ touches s H ops i :=
  mem_row.mpr (.inl rfl)

private theorem live (i : Fin ops.length) :
    touches s H ops i ⊆ ops[i].live (before s ops i) := by
  intro x hx
  rcases mem_row.mp hx with rfl | ⟨_, he⟩
  · exact Finset.mem_insert_self ..
  · have surv := (mem_liveHistory.mp he.1).2
    exact Finset.mem_insert_of_mem (surv.2 i le_rfl surv.1)

private theorem mem_past (k : ℕ) (p : Point n) :
    p ∈ past s H ops k ↔ p ∈ H ∨ ∃ i : Fin ops.length, i.val < k ∧
      p.1 ∈ touches s H ops i ∧ p.2 = (i.val : ℤ) + 1 := by
  induction k with
  | zero => simp [past]
  | succ k ih =>
    rw [past]
    by_cases hk : k < ops.length
    · simp only [hk, ↓reduceDIte, mem_addRow, Nat.cast_add, Nat.cast_one, ih]
      constructor
      · rintro ((h | ⟨i, hi, hm, hr⟩) | ⟨hm, hr⟩)
        · exact .inl h
        · exact .inr ⟨i, by omega, hm, hr⟩
        · exact .inr ⟨⟨k, hk⟩, by simp, hm, hr⟩
      · rintro (h | ⟨i, hi, hm, hr⟩)
        · exact .inl (.inl h)
        · rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hlt | he
          · exact .inl (.inr ⟨i, hlt, hm, hr⟩)
          · have eq : i = ⟨k, hk⟩ := Fin.ext he
            subst i
            exact .inr ⟨hm, hr⟩
    · simp only [hk, ↓reduceDIte, ih]
      apply or_congr_right
      exact exists_congr fun i => and_congr_left fun _ => by have := i.isLt; omega

private theorem past_row_le (hH : ∀ p ∈ H, p.2 ≤ 0) (k : ℕ) {p : Point n}
    (hp : p ∈ past s H ops k) : p.2 ≤ (k : ℤ) := by
  rcases (mem_past k p).mp hp with hpH | ⟨i, hi, _, hr⟩
  · have := hH p hpH
    omega
  · omega

/-- Eager-deletion recurrence for the surviving sub-history of `past`: at step `i`, `liveHistory`
inserts the touched row at `i + 1` and drops keys absent from `before s ops (i + 1)` (retaining
all active columns on a push and pruning column `ops[i].key` on a pop). -/
theorem liveHistory_past_succ (hH : ∀ p ∈ H, p.2 ≤ 0) {i : ℕ} (hi : i < ops.length) :
    liveHistory s ops (i + 1) (past s H ops (i + 1)) =
      (addRow (liveHistory s ops i (past s H ops i)) (touches s H ops ⟨i, hi⟩) (i + 1)).filter
        fun p => p.1 ∈ before s ops (i + 1) := by
  ext p
  simp only [mem_liveHistory, Finset.mem_filter, mem_addRow]
  have hpast : past s H ops (i + 1) =
      addRow (past s H ops i) (touches s H ops ⟨i, hi⟩) (i + 1) := by
    simp only [past, hi, ↓reduceDIte, touches]
    rfl
  rw [hpast, mem_addRow]
  constructor
  · rintro ⟨hp | ⟨hm, hr⟩, hsurv⟩
    · have hle := past_row_le hH i hp
      refine ⟨.inl ⟨hp, by omega, fun k hk hlt => hsurv.2 k (by omega) hlt⟩,
        hsurv.2 (i + 1) le_rfl (by omega)⟩
    · refine ⟨.inr ⟨hm, hr⟩, hsurv.2 (i + 1) le_rfl (by omega)⟩
  · rintro ⟨⟨hp, hsurv⟩ | ⟨hm, hr⟩, hmem⟩
    · refine ⟨.inl hp, by have := hsurv.1; omega, fun k hk hlt => ?_⟩
      rcases (Nat.le_succ_iff.mp hk) with hki | rfl
      · exact hsurv.2 k hki hlt
      · exact hmem
    · refine ⟨.inr ⟨hm, hr⟩, by omega, fun k hk hlt => ?_⟩
      have hki : k = i + 1 := by omega
      exact hki ▸ hmem

private theorem row_append (ys : List (KeyedOp (Fin n))) {i : ℕ} (hi : i ≤ ops.length)
    (G : History n) (a : Fin n) : row s (ops ++ ys) i G a = row s ops i G a := by
  have same (x : Fin n) (d : ℤ) :
      Survives s (ops ++ ys) x d i ↔ Survives s ops x d i := by
    unfold Survives
    apply and_congr_right
    intro _
    constructor <;> intro h k hk hr <;>
      simpa only [before, List.take_append_of_le_length (hk.trans hi)] using h k hk hr
  have hlive : liveHistory s (ops ++ ys) i G = liveHistory s ops i G := by
    ext p
    simp only [mem_liveHistory, same]
  ext x
  simp only [mem_row, hlive]

private theorem past_append (ys : List (KeyedOp (Fin n))) (i : ℕ) (hi : i ≤ ops.length) :
    past s H (ops ++ ys) i = past s H ops i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hk : i < ops.length := by omega
    have hk' : i < (ops ++ ys).length := by simp; omega
    simp only [past, hk, hk', ↓reduceDIte, ih hk.le, List.getElem_append_left hk,
      row_append ys hk.le]

private theorem touches_append (ys : List (KeyedOp (Fin n))) (i : Fin ops.length) :
    touches s H (ops ++ ys) ⟨i, by simp; omega⟩ = touches s H ops i := by
  change row s (ops ++ ys) i _ (ops ++ ys)[i.val].key = row s ops i _ ops[i.val].key
  rw [past_append ys i i.isLt.le, List.getElem_append_left i.isLt, row_append ys i.isLt.le]

private theorem dequeCost_le_append (ys : List (KeyedOp (Fin n))) :
    dequeCost s H ops ≤ dequeCost s H (ops ++ ys) := by
  unfold dequeCost
  let e : Fin ops.length ↪ Fin (ops ++ ys).length :=
    ⟨fun i => ⟨i, by simp; omega⟩,
      fun _ _ h => Fin.ext (congrArg (fun j : Fin (ops ++ ys).length => j.val) h)⟩
  calc
    _ = ∑ j ∈ Finset.univ.map e, (touches s H (ops ++ ys) j).card := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => congrArg Finset.card (touches_append ys i).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Execution

/-! ### Live-key arboral satisfaction and non-empty push coverage -/

section LiveFaithfulness

variable {n : ℕ}

private theorem before_succ_local {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))} {i : ℕ}
    (hi : i < ops.length) : before s ops (i + 1) = ops[i].next (before s ops i) := by
  induction ops generalizing s i with
  | nil => simp at hi
  | cons o ops ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

private theorem legal_allowed_local {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    (hl : Physical.Legal s ops) {i : ℕ} (hi : i < ops.length) :
    ops[i].Allowed (before s ops i) := by
  induction ops generalizing s i with
  | nil => simp at hi
  | cons o ops ih =>
    cases i with
    | zero => exact hl.1
    | succ i => exact ih hl.2 (by simpa using hi)

private theorem exists_closest_in_finset (B : Finset (Fin n)) (hB : B.Nonempty) (a : Fin n) :
    ∃ z' ∈ B, ∀ y ∈ B, keyBetween a z' y → y = z' := by
  by_cases hge : (B.filter (a ≤ ·)).Nonempty
  · refine ⟨(B.filter (a ≤ ·)).min' hge,
      (Finset.mem_filter.mp (Finset.min'_mem _ hge)).1, fun y hy hbet => ?_⟩
    have haz : a ≤ (B.filter (a ≤ ·)).min' hge :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hge)).2
    rw [keyBetween_iff_of_le haz] at hbet
    exact le_antisymm hbet.2 (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy, hbet.1⟩))
  · refine ⟨B.max' hB, Finset.max'_mem _ hB, fun y hy hbet => ?_⟩
    have hza : B.max' hB ≤ a := by
      by_contra hnot
      exact hge ⟨B.max' hB, Finset.mem_filter.mpr ⟨Finset.max'_mem _ hB, le_of_not_ge hnot⟩⟩
    rw [keyBetween_comm, keyBetween_iff_of_le hza] at hbet
    exact le_antisymm (Finset.le_max' _ _ hy) hbet.1

private theorem exists_empty_of_closed_subset {L A : History n} {t : ℕ} {a : Fin n}
    (hbelow : HistoryBelow L t) (hsub : A ⊆ L) (hA : A.Nonempty)
    (hclosed : ∀ p ∈ A, ∀ w ∈ L, inSweepRectangle t a p.1 p.2 w → w ∈ A) :
    ∃ p ∈ A, historyRectangleEmpty L t a p.1 p.2 := by
  let d' := (A.image Prod.snd).max' (hA.image Prod.snd)
  let B := (A.filter fun w => w.2 = d').image Prod.fst
  have hB : B.Nonempty := by
    obtain ⟨q, hqA, hqd⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hA.image Prod.snd))
    exact ⟨q.1, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqA, hqd⟩, rfl⟩⟩
  obtain ⟨z', hz'B, hclosest⟩ := exists_closest_in_finset B hB a
  obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hz'B
  obtain ⟨hpA, hp2⟩ := Finset.mem_filter.mp hpF
  refine ⟨p, hpA, hsub hpA, hbelow p (hsub hpA), fun w hwL hwRect => ?_⟩
  have hwA : w ∈ A := hclosed p hpA w hwL hwRect
  obtain ⟨hbet, hlo, _⟩ := hwRect
  have hw2le : w.2 ≤ d' :=
    Finset.le_max' _ w.2 (Finset.mem_image_of_mem Prod.snd hwA)
  have hw2 : w.2 = d' := le_antisymm hw2le (hp2 ▸ hlo)
  have hw1B : w.1 ∈ B := Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwA, hw2⟩, rfl⟩
  exact Prod.ext (hclosest w.1 hw1B hbet) (hw2.trans hp2.symm)

private theorem keyBetween_trans_left {a b c d : Fin n}
    (h1 : keyBetween a b c) (h2 : keyBetween a c d) : keyBetween a b d :=
  ⟨le_trans (le_min (min_le_left _ _) h1.1) h2.1, le_trans h2.2 (max_le (le_max_left _ _) h1.2)⟩

private theorem keyBetween_outer_of_not_inner {a x z y : Fin n}
    (h1 : keyBetween a z y) (h2 : ¬ keyBetween a x y) : keyBetween x z y ∧ y ≠ x := by
  simp only [keyBetween, min_le_iff, le_max_iff] at h1 h2 ⊢
  grind

private theorem inBox_of_sweep {t : ℕ} {x z : Fin n} {d : ℤ} {r : Point n} (hd : d < (t : ℤ))
    (hr : inSweepRectangle t x z d r) : InBox (x, (t : ℤ)) (z, d) r := by
  obtain ⟨hbet, hlo, hhi⟩ := hr
  exact ⟨hbet.1, hbet.2, by simpa [min_eq_right hd.le] using hlo,
    by simpa [max_eq_left hd.le] using hhi⟩

private theorem arborallySatisfied_cross (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n)))
    (i : ℕ) (G : History n) (a x : Fin n) (hxT : x ∈ row s ops i G a) {q : Point n}
    (hqL : q ∈ liveHistory s ops i G) (hxq : x ≠ q.1) :
    ∃ r ∈ addRow (liveHistory s ops i G) (row s ops i G a) (i + 1),
      InBox (x, ((i + 1 : ℕ) : ℤ)) q r ∧ r ≠ (x, ((i + 1 : ℕ) : ℤ)) ∧ r ≠ q := by
  let L := liveHistory s ops i G
  have hbelow : HistoryBelow L (i + 1) := liveHistory_historyBelow s ops i G
  have hqlt : q.2 < ((i + 1 : ℕ) : ℤ) := hbelow q hqL
  by_cases hxa : x = a
  · subst hxa
    by_cases hempty : historyRectangleEmpty L (i + 1) x q.1 q.2
    · refine ⟨(q.1, ((i + 1 : ℕ) : ℤ)),
        mem_addRow.mpr (.inr ⟨mem_row.mpr (.inr ⟨q.2, hempty⟩), rfl⟩),
        inBox_of_sweep hqlt ⟨⟨min_le_right _ _, le_max_right _ _⟩, hqlt.le, le_rfl⟩,
        fun he => hxq (congrArg Prod.fst he).symm, fun he => hqlt.ne' (congrArg Prod.snd he)⟩
    · have hnot : ¬ ∀ r ∈ L, inSweepRectangle (i + 1) x q.1 q.2 r → r = q := fun hall =>
        hempty ⟨hqL, hqlt, hall⟩
      push Not at hnot
      obtain ⟨r, hrL, hrRect, hrne⟩ := hnot
      exact ⟨r, mem_addRow.mpr (.inl hrL), inBox_of_sweep hqlt hrRect,
        fun he => (hbelow r hrL).ne (congrArg Prod.snd he), hrne⟩
  · obtain ⟨b, hxbL, hblt, hbEmpty⟩ := (mem_row.mp hxT).resolve_left hxa
    by_cases hdb : q.2 ≤ b
    · refine ⟨(x, b), mem_addRow.mpr (.inl hxbL),
        inBox_of_sweep hqlt ⟨⟨min_le_left _ _, le_max_left _ _⟩, hdb, hblt.le⟩,
        fun he => hblt.ne (congrArg Prod.snd he), fun he => hxq (congrArg Prod.fst he)⟩
    · have hbd : b < q.2 := lt_of_not_ge hdb
      let A := L.filter fun w => keyBetween a q.1 w.1 ∧ q.2 ≤ w.2
      have hA : A.Nonempty := ⟨q, Finset.mem_filter.mpr
        ⟨hqL, ⟨min_le_right _ _, le_max_right _ _⟩, le_rfl⟩⟩
      have hclosed : ∀ p ∈ A, ∀ w ∈ L, inSweepRectangle (i + 1) a p.1 p.2 w → w ∈ A := by
        intro p hpA w hwL hwRect
        obtain ⟨_, hpbet, hpge⟩ := Finset.mem_filter.mp hpA
        obtain ⟨hwbet, hwlo, _⟩ := hwRect
        exact Finset.mem_filter.mpr ⟨hwL, keyBetween_trans_left hpbet hwbet, hpge.trans hwlo⟩
      obtain ⟨p, hpA, hpEmpty⟩ :=
        exists_empty_of_closed_subset hbelow (Finset.filter_subset _ _) hA hclosed
      obtain ⟨hpL, hpbet, hpge⟩ := Finset.mem_filter.mp hpA
      have hnot4 : ¬ keyBetween a x p.1 := fun hbet => by
        have hpeq := congrArg Prod.snd
          (hbEmpty p hpL ⟨hbet, (hbd.trans_le hpge).le, (hbelow p hpL).le⟩)
        omega
      obtain ⟨hxzp, hpne⟩ := keyBetween_outer_of_not_inner hpbet hnot4
      refine ⟨(p.1, ((i + 1 : ℕ) : ℤ)),
        mem_addRow.mpr (.inr ⟨mem_row.mpr (.inr ⟨p.2, hpEmpty⟩), rfl⟩),
        inBox_of_sweep hqlt ⟨hxzp, hqlt.le, le_rfl⟩,
        fun he => hpne (congrArg Prod.fst he), fun he => hqlt.ne' (congrArg Prod.snd he)⟩

private theorem arborallySatisfied_addRow_row (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n)))
    (i : ℕ) (G : History n) (a : Fin n)
    (hL : ArborallySatisfied (liveHistory s ops i G)) :
    ArborallySatisfied (addRow (liveHistory s ops i G) (row s ops i G a) (i + 1)) := by
  intro p hpS q hqS hne1 hne2
  rcases mem_addRow.mp hpS with hpL | ⟨hpT, hp2⟩ <;> rcases mem_addRow.mp hqS with hqL | ⟨hqT, hq2⟩
  · obtain ⟨r, hrL, hbox, hrp, hrq⟩ := hL p hpL q hqL hne1 hne2
    exact ⟨r, mem_addRow.mpr (.inl hrL), hbox, hrp, hrq⟩
  · have hqeq : q = (q.1, ((i + 1 : ℕ) : ℤ)) := Prod.ext rfl hq2
    obtain ⟨r, hrS, hbox, hrq, hrp⟩ := arborallySatisfied_cross s ops i G a q.1 hqT hpL hne1.symm
    have hyLo : min p.2 q.2 ≤ r.2 := by
      rw [hq2, min_comm]
      exact hbox.yLo_le
    have hyHi : r.2 ≤ max p.2 q.2 := by
      rw [hq2, max_comm]
      exact hbox.le_yHi
    refine ⟨r, hrS, ⟨min_comm q.1 p.1 ▸ hbox.xLo_le, max_comm q.1 p.1 ▸ hbox.le_xHi, hyLo, hyHi⟩,
      hrp, fun he => hrq (he.trans hqeq)⟩
  · have hpeq : p = (p.1, ((i + 1 : ℕ) : ℤ)) := Prod.ext rfl hp2
    obtain ⟨r, hrS, hbox, hrp, hrq⟩ := arborallySatisfied_cross s ops i G a p.1 hpT hqL hne1
    exact ⟨r, hrS, hpeq.symm ▸ hbox, fun he => hrp (he.trans hpeq), hrq⟩
  · exact (hne2 (hp2.trans hq2.symm)).elim

/-- Every `treeHistory s t` is arborally satisfied (every column is filled downward to the common
floor `-maxDepth t`). -/
theorem arborallySatisfied_treeHistory (s : Finset (Fin n)) (t : BinaryTree (Fin s.card)) :
    ArborallySatisfied (treeHistory s t) := by
  intro p hp q hq hne1 hne2
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨huLo, huHi⟩ := (mem_initialStack t u).mp hu
  obtain ⟨hvLo, hvHi⟩ := (mem_initialStack t v).mp hv
  rcases lt_or_gt_of_ne hne2 with hlt | hgt
  · refine ⟨(s.orderEmbOfFin rfl v.1, u.2),
      Finset.mem_image.mpr ⟨(v.1, u.2), (mem_initialStack t _).mpr ⟨huLo, hlt.le.trans hvHi⟩, rfl⟩,
      ⟨min_le_right _ _, le_max_right _ _, min_le_left _ _, le_max_left _ _⟩,
      fun he => hne1 (Prod.mk.inj he).1.symm,
      fun he => hne2 (Prod.mk.inj he).2⟩
  · refine ⟨(s.orderEmbOfFin rfl u.1, v.2),
      Finset.mem_image.mpr ⟨(u.1, v.2), (mem_initialStack t _).mpr ⟨hvLo, hgt.le.trans huHi⟩, rfl⟩,
      ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩,
      fun he => hne2 (Prod.mk.inj he).2.symm,
      fun he => hne1 (Prod.mk.inj he).1⟩

/-- At step `0`, every point of `treeHistory s t` survives, so `liveHistory` leaves it unchanged. -/
theorem liveHistory_zero_treeHistory (s : Finset (Fin n)) (t : BinaryTree (Fin s.card))
    (ops : List (KeyedOp (Fin n))) :
    liveHistory s ops 0 (treeHistory s t) = treeHistory s t := by
  ext p
  simp only [mem_liveHistory, and_iff_left_iff_imp]
  intro hp
  have hnonpos := treeHistory_nonpositive s t p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  refine ⟨by omega, fun k hk _ => ?_⟩
  have hk0 : k = 0 := by omega
  subst hk0
  exact Finset.orderEmbOfFin_mem s rfl q.1

/-- Every legal live-key Geometric Greedy deque step preserves `ArborallySatisfied` on the
surviving sub-history (both immediately after inserting row `i + 1` and after pruning any popped
extreme key). -/
theorem arborallySatisfied_liveHistory_past {s : Finset (Fin n)} {H : History n}
    {ops : List (KeyedOp (Fin n))} (hH : ∀ p ∈ H, p.2 ≤ 0)
    (hA : ArborallySatisfied (liveHistory s ops 0 H)) (hl : Physical.Legal s ops) :
    (∀ i ≤ ops.length, ArborallySatisfied (liveHistory s ops i (past s H ops i))) ∧
      ∀ i : Fin ops.length,
        ArborallySatisfied
          (addRow (liveHistory s ops i (past s H ops i)) (touches s H ops i) (i.val + 1)) := by
  have hinv : ∀ i ≤ ops.length, ArborallySatisfied (liveHistory s ops i (past s H ops i)) := by
    intro i hi
    induction i with
    | zero => exact hA
    | succ i ih =>
      have hi' : i < ops.length := by omega
      have hstep := arborallySatisfied_addRow_row s ops i (past s H ops i) ops[i].key
        (ih hi'.le)
      rw [liveHistory_past_succ hH hi']
      have hall := legal_allowed_local hl hi'
      have hsub : ∀ p ∈ addRow (liveHistory s ops i (past s H ops i))
          (touches s H ops ⟨i, hi'⟩) (i + 1), p.1 ∈ ops[i].live (before s ops i) := by
        intro p hp
        rcases mem_addRow.mp hp with hpL | ⟨hpT, _⟩
        · have surv := (mem_liveHistory.mp hpL).2
          exact Finset.mem_insert_of_mem (surv.2 i le_rfl surv.1)
        · exact live ⟨i, hi'⟩ hpT
      intro p hp q hq hne1 hne2
      obtain ⟨hpS, hpB⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqS, hqB⟩ := Finset.mem_filter.mp hq
      obtain ⟨r, hrS, hbox, hrp, hrq⟩ := hstep p hpS q hqS hne1 hne2
      refine ⟨r, Finset.mem_filter.mpr ⟨hrS, ?_⟩, hbox, hrp, hrq⟩
      rw [before_succ_local hi'] at hpB hqB ⊢
      cases hpush : ops[i].op.isPush with
      | true =>
        simpa [KeyedOp.next, KeyedOp.live, hpush] using hsub r hrS
      | false =>
        simp only [KeyedOp.next, hpush, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase]
          at hpB hqB ⊢
        have hrne : r.1 ≠ ops[i].key := by
          cases hmin : ops[i].op.isMin with
          | true =>
            have hp_gt : ops[i].key < p.1 :=
              lt_of_le_of_ne (hall.min_le hmin p.1 (hsub p hpS)) hpB.1.symm
            have hq_gt : ops[i].key < q.1 :=
              lt_of_le_of_ne (hall.min_le hmin q.1 (hsub q hqS)) hqB.1.symm
            exact (lt_of_lt_of_le (lt_min hp_gt hq_gt) hbox.xLo_le).ne'
          | false =>
            have hp_lt : p.1 < ops[i].key :=
              lt_of_le_of_ne (hall.le_max hmin p.1 (hsub p hpS)) hpB.1
            have hq_lt : q.1 < ops[i].key :=
              lt_of_le_of_ne (hall.le_max hmin q.1 (hsub q hqS)) hqB.1
            exact (lt_of_le_of_lt hbox.le_xHi (max_lt hp_lt hq_lt)).ne
        exact ⟨hrne, (Finset.mem_insert.mp (hsub r hrS)).resolve_left hrne⟩
  exact ⟨hinv, fun i => arborallySatisfied_addRow_row s ops i (past s H ops i) ops[i].key
    (hinv i i.isLt.le)⟩

/-- Every key in `s` has at least one point in `treeHistory s t`. -/
theorem exists_mem_treeHistory {s : Finset (Fin n)} (t : BinaryTree (Fin s.card))
    {x : Fin n} (hx : x ∈ s) : ∃ d : ℤ, (x, d) ∈ treeHistory s t := by
  let e := s.orderIsoOfFin rfl
  refine ⟨commonFloor t, Finset.mem_image.mpr ⟨(e.symm ⟨x, hx⟩, commonFloor t),
    (mem_initialStack t _).mpr ⟨le_rfl, commonFloor_le_topRow t _⟩, ?_⟩⟩
  change (s.orderEmbOfFin rfl (e.symm ⟨x, hx⟩), commonFloor t) = (x, commonFloor t)
  exact Prod.ext (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)) rfl

/-- When initial nonpositive history `H` places a point in every column of `s`, every step whose
incoming live set `before s ops i` is nonempty touches at least one existing live key in
`before s ops i` (hence every legal push into a nonempty state touches at least one live key
distinct from the newly pushed key). -/
theorem exists_mem_before_touched_of_nonempty {s : Finset (Fin n)} {H : History n}
    {ops : List (KeyedOp (Fin n))} (hH : ∀ p ∈ H, p.2 ≤ 0)
    (hcov : ∀ x ∈ s, ∃ d : ℤ, (x, d) ∈ H) (i : Fin ops.length)
    (hne : (before s ops i).Nonempty) :
    ∃ x ∈ before s ops i, x ∈ touches s H ops i := by
  have hliveCov : ∀ k ≤ ops.length, ∀ x ∈ before s ops k,
      ∃ d : ℤ, (x, d) ∈ liveHistory s ops k (past s H ops k) := by
    intro k hk
    induction k with
    | zero =>
      intro x hx
      obtain ⟨d, hdH⟩ := hcov x hx
      have hd0 := hH (x, d) hdH
      refine ⟨d, mem_liveHistory.mpr ⟨hdH, by omega, fun j hj _ => ?_⟩⟩
      have hj0 : j = 0 := by omega
      exact hj0 ▸ hx
    | succ k ih =>
      intro x hx
      have hk' : k < ops.length := by omega
      rw [liveHistory_past_succ hH hk']
      by_cases hxe : x = ops[k].key
      · refine ⟨((k + 1 : ℕ) : ℤ), Finset.mem_filter.mpr
          ⟨mem_addRow.mpr (.inr ⟨hxe ▸ raw_mem ⟨k, hk'⟩, rfl⟩), hx⟩⟩
      · have hxprev : x ∈ before s ops k := by
          rw [before_succ_local hk'] at hx
          unfold KeyedOp.next at hx
          split at hx <;> simpa [hxe] using hx
        obtain ⟨d, hd⟩ := ih hk'.le x hxprev
        exact ⟨d, Finset.mem_filter.mpr ⟨mem_addRow.mpr (.inl hd), hx⟩⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨d, hd⟩ := hliveCov i.val i.isLt.le y hy
  obtain ⟨p, hpL, hpEmpty⟩ := exists_empty_of_closed_subset
    (liveHistory_historyBelow s ops i (past s H ops i)) Finset.Subset.rfl ⟨(y, d), hd⟩
    (fun _ _ _ hw _ => hw)
  have hsurv := (mem_liveHistory.mp hpL).2
  exact ⟨p.1, hsurv.2 i le_rfl hsurv.1, mem_row.mpr (.inr ⟨p.2, hpEmpty⟩)⟩

end LiveFaithfulness

/-! ### Lifted snapshot and linear bounds -/

section Snapshot

private def encIndex {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (i : Fin rs.length) :
    Fin ops.length :=
  Fin.cast L.length_eq.symm i

private def encMarks {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (i : Fin rs.length) : Finset (Fin n) :=
  touches s H ops (encIndex L i)

private theorem encLive {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (i : Fin rs.length) : encMarks L H i ⊆ L.activeKeys i :=
  live (encIndex L i)

private theorem encRaw {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (i : Fin rs.length) : (L.atOp i).key ∈ encMarks L H i :=
  raw_mem (encIndex L i)

private theorem previous_mem {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (hH : ∀ p ∈ H, p.2 ≤ 0) (i : Fin rs.length) {x : Fin n} {d : ℤ}
    (hd : 0 < d) (ht : d < Lift.time i) :
    (x, d) ∈ Lift.physicalGrid (encMarks L H) ↔ (x, d) ∈ past s H ops i := by
  rw [Lift.mem_physicalGrid, mem_past]
  constructor
  · rintro ⟨j, hx, hr⟩
    refine .inr ⟨encIndex L j, ?_, hx, hr⟩
    change d = (j.val : ℤ) + 1 at hr
    change d < (i.val : ℤ) + 1 at ht
    change j.val < i.val
    omega
  · rintro (h | ⟨j, _, hx, hr⟩)
    · exact ((not_le.mpr hd) (hH (x, d) h)).elim
    · exact ⟨Fin.cast L.length_eq j, hx, hr⟩

private theorem compare_heights {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (hH : ∀ p ∈ H, p.2 ≤ 0) (i : Fin rs.length) {x : Fin n} (hm : x ∈ encMarks L H i)
    (hn : x ≠ (L.atOp i).key) (z : Fin n) (hzBefore : z ∈ before s ops i)
    (hz : keyBetween (L.atOp i).key x z) (hne : z ≠ x) :
    let d := fun k => colHeightBelow (Lift.physicalGrid (encMarks L H)) k (Lift.time i)
    d z ≤ d x ∧ (0 < d x → d z < d x) := by
  let d := fun k => colHeightBelow (Lift.physicalGrid (encMarks L H)) k (Lift.time i)
  change d z ≤ d x ∧ (0 < d x → d z < d x)
  obtain ⟨b, hbLive, hblt, hbEmpty⟩ := (mem_row.mp hm).resolve_left hn
  by_cases hp : 0 < d z
  · obtain ⟨hzm, hzt⟩ := colHeightBelow_mem_of_pos hp
    have hzSurv : Survives s ops z (d z) i := by
      apply survives_of_no_update (j := encIndex L i) (d z) hzt hzBefore
      intro k hkj hdk hk
      change k < i.val at hkj
      let a : Fin rs.length := ⟨k, lt_trans hkj i.isLt⟩
      have hmem : (z, Lift.time a) ∈ Lift.physicalGrid (encMarks L H) :=
        (Lift.mem_physicalGrid (encMarks L H) _).mpr ⟨a, hk ▸ encRaw L H a, rfl⟩
      have hta : Lift.time a < Lift.time i := by
        unfold Lift.time
        exact_mod_cast Nat.add_lt_add_right hkj 1
      have ha := le_colHeightBelow_of_mem hmem hta
      change Lift.time a ≤ d z at ha
      exact (not_lt_of_ge ha) hdk
    have hb : d z < b := by
      by_contra! hb
      have hdz : d z ≤ (((encIndex L i).val + 1 : ℕ) : ℤ) := by
        unfold Lift.time at hzt
        change d z < (i.val : ℤ) + 1 at hzt
        change d z ≤ ((i.val + 1 : ℕ) : ℤ)
        omega
      have hzLive : (z, d z) ∈ liveHistory s ops i (past s H ops i) :=
        mem_liveHistory.mpr ⟨(previous_mem L H hH i hp hzt).mp hzm, hzSurv⟩
      have hq := hbEmpty (z, d z) hzLive ⟨hz, hb, hdz⟩
      exact hne (congrArg Prod.fst hq)
    have hbt : b < Lift.time i := by simpa [Lift.time, encIndex] using hblt
    have hbx : b ≤ d x := le_colHeightBelow_of_mem
      ((previous_mem L H hH i (hp.trans hb) hbt).mpr (mem_liveHistory.mp hbLive).1) hbt
    exact ⟨hb.le.trans hbx, fun _ => hb.trans_le hbx⟩
  · have hz0 := le_of_not_gt hp
    exact ⟨hz0.trans (colHeightBelow_nonneg ..), fun hx => hz0.trans_lt hx⟩

private theorem grid_endpoint_eq {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    {i : Fin rs.length} {w : encMarks L H i} (hw : w.val = (L.atOp i).key) :
    L.column i ⟨w.val, encLive L H i w.property⟩ = L.labeled.accesses[i.val]'(by simp) := by
  have he : (⟨w.val, encLive L H i w.property⟩ : L.activeKeys i) =
      ⟨(L.atOp i).key, Finset.mem_insert_self ..⟩ := Subtype.ext hw
  exact (congrArg (L.column i) he).trans
    ((L.column_endpoint i).trans (L.labeled.getElem_accesses i.val (by simp)).symm)

private theorem weaklyVisible_grid {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (hH : ∀ p ∈ H, p.2 ≤ 0) :
    WeaklyVisible L.labeled.accesses (L.grid (encMarks L H) (encLive L H)) := by
  intro p hp
  obtain ⟨i, w, hx, ht⟩ := L.mem_grid.mp hp
  refine ⟨i.val, by simp, by simpa [Lift.time] using ht, fun hne => ?_⟩
  let x : L.activeKeys i := ⟨w.val, encLive L H i w.property⟩
  have hne' : w.val ≠ (L.atOp i).key := fun h => hne (hx.trans (grid_endpoint_eq L H h))
  rw [L.labeled.getElem_accesses i.val (by simp), hx, ht]
  apply L.weakRecord (encLive L H) (encRaw L H) i x hne'
  intro y hyBefore hbetween
  by_cases hy : y = w.val
  · exact hy ▸ le_rfl
  · exact (compare_heights L H hH i w.property hne' y hyBefore hbetween hy).1

private theorem isStrictlyVisible_of_mem_grid {n : ℕ} {s : Finset (Fin n)}
    {ops : List (KeyedOp (Fin n))} {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs)
    (H : History n) (hH : ∀ p ∈ H, p.2 ≤ 0) {p : Point rs.length}
    (hp : p ∈ L.grid (encMarks L H) (encLive L H))
    (hraw : p ∉ initialGrid L.labeled.accesses)
    (hpos : 0 < colHeightBelow (L.grid (encMarks L H) (encLive L H)) p.1 p.2) :
    IsStrictlyVisible L.labeled.accesses (L.grid (encMarks L H) (encLive L H)) p := by
  obtain ⟨i, w, hx, ht⟩ := L.mem_grid.mp hp
  let x : L.activeKeys i := ⟨w.val, encLive L H i w.property⟩
  have hne : w.val ≠ (L.atOp i).key := fun h =>
    hraw (mem_initialGrid_iff.mpr
      ⟨i.val, by simp, Prod.ext (hx.trans (grid_endpoint_eq L H h))
        (by simpa [Lift.time] using ht)⟩)
  rw [hx, ht] at hpos
  change 0 < colHeightBelow (L.grid _ _) (L.column i x) (Lift.time i) at hpos
  rw [L.height_nonraw (encLive L H) (encRaw L H) i x hne] at hpos
  refine ⟨i.val, by simp, by simpa [Lift.time] using ht, ?_⟩
  rw [L.labeled.getElem_accesses i.val (by simp), hx, ht]
  apply L.strictRecord (encLive L H) (encRaw L H) i x hne hpos
  intro y hyBefore hbetween hy
  exact (compare_heights L H hH i w.property hne y hyBefore hbetween hy).2 hpos

private theorem card_le_profile {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (hH : ∀ p ∈ H, p.2 ≤ 0) :
    let G := L.grid (encMarks L H) (encLive L H)
    G.card ≤ 3 * (L.labeled.accesses.length + twoDirectionProfile L.labeled.accesses 1 G) := by
  let G := L.grid (encMarks L H) (encLive L H)
  have hgrid :
      G.card ≤ 2 * L.labeled.accesses.length + (strictlyVisible L.labeled.accesses G).card :=
    card_grid_le_twice_length_add_representatives
      (fun _ hp => ((weaklyVisible_grid L H hH).row_bounds hp).1)
      L.labeled.length_accesses.ge
      fun _ hp hraw hpos => isStrictlyVisible_of_mem_grid L H hH hp hraw hpos
  have hrep := card_representatives_le_length_add_twoDirectionProfile_one L.labeled.accesses G
  dsimp only [G] at hgrid hrep ⊢
  omega

private theorem card_eq_dequeCost {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n) :
    (L.grid (encMarks L H) (encLive L H)).card = dequeCost s H ops := by
  rw [L.grid_card, dequeCost, List.sum_ofFn]
  exact Fintype.sum_equiv (Fin.castOrderIso L.length_eq.symm).toEquiv _ _ (fun _ => rfl)

end Snapshot

/-! ### Headline Greedy deque theorems -/

/-- Uniform linear touch bound for live-key (eager-deletion) geometric Greedy under legal keyed
deque updates, for the larger abstract nonpositive-history row process (`∀ p ∈ H, p.2 ≤ 0`) in
which `Physical.Legal` and `Physical.Survives` depend on the separate live key set `s` rather than
`H`. -/
theorem exists_greedy_dequeCost_linear :
    ∃ C : ℕ, ∀ {n : ℕ} (s : Finset (Fin n)) (H : History n) (ops : List (KeyedOp (Fin n))),
      (∀ p ∈ H, p.2 ≤ 0) → Physical.Legal s ops →
      dequeCost s H ops ≤ C * (s.card + ops.length) := by
  obtain ⟨C, hC⟩ := exists_card_le_mul_length_of_mul_profile_budget_of_length_eq 5 3
  refine ⟨2 * C, fun {n} s H ops hH hl => ?_⟩
  obtain ⟨u, rs, hlabel, hsync⟩ := hl.exists_synchronized
  let L : Lift s (Physical.drain s ops) u rs := ⟨hlabel, hsync⟩
  have hp := hC pattern24315 rs.length L.labeled.accesses (L.grid (encMarks L H) (encLive L H))
    L.labeled.length_accesses (weaklyVisible_grid L H hH) L.labeled.avoids24315
    (card_le_profile L H hH)
  rw [card_eq_dequeCost, L.labeled.length_accesses, ← L.length_eq] at hp
  have hlen := congrArg List.length (Physical.shape_drain hl)
  simp only [List.length_map, length_drain hl.shape] at hlen
  have hi : pushCount (ops.map KeyedOp.op) ≤ ops.length := by
    simpa [pushCount] using List.countP_le_length (p := DequeOp.isPush) (l := ops.map KeyedOp.op)
  calc
    dequeCost s H ops ≤ dequeCost s H (Physical.drain s ops) := dequeCost_le_append _
    _ ≤ C * (Physical.drain s ops).length := hp
    _ ≤ C * (2 * (s.card + ops.length)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * C * (s.card + ops.length) := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]

/-- Uniform linear touch bound for live-key (eager-deletion) geometric Greedy starting from any
initial tree `t : BinaryTree (Fin s.card)` embedded onto `s : Finset (Fin n)` via `treeHistory`
(capturing the literal initial-BST model when `SearchTree.Ordered t` and
`SearchTree.elements t = Finset.univ`, and otherwise filling every rank column through its negated
zero-based `SearchTree.depth`, including unsuccessful searches; depth `0` for `.nil`), allowing
arbitrary legal insertions, deletions, and reinsertions of physical keys. -/
theorem exists_greedy_dequeCost_fromTree_linear :
    ∃ C : ℕ, ∀ {n : ℕ} (s : Finset (Fin n)) (t : BinaryTree (Fin s.card))
      (ops : List (KeyedOp (Fin n))), Physical.Legal s ops →
      dequeCost s (treeHistory s t) ops ≤ C * (s.card + ops.length) := by
  obtain ⟨C, hC⟩ := exists_greedy_dequeCost_linear
  exact ⟨C, fun s t ops hl => hC s _ ops (treeHistory_nonpositive s t) hl⟩

end Cslib.DataStructure.SplayTree.Deque.Greedy
