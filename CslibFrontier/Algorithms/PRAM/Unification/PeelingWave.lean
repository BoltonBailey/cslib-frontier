/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Block
public import CslibFrontier.Computability.PRAM.Specification
import CslibFrontier.Computability.PRAM.IndexedRead
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# A binary terminal peeling wave

For each quotient class, a tag distinguishes a leaf from an arrow. An arrow has
two child class IDs. A leaf marks itself done. An arrow reads both children's
done bits from the snapshot and writes their conjunction. Each active lane
writes only its own done bit.

## Main results

`peelingStage_spec` computes the next marks from the old snapshot under either
write rule. For `n` vertices it takes at most 17 steps, `1 + 16 * n` work
and `4 * n` local words. Only the marks can change.
-/

public section

namespace Cslib.PRAM

open Cslib.WordRAM (BinOp Fits)

variable {n M P w : ℕ}

/-- Locations of the fields for a binary descriptor table and its done bits. -/
structure BinaryPeelingLayout (n M : ℕ) where
  /-- The tag is zero at leaves and one at arrows. -/
  tag : Block n M
  /-- The left child class ID at an arrow. -/
  left : Block n M
  /-- The right child class ID at an arrow. -/
  right : Block n M
  /-- The done bit for every class. -/
  done : Block n M

/-- Four consecutive peeling blocks beginning at the fresh address `base`. -/
@[expose] def BinaryPeelingLayout.contiguous (base : ℕ)
    (hcap : base + 4 * n ≤ M) : BinaryPeelingLayout n M where
  tag := ⟨base, by omega⟩
  left := ⟨base + n, by omega⟩
  right := ⟨base + 2 * n, by omega⟩
  done := ⟨base + 3 * n, by omega⟩

/-- Validity of a binary descriptor table on a snapshot. Leaf child fields are ignored. -/
structure BinaryPeelingInput (layout : BinaryPeelingLayout n M) (memory : Memory M w) : Prop where
  /-- Each class has either the leaf or arrow tag. -/
  tagBit : ∀ i, (memory (layout.tag.cell i)).val ≤ 1
  /-- Each done entry is Boolean. -/
  doneBit : ∀ i, (memory (layout.done.cell i)).val ≤ 1
  /-- The left child of an arrow is a class ID. -/
  leftBound : ∀ i, (memory (layout.tag.cell i)).val = 1 →
    (memory (layout.left.cell i)).val < n
  /-- The right child of an arrow is a class ID. -/
  rightBound : ∀ i, (memory (layout.tag.cell i)).val = 1 →
    (memory (layout.right.cell i)).val < n

private def mark (layout : BinaryPeelingLayout n M) (i : Fin n) : Expr :=
  .select (.readAt (layout.tag.cell i))
    (.bin .and
      (.readIndexed layout.done.base (.readAt (layout.left.cell i)))
      (.readIndexed layout.done.base (.readAt (layout.right.cell i))))
    (.literal 1)

/-- One simultaneous update of the marks from both child columns. -/
def peelingStage (layout : BinaryPeelingLayout n M) : Stage P :=
  layout.done.write (mark layout)

private theorem boolean_and_spec {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (a &&& b) ≤ 1 ∧ ((a &&& b) = 1 ↔ a = 1 ∧ b = 1) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide

private def nextBit {layout : BinaryPeelingLayout n M} {memory : Memory M w}
    (input : BinaryPeelingInput layout memory) (i : Fin n) : ℕ :=
  if h : (memory (layout.tag.cell i)).val = 0 then 1 else
    have arrow : (memory (layout.tag.cell i)).val = 1 := by have := input.tagBit i; omega
    let l := layout.done.cell ⟨_, input.leftBound i arrow⟩
    let r := layout.done.cell ⟨_, input.rightBound i arrow⟩
    (memory l).val &&& (memory r).val

private theorem mark_eval {layout : BinaryPeelingLayout n M} {memory : Memory M w}
    (input : BinaryPeelingInput layout memory) (width : max 2 M ≤ 2 ^ w) (i : Fin n) :
    Evaluates memory (mark layout i) (nextBit input i) 14 3 := by
  have addr := (le_max_right 2 M).trans width
  have one : Fits w 1 := (show 1 < 2 by decide).trans_le ((le_max_left 2 M).trans width)
  refine Evaluates.select (t₂ := 11) (r₂ := 3)
    (Evaluates.readAt memory (layout.tag.cell i) (Fin.val_lt_of_le _ addr)) ?_
  unfold nextBit
  split
  next =>
    exact (Evaluates.literal memory one).mono (by decide) (by decide)
  next h =>
    have arrow : (memory (layout.tag.cell i)).val = 1 := by have := input.tagBit i; omega
    let l := Fin.mk _ (input.leftBound i arrow)
    let r := Fin.mk _ (input.rightBound i arrow)
    have left := (Evaluates.readAt memory (layout.left.cell i)
      (Fin.val_lt_of_le _ addr)).readIndexed
      (base := layout.done.base) (addr := layout.done.cell l) rfl (Fin.val_lt_of_le _ addr)
    have right := (Evaluates.readAt memory (layout.right.cell i)
      (Fin.val_lt_of_le _ addr)).readIndexed
      (base := layout.done.base) (addr := layout.done.cell r) rfl (Fin.val_lt_of_le _ addr)
    exact Evaluates.bin (op := .and) left right
      (one.of_le (boolean_and_spec (input.doneBit l) (input.doneBit r)).1)

private theorem nextBit_spec {layout : BinaryPeelingLayout n M} {memory : Memory M w}
    (input : BinaryPeelingInput layout memory) (i : Fin n) :
    nextBit input i ≤ 1 ∧
      (nextBit input i = 1 ↔
        (memory (layout.tag.cell i)).val = 0 ∨
          ∃ l r : Fin n, l.val = (memory (layout.left.cell i)).val ∧
            r.val = (memory (layout.right.cell i)).val ∧
            (memory (layout.done.cell l)).val = 1 ∧
            (memory (layout.done.cell r)).val = 1) := by
  by_cases hLeaf : (memory (layout.tag.cell i)).val = 0
  · simp [nextBit, hLeaf]
  · have hArrow : (memory (layout.tag.cell i)).val = 1 := by
      have := input.tagBit i
      omega
    let l : Fin n := ⟨_, input.leftBound i hArrow⟩
    let r : Fin n := ⟨_, input.rightBound i hArrow⟩
    have hand := boolean_and_spec (input.doneBit l) (input.doneBit r)
    simp only [nextBit, hLeaf, false_or]
    refine ⟨hand.1, hand.2.trans ?_⟩
    constructor
    · intro h
      exact ⟨l, r, rfl, rfl, h.1, h.2⟩
    · rintro ⟨left, right, hleft, hright, hl, hr⟩
      have hl' : left = l := Fin.ext hleft
      have hr' : right = r := Fin.ext hright
      exact ⟨hl' ▸ hl, hr' ▸ hr⟩

/-- A snapshot update marks leaves and nodes with two previously marked children. -/
@[expose] def BinaryPeelingLayout.MarkStep (layout : BinaryPeelingLayout n M)
    (before after : Memory M w) : Prop :=
  ∀ i, (after (layout.done.cell i)).val ≤ 1 ∧
    ((after (layout.done.cell i)).val = 1 ↔
      (before (layout.tag.cell i)).val = 0 ∨
        ∃ l r : Fin n, l.val = (before (layout.left.cell i)).val ∧
          r.val = (before (layout.right.cell i)).val ∧
          (before (layout.done.cell l)).val = 1 ∧
          (before (layout.done.cell r)).val = 1)

/-- A peeling wave marks every leaf and exactly those arrows whose children were
both done in the snapshot. The new marks are bits. The wave leaves other shared
cells untouched and uses linear work and local space. -/
theorem peelingStage_spec {layout : BinaryPeelingLayout n M} {memory : Memory M w}
    (lanes : n ≤ P) (width : max 2 M ≤ 2 ^ w) (input : BinaryPeelingInput layout memory)
    (rule : WriteRule) :
    (Program.stage (peelingStage layout : Stage P)).FramedSpec rule memory
      (Set.range layout.done.cell) ⟨17, 1 + 16 * n, M + 4 * n⟩
      (layout.MarkStep memory) := by
  have addr := (le_max_right 2 M).trans width
  rw [Nat.mul_comm 16 n, Nat.mul_comm 4 n]
  refine (layout.done.write_spec lanes (fun _ => Fin.val_lt_of_le _ addr)
    (mark_eval input width) rule).map ?_
  intro after stored i
  rw [stored]
  exact nextBit_spec input i

end Cslib.PRAM
