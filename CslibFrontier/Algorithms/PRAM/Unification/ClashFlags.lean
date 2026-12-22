/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.ChildRequests
import CslibFrontier.Computability.PRAM.IndexedRead
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Per-vertex constructor clash flags

A constructor lane compares its tag with the original tag of its published
class anchor. A variable lane writes zero immediately, even when its class's
anchor word is the sentinel. Each lane has its own flag cell after the round's
other buffers.

## Main results

`stage_spec` writes one bit for each of `n` vertices. The stage takes at most
19 steps, `1 + 18 * n` work and `4 * n` local words. `all_zero_iff_homogeneous`
shows that every flag is zero exactly when all constructors in each class agree.
-/

public section

namespace Cslib.PRAM.ClashFlags

open Cslib.WordRAM (Fits)

variable {n s P M w : ℕ}

/-- Original vertex metadata and published anchors, indexed by class. -/
structure Inputs (n : ℕ) where
  /-- Current class label of each original vertex. -/
  label : Fin n → Fin n
  /-- Constructor tag of each vertex, with zero reserved for variables. -/
  tag : Fin n → ℕ
  /-- The raw published anchor; a class without constructors may use a sentinel. -/
  anchor : Fin n → ℕ

/-- A constructor vertex's class anchor is an original vertex. -/
structure Bounds (input : Inputs n) : Prop where
  /-- In-bounds anchor for every constructor. -/
  anchor : ∀ i, input.tag i ≠ 0 → input.anchor (input.label i) < n

/-- The class anchor of a constructor vertex. -/
@[expose] def Bounds.anchorOf {input : Inputs n} (bounds : Bounds input)
    (i : Fin n) (hi : input.tag i ≠ 0) : Fin n :=
  ⟨input.anchor (input.label i), bounds.anchor i hi⟩

/-- The flag for a constructor comparing unequal with its class anchor's tag.
Variables always have flag zero. -/
@[expose] def bit (input : Inputs n) (bounds : Bounds input) (i : Fin n) : ℕ :=
  if hi : input.tag i ≠ 0 then
    if input.tag i = input.tag (bounds.anchorOf i hi) then 0 else 1
  else 0

/-- A clash flag fits in a single bit. -/
theorem bit_le_one (input : Inputs n) (bounds : Bounds input) (i : Fin n) :
    bit input bounds i ≤ 1 := by
  unfold bit
  split
  · split <;> decide
  · decide

/-- Constructor tags are homogeneous within every current class. -/
@[expose] def Homogeneous (input : Inputs n) : Prop :=
  ∀ i j, input.tag i ≠ 0 → input.tag j ≠ 0 →
    input.label i = input.label j → input.tag i = input.tag j

/-- All flags are zero exactly when constructor tags are homogeneous, provided
each constructor's class anchor is itself a constructor of that same class. -/
theorem all_zero_iff_homogeneous (input : Inputs n) (bounds : Bounds input)
    (hanchor : ∀ i (hi : input.tag i ≠ 0),
      input.tag (bounds.anchorOf i hi) ≠ 0 ∧ input.label (bounds.anchorOf i hi) = input.label i) :
    (∀ i, bit input bounds i = 0) ↔ Homogeneous input := by
  constructor
  · intro h i j hi hj hlabel
    have matchTag (k) (hk : input.tag k ≠ 0) :
        input.tag k = input.tag (bounds.anchorOf k hk) := by
      have hz := h k
      rw [bit, dite_eq_left hk] at hz
      by_contra hne
      simp [hne] at hz
    have ha : bounds.anchorOf i hi = bounds.anchorOf j hj :=
      Fin.ext (congrArg input.anchor hlabel)
    exact (matchTag i hi).trans ((congrArg input.tag ha).trans (matchTag j hj).symm)
  · intro h i
    by_cases hi : input.tag i ≠ 0
    · obtain ⟨hc, hlabel⟩ := hanchor i hi
      have htag := h i (bounds.anchorOf i hi) hi hc hlabel.symm
      simp [bit, htag]
    · simp [bit, hi]

/-- Original labels and tags and the published anchor block agree with the
logical vertex data. -/
structure Reads (layout : ChildRequests.Layout n s M) (input : Inputs n)
    (memory : Memory M w) : Prop where
  /-- The original label block. -/
  labels : ∀ i, (memory (layout.components.labels.cell i)).val = (input.label i).val
  /-- The original constructor tag block. -/
  tags : ∀ i, (memory (layout.tag i)).val = input.tag i
  /-- The anchor block indexed by class. -/
  anchors : ∀ c, (memory (layout.anchors.cell c)).val = input.anchor c

private def flagExpr (layout : ChildRequests.Layout n s M) (i : Fin n) : Expr :=
  let original := Expr.readAt (layout.tag i)
  let anchor := Expr.readIndexed layout.base (Expr.readAt (layout.components.labels.cell i))
  let representative := Expr.readIndexed (layout.base + 2 * n) anchor
  .select original (.select (.equal original representative) (.literal 0) (.literal 1))
    (.literal 0)

/-- Each vertex writes its clash flag, leaving any extra processors idle. -/
def stage (P : ℕ) (layout : ChildRequests.Layout n s M) (flags : Block n M) : Stage P :=
  flags.write (flagExpr layout)

private theorem flag_eval (layout : ChildRequests.Layout n s M) (input : Inputs n)
    (bounds : Bounds input) (memory : Memory M w) (width : M ≤ 2 ^ w)
    (reads : Reads layout input memory) (i : Fin n) :
    Evaluates memory (flagExpr layout i) (bit input bounds i) 16 3 := by
  have one : Fits w 1 := lt_of_lt_of_le (by have := layout.capacity; have := i.isLt; omega) width
  have zero := Evaluates.literal memory (one.of_le (Nat.zero_le 1))
  have orig := Evaluates.readAt memory (layout.tag i) (Fin.val_lt_of_le _ width)
  rw [reads.tags] at orig
  refine Evaluates.select (t₂ := 13) (r₂ := 3) orig ?_
  by_cases hi : input.tag i ≠ 0
  · rw [ite_eq_right hi]
    have label := Evaluates.readAt memory (layout.components.labels.cell i)
      (Fin.val_lt_of_le _ width)
    rw [reads.labels] at label
    have anchor := label.readIndexed (base := layout.base)
      (addr := layout.anchors.cell (input.label i)) rfl (Fin.val_lt_of_le _ width)
    rw [reads.anchors] at anchor
    have tag := anchor.readIndexed (base := layout.base + 2 * n)
      (addr := layout.tag (bounds.anchorOf i hi)) rfl (Fin.val_lt_of_le _ width)
    rw [reads.tags] at tag
    refine Evaluates.select (t₂ := 1) (r₂ := 1) (orig.equal tag one) ?_
    by_cases h : input.tag i = input.tag (bounds.anchorOf i hi)
    · simpa [bit, hi, h] using zero
    · simpa [bit, hi, h] using Evaluates.literal memory one
  · simpa [bit, hi, not_ne_iff.mp hi] using
      zero.mono (show 1 ≤ 13 by decide) (show 1 ≤ 3 by decide)

/-- The clash stage writes its bits in at most nineteen parallel steps, with
linear work and four local words per live lane. Other shared cells are preserved. -/
theorem stage_spec (hP : n ≤ P) (layout : ChildRequests.Layout n s M)
    (input : Inputs n) (bounds : Bounds input) (memory : Memory M w)
    (hwidth : M ≤ 2 ^ w) (hread : Reads layout input memory) (flags : Block n M)
    (rule : WriteRule) :
    (Program.stage (stage P layout flags)).FramedSpec rule memory
      (Set.range flags.cell) ⟨19, 1 + n * 18, M + 4 * n⟩
      (fun m => ∀ i, (m (flags.cell i)).val = bit input bounds i) := by
  simpa only [Nat.mul_comm n 4, stage] using
    flags.write_spec hP (fun _ => Fin.val_lt_of_le _ hwidth)
      (flag_eval layout input bounds memory hwidth hread) rule

end Cslib.PRAM.ClashFlags
