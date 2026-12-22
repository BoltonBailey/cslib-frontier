/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.ChildRequests
public import CslibFrontier.Algorithms.PRAM.Unification.PeelingWave
import CslibFrontier.Computability.PRAM.BlockWrite
import CslibFrontier.Computability.PRAM.IndexedRead

/-!
# Materializing binary peeling descriptors

The binary quotient table has one row per class ID. An in-bounds published
anchor marks an arrow. Its children are the class labels of the two vertices
at the start of the anchor's child segment. A sentinel marks a leaf, so its
child fields are initialized to zero without visiting an anchor's segment.

## Main results

`prepare_spec` writes the tags, two ordered child columns and initial zero marks.
For `n` rows it takes at most 53 steps, `4 + 49 * n` work and `3 * n` local words.
`Materialized.peelingInput` verifies that the new table is ready for peeling.
-/

public section

namespace Cslib.PRAM.QuotientSetup

open WordRAM (Fits)
open ChildRequests (Inputs)

variable {n s M P w : ℕ}

/-- Each occupied class has two readable slots at its anchor's segment start. -/
structure Bounds (input : Inputs n s) : Prop where
  /-- The second child, and therefore the first child, is inside the slot arena. -/
  binary (c : Fin n) (h : input.anchor c < n) :
    input.start ⟨input.anchor c, h⟩ + 1 < s

/-- An occupied class is an arrow row. -/
@[expose] def tag (input : Inputs n s) (c : Fin n) : ℕ :=
  if input.anchor c < n then 1 else 0

/-- The slot at the requested side of the occupied class anchor's binary segment. -/
@[expose] def childSlot {input : Inputs n s} (bounds : Bounds input)
    (c : Fin n) (h : input.anchor c < n) (side : Fin 2) : Fin s :=
  ⟨input.start ⟨input.anchor c, h⟩ + side.val, by
    have := bounds.binary c h
    have := side.isLt
    omega⟩

/-- The child class of an occupied row, or the dummy word zero for a leaf. -/
@[expose] def childClass {input : Inputs n s} (bounds : Bounds input)
    (c : Fin n) (side : Fin 2) : ℕ :=
  if h : input.anchor c < n then (input.label (input.child (childSlot bounds c h side))).val else 0

/-- The materialized table agrees with the packed input and has no done rows yet. -/
structure Materialized (layout : BinaryPeelingLayout n M) (input : Inputs n s)
    (bounds : Bounds input) (memory : Memory M w) : Prop where
  /-- The tag marks occupation by a binary constructor. -/
  tagWord : ∀ c, (memory (layout.tag.cell c)).val = tag input c
  /-- The left child class or zero at a leaf. -/
  leftWord : ∀ c, (memory (layout.left.cell c)).val = childClass bounds c 0
  /-- The right child class or zero at a leaf. -/
  rightWord : ∀ c, (memory (layout.right.cell c)).val = childClass bounds c 1
  /-- Done starts at zero everywhere. -/
  doneWord : ∀ c, (memory (layout.done.cell c)).val = 0

/-- An exact materialization is a valid input to the binary peeling wave. -/
theorem Materialized.peelingInput {layout : BinaryPeelingLayout n M} {input : Inputs n s}
    {bounds : Bounds input} {memory : Memory M w} (h : Materialized layout input bounds memory) :
    BinaryPeelingInput layout memory := by
  have hc (i : Fin n) (side : Fin 2) : childClass bounds i side < n := by
    unfold childClass
    split
    · exact Fin.isLt _
    · exact (Nat.zero_le i.val).trans_lt i.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [h.tagWord, tag]
    split <;> decide
  · intro i
    rw [h.doneWord]
    decide
  · intro i _
    rw [h.leftWord]
    exact hc i 0
  · intro i _
    rw [h.rightWord]
    exact hc i 1

private def tagCode (source : ChildRequests.Layout n s M) (c : Fin n) : Expr :=
  .less (Expr.readAt (source.anchors.cell c)) (.literal n)

private def childCode (source : ChildRequests.Layout n s M) (side : Fin 2) (c : Fin n) : Expr :=
  let anchor := Expr.readAt (source.anchors.cell c)
  let start := Expr.readIndexed (source.base + 3 * n) anchor
  let slot := .bin .add start (.literal side.val)
  let argument := Expr.readIndexed (source.base + 4 * n + 2 * s) slot
  .select (tagCode source c) (Expr.readIndexed (source.base + n) argument) (.literal 0)

/-- Four exclusive stages write the tag, left child, right child and done blocks. -/
def prepare (source : ChildRequests.Layout n s M) (base : ℕ)
    (hcap : base + 4 * n ≤ M) : Program P :=
  let output := BinaryPeelingLayout.contiguous base hcap
  (Program.stage (output.tag.write (tagCode source))).seq <|
    (Program.stage (output.left.write (childCode source 0))).seq <|
    (Program.stage (output.right.write (childCode source 1))).seq
      (Program.stage (output.done.write fun _ => .literal 0))

variable {source : ChildRequests.Layout n s M} {input : Inputs n s} {memory : Memory M w}

private theorem tag_eval (width : M ≤ 2 ^ w) (reads : source.Reads input memory) (c : Fin n) :
    Evaluates memory (tagCode source c) (tag input c) 4 2 := by
  have fits : Fits w n := by
    have := source.capacity
    have := c.isLt
    unfold Fits
    omega
  rw [tagCode, tag, ← reads.anchors]
  exact (Evaluates.readAt memory _ (Fin.val_lt_of_le _ width)).less
    (Evaluates.literal memory fits)

private theorem child_eval (bounds : Bounds input) (width : M ≤ 2 ^ w)
    (reads : source.Reads input memory) (side : Fin 2) (c : Fin n) :
    Evaluates memory (childCode source side c) (childClass bounds c side) 18 2 := by
  unfold childCode
  refine Evaluates.select (t₂ := 13) (r₂ := 2) (tag_eval width reads c) ?_
  by_cases ha : input.anchor c < n
  · let v : Fin n := ⟨input.anchor c, ha⟩
    let j := childSlot bounds c ha side
    have cap := source.capacity
    have index := (Evaluates.readAt memory (source.anchors.cell c)
      (Fin.val_lt_of_le _ width)).readIndexed
      (base := source.base + 3 * n) (addr := source.start v)
      (congrArg (source.base + 3 * n + ·) (reads.anchors c).symm) (Fin.val_lt_of_le _ width)
    rw [reads.starts] at index
    have sumFits : Fits w j.val := Fin.val_lt_of_le j (show s ≤ 2 ^ w by omega)
    have slot := index.bin (op := .add)
      (Evaluates.literal memory (sumFits.of_le (Nat.le_add_left _ _))) sumFits
    have arg := slot.readIndexed (base := source.base + 4 * n + 2 * s) (addr := source.child j)
      rfl (Fin.val_lt_of_le _ width)
    rw [reads.children] at arg
    have label := arg.readIndexed (base := source.base + n)
      (addr := source.components.labels.cell (input.child j))
      rfl (Fin.val_lt_of_le _ width)
    rw [reads.labels] at label
    simpa [tag, childClass, ha, j] using label
  · simp only [tag, childClass, ha, ↓reduceDIte, ↓reduceIte]
    exact (Evaluates.literal memory (WordRAM.fits_zero w)).mono (by decide) (by decide)

/-- Four exclusive stages materialize the quotient table with every mark reset.
The previous contents outside the four columns are preserved. -/
theorem prepare_spec (rule : WriteRule) (source : ChildRequests.Layout n s M)
    (input : Inputs n s) (bounds : Bounds input) (memory : Memory M w)
    (width : M ≤ 2 ^ w) (hread : source.Reads input memory) (base : ℕ)
    (fresh : source.base + 4 * n + 3 * s ≤ base) (hcap : base + 4 * n ≤ M) (lanes : n ≤ P) :
    (prepare source base hcap : Program P).FramedSpec rule memory
      (Set.range (Block.cell (⟨base, hcap⟩ : Block (4 * n) M)))
      ⟨53, 4 + 49 * n, M + 3 * n⟩
      (Materialized (BinaryPeelingLayout.contiguous base hcap) input bounds) := by
  let out := BinaryPeelingLayout.contiguous base hcap
  obtain ⟨t, rt, ft, ct, tags⟩ :=
    out.tag.write_spec lanes (fun _ => Fin.val_lt_of_le _ width) (tag_eval width hread) rule
  have readT := hread.of_prefix fun a ha => ft (fun h => by
    have lb : base ≤ a.val := ((out.tag.mem_range_cell a).mp h).1
    omega)
  obtain ⟨l, rl, fl, cl, left⟩ :=
    out.left.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
      (child_eval bounds width readT 0) rule
  have readL := readT.of_prefix fun a ha => fl (fun h => by
    have lb : base + n ≤ a.val := ((out.left.mem_range_cell a).mp h).1
    omega)
  obtain ⟨r, rr, fr, cr, right⟩ := out.right.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
    (child_eval bounds width readL 1) rule
  obtain ⟨d, rd, fd, cd, done⟩ := out.done.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
    (fun _ => Evaluates.literal r.memory (WordRAM.fits_zero w)) rule
  refine ⟨_, Program.run_seq rt (Program.run_seq rl (Program.run_seq rr rd)),
    (ft.union (fl.union (fr.union fd))).mono ?_,
    (Usage.thenDo_mono ct (Usage.thenDo_mono cl (Usage.thenDo_mono cr cd))).trans ?_,
    ⟨?_, ?_, ?_, done⟩⟩
  · intro a ha
    simp only [Set.mem_union, Block.mem_range_cell, out, BinaryPeelingLayout.contiguous] at ha ⊢
    omega
  · simp only [Usage.le_iff, Usage.thenDo]
    omega
  · intro i
    rw [(fl.union (fr.union fd)) (x := out.tag.cell i), tags]
    simp only [Set.mem_compl_iff, Set.mem_union, Block.mem_range_cell, out,
      BinaryPeelingLayout.contiguous, Block.cell]
    omega
  · intro i
    rw [(fr.union fd) (x := out.left.cell i), left]
    simp only [Set.mem_compl_iff, Set.mem_union, Block.mem_range_cell, out,
      BinaryPeelingLayout.contiguous, Block.cell]
    omega
  · intro i
    rw [fd (x := out.right.cell i), right]
    simp only [Set.mem_compl_iff, Block.mem_range_cell, out,
      BinaryPeelingLayout.contiguous, Block.cell]
    omega

end Cslib.PRAM.QuotientSetup
