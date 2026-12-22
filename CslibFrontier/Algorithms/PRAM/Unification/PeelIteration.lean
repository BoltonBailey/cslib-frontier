/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.PeelingWave
import CslibFrontier.Computability.PRAM.OrReduction
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# One iteration of binary leaf peeling

The first `n` scratch words hold the previous marks while the wave updates
the mark column. The controller then reuses scratch for two OR reductions.
It saves the progress bit in the guard word while it looks for missing marks.
The second reduction leaves the result bit in the first scratch cell.

## Main results

`peelIteration_spec` gives the new marks and the three possible decisions.
For `n ≤ 2 ^ e` rows the iteration uses at most `51 + 16 * e` steps,
`17 + 20 * n + 30 * 2 ^ e` work and `4 * 2 ^ e` local words.
-/

public section

namespace Cslib.PRAM

open Cslib.WordRAM (Fits)

variable {n e M P w : ℕ}

/-- A reduction buffer, a guard word and a four-column binary table, in that order. -/
structure PeelControllerLayout (n e M : ℕ) where
  /-- Reduction workspace, also used to save the old marks. -/
  scratch : Block (2 ^ e) M
  /-- The loop continues when this word is nonzero. -/
  running : Block 1 M
  /-- Start of the descriptor table. -/
  base : ℕ
  /-- The table has room for the three descriptors and the mark of every row. -/
  capacity : base + 4 * n ≤ M
  /-- Every row has a scratch cell. -/
  size : n ≤ 2 ^ e
  /-- The guard survives each reduction. -/
  afterScratch : scratch.base + 2 ^ e ≤ running.base
  /-- The guard precedes the table. -/
  beforeTable : running.base < base

namespace PeelControllerLayout

variable (layout : PeelControllerLayout n e M)

/-- Consecutive tag, left child, right child and mark columns. -/
@[expose] def binary : BinaryPeelingLayout n M :=
  BinaryPeelingLayout.contiguous layout.base layout.capacity

/-- Peeling can change the scratch buffer, the guard word and the marks. -/
@[expose] def writes : Set (Fin M) :=
  Set.range layout.scratch.cell ∪ Set.range layout.running.cell ∪ Set.range layout.binary.done.cell

/-- Saving and reducing flags never changes a mark. -/
theorem marks_disjoint :
    Disjoint (Set.range layout.scratch.cell ∪ Set.range layout.running.cell)
      (Set.range layout.binary.done.cell) := by
  have := layout.afterScratch
  have := layout.beforeTable
  apply Set.disjoint_left.mpr
  simp only [Set.mem_union, Block.mem_range_cell, binary, BinaryPeelingLayout.contiguous]
  intros
  omega

/-- A run within the controller frame preserves all three descriptor columns. -/
theorem descriptors {before after : Memory M w} (frame : Modifies layout.writes before after) :
    (∀ i, after (layout.binary.tag.cell i) = before (layout.binary.tag.cell i)) ∧
    (∀ i, after (layout.binary.left.cell i) = before (layout.binary.left.cell i)) ∧
    (∀ i, after (layout.binary.right.cell i) = before (layout.binary.right.cell i)) := by
  have := layout.afterScratch
  have := layout.beforeTable
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> apply frame <;>
    simp only [Set.mem_compl_iff, writes, Set.mem_union, Block.mem_range_cell, binary,
      BinaryPeelingLayout.contiguous, Block.cell] <;> omega

private def bits : Block n M :=
  ⟨layout.scratch.base, (Nat.add_le_add_left layout.size _).trans layout.scratch.bounds⟩

/-- An addressable controller has room to represent both bit values, even at zero rows. -/
theorem one_fits (layout : PeelControllerLayout n e M) (width : M ≤ 2 ^ w) : Fits w 1 := by
  have := Nat.two_pow_pos e
  have := layout.afterScratch
  have := layout.running.bounds
  unfold Fits
  omega

/-- Both reductions write the first scratch word. At exit it holds the missing-mark bit. -/
@[expose] def flagRoot : Fin M := layout.scratch.cell ⟨0, Nat.two_pow_pos e⟩

end PeelControllerLayout

variable (layout : PeelControllerLayout n e M)

private def updateMarks : Program P :=
  let save := layout.bits.write (P := P) fun i => .readAt (layout.binary.done.cell i)
  (Program.stage save).seq (.stage (peelingStage layout.binary))

private def reduceFlags (code : Fin n → Expr) : Program P :=
  let padded (i : Fin (2 ^ e)) := if h : i.val < n then code ⟨i.val, h⟩ else .literal 0
  (Program.stage (layout.scratch.write padded)).seq (orReduce e layout.scratch)

private def setGuard : Program P :=
  .stage (layout.running.write fun _ =>
    .select (.readAt layout.flagRoot) (.readAt (layout.running.cell 0)) (.literal 0))

private def report : Program P :=
  let progress i := Expr.less (.readAt (layout.bits.cell i)) (.readAt (layout.binary.done.cell i))
  let save := layout.running.write (P := P) fun _ => .readAt layout.flagRoot
  let missing i := Expr.equal (.readAt (layout.binary.done.cell i)) (.literal 0)
  (reduceFlags layout progress).seq <| (Program.stage save).seq <|
    (reduceFlags layout missing).seq (setGuard layout)

/-- Execute one wave and classify the update using global progress and missing-mark bits. -/
def peelIteration : Program P :=
  (updateMarks layout).seq (report layout)

private theorem reduceFlags_spec (memory : Memory M w) (lanes : 2 ^ e ≤ P) (width : M ≤ 2 ^ w)
    {code : Fin n → Expr} {p : Fin n → Prop} [DecidablePred p]
    (eval : ∀ i, Evaluates memory (code i) (if p i then 1 else 0) 5 2) (rule : WriteRule) :
    (reduceFlags layout code : Program P).FramedSpec rule memory (Set.range layout.scratch.cell)
      ⟨8 + 8 * e, 1 + 15 * 2 ^ e, M + 3 * 2 ^ e⟩
      (fun m => (m layout.flagRoot).val ≤ 1 ∧ ((m layout.flagRoot).val = 1 ↔ ∃ i, p i)) := by
  let value (i : Fin (2 ^ e)) :=
    if h : i.val < n then (if p ⟨i.val, h⟩ then 1 else 0) else 0
  unfold reduceFlags
  refine ((layout.scratch.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
    (value := value) (steps := 5) (registers := 2) ?_ rule).seqWithin Set.Subset.rfl
    (q := orReduce e layout.scratch)
    (lq := ⟨8 * e, 7 * (2 ^ e - 1) + e, M + 3 * (2 ^ e / 2)⟩) ?_).mono
    Set.Subset.rfl ?_ (fun {_} h => h)
  · intro i
    dsimp only [value]
    split
    · exact eval _
    · exact (Evaluates.literal memory (WordRAM.fits_zero w)).mono (by decide) (by decide)
  · intro mid stored
    have bits (i) : (mid (layout.scratch.cell i)).val ≤ 1 := by
      rw [stored]
      unfold value
      split_ifs <;> decide
    refine (orReduce_spec layout.scratch mid ((Nat.div_le_self _ 2).trans lanes)
      (fun _ => layout.scratch.bounds.trans width) bits rule).map ?_
    rintro m ⟨bit, hit⟩
    refine ⟨bit, hit.trans ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩
      rw [stored] at hi
      unfold value at hi
      split_ifs at hi
      exact ⟨_, by assumption⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.castLE layout.size, by simp [stored, value, i.isLt, hi]⟩
  · have : e < 2 ^ e := Nat.lt_two_pow_self
    simp only [Usage.le_iff, Usage.thenDo]
    omega

private theorem setGuard_spec (lanes : 1 ≤ P) (memory : Memory M w) (width : M ≤ 2 ^ w)
    (rule : WriteRule) :
    (setGuard layout : Program P).FramedSpec rule memory (Set.range layout.running.cell)
      ⟨8, 8, M + 2⟩ (fun m => (m (layout.running.cell 0)).val =
        (if (memory layout.flagRoot).val = 0 then 0
         else (memory (layout.running.cell 0)).val)) := by
  unfold setGuard
  let value := if (memory layout.flagRoot).val = 0 then 0 else (memory (layout.running.cell 0)).val
  refine (layout.running.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
    (steps := 5) (registers := 1) (value := fun _ => value) ?_ rule).mono Set.Subset.rfl
      (by simp) (fun {_} values => values 0)
  intro _
  refine Evaluates.select (t₂ := 2) (r₂ := 1)
    (Evaluates.readAt memory layout.flagRoot (Fin.val_lt_of_le _ width)) ?_
  unfold value
  split
  · exact (Evaluates.literal memory (WordRAM.fits_zero w)).mono (by decide) le_rfl
  · exact Evaluates.readAt memory (layout.running.cell 0) (Fin.val_lt_of_le _ width)

/-- One update on the previous snapshot, with a decision that detects both
completion and a wave with no new marks. -/
structure PeelIterationSpec (layout : PeelControllerLayout n e M)
    (before after : Memory M w) : Prop where
  /-- Exactly the leaves and the rows with two previously marked children are marked. -/
  marks : layout.binary.MarkStep before after
  /-- The reduction detects any remaining unmarked rows. -/
  missing : (after layout.flagRoot).val ≤ 1 ∧
    ((after layout.flagRoot).val = 1 ↔ ∃ i, (after (layout.binary.done.cell i)).val = 0)
  /-- Continue exactly when the table is incomplete and a new mark appeared. -/
  running : (after (layout.running.cell 0)).val ≠ 0 ↔ (after layout.flagRoot).val = 1 ∧
    ∃ i, (before (layout.binary.done.cell i)).val = 0 ∧ (after (layout.binary.done.cell i)).val = 1

private theorem updateMarks_spec (memory : Memory M w) (lanes : n ≤ P)
    (width : M ≤ 2 ^ w) (one : Fits w 1) (input : BinaryPeelingInput layout.binary memory)
    (rule : WriteRule) :
    (updateMarks layout : Program P).FramedSpec rule memory layout.writes
      ⟨22, 2 + 20 * n, M + 4 * n⟩ (fun m => layout.binary.MarkStep memory m ∧
        ∀ i, (m (layout.bits.cell i)).val = (memory (layout.binary.done.cell i)).val) := by
  obtain ⟨saved, save, fs, cs, old⟩ := layout.bits.write_spec lanes
    (fun _ => Fin.val_lt_of_le _ width)
    (fun i => Evaluates.readAt memory (layout.binary.done.cell i) (Fin.val_lt_of_le _ width)) rule
  have sub : Set.range layout.bits.cell ⊆ Set.range layout.scratch.cell :=
    Block.cells_subset_of_bounds le_rfl (Nat.add_le_add_left layout.size _)
  have before := (fs.mono sub).mono (Set.subset_union_left (t := Set.range layout.running.cell))
  have kept : Modifies layout.writes memory saved.memory := before.mono Set.subset_union_left
  obtain ⟨tag, left, right⟩ := layout.descriptors kept
  have done (i : Fin n) := before.eqOn layout.marks_disjoint (Set.mem_range_self i)
  have valid : BinaryPeelingInput layout.binary saved.memory := by
    constructor <;> simp only [tag, left, right, done]
    · exact input.tagBit
    · exact input.doneBit
    · exact input.leftBound
    · exact input.rightBound
  obtain ⟨out, run, fm, cm, marks⟩ :=
    peelingStage_spec lanes (max_le one width) valid rule
  refine ⟨_, Program.run_seq save run, kept.trans (fm.mono Set.subset_union_right),
    (Usage.thenDo_mono cs cm).trans ?_, ?_, ?_⟩
  · simp only [Usage.le_iff, Usage.thenDo]
    omega
  · intro i
    simpa only [tag, left, right, done] using marks i
  · intro i
    rw [fm.eqOn layout.marks_disjoint.symm (.inl (sub (Set.mem_range_self i))), old]

private theorem report_spec {before memory : Memory M w}
    (lanes : 2 ^ e ≤ P) (width : M ≤ 2 ^ w) (fit : Fits w 1)
    (marks : layout.binary.MarkStep before memory)
    (old : ∀ i, (memory (layout.bits.cell i)).val = (before (layout.binary.done.cell i)).val)
    (rule : WriteRule) :
    (report layout : Program P).FramedSpec rule memory layout.writes
      ⟨29 + 16 * e, 15 + 30 * 2 ^ e, M + 3 * 2 ^ e⟩
      (PeelIterationSpec layout before) := by
  have pos := Nat.two_pow_pos e
  have control := pos.trans_le lanes
  have disjoint := Block.cells_disjoint_of_before layout.afterScratch
  obtain ⟨a, ha, fa, ca, progress, progressIff⟩ :=
    reduceFlags_spec layout memory lanes width
      (p := fun i => (memory (layout.bits.cell i)).val < (memory (layout.binary.done.cell i)).val)
      (fun i => (Evaluates.readAt memory (layout.bits.cell i) (Fin.val_lt_of_le _ width)).less
        (Evaluates.readAt memory (layout.binary.done.cell i) (Fin.val_lt_of_le _ width))) rule
  obtain ⟨b, hb, fb, cb, saved⟩ := layout.running.write_spec control
    (fun _ => Fin.val_lt_of_le _ width)
    (fun _ => Evaluates.readAt a.memory layout.flagRoot (Fin.val_lt_of_le _ width)) rule
  obtain ⟨c, hc, fc, cc, missing, missingIff⟩ :=
    reduceFlags_spec layout b.memory lanes width
      (p := fun i => (b.memory (layout.binary.done.cell i)).val = 0)
      (fun i => ((Evaluates.readAt b.memory (layout.binary.done.cell i)
        (Fin.val_lt_of_le _ width)).equal (Evaluates.literal b.memory (WordRAM.fits_zero w))
        fit).mono (by decide) le_rfl) rule
  obtain ⟨out, run, frame, cost, status⟩ := setGuard_spec layout control c.memory width rule
  have early := fa.union fb
  have late := fc.union frame
  have done (i : Fin n) := early.eqOn layout.marks_disjoint (Set.mem_range_self i)
  have final (i : Fin n) := late.eqOn layout.marks_disjoint (Set.mem_range_self i)
  have kept := fc.eqOn disjoint (Set.mem_range_self (0 : Fin 1))
  have root : out.memory layout.flagRoot = c.memory layout.flagRoot :=
    frame.eqOn disjoint.symm (Set.mem_range_self _)
  rw [kept, saved] at status
  refine ⟨_, Program.run_seq ha (Program.run_seq hb (Program.run_seq hc run)),
    (early.trans late).mono Set.subset_union_left,
    (Usage.thenDo_mono ca (Usage.thenDo_mono cb (Usage.thenDo_mono cc cost))).trans ?_,
    ?_, ?_, ?_⟩
  · simp only [Usage.le_iff, Usage.thenDo, max_le_iff]
    omega
  · intro i
    rw [final, done]
    exact marks i
  · rw [root]
    exact ⟨missing, by simp only [missingIff, final]⟩
  · have runs : (out.memory (layout.running.cell 0)).val ≠ 0 ↔
        (c.memory layout.flagRoot).val = 1 ∧ (a.memory layout.flagRoot).val = 1 := by
      rw [status]
      split <;> omega
    rw [runs, root, progressIff]
    refine and_congr_right fun _ => exists_congr fun i => ?_
    rw [final, done, old]
    have := (marks i).1
    omega

/-- A wave sets the new marks, tests for progress, then checks for remaining
unmarked rows. Only the marks, scratch and the guard can change. -/
theorem peelIteration_spec (lanes : 2 ^ e ≤ P) (memory : Memory M w)
    (width : M ≤ 2 ^ w) (input : BinaryPeelingInput layout.binary memory)
    (rule : WriteRule) :
    (peelIteration layout : Program P).FramedSpec rule memory layout.writes
      ⟨51 + 16 * e, 17 + 20 * n + 30 * 2 ^ e, M + 4 * 2 ^ e⟩
      (PeelIterationSpec layout memory) := by
  have fit := layout.one_fits width
  have step := updateMarks_spec layout memory (layout.size.trans lanes) width fit input rule
  refine (step.seqWithin Set.Subset.rfl (fun {_} h =>
    report_spec layout lanes width fit h.1 h.2 rule)).mono Set.Subset.rfl ?_ (fun {_} h => h)
  have := layout.size
  simp only [Usage.le_iff, Usage.thenDo, max_le_iff]
  omega

end Cslib.PRAM
