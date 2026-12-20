/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.ReplayWindow
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.ReplayTraversal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Branch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Consecutive native column checks

A check compares every claimed read in one column, rewinds the transcript header,
and advances to the next column and a fresh region of the simulation tape.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib WorkCell

variable {k : ℕ} {input : List Bool}

/-- Each backward row stride advances the simulated head by this many cells. -/
@[expose] public def scratchStride (w gap : ℕ) : ℕ := 4 * columnClock w gap 1

private def replayMount : Fin 5 ↪ Fin 8 := Fin.castAddEmb 3
private def rewindMount : Fin 4 ↪ Fin 8 := ⟨![1, 0, 5, 6], by decide⟩
private def nextMount : Fin 3 ↪ Fin 8 := ⟨![1, 0, 7], by decide⟩

/-- Run one column check, rewind the transcript and move to the next column.
The scratch window is advanced during the rewind. -/
private noncomputable def checkOneColumn :=
  (replayTapeFlag.extendTapes replayMount).seq
    ((rewindColumn.extendTapes rewindMount).seq ((shift 1).extendTapes nextMount))

/-- The clock of one complete pass and the moves needed before the next pass. -/
@[expose] public def checkOneColumnClock (w gap rows : ℕ) : ℕ :=
  columnClock w gap rows +
    (rewindColumnClock w gap (scratchStride w gap) rows + (2 * (2 + 2 * w) + 4))

/-- Tapes 0 and 1 are the simulation tape and transcript. Tapes 2 and 3 hold the
entry width and gap. Tape 4 holds the accumulated failure flag, and tapes 5, 6 and 7
hold the full row stride, scratch stride and single entry stride. -/
public structure ColumnReplayReady (w : ℕ) (rows : List (WorkTranscriptRow k)) (start : ℤ)
    (column : ℕ) (accepted : Bool) (c : Cfg 8 Bool Unit input) : Prop where
  /-- The complete time-ordered physical log. -/
  transcript : RowsAt w (c.workTapes 1) start rows
  /-- The cell used to stop the backward scan is in this blank prefix. -/
  blankBefore : ∀ z < start, c.workTapes 1 z = none
  /-- The transcript head is at the current column. -/
  cursor : c.workTapePos 1 = entryPos w 0 column start
  /-- The simulation can use the whole upcoming replay window without old data. -/
  scratch : FreshReplayWindow w (columnGap w k) rows.length (viewCfg (Fin.castAddEmb 3) c)
  /-- The template used to read and write a represented symbol. -/
  width : WidthAt (c.workTapes 2) (c.workTapePos 2) w
  /-- The template used to skip from one row to the next. -/
  gap : WidthAt (c.workTapes 3) (c.workTapePos 3) (columnGap w k)
  /-- The flag is blank if all columns so far have passed. -/
  flag : c.workTapes 4 =
    Function.update (fun _ => none) 0 (if accepted then none else some true)
  /-- The failure flag is a parked cell. -/
  flagPos : c.workTapePos 4 = 0
  /-- The template for rewinding through successive rows. -/
  rowStride : WidthAt (c.workTapes 5) (c.workTapePos 5) (2 + 2 * w + columnGap w k)
  /-- The template for moving the simulated head to the next rightward window. -/
  reserve : WidthAt (c.workTapes 6) (c.workTapePos 6) (scratchStride w (columnGap w k))
  /-- The template for moving to the next column. -/
  entryStride : WidthAt (c.workTapes 7) (c.workTapePos 7) (2 + 2 * w)
  /-- The native replay consumes its comparison bits internally. -/
  silent : c.output = []

private theorem embed_columnHeads {n : ℕ} (e : Fin 4 ↪ Fin n)
    (c : Cfg n Bool Unit input) (log scratch : ℤ) :
    embed e (columnHeads (viewCfg e c) log scratch) c.workTapes c.workTapePos =
      { c with workTapePos := (Function.update (Function.update c.workTapePos (e 0) log)
          (e 1) scratch) } := by
  refine Cfg.ext rfl rfl ?_ (funext fun j => ?_) rfl
  · change (embed e (viewCfg e c) c.workTapes c.workTapePos).workTapes = c.workTapes
    rw [embed_viewCfg]
  by_cases hm : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hm
    rw [embed_workTapePos_embed]
    fin_cases i <;> simp [columnHeads, viewCfg, e.injective.eq_iff]
  · simp only [embed, partialInv_eq_none _ hm,
      Function.update_of_ne (fun h => hm ⟨0, h.symm⟩),
      Function.update_of_ne (fun h => hm ⟨1, h.symm⟩)]

private theorem nextWindow (w gap rows : ℕ) (old last : ℤ) (cells : ℤ → Option Bool)
    (hpos : |last - old| ≤ (columnClock w gap rows : ℤ))
    (hblank : ∀ z > old + (columnClock w gap rows : ℤ), cells z = none) :
    ∀ z ≥ last + ((rows + 1 : ℕ) : ℤ) * (scratchStride w gap : ℤ) -
      (columnClock w gap rows : ℤ), cells z = none := by
  intro z hz
  have hm : 4 * columnClock w gap rows ≤ (rows + 1) * scratchStride w gap := by
    simp only [scratchStride, columnClock, one_mul]
    nlinarith
  have := (abs_le.mp hpos).1
  have : 0 < columnClock w gap rows := Nat.succ_pos _
  exact hblank z (by omega)

/-- The native column check accumulates the semantic tape comparison and establishes
every register invariant for the next column. -/
private theorem checkOneColumn_run (c : Cfg 8 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (i : Fin k) (start : ℤ) (rows : List (WorkTranscriptRow k)) (accepted : Bool)
    (ready : ColumnReplayReady w rows start i accepted c)
    (hread : ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    ∃ after : Cfg 8 Bool Unit input,
      checkOneColumn.runFrom (c.withState (some checkOneColumn.q₀))
        (checkOneColumnClock w (columnGap w k) rows.length) = after.withState none ∧
      ColumnReplayReady w rows start (i.val + 1)
        (accepted && checkTape i Tape.blank rows) after := by
  let gap := columnGap w k
  let reserve := scratchStride w gap
  let t := columnClock w gap rows.length
  let tRewind := rewindColumnClock w gap reserve rows.length
  let src := viewCfg replayMount c
  let f := replayTapeFlag.runFrom (src.withState (some replayTapeFlag.q₀)) t
  obtain ⟨halt, -, hout, logWord, widthWord, gapWord, logHead, widthHead, gapHead, flagHead,
    flagWord, scratchHead, scratchTail⟩ :=
    replayTapeFlag_run_fromWindow src hw i rows ready.width ready.gap
      (ready.cursor ▸ ready.transcript.column i) hread hwrite ready.scratch accepted
      ready.flag ready.flagPos ready.silent
  let c₁ := embed replayMount (f.withState (none : Option Unit)) c.workTapes c.workTapePos
  have hReplay : RunsBetween (replayTapeFlag.extendTapes replayMount) c c₁ t
      (5 * (t + 1) + 3) :=
    (RunsBetween.of_runFrom (Cfg.ext halt rfl rfl rfl rfl)).extendTapes replayMount
  have fWord (j : Fin 5) : c₁.workTapes (replayMount j) = f.workTapes j :=
    embed_workTapes_embed ..
  have fPos (j : Fin 5) : c₁.workTapePos (replayMount j) = f.workTapePos j :=
    embed_workTapePos_embed ..
  have extra (j : Fin 3) : c₁.workTapes (Fin.natAdd 5 j) = c.workTapes (Fin.natAdd 5 j) ∧
      c₁.workTapePos (Fin.natAdd 5 j) = c.workTapePos (Fin.natAdd 5 j) := by
    simp only [c₁, replayMount, embed_castAdd, Fin.append_right, and_self]
  have hw₁ : c₁.workTapes 1 = c.workTapes 1 := (fWord 1).trans logWord
  have extraWidth (j : Fin 3) {radius : ℕ}
      (hw : WidthAt (c.workTapes (Fin.natAdd 5 j)) (c.workTapePos (Fin.natAdd 5 j)) radius) :
      WidthAt (c₁.workTapes (Fin.natAdd 5 j)) (c₁.workTapePos (Fin.natAdd 5 j)) radius := by
    rwa [(extra j).1, (extra j).2]
  let source := viewCfg rewindMount c₁
  let origin := entryPos w 0 i start
  have hcur : source.workTapePos 0 = entryPos w gap rows.length origin := by
    rw [show source.workTapePos 0 = f.workTapePos 1 from fPos 1, logHead]
    exact congrArg (entryPos w gap rows.length) ready.cursor
  have hsentinel : source.workTapes 0 (origin - (2 + 2 * (w : ℤ) + gap)) = none := by
    rw [show source.workTapes 0 = c.workTapes 1 from hw₁]
    refine ready.blankBefore _ ?_
    have hi := i.isLt
    have : (i : ℤ) < k := Nat.cast_lt.mpr hi
    have : ((k - 1 : ℕ) : ℤ) + 1 = k := by omega
    dsimp only [origin, entryPos, gap, columnGap]
    push_cast
    nlinarith
  let scratchEnd := c₁.workTapePos 0 + ((rows.length + 1 : ℕ) : ℤ) * reserve
  let c₂ := { c₁ with workTapePos :=
      (Function.update (Function.update c₁.workTapePos 1 origin) 0 scratchEnd) }
  have hRewind : RunsBetween (rewindColumn.extendTapes rewindMount) c₁ c₂
      tRewind (4 * (tRewind + 1) + 4) := by
    rw [show c₂ = embed rewindMount (columnHeads source origin scratchEnd) c₁.workTapes
      c₁.workTapePos from (embed_columnHeads rewindMount c₁ origin scratchEnd).symm]
    exact (RunsBetween.of_runFrom
      (rewindColumn_run source i origin rows (hw₁ ▸ ready.transcript.column i) hcur
        (extraWidth 0 ready.rowStride) (extraWidth 1 ready.reserve) hsentinel)).extendTapes
      rewindMount
  let after := { c₂ with
      workTapePos := Function.update c₂.workTapePos 1 (origin + (2 + 2 * (w : ℤ))) }
  have hMove : RunsBetween ((shift 1).extendTapes nextMount) c₂ after (2 * (2 + 2 * w) + 4)
      (8 * (2 * (2 + 2 * w) + 5)) :=
    RunsBetween.of_runFrom (by
      simpa [show nextMount 0 = 1 from rfl, c₂, after] using
        shift_extendTapes_run nextMount c₂ (2 + 2 * w) 1 (extraWidth 2 ready.entryStride))
  refine ⟨after, (hReplay.seq (hRewind.seq hMove)).1,
    ⟨hw₁ ▸ ready.transcript, hw₁ ▸ ready.blankBefore, ?_,
      fun z hz => nextWindow w gap rows.length (c.workTapePos 0) (c₁.workTapePos 0) _
        (fPos 0 ▸ scratchHead) (fWord 0 ▸ scratchTail) z (by update_simp [after, c₂] using hz),
      ((fWord 2).trans widthWord) ▸ ((fPos 2).trans widthHead) ▸ ready.width,
      ((fWord 3).trans gapWord) ▸ ((fPos 3).trans gapHead) ▸ ready.gap,
      (fWord 4).trans flagWord, (fPos 4).trans flagHead,
      extraWidth 0 ready.rowStride, extraWidth 1 ready.reserve, extraWidth 2 ready.entryStride,
      hout⟩⟩
  simp only [after, Function.update_self, origin, entryPos]
  push_cast
  ring

private def passMount : Fin 8 ↪ Fin 9 := Fin.castSuccEmb

private def bumpColumn : MultiTapeTM 9 Bool Unit :=
  ofTr () fun _ _ _ =>
    ⟨0, fun j => (none, if j = Fin.last 8 then 1 else 0), none, none⟩

private noncomputable def checkAndCount := (checkOneColumn.extendTapes passMount).seq bumpColumn

/-- Check each work tape in turn. Tape 8 holds a unary word giving the number of columns. -/
private noncomputable def checkColumns := whileCond (fun _ work => (work (Fin.last 8)).isSome)
  checkAndCount

private def bumpCfg (c : Cfg 9 Bool Unit input) : Cfg 9 Bool Unit input :=
  { c with workTapePos := (Function.update c.workTapePos (Fin.last 8)
      (c.workTapePos (Fin.last 8) + 1)) }

private theorem bumpColumn_run (c : Cfg 9 Bool Unit input) :
    RunsBetween bumpColumn c (bumpCfg c) 1 18 := by
  apply RunsBetween.of_runFrom
  rw [runFrom_one, step_of_state (q := ()) rfl, bumpColumn, tr_ofTr]
  refine Cfg.ext rfl (by simp [Action.apply, Cfg.withState, bumpCfg]) rfl (funext fun j => ?_)
    (by simp [Action.apply, Cfg.withState, bumpCfg])
  by_cases hj : j = (8 : Fin 9) <;> simp [Action.apply, bumpCfg, Cfg.withState, hj]

private def countedReady (w : ℕ) (rows : List (WorkTranscriptRow k)) (start : ℤ)
    (column : ℕ) (accepted : Bool) (c : Cfg 9 Bool Unit input) : Prop :=
  ColumnReplayReady w rows start column accepted (viewCfg passMount c) ∧
    c.workTapes (Fin.last 8) = tapeOfList (encUnary k) ∧
    c.workTapePos (Fin.last 8) = (column : ℤ)

private theorem checkAndCount_run (c : Cfg 9 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (i : Fin k) (start : ℤ) (rows : List (WorkTranscriptRow k)) (accepted : Bool)
    (ready : countedReady w rows start i accepted c)
    (hread : ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    let t := checkOneColumnClock w (columnGap w k) rows.length + 1
    let final := (checkAndCount.runFrom (c.withState (some checkAndCount.q₀)) t).withState
      (none : Option Unit)
    RunsBetween checkAndCount c final t (9 * (t + 1) + 18) ∧
      countedReady w rows start (i.val + 1) (accepted && checkTape i Tape.blank rows) final := by
  intro t final
  obtain ⟨dest, hpass, hready⟩ :=
    checkOneColumn_run (viewCfg passMount c) hw i start rows accepted ready.1 hread hwrite
  let mid := embed passMount (dest.withState (none : Option Unit)) c.workTapes c.workTapePos
  have hrun := ((RunsBetween.of_runFrom hpass).extendTapes passMount).seq (bumpColumn_run mid)
  have he : final = bumpCfg mid := by
    simp only [final, checkAndCount, t, hrun.1]
    rfl
  have hl : Fin.last 8 ∉ Set.range passMount := fun ⟨j, hj⟩ => Fin.castSucc_ne_last j hj
  rw [he]
  refine ⟨hrun.mono le_rfl (by dsimp only [t]; omega), ?_, ?_, ?_⟩
  · rw [show viewCfg passMount (bumpCfg mid) = viewCfg passMount mid from
      Cfg.ext rfl rfl rfl (funext fun j => Function.update_of_ne (Fin.castSucc_ne_last j) _ _) rfl,
      viewCfg_embed]
    exact { hready with }
  · simpa only [bumpCfg, mid, embed, partialInv_eq_none _ hl] using ready.2.1
  · simp only [bumpCfg, Function.update_self, mid, embed, partialInv_eq_none _ hl, ready.2.2]
    push_cast
    rfl

private theorem counterSymbol (c : Cfg 9 Bool Unit input) {w column : ℕ}
    {start : ℤ} {rows : List (WorkTranscriptRow k)} {accepted : Bool}
    (ready : countedReady w rows start column accepted c) :
    (c.workTapeSymbols (Fin.last 8)).isSome = decide (column < k) := by
  simp only [Cfg.workTapeSymbols, ready.2.1, ready.2.2, encUnary_apply]
  by_cases h : column < k <;> simp [tapeOfList, h]

/-- The clock for checking all work tapes, including each guard and counter step. -/
@[expose] public def checkColumnsClock (w k rows : ℕ) : ℕ :=
  k * (checkOneColumnClock w (columnGap w k) rows + 2) + 1

/-- The all-column clock has a uniform linear envelope in the row count,
with a coefficient that depends only on the entry width and number of columns. -/
private theorem checkColumnsClock_le (w k rows : ℕ) :
    checkColumnsClock w k rows ≤ (rows + 1) * checkColumnsClock w k 1 := by
  simp only [checkColumnsClock, checkOneColumnClock, rewindColumnClock, columnClock, one_mul]
  ring_nf
  omega

/-- A fixed native loop checks all columns. It records their conjunction in the work flag,
including the empty-column case, within a clock linear in the transcript's row count. -/
private theorem checkColumns_run (c : Cfg 9 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (start : ℤ) (rows : List (WorkTranscriptRow k))
    (ready : ColumnReplayReady w rows start 0 true (viewCfg (Fin.castSuccEmb : Fin 8 ↪ Fin 9) c))
    (counter : c.workTapes (Fin.last 8) = tapeOfList (encUnary k))
    (counterPos : c.workTapePos (Fin.last 8) = 0)
    (hread : ∀ i : Fin k, ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ i : Fin k, ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    let clock := checkColumnsClock w k rows.length
    let result := checkColumns.runFrom (c.withState (some checkColumns.q₀)) clock
    result.Halted ∧ result.output = [] ∧ result.workTapePos 4 = 0 ∧
      (result.workTapeSymbols 4 = none ↔ ∀ i : Fin k, checkTape i Tape.blank rows = true) := by
  intro clock result
  let body := checkOneColumnClock w (columnGap w k) rows.length + 1
  let cfg (n : ℕ) := Nat.rec (motive := fun _ => Cfg 9 Bool Unit input) c (fun _ p =>
    (checkAndCount.runFrom (p.withState (some checkAndCount.q₀)) body).withState
      (none : Option Unit)) n
  let accepted (n : ℕ) := ((List.finRange k).take n).all (fun i => checkTape i Tape.blank rows)
  have next (n : ℕ) (hn : n < k) :
      accepted (n + 1) = (accepted n && checkTape (⟨n, hn⟩ : Fin k) Tape.blank rows) := by
    have hm : n < (List.finRange k).length := by simpa using hn
    simp only [accepted, List.take_succ_eq_append_getElem hm, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, List.getElem_finRange]
    rfl
  have bounded (n : ℕ) (hn : n ≤ k) : countedReady w rows start n (accepted n) (cfg n) := by
    induction n with
    | zero => exact ⟨ready, counter, counterPos⟩
    | succ n ih =>
      have hn' : n < k := Nat.lt_of_succ_le hn
      rw [next n hn']
      exact (checkAndCount_run (cfg n) hw ⟨n, hn'⟩ start rows (accepted n) (ih hn'.le)
        (hread _) (hwrite _)).2
  have hr := bounded k le_rfl
  have hs := runsBetween_whileCond (c := fun _ work => (work (Fin.last 8)).isSome) cfg k
      (fun _ => body) (fun _ => 9 * (body + 1) + 18)
      (fun n hn =>
        ⟨(counterSymbol (cfg n) (bounded n hn.le)).trans (decide_eq_true hn),
          (checkAndCount_run (cfg n) hw ⟨n, hn⟩ start rows (accepted n) (bounded n hn.le)
            (hread _) (hwrite _)).1⟩)
      ((counterSymbol (cfg k) hr).trans (decide_eq_false (lt_irrefl k)))
  have he : result = (cfg k).withState none := by
    simpa only [result, checkColumns, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_id, clock, checkColumnsClock, show cfg 0 = c from rfl,
      show body + 1 = checkOneColumnClock w (columnGap w k) rows.length + 2 from rfl] using hs.1
  have hflag : (cfg k).workTapes 4 0 = if accepted k then none else some true := by
    simpa [viewCfg, passMount] using congrFun hr.1.flag 0
  have hall : accepted k = true ↔ ∀ i : Fin k, checkTape i Tape.blank rows = true := by
    simp [accepted, List.take_of_length_le, List.all_eq_true]
  rw [he]
  refine ⟨rfl, hr.1.silent, hr.1.flagPos, ?_⟩
  change (cfg k).workTapes 4 ((cfg k).workTapePos 4) = none ↔ _
  rw [show (cfg k).workTapePos 4 = 0 from hr.1.flagPos, hflag]
  cases ha : accepted k <;> simp [ha, ← hall]

private def frontierMount : Fin 4 ↪ Fin 9 := rewindMount.trans passMount

private noncomputable def prepareReplay :=
  branch (Fin.last 8) (rewindColumn.extendTapes frontierMount) (nop 9 Bool)

/-- Check the work tapes starting at the append frontier of a completed transcript.
An empty list of columns needs no initial rewind. -/
public noncomputable def checkColumnsFromFrontier := prepareReplay.seq checkColumns

/-- The clock for the initial rewind and the subsequent column checks. -/
@[expose] public def checkColumnsFromFrontierClock (w k rows : ℕ) : ℕ :=
  1 + rewindColumnClock w (columnGap w k) (scratchStride w (columnGap w k)) rows +
    checkColumnsClock w k rows

/-- Replaying from the append frontier has a clock linear in the row count. -/
public theorem checkColumnsFromFrontierClock_le (w k rows : ℕ) :
    checkColumnsFromFrontierClock w k rows ≤
      (rows + 1) * checkColumnsFromFrontierClock w k 1 := by
  have : rewindColumnClock w (columnGap w k) (scratchStride w (columnGap w k)) rows ≤
      (rows + 1) * rewindColumnClock w (columnGap w k) (scratchStride w (columnGap w k)) 1 := by
    simp only [rewindColumnClock]
    nlinarith
  have := checkColumnsClock_le w k rows
  simp only [checkColumnsFromFrontierClock, Nat.mul_add, Nat.mul_one]
  omega

/-- Replay starting at the append frontier. On termination the work flag is blank exactly
when every column agrees with the tape semantics on a blank simulated work tape. -/
public theorem checkColumnsFromFrontier_run (c : Cfg 9 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (start : ℤ) (rows : List (WorkTranscriptRow k))
    (ready : ColumnReplayReady w rows start (rows.length * k) true
      (viewCfg (Fin.castSuccEmb : Fin 8 ↪ Fin 9) c))
    (counter : c.workTapes (Fin.last 8) = tapeOfList (encUnary k))
    (counterPos : c.workTapePos (Fin.last 8) = 0)
    (hread : ∀ i : Fin k, ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ i : Fin k, ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    let result := checkColumnsFromFrontier.runFrom
      (c.withState (some checkColumnsFromFrontier.q₀))
      (checkColumnsFromFrontierClock w k rows.length)
    result.Halted ∧ result.output = [] ∧ result.workTapePos 4 = 0 ∧
      (result.workTapeSymbols 4 = none ↔ ∀ i : Fin k, checkTape i Tape.blank rows = true) := by
  intro result
  let gap := columnGap w k
  let stride := scratchStride w gap
  let t := rewindColumnClock w gap stride rows.length
  have guard : c.workTapeSymbols (Fin.last 8) = none ↔ k = 0 := by
    simp only [Cfg.workTapeSymbols, counter, counterPos, encUnary_apply]
    by_cases hz : 0 < k <;> simp [tapeOfList, hz, Nat.ne_of_gt, Nat.eq_zero_of_not_pos]
  obtain ⟨mid, prep, midReady, midCounter, midCounterPos⟩ :
      ∃ mid : Cfg 9 Bool Unit input,
        RunsBetween prepareReplay c mid (1 + t) (9 + max (9 * (t + 1)) 18) ∧
        ColumnReplayReady w rows start 0 true (viewCfg passMount mid) ∧
        mid.workTapes (Fin.last 8) = tapeOfList (encUnary k) ∧
        mid.workTapePos (Fin.last 8) = 0 := by
    by_cases hk : 0 < k
    · let scratch := c.workTapePos 0 + ((rows.length + 1 : ℕ) : ℤ) * stride
      let mid := { c with workTapePos :=
          (Function.update (Function.update c.workTapePos 1 start) 0 scratch) }
      have hrewind : RunsBetween (rewindColumn.extendTapes frontierMount) c mid t
          (9 * (t + 1)) := by
        rw [show mid = embed frontierMount (columnHeads (viewCfg frontierMount c) start scratch)
          c.workTapes c.workTapePos from (embed_columnHeads frontierMount c start scratch).symm]
        exact ((RunsBetween.of_runFrom (rewindColumn_run_fromFrontier (viewCfg frontierMount c) hk
          start rows ready.transcript ready.cursor ready.rowStride ready.reserve
          ready.blankBefore)).extendTapes frontierMount).mono le_rfl
          (by dsimp only [t, gap, stride]; omega)
      refine ⟨mid, RunsBetween.branch (Fin.last 8) (fun _ => hrewind)
        (fun h => (hk.ne' (guard.mp h)).elim), ?_, counter, counterPos⟩
      refine ⟨ready.transcript, ready.blankBefore, by simp [mid, viewCfg, passMount, entryPos], ?_,
        ready.width, ready.gap, ready.flag, ready.flagPos, ready.rowStride, ready.reserve,
        ready.entryStride, ready.silent⟩
      intro z hz
      have : 0 ≤ ((rows.length + 1 : ℕ) : ℤ) * stride := by positivity
      exact ready.scratch z (by
        change z ≥ c.workTapePos 0 - (columnClock w (columnGap w k) rows.length : ℤ)
        change z ≥ scratch - (columnClock w (columnGap w k) rows.length : ℤ) at hz
        dsimp only [scratch] at hz
        omega)
    · have hblank := guard.mpr (Nat.eq_zero_of_not_pos hk)
      refine ⟨c, RunsBetween.branch (Fin.last 8) (fun h => (h hblank).elim)
        (fun _ => (RunsBetween.of_runFrom (runFrom_nop_withState c)).mono
          (by dsimp only [t, rewindColumnClock]; omega) le_rfl),
        by simpa only [passMount, Nat.eq_zero_of_not_pos hk, Nat.mul_zero] using ready,
        counter, counterPos⟩
  let endCfg := checkColumns.runFrom (mid.withState (some checkColumns.q₀))
    (checkColumnsClock w k rows.length)
  obtain ⟨h1, h2, h3, h4⟩ := checkColumns_run mid hw start rows midReady midCounter midCounterPos
    hread hwrite
  have hr : result = (endCfg.withState (none : Option Unit)).withState none :=
    (prep.seq (RunsBetween.of_runFrom (Cfg.ext h1 rfl rfl rfl rfl))).1
  rw [hr]
  exact ⟨rfl, h2, h3, h4⟩

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
