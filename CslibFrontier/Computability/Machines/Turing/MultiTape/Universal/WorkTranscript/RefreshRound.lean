/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.ResetWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Branch
import Mathlib.Tactic.FinCases

/-!
# Refreshing registers after a successful timed round

The tagged state and the next output prefix are already on local tapes. Copy them
into the next round's input registers, then erase the bounded scratch words. The append-only
transcript, unary fuel and clock flags need no sweep.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding MultiTapeCTM MultiTapeMachine

variable {K g s f r a m o : ℕ} {input : List Bool}
variable {layout : TranscriptRoundTapes K g s f r a m o}

/-- The state and prefix are carried forward by copy. These other words already
occupy their final positions and must survive cleanup. -/
@[expose] public def RoundRefreshTapes.retained (timed : TimedRoundTapes layout) : List (Fin K) :=
  [layout.read.guess 0, layout.read.guess 1] ++ layout.read.append.carryRegisters ++
    [layout.advance.pack 0, timed.clock 2, timed.clock 3, timed.clock 4]

/-- The two copy operations and the scratch to erase. The copy operations use
fresh markers, and all their ports are separate from the moving tag head. -/
public structure RoundRefreshTapes (timed : TimedRoundTapes layout) where
  /-- Destination, optional-state source and marker for the next-state copy. -/
  state : Fin 3 ↪ Fin K
  /-- Destination, output-prefix source and marker for the next-prefix copy. -/
  output : Fin 3 ↪ Fin K
  /-- Scratch that is cleared after the control data has been copied. -/
  scratch : List (Fin K)
  /-- Each scratch word is cleared once. -/
  nodup : scratch.Nodup
  /-- The state copy writes the state field of the next lookup key. -/
  stateTarget : state 0 = layout.read.append.key 1
  /-- The state copy reads the tagged next state. -/
  stateSource : state 1 = timed.clock 1
  /-- The prefix copy writes the old prefix register. -/
  outputTarget : output 0 = layout.advance.pack 0
  /-- The prefix copy reads the output of the current advance phase. -/
  outputSource : output 1 = layout.advance.outputRegs ((Fin.last o).castAdd 2)
  /-- The two copies do not interfere. -/
  copyFrame : state 0 ∉ Set.range output
  /-- The new state word stays in place. -/
  keepState : state 0 ∉ scratch
  /-- The new prefix word stays in place. -/
  keepOutput : output 0 ∉ scratch
  /-- The state marker is untouched before refresh. -/
  stateMarker : layout.Preserves (state 2)
  /-- The output marker is untouched before refresh. -/
  outputMarker : layout.Preserves (output 2)
  /-- Both copy markers start among the temporary registers. -/
  markerTemp : state 2 ∉ RoundRefreshTapes.retained timed ∧
    output 2 ∉ RoundRefreshTapes.retained timed
  /-- The other local words are scratch, apart from the two copy destinations. -/
  localCarry : ∀ i ∈ Set.range state ∪ Set.range output ∪ {j | j ∈ scratch},
    i ∈ RoundRefreshTapes.retained timed → i = state 0 ∨ i = output 0
  /-- Copy ports are parked, separate from the tagged row word and its moving head. -/
  tagFrame : layout.read.append.writer 0 ∉ Set.range state ∪ Set.range output
  /-- Long-lived roles neither take part in the copies nor get cleared. -/
  protects : ∀ i ∈ Set.range state ∪ Set.range output ∪ {j | j ∈ scratch},
    i ≠ layout.read.guess 1 ∧ i ≠ layout.read.append.writer 1 ∧
      i ≠ timed.clock 2 ∧ i ≠ timed.clock 3 ∧ i ≠ timed.clock 4

/-- All tapes needed to certify the local copies and scratch clear. -/
@[expose] public def RoundRefreshTapes.localRegisters {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) : Set (Fin K) :=
  Set.range reset.state ∪ Set.range reset.output ∪ {i | i ∈ reset.scratch}

private theorem read_ne_clock (timed : TimedRoundTapes layout) {i : Fin K}
    (hi : i ∈ layout.read.registers) (j : Fin 3) : i ≠ timed.clock (Fin.natAdd 2 j) :=
  fun h => (timed.fresh j).1 (h ▸ hi)

private theorem advance_ne_clock (timed : TimedRoundTapes layout) {i : Fin K}
    (hi : i ∈ layout.advance.registers) (j : Fin 3) : i ≠ timed.clock (Fin.natAdd 2 j) :=
  fun h => (timed.fresh j).2 (h ▸ hi)

private theorem guess_not_mem_advance (j : Fin 3) :
    layout.read.guess j ∉ layout.advance.registers := fun hi =>
  layout.advanceSeparate _ hi (fun h => layout.read.guess_not_mem_append j
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨2, layout.responseShared.symm.trans h.symm⟩)))))
    (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))

private theorem carry_not_mem_advance {i : Fin K}
    (hi : i ∈ layout.read.append.carryRegisters) : i ∉ layout.advance.registers := fun ha =>
  layout.advanceSeparate i ha
    (fun h => layout.repeatSeparate.response ((h.trans layout.responseShared) ▸ hi))
    (Or.inr (layout.read.append.carryRegisters_subset_registers hi))

private theorem advance_not_mem_retained (timed : TimedRoundTapes layout)
    (i : Fin K) (hi : i ∈ layout.advance.registers) (hne : i ≠ layout.advance.pack 0) :
    i ∉ RoundRefreshTapes.retained timed := by
  simp only [RoundRefreshTapes.retained, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false, not_or]
  exact ⟨fun h => guess_not_mem_advance 0 (h ▸ hi), fun h => guess_not_mem_advance 1 (h ▸ hi),
    fun h => carry_not_mem_advance h hi, hne,
    advance_ne_clock timed hi 0, advance_ne_clock timed hi 1, advance_ne_clock timed hi 2⟩

/-- A read register outside the two scanner ports and the lookup carry registers is temporary. -/
public theorem RoundRefreshTapes.read_not_mem_retained (timed : TimedRoundTapes layout)
    (i : Fin K) (hi : i ∈ layout.read.registers)
    (hg0 : i ≠ layout.read.guess 0) (hg1 : i ≠ layout.read.guess 1)
    (hc : i ∉ layout.read.append.carryRegisters) : i ∉ RoundRefreshTapes.retained timed := by
  have hp : i ≠ layout.advance.pack 0 := fun h =>
    layout.advanceSeparate _ (Or.inl (Or.inr ⟨0, rfl⟩))
      (layout.advance.pack.injective.ne (by decide)) (h ▸ hi)
  simp only [RoundRefreshTapes.retained, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false, not_or]
  exact ⟨hg0, hg1, hc, hp, read_ne_clock timed hi 0, read_ne_clock timed hi 1,
    read_ne_clock timed hi 2⟩

/-- The decoder's scratch ports are outside the retained registers. -/
public theorem RoundRefreshTapes.decoder_not_mem_retained (timed : TimedRoundTapes layout)
    (j : Fin (g + 3)) : layout.read.decoder j ∉ retained timed := by
  have scanner (b : Fin 3) (hne : b ≠ 2) : layout.read.decoder j ≠ layout.read.guess b := by
    intro he
    by_cases hj : j = Fin.natAdd (g + 1) (0 : Fin 2)
    · exact hne (layout.read.guess.injective
        (he.symm.trans ((congrArg layout.read.decoder hj).trans layout.read.decoderSource)))
    · exact layout.read.decoderGuessFrame j hj ⟨b, he.symm⟩
  exact read_not_mem_retained timed _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    (scanner 0 (by decide)) (scanner 1 (by decide))
    (fun h => layout.read.decoderAppendFrame j
      (layout.read.append.carryRegisters_subset_registers h))

/-- The decoded fields are temporary registers. -/
public theorem RoundRefreshTapes.decoded_not_mem_retained (timed : TimedRoundTapes layout)
    (j : Fin 4) : layout.read.decoded j ∉ retained timed :=
  read_not_mem_retained timed _ (Or.inl (Or.inr ⟨j, rfl⟩))
    (fun h => layout.read.splitterGuessFrame j ⟨0, h.symm⟩)
    (fun h => layout.read.splitterGuessFrame j ⟨1, h.symm⟩)
    (fun h => (layout.read.readFrame _ (layout.read.append.readFrame_of_mem_carry h)).2 ⟨j, rfl⟩)

/-- A parked prefix and blank remaining advance registers prepare the next control update. -/
public theorem RoundRefreshTapes.advanceReady_of_blank (timed : TimedRoundTapes layout)
    (c : Cfg K Bool Unit input) (d : Desc) (prior : List ℕ)
    (hlen : prior.length ≤ 2) (hprior : ∀ a ∈ prior, a ≤ descLen d)
    (hword : c.workTapes (layout.advance.pack 0) = tapeOfList (encList encUnary prior))
    (hpos : c.workTapePos (layout.advance.pack 0) = 0)
    (hblank : ∀ i ∈ layout.advance.registers, i ∉ RoundRefreshTapes.retained timed →
      c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0) :
    ResponseControlReady layout.advance d none prior c := by
  have blank {i} (hi : i ∈ layout.advance.registers) (hne : i ≠ layout.advance.pack 0) :=
    hblank i hi (advance_not_mem_retained timed i hi hne)
  have state (j) := blank (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))
    (fun h => layout.advance.priorSeparate (Or.inl (Or.inl ⟨j, h⟩)))
  have move (j) := blank (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    (fun h => layout.advance.priorSeparate (Or.inl (Or.inr ⟨j, h⟩)))
  have output (j) := blank (Or.inr ⟨j, rfl⟩)
    (fun h => layout.advance.priorSeparate (Or.inr ⟨j, h⟩))
  have pack (j : Fin 4) (hj : j ≠ 0) :=
    blank (Or.inl (Or.inr ⟨j, rfl⟩)) (layout.advance.pack.injective.ne hj)
  exact ⟨hlen, hprior, fun j _ => (state j).1, fun j => (state j).2,
    fun j _ => (move j).1, fun j => (move j).2,
    fun j => by fin_cases j <;> first | exact hword | exact (pack _ (by decide)).1,
    fun j => by fin_cases j <;> first | exact hpos | exact (pack _ (by decide)).2,
    fun j => (output j).1, fun j => (output j).2⟩

/-- Add one marker per copy and erase just the controller's written scratch words.
All additional reserved tapes remain available for the replay and its result. -/
public theorem RoundRefreshTapes.exists_standard (g s f r a m o reserve : ℕ) :
    ∃ (K : ℕ) (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout) (reset : RoundRefreshTapes timed)
      (extra : Fin reserve ↪ Fin K),
      (∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed) ∧
      ∀ i, layout.Preserves (extra i) ∧ layout.FreshTape (extra i) ∧
        extra i ∉ Set.range timed.clock ∧
        extra i ∉ reset.localRegisters := by
  classical
  obtain ⟨K, layout, timed, fresh, hfresh⟩ :=
    TimedRoundTapes.exists_standard g s f r a m o (reserve + 2)
  let l := layout.read.append
  let st := timed.clock 1
  let src := layout.advance.outputRegs ((Fin.last o).castAdd 2)
  let prior := layout.advance.pack 0
  have hst : st ∈ layout.advance.registers := by
    simp [st, timed.next, ResponseControlTapes.registers]
  have hsrc : src ∈ layout.advance.registers := by simp [src, ResponseControlTapes.registers]
  have hprior : prior ∈ layout.advance.registers := by simp [prior, ResponseControlTapes.registers]
  have hstRead : st ∉ layout.read.registers := layout.advanceSeparate st hst (by
    rw [show st = timed.clock 1 from rfl, timed.next, ← layout.advance.stateSource]
    exact layout.advance.stateRegs.injective.ne (Fin.castAdd_ne_natAdd _ _))
  have hsrcRead : src ∉ layout.read.registers :=
    layout.advanceSeparate src hsrc (fun h => layout.outputResponse ⟨_, h⟩)
  have hpRead : prior ∉ layout.read.registers :=
    layout.advanceSeparate prior hprior (layout.advance.pack.injective.ne (by decide))
  have keyReg : l.key 1 ∈ layout.read.registers :=
    Or.inr (by simp [l, LookupAppendTapes.registers])
  have writerReg (i) : l.writer i ∈ layout.read.registers :=
    Or.inr (by simp [l, LookupAppendTapes.registers])
  have markerReg : layout.read.guess 1 ∈ layout.read.registers := by
    simp [ReadLookupAppendTapes.registers]
  have hstTemp : st ∉ retained timed := advance_not_mem_retained timed st hst
    (fun he => layout.advance.priorSeparate (Or.inl (Or.inl ⟨_, timed.next.symm.trans he⟩)))
  have hsrcTemp : src ∉ retained timed := advance_not_mem_retained timed src hsrc
    (fun he => layout.advance.priorSeparate (Or.inr ⟨_, he⟩))
  have freshTemp (j) : fresh j ∉ retained timed := fun h => by
    obtain ⟨_, ⟨hfr, hfa⟩, hfc⟩ := hfresh j
    simp only [retained, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h <;> first
      | exact hfr (h ▸ Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)))
      | exact hfr (Or.inr (l.carryRegisters_subset_registers h))
      | exact hfa (h ▸ hprior)
      | exact hfc ⟨_, h.symm⟩
  have protectsOfTemp {x} (hx : x ∉ retained timed) :
      x ≠ layout.read.guess 1 ∧ x ≠ l.writer 1 ∧
        x ≠ timed.clock 2 ∧ x ≠ timed.clock 3 ∧ x ≠ timed.clock 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      exact hx (by simp [retained, LookupAppendTapes.carryRegisters, l, h])
  let scratch := (List.finRange K).filter
    (fun i => decide (¬ layout.Preserves i ∧ i ∉ retained timed))
  have hscratch (i) : i ∈ scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed := by simp [scratch]
  let state := threeTapes (l.key 1) st (fresh (Fin.natAdd reserve (0 : Fin 2)))
    (fun h => hstRead (h ▸ keyReg)) (fun h => (hfresh _).2.1.1 (h ▸ keyReg))
    (fun h => (hfresh _).2.1.2 (h ▸ hst))
  let output := threeTapes prior src (fresh (Fin.natAdd reserve (1 : Fin 2)))
    (fun h => layout.advance.priorSeparate (Or.inr ⟨_, h.symm⟩))
    (fun h => (hfresh _).2.1.2 (h ▸ hprior)) (fun h => (hfresh _).2.1.2 (h ▸ hsrc))
  have outNotRead (i : Fin 3) : output i ∉ layout.read.registers := by
    fin_cases i <;> first | exact hpRead | exact hsrcRead | exact (hfresh _).2.1.1
  let reset : RoundRefreshTapes timed := {
    state := state, output := output, scratch := scratch
    nodup := (List.nodup_finRange _).filter _
    stateTarget := rfl, stateSource := rfl, outputTarget := rfl, outputSource := rfl
    copyFrame := fun ⟨i, hi⟩ => outNotRead i (hi.symm ▸ keyReg)
    keepState := fun h => ((hscratch _).mp h).2
      (show l.key 1 ∈ retained timed by simp [retained, LookupAppendTapes.carryRegisters, l])
    keepOutput := fun h => ((hscratch _).mp h).2
      (show prior ∈ retained timed by simp [retained, prior])
    stateMarker := (hfresh _).1, outputMarker := (hfresh _).1
    markerTemp := ⟨freshTemp _, freshTemp _⟩
    localCarry := by
      rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | hs) hi
      · fin_cases j <;> first
          | exact Or.inl rfl | exact (hstTemp hi).elim | exact (freshTemp _ hi).elim
      · fin_cases j <;> first
          | exact Or.inr rfl | exact (hsrcTemp hi).elim | exact (freshTemp _ hi).elim
      · exact (((hscratch _).mp hs).2 hi).elim
    tagFrame := by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · fin_cases i <;> first
          | exact layout.repeatSeparate.stateWriter 0 hi
          | exact hstRead ((show st = l.writer 0 from hi).symm ▸ writerReg 0)
          | exact (hfresh _).2.1.1 (hi.symm ▸ writerReg 0)
      · exact outNotRead i (hi.symm ▸ writerReg 0)
    protects := by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hi)
      · fin_cases i <;> first
          | exact ⟨fun h => (layout.read.readFrame _ (Or.inl ⟨1, by decide, rfl⟩)).1 ⟨1, h.symm⟩,
              layout.repeatSeparate.stateWriter 1,
              read_ne_clock timed keyReg 0, read_ne_clock timed keyReg 1,
              read_ne_clock timed keyReg 2⟩
          | exact protectsOfTemp hstTemp
          | exact protectsOfTemp (freshTemp _)
      · fin_cases i <;> first
          | exact ⟨fun h => hpRead ((show prior = _ from h).symm ▸ markerReg),
              fun h => hpRead ((show prior = _ from h).symm ▸ writerReg 1),
              advance_ne_clock timed hprior 0, advance_ne_clock timed hprior 1,
              advance_ne_clock timed hprior 2⟩
          | exact protectsOfTemp hsrcTemp
          | exact protectsOfTemp (freshTemp _)
      · exact protectsOfTemp ((hscratch _).mp hi).2 }
  refine ⟨K, layout, timed, reset, (Fin.castAddEmb (n := reserve) 2).trans fresh, hscratch,
    fun i => ?_⟩
  have h := hfresh (i.castAdd 2)
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  rintro ((⟨j, hj⟩ | ⟨j, hj⟩) | hj)
  · fin_cases j <;> first
      | exact h.2.1.1 (hj ▸ keyReg)
      | exact h.2.1.2 (hj ▸ hst)
      | exact Fin.castAdd_ne_natAdd i 0 (fresh.injective hj.symm)
  · fin_cases j <;> first
      | exact h.2.1.2 (hj ▸ hprior)
      | exact h.2.1.2 (hj ▸ hsrc)
      | exact Fin.castAdd_ne_natAdd i 1 (fresh.injective hj.symm)
  · exact ((hscratch _).mp hj).1 h.1

private theorem stateReg {timed : TimedRoundTapes layout} (reset : RoundRefreshTapes timed)
    (i : Fin 3) : reset.state i ∈ reset.localRegisters :=
  Or.inl (Or.inl ⟨i, rfl⟩)

private theorem outputReg {timed : TimedRoundTapes layout} (reset : RoundRefreshTapes timed)
    (i : Fin 3) : reset.output i ∈ reset.localRegisters :=
  Or.inl (Or.inr ⟨i, rfl⟩)

private theorem appendPreserves (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
    (bits : List Bool) (work : Fin d.tapes → Option ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
    (tape : Fin K) (hframe : layout.read.Preserves tape) :
    let decoded := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    let appended := lookupAppendCfg layout.read.append decoded d q work start rows
    appended.workTapes tape = c.workTapes tape ∧
      appended.workTapePos tape = c.workTapePos tape :=
  let ⟨hdw, hdp⟩ := decodedReadCfg_frame layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    tape hframe.1 hframe.2.1
  let ⟨hlw, hlp⟩ := lookupAppendCfg_frame layout.read.append _ d q work start rows tape hframe.2.2
  ⟨hlw.trans hdw, hlp.trans hdp⟩

/-- The timed endpoint on every tape preserved by the phases and the clock. -/
private theorem timedRound_frame (timed : TimedRoundTapes layout)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (tape : Fin K) (hframe : layout.Preserves tape)
    (hgo : tape ≠ timed.clock 3) (hdone : tape ≠ timed.clock 4) :
    let bits := tagCells (List.ofFn reads)
    let work := fun i => (reads i).map eBit
    let response :=
      lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩)
    let decoder := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    let append := lookupAppendCfg layout.read.append decoder d q work start rows
    let advanced :=
      (advanceControlCfg layout.advance append response prior).withState (none : Option Unit)
    let endpoint := finishRoundClockOn timed.clock advanced
    endpoint.workTapes tape = c.workTapes tape ∧
      (tape ≠ timed.clock 2 → endpoint.workTapePos tape = c.workTapePos tape) :=
  let ⟨hlw, hlp⟩ := appendPreserves (layout := layout) c d q _ _ start rows tape hframe.1
  let ⟨haw, hap⟩ := advanceControlCfg_frame layout.advance _ _ prior tape hframe.2
  ⟨(finishRoundClockOn_workTape timed.clock _ tape hgo hdone).trans (haw.trans hlw),
    fun hfuel => (finishRoundClockOn_workTapePos timed.clock _ tape hfuel).trans (hap.trans hlp)⟩

/-- The expected physical endpoint after carrying control data and clearing scratch. -/
@[expose] public def RoundRefreshTapes.refreshedCfg {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input)
    (nextState : Option ℕ) (nextOutput : List Bool) : Cfg K Bool Unit input :=
  let carry := Function.update (Function.update c.workTapes (layout.read.append.key 1)
    (tapeOfList (encUnary (nextState.getD 0)))) (layout.advance.pack 0) (tapeOfList nextOutput)
  { c with
    workTapes := fun i => if i ∈ reset.scratch then fun _ => none else carry i
    workTapePos := fun i => if i ∈ reset.scratch then 0 else c.workTapePos i }

/-- The state and prefix copies and scratch clear leave unselected tape words and heads alone. -/
public theorem RoundRefreshTapes.refreshedCfg_frame {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input)
    (nextState : Option ℕ) (nextOutput : List Bool) {i : Fin K} (hi : i ∉ reset.localRegisters) :
    (reset.refreshedCfg c nextState nextOutput).workTapes i = c.workTapes i ∧
      (reset.refreshedCfg c nextState nextOutput).workTapePos i = c.workTapePos i := by
  have hs : i ≠ layout.read.append.key 1 := fun h =>
    hi ((h.trans reset.stateTarget.symm) ▸ stateReg reset 0)
  have ho : i ≠ layout.advance.pack 0 := fun h =>
    hi ((h.trans reset.outputTarget.symm) ▸ outputReg reset 0)
  simp [refreshedCfg, hs, ho, show i ∉ reset.scratch from fun h => hi (Or.inr h)]

private theorem RoundRefreshTapes.retained_not_mem_localRegisters
    {timed : TimedRoundTapes layout} (reset : RoundRefreshTapes timed) {i : Fin K}
    (hi : i ∈ retained timed) (hkey : i ≠ layout.read.append.key 1)
    (hprefix : i ≠ layout.advance.pack 0) : i ∉ reset.localRegisters := fun h =>
  (reset.localCarry i h hi).elim (fun hs => hkey (hs.trans reset.stateTarget))
    (fun ho => hprefix (ho.trans reset.outputTarget))

/-- The refresh installs the next key and prefix on the two carry registers. -/
public theorem RoundRefreshTapes.refreshedCfg_controlWords {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input)
    (nextState : Option ℕ) (nextOutput : List Bool) :
    let after := reset.refreshedCfg c nextState nextOutput
    after.workTapes (layout.read.append.key 1) = tapeOfList (encUnary (nextState.getD 0)) ∧
      after.workTapes (layout.advance.pack 0) = tapeOfList nextOutput ∧
      after.workTapePos (layout.read.append.key 1) = c.workTapePos (layout.read.append.key 1) ∧
      after.workTapePos (layout.advance.pack 0) = c.workTapePos (layout.advance.pack 0) := by
  have hn : layout.read.append.key 1 ≠ layout.advance.pack 0 := fun h =>
    reset.copyFrame ⟨0, reset.outputTarget.trans (h.symm.trans reset.stateTarget.symm)⟩
  simp only [refreshedCfg, ite_eq_right (reset.stateTarget ▸ reset.keepState),
    ite_eq_right (reset.outputTarget ▸ reset.keepOutput), Function.update_of_ne hn,
    Function.update_self, and_self]

/-- Every selected scratch tape is erased and parked before the next round starts. -/
public theorem RoundRefreshTapes.refreshedCfg_cleared {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input)
    (nextState : Option ℕ) (nextOutput : List Bool) {i : Fin K} (hi : i ∈ reset.scratch) :
    (reset.refreshedCfg c nextState nextOutput).workTapes i = tapeOfList [] ∧
      (reset.refreshedCfg c nextState nextOutput).workTapePos i = 0 := by
  simp only [refreshedCfg, ite_eq_left hi, tapeOfList_nil, and_self]

/-- The expected tape configuration after a canonical continuing round and its refresh. -/
@[expose] public def RoundRefreshTapes.continuingCfg (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
    (reads : Fin d.tapes → Option Bool) (start : ℤ)
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) : Cfg K Bool Unit input :=
  let bits := tagCells (List.ofFn reads)
  let work := fun i => (reads i).map eBit
  let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
    List.ofFn work⟩)
  let decoder := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
  let append := lookupAppendCfg layout.read.append decoder d q work start rows
  let advanced :=
    (advanceControlCfg layout.advance append response prior).withState (none : Option Unit)
  let endpoint := finishRoundClockOn timed.clock advanced
  let nextState := response.elim none Act.state
  let nextOutput := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
  reset.refreshedCfg endpoint nextState nextOutput

/-- The round only moves the fuel cursor. The unary fuel word stays on its tape. -/
public theorem RoundRefreshTapes.continuingCfg_fuelWord (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) :
    (reset.continuingCfg timed c d q reads start rows prior).workTapes (timed.clock 2) =
      c.workTapes (timed.clock 2) :=
  (reset.refreshedCfg_frame _ _ _ (fun h => (reset.protects _ h).2.2.1 rfl)).1.trans
    ((timedRound_frame timed c d q reads start rows prior _ timed.fuel
      (timed.clock.injective.ne (by decide)) (timed.clock.injective.ne (by decide))).1)

/-- On the standard layout, any blank and parked tape outside the retained registers
stays blank and parked after the complete successful round and refresh. -/
public theorem RoundRefreshTapes.refreshedCfg_blank (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (i : Fin K)
    (hi : i ∉ retained timed) (hw : c.workTapes i = tapeOfList []) (hp : c.workTapePos i = 0) :
    let after := reset.continuingCfg timed c d q reads start rows prior
    after.workTapes i = tapeOfList [] ∧ after.workTapePos i = 0 := by
  dsimp only [continuingCfg]
  classical
  by_cases h : i ∈ reset.scratch
  · exact reset.refreshedCfg_cleared _ _ _ h
  · have hne (j) (hj : j ∈ retained timed) : i ≠ j := fun he => hi (he.symm ▸ hj)
    obtain ⟨hword, hpos⟩ := timedRound_frame timed c d q reads start rows prior i
      (by_contra fun hn => h ((hscratch i).mpr ⟨hn, hi⟩))
      (hne _ (by simp [retained])) (hne _ (by simp [retained]))
    simpa only [refreshedCfg, ite_eq_right h,
      Function.update_of_ne (hne (layout.read.append.key 1)
        (by simp [retained, LookupAppendTapes.carryRegisters])),
      Function.update_of_ne (hne (layout.advance.pack 0) (by simp [retained]))] using
      And.intro (hword.trans hw) ((hpos (hne (timed.clock 2) (by simp [retained]))).trans hp)

/-- The nonwritten description and width, the sampled observation, and the copied
state prepare the next lookup. The other lookup registers are blank again. -/
public theorem RoundRefreshTapes.continuingCfg_lookupReady (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (saved : List Bool)
    (ready : LookupAppendReady layout.read.append d q saved c)
    (hblank : ∀ i ∈ layout.read.append.blankRegisters, i ∉ retained timed →
      c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0) :
    let k : Key :=
      ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn fun i => (reads i).map eBit⟩
    let response := lookupAction (d, k)
    let nextState := response.elim none Act.state
    LookupAppendReady layout.read.append d (nextState.getD 0)
      (peekWord (inputSymbolAt input c.inputPos))
      (reset.continuingCfg timed c d q reads start rows prior) := by
  intro k response nextState
  let l := layout.read.append
  have keep (i) (hi : i ∈ l.carryRegisters) (hkey : i ≠ l.key 1)
      {p : Cfg K Bool Unit input} {st : Option ℕ} {out : List Bool} :=
    reset.refreshedCfg_frame p st out (reset.retained_not_mem_localRegisters
      (by simp [retained, l, hi]) hkey
      fun h => carry_not_mem_advance hi (Or.inl (Or.inr ⟨0, h.symm⟩)))
  have immutable (i) (hi : i ∈ l.carryRegisters) (hr : l.ReadFrame i)
      (hw : i ∉ l.writes) (hkey : i ≠ l.key 1) :
      let after := reset.continuingCfg timed c d q reads start rows prior
      after.workTapes i = c.workTapes i ∧ after.workTapePos i = c.workTapePos i := by
    have reg : i ∈ layout.read.registers := Or.inr (l.carryRegisters_subset_registers hi)
    obtain ⟨ht, hp⟩ := timedRound_frame timed c d q reads start rows prior i
      ⟨⟨(layout.read.readFrame i hr).1, (layout.read.readFrame i hr).2, hw⟩,
        fun h => carry_not_mem_advance hi (layout.advance.writes_subset_registers i h)⟩
      (read_ne_clock timed reg 1) (read_ne_clock timed reg 2)
    exact ⟨(keep i hi hkey).1.trans ht,
      (keep i hi hkey).2.trans (hp (read_ne_clock timed reg 0))⟩
  have hd := immutable (l.key 0) (by simp [LookupAppendTapes.carryRegisters])
    (Or.inl ⟨0, by decide, rfl⟩) layout.repeatSeparate.description (l.key.injective.ne (by decide))
  have hw := immutable (l.request 0) (by simp [LookupAppendTapes.carryRegisters])
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide, rfl⟩)))) layout.repeatSeparate.width
    (List.pairwise_iff_getElem.mp layout.repeatSeparate.carryNodup 1 3
      (by simp [LookupAppendTapes.carryRegisters])
      (by simp [LookupAppendTapes.carryRegisters]) (by decide)).symm
  let decoder := decodedReadCfg layout.read.guess layout.read.decoded c
    (2 * d.tapes) (tagCells (List.ofFn reads))
  have decoderHead (i : Fin K) (hi : i ∈ l.carryRegisters) :
      decoder.workTapePos i = c.workTapePos i :=
    let ⟨hg, hf⟩ := layout.read.readFrame i (l.readFrame_of_mem_carry hi)
    (decodedReadCfg_frame layout.read.guess layout.read.decoded c _ _ i hg hf).2
  apply LookupAppendReady.of_blank l d (nextState.getD 0) _ _ (lookupAction_state_getD_le d k) rfl
  · exact ⟨hd.1.trans (ready.key 0 (by decide)), hd.2.trans (ready.keyHeads 0)⟩
  · have hi : l.key 1 ∈ l.carryRegisters := by simp [LookupAppendTapes.carryRegisters]
    have ha : (lookupAppendCfg l decoder d q (fun i => (reads i).map eBit) start rows).workTapePos
        (l.key 1) = decoder.workTapePos (l.key 1) := by
      simp only [lookupAppendCfg, rowWriteCfg]
      split <;> simp [l, layout.repeatSeparate.stateWriter]
    exact ⟨(refreshedCfg_controlWords reset _ nextState _).1,
      (refreshedCfg_controlWords reset _ nextState _).2.2.1.trans
        ((finishRoundClockOn_workTapePos timed.clock _ _
          (read_ne_clock timed (Or.inr (l.carryRegisters_subset_registers hi)) 0)).trans
          (ha.trans ((decoderHead _ hi).trans (ready.keyHeads 1))))⟩
  · have hp : l.sample 1 ∈ l.carryRegisters := by simp [LookupAppendTapes.carryRegisters]
    have hreg : l.sample 1 ∈ layout.read.registers := Or.inr (l.carryRegisters_subset_registers hp)
    obtain ⟨hword, hpos⟩ :=
      lookupAppendCfg_saved l decoder d q (fun i => (reads i).map eBit) start rows
    obtain ⟨ha, hb⟩ := advanceControlCfg_frame layout.advance _ response prior (l.sample 1)
      (fun h => carry_not_mem_advance hp (layout.advance.writes_subset_registers _ h))
    have hne : l.sample 1 ≠ l.key 1 := fun h => l.sampleKeyFrame 1 (by decide) ⟨1, h⟩
    exact ⟨(keep _ hp hne).1.trans ((finishRoundClockOn_workTape timed.clock _ _
        (read_ne_clock timed hreg 1) (read_ne_clock timed hreg 2)).trans (ha.trans hword)),
      (keep _ hp hne).2.trans ((finishRoundClockOn_workTapePos timed.clock _ _
        (read_ne_clock timed hreg 0)).trans
        (hb.trans (hpos.trans ((decoderHead _ hp).trans (ready.sample.2 1)))))⟩
  · exact ⟨hw.1.trans (ready.request 0 (by decide) (by decide)), hw.2.trans (ready.requestHeads 0)⟩
  · intro i hi
    have hn := read_not_mem_retained timed i (Or.inr (l.blankRegisters_subset_registers hi))
      (fun h => layout.read.guess_not_mem_append 0 (h ▸ l.blankRegisters_subset_registers hi))
      (fun h => layout.read.guess_not_mem_append 1 (h ▸ l.blankRegisters_subset_registers hi))
      (layout.repeatSeparate.blank i hi)
    exact reset.refreshedCfg_blank timed hscratch c d q reads start rows prior i hn
      (hblank i hi hn).1 (hblank i hi hn).2

/-- After a continuing round, the updated prefix is ready for the next advance phase. -/
public theorem RoundRefreshTapes.continuingCfg_advanceReady (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (hprior : ∀ a ∈ prior, a ≤ descLen d)
    (hhead : c.workTapePos (layout.advance.pack 0) = 0)
    (hblank : ∀ i ∈ layout.advance.registers, i ∉ retained timed →
      c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0) :
    let k : Key :=
      ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn fun i => (reads i).map eBit⟩
    let response := lookupAction (d, k)
    let nextPrior := (prior ++ (response.elim none Act.output).toList).take 2
    ResponseControlReady layout.advance d none nextPrior
      (reset.continuingCfg timed c d q reads start rows prior) := by
  intro k response nextPrior
  have hi : layout.advance.pack 0 ∈ layout.advance.registers := Or.inl (Or.inr ⟨0, rfl⟩)
  have hpres : layout.Preserves (layout.advance.pack 0) :=
    ⟨layout.advanceFrame _ hi (layout.advance.pack.injective.ne (by decide)), by
      have houtput := layout.advance.outputFrame _ (Or.inl ⟨0, rfl⟩)
      simp only [ResponseControlTapes.writes, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨houtput.1, houtput.2, layout.advance.pack.injective.ne (by decide),
        fun h => layout.advance.priorSeparate (Or.inr ⟨_, h.symm⟩)⟩⟩
  obtain ⟨_, hp⟩ := timedRound_frame timed c d q reads start rows prior _ hpres
    (advance_ne_clock timed hi 1) (advance_ne_clock timed hi 2)
  exact advanceReady_of_blank timed _ d nextPrior (List.length_take_le 2 _)
    (mem_advanceOutputPrefix_le d k prior hprior) (refreshedCfg_controlWords reset _ _ _).2.1
    ((refreshedCfg_controlWords reset _ _ _).2.2.2.trans
      ((hp (advance_ne_clock timed hi 0)).trans hhead))
    fun j hj hn => reset.refreshedCfg_blank timed hscratch c d q reads start rows prior j hn
      (hblank j hj hn).1 (hblank j hj hn).2

/-- The continuing round restores the decoder and read-field registers to blank words. -/
public theorem RoundRefreshTapes.continuingCfg_decoderReady (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (hblank : ∀ i ∈ layout.read.registers, i ∉ retained timed →
      c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0) :
    let after := reset.continuingCfg timed c d q reads start rows prior
    HoldsRegisterWords layout.read.decoder after (fun _ => []) ∧
      HoldsRegisterWords layout.read.decoded after (fun _ => []) := by
  have preserve (i) (hi : i ∈ layout.read.registers) (hn : i ∉ retained timed) :=
    let ⟨hw, hh⟩ := hblank i hi hn
    reset.refreshedCfg_blank timed hscratch c d q reads start rows prior i hn hw hh
  have decoder (j) :=
    preserve _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))) (decoder_not_mem_retained timed j)
  have fields (j) := preserve _ (Or.inl (Or.inr ⟨j, rfl⟩)) (decoded_not_mem_retained timed j)
  exact ⟨⟨fun j => (decoder j).1, fun j => (decoder j).2⟩,
    ⟨fun j => (fields j).1, fun j => (fields j).2⟩⟩

/-- Clearing a successful round on the standard layout restores the start of the scanner.
Embedding the next scanner configuration is therefore just viewing the existing tapes. -/
public theorem RoundRefreshTapes.refreshedCfg_guessReady (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) :
    let l := layout.read
    let after := reset.continuingCfg timed c d q reads start rows prior
    embed l.guess (guessReadCfg after.inputPos (2 * d.tapes) after.state 0 [])
      after.workTapes after.workTapePos = after := by
  intro l after
  let decoder := decodedReadCfg l.guess l.decoded c (2 * d.tapes) (tagCells (List.ofFn reads))
  let appended := lookupAppendCfg l.append decoder d q (fun i => (reads i).map eBit) start rows
  let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
    List.ofFn fun i => (reads i).map eBit⟩)
  let adv :=
    (advanceControlCfg layout.advance appended response prior).withState (none : Option Unit)
  let endpoint := finishRoundClockOn timed.clock adv
  let nextState := response.elim none Act.state
  let nextOutput := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
  have scannerReg (j : Fin 3) : l.guess j ∈ l.registers := Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
  have oldScanner (j : Fin 3) :=
    let h₁ := decodedReadCfg_guess l.guess l.decoded c (2 * d.tapes)
      (tagCells (List.ofFn reads)) l.splitterGuessFrame j
    let h₂ := lookupAppendCfg_frame l.append decoder d q (fun i => (reads i).map eBit) start rows
      (l.guess j) (fun hi => l.guess_not_mem_append j (l.append.writes_subset_registers _ hi))
    let h₃ := advanceControlCfg_frame layout.advance appended response prior (l.guess j)
      (fun hi => guess_not_mem_advance j (layout.advance.writes_subset_registers _ hi))
    And.intro
      ((finishRoundClockOn_workTape timed.clock adv _ (read_ne_clock timed (scannerReg j) 1)
        (read_ne_clock timed (scannerReg j) 2)).trans (h₃.1.trans (h₂.1.trans h₁.1)))
      ((finishRoundClockOn_workTapePos timed.clock adv _
        (read_ne_clock timed (scannerReg j) 0)).trans (h₃.2.trans (h₂.2.trans h₁.2)))
  have hclear : l.guess 2 ∈ reset.scratch := (hscratch _).mpr ⟨fun h => h.1.1 ⟨2, rfl⟩,
    read_not_mem_retained timed _ (scannerReg 2) (l.guess.injective.ne (by decide))
      (l.guess.injective.ne (by decide))
      (fun hi => l.guess_not_mem_append 2 (l.append.carryRegisters_subset_registers hi))⟩
  have keep (j : Fin 3) (hj : l.guess j ∈ retained timed) :=
    reset.refreshedCfg_frame endpoint nextState nextOutput
      (reset.retained_not_mem_localRegisters hj
        (fun h => l.guess_not_mem_append j
          (h.symm ▸ (show l.append.key 1 ∈ l.append.registers by
            simp [LookupAppendTapes.registers])))
        (fun h => guess_not_mem_advance j (Or.inl (Or.inr ⟨0, h.symm⟩))))
  have hguess (j : Fin 3) :
      after.workTapes (l.guess j) =
        (guessReadCfg after.inputPos (2 * d.tapes) after.state 0 []).workTapes j ∧
      after.workTapePos (l.guess j) =
        (guessReadCfg after.inputPos (2 * d.tapes) after.state 0 []).workTapePos j := match j with
    | 0 => ⟨(keep 0 (by simp [retained, l])).1.trans (oldScanner 0).1,
            (keep 0 (by simp [retained, l])).2.trans (oldScanner 0).2⟩
    | 1 => ⟨(keep 1 (by simp [retained, l])).1.trans (oldScanner 1).1,
            (keep 1 (by simp [retained, l])).2.trans (oldScanner 1).2⟩
    | 2 => reset.refreshedCfg_cleared endpoint nextState nextOutput hclear
  have hview : viewCfg l.guess after =
      guessReadCfg after.inputPos (2 * d.tapes) after.state 0 [] :=
    Cfg.ext rfl rfl (funext fun j => (hguess j).1) (funext fun j => (hguess j).2)
      ((finishRoundClockOn_io timed.clock adv).2.trans (by
        simp only [adv, advanceControlCfg, appended, lookupAppendCfg, rowWriteCfg]
        split <;> rfl))
  rw [← hview]
  exact embed_viewCfg l.guess after

/-- Once a real row has been appended, refresh the exact timed endpoint in time bounded
by the description. This carries the state and output prefix forward and clears every
selected scratch tape without traversing the transcript or the remaining unary fuel. -/
private theorem runsBetween_refreshSuccessfulTimedRound (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (hq : q ≤ descLen d) (hlen : prior.length ≤ 2) (hprior : ∀ x ∈ prior, x ≤ descLen d)
    (h : BoundedWorkWords reset.localRegisters (roundWordLimit d) c.workTapes)
    (hpark : ∀ i ∈ reset.localRegisters, c.workTapePos i = 0)
    (hmarkState : c.workTapes (reset.state 2) = tapeOfList [])
    (hmarkOut : c.workTapes (reset.output 2) = tapeOfList []) :
    let bits := tagCells (List.ofFn reads)
    let work := fun i => (reads i).map eBit
    let key : Key := ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩
    let response := lookupAction (d, key)
    let decoder := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    let append := lookupAppendCfg layout.read.append decoder d q work start rows
    let advanced :=
      (advanceControlCfg layout.advance append response prior).withState (none : Option Unit)
    let endpoint := finishRoundClockOn timed.clock advanced
    let nextState := response.elim none Act.state
    let nextOutput := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
    let limit := 4 * roundWordLimit d
    let clearTime := reset.scratch.length * (4 * limit + 5) + 1
    (rowFromResponse work response).isSome →
    RunsBetween (refreshAndClearControl reset.state reset.output reset.scratch) endpoint
      (reset.refreshedCfg endpoint nextState nextOutput)
      (5 * limit + 36 + clearTime)
      (K * (3 * limit + 26) + 4 * limit + 18 + K * (clearTime + 1)) := by
  intro bits work key response decoder append advanced endpoint nextState nextOutput limit
    clearTime hvalid
  have hgo : timed.clock 3 ∉ reset.localRegisters := fun hh => (reset.protects _ hh).2.2.2.1 rfl
  have hdone : timed.clock 4 ∉ reset.localRegisters := fun hh => (reset.protects _ hh).2.2.2.2 rfl
  obtain ⟨clearable, parked⟩ := timedRound_clearableWorkWords layout timed c d q reads start rows
    prior hq hlen hprior (fun hh => (reset.protects _ hh).1 rfl)
    (fun hh => (reset.protects _ hh).2.1 rfl) (fun hh => (reset.protects _ hh).2.2.1 rfl)
    hgo hdone h hpark hvalid
  obtain ⟨oldState, _, hs, _, _, hsl⟩ := clearable (reset.state 0) (stateReg reset 0)
  obtain ⟨oldOutput, _, ho, _, _, hol⟩ := clearable (reset.output 0) (outputReg reset 0)
  have cut (i) (hi : i ∈ reset.localRegisters) : endpoint.workTapes i = advanced.workTapes i :=
    finishRoundClockOn_workTape timed.clock advanced i (fun he => hgo (he ▸ hi))
      (fun he => hdone (he ▸ hi))
  have marker (i) (hi : i ∈ reset.localRegisters) (hkeep : layout.Preserves i) :
      endpoint.workTapes i = c.workTapes i :=
    (timedRound_frame timed c d q reads start rows prior i hkeep
      (fun he => hgo (he ▸ hi)) (fun he => hdone (he ▸ hi))).1
  have hsWords (i) :
      endpoint.workTapes (reset.state i) = tapeOfList (![oldState, eSym nextState, []] i) := by
    fin_cases i
    · exact hs
    · exact (cut _ (stateReg reset 1)).trans
        ((reset.stateSource.trans timed.next).symm ▸ advanceControlCfg_state_word _ _ _ _)
    · exact (marker _ (stateReg reset 2) reset.stateMarker).trans hmarkState
  have hoWords (i) :
      endpoint.workTapes (reset.output i) = tapeOfList (![oldOutput, nextOutput, []] i) := by
    fin_cases i
    · exact ho
    · exact (cut _ (outputReg reset 1)).trans
        (reset.outputSource.symm ▸ advanceControlCfg_output_word _ _ _ _)
    · exact (marker _ (outputReg reset 2) reset.outputMarker).trans hmarkOut
  obtain ⟨_, hnextState, _, hnextOutput⟩ := responseLengths_le d key prior hlen hprior
  have hsize : oldState.length + oldOutput.length + (eSym nextState).length +
      nextOutput.length ≤ limit := by
    dsimp only [limit, roundWordLimit] at hsl hol ⊢
    nlinarith [Nat.zero_le (descLen d)]
  simpa only [RoundRefreshTapes.refreshedCfg, reset.stateTarget, reset.outputTarget] using
    runsBetween_refreshAndClearControl reset.state reset.output reset.scratch reset.nodup
      reset.keepState reset.keepOutput reset.copyFrame endpoint oldState oldOutput nextOutput
      nextState hsWords
      (fun i => parked _ (stateReg reset i) (fun he => reset.tagFrame (Or.inl ⟨i, he⟩)))
      hoWords
      (fun i => parked _ (outputReg reset i) (fun he => reset.tagFrame (Or.inr ⟨i, he⟩)))
      limit hsize fun i hi =>
        let ⟨w, off, hw, hp, hoff, hb⟩ := clearable i (Or.inr hi)
        ⟨w, off, hw, hp, hoff, by dsimp only [limit]; omega⟩

/-- The guarded round maps each raw read guess to one native occurrence. It leaves
the final row and output in place on stopping branches and refreshes the continuing branches. -/
@[expose] public def RoundRefreshTapes.Executes {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) {State : Type} (tm : MultiTapeCTM K Bool State)
    (clock : Desc → ℕ) : Prop :=
  ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
    (saved : List Bool) (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
    (prior : List ℕ) (consumed fuel : ℕ),
    LookupAppendReady layout.read.append d q saved c →
    HoldsRegisterWords layout.read.decoder c (fun _ => []) →
    HoldsRegisterWords layout.read.decoded c (fun _ => []) →
    RowsAt (descLen d + 2) (c.workTapes (layout.read.append.writer 1)) start rows →
    c.workTapePos (layout.read.append.writer 1) =
      entryPos (descLen d + 2) 0 (rows.length * d.tapes) start →
    ResponseControlReady layout.advance d none prior c →
    c.workTapes (timed.clock 2) = tapeOfList (encUnary fuel) →
    c.workTapePos (timed.clock 2) = (consumed : ℤ) →
    BoundedWorkWords reset.localRegisters (roundWordLimit d) c.workTapes →
    (∀ i ∈ reset.localRegisters, c.workTapePos i = 0) →
    c.workTapes (reset.state 2) = tapeOfList [] →
    c.workTapes (reset.output 2) = tapeOfList [] →
    let n := 2 * d.tapes
    let before := embed layout.read.guess (guessReadCfg c.inputPos n (some ()) 0 [])
      c.workTapes c.workTapePos
    let decoded := decodedReadCfg layout.read.guess layout.read.decoded c n
    ∃ staged finish : List Bool → Cfg K Bool Unit input,
      let endpoint := fun bits =>
        finishRoundClockOn timed.clock ((staged bits).withState (none : Option Unit))
      HaltsWithin tm (clock d) (before.withState (some tm.initial)) ∧
      (runList tm (clock d) (before.withState (some tm.initial))).Perm
        ((BitString.enumList n).map fun bits => (finish bits).withState none) ∧
      (∀ bits ∈ BitString.enumList n, (finish bits).workTapePos (timed.clock 2) =
        ((consumed + 1 : ℕ) : ℤ)) ∧
      (∀ bits ∈ BitString.enumList n, (finish bits).output = []) ∧
      (∀ bits ∈ BitString.enumList n, ∀ tape, layout.Preserves tape →
        tape ∉ reset.localRegisters → tape ∉ Set.range timed.clock →
        (finish bits).workTapes tape = c.workTapes tape ∧
          (finish bits).workTapePos tape = c.workTapePos tape) ∧
      (∀ bits ∈ BitString.enumList n, (encodeReadWord bits).getLast? ≠ some true →
        finish bits = endpoint bits ∧ staged bits = decoded bits ∧
          (finish bits).workTapeSymbols (timed.clock 3) = none ∧
          (finish bits).workTapeSymbols (timed.clock 4) = none) ∧
      (∀ reads : Fin d.tapes → Option Bool,
        let bits := tagCells (List.ofFn reads)
        let work := fun i => (reads i).map eBit
        let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
          List.ofFn work⟩)
        let row := rowFromResponse work response
        let nextState := response.elim none Act.state
        let nextPrior := ((prior ++ (response.elim none Act.output).toList).take 2)
        let appended := (lookupAppendCfg layout.read.append (decoded bits) d q work start
          rows).withState (none : Option Unit)
        let nextRows := rows ++ row.toList
        let continuing := row.isSome ∧ nextState.isSome ∧ consumed + 1 < fuel
        (staged bits = if row.isSome then
          (advanceControlCfg layout.advance appended response prior).withState none
          else appended) ∧
        RowsAt (descLen d + 2)
          ((finish bits).workTapes (layout.read.append.writer 1)) start nextRows ∧
        (finish bits).workTapePos (layout.read.append.writer 1) =
          entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start ∧
        (∀ z < start, (finish bits).workTapes (layout.read.append.writer 1) z =
          c.workTapes (layout.read.append.writer 1) z) ∧
        ((finish bits).workTapeSymbols (timed.clock 3) ≠ none ↔ continuing) ∧
        ((finish bits).workTapeSymbols (timed.clock 4) ≠ none ↔
          row.isSome ∧ ¬nextState.isSome) ∧
        (finish bits = if continuing then
          reset.refreshedCfg (endpoint bits) nextState (encList encUnary nextPrior)
          else endpoint bits) ∧
        (row.isSome → ¬ nextState.isSome →
          (finish bits).workTapes (reset.output 1) = tapeOfList (encList encUnary nextPrior) ∧
          (finish bits).workTapePos (reset.output 1) = 0))

/-- The guarded refresh adds no nondeterministic choices. A halted or rejected round
keeps its final row and output, while a continuing one carries control into the next round. -/
public theorem exists_refreshingTimedTranscriptRound :
    ∃ (g s f r a m o : ℕ), ∀ {K : ℕ} (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout) (reset : RoundRefreshTapes timed),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeCTM K Bool State)
        (clock : Desc → ℕ) (bound : ℕ → ℕ), tm.Nonblocking ∧ PolynomiallyBounded bound ∧
        (∀ d, clock d ≤ bound (descLen d)) ∧
        reset.Executes tm clock := by
  classical
  obtain ⟨g, s, f, r, a, m, o, hround⟩ := exists_timedTranscriptRound
  refine ⟨g, s, f, r, a, m, o, fun {K} layout timed reset => ?_⟩
  obtain ⟨Q, _, round, T, B, hnon, hB, hT, hround⟩ := hround layout timed
  let clear := refreshAndClearControl reset.state reset.output reset.scratch
  let guard := branch (timed.clock 3) clear (nop K Bool)
  let extra (x : ℕ) :=
    let limit := 4 * (64 * (x + 1) ^ 2)
    5 * limit + 36 + (reset.scratch.length * (4 * limit + 5) + 1)
  refine ⟨_, inferInstance, round.seq (ofDeterministic guard),
    fun d => T d + (1 + extra (descLen d)), fun x => B x + (1 + extra x),
    hnon.seq (nonblocking_ofDeterministic guard), by dsimp only [extra]; fun_prop,
    fun d => Nat.add_le_add_right (hT d) _, ?_⟩
  intro input c d q saved start rows prior consumed fuel hread hdecoder hfields hrows hpos
    hready hword hhead hbounded hpark hmarkState hmarkOut n before decoded
  obtain ⟨staged, hhalt, hperm, hfuel, _, htimedFrame, hinvalid, hcanon⟩ :=
    hround c d q saved start rows prior consumed fuel hread hdecoder hfields hrows hpos
      hready hword hhead
  let endpoint (bits : List Bool) :=
    finishRoundClockOn timed.clock ((staged bits).withState (none : Option Unit))
  let run (p : Cfg K Bool Unit input) :=
    guard.runFrom (p.withState (some guard.q₀)) (1 + extra (descLen d))
  let finish (bits : List Bool) : Cfg K Bool Unit input := (run (endpoint bits)).withState none
  have withState_eq {p : Cfg K Bool Unit input} (hp : p.state = none) : p.withState none = p :=
    Cfg.ext hp.symm rfl rfl rfl rfl
  have idle (p : Cfg K Bool Unit input) (hblank : p.workTapeSymbols (timed.clock 3) = none) :
      run p = p.withState none :=
    runFrom_branch_nop (timed.clock 3) clear p (by dsimp only [extra]; omega) hblank
  have hstep (reads : Fin d.tapes → Option Bool) :
      let bits := tagCells (List.ofFn reads)
      let work := fun i => (reads i).map eBit
      let response :=
        lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩)
      let nextState := response.elim none Act.state
      let nextOutput := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
      run (endpoint bits) =
        (if (rowFromResponse work response).isSome ∧ nextState.isSome ∧ consumed + 1 < fuel then
          reset.refreshedCfg (endpoint bits) nextState nextOutput
        else endpoint bits).withState none := by
    intro bits work response nextState nextOutput
    obtain ⟨hstaged, _, _, hgo, _⟩ := hcanon reads
    by_cases h : (rowFromResponse work response).isSome ∧ nextState.isSome ∧ consumed + 1 < fuel
    · rw [ite_eq_left h.1] at hstaged
      dsimp only [run, guard]
      rw [runFrom_branch, ite_eq_right (hgo.mpr h), ite_eq_left h,
        show clear.runFrom ((endpoint bits).withState (some clear.q₀)) (extra (descLen d)) =
            (reset.refreshedCfg (endpoint bits) nextState nextOutput).withState none from by
          dsimp only [endpoint]
          rw [hstaged]
          exact (runsBetween_refreshSuccessfulTimedRound timed reset c d q reads start rows prior
            hread.stateBound hready.prefixLength hready.prefixBound hbounded hpark
            hmarkState hmarkOut h.1).1]
      rfl
    · rw [ite_eq_right h]
      exact idle _ (not_not.mp fun hn => h (hgo.mp hn))
  have finishSpec (bits : List Bool) (hb : bits ∈ BitString.enumList n) :
      (run (endpoint bits)).Halted ∧ (finish bits).output = (endpoint bits).output ∧
        ∀ i ∉ reset.localRegisters, (finish bits).workTapes i = (endpoint bits).workTapes i ∧
          (finish bits).workTapePos i = (endpoint bits).workTapePos i := by
    dsimp only [finish]
    by_cases hv : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hb)).mp hv
      rw [hstep reads]
      split
      · exact ⟨rfl, rfl, fun i hi => reset.refreshedCfg_frame _ _ _ hi⟩
      · exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    · rw [idle _ (hinvalid bits hb hv).2.1]
      exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have hseq := haltsWithin_runList_perm_seq_ofDeterministic guard
    (Config.emptyOracleEquiv.symm (before.withState (some round.initial))) hnon hhalt hperm
    finish fun bits hb => Cfg.ext (finishSpec bits hb).1 rfl rfl rfl rfl
  refine ⟨staged, finish, hseq.1, hseq.2,
    fun bits hb => ((finishSpec bits hb).2.2 _ (fun h => (reset.protects _ h).2.2.1 rfl)).2.trans
      (hfuel bits hb),
    fun bits hb => (finishSpec bits hb).2.1.trans (htimedFrame bits hb).1,
    fun bits hb tape hpreserve hlocal hclock =>
      let ⟨hw, hp⟩ := (finishSpec bits hb).2.2 tape hlocal
      let ⟨hw', hp'⟩ := (htimedFrame bits hb).2 tape hpreserve
      ⟨hw.trans (hw' (fun h => hclock ⟨3, h.symm⟩) (fun h => hclock ⟨4, h.symm⟩)),
        hp.trans (hp' (fun h => hclock ⟨2, h.symm⟩))⟩,
    fun bits hb hv => by
      obtain ⟨hs, hg, hd⟩ := hinvalid bits hb hv
      have hfin : finish bits = endpoint bits :=
        (congrArg (Cfg.withState · none) (idle _ hg)).trans
          (withState_eq (finishRoundClockOn_state timed.clock ((staged bits).withState none)))
      exact ⟨hfin, hs, hfin.symm ▸ hg, hfin.symm ▸ hd⟩, ?_⟩
  intro reads bits work response row nextState nextPrior appended nextRows continuing
  obtain ⟨hs, hr, hp, hg, hd⟩ := hcanon reads
  have hfinish : finish bits = if continuing then
      reset.refreshedCfg (endpoint bits) nextState (encList encUnary nextPrior)
      else endpoint bits := by
    dsimp only [finish, bits]
    rw [hstep reads]
    split <;> exact withState_eq (finishRoundClockOn_state timed.clock ((staged _).withState none))
  have hm : bits ∈ BitString.enumList n := BitString.mem_enumList.mpr (by simp [bits, n])
  have logFrame := (finishSpec bits hm).2.2 _ (fun h => (reset.protects _ h).2.1 rfl)
  have ht (i : Fin K) (hx : i ∉ reset.localRegisters) :
      (finish bits).workTapeSymbols i = (endpoint bits).workTapeSymbols i := by
    simp only [Cfg.workTapeSymbols, (finishSpec bits hm).2.2 i hx]
  have writerNe (j : Fin 3) := read_ne_clock timed (Or.inr (Or.inr ⟨1, rfl⟩)) j
  refine ⟨hs,
    (logFrame.1.trans (finishRoundClockOn_workTape _ _ _ (writerNe 1) (writerNe 2))).symm ▸ hr,
    logFrame.2.trans ((finishRoundClockOn_workTapePos _ _ _ (writerNe 0)).trans hp), ?_,
    (ht _ (fun h => (reset.protects _ h).2.2.2.1 rfl)).symm ▸ hg,
    (ht _ (fun h => (reset.protects _ h).2.2.2.2 rfl)).symm ▸ hd, hfinish, ?_⟩
  · intro z hz
    let tape := layout.read.append.writer 1
    obtain ⟨hguess, hfields⟩ := layout.read.readFrame tape
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    obtain ⟨hv, hh⟩ := decodedReadCfg_frame layout.read.guess layout.read.decoded c n bits tape
      hguess hfields
    have hstart : z < (decoded bits).workTapePos tape := by
      rw [show (decoded bits).workTapePos tape = c.workTapePos tape from hh, hpos]
      exact hz.trans_le (le_add_of_nonneg_right (by positivity))
    have hstaged : (staged bits).workTapes tape = appended.workTapes tape := by
      rw [hs]
      split
      · exact (advanceControlCfg_frame_append layout appended response prior tape
          (by simp [tape, LookupAppendTapes.writes])
          (fun he => carry_not_mem_advance
            (show tape ∈ layout.read.append.carryRegisters by
              simp [tape, LookupAppendTapes.carryRegisters])
            (he.symm ▸ Or.inl (Or.inr ⟨1, rfl⟩)))).1
      · rfl
    rw [congrFun logFrame.1 z,
      congrFun (finishRoundClockOn_workTape timed.clock _ tape (writerNe 1) (writerNe 2)) z]
    exact (congrFun hstaged z).trans
      ((lookupAppendCfg_before _ (decoded bits) d q work start rows z hstart).trans (congrFun hv z))
  · intro hrow hhalted
    have hreg : reset.output 1 ∈ layout.advance.registers :=
      reset.outputSource.symm ▸ by simp [ResponseControlTapes.registers]
    rw [hfinish, ite_eq_right fun h => hhalted h.2.1]
    refine ⟨?_, ?_⟩
    · rw [finishRoundClockOn_workTape _ _ _ (advance_ne_clock timed hreg 1)
          (advance_ne_clock timed hreg 2), hs, ite_eq_left hrow, reset.outputSource]
      exact advanceControlCfg_output_word _ _ _ _
    · rw [finishRoundClockOn_workTapePos _ _ _ (advance_ne_clock timed hreg 0),
        hs, ite_eq_left hrow]
      exact (appendPreserves (layout := layout) c d q bits work start rows _
        (layout.advanceFrame _ hreg fun h => layout.outputResponse
          ⟨_, reset.outputSource.symm.trans h⟩)).2.trans (hpark _ (outputReg reset 1))

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
