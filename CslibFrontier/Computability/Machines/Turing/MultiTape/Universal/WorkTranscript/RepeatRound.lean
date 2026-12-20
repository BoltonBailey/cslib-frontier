/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.RefreshRound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Loop
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.Extract
import Mathlib.Tactic.Linarith

/-!
# Repeating native work-transcript rounds

The counted controller consumes one cell of unary fuel per round. Each continuing branch restores
the same physical layout with the updated state, output prefix and transcript frontier.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding MultiTapeCTM MultiTapeMachine MultiTapeMachine.RepeatUntilBlank

variable {K k g s f r a m o : ℕ} {input : List Bool}
variable {layout : TranscriptRoundTapes K g s f r a m o}
variable {timed : TimedRoundTapes layout}

/-- The registers needed by the repeated controller and its refresh. -/
@[expose] public def RoundRefreshTapes.roundRegisters (reset : RoundRefreshTapes timed) :
    Set (Fin K) :=
  layout.read.registers ∪ layout.advance.registers ∪ reset.localRegisters

/-- All temporary data is blank at the start of a round. -/
@[expose] public def RoundRefreshTapes.BlankScratch (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) : Prop :=
  ∀ i ∈ reset.roundRegisters, i ∉ RoundRefreshTapes.retained timed →
    c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0

/-- The physical append frontier and the semantic symbol bounds needed for replay. -/
public structure StoredRows (writer : Fin K) (d : Desc) (start : ℤ)
    (rows : List (WorkTranscriptRow d.tapes)) (c : Cfg K Bool Unit input) : Prop where
  /-- All accumulated rows are stored at the current transcript origin. -/
  transcript : RowsAt (descLen d + 2) (c.workTapes writer) start rows
  /-- The writer is parked immediately after the accumulated rows. -/
  frontier : c.workTapePos writer = entryPos (descLen d + 2) 0 (rows.length * d.tapes) start
  /-- The transcript preserves a blank prefix for the replay rewind. -/
  logBefore : ∀ z < start, c.workTapes writer z = none
  /-- Every stored read fits the reserved symbol field. -/
  readFits : ∀ i, ∀ row ∈ rows, (eSym (row.read i)).length ≤ descLen d + 2
  /-- Every stored write fits the reserved symbol field. -/
  writeFits : ∀ i, ∀ row ∈ rows, ∀ v, (row.action i).1 = some v →
    (eSym v).length ≤ descLen d + 2
  /-- Each logged observation is blank or a bit symbol. -/
  binaryReads : BinaryReads rows

/-- The buffered words needed to start a round, together with the fuel cursor and frontier. -/
public structure RoundRefreshTapes.Ready (reset : RoundRefreshTapes timed)
    (d : Desc) (q : ℕ) (saved : List Bool) (start : ℤ)
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (consumed fuel : ℕ)
    (c : Cfg K Bool Unit input) : Prop where
  /-- All temporary words for the next round are blank and parked. -/
  blank : reset.BlankScratch c
  /-- The lookup's key, width and saved observation are available. -/
  lookup : LookupAppendReady layout.read.append d q saved c
  /-- The read decoder starts with no residual data. -/
  decoder : HoldsRegisterWords layout.read.decoder c (fun _ => [])
  /-- Its split read fields also start blank. -/
  fields : HoldsRegisterWords layout.read.decoded c (fun _ => [])
  /-- The continuation's prefix and scratch satisfy its preconditions. -/
  advance : ResponseControlReady layout.advance d none prior c
  /-- The upstream scanner sees its initial words and parked heads. -/
  scanner : embed layout.read.guess
    (guessReadCfg c.inputPos (2 * d.tapes) c.state 0 []) c.workTapes c.workTapePos = c
  /-- The transcript is ready for either another append or the replay pass. -/
  stored : StoredRows (layout.read.append.writer 1) d start rows c
  /-- Fixed unary fuel, read by moving the head without erasing any of the word. -/
  fuelWord : c.workTapes (timed.clock 2) = tapeOfList (encUnary fuel)
  /-- Exactly one cell has been passed for each round already run. -/
  fuelHead : c.workTapePos (timed.clock 2) = (consumed : ℤ)

private def responseForReads (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (reads : Fin d.tapes → Option Bool) : Option Act :=
  lookupAction (d, ⟨q, (inputSymbolAt input p).map eBit, List.ofFn fun i => (reads i).map eBit⟩)

private theorem localReady {reset : RoundRefreshTapes timed}
    {d : Desc} {q : ℕ} {saved : List Bool} {start : ℤ} {rows : List (WorkTranscriptRow d.tapes)}
    {prior : List ℕ} {consumed fuel : ℕ} {c : Cfg K Bool Unit input}
    (h : reset.Ready d q saved start rows prior consumed fuel c) :
    BoundedWorkWords reset.localRegisters (roundWordLimit d) c.workTapes ∧
      (∀ i ∈ reset.localRegisters, c.workTapePos i = 0) ∧
      c.workTapes (reset.state 2) = tapeOfList [] ∧
        c.workTapes (reset.output 2) = tapeOfList [] := by
  have limit : 4 * descLen d + 3 ≤ roundWordLimit d := by
    simp only [roundWordLimit, pow_two]
    nlinarith [Nat.zero_le (descLen d)]
  have keyLength : (encUnary q).length ≤ roundWordLimit d := by
    simpa only [encUnary_apply, List.length_replicate] using h.lookup.stateBound.trans (by omega)
  have prefixLength : (encList encUnary prior).length ≤ roundWordLimit d :=
    (length_encList_le encUnary prior fun j hj => by
      simpa only [encUnary_apply, List.length_replicate] using h.advance.prefixBound j hj).trans
      (by have := h.advance.prefixLength; nlinarith)
  have ready (i) (hi : i ∈ reset.localRegisters) :
      (∃ word : List Bool, c.workTapes i = tapeOfList word ∧ word.length ≤ roundWordLimit d) ∧
        c.workTapePos i = 0 := by
    classical
    by_cases hr : i ∈ RoundRefreshTapes.retained timed
    · rcases reset.localCarry i hi hr with hs | ho
      · rw [hs, reset.stateTarget]
        exact ⟨⟨_, h.lookup.key 1 (by decide), keyLength⟩, h.lookup.keyHeads 1⟩
      · rw [ho, reset.outputTarget]
        exact ⟨⟨_, h.advance.packWords 0, prefixLength⟩, h.advance.packHeads 0⟩
    · obtain ⟨hw, hp⟩ := h.blank i (Or.inr hi) hr
      exact ⟨⟨[], hw, Nat.zero_le _⟩, hp⟩
  exact ⟨fun i hi => (ready i hi).1, fun i hi => (ready i hi).2,
    (h.blank (reset.state 2) (Or.inr (Or.inl (Or.inl ⟨2, rfl⟩))) reset.markerTemp.1).1,
    (h.blank (reset.output 2) (Or.inr (Or.inl (Or.inr ⟨2, rfl⟩))) reset.markerTemp.2).1⟩

private theorem storedAppend {d : Desc} {q : ℕ} {start : ℤ}
    {rows : List (WorkTranscriptRow d.tapes)} {c after : Cfg K Bool Unit input}
    (h : StoredRows (layout.read.append.writer 1) d start rows c)
    (reads : Fin d.tapes → Option Bool) :
    let response := responseForReads d q c.inputPos reads
    let nextRows := rows ++ (rowFromResponse (fun i => (reads i).map eBit) response).toList
    RowsAt (descLen d + 2) (after.workTapes (layout.read.append.writer 1)) start nextRows →
    after.workTapePos (layout.read.append.writer 1) =
      entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start →
    (∀ z < start, after.workTapes (layout.read.append.writer 1) z =
      c.workTapes (layout.read.append.writer 1) z) →
    StoredRows (layout.read.append.writer 1) d start nextRows after := by
  intro response nextRows hrows hlog hbefore
  refine ⟨hrows, hlog, fun z hz => (hbefore z hz).trans (h.logBefore z hz), ?_, ?_, ?_⟩
  · intro i row hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.readFits i row hr
    · obtain ⟨_, _, hread, _⟩ := rowFromResponse_some (Option.mem_toList.mp hr)
      exact hread ▸ length_eSym_le ((getD_map_eBit_le (reads i)).trans (Nat.le_add_left _ _))
  · intro i row hr v hv
    exact (List.mem_append.mp hr).elim (h.writeFits i row · v hv) fun hr =>
      rowFromLookup_write_fits d _ _ row (Option.mem_toList.mp hr) i v hv
  · intro row hr i
    rcases List.mem_append.mp hr with hr | hr
    · exact h.binaryReads row hr i
    · obtain ⟨_, _, hread, _⟩ := rowFromResponse_some (Option.mem_toList.mp hr)
      exact ⟨reads i, congrFun hread.symm i⟩

private theorem nextReady {reset : RoundRefreshTapes timed}
    (hscratch : ∀ i, i ∈ reset.scratch ↔
      ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
    {d : Desc} {q : ℕ} {saved : List Bool} {start : ℤ} {rows : List (WorkTranscriptRow d.tapes)}
    {prior : List ℕ} {consumed fuel : ℕ} {c : Cfg K Bool Unit input}
    (h : reset.Ready d q saved start rows prior consumed fuel c)
    (reads : Fin d.tapes → Option Bool) :
    let response := responseForReads d q c.inputPos reads
    let nextState := response.elim none Act.state
    let nextPrior := (prior ++ (response.elim none Act.output).toList).take 2
    let nextRows := rows ++ (rowFromResponse (fun i => (reads i).map eBit) response).toList
    let after := reset.continuingCfg timed c d q reads start rows prior
    RowsAt (descLen d + 2) (after.workTapes (layout.read.append.writer 1)) start nextRows →
    after.workTapePos (layout.read.append.writer 1) =
      entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start →
    (∀ z < start, after.workTapes (layout.read.append.writer 1) z =
      c.workTapes (layout.read.append.writer 1) z) →
    after.workTapePos (timed.clock 2) = ((consumed + 1 : ℕ) : ℤ) →
    reset.Ready d (nextState.getD 0) (peekWord (inputSymbolAt input c.inputPos))
      start nextRows nextPrior (consumed + 1) fuel after := by
  intro response nextState nextPrior nextRows after hrows hlog hbefore hfuel
  obtain ⟨hd, hf⟩ := reset.continuingCfg_decoderReady timed hscratch c d q reads start rows prior
    fun i hi hn => h.blank i (Or.inl (Or.inl hi)) hn
  exact ⟨fun i hi hn =>
      let ⟨hw, hh⟩ := h.blank i hi hn
      reset.refreshedCfg_blank timed hscratch c d q reads start rows prior i hn hw hh,
    reset.continuingCfg_lookupReady timed hscratch c d q reads start rows prior saved h.lookup
      fun i hi hn => h.blank i (Or.inl (Or.inl (Or.inr
        (layout.read.append.blankRegisters_subset_registers hi)))) hn,
    hd, hf,
    reset.continuingCfg_advanceReady timed hscratch c d q reads start rows prior
      h.advance.prefixBound (h.advance.packHeads 0)
      fun i hi hn => h.blank i (Or.inl (Or.inr hi)) hn,
    reset.refreshedCfg_guessReady timed hscratch c d q reads start rows prior,
    storedAppend (layout := layout) (q := q) h.stored reads hrows hlog hbefore,
    (reset.continuingCfg_fuelWord timed c d q reads start rows prior).trans h.fuelWord, hfuel⟩

private theorem continuingInputPos (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) :
    let response := responseForReads d q c.inputPos reads
    (reset.continuingCfg timed c d q reads start rows prior).inputPos =
      moveInputPos c.inputPos (response.elim 0 Act.inputTape) := by
  let appended := lookupAppendCfg layout.read.append
    (decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes)
      (tagCells (List.ofFn reads))) d q (fun i => (reads i).map eBit) start rows
  let advanced := (advanceControlCfg layout.advance appended
    (responseForReads d q c.inputPos reads) prior).withState (none : Option Unit)
  exact (finishRoundClockOn_io timed.clock advanced).1.trans
    (congrArg (moveInputPos · _) (lookupAppendCfg_inputPos ..))

private theorem inputSymbol_bits (p : Fin (input.length + 2)) :
    inputSymbol (input.map eBit) p.val = (inputSymbolAt input p).map eBit := by
  by_cases hz : p.val = 0 <;>
    simp [inputSymbol, inputSymbolAt, hz, List.head?_drop]

private theorem checkControl_cons_lookup (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (reads : Fin d.tapes → Option Bool) (row : WorkTranscriptRow d.tapes)
    (tail : List (WorkTranscriptRow d.tapes)) :
    let response := responseForReads d q p reads
    rowFromResponse (fun i => (reads i).map eBit) response = some row →
    let m := response.elim 0 Act.inputTape
    checkControl d (input.map eBit) (some q) p.val (row :: tail) =
      (checkControl d (input.map eBit) (response.elim none Act.state)
        (moveInputPos p m).val tail).map
        (fun out => (response.elim none Act.output).toList ++ out) := by
  intro response hrow m
  obtain ⟨act, found, hr, ha⟩ := rowFromResponse_some hrow
  obtain ⟨entry, hentry, rfl⟩ := Option.map_eq_some_iff.mp found
  have hv : moveInput p.val (inputSymbol (input.map eBit) p.val) entry.2.inputTape =
      (moveInputPos p entry.2.inputTape).val := by
    let p' : Fin ((input.map eBit).length + 2) := Fin.cast (by simp) p
    refine (moveInput_val (x := input.map eBit) p' entry.2.inputTape).trans ?_
    exact_mod_cast show ((moveInputPos p' entry.2.inputTape).val : ℤ) =
        ↑(moveInputPos p entry.2.inputTape).val by
      simp only [val_moveInputPos_eq, List.length_map, p', Fin.val_cast]
  have he' : d.table.find? (·.1 = ⟨q, inputSymbol (input.map eBit) p.val, List.ofFn row.read⟩) =
      some entry := by
    rwa [hr, inputSymbol_bits]
  simp only [m, found, checkControl, Option.bind_eq_bind, Option.bind_some, he', ha, ↓reduceIte,
    hv, Option.map_eq_bind]
  rfl

private def AcceptedSuffix (d : Desc) (state : Option ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (fuel : ℕ) : Prop :=
  ∃ (suffix : List (WorkTranscriptRow d.tapes)) (out : List ℕ),
    suffix.length ≤ fuel ∧ BinaryReads suffix ∧
    checkControl d (input.map eBit) state p.val suffix = some out ∧
    (∀ i, checkTape i Tape.blank (rows ++ suffix) = true) ∧
    (prior ++ out).take 2 = [eBit true]

private def AcceptsAfterRead (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (fuel : ℕ)
    (reads : Fin d.tapes → Option Bool) : Prop :=
  let response := responseForReads d q p reads
  ∃ row, rowFromResponse (fun i => (reads i).map eBit) response = some row ∧
    AcceptedSuffix d (response.elim none Act.state)
      (moveInputPos p (response.elim 0 Act.inputTape)) (rows ++ [row])
      ((prior ++ (response.elim none Act.output).toList).take 2) fuel

private theorem acceptedSuffix_halt (d : Desc) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (fuel : ℕ) :
    AcceptedSuffix d none p rows prior fuel ↔
      (∀ i, checkTape i Tape.blank rows = true) ∧ prior.take 2 = [eBit true] := by
  constructor
  · rintro ⟨_ | ⟨row, tail⟩, out, _, _, hctrl, htapes, hword⟩
    · obtain rfl : [] = out := Option.some.inj hctrl
      simpa using And.intro htapes hword
    · simp [checkControl, Option.bind_eq_bind] at hctrl
  · rintro ⟨htapes, hword⟩
    exact ⟨[], [], by simp, by simp [BinaryReads], rfl,
      by simpa using htapes, by simpa using hword⟩

private theorem acceptedSuffix_zero (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) :
    ¬ AcceptedSuffix d (some q) p rows prior 0 := by
  rintro ⟨suffix, out, hlen, _, hctrl, _⟩
  have hn : suffix = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
  simp [hn, checkControl] at hctrl

private theorem rowFromResponse_eq_some {reads : Fin k → Option ℕ}
    (act : Act) (row : WorkTranscriptRow k) (hr : row.read = reads)
    (ha : act.workTapes = List.ofFn row.action) :
    rowFromResponse reads (some act) = some row := by
  simp only [rowFromResponse, Option.bind_some, ha, List.length_ofFn, ↓reduceDIte]
  cases row
  simp_all

private theorem acceptedSuffix_step (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (n : ℕ) :
    AcceptedSuffix d (some q) p rows prior (n + 1) ↔
      ∃ reads, AcceptsAfterRead d q p rows prior n reads := by
  constructor
  · rintro ⟨_ | ⟨row, tail⟩, out, hlen, binary, hctrl, htape, hpref⟩
    · simp [checkControl] at hctrl
    obtain ⟨_, hq, entry, he, ha, _, _, _⟩ := checkControl_cons hctrl
    obtain rfl := Option.some.inj hq
    choose reads hreads using binary row (List.mem_cons_self ..)
    have hread : row.read = fun i => (reads i).map eBit := funext fun i => (hreads i).symm
    have hresp : responseForReads d q p reads = some entry.2 := by
      unfold responseForReads lookupAction
      rw [← inputSymbol_bits, ← hread, he]
      rfl
    have hr : rowFromResponse (fun i => (reads i).map eBit) (responseForReads d q p reads) =
        some row := hresp ▸ rowFromResponse_eq_some entry.2 row hread ha
    have move := hctrl ▸ checkControl_cons_lookup d q p reads row tail hr
    obtain ⟨remaining, hrem, hout⟩ := Option.map_eq_some_iff.mp move.symm
    refine ⟨reads, row, hr, tail, remaining, Nat.le_of_succ_le_succ hlen,
      fun r hm => binary r (List.mem_cons_of_mem _ hm), hrem,
      by simpa only [List.append_assoc, List.singleton_append] using htape, ?_⟩
    simpa only [List.take_two_append_take_two, List.append_assoc, hout] using hpref
  · rintro ⟨reads, row, hrow, tail, out, hlen, hbinary, hctrl, htapes, hword⟩
    refine ⟨row :: tail, _, Nat.succ_le_succ hlen, ?_, ?_,
      by simpa only [List.append_assoc, List.singleton_append] using htapes,
      by simpa only [List.take_two_append_take_two, List.append_assoc] using hword⟩
    · obtain ⟨_, _, hread, _⟩ := rowFromResponse_some hrow
      intro r hm i
      exact (List.mem_cons.mp hm).elim (fun h => ⟨reads i, h ▸ congrFun hread.symm i⟩)
        (fun hm => hbinary r hm i)
    · rw [checkControl_cons_lookup d q p reads row tail hrow]
      exact congrArg (Option.map _) hctrl

private theorem read_eq_of_checks (i : Fin k) (tape : Tape)
    (rows : List (WorkTranscriptRow k)) {a b : WorkTranscriptRow k}
    {as bs : List (WorkTranscriptRow k)}
    (ha : checkTape i tape (rows ++ a :: as) = true)
    (hb : checkTape i tape (rows ++ b :: bs) = true) : a.read i = b.read i := by
  induction rows generalizing tape with
  | nil =>
    simp only [List.nil_append, checkTape, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    exact ha.1.trans hb.1.symm
  | cons row rest ih =>
    simp only [List.cons_append, checkTape, Bool.and_eq_true] at ha hb
    exact ih _ ha.2 hb.2

private theorem acceptsAfterRead_unique (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (fuel : ℕ)
    {reads other : Fin d.tapes → Option Bool}
    (h : AcceptsAfterRead d q p rows prior fuel reads)
    (h' : AcceptsAfterRead d q p rows prior fuel other) : reads = other := by
  obtain ⟨row, hr, _, _, _, _, _, htapes, _⟩ := h
  obtain ⟨row', hr', _, _, _, _, _, htapes', _⟩ := h'
  obtain ⟨_, _, hread, _⟩ := rowFromResponse_some hr
  obtain ⟨_, _, hread', _⟩ := rowFromResponse_some hr'
  funext i
  apply Option.map_injective eBit.injective
  rw [← congrFun hread i, ← congrFun hread' i]
  exact read_eq_of_checks i Tape.blank rows
    (by simpa only [List.append_assoc, List.singleton_append] using htapes i)
    (by simpa only [List.append_assoc, List.singleton_append] using htapes' i)

private theorem rawGuess_sum (w : ℕ) (cost : List Bool → ℕ)
    (accepts : (Fin w → Option Bool) → Prop) [DecidablePred accepts]
    (reject : ∀ bits ∈ BitString.enumList (2 * w),
      (encodeReadWord bits).getLast? ≠ some true → cost bits = 0)
    (canonical : ∀ reads, cost (tagCells (List.ofFn reads)) = if accepts reads then 1 else 0)
    (unique : ∀ {reads other}, accepts reads → accepts other → reads = other) :
    ((BitString.enumList (2 * w)).map cost).sum = if ∃ reads, accepts reads then 1 else 0 := by
  classical
  let yes (bits : List Bool) := decide (cost bits = 1)
  have count : ((BitString.enumList (2 * w)).map cost).sum =
      (BitString.enumList (2 * w)).countP (fun bits =>
        decide ((encodeReadWord bits).getLast? = some true) && yes bits) := by
    refine List.sum_map_eq_countP fun bits hm => ?_
    by_cases h : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hm)).mp h
      by_cases ha : accepts reads <;> simp [canonical, yes, h, ha]
    · simp [reject bits hm h, h]
  rw [count, countP_validReadWords]
  have canonBool (reads : Fin w → Option Bool) :
      yes (tagCells (List.ofFn reads)) = decide (accepts reads) := by
    by_cases h : accepts reads <;> simp [yes, canonical, h]
  simp only [canonBool, decide_eq_true_eq]
  by_cases hex : ∃ reads, accepts reads
  · obtain ⟨reads, ha⟩ := hex
    have hs : Finset.univ.filter accepts = {reads} := by
      ext other
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => unique h ha, (· ▸ ha)⟩
    rw [hs, Finset.card_singleton, ite_eq_left ⟨reads, ha⟩]
  · simp [Finset.filter_eq_empty_iff.mpr fun r _ h => hex ⟨r, h⟩, hex]

/-- Every reserved tape still has its original word and head position, and the
writer has emitted no external symbols. -/
@[expose] public def RoundRefreshTapes.PreservesAux (reset : RoundRefreshTapes timed)
    (initial current : Cfg K Bool Unit input) : Prop :=
  current.output = [] ∧
  ∀ tape, layout.Preserves tape → tape ∉ reset.localRegisters → tape ∉ Set.range timed.clock →
    current.workTapes tape = initial.workTapes tape ∧
      current.workTapePos tape = initial.workTapePos tape

private theorem preservesAux_trans {reset : RoundRefreshTapes timed}
    {a b c : Cfg K Bool Unit input} (hab : reset.PreservesAux a b)
    (hbc : reset.PreservesAux b c) : reset.PreservesAux a c :=
  ⟨hbc.1, fun t hp hl hc =>
    ⟨(hbc.2 t hp hl hc).1.trans (hab.2 t hp hl hc).1,
      (hbc.2 t hp hl hc).2.trans (hab.2 t hp hl hc).2⟩⟩

private theorem withState_none_eq {Q : Type} {c : Cfg K Bool Unit input} (h : c.state = none) :
    (c.withState (none : Option Q)).withState (none : Option Unit) = c :=
  Cfg.ext h.symm rfl rfl rfl rfl

private theorem preparedRound {reset : RoundRefreshTapes timed} {Q : Type}
    {body : MultiTapeCTM K Bool Q} {clock : Desc → ℕ}
    (executes : reset.Executes body clock)
    (hscratch : ∀ i, i ∈ reset.scratch ↔
      ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
    {d : Desc} {q : ℕ} {saved : List Bool} {start : ℤ} {rows : List (WorkTranscriptRow d.tapes)}
    {prior : List ℕ} {consumed fuel : ℕ} {c : Cfg K Bool Unit input}
    (ready : reset.Ready d q saved start rows prior consumed fuel c) :
    ∃ finish : List Bool → Cfg K Bool Unit input,
      body.HaltsWithin (clock d) (c.withState (some body.initial)) ∧
      (body.runList (clock d) (c.withState (some body.initial))).Perm
        ((BitString.enumList (2 * d.tapes)).map fun bits => (finish bits).withState none) ∧
      (∀ bits ∈ BitString.enumList (2 * d.tapes),
        (finish bits).state = none ∧ reset.PreservesAux c (finish bits)) ∧
      (∀ bits ∈ BitString.enumList (2 * d.tapes), (encodeReadWord bits).getLast? ≠ some true →
        (finish bits).workTapeSymbols (timed.clock 3) = none ∧
        (finish bits).workTapeSymbols (timed.clock 4) = none) ∧
      (∀ reads : Fin d.tapes → Option Bool,
        let bits := tagCells (List.ofFn reads)
        let response := responseForReads d q c.inputPos reads
        let row := rowFromResponse (fun i => (reads i).map eBit) response
        let nextState := response.elim none Act.state
        let nextPrior := (prior ++ (response.elim none Act.output).toList).take 2
        let out := finish bits
        ((out.workTapeSymbols (timed.clock 3) ≠ none) ↔
          row.isSome ∧ nextState.isSome ∧ consumed + 1 < fuel) ∧
        ((out.workTapeSymbols (timed.clock 4) ≠ none) ↔ row.isSome ∧ ¬ nextState.isSome) ∧
        (∀ r, row = some r → StoredRows (layout.read.append.writer 1) d start (rows ++ [r]) out) ∧
        (∀ r q', row = some r → nextState = some q' → consumed + 1 < fuel →
          reset.Ready d q' (peekWord (inputSymbolAt input c.inputPos))
            start (rows ++ [r]) nextPrior (consumed + 1) fuel out ∧
          out.inputPos = moveInputPos c.inputPos (response.elim 0 Act.inputTape)) ∧
        (∀ r, row = some r → nextState = none →
          out.workTapes (reset.output 1) = tapeOfList (encList encUnary nextPrior) ∧
          out.workTapePos (reset.output 1) = 0)) := by
  obtain ⟨hb, hp, hs, ho⟩ := localReady ready
  obtain ⟨staged, actual, hhalt, hperm, hfuel, hsilent, hframe, hbad, hgood⟩ :=
    executes c d q saved start rows prior consumed fuel ready.lookup ready.decoder ready.fields
      ready.stored.transcript ready.stored.frontier ready.advance ready.fuelWord ready.fuelHead
      hb hp hs ho
  have eqStart : (embed layout.read.guess
      (guessReadCfg c.inputPos (2 * d.tapes) (some ()) 0 []) c.workTapes c.workTapePos).withState
        (some body.initial) = c.withState (some body.initial) := by
    simpa only [Cfg.withState, embed, guessReadCfg] using
      congrArg (·.withState (some body.initial)) ready.scanner
  rw [eqStart] at hhalt hperm
  refine ⟨fun bits => (actual bits).withState (none : Option Unit), hhalt, hperm,
    fun bits hb => ⟨rfl, hsilent bits hb, hframe bits hb⟩,
    fun bits hb htag => (hbad bits hb htag).2.2, ?_⟩
  intro reads bits response row nextState nextPrior out
  obtain ⟨hstaged, hrows, hfront, hbefore, hgo, hdone, hfinish, houtput⟩ := hgood reads
  refine ⟨hgo, hdone, fun r hr => ?_, fun r q' hr hq hlt => ?_, fun r hr hq => ?_⟩
  · have hst := storedAppend (layout := layout) (q := q) (after := out) ready.stored reads
      hrows hfront hbefore
    dsimp only [row, response, responseForReads] at hr
    simpa only [responseForReads, hr, Option.toList_some] using hst
  · have cont : row.isSome ∧ nextState.isSome ∧ consumed + 1 < fuel :=
      ⟨by simp [hr], by simp [hq], hlt⟩
    change staged bits = if row.isSome then _ else _ at hstaged
    rw [ite_eq_left cont.1] at hstaged
    change actual bits =
      if row.isSome ∧ nextState.isSome ∧ consumed + 1 < fuel then _ else _ at hfinish
    rw [ite_eq_left cont] at hfinish
    change actual bits = reset.refreshedCfg
      (finishRoundClockOn timed.clock ((staged bits).withState (none : Option Unit)))
      nextState (encList encUnary nextPrior) at hfinish
    rw [hstaged] at hfinish
    have hfinal : actual bits = reset.continuingCfg timed c d q reads start rows prior := hfinish
    have hfp := hfuel bits (BitString.mem_enumList.mpr (by simp [bits]))
    rw [hfinal] at hrows hfront hbefore hfp
    have hstate : (reset.continuingCfg timed c d q reads start rows prior).state = none :=
      finishRoundClockOn_state _ _
    have hresult : out = reset.continuingCfg timed c d q reads start rows prior := by
      dsimp only [out]
      rw [hfinal]
      exact Cfg.ext hstate.symm rfl rfl rfl rfl
    rw [hresult]
    have hnr := nextReady hscratch ready reads hrows hfront hbefore hfp
    dsimp only [row, nextState, response, responseForReads] at hr hq
    exact ⟨by simpa only [responseForReads, nextPrior, response, hr, hq, Option.toList_some,
        Option.getD_some] using hnr,
      continuingInputPos reset c d q reads start rows prior⟩
  · dsimp only [row, nextState, response, responseForReads] at hr hq
    exact houtput (by simp [hr]) (by simp [hq])

/-- Acceptance occurs once when the stored writer state has an accepting suffix.
The verdict is a deterministic check of the completion flag, tape replay, and output. -/
private theorem countP_preparedRounds {reset : RoundRefreshTapes timed} {Q : Type}
    {body : MultiTapeCTM K Bool Q} {clock : Desc → ℕ}
    (executes : reset.Executes body clock)
    (hscratch : ∀ i, i ∈ reset.scratch ↔
      ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
    (initial : Cfg K Bool Unit input) (d : Desc) (start : ℤ) (fuel : ℕ)
    (verdict : Cfg K Bool Unit input → Bool)
    (reject : ∀ out, reset.PreservesAux initial out →
      out.workTapeSymbols (timed.clock 4) = none → verdict out = false)
    (compare : ∀ out rows prefixWord, reset.PreservesAux initial out →
      out.workTapeSymbols (timed.clock 4) ≠ none → rows.length ≤ fuel →
      StoredRows (layout.read.append.writer 1) d start rows out →
      out.workTapes (reset.output 1) = tapeOfList (encList encUnary prefixWord) →
      out.workTapePos (reset.output 1) = 0 →
      (verdict out = true ↔ (∀ i, checkTape i Tape.blank rows = true) ∧ prefixWord = [eBit true]))
    (n : ℕ) (c : Cfg K Bool Unit input) (q : ℕ) (saved : List Bool)
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (consumed : ℕ)
    (remaining : consumed + n = fuel) (hlen : rows.length ≤ consumed)
    (ready : reset.Ready d q saved start rows prior consumed fuel c)
    (frame : reset.PreservesAux initial c)
    (live : c.workTapeSymbols (timed.clock 3) ≠ none)
    (doneBlank : c.workTapeSymbols (timed.clock 4) = none) :
    (runRounds (timed.clock 3) body (clock d) n c).countP verdict =
      @ite ℕ (AcceptedSuffix d (some q) c.inputPos rows prior n)
        (Classical.propDecidable _) 1 0 := by
  classical
  let goTape := timed.clock 3
  let doneTape := timed.clock 4
  let run : ℕ → Cfg K Bool Unit input → List (Cfg K Bool Unit input) :=
    runRounds goTape body (clock d)
  have frozen {p : Cfg K Bool Unit input} (hg : p.workTapeSymbols goTape = none) (m : ℕ) :
      run m p = [p] := by
    cases m <;> simp [run, runRounds, hg]
  induction n generalizing c q saved rows prior consumed with
  | zero =>
    simp [runRounds, reject c frame doneBlank, acceptedSuffix_zero]
  | succ n ih =>
    obtain ⟨finish, _, hperm, hframe, hbad, hgood⟩ := preparedRound executes hscratch ready
    let cost (bits : List Bool) := (run n (finish bits)).countP verdict
    let viable := AcceptsAfterRead d q c.inputPos rows prior n
    have aux (bits) (hb : bits ∈ BitString.enumList (2 * d.tapes)) :=
      preservesAux_trans frame (hframe bits hb).2
    have rejected (bits) (hb : bits ∈ BitString.enumList (2 * d.tapes))
        (hg : (finish bits).workTapeSymbols goTape = none)
        (hd : (finish bits).workTapeSymbols doneTape = none) : cost bits = 0 := by
      simp [cost, frozen hg, reject _ (aux bits hb) hd]
    have canonical (reads : Fin d.tapes → Option Bool) :
        cost (tagCells (List.ofFn reads)) = if viable reads then 1 else 0 := by
      let bits := tagCells (List.ofFn reads)
      let response := responseForReads d q c.inputPos reads
      let row := rowFromResponse (fun i => (reads i).map eBit) response
      let next := response.elim none Act.state
      let pref := (prior ++ (response.elim none Act.output).toList).take 2
      let pos := moveInputPos c.inputPos (response.elim 0 Act.inputTape)
      have hb : bits ∈ BitString.enumList (2 * d.tapes) :=
        BitString.mem_enumList.mpr (by simp [bits])
      obtain ⟨hg, hd, hstored, hnext, hword⟩ := hgood reads
      cases hrow : row with
      | none =>
        rw [ite_eq_right (by simp [viable, AcceptsAfterRead, response, row, hrow])]
        exact rejected bits hb (by grind) (by grind)
      | some r =>
        have hQ : viable reads ↔ AcceptedSuffix d next pos (rows ++ [r]) pref n := by
          simp [viable, AcceptsAfterRead, response, row, next, pos, pref, hrow]
        have hlen' : (rows ++ [r]).length ≤ consumed + 1 := by simpa using Nat.succ_le_succ hlen
        cases hnext_st : next with
        | none =>
          obtain ⟨hw, hp⟩ := hword r hrow hnext_st
          have hg' : (finish bits).workTapeSymbols goTape = none := by grind
          have out := compare (finish bits) (rows ++ [r]) pref (aux bits hb) (by grind)
            (hlen'.trans (by omega)) (hstored r hrow) hw hp
          have exactRead : viable reads ↔ verdict (finish bits) = true := by
            rw [hQ, hnext_st, acceptedSuffix_halt, out]
            simp only [pref, List.take_take, Nat.min_self]
          simp [cost, bits, frozen hg', exactRead]
        | some q' =>
          by_cases enough : consumed + 1 < fuel
          · obtain ⟨ready', hpos⟩ := hnext r q' hrow hnext_st enough
            have he := ih (finish bits) q' _ (rows ++ [r]) pref (consumed + 1)
              (by omega) hlen' ready' (aux bits hb) (by grind) (by grind)
            simp [cost, run, goTape, bits, pos, response, he, hpos, hQ, hnext_st]
          · have hno : ¬ viable reads := fun h =>
              acceptedSuffix_zero d q' pos (rows ++ [r]) pref (by
                have hz : n = 0 := by omega
                simpa [hz, hnext_st] using hQ.mp h)
            rw [ite_eq_right hno]
            exact rejected bits hb (by grind) (by grind)
    have countSum : (run (n + 1) c).countP verdict =
        ((BitString.enumList (2 * d.tapes)).map cost).sum := by
      dsimp only [run, goTape]
      rw [runRounds, ite_eq_right live, List.countP_flatMap]
      let f (out : Cfg K Bool Q input) :=
        (run n (out.withState (none : Option Unit))).countP verdict
      change ((body.runList (clock d) (c.withState (some body.initial))).map f).sum = _
      rw [(hperm.map f).sum_eq, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun bits hb => by
        simp [f, cost, withState_none_eq (hframe bits hb).1])
    change (run (n + 1) c).countP verdict = _
    rw [countSum, rawGuess_sum d.tapes cost viable
      (fun bits hb hv => rejected bits hb (hbad bits hb hv).1 (hbad bits hb hv).2)
      canonical (acceptsAfterRead_unique d q c.inputPos rows prior n)]
    simp only [acceptedSuffix_step, viable]

/-- For a prepared initial state, counting the guarded writer endpoints with a
correct replay verdict returns exactly the Boolean value of transcript acceptance. -/
public theorem countP_runRounds_transcript {reset : RoundRefreshTapes timed} {Q : Type}
    {body : MultiTapeCTM K Bool Q} {clock : Desc → ℕ}
    (executes : reset.Executes body clock)
    (hscratch : ∀ i, i ∈ reset.scratch ↔
      ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (start : ℤ) (fuel : ℕ) (saved : List Bool)
    (ready : reset.Ready d d.q₀ saved start [] [] 0 fuel c) (head : c.inputPos.val = 1)
    (live : c.workTapeSymbols (timed.clock 3) ≠ none)
    (doneBlank : c.workTapeSymbols (timed.clock 4) = none)
    (verdict : Cfg K Bool Unit input → Bool)
    (reject : ∀ out, reset.PreservesAux c out →
      out.workTapeSymbols (timed.clock 4) = none → verdict out = false)
    (compare : ∀ out rows prefixWord, reset.PreservesAux c out →
      out.workTapeSymbols (timed.clock 4) ≠ none → rows.length ≤ fuel →
      StoredRows (layout.read.append.writer 1) d start rows out →
      out.workTapes (reset.output 1) = tapeOfList (encList encUnary prefixWord) →
      out.workTapePos (reset.output 1) = 0 →
      (verdict out = true ↔ (∀ i, checkTape i Tape.blank rows = true) ∧ prefixWord = [eBit true])) :
    (runRounds (timed.clock 3) body (clock d) fuel c).countP verdict =
      @ite ℕ (AcceptsBinaryTranscript d input fuel) (Classical.propDecidable _) 1 0 := by
  classical
  rw [countP_preparedRounds executes hscratch c d start fuel verdict reject compare
    fuel c d.q₀ saved [] [] 0 (Nat.zero_add _) (by simp) ready
    ⟨(congrArg Cfg.output ready.scanner).symm, fun _ _ _ _ => ⟨rfl, rfl⟩⟩ live doneBlank]
  have spec : AcceptedSuffix d (some d.q₀) c.inputPos [] [] fuel ↔
      AcceptsBinaryTranscript d input fuel := by
    constructor
    · rintro ⟨rows, out, hlen, hb, hc, hcheck, hprefix⟩
      simp only [List.nil_append] at hcheck hprefix
      have ho : out = [eBit true] := by
        cases out with
        | nil => simp at hprefix
        | cons _ rest => cases rest <;> simp_all
      exact ⟨rows, hlen, hb, by simpa [check, hcheck, ← head, ho] using hc⟩
    · rintro ⟨rows, hlen, hb, hc⟩
      unfold check at hc
      split at hc
      · exact ⟨rows, [eBit true], hlen, hb, head.symm ▸ hc, by simpa, by simp⟩
      · contradiction
  simp only [spec]

/-- The guarded native loop runs at most one round per remaining fuel cell.
Its clock is linear in that fuel, with a description-polynomial coefficient.
Each completed branch stores the rows accepted by the control check and the first two
output symbols for that run, including any prefix supplied at the start. -/
public theorem exists_repeatingTranscript :
    ∃ (g s f r a m o : ℕ), ∀ {K : ℕ} (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout) (reset : RoundRefreshTapes timed)
      (_hscratch : ∀ i, i ∈ reset.scratch ↔
        ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed),
      ∃ (State : Type) (_ : Finite State) (body : MultiTapeCTM K Bool State)
        (clock : Desc → ℕ) (bound : ℕ → ℕ), body.Nonblocking ∧ PolynomiallyBounded bound ∧
        (∀ d, clock d ≤ bound (descLen d)) ∧ reset.Executes body clock ∧
        ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
          (saved : List Bool) (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
          (prior : List ℕ) (consumed fuel : ℕ),
          reset.Ready d q saved start rows prior consumed fuel c → consumed < fuel →
          c.workTapeSymbols (timed.clock 4) = none →
          let flag := timed.clock 3
          let tm := startAtCheck flag body
          let cap := (fuel - consumed) * (clock d + 1) + 1
          HaltsWithin tm cap (c.withState (some tm.initial)) ∧
            runList tm cap (c.withState (some tm.initial)) =
              (runRounds flag body (clock d) (fuel - consumed) c).map
                (fun c' => c'.withState none) ∧
            ∀ out ∈ runList tm cap (c.withState (some tm.initial)),
              out.workTapeSymbols flag = none ∧
              reset.PreservesAux c (out.withState (none : Option Unit)) ∧
              (out.workTapeSymbols (timed.clock 4) ≠ none →
                ∃ (added : List (WorkTranscriptRow d.tapes)) (emitted : List ℕ),
                  added.length ≤ fuel - consumed ∧
                  checkControl d (input.map eBit) (some q) c.inputPos.val added = some emitted ∧
                  StoredRows (layout.read.append.writer 1) d start (rows ++ added)
                    (out.withState (none : Option Unit)) ∧
                  out.workTapes (reset.output 1) =
                    tapeOfList (encList encUnary ((prior ++ emitted).take 2)) ∧
                  out.workTapePos (reset.output 1) = 0) := by
  obtain ⟨g, s, f, r, a, m, o, hbody⟩ := exists_refreshingTimedTranscriptRound
  refine ⟨g, s, f, r, a, m, o, fun {K} layout timed reset hscratch => ?_⟩
  obtain ⟨Q, hQ, body, T, B, hnon, hB, hT, hbody⟩ := hbody layout timed reset
  refine ⟨Q, hQ, body, T, B, hnon, hB, hT, hbody, ?_⟩
  intro input c d q saved start rows prior consumed fuel hready haveFuel doneBlank flag tm cap
  let Control (p : Fin (input.length + 2)) (st : Option ℕ)
      (added : List (WorkTranscriptRow d.tapes)) (emitted : List ℕ) :=
    ∀ tail, checkControl d (input.map eBit) (some q) c.inputPos.val (added ++ tail) =
      (checkControl d (input.map eBit) st p.val tail).map (fun out => emitted ++ out)
  let Completed (p : Cfg K Bool Unit input) :=
    p.workTapeSymbols (timed.clock 4) ≠ none →
      ∃ (added : List (WorkTranscriptRow d.tapes)) (emitted : List ℕ),
        added.length ≤ fuel - consumed ∧
        checkControl d (input.map eBit) (some q) c.inputPos.val added = some emitted ∧
        StoredRows (layout.read.append.writer 1) d start (rows ++ added) p ∧
        p.workTapes (reset.output 1) = tapeOfList (encList encUnary ((prior ++ emitted).take 2)) ∧
        p.workTapePos (reset.output 1) = 0
  let I (remaining : ℕ) (p : Cfg K Bool Unit input) :=
    reset.PreservesAux c p ∧
      (p.workTapeSymbols flag = none ∧ Completed p ∨
        ∃ st obs added emitted done, consumed ≤ done ∧ done < fuel ∧ done + remaining = fuel ∧
          added.length ≤ done - consumed ∧ p.workTapeSymbols (timed.clock 4) = none ∧
          Control p.inputPos (some st) added emitted ∧
          reset.Ready d st obs start (rows ++ added) ((prior ++ emitted).take 2) done fuel p)
  have zero (p : Cfg K Bool Unit input) (h : I 0 p) : p.workTapeSymbols flag = none :=
    h.2.elim And.left fun ⟨_, _, _, _, _, _, _, _, _⟩ => by omega
  have step (n) (p : Cfg K Bool Unit input) (h : I (n + 1) p)
      (live : p.workTapeSymbols flag ≠ none) :
      body.HaltsWithin (T d) (p.withState (some body.initial)) ∧
        ∀ next ∈ body.runList (T d) (p.withState (some body.initial)),
          I n (next.withState none) := by
    rcases h with ⟨frame, stopped |
      ⟨st, obs, added, emitted, done, hcons, hdone, he, hadded, _, hcontrol, ready⟩⟩
    · exact (live stopped.1).elim
    obtain ⟨finish, hhalt, hperm, hframe, hbad, hgood⟩ := preparedRound hbody hscratch ready
    refine ⟨hhalt, fun next hn => ?_⟩
    obtain ⟨bits, hbits, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hn)
    rw [withState_none_eq (hframe bits hbits).1]
    refine ⟨preservesAux_trans frame (hframe bits hbits).2, ?_⟩
    by_cases htag : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hbits)).mp htag
      obtain ⟨hgo, hcompleted, hstored, hnext, houtput⟩ := hgood reads
      let response := responseForReads d st p.inputPos reads
      let row := rowFromResponse (fun i => (reads i).map eBit) response
      let nextState := response.elim none Act.state
      let nextEmitted := emitted ++ (response.elim none Act.output).toList
      have nextPrefix : (((prior ++ emitted).take 2) ++
          (response.elim none Act.output).toList).take 2 = (prior ++ nextEmitted).take 2 :=
        (List.take_two_append_take_two (prior ++ emitted) _).trans
          (congrArg (List.take 2) (List.append_assoc ..))
      have controlNext (r : WorkTranscriptRow d.tapes) (hr : row = some r) :
          Control (moveInputPos p.inputPos (response.elim 0 Act.inputTape))
            nextState (added ++ [r]) nextEmitted := fun tail => by
        rw [List.append_assoc, List.singleton_append, hcontrol,
          checkControl_cons_lookup d st p.inputPos reads r tail hr, Option.map_map]
        exact congrArg (Option.map · _) (funext fun out => (List.append_assoc ..).symm)
      cases hrow : row with
      | none => exact Or.inl ⟨by grind, fun hd => by grind⟩
      | some r =>
        cases hnext_st : nextState with
        | none =>
          refine Or.inl ⟨by grind, fun hd => ?_⟩
          have hcheck := controlNext r hrow []
          simp only [List.append_nil, hnext_st, checkControl, Option.isNone, ↓reduceIte,
            Option.map_some] at hcheck
          obtain ⟨hw, hh⟩ := houtput r hrow hnext_st
          exact ⟨added ++ [r], nextEmitted, by grind, hcheck,
            List.append_assoc rows added [r] ▸ hstored r hrow, nextPrefix ▸ hw, hh⟩
        | some q' =>
          by_cases enough : done + 1 < fuel
          · obtain ⟨next, hpos⟩ := hnext r q' hrow hnext_st enough
            exact Or.inr ⟨q', _, added ++ [r], nextEmitted, done + 1, by omega, enough, by omega,
              by grind, by grind, hpos ▸ hnext_st ▸ controlNext r hrow,
              List.append_assoc rows added [r] ▸ nextPrefix ▸ next⟩
          · exact Or.inl ⟨by grind, fun hd => by grind⟩
    · exact Or.inl ⟨(hbad bits hbits htag).1, fun hn => (hn (hbad bits hbits htag).2).elim⟩
  have hi : I (fuel - consumed) c :=
    ⟨⟨(congrArg Cfg.output hready.scanner).symm, fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
      Or.inr ⟨q, saved, [], [], consumed, le_rfl, haveFuel, by omega, by simp, doneBlank,
        by simp [Control], by simpa only [List.append_nil,
          List.take_of_length_le hready.advance.prefixLength] using hready⟩⟩
  obtain ⟨halt, exactRuns⟩ :=
    haltsWithin_runList_repeatUntilBlank flag body hnon (T d) I zero step _ c hi
  refine ⟨halt, exactRuns, fun out hout => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (exactRuns ▸ hout)
  obtain ⟨⟨_, frame, found⟩, blank⟩ :=
    runRounds_terminal flag body (T d) I zero (fun n p h hl => (step n p h hl).2) hi hp
  refine ⟨blank, frame, fun hd => ?_⟩
  rcases found with stopped | ⟨_, _, _, _, _, _, _, _, _, hblank, _⟩
  · obtain ⟨log, output, hlen, hprefix, hstored, hword, hpos⟩ := stopped.2 hd
    exact ⟨log, output, hlen, hprefix, { hstored with }, hword, hpos⟩
  · exact (hd hblank).elim

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
