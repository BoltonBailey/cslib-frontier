/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime.FrameCheck
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime.TapeReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.OutputSummary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Hardwire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.DescriptionLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Tactic.EncLen

/-!
# Transition-index transcript verification and universal-simulator equivalence

Defines the linear-time transcript verifier `validTranscript` for binary multi-tape Turing machines
encoded as `Universal.Desc` values, and proves its exact soundness and completeness with respect to
`Universal.simulate`.

Given a machine description `d`, raw binary input `raw`, step budget `T`, and a delimited list of
transition-table indices `τ`, `validTranscript` checks:

1. Every frame in `τ` has bit-length at most `|eDesc d| + 1` (`checkMaxFrameLen`).
2. The transcript has at most `T` steps.
3. Control states, canonical first-match table lookups (`d.table.find?`), binary symbol ranges,
   tape-count arity, output summary (`[eBit true]`), and halting match (`checkCtrl`).
4. The projected read-only input-tape operations replay cleanly on `raw` (`checkInTape`).
5. Every work tape `j < d.tapes` replays cleanly from blank (`checkAllWorkTapes`).

## Main definitions

* `Cslib.Complexity.LinearNTIME.CtrlState`, `Cslib.Complexity.LinearNTIME.checkCtrl`:
  streaming control/table/output checker.
* `Cslib.Complexity.LinearNTIME.checkInTape`, `Cslib.Complexity.LinearNTIME.checkWorkTapeAt`,
  `Cslib.Complexity.LinearNTIME.WorkLoopState`, `Cslib.Complexity.LinearNTIME.checkAllWorkTapes`:
  input-tape and per-work-tape transcript checks.
* `Cslib.Complexity.LinearNTIME.validTranscript`: combined linear-time transcript verifier.

## Main results

* `Cslib.Complexity.LinearNTIME.simulate_eq_accept_of_validTranscript`: soundness — any accepted
  transcript certifies `Universal.simulate d (raw.map eBit) T = ([eBit true], true)`.
* `Cslib.Complexity.LinearNTIME.exists_validTranscript_of_simulate`: completeness — any accepting
  run of `desc eS eBit tm` within `T` steps has a valid transcript `τ : List ℕ` of length `≤ T`
  with entries `< d.table.length`.

## Implementation notes

Soundness threads a structured invariant (`SimLoopInv`) relating `CtrlState`, the universal
simulator configuration `SCfg`, the binary work-tape view, and the remaining input/work replay
checks across each step of `τ`. Completeness packages the exact correspondence between `τ[t]` and
step `t` of `tm.runFrom (tm.initCfg raw)` in `IsRunTranscript`, then discharges `checkCtrl`,
`checkInTape`, and `checkAllWorkTapes` uniformly.
-/

public section

namespace Cslib.Complexity.LinearNTIME

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.Encodings

/-! ### Binary symbol conversions and transcript checker definitions -/

/-- Test whether a universal tape symbol lies in the binary alphabet `{none, some 0, some 1}`. -/
@[expose] def isBitSym : Option ℕ → Bool
  | none => true
  | some 0 => true
  | some 1 => true
  | some _ => false

/-- Project a universal tape symbol onto `Option Bool` (`none ↦ none`, `0 ↦ false`,
`> 0 ↦ true`). -/
@[expose] def optNatToBit : Option ℕ → Option Bool
  | none => none
  | some 0 => some false
  | some _ => some true

/-- Test whether a universal work-tape action writes only binary symbols (or does not write). -/
@[expose] def isBitTapeAct (a : Option (Option ℕ) × SignType) : Bool :=
  match a.1 with
  | none => true
  | some o => isBitSym o

/-- Project a universal optional write symbol onto `Option (Option Bool)`. -/
@[expose] def optOptNatToBit (w : Option (Option ℕ)) : Option (Option Bool) :=
  w.map optNatToBit

private lemma optNatToBit_map_eBit {o : Option ℕ} (h : isBitSym o = true) :
    (optNatToBit o).map eBit = o := by
  rcases o with _ | (_ | (_ | _)) <;> first | rfl | simp [isBitSym] at h

private lemma isBitSym_map_eBit (b : Option Bool) : isBitSym (b.map eBit) = true := by
  rcases b with _ | (_ | _) <;> rfl

private lemma optNatToBit_map_eBit_left (b : Option Bool) : optNatToBit (b.map eBit) = b := by
  rcases b with _ | (_ | _) <;> rfl

/-- Control/table/output state threaded through `ComputableInOWithOutput.streamFold_pair_final`. -/
structure CtrlState where
  /-- Encoded Turing-machine description. -/
  desc : Desc
  /-- Current control state (`none` once halted). -/
  state : Option ℕ
  /-- Compact summary of output bits emitted so far. -/
  track : OutputSummary
  /-- Running conjunction of per-step consistency checks. -/
  ok : Bool

/-- Check that `entry` equals the first transition-table entry matching `entry.1`. -/
@[expose] def ctrlMatchFirst (d : Desc) (entry : Key × Act) : Bool :=
  match d.table.find? (fun e => decide (e.1 = entry.1)) with
  | none => false
  | some e => decide (e.1 = entry.1 ∧ e.2.inputTape = entry.2.inputTape ∧
      e.2.workTapes = entry.2.workTapes ∧ e.2.output = entry.2.output ∧ e.2.state = entry.2.state)

/-- Local control, table-lookup, arity, and binary-symbol validity check for a single step. -/
@[expose] def ctrlOkStep (s : CtrlState) (entry : Key × Act) : Bool :=
  decide (s.state = some entry.1.state) &&
  ctrlMatchFirst s.desc entry &&
  decide (entry.1.work.length = s.desc.tapes) &&
  decide (entry.2.workTapes.length = s.desc.tapes) &&
  isBitSym entry.1.input &&
  entry.1.work.all isBitSym &&
  entry.2.workTapes.all isBitTapeAct &&
  isBitSym entry.2.output

/-- Advance `CtrlState` by one transcript frame `p.2` indexing `p.1.desc.table`. -/
@[expose] def ctrlStep (p : CtrlState × List Bool) : CtrlState :=
  let s := p.1
  let d := s.desc
  let idx := ofBits p.2
  if !s.ok then s
  else if !(idx < d.table.length) then { s with ok := false }
  else
    let entry := d.table.getD idx default
    if ctrlOkStep s entry then
      { s with state := entry.2.state, track := s.track.append (optNatToBit entry.2.output) }
    else
      { s with ok := false }

/-- Fold `ctrlStep` over `τ` and verify acceptance (all steps ok, halted, output `[true]`). -/
@[expose] def checkCtrl (d : Desc) (τ : List (List Bool)) : Bool :=
  let fin := τ.foldl (fun s f => ctrlStep (s, f)) ⟨d, some d.q₀, .empty, true⟩
  fin.ok && fin.state.isNone && decide (fin.track = .accept)

/-- Extract the input-tape operation indexed by frame `f` in `d.table`. -/
@[expose] def inOpOfFrame (d : Desc) (f : List Bool) : InOp :=
  let entry := d.table.getD (ofBits f) default
  ⟨optNatToBit entry.1.input, entry.2.inputTape⟩

/-- Extract work-tape `j`'s operation indexed by frame `f` in `d.table`. -/
@[expose] def workOpOfFrame (d : Desc) (j : ℕ) (f : List Bool) : WorkOp :=
  let entry := d.table.getD (ofBits f) default
  let ta := entry.2.workTapes.getD j (none, 0)
  ⟨optNatToBit (entry.1.work.getD j none), optOptNatToBit ta.1, ta.2⟩

/-- Verify input-tape consistency of transcript `τ` on raw input `raw`. -/
@[expose] def checkInTape (d : Desc) (raw : List Bool) (τ : List (List Bool)) : Bool :=
  simInTape raw (τ.map (inOpOfFrame d)) 1

/-- Verify work-tape `j` consistency of transcript `τ` starting from an all-blank tape. -/
@[expose] def checkWorkTapeAt (d : Desc) (j : ℕ) (τ : List (List Bool)) : Bool :=
  simWorkTape (τ.map (workOpOfFrame d j)) (fun _ => none) 0

/-- Loop state `(desc, trace, tapeIdx, ok)` for sweeping all work tapes in `checkAllWorkTapes`. -/
structure WorkLoopState where
  /-- Encoded Turing-machine description. -/
  desc : Desc
  /-- Decoded list of transcript step frames. -/
  trace : List (List Bool)
  /-- Next work-tape index to check. -/
  tapeIdx : ℕ
  /-- Running conjunction of work-tape verification checks so far. -/
  ok : Bool

instance : Inhabited WorkLoopState := ⟨⟨default, [], 0, false⟩⟩

/-- One iteration of the work-tape sweep, checking tape `s.tapeIdx` and incrementing it. -/
@[expose] def workLoopStep (s : WorkLoopState) : WorkLoopState :=
  ⟨s.desc, s.trace, s.tapeIdx + 1, if s.ok then checkWorkTapeAt s.desc s.tapeIdx s.trace else false⟩

/-- Verify all `d.tapes` work tapes sequentially by iterating `workLoopStep`. -/
@[expose] def checkAllWorkTapes (d : Desc) (τ : List (List Bool)) : Bool :=
  (workLoopStep^[d.tapes] ⟨d, τ, 0, true⟩).ok

/-- Closed form for `m` iterations of `workLoopStep` from tape index `0`. -/
lemma workLoopStep_iterate (d : Desc) (τ : List (List Bool)) (m : ℕ) :
    workLoopStep^[m] ⟨d, τ, 0, true⟩ =
      ⟨d, τ, m, (List.range m).all fun j => checkWorkTapeAt d j τ⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, workLoopStep, List.range_succ]
    cases h : (List.range m).all fun j => checkWorkTapeAt d j τ <;> simp [h]

private lemma checkAllWorkTapes_eq_true_iff (d : Desc) (τ : List (List Bool)) :
    checkAllWorkTapes d τ = true ↔ ∀ j < d.tapes, checkWorkTapeAt d j τ = true := by
  rw [checkAllWorkTapes, workLoopStep_iterate]
  simp only [List.all_eq_true, List.mem_range]

/-- Full linear-time transcript verifier: checks frame-length cap, transcript length `≤ T`,
control/table/output consistency, input-tape replay, and all `d.tapes` work-tape replays. -/
@[expose] def validTranscript (d : Desc) (raw : List Bool) (T : ℕ) (rawτ : List Bool) : Bool :=
  let τ := frames rawτ
  if !checkMaxFrameLen ((eDesc d).length + 1) (encList encBits τ) then false
  else if !(τ.length ≤ T) then false
  else if !checkCtrl d τ then false
  else if !checkInTape d raw τ then false
  else checkAllWorkTapes d τ

/-! ### Soundness: `validTranscript` implies `Universal.simulate` accepts -/

private lemma ctrlStep_foldl_ok_false (zs : List (List Bool)) (s : CtrlState) (hs : s.ok = false) :
    (zs.foldl (fun s f => ctrlStep (s, f)) s).ok = false := by
  induction zs generalizing s with
  | nil => exact hs
  | cons g zs ih => exact ih _ (by simp [ctrlStep, hs])

/-- Properties guaranteed whenever `ctrlStep (st, f)` preserves `ok = true`. -/
private structure CtrlStepOk (d : Desc) (st : CtrlState) (f : List Bool) : Prop where
  idx_lt : ofBits f < d.table.length
  state_eq : st.state = some (d.table.getD (ofBits f) default).1.state
  find_eq : d.table.find? (fun e => decide (e.1 = (d.table.getD (ofBits f) default).1)) =
    some (d.table.getD (ofBits f) default)
  keyWork_len : (d.table.getD (ofBits f) default).1.work.length = d.tapes
  actWork_len : (d.table.getD (ofBits f) default).2.workTapes.length = d.tapes
  input_bit : isBitSym (d.table.getD (ofBits f) default).1.input = true
  keyWork_bit : ∀ s ∈ (d.table.getD (ofBits f) default).1.work, isBitSym s = true
  actWork_bit : ∀ a ∈ (d.table.getD (ofBits f) default).2.workTapes, isBitTapeAct a = true
  output_bit : isBitSym (d.table.getD (ofBits f) default).2.output = true
  step_eq : ctrlStep (st, f) =
    { st with
      state := (d.table.getD (ofBits f) default).2.state
      track := st.track.append (optNatToBit (d.table.getD (ofBits f) default).2.output) }

private lemma ctrlStep_ok_spec {st : CtrlState} {f : List Bool} {d : Desc}
    (hdesc : st.desc = d) (hok : st.ok = true) (hok1 : (ctrlStep (st, f)).ok = true) :
    CtrlStepOk d st f := by
  simp only [ctrlStep, hdesc, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
  split_ifs at hok1 with hidx hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨hs_eq, hmf⟩, hkw⟩, haw⟩, hki⟩, hkwb⟩, hawb⟩, hao⟩ := by
    simpa only [ctrlOkStep, hdesc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      using hcond
  refine ⟨by simpa using hidx, hs_eq, ?_, hkw, haw, hki, hkwb, hawb, hao,
    by simp only [ctrlStep, hdesc, hok, hidx, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]⟩
  cases hf : d.table.find? (fun e => decide (e.1 = (d.table.getD (ofBits f) default).1)) with
  | none => simp only [ctrlMatchFirst, hf, Bool.false_eq_true] at hmf
  | some e =>
    rcases e with ⟨_, ⟨_, _, _, _⟩⟩
    cases h : (d.table.getD (ofBits f) default).2
    simp only [ctrlMatchFirst, hf, h, decide_eq_true_eq] at hmf
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hmf
    exact congrArg some (Prod.ext rfl h.symm)

/-- Update the binary view of all `d.tapes` work tapes after applying action `act` to `sc`. -/
private def nextWorkTapes {d : Desc} (sc : SCfg) (act : Act)
    (workTapes : Fin d.tapes → ℤ → Option Bool) : Fin d.tapes → ℤ → Option Bool :=
  fun i => applyWorkWrite (workTapes i) (sc.workTapes.getD i.val .blank).head
    (optOptNatToBit (act.workTapes.getD i.val (none, 0)).1)

private lemma simulate_step_workTapes {d : Desc} {raw : List Bool} {sc : SCfg} {act : Act}
    {workTapes : Fin d.tapes → ℤ → Option Bool}
    (hwt_len : sc.workTapes.length = d.tapes) (haw_len : act.workTapes.length = d.tapes)
    (haw_bit : ∀ a ∈ act.workTapes, isBitTapeAct a = true)
    (hcells : ∀ (j : Fin d.tapes) (z : ℤ),
      (sc.workTapes.getD j.val .blank).cellAt z = (workTapes j z).map eBit) (j : Fin d.tapes) :
    (∀ z : ℤ, ((act.apply (raw.map eBit) sc).workTapes.getD j.val .blank).cellAt z =
      (nextWorkTapes sc act workTapes j z).map eBit) ∧
    ((act.apply (raw.map eBit) sc).workTapes.getD j.val .blank).head =
      (sc.workTapes.getD j.val .blank).head + ((act.workTapes.getD j.val (none, 0)).2 : ℤ) := by
  have happly : (act.apply (raw.map eBit) sc).workTapes.getD j.val .blank =
      (sc.workTapes.getD j.val .blank).apply (act.workTapes.getD j.val (none, 0)) :=
    getD_applyTapes sc.workTapes act.workTapes (by omega)
  refine ⟨fun z => ?_, by
    simp only [happly, Tape.apply, Tape.head_move]
    cases (act.workTapes.getD j.val (none, 0)).1 <;> simp [Tape.write]⟩
  have hab : isBitTapeAct (act.workTapes.getD j.val (none, 0)) = true := by
    rw [← List.getElem_eq_getD (h := haw_len.symm ▸ j.isLt) (none, 0)]
    exact haw_bit _ (List.getElem_mem _)
  simp only [happly, Tape.apply, Tape.cellAt_move, nextWorkTapes]
  cases hw : (act.workTapes.getD j.val (none, 0)).1 with
  | none => simpa [optOptNatToBit, applyWorkWrite] using hcells j z
  | some sym =>
    simp only [isBitTapeAct, hw] at hab
    by_cases hz : z = (sc.workTapes.getD j.val .blank).head <;>
      simp only [hz, Option.elim_some, optOptNatToBit, Option.map_some, applyWorkWrite,
        Tape.cellAt_write, Function.update_apply, ↓reduceIte, optNatToBit_map_eBit hab, hcells j z]

/-- Soundness induction invariant coupling `CtrlState`, `SCfg`, binary work tapes, and remaining
input/work replay checks. -/
private structure SimLoopInv (d : Desc) (raw : List Bool) (ys : List (List Bool))
    (st : CtrlState) (sc : SCfg) (out : List Bool)
    (workTapes : Fin d.tapes → ℤ → Option Bool) : Prop where
  desc_eq : st.desc = d
  ok_eq : st.ok = true
  state_eq : sc.state = st.state
  out_eq : OutputSummary.ofList out = st.track
  workTapes_len : sc.workTapes.length = d.tapes
  cells_eq : ∀ (j : Fin d.tapes) (z : ℤ),
    (sc.workTapes.getD j.val .blank).cellAt z = (workTapes j z).map eBit
  in_ok : simInTape raw (ys.map (inOpOfFrame d)) sc.inputPos = true
  work_ok : ∀ j : Fin d.tapes, simWorkTape (ys.map (workOpOfFrame d j.val))
    (workTapes j) (sc.workTapes.getD j.val .blank).head = true

private lemma simulate_step_of_validTranscript_step {d : Desc} {raw f : List Bool}
    {ys : List (List Bool)} {st : CtrlState} {sc : SCfg} {out : List Bool}
    {workTapes : Fin d.tapes → ℤ → Option Bool}
    (hinv : SimLoopInv d raw (f :: ys) st sc out workTapes)
    (hok1 : (ctrlStep (st, f)).ok = true) :
    stepOut d (raw.map eBit) (sc, out.map eBit) =
      ((d.table.getD (ofBits f) default).2.apply (raw.map eBit) sc,
        (out ++ (optNatToBit (d.table.getD (ofBits f) default).2.output).toList).map eBit) ∧
    SimLoopInv d raw ys (ctrlStep (st, f))
      ((d.table.getD (ofBits f) default).2.apply (raw.map eBit) sc)
      (out ++ (optNatToBit (d.table.getD (ofBits f) default).2.output).toList)
      (nextWorkTapes sc (d.table.getD (ofBits f) default).2 workTapes) := by
  set entry := d.table.getD (ofBits f) default
  set act := entry.2
  set sc' := act.apply (raw.map eBit) sc
  have hcs := ctrlStep_ok_spec hinv.desc_eq hinv.ok_eq hok1
  have ⟨hin_match, hin_s⟩ :
      (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?) = optNatToBit entry.1.input ∧
      simInTape raw (ys.map (inOpOfFrame d)) (nextInPos raw sc.inputPos act.inputTape) = true := by
    by_cases hm : (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?) =
        optNatToBit (d.table.getD (ofBits f) default).1.input
    · exact ⟨hm, by simpa only [List.map_cons, simInTape, inOpOfFrame, hm, ↓reduceIte] using
        hinv.in_ok⟩
    · exact absurd hinv.in_ok (by simp only [List.map_cons, simInTape, inOpOfFrame, hm, ↓reduceIte,
        Bool.false_eq_true, not_false_eq_true])
  have hin_sym_eq : inputSymbol (raw.map eBit) sc.inputPos = entry.1.input := by
    rw [show inputSymbol (raw.map eBit) sc.inputPos =
        (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?).map eBit by
      cases sc.inputPos <;> simp [inputSymbol], hin_match, optNatToBit_map_eBit hcs.input_bit]
  have hwork_step (j : Fin d.tapes) := by
    have hwj := hinv.work_ok j
    simp only [List.map_cons, simWorkTape, workOpOfFrame] at hwj
    split_ifs at hwj with hm
    exact And.intro hm hwj
  have hreads_eq : sc.workTapes.map Tape.read = entry.1.work :=
    List.ext_getElem (by simp only [List.length_map, hinv.workTapes_len, entry, hcs.keyWork_len])
      fun j h₁ h₂ => by
        have hj : j < d.tapes := hinv.workTapes_len ▸ (List.length_map (f := Tape.read) ▸ h₁)
        simp only [List.getElem_map,
          List.getElem_eq_getD (l := sc.workTapes) (h := hinv.workTapes_len ▸ hj) Tape.blank,
          Tape.read_eq, hinv.cells_eq ⟨j, hj⟩, (hwork_step ⟨j, hj⟩).1, entry,
          ← List.getElem_eq_getD (l := (d.table.getD (ofBits f) default).1.work) (h := h₂) none,
          optNatToBit_map_eBit (hcs.keyWork_bit _ (List.getElem_mem h₂))]
  have hpos_next : sc'.inputPos = nextInPos raw sc.inputPos act.inputTape := by
    simp only [sc', Act.apply, moveInput, nextInPos]
    cases act.inputTape <;> try rfl
    rw [hin_sym_eq, ← optNatToBit_map_eBit hcs.input_bit, Option.isSome_map, hin_match]
  have hwt (j : Fin d.tapes) :=
    simulate_step_workTapes (raw := raw) hinv.workTapes_len hcs.actWork_len hcs.actWork_bit
      hinv.cells_eq j
  refine ⟨by
      simp only [stepOut, Universal.step, hinv.state_eq, hcs.state_eq, SCfg.key, hin_sym_eq,
        hreads_eq, entry, hcs.find_eq, sc', act, List.map_append]
      congr 2
      rw [← (optNatToBit_map_eBit hcs.output_bit : (optNatToBit act.output).map eBit = act.output)]
      rcases optNatToBit act.output with _ | (_ | _) <;> rfl,
    ⟨hcs.step_eq ▸ hinv.desc_eq, hok1, hcs.step_eq ▸ rfl,
      hcs.step_eq ▸ hinv.out_eq ▸ OutputSummary.ofList_append out _,
      by simp [sc', Act.apply, length_applyTapes_eq, hinv.workTapes_len],
      fun j => (hwt j).1, hpos_next ▸ hin_s, fun j => (hwt j).2 ▸ (hwork_step j).2⟩⟩

/-- Soundness of `validTranscript`: any accepted transcript certifies that `Universal.simulate`
reaches `([eBit true], true)` within `T` steps. -/
lemma simulate_eq_accept_of_validTranscript {d : Desc} {raw rawτ : List Bool} {T : ℕ}
    (hv : validTranscript d raw T rawτ = true) :
    simulate d (raw.map eBit) T = ([eBit true], true) := by
  set τ := frames rawτ
  simp only [validTranscript] at hv
  split_ifs at hv with h1 h2 h3 h4
  obtain ⟨⟨hok_fin, hnone_fin⟩, hacc_fin⟩ :
      ((τ.foldl (fun s f => ctrlStep (s, f)) ⟨d, some d.q₀, .empty, true⟩).ok = true ∧
        (τ.foldl (fun s f => ctrlStep (s, f)) ⟨d, some d.q₀, .empty, true⟩).state.isNone = true) ∧
      (τ.foldl (fun s f => ctrlStep (s, f)) ⟨d, some d.q₀, .empty, true⟩).track = .accept := by
    simpa [checkCtrl, τ] using h3
  have hloop : ∀ ys st sc out wt, SimLoopInv d raw ys st sc out wt →
      (ys.foldl (fun s f => ctrlStep (s, f)) st).ok = true →
      ((stepOut d (raw.map eBit))^[ys.length] (sc, out.map eBit)).1.state =
        (ys.foldl (fun s f => ctrlStep (s, f)) st).state ∧
      ∃ out' : List Bool,
        ((stepOut d (raw.map eBit))^[ys.length] (sc, out.map eBit)).2 = out'.map eBit ∧
        OutputSummary.ofList out' = (ys.foldl (fun s f => ctrlStep (s, f)) st).track := by
    intro ys
    induction ys with
    | nil => exact fun _ _ out _ hinv _ => ⟨hinv.state_eq, out, rfl, hinv.out_eq⟩
    | cons f ys ih =>
      intro st sc out wt hinv hfold
      obtain ⟨hso, hinv'⟩ := simulate_step_of_validTranscript_step hinv (by_contra fun hc => by
        simp [ctrlStep_foldl_ok_false ys _ (Bool.eq_false_iff.mpr hc)] at hfold)
      simpa only [List.length_cons, Function.iterate_succ_apply, List.foldl_cons, hso] using
        ih _ _ _ _ hinv' hfold
  have hinit_getD (j : Fin d.tapes) : (init d).workTapes.getD j.val .blank = ⟨0, [], []⟩ := by
    rw [init, ← List.getElem_eq_getD (h := by simp [j.isLt]) Tape.blank, List.getElem_replicate]
  obtain ⟨hstate_m, out', hout'_eq, htr_eq⟩ :=
    hloop τ ⟨d, some d.q₀, .empty, true⟩ (init d) [] (fun _ _ => none)
      ⟨rfl, rfl, rfl, rfl, by simp [init],
        fun j z => by
          simp only [hinit_getD j, Tape.cellAt, List.getD_nil, ite_self, Option.map_none],
        by simpa [τ, checkInTape, init] using h4,
        fun j => by
          simpa only [hinit_getD j, checkWorkTapeAt] using
            (checkAllWorkTapes_eq_true_iff d τ).mp hv j.val j.isLt⟩
      hok_fin
  have hst_none : ((stepOut d (raw.map eBit))^[τ.length] (init d, [])).1.state = none :=
    hstate_m.trans (Option.isNone_iff_eq_none.mp hnone_fin)
  simp only [List.map_nil] at hout'_eq
  rw [simulate, Redirect.iterate_stepOut_of_state_eq_none hst_none (by simpa [τ] using h2)]
  simp [hout'_eq, OutputSummary.ofList_eq_accept_iff.mp (htr_eq.trans hacc_fin), hst_none]

/-! ### Completeness: accepting `Universal.simulate` runs yield valid transcripts -/

section Completeness

variable {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State)

/-- Structural invariants satisfied by every transition-table entry of `desc eS eBit tm`. -/
private structure DescTableEntryOk (d : Desc) (e : Key × Act) : Prop where
  keyWork_len : e.1.work.length = d.tapes
  actWork_len : e.2.workTapes.length = d.tapes
  input_bit : isBitSym e.1.input = true
  keyWork_bit : ∀ s ∈ e.1.work, isBitSym s = true
  actWork_bit : ∀ a ∈ e.2.workTapes, isBitTapeAct a = true
  output_bit : isBitSym e.2.output = true
  find_eq : d.table.find? (fun x => decide (x.1 = e.1)) = some e

private lemma desc_table_props {e : Key × Act} (he : e ∈ (desc eS eBit tm).table) :
    DescTableEntryOk (desc eS eBit tm) e := by
  obtain ⟨⟨q, inp, wrk⟩, _, rfl⟩ := List.mem_map.mp he
  refine ⟨by simp [desc, key], by simp [desc, Act.ofAction], isBitSym_map_eBit inp,
    fun _ hs => (List.mem_ofFn.mp hs).elim fun _ h => h ▸ isBitSym_map_eBit _,
    fun _ ha => ?_, isBitSym_map_eBit _, find?_desc eS eBit tm q inp wrk⟩
  simp only [Act.ofAction, Action.map, List.mem_ofFn] at ha
  obtain ⟨j, rfl⟩ := ha
  cases ((tm.tr q inp wrk).workTapes j).1 with
  | none => rfl
  | some o => exact isBitSym_map_eBit o

/-- `τ` is a length-`m` transcript whose `t`-th frame indexes the exact transition executed by `tm`
at step `t` on input `raw`. -/
private structure IsRunTranscript (raw : List Bool) (m : ℕ) (τ : List (List Bool)) : Prop where
  length_eq : τ.length = m
  entry_at : ∀ (t : ℕ) (ht : t < m),
    ∃ q : State, (tm.runFrom (tm.initCfg raw) t).state = some q ∧
      (desc eS eBit tm).table.getD (ofBits (τ[t]'(by omega))) default =
        (key (eS q) ((tm.runFrom (tm.initCfg raw) t).inputSymbol.map eBit)
          (Option.map eBit ∘ (tm.runFrom (tm.initCfg raw) t).workTapeSymbols),
         Act.ofAction ((tm.tr q (tm.runFrom (tm.initCfg raw) t).inputSymbol
          (tm.runFrom (tm.initCfg raw) t).workTapeSymbols).map eS eBit)) ∧
      ofBits (τ[t]'(by omega)) < (desc eS eBit tm).table.length

private lemma ctrlStep_prefix_of_runFrom {raw : List Bool} {m : ℕ} {τ : List (List Bool)}
    (hτ : IsRunTranscript eS tm raw m τ) :
    ∀ t ≤ m,
      (τ.take t).foldl (fun s f => ctrlStep (s, f))
          ⟨desc eS eBit tm, some (desc eS eBit tm).q₀, .empty, true⟩ =
        ⟨desc eS eBit tm, (tm.runFrom (tm.initCfg raw) t).state.map eS,
          OutputSummary.ofList (tm.runFrom (tm.initCfg raw) t).output, true⟩
  | 0, _ => rfl
  | t + 1, htm => by
    have hlt_len : t < τ.length := hτ.length_eq.symm ▸ htm
    rw [List.take_succ_eq_append_getElem hlt_len, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ctrlStep_prefix_of_runFrom hτ t (Nat.le_of_succ_le htm)]
    obtain ⟨q, hq, hent, hidx_lt⟩ := hτ.entry_at t htm
    have hprops : DescTableEntryOk (desc eS eBit tm)
        ((desc eS eBit tm).table.getD (ofBits (τ[t]'hlt_len)) default) :=
      (List.getElem_eq_getD (h := hidx_lt) default) ▸
        desc_table_props eS tm (List.getElem_mem hidx_lt)
    have hcond : ctrlOkStep ⟨desc eS eBit tm, (tm.runFrom (tm.initCfg raw) t).state.map eS,
        OutputSummary.ofList (tm.runFrom (tm.initCfg raw) t).output, true⟩
        ((desc eS eBit tm).table.getD (ofBits (τ[t]'hlt_len)) default) = true := by
      simp only [ctrlOkStep, ctrlMatchFirst, show (tm.runFrom (tm.initCfg raw) t).state.map eS =
          some ((desc eS eBit tm).table.getD (ofBits (τ[t]'hlt_len)) default).1.state by
          simp only [hq, hent, Option.map_some, key],
        hprops.find_eq, hprops.keyWork_len, hprops.actWork_len, hprops.input_bit,
        List.all_eq_true.mpr hprops.keyWork_bit, List.all_eq_true.mpr hprops.actWork_bit,
        hprops.output_bit, Bool.and_true, decide_true, and_self]
    simp only [ctrlStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx_lt, decide_true, hcond]
    simp only [runFrom_succ, step_of_state hq, hent, Act.ofAction, Action.map, Action.apply,
      optNatToBit_map_eBit_left, OutputSummary.ofList_append]

private lemma simInTape_of_runFrom {raw : List Bool} {m : ℕ} {τ : List (List Bool)}
    (hτ : IsRunTranscript eS tm raw m τ) :
    ∀ r ≤ m, simInTape raw ((τ.drop (m - r)).map (inOpOfFrame (desc eS eBit tm)))
      (tm.runFrom (tm.initCfg raw) (m - r)).inputPos.val = true
  | 0, _ => by simp [List.drop_of_length_le hτ.length_eq.le, simInTape]
  | r + 1, hr => by
    have ht_lt : m - (r + 1) < τ.length := hτ.length_eq.symm ▸ by omega
    have hstep_idx : m - (r + 1) + 1 = m - r := by omega
    obtain ⟨q, hq, hent, _⟩ := hτ.entry_at (m - (r + 1)) (by omega)
    rw [List.drop_eq_getElem_cons ht_lt, hstep_idx, List.map_cons, simInTape, inOpOfFrame, hent]
    have hsym := (Cfg.inputSymbol_eq_inputAt (tm.runFrom (tm.initCfg raw) (m - (r + 1)))).symm
    dsimp only [inputAt] at hsym
    simp only [hsym, key, Act.ofAction, Action.map, optNatToBit_map_eBit_left, ↓reduceIte]
    convert simInTape_of_runFrom hτ r (by omega) using 2
    rw [← hstep_idx, runFrom_succ, step_of_state hq, Action.apply_inputPos,
      val_moveInputPos_eq_moveInputPosNat]
    have := (tm.runFrom (tm.initCfg raw) (m - (r + 1))).inputPos.isLt
    cases (tm.tr q _ _).inputTape with
    | zero => simp only [nextInPos, moveInputPosNat, show (SignType.zero : ℤ) = 0 from rfl]; omega
    | neg => simp only [nextInPos, moveInputPosNat, show (SignType.neg : ℤ) = -1 from rfl]; omega
    | pos =>
      simp only [nextInPos, moveInputPosNat, show (SignType.pos : ℤ) = 1 from rfl]
      by_cases h0 : (tm.runFrom (tm.initCfg raw) (m - (r + 1))).inputPos.val = 0
      · simp only [h0, true_or, ↓reduceIte]; omega
      · simp only [h0, false_or, ↓reduceIte, Option.isSome_iff_ne_none, ne_eq,
          List.getElem?_eq_none_iff]
        split_ifs <;> omega

private lemma simWorkTape_of_runFrom {raw : List Bool} {m : ℕ} {τ : List (List Bool)}
    (hτ : IsRunTranscript eS tm raw m τ) (jFin : Fin k) :
    ∀ r ≤ m, simWorkTape ((τ.drop (m - r)).map (workOpOfFrame (desc eS eBit tm) jFin.val))
      ((tm.runFrom (tm.initCfg raw) (m - r)).workTapes jFin)
      ((tm.runFrom (tm.initCfg raw) (m - r)).workTapePos jFin) = true
  | 0, _ => by simp [List.drop_of_length_le hτ.length_eq.le, simWorkTape]
  | r + 1, hr => by
    have ht_lt : m - (r + 1) < τ.length := hτ.length_eq.symm ▸ by omega
    have hstep_idx : m - (r + 1) + 1 = m - r := by omega
    obtain ⟨q, hq, hent, _⟩ := hτ.entry_at (m - (r + 1)) (by omega)
    rw [List.drop_eq_getElem_cons ht_lt, List.map_cons, simWorkTape, workOpOfFrame, hent]
    simp only [key, Act.ofAction, Action.map, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      jFin.isLt, ↓reduceDIte, Option.getD_some, Function.comp_apply, optNatToBit_map_eBit_left,
      Cfg.workTapeSymbols, Fin.eta, ↓reduceIte]
    have hrec := simWorkTape_of_runFrom hτ jFin r (by omega)
    rw [← hstep_idx, runFrom_succ, step_of_state hq, Action.apply_workTapes,
      Action.apply_workTapePos] at hrec
    cases hw : ((tm.tr q _ _).workTapes jFin).1 <;>
      simpa only [hw, optOptNatToBit, Option.map_none, Option.map_some,
        optNatToBit_map_eBit_left, applyWorkWrite] using hrec

private lemma exists_desc_step_idx {raw : List Bool} {t : ℕ}
    (hst_some : ((stepOut (desc eS eBit tm) (raw.map eBit))^[t]
      (init (desc eS eBit tm), [])).1.state.isSome = true) :
    ∃ idx : ℕ, ∃ hlt : idx < (desc eS eBit tm).table.length,
      ∃ q : State, (tm.runFrom (tm.initCfg raw) t).state = some q ∧
        (desc eS eBit tm).table[idx]'hlt =
          (key (eS q) ((tm.runFrom (tm.initCfg raw) t).inputSymbol.map eBit)
            (Option.map eBit ∘ (tm.runFrom (tm.initCfg raw) t).workTapeSymbols),
           Act.ofAction ((tm.tr q (tm.runFrom (tm.initCfg raw) t).inputSymbol
            (tm.runFrom (tm.initCfg raw) t).workTapeSymbols).map eS eBit)) := by
  have hst_eq := congrArg Cfg.state (toCfg_iterate eS eBit tm raw t).1
  simp only [Cfg.map_state, SCfg.toCfg] at hst_eq
  rw [← hst_eq, Option.isSome_map] at hst_some
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hst_some
  obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp <| List.mem_map.mpr
    ⟨(q, (tm.runFrom (tm.initCfg raw) t).inputSymbol,
      (tm.runFrom (tm.initCfg raw) t).workTapeSymbols),
      Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  exact ⟨idx, hlt, q, hq, heq⟩

private lemma checkMaxFrameLen_encList_nat (d : Desc) {τ : List ℕ}
    (hτ_lt : ∀ idx ∈ τ, idx < d.table.length) :
    checkMaxFrameLen ((eDesc d).length + 1) (encList encBits (τ.map encNat)) = true := by
  rw [checkMaxFrameLen_encList_iff]
  rintro _ h
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h
  have h1 := length_le_length_encList (encProd eKey eAct) d.table
  have htbl : d.table.length ≤ (eDesc d).length := by enc_len [eDesc_apply]
  simpa only [encBits_apply, encNat_apply, Nat.size_eq_bits_len] using
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (hτ_lt idx hidx).le).trans
      (htbl.trans (Nat.le_succ _))

/-- Completeness of `validTranscript` for `d = desc eS eBit tm`: whenever
`simulate d (raw.map eBit) T = ([eBit true], true)`, there exists a short transcript `τ : List ℕ`
(`τ.length ≤ T`, every entry `< d.table.length`) accepted by
`validTranscript d raw T (encList encNat τ)`. -/
lemma exists_validTranscript_of_simulate {raw : List Bool} {T : ℕ}
    (hsim : simulate (desc eS eBit tm) (raw.map eBit) T = ([eBit true], true)) :
    ∃ τ : List ℕ, τ.length ≤ T ∧ (∀ idx ∈ τ, idx < (desc eS eBit tm).table.length) ∧
      validTranscript (desc eS eBit tm) raw T (encList encNat τ) = true := by
  classical
  have hex_halt : ∃ m, ((stepOut (desc eS eBit tm) (raw.map eBit))^[m]
      (init (desc eS eBit tm), [])).1.state = none :=
    ⟨T, Option.isNone_iff_eq_none.mp (congrArg Prod.snd hsim)⟩
  let m := Nat.find hex_halt
  have hm_le : m ≤ T :=
    Nat.find_min' hex_halt (Option.isNone_iff_eq_none.mp (congrArg Prod.snd hsim))
  have hm_halt : ((stepOut (desc eS eBit tm) (raw.map eBit))^[m]
      (init (desc eS eBit tm), [])).1.state = none := Nat.find_spec hex_halt
  have hout_m : ((stepOut (desc eS eBit tm) (raw.map eBit))^[m]
      (init (desc eS eBit tm), [])).2 = [eBit true] := by
    rw [simulate, Redirect.iterate_stepOut_of_state_eq_none hm_halt hm_le] at hsim
    exact congrArg Prod.fst hsim
  have hstep_idx (t : ℕ) (ht : t < m) :=
    exists_desc_step_idx eS tm (raw := raw)
      (Option.isSome_iff_ne_none.mpr (Nat.find_min hex_halt ht))
  let τ : List ℕ := List.ofFn fun i : Fin m => (hstep_idx i.val i.isLt).choose
  have hτ_lt : ∀ idx ∈ τ, idx < (desc eS eBit tm).table.length := fun _ hidx =>
    (List.mem_ofFn.mp hidx).elim fun i hi => hi ▸ (hstep_idx i.val i.isLt).choose_spec.choose
  have hrunτ : IsRunTranscript eS tm raw m (τ.map encNat) := ⟨by simp [τ], fun t ht => by
    obtain ⟨hlt, q, hq, heq⟩ := (hstep_idx t ht).choose_spec
    have hbit : ofBits ((τ.map encNat)[t]'(by simp [τ, ht])) = (hstep_idx t ht).choose := by
      simp only [List.getElem_map, τ, List.getElem_ofFn]
      exact Decoder.nat.decode_enc _
    exact ⟨q, hq, by rw [hbit, ← List.getElem_eq_getD (h := hlt) default, heq], hbit.symm ▸ hlt⟩⟩
  have hcfg_m := (toCfg_iterate eS eBit tm raw m).1
  have hst_m : (tm.runFrom (tm.initCfg raw) m).state = none :=
    Option.map_eq_none_iff.mp
      (by simpa only [Cfg.map_state, SCfg.toCfg, hm_halt] using congrArg Cfg.state hcfg_m)
  have hout_tm : (tm.runFrom (tm.initCfg raw) m).output = [true] :=
    List.map_injective_iff.mpr eBit.injective
      (by simpa [SCfg.toCfg, hout_m] using congrArg Cfg.output hcfg_m)
  have hfin := ctrlStep_prefix_of_runFrom eS tm hrunτ m le_rfl
  rw [← hrunτ.length_eq, List.take_length] at hfin
  refine ⟨τ, by simpa [τ] using hm_le, hτ_lt, ?_⟩
  simp only [validTranscript, frames_encList, checkMaxFrameLen_encList_nat _ hτ_lt, hrunτ.length_eq,
    hm_le, checkCtrl, hfin, hst_m, hout_tm, OutputSummary.ofList, checkInTape,
    show simInTape raw ((τ.map encNat).map (inOpOfFrame (desc eS eBit tm))) 1 = true by
      simpa [runFrom, MultiTapeNTM.initCfg, Cfg.init] using
        simInTape_of_runFrom eS tm hrunτ m le_rfl,
    decide_true, Bool.not_true, Bool.false_eq_true, Option.map_none, Option.isNone_none,
    Bool.true_and, List.cons_ne_nil, ↓reduceIte, checkAllWorkTapes_eq_true_iff]
  exact fun j hj => by
    simpa [checkWorkTapeAt, runFrom, MultiTapeNTM.initCfg, Cfg.init] using
      simWorkTape_of_runFrom eS tm hrunτ ⟨j, hj⟩ m le_rfl

end Completeness

end Cslib.Complexity.LinearNTIME
