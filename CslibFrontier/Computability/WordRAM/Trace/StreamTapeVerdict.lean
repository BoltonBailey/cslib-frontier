/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeBounds
import Mathlib.Tactic.FinCases

/-!
# The native job tape verdict is the public parser verdict

The job writer's active and length registers track the current parser record. Once a
command fails, the writer's rejection flag remains set. Passing the final check therefore
means precisely that the same public command parser found a complete job sequence.

* `initialTape_mem_of_decode` identifies the memory after writing all decoded records.
* `initialTape_verdict`: for every typed tape, the fixed writer's terminal flag agrees
  with `decode`, including when a job is overlong or unfinished.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

open DispatchReg

private def ParserMatches (d : Data 19) : Option Parser → Prop
  | none => d.regs failed = 1
  | some s => d.regs failed = 0 ∧ match s.current with
    | none => d.regs active = 0
    | some bits => d.regs active = 1 ∧ (d.comap bank).regs Reg.len = bits.length

private def slotAccept (cap : ℕ) (state : Option Parser) (c : Option Command) : Option Parser :=
  match c with
  | none => state
  | some q => state.bind fun s => accept cap s q

private theorem failed_open (x : Data 19) : (openData x).regs failed = x.regs failed := by
  simp [openData, Function.update_of_ne (show failed ≠ active by decide),
    Data.extend_regs_of_notMem _ _ (outside_bank (show 12 ≤ failed.val by decide))]

private theorem failed_append (x : Data 19) : (bitData x).regs failed = x.regs failed :=
  Data.extend_regs_of_notMem _ _ (outside_bank (by decide))

private theorem failed_close (x : Data 19) : (endData x).regs failed = x.regs failed := by
  simp [endData, Function.update_of_ne (show failed ≠ active by decide),
    Data.extend_regs_of_notMem _ _ (outside_bank (show 12 ≤ failed.val by decide))]

private theorem active_append (x : Data 19) : (bitData x).regs active = x.regs active :=
  Data.extend_regs_of_notMem _ _ (outside_bank (by decide))

private theorem parser_failed (x : Data 19) (h : x.regs failed = 1) (c : Option Command)
    (htag : x.regs mode = commandTag c)
    (hbit : ∀ b, c = some (.bit b) → x.regs (bank Reg.payload) = b.toNat) :
    (dispatchData x).regs failed = 1 := by
  rw [dispatchData_command x c htag hbit]
  cases c with
  | none => exact h
  | some c =>
    cases c <;> dsimp only <;> split <;>
      simp [failed_open, failed_append, failed_close, h]

private theorem feed_matches (x : Data 23) (state : Option Parser)
    (h : ParserMatches (x.comap tapeBank) state) :
    ParserMatches ((readPairData x).comap tapeBank) state := by
  cases state with
  | none =>
    change (readPairData x).regs (tapeBank failed) = 1
    wram_simp [readPairData]
    exact h
  | some s =>
    cases hs : s.current <;>
      simp only [ParserMatches, hs, Data.comap_regs] at h ⊢ <;>
      wram_simp [readPairData] <;> exact h

private theorem tapeData_snoc (i : ℕ) (x : Data 23) :
    tapeData (i + 1) x = tapeStep (tapeData i x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (tapeStep x)

-- A skipped slot may change the scratch payload. The next bit command overwrites it.
private def keepCore (x : Data 12) : Data 12 := x.set Reg.payload 0

private theorem beginKeep {x y : Data 12} (h : keepCore x = keepCore y) :
    keepCore (beginData x) = keepCore (beginData y) := by
  simpa only [keepCore, begin_set_payload] using congrArg beginData h

private theorem closeKeep {x y : Data 12} (h : keepCore x = keepCore y) :
    keepCore (closeData x) = keepCore (closeData y) := by
  simpa only [keepCore, close_set_payload] using congrArg closeData h

private theorem setPayload_of_keep {x y : Data 12} (h : keepCore x = keepCore y) (v : ℕ) :
    x.set Reg.payload v = y.set Reg.payload v := by
  simpa only [keepCore, Data.set_set] using congrArg (fun z => z.set Reg.payload v) h

private theorem feedKeep (x : Data 23) :
    keepCore (((readPairData x).comap tapeBank).comap bank) =
      keepCore ((x.comap tapeBank).comap bank) := by
  ext i : 2
  · fin_cases i <;> wram_simp [keepCore, Data.comap_regs, readPairData]
  · rfl

private theorem stream_append (js ks : List (List Bool)) (x : Data 12) :
    streamData (js ++ ks) x = streamData ks (streamData js x) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => exact ih (recordData j x)

private def parserCore (init : Data 12) (s : Parser) : Data 12 :=
  let complete := streamData s.doneRev.reverse init
  match s.current with
  | none => complete
  | some bits =>
    bits.reverse.foldl (fun y b => appendData (y.set Reg.payload b.toNat)) (beginData complete)

private def CoreMatches (init : Data 12) (x : Data 19) : Option Parser → Prop
  | none => True
  | some s => keepCore (x.comap bank) = keepCore (parserCore init s)

private theorem feed_core_matches (init : Data 12) (x : Data 23) (p : Option Parser)
    (h : CoreMatches init (x.comap tapeBank) p) :
    CoreMatches init ((readPairData x).comap tapeBank) p := by
  cases p with
  | none => trivial
  | some s => exact (feedKeep x).trans h

private theorem dispatch_matches (init : Data 12) (x : Data 19) (limit : ℕ)
    (state : Option Parser) (c : Option Command) (hm : ParserMatches x state)
    (he : CoreMatches init x state) (hc : x.regs cap = limit)
    (htag : x.regs mode = commandTag c)
    (hbit : ∀ b, c = some (.bit b) → x.regs (bank Reg.payload) = b.toNat) :
    ParserMatches (dispatchData x) (slotAccept limit state c) ∧
      CoreMatches init (dispatchData x) (slotAccept limit state c) := by
  cases state with
  | none => cases c <;> exact ⟨parser_failed x hm _ htag hbit, trivial⟩
  | some p =>
    rw [dispatchData_command x c htag hbit]
    cases c with
    | none => exact ⟨hm, he⟩
    | some c =>
      obtain ⟨done, cur⟩ := p
      cases c with
      | beginJob =>
        cases cur with
        | none =>
          change x.regs failed = 0 ∧ x.regs active = 0 at hm
          simp only [slotAccept, accept, Option.bind_some, Option.isNone_none, ite_true, hm.2,
            ParserMatches, failed_open, hm.1, true_and, CoreMatches, parserCore, openData_core]
          exact ⟨⟨by simp [openData], (beginData_fields (x.comap bank)).2.2.2.1⟩, beginKeep he⟩
        | some _ =>
          change x.regs failed = 0 ∧ (x.regs active = 1 ∧ _) at hm
          simp [slotAccept, accept, ParserMatches, CoreMatches, hm.2.1]
      | bit b =>
        cases cur with
        | none =>
          change x.regs failed = 0 ∧ x.regs active = 0 at hm
          simp [slotAccept, accept, ParserMatches, CoreMatches, hm.2]
        | some bits =>
          change x.regs failed = 0 ∧ (x.regs active = 1 ∧
            (x.comap bank).regs Reg.len = bits.length) at hm
          have hl : x.regs (bank Reg.len) = bits.length := hm.2.2
          by_cases hb : bits.length < limit
          · simp only [slotAccept, accept, Option.bind_eq_bind, Option.bind_some, hb, ite_true,
              hc, hl, hm.2.1, true_and, ParserMatches, failed_append, hm.1, active_append,
              List.length_cons, CoreMatches, bitData_core, parserCore, List.reverse_cons,
              List.foldl_concat]
            constructor
            · rw [(appendData_fields (x.comap bank)).2.2, hm.2.2]
            have heq : (x.comap bank).set Reg.payload b.toNat = x.comap bank := by
              rw [← show (x.comap bank).regs Reg.payload = b.toNat from hbit b rfl]
              exact Data.set_eq_self _ _
            have hp := setPayload_of_keep he b.toNat
            rw [heq] at hp
            exact congrArg (fun y => keepCore (appendData y)) hp
          · simp [slotAccept, accept, ParserMatches, CoreMatches, hb, hc, hl]
      | endJob =>
        cases cur with
        | none =>
          change x.regs failed = 0 ∧ x.regs active = 0 at hm
          simp [slotAccept, accept, ParserMatches, CoreMatches, hm.2]
        | some bits =>
          change x.regs failed = 0 ∧ (x.regs active = 1 ∧ _) at hm
          have ha : (endData x).regs active = 0 := by simp [endData]
          simp only [slotAccept, accept, Option.bind_some, Option.map_some, hm.2.1, ite_true,
            ParserMatches, failed_close, hm.1, ha, true_and,
            CoreMatches, endData_core, parserCore, List.reverse_cons, stream_append,
            streamData, recordData]
          exact closeKeep he

private theorem tape_prefix (n base input : ℕ) (cmds : List (Option Command))
    (m : ℕ → ℕ) (hsep : input + 2 * cmds.length ≤ base)
    (hm : ∀ j < 2 * cmds.length, m (input + j) = (commandTape cmds)[j]?.getD 0)
    (i : ℕ) (hi : i ≤ cmds.length) :
    let x := initialTape n base input cmds.length m
    let parsed := scan n.sqrt ⟨[], none⟩ ((cmds.take i).filterMap id)
    ParserMatches ((tapeData i x).comap tapeBank) parsed ∧
      CoreMatches (initialWriter n base m) ((tapeData i x).comap tapeBank) parsed := by
  induction i with
  | zero =>
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    change keepCore (((initialTape n base input cmds.length m).comap tapeBank).comap bank) =
      keepCore (initialWriter n base m)
    congr 1
    ext j : 2
    · change (Fin.append (Fin.append (initialWriter n base m).regs _) _)
        (Fin.castAdd 4 (Fin.castAdd 7 j)) = (initialWriter n base m).regs j
      rw [Fin.append_left, Fin.append_left]
    · rfl
  | succ i ih =>
    have hi' : i < cmds.length := by omega
    let x := initialTape n base input cmds.length m
    let d := readPairData (tapeData i x)
    obtain ⟨hparse, hcore⟩ := ih hi'.le
    have he := feed_core_matches (initialWriter n base m) (tapeData i x) _ hcore
    have ha := feed_matches (tapeData i x) _ hparse
    have hcap := initialTape_fed_cap n base input cmds.length i m
    obtain ⟨htag, hpay⟩ := initialTape_next n base input cmds m hsep hm i hi'
    have hb : ∀ b, cmds[i] = some (.bit b) →
        (d.comap tapeBank).regs (bank Reg.payload) = b.toNat := by
      intro b he
      change d.regs (tapeBank (bank Reg.payload)) = _
      rw [show d.regs (tapeBank (bank Reg.payload)) = commandPayload cmds[i] from hpay, he]
      rfl
    dsimp only
    rw [tapeData_snoc, tapeStep_handler, List.take_succ_eq_append_getElem hi',
      List.filterMap_append, scan_append]
    have h := dispatch_matches _ (d.comap tapeBank) n.sqrt _ cmds[i] ha he hcap htag hb
    cases hc : cmds[i] <;> simpa [hc, slotAccept, scan] using h

/-- On any successfully parsed public job tape, the native writer's final memory is the actual
memory produced by the native record handlers for the decoded jobs, including on skipped slots. -/
theorem initialTape_mem_of_decode (n base input : ℕ) (cmds : List (Option Command))
    (m : ℕ → ℕ) (js : List (List Bool))
    (hsep : input + 2 * cmds.length ≤ base)
    (hm : ∀ j < 2 * cmds.length, m (input + j) = (commandTape cmds)[j]?.getD 0)
    (hd : decode n.sqrt (cmds.filterMap id) = some js) :
    (tapeData cmds.length (initialTape n base input cmds.length m)).mem =
      (streamData js (initialWriter n base m)).mem := by
  have h := (tape_prefix n base input cmds m hsep hm cmds.length le_rfl).2
  rw [List.take_length] at h
  cases hp : scan n.sqrt ⟨[], none⟩ (cmds.filterMap id) with
  | none =>
    rw [decode, hp] at hd
    contradiction
  | some s =>
    cases hh : s.current with
    | some bits =>
      rw [decode, hp] at hd
      simp [hh] at hd
    | none =>
      rw [decode, hp] at hd
      have hjs : s.doneRev.reverse = js := by simpa [hh] using hd
      rw [hp] at h
      change keepCore _ = keepCore (parserCore _ s) at h
      have he := congrArg (fun x : Data 12 => x.mem) h
      simpa only [keepCore, Data.set_mem, Data.comap_mem, parserCore, hh, hjs] using he

/-- The initialized native writer's terminal flag agrees exactly with the public command parser.
A missing command is skipped, and a malformed or unfinished job is rejected. -/
theorem initialTape_verdict (n base input : ℕ) (cmds : List (Option Command)) (m : ℕ → ℕ)
    (hsep : input + 2 * cmds.length ≤ base)
    (hm : ∀ j < 2 * cmds.length, m (input + j) = (commandTape cmds)[j]?.getD 0) :
    tapeVerdict (tapeData cmds.length (initialTape n base input cmds.length m)) =
      (decode n.sqrt (cmds.filterMap id)).isSome.toNat := by
  let d := tapeData cmds.length (initialTape n base input cmds.length m)
  have h := (tape_prefix n base input cmds m hsep hm cmds.length le_rfl).1
  rw [List.take_length] at h
  change ParserMatches (d.comap tapeBank) (scan n.sqrt ⟨[], none⟩ (cmds.filterMap id)) at h
  change tapeVerdict d = _
  cases hp : scan n.sqrt ⟨[], none⟩ (cmds.filterMap id) with
  | none =>
    have hf : d.regs (tapeBank failed) = 1 := by
      simpa only [hp, ParserMatches, Data.comap_regs] using h
    rw [decode, hp]
    simp [tapeVerdict, hf]
  | some s =>
    cases hs : s.current with
    | none =>
      have hf : d.regs (tapeBank failed) = 0 ∧ d.regs (tapeBank active) = 0 := by
        simpa only [hp, ParserMatches, hs, Data.comap_regs] using h
      rw [decode, hp]
      simp [tapeVerdict, hf.1, hf.2, hs]
    | some bits =>
      simp only [hp, ParserMatches, hs, Data.comap_regs] at h
      rw [decode, hp]
      simp [tapeVerdict, h.1, h.2.1, hs]

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
