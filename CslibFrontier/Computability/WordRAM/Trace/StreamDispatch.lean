/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamWriter
public import CslibFrontier.Computability.WordRAM.Trace.JobIssuance
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# A fixed checked dispatcher for the job writer

One fixed exact-basis block handles a single public tick of the job stream. It reads the opcode
of the emitted command: an ordinary slot leaves the writer untouched, and the three job commands
call the record handlers of `StreamWriter` in a nineteen-register bank. A start while
`active ≠ 0`, an append or close while `active ≠ 1`, a nonbinary payload word, a payload past
the per-job limit or an opcode of four or more sets the failure flag instead. No branch clears
the flag, but it does not suppress later writes: a valid command after a rejection still runs
its handler.

Only one tick is verified here. Looping over a stream, checking `active = 0` at halt, agreement
with `Jobs.decode`, preserving `HandlerBounds` and the record capacity invariants
`1 + width + cap ≤ largest` and `cap < 2 ^ width` between ticks, and zero-padding unused chunk
space are duties of the caller in #8623.

## Main definitions

* `bank`: the writer's twelve registers inside the dispatcher's nineteen.
* `DispatchReg.mode`, `DispatchReg.active`, `DispatchReg.cap`, `DispatchReg.failed`: the
  dispatcher's opcode, open-record, cap and failure registers.
* `DispatchReg.zero`, `DispatchReg.two`, `DispatchReg.three`: its literal registers.
* `commandTag`: the opcode word of an optional public command.
* `dispatchCode`: the fixed checked dispatcher.
* `dispatchData`: its exact state change, built from `openData`, `bitData` and `endData`.
* `HandlerBounds`: word, address and literal bounds under which the handlers run.

## Main results

* `dispatchCode_exec`: one tick of the dispatcher computes `dispatchData` within a bound linear
  in the header width.
* `dispatchData_external`: registers outside the writer and its two status flags are preserved.

## API

* `dispatchData_command`: `dispatchData` evaluated on the opcode and payload of an emitted
  command.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

/-- The writer's twelve registers are the first twelve of the checked command bank. -/
abbrev bank : Reg ↪ Fin 19 := Fin.castAddEmb 7

namespace DispatchReg

/-- Opcode of the next command, or zero for an ordinary public tick. -/
abbrev mode : Fin 19 := 12
/-- Whether a record is currently open. -/
abbrev active : Fin 19 := 13
/-- Maximum number of payload bits in a record. -/
abbrev cap : Fin 19 := 14
/-- Sticky rejection flag for malformed commands. -/
abbrev failed : Fin 19 := 15
/-- Literal zero for command tests. -/
abbrev zero : Fin 19 := 16
/-- Literal two for command tests. -/
abbrev two : Fin 19 := 17
/-- Literal three for command tests. -/
abbrev three : Fin 19 := 18

end DispatchReg

open DispatchReg

/-- The command tag used by `dispatchCode`. -/
@[expose] def commandTag : Option Command → ℕ
  | none => 0
  | some .beginJob => 1
  | some (.bit _) => 2
  | some .endJob => 3

private def rejectCommand : Code .exact 19 := .op (.const failed 1)
private def callBegin : Code .exact 19 := beginCode.rename bank
private def callAppend : Code .exact 19 := appendCode.rename bank
private def callClose : Code .exact 19 := closeCode.rename bank

private def checkedBegin : Code .exact 19 :=
  .branch (.eq active zero) (.seq callBegin (.op (.const active 1))) rejectCommand

private def checkedAppend : Code .exact 19 :=
  .branch (.eq active (bank Reg.one))
    (.branch (.lt (bank Reg.len) cap)
      (.branch (.lt (bank Reg.payload) two) callAppend rejectCommand) rejectCommand)
    rejectCommand

private def checkedClose : Code .exact 19 :=
  .branch (.eq active (bank Reg.one)) (.seq callClose (.op (.const active 0))) rejectCommand

/-- One fixed instruction block dispatches the emitted action for a single tick. It sets the
failure flag on a start while a record is open, an append or close while none is, an invalid
payload word, a payload past the per-job limit and an opcode of four or more. -/
def dispatchCode : Code .exact 19 :=
  .branch (.eq mode zero) .skip <|
    .branch (.eq mode (bank Reg.one)) checkedBegin <|
      .branch (.eq mode two) checkedAppend <|
        .branch (.eq mode three) checkedClose rejectCommand

/-- Successful begin with the writer bank updated and its open flag set. -/
@[expose] noncomputable def openData (x : Data 19) : Data 19 :=
  ((beginData (x.comap bank)).extend bank x).set active 1

/-- Successful append using the supplied payload register. -/
@[expose] noncomputable def bitData (x : Data 19) : Data 19 :=
  (appendData (x.comap bank)).extend bank x

/-- Successful end with the header written and its open flag cleared. -/
@[expose] noncomputable def endData (x : Data 19) : Data 19 :=
  ((closeData (x.comap bank)).extend bank x).set active 0

/-- The exact state change of a command. A rejected action changes only the failure flag. -/
@[expose] noncomputable def dispatchData (x : Data 19) : Data 19 :=
  if x.regs mode = 0 then x
  else if x.regs mode = 1 then
    if x.regs active = 0 then openData x else x.set failed 1
  else if x.regs mode = 2 then
    if x.regs active = 1 ∧ x.regs (bank Reg.len) < x.regs cap ∧
        x.regs (bank Reg.payload) < 2 then bitData x else x.set failed 1
  else if x.regs mode = 3 then
    if x.regs active = 1 then endData x else x.set failed 1
  else x.set failed 1

/-- Word, address and literal bounds under which every record handler runs. -/
structure HandlerBounds (w : ℕ) (x : Data 19) : Prop where
  /-- The chunk cursor does not exceed the chunk end. -/
  pointer : x.regs (bank Reg.cursor) ≤ x.regs (bank Reg.limit)
  /-- The maximum record length can accommodate the header and start bit. -/
  marker : 1 + x.regs (bank Reg.width) ≤ x.regs (bank Reg.largest)
  /-- A chunk can hold the largest record. -/
  reservation : x.regs (bank Reg.largest) ≤ x.regs (bank Reg.chunk)
  /-- The address arithmetic can reserve another chunk. -/
  nextChunk : Fits w (x.regs (bank Reg.limit) + x.regs (bank Reg.chunk))
  /-- An extra payload bit's length fits. -/
  nextLength : Fits w (x.regs (bank Reg.len) + 1)
  /-- The stored header extent fits. -/
  header : Fits w (x.regs (bank Reg.header) + x.regs (bank Reg.width))
  /-- The one register used by the writer and dispatcher really holds one. -/
  one : x.regs (bank Reg.one) = 1
  /-- The opcode constant zero. -/
  zero : x.regs DispatchReg.zero = 0
  /-- The opcode constant two. -/
  two : x.regs DispatchReg.two = 2
  /-- The opcode constant three. -/
  three : x.regs DispatchReg.three = 3

private theorem HandlerBounds.fits_one {w : ℕ} {x : Data 19} (h : HandlerBounds w x) :
    Fits w 1 := by
  fits [h.nextLength]

/-- The address of the cell after the cursor fits in a word. -/
private theorem HandlerBounds.nextCell {w : ℕ} {x : Data 19} (h : HandlerBounds w x) :
    Fits w (x.regs (bank Reg.cursor) + 1) := by
  fits [h.pointer, h.marker, h.reservation, h.nextChunk]

private theorem callBegin_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    Exec w callBegin x ((beginData (x.comap bank)).extend bank x) 8 :=
  (beginCode_exec w (x.comap bank) h.pointer h.marker h.reservation h.nextChunk h.one).rename
    bank.injective

private theorem callAppend_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x)
    (hp : x.regs (bank Reg.payload) < 2) : Exec w callAppend x (bitData x) 3 :=
  (appendCode_exec w (x.comap bank) h.one h.nextCell h.nextLength
    (h.fits_one.of_le (Nat.le_of_lt_succ hp))).1.rename bank.injective

private theorem callClose_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    Exec w callClose x ((closeData (x.comap bank)).extend bank x)
      (6 * x.regs (bank Reg.width) + 4) :=
  (closeCode_exec w (x.comap bank) h.one h.fits_one h.header
    (h.nextLength.of_le (Nat.le_succ _))).1.rename bank.injective

private theorem checkedBegin_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    ExecWithin w checkedBegin x (if x.regs active = 0 then openData x else x.set failed 1) 10 := by
  by_cases hs : x.regs active = 0
  · have ht : (Cond.eq active zero).Holds x := by simp [Cond.Holds, h.zero, hs]
    rw [ite_eq_left hs]
    exact (Exec.branch_pos ht
      ((callBegin_exec w x h).seq (Exec.const h.fits_one))).within
  · have ht : ¬ (Cond.eq active zero).Holds x := by simp [Cond.Holds, h.zero, hs]
    rw [ite_eq_right hs]
    exact (Exec.branch_neg ht (Exec.const h.fits_one)).within.mono (by decide)

private theorem checkedAppend_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    ExecWithin w checkedAppend x (if x.regs active = 1 ∧ x.regs (bank Reg.len) < x.regs cap ∧
      x.regs (bank Reg.payload) < 2 then bitData x else x.set failed 1) 9 := by
  refine WP.execWithin ?_
  wram_exec [checkedAppend, rejectCommand, h.one, h.two, h.fits_one]
  · refine WP.of_execWithin (callAppend_exec w x h (by simp_all)).within ?_
    simp_all
  all_goals simp_all

private theorem checkedClose_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    ExecWithin w checkedClose x (if x.regs active = 1 then endData x else x.set failed 1)
      (6 * x.regs (bank Reg.width) + 6) := by
  by_cases hs : x.regs active = 1
  · have ht : (Cond.eq active (bank Reg.one)).Holds x := by simp [Cond.Holds, h.one, hs]
    rw [ite_eq_left hs]
    have he : Exec w checkedClose x (endData x) (6 * x.regs (bank Reg.width) + 4 + 1 + 1) :=
      Exec.branch_pos ht ((callClose_exec w x h).seq (Exec.const (fits_zero w)))
    exact he.within.mono (by omega)
  · have ht : ¬ (Cond.eq active (bank Reg.one)).Holds x := by simp [Cond.Holds, h.one, hs]
    rw [ite_eq_right hs]
    exact (Exec.branch_neg ht (Exec.const h.fits_one)).within.mono (by omega)

/-- The dispatcher executes the exact checked state transition in time linear in the
record's header width, with the same code for every public command. -/
theorem dispatchCode_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    ExecWithin w dispatchCode x (dispatchData x) (6 * x.regs (bank Reg.width) + 16) := by
  refine WP.execWithin ?_
  wram_exec [dispatchCode, rejectCommand, h.zero, h.one, h.two, h.three, h.fits_one]
  · simp [dispatchData, hc]
  · refine WP.of_execWithin (checkedBegin_exec w x h) ?_
    simp_all [dispatchData]
  · refine WP.of_execWithin (checkedAppend_exec w x h) ?_
    simp_all [dispatchData]
  · refine WP.of_execWithin (checkedClose_exec w x h) ?_
    simp_all [dispatchData]
  · simp_all [dispatchData]

/-- The dispatcher's branch conditions evaluated on the public command emitted by a slot. -/
theorem dispatchData_command (x : Data 19) (command : Option Command)
    (htag : x.regs mode = commandTag command)
    (hbit : ∀ b, command = some (.bit b) → x.regs (bank Reg.payload) = b.toNat) :
    dispatchData x = match command with
      | none => x
      | some .beginJob => if x.regs active = 0 then openData x else x.set failed 1
      | some (.bit _) => if x.regs active = 1 ∧ x.regs (bank Reg.len) < x.regs cap then
          bitData x else x.set failed 1
      | some .endJob => if x.regs active = 1 then endData x else x.set failed 1 := by
  cases command with
  | none => simp [dispatchData, htag, commandTag]
  | some c =>
    cases c with
    | beginJob => simp [dispatchData, htag, commandTag]
    | bit b =>
      simp [dispatchData, htag, commandTag, hbit b rfl, Bool.toNat_lt b]
    | endJob => simp [dispatchData, htag, commandTag]

/-- The dispatch bank leaves all original registers outside its writer state untouched. -/
theorem dispatchData_external (x : Data 19) {i : Fin 19}
    (hi : i ∉ Set.range bank) (ha : i ≠ active) (hf : i ≠ failed) :
    (dispatchData x).regs i = x.regs i := by
  unfold dispatchData
  split_ifs <;> simp [openData, bitData, endData, Function.update_of_ne, ha, hf,
    Data.extend_regs_of_notMem _ _ hi]

-- A word-bounded state at `w = 3` with a one-bit header and per-job cap one, appending its
-- first payload bit.
private example :
    let x : Data 19 :=
      ⟨![2, 3, 3, 3, 1, 0, 1, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 2, 3], fun _ => 0⟩
    HandlerBounds 3 x ∧ x.Bounded 3 ∧ ExecWithin 3 dispatchCode x (dispatchData x) 22 ∧
      dispatchData x = bitData x := by
  intro x
  have h : HandlerBounds 3 x := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, rfl, rfl, rfl, rfl⟩
  refine ⟨h, ⟨by decide, fun _ => fits_zero 3⟩, dispatchCode_exec 3 x h, ?_⟩
  rw [dispatchData, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide)]

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
