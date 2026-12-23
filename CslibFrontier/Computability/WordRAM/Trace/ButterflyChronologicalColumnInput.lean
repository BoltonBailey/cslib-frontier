/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOperand
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Current and arithmetic inputs to a successor column

One predecessor read supplies both the untruncated register word and its
arithmetic input. A matching destination replaces only the arithmetic input.
Header columns use an out-of-range register index. Terminal rows supply zeros.

## Main results

* `FromRow.exec_row` computes the three words from a packed predecessor.
* `FromRow.exec_column` relates these words to the selected circuit buses.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnInput

private abbrev status : Fin 12 := 0
private abbrev counter : Fin 12 := 1
private abbrev destination : Fin 12 := 2
private abbrev arithmetic : Fin 12 := 3
private abbrev index : Fin 12 := 4
private abbrev count : Fin 12 := 5
private abbrev oldWord : Fin 12 := 6
private abbrev span : Fin 12 := 7
private abbrev zero : Fin 12 := 8

/-- The PC used by the physical successor comparison. -/
abbrev currentPC : Fin 12 := 9

/-- The untruncated predecessor word used by jump and other non-arithmetic actions. -/
abbrev currentWord : Fin 12 := 10

/-- The capped predecessor or new arithmetic word for this column. -/
abbrev arithmeticWord : Fin 12 := 11

private def clearWord : Code .exact 12 := ram_exact[currentWord ← #0; arithmeticWord ← #0]

private def registerColumn : Code .exact 12 :=
  .seq (.op (.copy currentWord oldWord)) <|
    .branch (.eq index destination) (.op (.copy arithmeticWord arithmetic))
      (.op (.exactBin .mod arithmeticWord oldWord span))

private def running : Code .exact 12 :=
  .seq (.op (.copy currentPC counter)) (.branch (.lt index count) registerColumn clearWord)

/-- Select one column's PC, current value, and arithmetic input from the native scalar words. -/
private def code : Code .exact 12 :=
  .branch (.eq status zero) running (.seq (.op (.const currentPC 0)) clearWord)

/-- Status, PC, writeback and the current untruncated physical predecessor word. -/
@[expose] def initial (r w state pc dest result i old : ℕ) (mem : ℕ → ℕ) : Data 12 :=
  (⟨![state, pc, dest, result, i, r, 0, 2 ^ w, 0, 0, 0, 0], mem⟩ : Data 12).set 6 old

/-- The computed inputs match every register and header column, including terminal padding. -/
private theorem exec {m r w : ℕ} (state pc dest result i old : ℕ) (mem : ℕ → ℕ)
    (cap : Fits m (old % 2 ^ w)) :
    ∃ y, ExecWithin m code (initial r w state pc dest result i old mem) y 7 ∧ y.mem = mem ∧
      y.regs currentPC = (if state = 0 then pc else 0) ∧
      y.regs currentWord = (if state = 0 ∧ i < r then old else 0) ∧
      y.regs arithmeticWord =
        (if state = 0 ∧ i < r then (if i = dest then result else old % 2 ^ w) else 0) := by
  have hp := Nat.two_pow_pos w
  wram_exec [code, running, registerColumn, clearWord, initial, Matrix.cons_val,
    status, counter, destination, arithmetic, index, count, oldWord, span, zero, hp, cap,
    fits_zero m] <;> wram_simp [initial] <;> simp_all

namespace FromRow

open Clock RowAdjacency

private abbrev reader : Fin 18 → Fin 30 := Fin.castAdd 12
private abbrev selection : Fin 12 → Fin 30 := Fin.natAdd 18
private abbrev oldInput : Fin 30 := selection oldWord

/-- The physically computed PC of the current step. -/
abbrev pcWord : Fin 30 := Fin.natAdd 18 currentPC

/-- The physically read old value of the selected column. -/
abbrev previousWord : Fin 30 := Fin.natAdd 18 currentWord

/-- The selected arithmetic value of the column. -/
abbrev resultWord : Fin 30 := Fin.natAdd 18 arithmeticWord

/-- Read the selected old value, then compute the current and arithmetic buses. -/
def code : Code .exact 30 :=
  .seq (Operand.code.rename reader) <|
    .seq (.op (.copy oldInput (reader Operand.value))) (ColumnInput.code.rename selection)

/-- The whole old word is needed before the arithmetic-width cap is applied. -/
@[expose] def initial (r k w base state pc dest result i : ℕ) (mem : ℕ → ℕ) : Data 30 :=
  (Operand.initial base i r k k mem).banks
    (ColumnInput.initial r w state pc dest result i 0 mem).regs

/-- The register index consumed by the packed field reader. -/
abbrev readerIndex : Fin 30 := 1

/-- The same index in the arithmetic selection bank. -/
abbrev selectionIndex : Fin 30 := 22

/-- The reader and selector use two copies of the same column register index. -/
theorem initial_set_selector (r k w base state pc dest result i j : ℕ) (mem : ℕ → ℕ) :
    ((initial r k w base state pc dest result i mem).set readerIndex j).set selectionIndex j =
      initial r k w base state pc dest result j mem :=
  Data.ext (funext fun t => by fin_cases t <;> rfl) rfl

/-- The selected predecessor field is read at its actual address. The same physical word
supplies the old value and the truncated arithmetic input. -/
theorem exec_row {m r k w base : ℕ} (state pc dest result i : ℕ)
    (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (indices : k = 0 → i < r → Fits m (i + 2))
    (room : Fits m (base + (r + 2) * k)) (width : k ≤ m)
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val⟩
    let old := PublicControl.register s i
    ∃ y, ExecWithin m code (initial r k w base state pc dest result i mem) y (11 * k + 25) ∧
      y.mem = mem ∧ y.regs pcWord = (if state = 0 then pc else 0) ∧
      y.regs previousWord = (if state = 0 ∧ i < r then old else 0) ∧
      y.regs resultWord =
        (if state = 0 ∧ i < r then (if i = dest then result else old % 2 ^ w) else 0) := by
  intro row s old
  have oldFits : Fits m old := PublicControl.fits_register s (fun j =>
    (row (.reg j)).isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos width)) i
  have hOld : PublicControl.register
      (⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ k⟩ : Registers r) i = old :=
    congrArg (fun rs : Fin r → ℕ => PublicControl.register ⟨(row .value).val, rs⟩ i)
      (funext fun j => Nat.mod_eq_of_lt (row (.reg j)).isLt)
  have index (hi : i < r) : Fits m (i + 2) := by
    by_cases hk : k = 0
    · exact indices hk hi
    · apply room.of_le
      have := Nat.le_mul_of_pos_right (r + 2) (Nat.pos_of_ne_zero hk)
      omega
  obtain ⟨a, ha, ham, hav⟩ := Operand.exec_row_with_cap (base := base) (i := i) (cap := k)
    before (Operand.initial base i r k k mem) (fun _ _ => rfl)
      index room width image
  let args := (ColumnInput.initial r w state pc dest result i 0 mem).regs
  let b := a.banks args
  have runA := ha.banks_left args
  let c := b.set oldInput (b.regs (reader Operand.value))
  have runB : ExecWithin m (.op (B := .exact) (.copy oldInput (reader Operand.value))) b c 1 :=
    ExecWithin.copy
  have hSelection : c.comap selection = ColumnInput.initial r w state pc dest result i old mem := by
    have hPrevious : b.comap selection = ColumnInput.initial r w state pc dest result i 0 mem :=
      Data.ext (funext fun j => by
        simp only [b, args, Data.comap_regs, Data.banks, Fin.addCases_right]) ham
    change (b.set (selection oldWord) (b.regs (reader Operand.value))).comap selection = _
    rw [Data.comap_set (Fin.natAdd_injective 12 18), hPrevious,
      show b.regs (reader Operand.value) = old from by
        simpa only [b, Data.banks, Fin.addCases_left] using hav.trans hOld,
      ColumnInput.initial, ColumnInput.initial, Data.set_set]
  obtain ⟨y, runC, ⟨hdm, hpc, hword, halu⟩, _⟩ :=
    ExecWithin.rename_post (Fin.natAdd_injective 12 18)
    (hSelection.symm ▸ ColumnInput.exec state pc dest result i old mem
      (oldFits.of_le (Nat.mod_le _ _)))
  exact ⟨y, (runA.seq (runB.seq runC)).mono (by omega), hdm, hpc, hword, halu⟩

/-- Header columns use the out-of-range sentinel; register columns use their literal index. -/
@[expose] def registerIndex {r : ℕ} : Column r → ℕ
  | .reg j => j.val
  | _ => r

/-- The three native words agree with the circuit buses when the datapath
supplies the destination and arithmetic result for this step. At positive widths
the row extent already bounds the index used in the address calculation. -/
theorem exec_column {m base r k w : ℕ} (z : Signals r) (c : Column r)
    (dest result : ℕ) (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (indices : k = 0 → registerIndex c < r → Fits m c.index)
    (room : Fits m (base + (r + 2) * k)) (width : k ≤ m)
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val⟩
    let state := (row .status).val
    let pc := (row .value).val
    (z.current = if state = 0 then s else ⟨0, fun _ => 0⟩) →
    (∀ j, z.arithmetic j = if state = 0 then
      (if j.val = dest then result else s.regs j % 2 ^ w) else 0) →
    ∃ y, ExecWithin m code
      (initial r k w base state pc dest result (registerIndex c) mem) y
        (11 * k + 25) ∧ y.mem = mem ∧ y.regs pcWord = z.current.pc ∧
        y.regs previousWord = c.readReg z.current.regs ∧
        y.regs resultWord = c.readReg z.arithmetic := by
  intro row s state pc hCurrent hArithmetic
  have index : k = 0 → registerIndex c < r → Fits m (registerIndex c + 2) := by
    cases c with
    | status | value => simp [registerIndex]
    | reg j => exact indices
  obtain ⟨y, hy, hm, hpc, hOld, hALU⟩ := exec_row state pc dest result (registerIndex c) before mem
    index room width image
  refine ⟨y, hy, hm, by rw [hpc, hCurrent]; split <;> rfl, ?_, ?_⟩
  · cases c with
    | status | value => simp only [hOld, registerIndex, lt_self_iff_false, and_false, ite_false,
        Column.readReg]
    | reg j =>
      simp only [hOld, hCurrent, registerIndex, PublicControl.register, j.isLt, ↓reduceDIte,
        and_true, Column.readReg]
      split <;> rfl
  · cases c with
    | status | value => simp only [hALU, registerIndex, lt_self_iff_false, and_false, ite_false,
        Column.readReg]
    | reg j =>
      simpa only [hALU, registerIndex, PublicControl.register, j.isLt, ↓reduceDIte, and_true,
        Column.readReg] using (hArithmetic j).symm

end FromRow

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnInput
