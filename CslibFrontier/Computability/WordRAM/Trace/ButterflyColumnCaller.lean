/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnInput
import CslibFrontier.Computability.WordRAM.CopyBankArgs
import Mathlib.Tactic.FinCases

/-!
# Passing the live datapath to a column reader

The source bank supplies the previous address, state, program counter,
destination and arithmetic result. A copy prepares the column reader
without disturbing the calling program.

## Main results

* `Caller.exec` computes the current counter, previous word and arithmetic
  word for a successor column, preserving the full caller bank.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnInput.FromRow.Caller

open Clock RowAdjacency

private def argumentRegister : Fin 5 → Fin 30 := ![0, 18, 19, 20, 21]

/-- Address, state, PC, decoded destination and writeback, in the caller's register order. -/
@[expose] def values (prev state pc dest writeback : ℕ) : Fin 5 → ℕ :=
  ![prev, state, pc, dest, writeback]

/-- Copy the live datapath arguments to the reader and column-selection bank. -/
private def load {s : ℕ} (source : Fin 5 → Fin s) : Code .exact (s + 30) :=
  copyBank (Fin.castAdd 30 ∘ source) (Fin.natAdd s ∘ argumentRegister) (Fin.natAdd s pcWord)

private theorem initial_argument (r k w prev state pc dest writeback i : ℕ)
    (mem : ℕ → ℕ) (j : Fin 5) :
    (initial r k w prev state pc dest writeback i mem).regs (argumentRegister j) =
      values prev state pc dest writeback j := by
  fin_cases j <;> rfl

private theorem initial_frame (r k w prev state pc dest writeback i : ℕ)
    (mem : ℕ → ℕ) (j : Fin 30) (keep : ∀ t, argumentRegister t ≠ j) :
    (initial r k w prev state pc dest writeback i mem).regs j =
      (initial r k w 0 0 0 0 0 i mem).regs j := by
  fin_cases j <;> first | rfl | exact absurd keep (by decide)

/-- Prepare a column's input register bank and run its physical predecessor read. -/
def read {s : ℕ} (source : Fin 5 → Fin s) : Code .exact (s + 30) :=
  .seq (load source) (FromRow.code.rename (Fin.natAdd s))

/-- Six instructions load the arguments. The reader then computes the three selected
words from the packed predecessor without changing the calling bank or memory. -/
theorem exec {m base r k w s : ℕ} (z : Signals r) (c : Column r)
    (dest result : ℕ) (before : BitString (tickWidth r k w)) (x : Data s) (source : Fin 5 → Fin s)
    (indices : k = 0 → registerIndex c < r → Fits m c.index)
    (room : Fits m (base + (r + 2) * k)) (width : k ≤ m)
    (image : PackedFieldScan.bits x.mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let a : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val⟩
    let state := (row .status).val
    let pc := (row .value).val
    (z.current = if state = 0 then a else ⟨0, fun _ => 0⟩) →
    (∀ j, z.arithmetic j = if state = 0 then
      (if j.val = dest then result else a.regs j % 2 ^ w) else 0) →
    (∀ i, x.regs (source i) = values base state pc dest result i) →
    ∃ y, ExecWithin m (read source)
      (x.banks (initial r k w 0 0 0 0 0 (registerIndex c) x.mem).regs) y (11 * k + 31) ∧
      y.mem = x.mem ∧ y.comap (Fin.castAdd 30) = x ∧
      y.regs (Fin.natAdd s pcWord) = z.current.pc ∧
      y.regs (Fin.natAdd s previousWord) = c.readReg z.current.regs ∧
      y.regs (Fin.natAdd s resultWord) = c.readReg z.arithmetic := by
  intro row a state pc hc hALU hInput
  let i := registerIndex c
  let input := initial r k w base state pc dest result i x.mem
  have loadRun : ExecWithin m (load source)
      (x.banks (initial r k w 0 0 0 0 0 i x.mem).regs) (x.banks input.regs) 6 :=
    copyBank_exec_banks pcWord x _ _
      (fun j => (initial_argument r k w base state pc dest result i x.mem j).trans (hInput j).symm)
      (initial_frame r k w base state pc dest result i x.mem)
  obtain ⟨u, run, hm, hpc, hOld, hNew⟩ :=
    exec_column z c dest result before x.mem indices room width image hc hALU
  refine ⟨_, (loadRun.seq (run.banks_right_of_mem_eq x rfl hm)).mono (by omega), rfl,
    x.comap_banks_left u.regs, ?_⟩
  simpa only [Data.banks, Fin.addCases_right] using And.intro hpc (And.intro hOld hNew)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnInput.FromRow.Caller
