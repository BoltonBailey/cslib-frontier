/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyColumnReplay
import CslibFrontier.Computability.WordRAM.BankUpdates
import Mathlib.Tactic.FinCases

/-!
# Retargeting the successor-column replay template

## Main definitions

* `columnFields` gives the two registers that identify a column and its end offset.
* `template` attaches a column number, its end offset and both reader banks.
* `columnRegister` locates the four fields to write between columns.

## Main results

* `template_set_column` changes the column without resetting the caller.
* `template_set_left` lifts an offset update through all three extra banks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnReplay

open RowAdjacency

/-- The column number and the end offset of its word. -/
@[expose] def columnFields {r : ℕ} (k : ℕ) (c : Column r) : Fin 2 → ℕ :=
  ![c.index, (c.index + 1) * k]

/-- Put the column fields between the live registers and the readers. -/
@[expose] def template {r s : ℕ} (k w : ℕ) (c : Column r) (x : Data s) :
    Data (s + 2 + 30 + 31) :=
  initial k w c (x.banks (columnFields k c))

/-- The column number, end offset, predecessor reader index and selection index. -/
@[expose] def columnRegister (s : ℕ) : Fin 4 → Fin (s + 2 + 30 + 31) :=
  ![Fin.castAdd 31 (Fin.castAdd 30 (Fin.natAdd s (0 : Fin 2))),
    Fin.castAdd 31 (Fin.castAdd 30 (Fin.natAdd s (1 : Fin 2))),
    Fin.castAdd 31 (Fin.natAdd (s + 2) ColumnInput.FromRow.readerIndex),
    Fin.castAdd 31 (Fin.natAdd (s + 2) ColumnInput.FromRow.selectionIndex)]

/-- Retarget all four fields, including both copies of the register index. -/
theorem template_set_column {r s : ℕ} (k w : ℕ) (c d : Column r) (x : Data s) :
    ((((template k w c x).set (columnRegister s 0) d.index).set (columnRegister s 1)
      ((d.index + 1) * k)).set (columnRegister s 2) (ColumnInput.FromRow.registerIndex d)).set
      (columnRegister s 3) (ColumnInput.FromRow.registerIndex d) = template k w d x := by
  have hf : Function.update (Function.update (columnFields k c) 0 d.index) 1
      ((d.index + 1) * k) = columnFields k d := by
    funext i
    fin_cases i <;> rfl
  change ((((template k w c x).set (Fin.castAdd 31 (Fin.castAdd 30 (Fin.natAdd s (0 : Fin 2))))
      d.index).set (Fin.castAdd 31 (Fin.castAdd 30 (Fin.natAdd s (1 : Fin 2))))
      ((d.index + 1) * k)).set (Fin.castAdd 31 (Fin.natAdd (s + 2) ColumnInput.FromRow.readerIndex))
      (ColumnInput.FromRow.registerIndex d)).set (Fin.castAdd 31 (Fin.natAdd (s + 2)
      ColumnInput.FromRow.selectionIndex)) (ColumnInput.FromRow.registerIndex d) = _
  simp only [template, initial, Data.banks_set_left, Data.banks_set_right,
    ColumnInput.FromRow.initial_set_selector]
  simp only [Data.banks_set_update, hf]
  rfl

/-- Updating a live register, such as the physical offset, preserves the column fields. -/
theorem template_set_left {r s : ℕ} (k w : ℕ) (c : Column r) (x : Data s) (i : Fin s) (v : ℕ) :
    (template k w c x).set (Fin.castAdd 31 (Fin.castAdd 30 (Fin.castAdd 2 i))) v =
      template k w c (x.set i v) := by
  simp only [template, initial, Data.banks_set_left]
  rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnReplay
