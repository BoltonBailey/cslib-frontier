/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeySort
public import CslibFrontier.Computability.WordRAM.LayoutColumns
import Mathlib.Tactic.FinCases

/-!
# Register expressions for a native counting sort after a key scan

Both shrinking arc grouping and child endpoint ranking append the same
counting sort controls to different scan programs. The scan register count
and the scratch register count are independent.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression

variable {α : Type*} {A : Subsemiring (α → ℕ)}

/-- Extend a scan bank by the counting sort arguments, the repeated frontier
and zero scratch. Only the two lengths and the record base are needed. -/
theorem sortBank (k : ℕ) {R : ℕ} {src dst base : α → ℕ} {start : α → Data R}
    (hs : Word A src) (hd : Word A dst) (hb : Word A base)
    (args : Columns A fun x => (start x).regs) :
    Columns A fun x => (NativeKeySort.initial k (src x) (dst x) (base x) (start x)).regs := by
  dsimp only [NativeKeySort.initial]
  refine Columns.append args (Columns.append (Columns.snoc ?_ hb) (Columns.constant _))
  intro i
  fin_cases i
  · exact hd
  · exact hs
  · exact Word.literal 2
  · exact Word.literal 0
  · exact hb

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
