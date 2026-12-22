/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeEndpointForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSortForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotRankForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDartAddressForms

/-!
# Register expressions for a complete child dart pass

## Main results

* `dartBank` computes the registers for either orientation from the graph
  addresses, the lane span and the sizes and locations of the input arrays.

The endpoint scan feeds the counting sort. Its work area determines the
order and key arrays for ranking, followed by the final numbered darts.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression

variable {α : Type*} {A : Subsemiring (α → ℕ)}

/-- Initialize the endpoint scan, sort, ranking and dart numbering together.
The graph contents and intermediate ranks need no expressions. -/
theorem dartBank
    (k j out : ℕ) (flag : Bool) (mem : α → ℕ → ℕ) {T : α → Tables}
    {n r positions arcs slots desc base : α → ℕ} (hg : GraphData (A := A) T)
    (hn : Word A n) (lanes : Word A fun x => 2 ^ r x) (hp : Word A positions)
    (ha : Word A arcs) (hs : Word A slots) (hd : Word A desc) (hb : Word A base) :
    Columns A fun x => (NativeChildDartTable.initial k (n x) j (r x) out (positions x) (arcs x)
      (slots x) (desc x) (base x) (T x) flag (mem x)).regs := by
  have scan := endpointBank j flag mem hg.colors hg.offsets hg.targets hg.shifts lanes ha hs hd hb
  have pair := (Word.literal 2).mul ha
  have endPos := (hb.add pair).add hp
  dsimp only [NativeChildDartTable.initial, Data.banks, NativeChildRankProducer.initial]
  exact Columns.append (Columns.append (sortBank k ha hp hb scan)
    (slotRankBank j out mem hn lanes ha hs hd (endPos.add (Word.literal 1))
      ((endPos.add pair).add (Word.literal 1)))) (dartNumberBank out mem hb hp ha lanes)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
