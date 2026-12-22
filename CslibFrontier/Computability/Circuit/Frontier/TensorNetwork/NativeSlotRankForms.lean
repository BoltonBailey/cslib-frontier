/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGatheredSlotRanks
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Register expressions for ranking gathered child slots

The comparison needs both lane spans, the arc count and a bound on
the slot keys. The original lane span suffices to compute all of them
from the node count and fixed parameters.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression Geometry ShrinkVertexStep

variable {α : Type*} {A : Subsemiring (α → ℕ)}

/-- The key writer and grouped ranking pass use only the two counts,
the lane span and the four supplied array addresses. -/
theorem slotRankBank (j out : ℕ) (mem : α → ℕ → ℕ)
    {n r count slots desc ord key : α → ℕ}
    (hn : Word A n) (lanes : Word A fun x => 2 ^ r x) (hc : Word A count)
    (hs : Word A slots) (hd : Word A desc) (ho : Word A ord) (hk : Word A key) :
    Columns A fun x => (NativeGatheredSlotRanks.initial (n x) j (r x) out (count x) (slots x)
      (desc x) (ord x) (key x) (mem x)).regs := by
  have span : Word A fun x => 2 ^ shrinkBits j (r x) := by
    simp only [shrinkBits, pow_add]
    exact (Word.literal _).mul ((Word.literal _).mul ((Word.literal _).mul lanes))
  have arcs := (hn.mul (Word.literal (2 ^ j))).mul span
  have bound := ((Word.literal 8).mul arcs).mul (Word.literal out)
  have dst := hk.add ((Word.literal 2).mul hc)
  dsimp only [NativeGatheredSlotRanks.initial, Data.banks, NativeChildSlotKeyRows.initial,
    NativeChildSlotKeyRow.initial, NativeChildSlotComparison.initial, GroupedRanks.initial]
  refine Columns.append (Columns.append (Columns.append ?_ ?_) ?_) ?_ <;>
    repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
