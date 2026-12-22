/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeEndpointRows
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Register expressions for scanning child slot endpoints

The scan retains fifteen words from the owner query and adds the count
and scratch addresses of the slot traversal. No stored vertex or
descriptor is needed to form the bank.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression

variable {α : Type*} {A : Subsemiring (α → ℕ)}

open ShrinkVertexStep

/-- Both orientations of the endpoint scan use the graph addresses,
the lane span and the physical slot and descriptor layout. -/
theorem endpointBank (j : ℕ) (flag : Bool) (mem : α → ℕ → ℕ)
    {T : α → Tables} {r arcs slots desc base : α → ℕ}
    (colors : Word A fun x => (T x).colors) (offsets : Word A fun x => (T x).offsets)
    (targets : Word A fun x => (T x).targets) (shifts : Word A fun x => (T x).shifts)
    (lanes : Word A fun x => 2 ^ r x) (ha : Word A arcs)
    (hs : Word A slots) (hd : Word A desc) (hb : Word A base) :
    Columns A fun x => (NativeEndpointRows.initial (T x) j (r x) flag (arcs x)
      (slots x) (desc x) (base x) (mem x)).regs := by
  have span : Word A fun x => 2 ^ shrinkBits j (r x) := by
    simp only [shrinkBits, pow_add]
    exact (Word.literal _).mul ((Word.literal _).mul ((Word.literal _).mul lanes))
  have query : Columns A fun x => (NativeOwner.queryInitial (T x) j (r x) flag 0 (mem x)).regs := by
    dsimp only [NativeOwner.queryInitial]
    refine Columns.update _ (Columns.update _ ?_ (Word.literal _)) (Word.literal _)
    repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons
  dsimp only [NativeEndpointRows.initial]
  refine Columns.append (Columns.constant _) (Columns.append (fun i => query (i.castAdd 3)) ?_)
  repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
