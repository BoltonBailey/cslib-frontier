/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWorkspace
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmissionForms
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Public registers for the port table handoff

## Main results

* `portBank` computes all 93 registers of the port installer, shape scan
  and indexed writer from the two tape addresses, index address, region
  count and number of suffix lanes per base vertex.

The shape scan and the writer share the scratch layout. Only the two
template destinations vary in the installer.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression RefreshNumbering

variable {α : Type*} {A : Subsemiring (α → ℕ)}

/-- Both template destinations and the subsequent register banks belong
to the same arithmetic as the incoming addresses and dimensions. -/
theorem portBank
    (p d edges B s external : ℕ) (mem : α → ℕ → ℕ)
    {n r widths routes raw : α → ℕ}
    (regions : Word A fun x => n x * 2 ^ r x) (lanes : Word A fun x => 2 ^ r x)
    (hw : Word A widths) (hr : Word A routes) (hi : Word A raw) :
    let a x := workspace (widths x) (routes x) (n x) p (r x) d edges (raw x)
    Columns A fun x => (NativePortTables.handoffInitial (a x).arrays (a x).maxima
      (a x).inputs (n x) p (r x) d edges B s external (mem x)).regs := by
  intro a
  have h := refreshOutputs p d edges widths raw regions hr
  dsimp only [NativePortTables.handoffInitial, NativeShape.handoffInitial, Data.banks]
  refine Columns.append ?_ (Columns.append ?_
    (indexedWriterBank p d edges s external mem regions lanes hw hr hi))
  · have wt := h.widthTemplate
    have rt := h.routeTemplate
    dsimp only [NativePortTables.initial, Row.initial, Data.banks]
    refine Columns.append (Columns.append (Columns.constant _) ?_)
      (Columns.append (Columns.constant _) ?_) <;>
      repeat' first | assumption | apply Columns.constant | apply Columns.cons
  · exact shapeBank (T := fun x => NativeShape.scanArrays (a x).arrays (a x).maxima)
      p B s mem regions lanes hw hr h.maxima h.copies

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
