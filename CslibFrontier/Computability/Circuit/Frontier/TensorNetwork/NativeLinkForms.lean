/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextBlockLabels
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Register expressions for graph links

## Main results

* `labelBank` covers the incidence, color and offset initializers.
* `routeBank` adds the routing pass in front of these three banks.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression ForbiddenRows NativeNextLabels

variable {α : Type*} {A : Subsemiring (α → ℕ)} {G : α → Arrays} {n : α → ℕ}

/-- Owner labeling uses only the three graph addresses, the node count and
the start of its own workspace. Input color and offset pointers are ignored. -/
theorem labelBank (j : ℕ) {base : α → ℕ} (mem : α → ℕ → ℕ)
    (nodes : Word A n) (start : Word A base)
    (targets : Word A fun x => (G x).targets) (shifts : Word A fun x => (G x).shifts)
    (inverse : Word A fun x => (G x).inverse) :
    Columns A (fun x => (initial (G x) (n x) j (base x) (mem x)).regs) := by
  have darts := nodes.mul (Word.literal (2 ^ j))
  have colors := start.add ((Word.literal 2).mul darts)
  have offsets := colors.add nodes
  have scratch := offsets.add nodes
  dsimp only [initial, Data.banks, NativeIncidences.initial, NativeBaseColors.initial,
    NativeOffsets.initial, coloring, scratchBase, output, labelBase]
  refine Columns.append ?_ (Columns.append ?_ ?_) <;>
    repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons

/-- The routed link also needs the route pointer and the number of lanes per
dart. No expression for the logarithm of this lane count is needed. -/
theorem routeBank (j : ℕ) {r routes : α → ℕ} (nodes : Word A n)
    (lanes : Word A fun x => 2 ^ shrinkBits j (r x)) (tape : Word A routes)
    (targets : Word A fun x => (G x).targets) (shifts : Word A fun x => (G x).shifts)
    (inverse : Word A fun x => (G x).inverse) :
    Columns A (fun x => routeRegs (G x) (n x) j (r x) (routes x)) := by
  have darts := nodes.mul (Word.literal (2 ^ j))
  dsimp only [routeRegs, Data.banks]
  refine Columns.append ?_ (labelBank j (fun _ => 0) nodes (inverse.add darts)
    targets shifts inverse)
  dsimp only [NativeRoutedBase.initial]
  repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
