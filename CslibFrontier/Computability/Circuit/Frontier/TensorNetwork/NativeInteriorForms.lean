/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeInteriorTransition
public import CslibFrontier.Computability.WordRAM.LayoutColumns
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkForms

/-!
# Extending a terminal register bank to an interior shrinking step

An interior child uses the same rankings and scatters as the terminal child,
then reconstructs its base graph and labels. The two additional banks read
the public dimensions and addresses, independently of the chosen layout bit.

## Main results

* `interiorBank` needs only the terminal bank and the child node count.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression

variable {α : Type*} {A : Subsemiring (α → ℕ)}

open Geometry ShrinkVertexStep ForbiddenRows NativeNextLabels

/-- With the child graph immediately after the route tape, the terminal
bank and the number of child nodes determine all interior registers. -/
theorem interiorBank (l h j next : ℕ) {n tail base : α → ℕ} (T : α → Tables) (flag : α → Bool)
    (count : Word A fun x => n x * 2 ^ tagBits (2 ^ j))
    (terminal : Columns A fun x => NativeTerminalChild.arenaRegs l h (n x) j
      (shrinkBits next (tail x)) (2 ^ next) (base x) (T x) (flag x)) :
    let a x := arena (n x) j (shrinkBits next (tail x)) (2 ^ next) (base x)
    let size x := n x * 2 ^ tagBits (2 ^ j)
    let graph x := NativeChildGraph.rawGraph ((a x).routes + (a x).count) (size x * 2 ^ next)
    Columns A fun x => NativeChildGraph.arenaRegs l h (n x) j next (tail x)
      (base x) (T x) (flag x) (graph x) := by
  intro a size graph
  -- The first dart numbering stores the lane span. The last scatter
  -- stores both the route tape length and its destination.
  let rank := NativeChildRankProducer.Registers
  let scatter (i : Fin 10) := Fin.natAdd (rank l + 14 + (rank h + 14)) (Fin.natAdd 10 i)
  have lanes : Word A fun x => 2 ^ shrinkBits next (tail x) := by
    have p := terminal (((Fin.natAdd (rank l) (4 : Fin 14)).castAdd (rank h + 14)).castAdd 20)
    simpa only [rank, NativeTerminalChild.arenaRegs, NativeChildDartTable.initial, Data.banks,
      Fin.addCases_left, Fin.addCases_right, NativeRankedAddresses.initial] using! p
  have routes : Word A fun x => (a x).routes := by
    simpa only [rank, scatter, NativeTerminalChild.arenaRegs, Data.banks, Fin.addCases_right,
      StridedScatter.initial] using! terminal (scatter 5)
  have arcs : Word A fun x => (a x).count := by
    simpa only [rank, scatter, NativeTerminalChild.arenaRegs, Data.banks, Fin.addCases_right,
      StridedScatter.initial] using! terminal (scatter 1)
  have darts := count.mul (Word.literal (2 ^ next))
  have targets := routes.add arcs
  have shifts := targets.add darts
  have link := routeBank (G := graph) next count lanes routes targets shifts
    (shifts.add darts)
  dsimp only [NativeChildGraph.arenaRegs, Data.banks]
  refine Columns.append (Columns.append terminal ?_) ?_
  · intro i
    simpa only [routeRegs, Data.banks, Fin.addCases_left] using link (i.castAdd 50)
  · intro i
    simpa only [routeRegs, Data.banks, Fin.addCases_right] using link (Fin.natAdd 14 i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
