/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
public import CslibFrontier.Computability.WordRAM.LayoutColumns
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArenaForms

/-!
# Addresses of a labeled child graph

The persistent tables and the next free address are computed together.
For an interior shrinking step the starting address itself comes from
the end of the route tape.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression Geometry ShrinkVertexStep

variable {α : Type*} {A : Subsemiring (α → ℕ)}

open ForbiddenRows NativeNextLabels

/-- Addresses needed by a lookup in the next shrinking step. -/
structure GraphData (T : α → Tables) : Prop where
  /-- Vertex colors. -/
  colors : Word A fun x => (T x).colors
  /-- Tag offsets. -/
  offsets : Word A fun x => (T x).offsets
  /-- Arc targets. -/
  targets : Word A fun x => (T x).targets
  /-- Lane displacements. -/
  shifts : Word A fun x => (T x).shifts

/-- Allocate three dart arrays and then run the label layout. The base
need not come from a shrinking step. -/
theorem graphData (j : ℕ) {n base : α → ℕ} (hn : Word A n) (hb : Word A base) :
    let darts x := n x * 2 ^ j
    let graph x := NativeChildGraph.rawGraph (base x) (darts x)
    let labels x := (graph x).inverse + darts x
    GraphData (A := A) (fun x => (output (graph x) (n x) j (labels x)).toTables) ∧
      Word A (fun x => frontier (n x) j (labels x)) := by
  have d := hn.mul (Word.literal (2 ^ j))
  have shifts := hb.add d
  have labels := (shifts.add d).add d
  have colors := labels.add ((Word.literal 2).mul d)
  have offsets := colors.add hn
  exact ⟨⟨colors, offsets, hb, shifts⟩, (offsets.add hn).add (Word.literal _)⟩

/-- An interior step computes its next graph and free address from the
base count, volume and incoming address, without decoding the tail length. -/
theorem advanceGraph (j next : ℕ) {n tail base : α → ℕ} (hn : Word A n)
    (volume : Word A fun x => n x * 2 ^ shrinkBits next (tail x)) (hb : Word A base) :
    let nodes x := n x * 2 ^ tagBits (2 ^ j)
    let a x := arena (n x) j (shrinkBits next (tail x)) (2 ^ next) (base x)
    let darts x := nodes x * 2 ^ next
    let graph x := NativeChildGraph.rawGraph ((a x).routes + (a x).count) (darts x)
    let labels x := (graph x).inverse + darts x
    GraphData (A := A) (fun x => (output (graph x) (nodes x) next (labels x)).toTables) ∧
      Word A (fun x => TerminalArena.advanceBase (n x) j next (tail x) (base x)) := by
  have a := arenaData j (2 ^ next) volume hb
  exact graphData next (hn.mul (Word.literal (2 ^ tagBits (2 ^ j))))
    (Word.add a.routes a.count)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
