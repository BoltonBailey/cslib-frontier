/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCursorForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkedWorkspace
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionCounts
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkedForms

/-!
# Advancing the public registers across a block link

A decision row uses fourteen public words. The next row keeps the loop counter,
the shape table and the terminal suffix. It advances the two private tape pointers,
installs the refreshed graph and moves past the current row.

## Main results

* `advanceBank` gives layout expressions for all fourteen successor registers.
  The caller chooses the depth expression for the suffix of this block.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit

open WordRAM LayoutExpression TerminalArena ForbiddenRows RegisterForms

/-- Public data at one visit of the decision row writer. -/
structure State where
  /-- Current number of base vertices. -/
  n : ℕ
  /-- Terminal suffix in bits. -/
  suffix : ℕ
  /-- Countdown controlled by the outer loop. -/
  remaining : ℕ
  /-- Graph, workspace and input addresses. -/
  cursor : Cursor
  /-- First unread refresh index. -/
  raw : ℕ
  /-- Shape table address. -/
  shapes : ℕ
  /-- Address of this row. -/
  address : ℕ

/-- Register order, with the countdown in register 1 and the row address in 12. -/
@[expose] def inputs (s : State) : Fin 14 → ℕ :=
  ![s.n, s.remaining, s.shapes, s.cursor.base, s.cursor.widths, s.cursor.guesses,
    s.cursor.widthBound, s.cursor.graph.colors, s.cursor.graph.offsets,
    s.cursor.graph.targets, s.cursor.graph.shifts, s.raw, s.address, s.suffix]

/-- Advance over a nonempty block with first degree exponent `j` and remaining
exponents `js`. The outgoing graph begins after the restored route tape. -/
@[expose] def advance (p j next edges factor stride : ℕ) (js : List ℕ) (s : State)
    (depth : ℕ) : State :=
  let r := depth * laneBits p 0 (j :: js) + s.suffix
  let a := finalArena p r js s.n j s.cursor.base
  let mid := beforeRefresh (j :: js) s.n
  let work := workspace a.widths a.routes mid p r (2 ^ next) edges 0
  let count := mid * 2 ^ p
  let graph := work.arrays.routes.route + count * 2 ^ next * 2 ^ r
  let guesses := s.cursor.guesses + guessRows p r (j :: js) s.n * 8
  { s with
    n := count
    cursor := entryCursor count next graph work.arrays.widths.width guesses
      (factor * (s.cursor.widthBound + 1))
    raw := s.raw + mid * 2 ^ r * (2 ^ p * edges)
    address := s.address + stride }

/-- All register expressions use the old input bank. No tape contents are read. -/
theorem advanceBank (p j next edges factor stride : ℕ) (js : List ℕ)
    {depth : State → ℕ} (height : Scalar inputs depth) :
    Bank inputs (fun s => inputs (advance p j next edges factor stride js s (depth s))) := by
  let r (s : State) := depth s * laneBits p 0 (j :: js) + s.suffix
  have read (i : Fin 14) := Scalar.input (env := inputs) i
  have n : Scalar inputs State.n := read 0
  have base : Scalar inputs fun s => s.cursor.base := read 3
  have depthBits : Scalar inputs r := (height.mul (Scalar.literal _)).add (read 13)
  have volume := n.mul depthBits.pow2
  obtain ⟨count, refresh, graph, frontier⟩ := linkedData (A := scalars inputs)
    p j next edges js (fun _ => 0) (n := State.n) (r := r) (base := fun s => s.cursor.base)
    n volume base
  obtain ⟨guesses, indices⟩ := selectionLengths_mem (A := scalars inputs)
    p edges (j :: js) (n := State.n) (suffix := r) volume
  have cap := (Scalar.literal factor).mul ((read 6).add (Scalar.literal 1))
  have row := (read 12).add (Scalar.literal stride)
  have guess := (read 5).add guesses
  have raw := (read 11).add indices
  have empty : Bank inputs (fun _ => (![] : Fin 0 → ℕ)) := Bank.constant _
  exact Bank.cons count <| Bank.cons (read 1) <| Bank.cons (read 2) <|
    Bank.cons frontier <| Bank.cons refresh.width <| Bank.cons guess <| Bank.cons cap <|
    Bank.cons graph.colors <| Bank.cons graph.offsets <| Bank.cons graph.targets <|
    Bank.cons graph.shifts <| Bank.cons raw <| Bank.cons row <| Bank.cons (read 13) empty

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit
