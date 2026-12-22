/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Translating private tapes along an iteration

`selectionShift` moves the two arrays of a single block. The depth of each
block determines which extension of the terminal lane acts in `tapeShift`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- The private arrays of successive blocks, in execution order. -/
def IterationTape (r : ℕ) : ℕ → ℕ → Type
  | 0, _ => Unit
  | k + 1, n => B.SelectionTape n (B.inputLanes r k) × IterationTape r k (B.nextBases n)

/-- Translate shrinking rows above the port bits and refresh words by region. -/
def selectionShift {n r : ℕ} (t : BitString r) (w : B.SelectionTape n r) :
    B.SelectionTape n r :=
  (w.1 ∘ rowsPerm B.port r B.degrees n (RefreshNumbering.refreshLaneEmbed B.port r t),
    w.2 ∘ shiftNum t)

/-- A second translation restores both arrays of a block. -/
theorem selectionShift_involutive {n r : ℕ} (t : BitString r) :
    Function.Involutive (B.selectionShift (n := n) t) :=
  fun w => Prod.ext (funext fun i => congrArg w.1 (rowsPerm_involutive _ _ _ _ _ i))
    (funext fun y => congrArg w.2 (shiftNum_involutive t y))

/-- Translate each block by the terminal lane extended through all later blocks. -/
def tapeShift {r : ℕ} (s : BitString r) : (k n : ℕ) → B.IterationTape r k n → B.IterationTape r k n
  | 0, _, τ => τ
  | k + 1, _, τ => (B.selectionShift (B.iterationLaneEmbed r k s) τ.1, tapeShift s k _ τ.2)

/-- Translating twice restores the complete iteration tape. -/
theorem tapeShift_involutive {r : ℕ} (s : BitString r) :
    (k n : ℕ) → Function.Involutive (B.tapeShift s k n)
  | 0, _ => fun _ => rfl
  | k + 1, _ => fun τ => Prod.ext (B.selectionShift_involutive _ τ.1)
      (tapeShift_involutive s k _ τ.2)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
