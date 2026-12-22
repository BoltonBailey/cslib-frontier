/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePackingSchedule
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionCounts

/-!
# Register rows computed from the position count

## Main definitions

* `volumeRows` generates the packing schedule using a single nonincreasing volume.

## Main results

* `volumeRows_eq` identifies every register with the public packing schedule.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput

/-- Generate both banks using only the number of positions and fixed table constants.
The three input cursors advance in bits, shrinking words and refresh words respectively. -/
@[expose] def volumeRows (growth block ug ur divisor : ℕ) :
    (k : ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → Fin k → Fin 28 → ℕ :=
  rowsFrom growth fun _ volume =>
    { guessWords := volume / block * ug
      indexWords := volume / block * ur
      nextState := volume / divisor }

/-- The block divisor updates the position count and a separate fixed lane factor
recovers both private lengths, including for schedules with zero base vertices. -/
theorem volumeRows_eq {K D : Type} [Fintype D] (T : BlockTables K D)
    (growth r k n W src g raw : ℕ) :
    volumeRows growth (2 ^ laneBits T.port 0 T.degrees) (guessRows T.port 0 T.degrees 1 * 8)
        (T.nextBases 1 * Fintype.card D) (divisor T.degrees)
        k (n * 2 ^ T.inputLanes r k) W src g raw =
      rows T growth r k n W src g raw := by
  induction k generalizing n W src g raw with
  | zero => rfl
  | succ k ih =>
    let s := T.inputLanes r k
    let volume := n * 2 ^ laneBits T.port s T.degrees
    let copies := volume / 2 ^ laneBits T.port 0 T.degrees
    have smaller : volume / divisor T.degrees = T.nextBases n * 2 ^ s := by
      unfold volume
      rw [T.positions_eq, Nat.mul_div_cancel _ (divisor_pos _)]
    obtain ⟨guesses, indices⟩ := selectionCounts T.port s T.degrees n (Fintype.card D)
    have refresh : copies * (T.nextBases 1 * Fintype.card D) =
        T.nextBases n * 2 ^ s * Fintype.card D := by
      unfold BlockTables.nextBases
      dsimp only [copies, volume]
      rw [Nat.mul_assoc (beforeRefresh _ 1), indices]
      ac_rfl
    rw [volumeRows, rows, rowsFrom, rowsFrom, BlockTables.inputLanes]
    erw [guesses, refresh, smaller]
    dsimp only [s]
    exact congrArg (Fin.cons _) (ih _ _ _ _ _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput
