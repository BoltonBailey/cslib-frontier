/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionSize

/-!
# Dimensions at an arbitrary block boundary

After a prefix the remaining base count is determined by the prefix alone.
The prefix uses the entire input lane of the suffix as its terminal lane.
This gives exact lengths for advancing both private cursors.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D) (r : ℕ)

/-- The volume at the split times the prefix divisor recovers the input volume. -/
theorem volume_split (prefixLen rest n : ℕ) :
    n * 2 ^ T.inputLanes r (rest + prefixLen) =
      T.outputBases prefixLen n * 2 ^ T.inputLanes r rest * divisor T.degrees ^ prefixLen := by
  induction prefixLen generalizing n with
  | zero => simp [BlockTables.outputBases]
  | succ i ih =>
    rw [← Nat.add_assoc, BlockTables.inputLanes, T.positions_eq, ih,
      BlockTables.outputBases, pow_succ, Nat.mul_assoc]

/-- Exact private lengths on both sides of the same split. Neither side has to be nonempty. -/
theorem selectionSizes_split (prefixLen rest n : ℕ) :
    let lanes := T.inputLanes r rest
    let nodes := T.outputBases prefixLen n
    guessSize T r (rest + prefixLen) n =
        guessSize T lanes prefixLen n + guessSize T r rest nodes ∧
      indexSize T r (rest + prefixLen) n =
        indexSize T lanes prefixLen n + indexSize T r rest nodes := by
  induction prefixLen generalizing n with
  | zero => simp [guessSize, indexSize, BlockTables.outputBases]
  | succ i ih =>
    have lanes : T.inputLanes r (rest + i) = T.inputLanes (T.inputLanes r rest) i := by
      rw [Nat.add_comm rest i]
      simp only [T.inputLanes_eq, Nat.add_mul, Nat.add_assoc]
    obtain ⟨g, z⟩ := ih (T.nextBases n)
    rw [← Nat.add_assoc]
    simp only [guessSize, indexSize, BlockTables.outputBases,
      Nat.add_assoc]
    erw [g, z, lanes]
    exact ⟨rfl, rfl⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
