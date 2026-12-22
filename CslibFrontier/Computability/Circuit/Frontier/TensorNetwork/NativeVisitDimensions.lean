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
`selectionSizes_step` identifies the two increments at a particular visit.
`selectionRanges` bounds the resulting tape intervals by the full reservations.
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
    obtain ⟨g, z⟩ := ih (T.nextBases n)
    rw [← Nat.add_assoc]
    simp only [guessSize, indexSize, BlockTables.outputBases,
      Nat.add_assoc]
    erw [g, z, T.inputLanes_add r rest i]
    exact ⟨rfl, rfl⟩

/-- Appending a single visit to a prefix advances each private cursor
by the corresponding part of that visit. Here `r` is the suffix after it. -/
theorem selectionSizes_step (prefixLen n : ℕ) :
    let lanes := T.inputLanes r 1
    let nodes := T.outputBases prefixLen n
    guessSize T r (prefixLen + 1) n = guessSize T lanes prefixLen n +
        guessRows T.port r T.degrees nodes * 8 ∧
      indexSize T r (prefixLen + 1) n = indexSize T lanes prefixLen n +
        T.nextBases nodes * 2 ^ r * Fintype.card D := by
  simpa only [Nat.one_add, guessSize, indexSize, BlockTables.inputLanes, Nat.add_zero] using
    selectionSizes_split T r prefixLen 1 n

/-- After any prefix, both tapes contain the entire current visit up to
their respective ends. Offsets are relative to the two original starts. -/
theorem selectionRanges (prefixLen rest n : ℕ) :
    let s := T.inputLanes r rest
    let lanes := T.inputLanes r (rest + 1)
    let nodes := T.outputBases prefixLen n
    let depth := rest + (prefixLen + 1)
    guessSize T lanes prefixLen n + guessRows T.port s T.degrees nodes * 8 ≤
        guessSize T r depth n ∧
      indexSize T lanes prefixLen n + T.nextBases nodes * 2 ^ s * Fintype.card D ≤
        indexSize T r depth n := by
  intro s lanes nodes depth
  obtain ⟨g, i⟩ := selectionSizes_split T r (prefixLen + 1) rest n
  obtain ⟨stepG, stepI⟩ := selectionSizes_step T s prefixLen n
  have eq : lanes = T.inputLanes s 1 := T.inputLanes_add r rest 1
  unfold depth
  rw [g, i, eq, ← stepG, ← stepI]
  exact ⟨Nat.le_add_right .., Nat.le_add_right ..⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
