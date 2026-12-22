/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockDimensions
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape

/-!
# Private tape lengths over a block iteration

`guessSize` and `indexSize` accumulate the two lengths in the order used
by the decoder. `selectionSize_le` bounds their sum independently of the
number of blocks once each block reduces the position count by at least half.
The layout bound `inputEnd_le` also includes a fixed number of public words per visit.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D) (r : ℕ)

/-- Shrinking words from the eight supply columns of each guessed row. -/
@[expose] def guessSize : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => guessRows T.port (T.inputLanes r k) T.degrees n * 8 +
      guessSize k (T.nextBases n)

/-- One raw index per incident port direction in every refresh region. -/
@[expose] def indexSize : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => T.nextBases n * 2 ^ T.inputLanes r k * Fintype.card D +
      indexSize k (T.nextBases n)

/-- A bound on the two private input tapes in terms of the initial number of positions. -/
theorem selectionSize_le {d : ℕ} (degree : ∀ j ∈ T.degrees, 2 ^ j ≤ d)
    (factor : 2 ≤ divisor T.degrees) (depth n : ℕ) :
    guessSize T r depth n + indexSize T r depth n ≤
      n * 2 ^ T.inputLanes r depth * (16 * d + Fintype.card D) := by
  induction depth generalizing n with
  | zero => simp [guessSize, indexSize]
  | succ k ih =>
    let suffix := T.inputLanes r k
    let volume := n * 2 ^ laneBits T.port suffix T.degrees
    let child := T.nextBases n * 2 ^ suffix
    have half : child * 2 ≤ volume :=
      (Nat.mul_le_mul_left child factor).trans_eq (T.positions_eq n suffix).symm
    have first : guessRows T.port suffix T.degrees n * 8 ≤ volume * (8 * d) := by
      apply (Nat.mul_le_mul_right 8 (guessRows_le T.port suffix n d T.degrees degree)).trans_eq
      dsimp only [volume]
      ac_rfl
    rw [guessSize, indexSize, BlockTables.inputLanes]
    have tail := ih (T.nextBases n)
    calc
      _ ≤ volume * (8 * d) + child * Fintype.card D +
          child * (16 * d + Fintype.card D) := by
        rw [Nat.add_add_add_comm]
        exact Nat.add_le_add (Nat.add_le_add_right first _) tail
      _ = volume * (8 * d) + child * 2 * (8 * d + Fintype.card D) := by ring
      _ ≤ volume * (8 * d) + volume * (8 * d + Fintype.card D) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ half) _
      _ = _ := by dsimp only [volume, suffix]; ring

/-- End of a contiguous layout of public schedule rows, shrinking guesses and raw indices. -/
@[expose] def inputEnd (base rowSize depth n : ℕ) :=
  base + rowSize * depth + guessSize T r depth n + indexSize T r depth n

/-- With a nonempty input, the combined layout including the schedule costs at most
one public row plus the private allowance per initial position. -/
theorem inputEnd_le {d : ℕ} (degree : ∀ j ∈ T.degrees, 2 ^ j ≤ d)
    (factor : 2 ≤ divisor T.degrees) (base rowSize depth : ℕ) {n : ℕ} (hn : 0 < n) :
    inputEnd T r base rowSize depth n ≤
      base + n * 2 ^ T.inputLanes r depth * (rowSize + (16 * d + Fintype.card D)) := by
  have visits : depth < n * 2 ^ T.inputLanes r depth := by
    induction depth generalizing n with
    | zero => exact Nat.mul_pos hn (Nat.two_pow_pos _)
    | succ k ih =>
      have smaller := ih (hn.trans_le (T.le_nextBases n))
      rw [BlockTables.inputLanes, T.positions_eq]
      exact lt_of_lt_of_le (by omega : k + 1 < T.nextBases n * 2 ^ T.inputLanes r k * 2)
        (Nat.mul_le_mul_left _ factor)
  rw [inputEnd, Nat.add_assoc, Nat.add_assoc, Nat.mul_add, Nat.mul_comm rowSize]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ visits.le)
    (selectionSize_le T r degree factor depth n)) _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
