/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockTables

/-!
# Dimensions of repeated binary blocks

`nextBases` counts bases after shrinking and incorporating the port bits. The exact
position identity `positions_eq` accounts for the surviving suffix. For repeated
blocks, `inputLanes` works backwards from that suffix while `outputBases` works
forwards from the initial count. The latter grows by a fixed factor per block.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- Number of bases after the final port bits have been incorporated. -/
def nextBases (n : ℕ) := beforeRefresh B.degrees n * 2 ^ B.port

/-- The number of bases scales linearly with the initial count. -/
theorem nextBases_eq_mul_one (n : ℕ) : B.nextBases n = n * B.nextBases 1 := by
  have h := beforeRefresh_scale B.degrees n 1
  rw [Nat.mul_one] at h
  rw [nextBases, h, Nat.mul_assoc, nextBases]

/-- Shrinking and port refresh can only increase the number of bases. -/
theorem le_nextBases (n : ℕ) : n ≤ B.nextBases n := by
  suffices h : n ≤ beforeRefresh B.degrees n from
    h.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  induction B.degrees generalizing n with
  | nil => exact le_rfl
  | cons j js ih => exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (ih _)

/-- The position count divides exactly by the physical block divisor. -/
theorem positions_eq (n r : ℕ) : n * 2 ^ laneBits B.port r B.degrees =
    (B.nextBases n * 2 ^ r) * divisor B.degrees := by
  simpa only [finalBases_eq, nextBases] using block_positions n B.port r B.degrees

/-- If a block has divisor at least two, its output occupies at most
half of its input positions, including the surviving suffix. -/
theorem twice_output_le (factor : 2 ≤ divisor B.degrees) (n r : ℕ) :
    B.nextBases n * 2 ^ r * 2 ≤ n * 2 ^ laneBits B.port r B.degrees :=
  (Nat.mul_le_mul_left _ factor).trans_eq (B.positions_eq n r).symm

/-- Lane bits needed for a specified number of blocks and a terminal suffix. -/
def inputLanes (r : ℕ) : ℕ → ℕ
  | 0 => r
  | t + 1 => laneBits B.port (inputLanes r t) B.degrees

/-- Each block consumes the same number of lane bits. -/
theorem inputLanes_eq (r t : ℕ) :
    B.inputLanes r t = t * laneBits B.port 0 B.degrees + r := by
  induction t with
  | zero => simp [inputLanes]
  | succ t ih => rw [inputLanes, laneBits_eq, ih, Nat.succ_mul]; omega

/-- A prefix starts with the lane bits for all of the remaining visits. -/
theorem inputLanes_add (r rest prefixLen : ℕ) :
    B.inputLanes r (rest + prefixLen) = B.inputLanes (B.inputLanes r rest) prefixLen := by
  induction prefixLen with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc, inputLanes, ih, inputLanes]

/-- Every block consumes at least one lane bit, so on a nonempty input
the number of visits is strictly smaller than the initial position count. -/
theorem depth_lt_volume (r depth : ℕ) {n : ℕ} (hn : 0 < n) :
    depth < n * 2 ^ B.inputLanes r depth := by
  have bits : 0 < laneBits B.port 0 B.degrees := by
    cases h : B.degrees with
    | cons j js => rw [laneBits]; omega
    | nil =>
      rw [laneBits, Nat.add_zero]
      by_contra! zero
      have size : 2 ^ B.degrees.headD B.port = 1 := by
        simp [h, Nat.eq_zero_of_le_zero zero]
      have same : B.slots (.inl ()) = B.slots (.inr (.inl B.slot₀)) := by
        apply Fin.ext
        omega
      cases B.slots.injective same
  have lanes : depth ≤ B.inputLanes r depth := by
    rw [B.inputLanes_eq]
    exact (Nat.le_mul_of_pos_right _ bits).trans (Nat.le_add_right ..)
  exact (lanes.trans_lt Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_left _ hn)

/-- Base count after a specified number of complete blocks. -/
def outputBases : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => outputBases t (B.nextBases n)

/-- Each block multiplies the base count by the same factor. -/
theorem outputBases_eq_mul_pow (t n : ℕ) : B.outputBases t n = n * B.nextBases 1 ^ t := by
  induction t generalizing n with
  | zero => simp [outputBases]
  | succ t ih => rw [outputBases, ih, B.nextBases_eq_mul_one n, Nat.mul_assoc, pow_succ']

/-- Iterating blocks preserves the initial lower bound on the base count. -/
theorem le_outputBases (t n : ℕ) : n ≤ B.outputBases t n := by
  rw [B.outputBases_eq_mul_pow]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (B.le_nextBases 1))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
