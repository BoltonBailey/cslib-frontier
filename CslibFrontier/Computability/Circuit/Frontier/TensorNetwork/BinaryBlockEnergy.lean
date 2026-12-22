/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockTables
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockDimensions

/-!
# The energy charge of one shrinking and refresh block

The port refresh scales the additive charge of every shrinking step.
Its own charge uses the smaller position count just before refresh.
Both contributions can be charged to the original squared position count.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- Additive charge per squared input position after the two estimates are combined. -/
def charge : ℝ := B.refreshFactor * B.degrees.length * B.shrinkCharge + B.portCharge

/-- A block retains at most one quarter of its input energy plus its position charge.
Only the two numerical conditions on the multipliers are needed. -/
theorem block_energy {n r : ℕ} {E mid last : ℝ}
    (nonneg : 0 ≤ B.refreshFactor)
    (quarter : B.refreshFactor * B.shrinkRate ^ B.degrees.length ≤ 1 / 4)
    (he : 0 ≤ E)
    (shr : mid ≤ B.shrinkRate ^ B.degrees.length * E +
      B.degrees.length * B.shrinkCharge * ((n * 2 ^ laneBits B.port r B.degrees : ℕ) : ℝ) ^ 2)
    (ref : last ≤ B.refreshFactor * mid + B.portCharge *
      ((beforeRefresh B.degrees n : ℝ) * 2 ^ (B.port + r)) ^ 2) :
    last ≤ E / 4 + B.charge * ((n * 2 ^ laneBits B.port r B.degrees : ℕ) : ℝ) ^ 2 := by
  have positions : beforeRefresh B.degrees n * 2 ^ (B.port + r) ≤
      n * 2 ^ laneBits B.port r B.degrees := by
    rw [B.positions_eq, ← refresh_positions]
    exact Nat.le_mul_of_pos_right _ (divisor_pos B.degrees)
  have count : (beforeRefresh B.degrees n : ℝ) * 2 ^ (B.port + r) ≤
      ((n * 2 ^ laneBits B.port r B.degrees : ℕ) : ℝ) := by exact_mod_cast positions
  have a := mul_le_mul_of_nonneg_left shr nonneg
  have b := mul_le_mul_of_nonneg_right quarter he
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) count 2)
    (Nat.cast_nonneg B.portCharge)
  unfold charge
  linarith only [a, b, c, ref]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
