/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDartSize
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena

/-!
# Paired dart bounds at the ranking workspace

`pairedDartEnvelope_le` accounts for both the storage before ranking and
the two dart passes. The rate is the actual envelope for one base with
empty suffix at address zero.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open NativePairedDarts

/-- The ranking offset and the two passes together fit the one-position rate. -/
theorem pairedDartEnvelope_le (n j r out base : ℕ) (pos : 0 < n) :
    wordEnvelope n j r out (arena n j r out base).rankBase ≤
      base + n * 2 ^ r * wordEnvelope 1 j 0 out (arena 1 j 0 out 0).rankBase := by
  have offset : (arena n j r out base).rankBase ≤
      base + n * 2 ^ r * (arena 1 j 0 out 0).rankBase := by
    have fixed := Nat.le_mul_of_pos_left 16 (Nat.mul_pos pos (Nat.two_pow_pos r))
    rw [← ArenaSetup.layout_eq, ← ArenaSetup.layout_eq]
    simp only [ArenaSetup.layout, pow_zero, Nat.one_mul, Nat.zero_add, Nat.mul_add]
    omega
  have split : wordEnvelope 1 j 0 out (arena 1 j 0 out 0).rankBase =
      (arena 1 j 0 out 0).rankBase + wordEnvelope 1 j 0 out 0 := by
    simp only [wordEnvelope, endAddress_eq, Nat.zero_add, Nat.add_assoc]
  apply (wordEnvelope_le n j r out _ pos).trans
  rw [split, Nat.mul_add, ← Nat.add_assoc]
  exact Nat.add_le_add_right offset _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
