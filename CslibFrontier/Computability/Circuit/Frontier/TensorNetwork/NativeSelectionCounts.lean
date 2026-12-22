/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory

/-!
# Private word counts from the block volume

`guessRows_scale` separates the initial multiplicity and the suffix lanes
from the shrinking history. `selectionCounts` recovers both private array lengths
by dividing the physical volume by one block's lane factor.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep

/-- Scaling the initial bases and adding suffix lanes replicates every shrinking row. -/
theorem guessRows_scale (port r u : ℕ) (js : List ℕ) (n : ℕ) :
    guessRows port r js (u * n) = (u * 2 ^ r) * guessRows port 0 js n := by
  induction js generalizing n with
  | nil => simp [guessRows]
  | cons j js ih =>
    simp only [guessRows, bundleCount, Nat.mul_assoc u n, ih, laneBits_eq port r js, pow_add]
    ring

/-- The two private array lengths are fixed multiples of the same volume quotient. -/
theorem selectionCounts (port suffix : ℕ) (js : List ℕ) (n edges : ℕ) :
    let volume := n * 2 ^ laneBits port suffix js
    let copies := volume / 2 ^ laneBits port 0 js
    copies * (guessRows port 0 js 1 * 8) = guessRows port suffix js n * 8 ∧
      copies * (beforeRefresh js 1 * (2 ^ port * edges)) =
        beforeRefresh js n * 2 ^ suffix * (2 ^ port * edges) := by
  intro volume copies
  have factor : volume = n * 2 ^ suffix * 2 ^ laneBits port 0 js := by
    unfold volume
    rw [laneBits_eq port suffix, pow_add]
    ac_rfl
  have g := guessRows_scale port suffix n js 1
  have r := beforeRefresh_scale js n 1
  rw [Nat.mul_one] at g r
  unfold copies
  rw [factor, Nat.mul_div_cancel _ (Nat.two_pow_pos _), g, r]
  constructor <;> ac_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
