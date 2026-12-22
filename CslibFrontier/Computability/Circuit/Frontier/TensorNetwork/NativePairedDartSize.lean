/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable

/-!
# A word bound for both dart passes

`endAddress_eq` gives the exact scratch cost of the departure and arrival
passes. `wordEnvelope_le` bounds the scratch addresses and comparison
parameters using one coefficient per base and suffix pair.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePairedDarts

open Geometry ShrinkVertexStep NativeChildDartTable

/-- First address past the arrival table when its pass follows the departure table. -/
@[expose] def endAddress (base positions arcs : ℕ) : ℕ :=
  dartBase (dartBase base positions arcs + arcs) positions arcs + arcs

/-- Both passes together use sixteen words per arc, two per position and two extra cells. -/
theorem endAddress_eq (base positions arcs : ℕ) :
    endAddress base positions arcs = base + 16 * arcs + 2 * positions + 2 := by
  simp only [endAddress, dartBase, NativeChildRankProducer.rankBase]
  omega

/-- A common upper bound on the arena end, child degree, old arc count, lane span
and the comparison keys of a shrinking step. -/
@[expose] def wordEnvelope (n j r out base : ℕ) : ℕ :=
  let nodes := n * 2 ^ tagBits (2 ^ j)
  endAddress base (nodes * 2 ^ r) (nodes * out * 2 ^ r) + out +
    arcCount n j r + 2 ^ shrinkBits j r + 9 * arcCount n j r * out

/-- With at least one base, the single-base, empty-suffix envelope bounds the cost per
base and suffix pair. The starting address contributes only once. -/
theorem wordEnvelope_le (n j r out base : ℕ) (pos : 0 < n) :
    wordEnvelope n j r out base ≤ base + n * 2 ^ r * wordEnvelope 1 j 0 out 0 := by
  have bits : shrinkBits j r = shrinkBits j 0 + r := by simp [shrinkBits, Nat.add_assoc]
  have pow : 2 ^ shrinkBits j r = 2 ^ shrinkBits j 0 * 2 ^ r := by rw [bits, pow_add]
  have lanes : 2 ^ r ≤ n * 2 ^ r := Nat.le_mul_of_pos_left _ pos
  have fixed := Nat.le_mul_of_pos_left (2 + out) (Nat.mul_pos pos (Nat.two_pow_pos r))
  have span := Nat.mul_le_mul_left (2 ^ shrinkBits j 0) lanes
  simp only [wordEnvelope, endAddress_eq, arcCount, pow, pow_zero, Nat.mul_one]
  calc
    _ ≤ base + 16 * (n * 2 ^ tagBits (2 ^ j) * out * 2 ^ r) +
        2 * (n * 2 ^ tagBits (2 ^ j) * 2 ^ r) + n * 2 ^ r * (2 + out) +
        n * 2 ^ j * (2 ^ shrinkBits j 0 * 2 ^ r) + 2 ^ shrinkBits j 0 * (n * 2 ^ r) +
        9 * (n * 2 ^ j * (2 ^ shrinkBits j 0 * 2 ^ r)) * out := by omega
    _ = _ := by ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePairedDarts
