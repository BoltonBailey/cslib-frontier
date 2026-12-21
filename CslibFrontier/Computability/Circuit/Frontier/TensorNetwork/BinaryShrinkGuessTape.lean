/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcGrouping
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRouting

/-!
# Space for the shrinking guess tape

At each level we store one row of eight supply lengths for each motif. Charge these
rows to the positions lost at that step. The resulting bound is independent of the
number of levels and of the layout choices.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry

/-- Number of eight-word rows needed by all shrinking levels, independent of the guesses. -/
def guessRows (port suffix : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j :: js, n =>
    ShrinkVertexStep.bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)) +
    guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))

/-- All levels together use at most the maximum degree times the initial position count. -/
theorem guessRows_le (port suffix n D : ℕ) (js : List ℕ) (degree : ∀ j ∈ js, 2 ^ j ≤ D) :
    guessRows port suffix js n ≤ D * (n * 2 ^ laneBits port suffix js) := by
  induction js generalizing n with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    let d := 2 ^ j
    let r := laneBits port suffix js
    let next := n * 2 ^ tagBits d
    let Q := next * 2 ^ r
    let ratio := 2 ^ (2 * d + 1) * d
    have old : n * 2 ^ laneBits port suffix (j :: js) = Q * ratio := shrink_positions n j r
    have bundles : ShrinkVertexStep.bundleCount n j r = d * Q := by
      dsimp [ShrinkVertexStep.bundleCount, Q, next, d]
      ac_rfl
    have reserve : 3 * quarter d + 1 ≤ ratio := by
      have pos : 0 < ratio := by unfold ratio d; positivity
      change 3 * (ratio / 4) + 1 ≤ ratio
      omega
    have tail := ih next (fun e he => degree e (List.mem_cons_of_mem j he))
    rw [guessRows, old, bundles]
    calc
      _ ≤ D * Q * (3 * quarter d) + D * Q :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Q (degree j (.head _)))) tail
      _ = D * Q * (3 * quarter d + 1) := (Nat.mul_succ ..).symm
      _ ≤ D * (Q * ratio) := (Nat.mul_le_mul_left (D * Q) reserve).trans_eq (Nat.mul_assoc ..)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
