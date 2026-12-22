/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Algebra.Ring.Pi

/-!
# Private word counts from the block volume

`guessRows_scale` separates the initial multiplicity and the suffix lanes
from the shrinking history. `selectionCounts` recovers both private array lengths
by dividing the physical volume by one block's lane factor. When the number of base and suffix pairs
is already available, `selectionLengths_mem` computes both lengths in
any subsemiring without division.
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

private theorem selectionLengths (port suffix : ℕ) (js : List ℕ) (n edges : ℕ) :
    n * 2 ^ suffix * (guessRows port 0 js 1 * 8) = guessRows port suffix js n * 8 ∧
      n * 2 ^ suffix * (beforeRefresh js 1 * (2 ^ port * edges)) =
        beforeRefresh js n * 2 ^ suffix * (2 ^ port * edges) := by
  have g := guessRows_scale port suffix n js 1
  have r := beforeRefresh_scale js n 1
  rw [Nat.mul_one] at g r
  rw [g, r]
  constructor <;> ac_rfl

/-- Both lengths belong to the subsemiring if the function counting base
and suffix pairs belongs to it. Neither factor is needed separately. -/
theorem selectionLengths_mem {α : Type*} {A : Subsemiring (α → ℕ)}
    (port edges : ℕ) (js : List ℕ) {n suffix : α → ℕ}
    (pairs : (fun x => n x * 2 ^ suffix x) ∈ A) :
    (fun x => guessRows port (suffix x) js (n x) * 8) ∈ A ∧
      (fun x => beforeRefresh js (n x) * 2 ^ suffix x * (2 ^ port * edges)) ∈ A := by
  have h (x : α) := selectionLengths port (suffix x) js (n x) edges
  simp_rw [← fun x => (h x).1, ← fun x => (h x).2]
  exact ⟨A.mul_mem pairs (natCast_mem A _), A.mul_mem pairs (natCast_mem A _)⟩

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
  unfold copies
  rw [factor, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  exact selectionLengths port suffix js n edges

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
