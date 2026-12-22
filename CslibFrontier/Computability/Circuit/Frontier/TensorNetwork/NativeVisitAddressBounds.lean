/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockDimensions

/-!
# Workspace bounds at block boundaries

A visit advances the free address by at most a fixed number of words per
base and suffix assignment. Retaining space for the remaining volume
makes the bound compositional across arbitrary prefixes.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D)
  (advance : ℕ → ℕ → ℕ → ℕ) (r : ℕ)

/-- First free address after a prefix of visits. The allocator receives
the current base count, suffix length and first free address. -/
@[expose] def visitBase : ℕ → ℕ → ℕ → ℕ
  | 0, _, base => base
  | k + 1, n, base => visitBase k (T.nextBases n) (advance n (T.inputLanes r k) base)

/-- Continue an arbitrary allocation from the exact boundary after a prefix.
The suffix starts with the prefix's output bases and first free word. -/
theorem visitBase_split (prefixLen rest n base : ℕ) :
    visitBase T advance r (rest + prefixLen) n base =
      visitBase T advance r rest (T.outputBases prefixLen n)
        (visitBase T advance (T.inputLanes r rest) prefixLen n base) := by
  induction prefixLen generalizing n base with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc, visitBase, ih, T.inputLanes_add r rest i]
    rfl

/-- With an allocator that never moves backwards, the final address covers
the workspace after any prefix. No monotonicity in the allocator inputs is required. -/
theorem visitBase_prefix_le (grows : ∀ n s b, b ≤ advance n s b)
    (prefixLen rest n base : ℕ) :
    visitBase T advance (T.inputLanes r rest) prefixLen n base ≤
      visitBase T advance r (rest + prefixLen) n base := by
  have lower (k m b : ℕ) : b ≤ visitBase T advance r k m b := by
    induction k generalizing m b with
    | zero => exact le_rfl
    | succ k ih => exact (grows m (T.inputLanes r k) b).trans (ih _ _)
  rw [visitBase_split]
  exact lower ..

/-- At every boundary the workspace used so far plus the remaining
volume in allocation units fits the initial volume budget.
For a prefix of a longer schedule, take `r` to be the lanes of its remainder. -/
theorem visitBase_le {unit : ℕ}
    (step : ∀ n s b, 0 < n → advance n s b ≤ b + n * 2 ^ s * unit)
    (factor : 2 ≤ divisor T.degrees) (depth base : ℕ) {n : ℕ} (hn : 0 < n) :
    visitBase T advance r depth n base + T.outputBases depth n * 2 ^ r * unit ≤
      base + n * 2 ^ T.inputLanes r depth * unit := by
  induction depth generalizing n base with
  | zero => simp [visitBase, BlockTables.outputBases, BlockTables.inputLanes]
  | succ k ih =>
    let s := T.inputLanes r k
    have half := T.twice_output_le factor n s
    have head := Nat.mul_le_mul_right (2 ^ s) (T.le_nextBases n)
    rw [visitBase, BlockTables.outputBases]
    refine (ih _ (hn.trans_le (T.le_nextBases n))).trans ?_
    have cost := (step n s base hn).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right unit head) base)
    refine (Nat.add_le_add_right cost _).trans ?_
    rw [Nat.add_assoc, ← Nat.mul_two, Nat.mul_right_comm _ unit 2]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right unit half) _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
