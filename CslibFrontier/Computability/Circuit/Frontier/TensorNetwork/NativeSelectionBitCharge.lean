/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockDimensions
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
public import CslibFrontier.Computability.WordRAM.Defs
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionCounts

/-!
# Private input bits over a block iteration

The public width bound grows by a fixed factor after each block. Thus the
bits per word grow by at most an additive constant. Halving the number of
positions at each step bounds the total charge independently of the depth.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM

/-- The bit capacity reserved per private word at one stage. -/
@[expose] def stageBits (growth width : ℕ) :=
  Nat.clog 2 (growth + 1) + Nat.clog 2 (width + 1)

/-- The whole next width bound is representable in the current stage. -/
theorem nextWidth_fit (growth width : ℕ) :
    Fits (stageBits growth width) (growth * (width + 1)) := by
  rw [Fits, stageBits, pow_add]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self growth) (Nat.zero_lt_succ width)).trans_le
    (Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) (Nat.le_pow_clog one_lt_two _))

/-- Packing the next block costs at most one additional growth allowance per word. -/
theorem stageBits_next (growth width : ℕ) :
    stageBits growth (growth * (width + 1)) ≤
      stageBits growth width + Nat.clog 2 (growth + 1) := by
  rw [Nat.add_comm (stageBits growth width)]
  exact Nat.add_le_add_left
    (Nat.clog_le_of_le_pow (Nat.succ_le_of_lt (nextWidth_fit growth width))) _

variable {K D : Type} [Fintype D] (T : BlockTables K D) (growth r : ℕ)

/-- Exact length of the two word arrays packed at the bit width of each successive stage. -/
@[expose] def guessBitCharge : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, n, width =>
    let s := T.inputLanes r k
    (guessRows T.port s T.degrees n * 8 + T.nextBases n * 2 ^ s * Fintype.card D) *
      stageBits growth width + guessBitCharge k (T.nextBases n) (growth * (width + 1))

/-- A depth-independent bound in terms of the initial volume and the initial word width. -/
theorem guessBitCharge_le (factor : 2 ≤ divisor T.degrees) (depth n width : ℕ) :
    guessBitCharge T growth r depth n width ≤ n * 2 ^ T.inputLanes r depth *
      (2 * (guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D)) *
      (stageBits growth width + Nat.clog 2 (growth + 1)) := by
  induction depth generalizing n width with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let s := T.inputLanes r k
    let volume := n * 2 ^ T.inputLanes r (k + 1)
    let child := T.nextBases n * 2 ^ s
    let unit := guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D
    let bits := stageBits growth width
    let extra := Nat.clog 2 (growth + 1)
    have half : child * 2 ≤ volume :=
      (Nat.mul_le_mul_left child factor).trans_eq (T.positions_eq n s).symm
    have rows := guessRows_scale T.port s n T.degrees 1
    rw [Nat.mul_one] at rows
    have first : guessRows T.port s T.degrees n * 8 + child * Fintype.card D ≤ volume * unit := by
      have enough : s ≤ laneBits T.port s T.degrees := by rw [laneBits_eq]; omega
      apply le_trans _ (Nat.mul_le_mul_right unit
        (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0 < 2) enough)))
      unfold child unit
      rw [rows, T.nextBases_eq_mul_one n, Nat.mul_add]
      exact le_of_eq (by ac_rfl)
    have shrink : child * (2 * unit) ≤ volume * unit := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right unit half
    have rest := (ih (T.nextBases n) (growth * (width + 1))).trans
      (Nat.mul_le_mul shrink
        (Nat.add_le_add_right (stageBits_next growth width) extra))
    exact (Nat.add_le_add (Nat.mul_le_mul_right bits first) rest).trans_eq
      (by dsimp only [volume, unit, bits, extra]; ring)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
