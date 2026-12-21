/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Sizing a butterfly for a bounded clock

The low bits pick a slot inside a bucket. The remaining bits select a lane.
A positive lane width gives every bucket a cursor-zero position, including
when a single bucket would already cover all ticks.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

/-- Least positive lane width covering the clock at the given bucket size. -/
def laneBits (clock low : ℕ) := max 1 (Nat.clog 2 clock - low)

/-- A lane budget suffices exactly when there is a cursor and enough slots. -/
theorem laneBits_le_iff {clock low h : ℕ} :
    laneBits clock low ≤ h ↔ 0 < h ∧ clock ≤ 2 ^ (h + low) := by
  rw [laneBits, max_le_iff, Nat.sub_le_iff_le_add, Nat.clog_le_iff_le_pow (by decide)]
  rfl

/-- Rounding costs at most twice the larger of the clock and one bucket. -/
theorem capacity_laneBits (clock low : ℕ) :
    clock ≤ 2 ^ (laneBits clock low + low) ∧
      2 ^ (laneBits clock low + low) ≤ 2 * max clock (2 ^ low) := by
  refine ⟨(laneBits_le_iff.mp le_rfl).2, ?_⟩
  by_cases hs : Nat.clog 2 clock ≤ low
  · rw [laneBits, Nat.sub_eq_zero_of_le hs]
    simp only [pow_add]
    exact Nat.mul_le_mul_left _ (le_max_right ..)
  · have he : laneBits clock low + low = Nat.clog 2 clock := by unfold laneBits; omega
    rw [he]
    have hn : clock ≠ 0 := by rintro rfl; simp at hs
    exact (Nat.pow_clog_le_mul (by decide) hn).trans (Nat.mul_le_mul_left _ (le_max_left ..))

/-- A doubled budget that starts with at least one bucket needs at most one extra
address bit. Counting all cursors and all slots per position costs at most four
times the original budget per address bit. -/
theorem position_budget {w U low : ℕ} (hu : U ≤ 2 ^ w) (hs : 2 ^ low ≤ U) :
    let h := laneBits (2 * U) low
    h + low ≤ w + 1 ∧ Fintype.card (Position h) * 2 ^ low ≤ 4 * U * (w + 1) := by
  intro h
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hs.trans hu)
  have hd : h + low ≤ w + 1 := by
    rw [← Nat.le_sub_iff_add_le (by omega), laneBits_le_iff, Nat.sub_add_cancel (by omega)]
    rw [pow_succ']
    exact ⟨by omega, Nat.mul_le_mul_left _ hu⟩
  refine ⟨hd, ?_⟩
  have size := (capacity_laneBits (2 * U) low).2
  calc
    _ = 2 ^ (h + low) * h := by
      simp only [Position, Fintype.card_prod, Fintype.card_fin, pow_add]
      ac_rfl
    _ ≤ 4 * U * (w + 1) := Nat.mul_le_mul (by dsimp [h]; omega) (by omega)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
