/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Ring

/-!
# Power bounds for binary indexing

The original indexing bounds compare a cost with the number `2 ^ d` of entries in the
table. Raising the cost to the power `k + 1` keeps both inequalities in the naturals.

## Main results

* `Cslib.BitString.PrefixLocal.exists_power_bound` absorbs the address length in the
  lower bound, with a constant independent of the address length and cost.
* `Cslib.BitString.PrefixLocal.pow_le_of_chunk_bound` accounts for rounding up the
  maximum chunk length when splitting an address into `k + 1` chunks.
-/

public section

namespace Cslib.BitString.PrefixLocal

/-- The address length `d` in a bound of the form `2 ^ d ≤ A t (1 + (d + t) ^ k)` can
be absorbed into a uniform constant factor on `t ^ (k + 1)`. -/
theorem exists_power_bound (k A : ℕ) :
    ∃ C : ℕ, ∀ d t : ℕ, 2 ^ d ≤ A * t * (1 + (d + t) ^ k) → 2 ^ d ≤ C * t ^ (k + 1) := by
  let B := A * (1 + 2 ^ k)
  let D := max B (4 * (k + 2) ^ 2)
  refine ⟨2 ^ D, fun d t h => ?_⟩
  have ht := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right ((Nat.two_pow_pos d).trans_le h))
  have bound (x : ℕ) (hdx : d ≤ x) (htx : t ≤ x) : 2 ^ d ≤ B * x ^ (k + 1) := by
    calc
      _ ≤ A * t * (1 + (d + t) ^ k) := h
      _ ≤ A * x * (x ^ k + (2 * x) ^ k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ htx)
          (Nat.add_le_add (Nat.one_le_pow _ _ (ht.trans_le htx)) (Nat.pow_le_pow_left (by lia) _))
      _ = _ := by
        dsimp only [B]
        rw [mul_pow, pow_succ]
        ring
  rcases le_total d t with hdt | htd
  · exact (bound t hdt le_rfl).trans
      (Nat.mul_le_mul_right _ ((le_max_left _ _).trans Nat.lt_two_pow_self.le))
  -- In the other case the bound forces d below a fixed cutoff.
  have hd : d ≤ D := by
    by_contra! hD
    have hpow : d ^ (k + 2) ≤ 2 ^ d :=
      Nat.pow_le_two_pow (by lia) ((le_max_right _ _).trans hD.le)
    rw [pow_succ'] at hpow
    exact (bound d le_rfl htd).not_gt ((Nat.mul_lt_mul_of_pos_right
      ((le_max_left _ _).trans_lt hD) (Nat.pow_pos (ht.trans_le htd))).trans_le hpow)
  exact (Nat.pow_le_pow_right Nat.two_pos hd).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos ht))

/-- Splitting a `d`-bit address into `k + 1` chunks adds at most `k` padding bits. -/
theorem pow_le_of_chunk_bound {s d k A : ℕ} (h : s ≤ A * 2 ^ ((d + k) / (k + 1))) :
    s ^ (k + 1) ≤ (A ^ (k + 1) * 2 ^ k) * 2 ^ d := by
  refine (Nat.pow_le_pow_mul_pow_of_le_mul_pow h (k + 1)).trans ?_
  rw [mul_assoc, ← pow_add, add_comm k d]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos (Nat.div_mul_le_self _ _))

end Cslib.BitString.PrefixLocal
