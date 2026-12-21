/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counting inequalities for powers of `N - b`

Two inequalities in the natural numbers for an induction in which a count `s` satisfies
`s (N - b) ^ k < N ^ k`: removing the share `b / N` of the count pays for one step of `k`, and
`N ln S < b k` guarantees the inequality for the count `S`.

## Main results

* `Cslib.ForMathlib.Nat.ne_zero_of_mul_sub_pow_lt_pow`: for a positive count there is a step left
  to make.
* `Cslib.ForMathlib.Nat.mul_pow_lt_pow_of_mul_le`: one step of the induction.
* `Cslib.ForMathlib.Nat.mul_sub_pow_lt_pow_of_mul_log_lt`: the choice of `k`.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- If a positive count `s` satisfies `s (N - b) ^ k < N ^ k`, then `b` and `k` are not zero. -/
theorem ne_zero_of_mul_sub_pow_lt_pow {N b k s : ℕ} (hs : 0 < s)
    (h : s * (N - b) ^ k < N ^ k) : b ≠ 0 ∧ k ≠ 0 := by
  have hpow : (N - b) ^ k < N ^ k := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hs) h
  exact ⟨by rintro rfl; simp at hpow, by rintro rfl; simp at hpow⟩

/-- If `s (N - b) ^ (k + 1) < N ^ (k + 1)` and `t N ≤ (N - b) s`, that is, `t` is at most the
share `1 - b / N` of `s`, then `t (N - b) ^ k < N ^ k`. -/
theorem mul_pow_lt_pow_of_mul_le {N b k s t : ℕ} (h : t * N ≤ (N - b) * s)
    (hs : s * (N - b) ^ (k + 1) < N ^ (k + 1)) : t * (N - b) ^ k < N ^ k := by
  refine Nat.lt_of_mul_lt_mul_right (a := N) (lt_of_le_of_lt ?_ (pow_succ N k ▸ hs))
  rw [Nat.mul_right_comm, pow_succ', ← Nat.mul_assoc, Nat.mul_comm s]
  exact Nat.mul_le_mul_right _ h

/-- `S (N - b) ^ k < N ^ k` for `b ≤ N` once `N ln S < b k`. -/
theorem mul_sub_pow_lt_pow_of_mul_log_lt {S N b k : ℕ} (hb : b ≤ N)
    (h : N * Real.log S < b * k) : S * (N - b) ^ k < N ^ k := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    simp [Nat.le_zero.1 hb] at h
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · rw [Nat.zero_mul]
    exact pow_pos hN k
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hnonneg : (0 : ℝ) ≤ 1 - b / N := by
    rw [sub_nonneg, div_le_one hN']
    exact Nat.cast_le.2 hb
  have hlt : (S : ℝ) * (1 - b / N) ^ k < 1 := calc
    _ ≤ (S : ℝ) * Real.exp (-(b / N)) ^ k := by
      gcongr
      exact Real.one_sub_le_exp_neg _
    _ = Real.exp (Real.log S + k * -(b / N)) := by
      rw [Real.exp_add, Real.exp_log (Nat.cast_pos.2 hS), Real.exp_natCast_mul]
    _ < 1 := by
      rw [Real.exp_lt_one_iff, mul_neg, ← sub_eq_add_neg, sub_neg, mul_div_assoc',
        lt_div_iff₀ hN', mul_comm, mul_comm (k : ℝ)]
      exact h
  have heq : ((N - b : ℕ) : ℝ) = N * (1 - b / N) := by
    rw [Nat.cast_sub hb, mul_sub, mul_one, mul_div_cancel₀ _ hN'.ne']
  have : (S : ℝ) * ((N - b : ℕ) : ℝ) ^ k < (N : ℝ) ^ k := by
    rw [heq, mul_pow, mul_left_comm]
    exact mul_lt_of_lt_one_right (pow_pos hN' k) hlt
  exact_mod_cast this

end Cslib.ForMathlib.Nat
