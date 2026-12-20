/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A counting bound for three-variable XOR constraints

For `s` constraints, the cost of choosing their indices and at most `⌊5s/3⌋` variables
is offset by the probability that all `3s` samples land among those variables. Cubing the
estimate avoids fractional exponents and leaves a factor of `s/n` per constraint.
-/

public section

namespace Cslib.Communication.Conical

/-- At any fixed density, the union bound for sets of `s` constraints with small neighborhoods
decays geometrically up to a linear cutoff. -/
theorem xor_count_bound (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n s : ℕ, 1 ≤ s → C * s ≤ n →
      ((D * n).choose s : ℝ) * ((3 * n).choose (5 * s / 3) : ℝ) *
        ((↑(5 * s / 3 : ℕ) : ℝ) / n) ^ (3 * s) ≤ (1 / 4 : ℝ) ^ s := by
  let C : ℕ := (3 * D) ^ 3 * 9 ^ 5 * 2 ^ 9 * 4 ^ 3
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro n s hs hsn
  have hsn' : s ≤ n := (Nat.le_mul_of_pos_left s hC).trans hsn
  have hn : 0 < n := hs.trans hsn'
  let k := 5 * s / 3
  have hsk : s ≤ k := by unfold k; omega
  have hks : k ≤ 2 * s := by unfold k; omega
  let A : ℝ := 3 * ↑(D * n) / s
  let B : ℝ := 3 * ↑(3 * n) / s
  let R : ℝ := 2 * s / n
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 1 ≤ B := by
    apply (one_le_div (by positivity)).mpr
    exact_mod_cast hsn'.trans (by omega : n ≤ 3 * (3 * n))
  have hR : 0 ≤ R := by unfold R; positivity
  have h₁ : ((D * n).choose s : ℝ) ≤ A ^ s := Nat.choose_le_three_mul_div_pow _ _
  have h₂ : ((3 * n).choose k : ℝ) ≤ B ^ k :=
    (Nat.choose_le_three_mul_div_pow _ _).trans
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hsk)) _)
  have h₃ : ((k : ℝ) / n) ^ (3 * s) ≤ R ^ (3 * s) :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hks) (by positivity)) _
  have hbase : A ^ 3 * B ^ 5 * R ^ 9 ≤ (1 / 4 : ℝ) ^ 3 := by
    have hc : (C : ℝ) * s ≤ n := by exact_mod_cast hsn
    unfold C at hc
    unfold A B R
    push_cast at hc ⊢
    field_simp
    linarith only [hc]
  refine le_trans (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    h₃ (by positivity) (by positivity)) ?_
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  have hpow : (B ^ k) ^ 3 ≤ (B ^ 5) ^ s := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hB (by unfold k; omega)
  rw [mul_pow, mul_pow, pow_right_comm A, ← pow_mul R, show 3 * s * 3 = 9 * s by omega,
    pow_mul R, pow_right_comm (1 / 4 : ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) ?_
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase _

end Cslib.Communication.Conical
