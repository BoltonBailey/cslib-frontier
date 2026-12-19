/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential bounds from logarithmic growth

Pointwise comparisons between `Real.log (1 + ‖w‖)`, `‖w‖`, and `Real.exp (C * r ^ τ)` for
`1 ≤ r`, quadratic-factor absorption into positive-exponent exponentials, multiplicative radius
scaling for exponential `rpow` bounds, and a real-floor midpoint lemma preserving `⌊ρ⌋₊`.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.ExpGrowth`). Compared with upstream,
`norm_le_exp_mul_rpow_of_exponent_le` and `norm_le_exp_mul_rpow_of_log_growth` are stated
pointwise rather than over universal function domains (and `norm_le_exp_mul_rpow_of_log_growth`
derives `0 ≤ C` from `1 ≤ r` and `log (1 + ‖w‖) ≤ C * r ^ ρ`),
`log_growth_of_norm_le_exp_mul_rpow` drops `0 < C`, `sq_le_exp_const_mul_rpow` tightens the
constant to `2 / b` for all `0 ≤ r` via `Real.log_le_rpow_div`, and
`exists_between_self_and_floor_add_one_same_floor` drops the redundant `0 ≤ τ` and `τ < ⌊ρ⌋₊ + 1`
conjuncts. In `exp_mul_rpow_le_exp_mul_rpow_of_le_mul`, `0 ≤ y` is kept alongside `0 ≤ B` as the
explicit non-junk domain guard for `y ^ τ` (covering `B = 0`).

## Main results

* `Cslib.ForMathlib.Real.norm_le_exp_mul_rpow_of_exponent_le`,
  `Cslib.ForMathlib.Real.norm_le_exp_mul_rpow_of_log_growth`,
  `Cslib.ForMathlib.Real.log_growth_of_norm_le_exp_mul_rpow`: conversions between logarithmic and
  exponential radial-power growth bounds.
* `Cslib.ForMathlib.Real.sq_le_exp_const_mul_rpow`: absorbs `r ^ 2` into `exp ((2 / b) * r ^ b)`.
* `Cslib.ForMathlib.Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul`: multiplicative radius scaling for
  exponential `rpow` bounds.
* `Cslib.ForMathlib.Real.exists_between_self_and_floor_add_one_same_floor`: genus-preserving
  midpoint exponent strictly above `ρ` with the same natural floor.
-/

public section

open Real

namespace Cslib.ForMathlib.Real

variable {α E : Type*} [SeminormedAddCommGroup E]

/-- An exponential bound with exponent `ρ` weakens to any larger exponent on bases at least `1`. -/
theorem norm_le_exp_mul_rpow_of_exponent_le
    {w : E} {r C ρ τ : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (hρτ : ρ ≤ τ)
    (hbound : ‖w‖ ≤ exp (C * r ^ ρ)) :
    ‖w‖ ≤ exp (C * r ^ τ) :=
  hbound.trans <| exp_le_exp.2 <|
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr hρτ) hC

/-- A logarithmic growth bound yields an exponential norm bound after weakening the exponent. -/
theorem norm_le_exp_mul_rpow_of_log_growth
    {w : E} {r C ρ τ : ℝ} (hr : 1 ≤ r) (hρτ : ρ ≤ τ)
    (hlog : log (1 + ‖w‖) ≤ C * r ^ ρ) :
    ‖w‖ ≤ exp (C * r ^ τ) := by
  have hrpos : 0 < r ^ ρ := rpow_pos_of_pos (zero_lt_one.trans_le hr) ρ
  have hlog0 : 0 ≤ log (1 + ‖w‖) := log_nonneg (by linarith [norm_nonneg w])
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (hlog0.trans hlog) hrpos
  have hle : ‖w‖ ≤ exp (C * r ^ ρ) := by
    linarith [(log_le_iff_le_exp (by positivity)).1 hlog]
  exact norm_le_exp_mul_rpow_of_exponent_le hC hr hρτ hle

/-- Convert a pointwise exponential norm bound into a logarithmic growth bound with a positive
constant (valid for any `C : ℝ`, including `C ≤ 0`). -/
theorem log_growth_of_norm_le_exp_mul_rpow
    {f : α → E} {r : α → ℝ} {C τ : ℝ} (hτ : 0 ≤ τ)
    (hr : ∀ x, 1 ≤ r x) (hbound : ∀ x, ‖f x‖ ≤ exp (C * r x ^ τ)) :
    ∃ C' > 0, ∀ x, log (1 + ‖f x‖) ≤ C' * r x ^ τ := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨max C 0 + log 2, by positivity, fun x => ?_⟩
  have hpow : 1 ≤ r x ^ τ := one_le_rpow (hr x) hτ
  have hmax : 0 ≤ max C 0 * r x ^ τ := by positivity
  have hle : 1 + ‖f x‖ ≤ 2 * exp (max C 0 * r x ^ τ) := by
    have hb : ‖f x‖ ≤ exp (max C 0 * r x ^ τ) :=
      (hbound x).trans <| exp_le_exp.2 <|
        mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    linarith [one_le_exp hmax]
  have hlog : log (1 + ‖f x‖) ≤ max C 0 * r x ^ τ + log 2 := by
    calc log (1 + ‖f x‖)
        ≤ log (2 * exp (max C 0 * r x ^ τ)) := log_le_log (by positivity) hle
      _ = max C 0 * r x ^ τ + log 2 := by
          rw [log_mul two_ne_zero (exp_pos _).ne', log_exp, add_comm]
  nlinarith

/-- A quadratic factor `r ^ 2` (`0 ≤ r`) is absorbed by `Real.exp ((2 / b) * r ^ b)` for any
`0 < b`. -/
theorem sq_le_exp_const_mul_rpow {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    r ^ 2 ≤ exp ((2 / b) * r ^ b) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [(exp_pos _).le]
  rw [← log_le_iff_le_exp (sq_pos_of_pos hrpos), log_pow]
  have h := mul_le_mul_of_nonneg_left (log_le_rpow_div hr hb) (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [Nat.cast_ofNat, div_mul_eq_mul_div, mul_div_assoc] using h

/-- A multiplicative radius comparison gives the corresponding exponential `rpow` comparison. -/
theorem exp_mul_rpow_le_exp_mul_rpow_of_le_mul
    {A B x y τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hτ : 0 ≤ τ)
    (hxy : x ≤ B * y) :
    exp (A * x ^ τ) ≤ exp ((A * B ^ τ) * y ^ τ) := by
  refine exp_le_exp.2 ?_
  rw [mul_assoc, ← mul_rpow hB hy]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx hxy hτ) hA

/-- The midpoint between `ρ` and `⌊ρ⌋₊ + 1` lies strictly above `ρ` and has the same natural
floor as `ρ`. -/
theorem exists_between_self_and_floor_add_one_same_floor {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ τ : ℝ, ρ < τ ∧ Nat.floor τ = Nat.floor ρ := by
  set τ : ℝ := (ρ + (Nat.floor ρ + 1 : ℝ)) / 2
  have hm : ρ < (Nat.floor ρ : ℝ) + 1 := Nat.lt_floor_add_one ρ
  have hτ : ρ < τ := by
    dsimp [τ]
    linarith
  have hτ_lt : τ < (Nat.floor ρ : ℝ) + 1 := by
    dsimp [τ]
    linarith
  exact ⟨τ, hτ, (Nat.floor_eq_iff (hρ.trans hτ.le)).2 ⟨(Nat.floor_le hρ).trans hτ.le, hτ_lt⟩⟩

private example : (3 : ℝ) ^ 2 ≤ exp ((2 / (1 / 2 : ℝ)) * (3 : ℝ) ^ (1 / 2 : ℝ)) :=
  sq_le_exp_const_mul_rpow (by norm_num) (by norm_num)

private example : ‖(0 : ℝ)‖ ≤ exp ((0 : ℝ) * (1 : ℝ) ^ (2 : ℝ)) :=
  norm_le_exp_mul_rpow_of_log_growth (w := (0 : ℝ)) le_rfl one_le_two (by simp)

private example : ∃ C' > 0, ∀ x : ℝ, log (1 + ‖(0 : ℝ)‖) ≤ C' * (1 + |x|) ^ (1 : ℝ) :=
  log_growth_of_norm_le_exp_mul_rpow zero_le_one (fun x => by linarith [abs_nonneg x])
    (fun _ => by simp [(exp_pos _).le]) (C := -1)

private example :
    exp ((1 : ℝ) * (0 : ℝ) ^ (1 / 2 : ℝ)) ≤
      exp (((1 : ℝ) * (0 : ℝ) ^ (1 / 2 : ℝ)) * (0 : ℝ) ^ (1 / 2 : ℝ)) :=
  exp_mul_rpow_le_exp_mul_rpow_of_le_mul
    zero_le_one le_rfl le_rfl le_rfl (by norm_num) (by norm_num)

end Cslib.ForMathlib.Real
