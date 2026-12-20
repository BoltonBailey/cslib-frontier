/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Stirling.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Upper Stirling bound for factorials

This module provides the elementary Stirling upper bound `n! ≤ e √n (n / e)^n` and its logarithmic
form `Real.log (n!) ≤ n * Real.log n - n + Real.log n / 2 + 1` for `1 ≤ n`, completing Mathlib's
lower bound `Stirling.le_factorial_stirling` without pulling in `RiemannZeta` or `Gamma` in its
public interface.

## Main results

* `Cslib.ForMathlib.Stirling.factorial_le_stirling`: `n! ≤ exp 1 * √n * (n / exp 1)^n` for `1 ≤ n`.
* `Cslib.ForMathlib.Stirling.log_factorial_le_stirling`:
  `Real.log (n!) ≤ n * Real.log n - n + Real.log n / 2 + 1`
  for `1 ≤ n`.
-/

public section

open scoped Nat

namespace Cslib.ForMathlib.Stirling

open _root_.Stirling

/-- Stirling upper bound `n! ≤ e √n (n / e)^n` for `1 ≤ n`, from the antitonicity of
`Stirling.stirlingSeq` on positive integers. -/
theorem factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hseq : stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
    have hanti := stirlingSeq'_antitone (n - 1).zero_le
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, zero_add,
      stirlingSeq_one] at hanti
    exact hanti
  have hfac : (n ! : ℝ) =
      stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  calc (n ! : ℝ)
      = stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := hfac
    _ ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
        gcongr
    _ = Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
        rw [Real.sqrt_mul zero_le_two]
        field_simp

/-- At `n = 1`, `Cslib.ForMathlib.Stirling.factorial_le_stirling` is tight (`1 ≤ 1`). -/
private example :
    ((1 : ℕ)! : ℝ) ≤ Real.exp 1 * Real.sqrt (1 : ℕ) * (((1 : ℕ) : ℝ) / Real.exp 1) ^ 1 :=
  factorial_le_stirling le_rfl

/-- Weak logarithmic form of Stirling's upper bound:
`log (n!) ≤ n * log n - n + log n / 2 + 1` for `n ≥ 1`. -/
theorem log_factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n - n + Real.log n / 2 + 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) (factorial_le_stirling hn)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_sqrt hn0.le,
    Real.log_pow, Real.log_div hn0.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

/-- At `n = 1`, `log_factorial_le_stirling` is tight (`0 ≤ 0`). -/
private example :
    Real.log ((1 : ℕ)! : ℝ) ≤
      ((1 : ℕ) : ℝ) * Real.log (1 : ℕ) - (1 : ℕ) + Real.log (1 : ℕ) / 2 + 1 :=
  log_factorial_le_stirling le_rfl

end Cslib.ForMathlib.Stirling
