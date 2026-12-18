/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.StirlingUpper
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting Estimates for Mertens' Prime-Number Theorems

Unregistered intermediate/supporting step infrastructure toward Mertens' three prime-number
estimates (after [Mertens1874]; see also [HardyWright2008] and [MontgomeryVaughan2007] as
topic-level background; not yet the registered cited endpoints — downstream consumers including
`CslibFrontier/Computability/Automata/SeparatingWords/HornerUpperBound.lean`'s
`totient_ge_large`, firsthand primary-source verification, and `CslibFrontierResults/`
registration are tracked in `#18008`).

The explicit quantitative bounds below establish concrete constants (`1`, `2`, `4`, `5`,
`Real.exp (-9)`, `3`) and `ℕ`-indexed asymptotic forms; `mertens_third_bounds` is a coarse
explicit `Θ(1 / Real.log x)` product corollary rather than a tight `Real.exp (-γ)` estimate.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.Mertens.meisselMertensConstant`: the Meissel–Mertens constant
  `Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)`
  (with convergence certificate
  `Cslib.ForMathlib.NumberTheory.Mertens.summable_log_one_sub_inv_add_inv`).

## Main results

* `Cslib.ForMathlib.NumberTheory.Mertens.sum_vonMangoldt_mul_div_eq_log_factorial`: supporting
  Legendre–Chebyshev factorial identity `∑ n ∈ Icc 1 N, Λ n * ⌊N / n⌋ = Real.log (N!)`.
* `Cslib.ForMathlib.NumberTheory.Mertens.abs_sum_vonMangoldt_div_sub_log_le`: supporting explicit
  von Mangoldt reciprocal estimate `|∑ n ∈ Icc 1 N, Λ n / n - Real.log N| ≤ 1` (`1 ≤ N`).
* `Cslib.ForMathlib.NumberTheory.Mertens.abs_sum_primesLE_log_div_sub_log_le`: supporting explicit
  step toward Mertens' first theorem,
  `|∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ 2` (`1 ≤ x`).
* `Cslib.ForMathlib.NumberTheory.Mertens.abs_sum_primesLE_inv_sub_log_log_sub_constant_le`:
  supporting explicit step toward Mertens' second theorem,
  `|∑ p ∈ Nat.primesLE ⌊x⌋₊, p⁻¹ - Real.log (Real.log x) - meisselMertensConstant| ≤ 4 / Real.log x`
  (`2 ≤ x`).
* `Cslib.ForMathlib.NumberTheory.Mertens.tendsto_sum_primesLE_inv_sub_log_log`: `ℕ`-indexed
  asymptotic limit `∑ p ∈ Nat.primesLE N, p⁻¹ - Real.log (Real.log N) → meisselMertensConstant`.
* `Cslib.ForMathlib.NumberTheory.Mertens.mertens_third_log`: supporting explicit logarithmic
  estimate toward Mertens' third theorem,
  `|Real.log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - p⁻¹)) + Real.log (Real.log x) + γ| ≤ 5 / Real.log x`
  (`2 ≤ x`).
* `Cslib.ForMathlib.NumberTheory.Mertens.mertens_third_bounds`: coarse explicit product corollary
  `Real.exp (-9) / Real.log x ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - p⁻¹) ≤ 3 / Real.log x` (`2 ≤ x`).
* `Cslib.ForMathlib.NumberTheory.Mertens.tendsto_log_mul_prod_primesLE_one_sub_inv`: `ℕ`-indexed
  asymptotic prime-product limit
  `Real.log N * ∏ p ∈ Nat.primesLE N, (1 - p⁻¹) → Real.exp (-Real.eulerMascheroniConstant)`.

## References

* F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie* [Mertens1874] (topic-level supporting
  reference; primary text not inspected, tracked in `#18008`).
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers* [HardyWright2008]
  (topic-level background; primary text not inspected, tracked in `#18008`).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*
  [MontgomeryVaughan2007] (topic-level background; primary text not inspected, tracked in `#18008`).
-/

public section

namespace Cslib.ForMathlib.NumberTheory.Mertens

open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction BigOperators Nat Topology

/-! ### Legendre's factorial identity and Mertens' first theorem -/

/-- Unregistered supporting step toward `#18008` (not yet a registered cited endpoint), after
`[Mertens1874]` and `[HardyWright2008]`: Legendre–Chebyshev factorial identity
`∑ n ∈ Icc 1 N, Λ n * ⌊N / n⌋ = log (N!)`. -/
theorem sum_vonMangoldt_mul_div_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) = log (N ! : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : ∑ n ∈ Icc 1 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ) =
        ∑ n ∈ Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) + ∑ n ∈ (N + 1).divisors, Λ n := by
      calc ∑ n ∈ Icc 1 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
          = ∑ n ∈ Icc 1 (N + 1), (Λ n * ((N / n : ℕ) : ℝ) + if n ∣ N + 1 then Λ n else 0) :=
            sum_congr rfl fun n _ => by rw [Nat.succ_div]; split_ifs <;> simp [mul_add]
        _ = ∑ n ∈ Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) + ∑ n ∈ (N + 1).divisors, Λ n := by
            rw [sum_add_distrib, sum_Icc_succ_top (by omega),
              Nat.div_eq_of_lt (Nat.lt_succ_self N), Nat.cast_zero, mul_zero, add_zero,
              ← sum_filter, show (Icc 1 (N + 1)).filter (· ∣ N + 1) = (N + 1).divisors from
                Finset.ext fun n => by
                  simp only [mem_filter, mem_Icc, Nat.mem_divisors, ne_eq, Nat.succ_ne_zero,
                    not_false_eq_true, and_true]
                  exact ⟨fun h => h.2, fun h =>
                    ⟨⟨Nat.succ_le_of_lt (Nat.pos_of_dvd_of_pos h N.succ_pos),
                      Nat.le_of_dvd N.succ_pos h⟩, h⟩⟩]
    rw [hsplit, ih, ArithmeticFunction.vonMangoldt_sum, Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by positivity), add_comm (log (N ! : ℝ))]

private lemma psi_le_mul_log_four_sub_log_two {N : ℕ} (hN : 1 ≤ N) :
    Chebyshev.psi (N : ℝ) ≤ (N : ℝ) * log 4 - log 2 := by
  have hlcm : 0 < (Nat.lcmUpto N : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos N)
  have hlog := log_le_log (by positivity)
    (by exact_mod_cast Nat.two_mul_lcmUpto_le_four_pow N hN :
      (2 : ℝ) * (Nat.lcmUpto N : ℝ) ≤ (4 : ℝ) ^ N)
  rw [log_mul two_ne_zero hlcm.ne', log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at hlog
  linarith

private lemma log_factorial_le_stirling_real {N : ℕ} (hN : 1 ≤ N) :
    log (N ! : ℝ) ≤ (N : ℝ) * log N - N + log N / 2 + 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos N))
    (Stirling.factorial_le_stirling hN)
  rw [log_mul (by positivity) (by positivity), log_mul (exp_pos _).ne' (by positivity),
    log_exp, sqrt_eq_rpow, log_rpow hN0, log_pow, log_div hN0.ne' (exp_pos _).ne', log_exp] at hlog
  linarith

private lemma sum_vonMangoldt_mul_div_sub_bounds (N : ℕ) :
    0 ≤ (N : ℝ) * (∑ n ∈ Icc 1 N, Λ n / (n : ℝ)) - log (N ! : ℝ) ∧
      (N : ℝ) * (∑ n ∈ Icc 1 N, Λ n / (n : ℝ)) - log (N ! : ℝ) ≤ Chebyshev.psi (N : ℝ) := by
  rw [← sum_vonMangoldt_mul_div_eq_log_factorial, mul_sum, ← sum_sub_distrib,
    Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),
    show Λ 0 = 0 by simp, zero_add, ← Icc_add_one_left_eq_Ioc 0 N]
  have hterm : ∀ n ∈ Icc 1 N, 0 ≤ (N : ℝ) * (Λ n / (n : ℝ)) - Λ n * ((N / n : ℕ) : ℝ) ∧
      (N : ℝ) * (Λ n / (n : ℝ)) - Λ n * ((N / n : ℕ) : ℝ) ≤ Λ n := fun n hn => by
    have hn_pos : 0 < n := (mem_Icc.mp hn).1
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have h0 : 0 ≤ (N : ℝ) / n - ((N / n : ℕ) : ℝ) :=
      sub_nonneg.mpr ((le_div_iff₀ hnr).mpr (by exact_mod_cast Nat.div_mul_le_self N n))
    have h1 : (N : ℝ) / n - ((N / n : ℕ) : ℝ) ≤ 1 := by
      have := (div_lt_iff₀ hnr).mpr (by
        rw [add_mul, one_mul]
        exact_mod_cast Nat.lt_div_mul_add hn_pos : (N : ℝ) < (((N / n : ℕ) : ℝ) + 1) * n)
      linarith
    rw [show (N : ℝ) * (Λ n / (n : ℝ)) - Λ n * ((N / n : ℕ) : ℝ) =
        Λ n * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) by ring]
    exact ⟨mul_nonneg ArithmeticFunction.vonMangoldt_nonneg h0,
      mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg h1⟩
  exact ⟨sum_nonneg fun n hn => (hterm n hn).1, sum_le_sum fun n hn => (hterm n hn).2⟩

/-- Unregistered supporting step toward `#18008` (not yet the registered cited endpoint), after
`[Mertens1874]` and `[HardyWright2008]`: explicit von Mangoldt reciprocal estimate
`|∑ n ∈ Icc 1 N, Λ n / n - log N| ≤ 1` for all `N ≥ 1`. -/
theorem abs_sum_vonMangoldt_div_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, Λ n / (n : ℝ) - log N| ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hlow, hupp⟩ := sum_vonMangoldt_mul_div_sub_bounds N
  have hfac_low := Stirling.le_log_factorial_stirling (by omega : N ≠ 0)
  have hfac_upp := log_factorial_le_stirling_real hN
  have hpsi := psi_le_mul_log_four_sub_log_two hN
  have hlogN_le : log (N : ℝ) ≤ (N : ℝ) - 1 := log_le_sub_one_of_pos hN0
  have hlogN_nn : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  have h2pi : 0 ≤ log (2 * π) := log_nonneg (by linarith [pi_gt_three])
  have hlog2 : (1 / 2 : ℝ) < log 2 := log_two_gt_d9.trans' (by norm_num)
  have hlog4 : log 4 < 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    linarith [log_two_lt_d9]
  have hmul_low : (N : ℝ) * (log N - 1) ≤ (N : ℝ) * ∑ n ∈ Icc 1 N, Λ n / (n : ℝ) := by linarith
  have hmul_upp : (N : ℝ) * ∑ n ∈ Icc 1 N, Λ n / (n : ℝ) ≤ (N : ℝ) * (log N + 1) := by nlinarith
  rw [abs_le]
  exact ⟨by linarith [le_of_mul_le_mul_left hmul_low hN0],
    by linarith [le_of_mul_le_mul_left hmul_upp hN0]⟩

private lemma abel_theta_sum {a N : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (w : ℕ → ℝ) :
    ∑ p ∈ (Nat.primesLE N).filter (fun p => a ≤ p), log p * w p =
      Chebyshev.theta (N : ℝ) * w N - Chebyshev.theta ((a - 1 : ℕ) : ℝ) * w a +
        ∑ n ∈ Ico a N, Chebyshev.theta (n : ℝ) * (w n - w (n + 1)) := by
  let g : ℕ → ℝ := fun n => if n.Prime then log (n : ℝ) else 0
  have htheta : ∀ k : ℕ, ∑ i ∈ range (k + 1), g i = Chebyshev.theta (k : ℝ) := fun k => by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, sum_filter]
  have hfilt : (Nat.primesLE N).filter (fun p => a ≤ p) = (Ico a (N + 1)).filter Nat.Prime :=
    Finset.ext fun p => by
      simp only [mem_filter, Nat.mem_primesLE, mem_Ico]
      exact ⟨fun ⟨⟨_, hp⟩, h2⟩ => ⟨⟨h2, by omega⟩, hp⟩, fun ⟨⟨h2, _⟩, hp⟩ => ⟨⟨by omega, hp⟩, h2⟩⟩
  rw [hfilt, sum_filter]
  have hparts := sum_Ico_by_parts w g (by omega : a < N + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hparts
  rw [show ∑ p ∈ Ico a (N + 1), (if p.Prime then log p * w p else 0) =
      ∑ i ∈ Ico a (N + 1), w i * g i from sum_congr rfl fun p _ => by
    simp only [g]; split_ifs <;> ring, hparts, htheta N,
    ← Nat.sub_add_cancel ha, htheta (a - 1), Nat.sub_add_cancel ha,
    show ∑ x ∈ Ico a N, (w (x + 1) - w x) * ∑ i ∈ range (x + 1), g i =
      ∑ x ∈ Ico a N, (w (x + 1) - w x) * Chebyshev.theta (x : ℝ) from
    sum_congr rfl fun x _ => by rw [htheta x], sub_eq_add_neg, ← sum_neg_distrib]
  simp only [mul_comm, ← sum_congr rfl fun n (_ : n ∈ Ico a N) =>
    show -((w (n + 1) - w n) * Chebyshev.theta (n : ℝ)) =
      Chebyshev.theta (n : ℝ) * (w n - w (n + 1)) by ring]

private lemma theta_inv_diff_sum_le {N : ℕ} (hN : 7 ≤ N) :
    ∑ n ∈ Ico 7 N, Chebyshev.theta (n : ℝ) *
        (1 / ((n : ℝ) * (n - 1)) - 1 / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1))) ≤
      log 4 * (1 / 6 + 1 / 7 - 1 / ((N : ℝ) - 1) - 1 / N) := by
  have htel := (sum_Ico_sub (fun n : ℕ => -(1 / ((n : ℝ) - 1) + 1 / n)) hN).trans
    (show -(1 / ((N : ℝ) - 1) + 1 / (N : ℝ)) - -(1 / ((7 : ℝ) - 1) + 1 / (7 : ℝ)) =
      1 / 6 + 1 / 7 - 1 / ((N : ℝ) - 1) - 1 / N by norm_num; ring)
  refine (sum_le_sum fun n hn => ?_).trans (by rw [← mul_sum, htel])
  have hnr : (7 : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
  have hsuc : ((n + 1 : ℕ) : ℝ) = n + 1 := Nat.cast_succ n
  refine (mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity))
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by nlinarith)
      (by rw [hsuc]; nlinarith)))).trans_eq ?_
  rw [hsuc]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
    show (n : ℝ) + 1 ≠ 0 by linarith]
  ring

private lemma sum_primesLE_seven_log_div_pred_le (N : ℕ) :
    ∑ p ∈ (Nat.primesLE N).filter (fun p => 7 ≤ p), log p / ((p : ℝ) * (p - 1)) ≤
      log 4 * (1 / 6 + 1 / 7) - log 30 / 42 := by
  by_cases hN : N < 7
  · have h30 := log_le_log (by norm_num) (by norm_num : (30 : ℝ) ≤ (4 : ℝ) ^ 4)
    rw [log_pow] at h30
    norm_num at h30
    rw [show (Nat.primesLE N).filter (fun p => 7 ≤ p) = ∅ from Finset.ext fun p => by
      simp only [mem_filter, Nat.mem_primesLE, notMem_empty, iff_false]; omega, sum_empty]
    linarith [log_pos (by norm_num : (1 : ℝ) < 4)]
  have hN7 : 7 ≤ N := Nat.le_of_not_lt hN
  have htheta6 : log 30 ≤ Chebyshev.theta 6 := by
    rw [Chebyshev.theta_eq_log_primorial, show ⌊(6 : ℝ)⌋₊ = 6 from Nat.floor_natCast 6,
      show primorial 6 = 30 by decide]
    norm_num
  have hNr : (7 : ℝ) ≤ N := by exact_mod_cast hN7
  have hhead : Chebyshev.theta (N : ℝ) / ((N : ℝ) * (N - 1)) ≤ log 4 / ((N : ℝ) - 1) :=
    (div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity))
      (by nlinarith)).trans_eq
      (by field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith])
  have habel := abel_theta_sum (by norm_num : 1 ≤ 7) hN7 (fun n => 1 / ((n : ℝ) * (n - 1)))
  simp_rw [mul_one_div, show 7 - 1 = 6 by rfl, Nat.cast_ofNat] at habel
  rw [habel, show (7 : ℝ) * (7 - 1) = 42 by norm_num]
  linarith [theta_inv_diff_sum_le hN7,
    div_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) (Nat.cast_nonneg N),
    show log 4 / ((N : ℝ) - 1) + log 4 * (1 / 6 + 1 / 7 - 1 / ((N : ℝ) - 1) - 1 / N) =
      log 4 * (1 / 6 + 1 / 7) - log 4 / N by ring]

private lemma sum_Ico_two_prime_inv_pow_le {p m : ℕ} (hp : 2 ≤ p) :
    ∑ k ∈ Ico 2 m, ((p : ℝ)⁻¹) ^ k ≤ 1 / ((p : ℝ) * (p - 1)) := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine (geom_sum_Ico_le_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith))).trans_eq ?_
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]

private lemma sum_vonMangoldt_div_eq_sum_primePow {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Icc 1 N, Λ n / (n : ℝ) - ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) =
      ∑ k ∈ Icc 2 ⌊log (N : ℝ) / log 2⌋₊,
        ∑ p ∈ (Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime, log p / (p : ℝ) ^ k := by
  have hM1 : 1 ≤ ⌊log (N : ℝ) / log 2⌋₊ :=
    (Nat.le_floor_iff' one_ne_zero).mpr <| (le_div_iff₀ (log_pos one_lt_two)).mpr <| by
      simpa using log_le_log zero_lt_two (by exact_mod_cast hN)
  have hi : ∑ n ∈ Icc 1 N, Λ n / (n : ℝ) =
      ∑ n ∈ (Ioc 0 ⌊(N : ℝ)⌋₊).filter IsPrimePow, Λ n / (n : ℝ) := by
    rw [Nat.floor_natCast, sum_filter, ← Icc_add_one_left_eq_Ioc 0 N]
    exact sum_congr rfl fun n _ => by
      split_ifs with hpp <;> [rfl; simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]]
  rw [hi, Chebyshev.sum_PrimePow_eq_sum_sum _ (Nat.cast_nonneg N), ← add_sum_Ioc_eq_sum_Icc hM1,
    ← Icc_add_one_left_eq_Ioc 1 _, show (1 + 1 : ℕ) = 2 from rfl]
  have hk1 : ∑ p ∈ (Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))⌋₊).filter Nat.Prime,
      Λ (p ^ 1) / ((p ^ 1 : ℕ) : ℝ) = ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) := by
    rw [Nat.cast_one, div_one, rpow_one, Nat.floor_natCast, ← Nat.primesLE_eq_filter_Ioc_zero N]
    exact sum_congr rfl fun p hp => by
      rw [pow_one, ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
  rw [hk1, show ∑ k ∈ Icc 2 ⌊log (N : ℝ) / log 2⌋₊,
      ∑ p ∈ (Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime, Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) =
      ∑ k ∈ Icc 2 ⌊log (N : ℝ) / log 2⌋₊,
        ∑ p ∈ (Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime, log p / (p : ℝ) ^ k from
    sum_congr rfl fun k hk => sum_congr rfl fun p hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (mem_Icc.mp hk).1; omega),
        ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2, Nat.cast_pow],
    add_sub_cancel_left]

private theorem sum_vonMangoldt_sub_prime_tail_bounds (N : ℕ) :
    0 ≤ ∑ n ∈ Icc 1 N, Λ n / (n : ℝ) - ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) ∧
      ∑ n ∈ Icc 1 N, Λ n / (n : ℝ) - ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) ≤
        ∑ p ∈ Nat.primesLE N, log p / ((p : ℝ) * (p - 1)) := by
  by_cases hN2 : N < 2
  · interval_cases N <;> simp [Nat.primesLE_zero, Nat.primesLE_one]
  have hN : 2 ≤ N := Nat.le_of_not_lt hN2
  set M := ⌊log (N : ℝ) / log 2⌋₊
  rw [sum_vonMangoldt_div_eq_sum_primePow hN]
  refine ⟨sum_nonneg fun _ _ => sum_nonneg fun p _ =>
    div_nonneg (log_natCast_nonneg p) (by positivity), ?_⟩
  calc ∑ k ∈ Icc 2 M, ∑ p ∈ (Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
        log p / (p : ℝ) ^ k
      ≤ ∑ k ∈ Icc 2 M, ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) ^ k := sum_le_sum fun k hk =>
        sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.mpr
          ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2.trans (by
            simpa only [Nat.floor_natCast] using Nat.floor_mono <| rpow_le_self_of_one_le
              (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)
              (div_le_one_of_le₀
                (by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : 1 ≤ k) : (1 : ℝ) ≤ k)
                (Nat.cast_nonneg k))), (mem_filter.mp hp).2⟩)
          fun p _ _ => div_nonneg (log_natCast_nonneg p) (by positivity)
    _ = ∑ p ∈ Nat.primesLE N, log p * ∑ k ∈ Ico 2 (M + 1), ((p : ℝ)⁻¹) ^ k := by
        rw [sum_comm, ← Ico_add_one_right_eq_Icc 2 M]
        exact sum_congr rfl fun p _ => by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by rw [div_eq_mul_inv, inv_pow]
    _ ≤ ∑ p ∈ Nat.primesLE N, log p / ((p : ℝ) * (p - 1)) :=
        sum_le_sum fun p hp => (mul_one_div (log (p : ℝ)) _).symm ▸ mul_le_mul_of_nonneg_left
          (sum_Ico_two_prime_inv_pow_le (Nat.two_le_of_mem_primesLE hp)) (log_natCast_nonneg p)

private theorem sum_vonMangoldt_sub_prime_log_div_le (N : ℕ) :
    0 ≤ ∑ n ∈ Icc 1 N, Λ n / (n : ℝ) - ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) ∧
      ∑ n ∈ Icc 1 N, Λ n / (n : ℝ) - ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) ≤ 1 := by
  obtain ⟨hnn, htail⟩ := sum_vonMangoldt_sub_prime_tail_bounds N
  refine ⟨hnn, htail.trans ?_⟩
  rw [← sum_filter_add_sum_filter_not (Nat.primesLE N) (fun p => 7 ≤ p)]
  have hsub : (Nat.primesLE N).filter (fun p => ¬ 7 ≤ p) ⊆ {2, 3, 5} := fun p hp => by
    simp only [mem_filter, Nat.mem_primesLE, not_le] at hp
    have hp_prime : p.Prime := hp.1.2
    have hp7 : p < 7 := hp.2
    interval_cases p <;> first | decide | exact absurd hp_prime (by decide)
  have hsmall : ∑ p ∈ (Nat.primesLE N).filter (fun p => ¬ 7 ≤ p), log p / ((p : ℝ) * (p - 1)) ≤
      log 2 / 2 + log 3 / 6 + log 5 / 20 := by
    refine (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => log p / ((p : ℝ) * (p - 1)))
      hsub fun p hp _ => div_nonneg (log_natCast_nonneg p) (mul_nonneg (Nat.cast_nonneg p) (by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num))).trans_eq ?_
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
    ring
  have h3 := log_le_log (by positivity) (by norm_num : (3 : ℝ) ^ 5 ≤ 2 ^ 8)
  have h5 := log_le_log (by positivity) (by norm_num : (5 : ℝ) ^ 3 ≤ 2 ^ 7)
  have h30 := log_le_log (by positivity) (by norm_num : (2 : ℝ) ^ 4 ≤ 30)
  have h4 : log 4 = log ((2 : ℝ) ^ 2) := by norm_num
  simp_rw [log_pow] at h3 h5 h30 h4
  norm_num at h3 h5 h30 h4
  linarith [sum_primesLE_seven_log_div_pred_le N, log_two_lt_d9]

/-- Unregistered supporting step toward `#18008` (not yet the registered cited endpoint), after
`[Mertens1874]` and `[HardyWright2008]`: explicit bound
`|∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ 2` for every real `x ≥ 1`. -/
theorem abs_sum_primesLE_log_div_sub_log_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / (p : ℝ) - log x| ≤ 2 := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hx0 : 0 < x := by linarith
  obtain ⟨hpp_nn, hpp_le⟩ := sum_vonMangoldt_sub_prime_log_div_le N
  rcases eq_or_lt_of_le hN1 with h1 | h2
  · have hx2 : x < 2 := by
      linarith [show (N : ℝ) = 1 by exact_mod_cast h1.symm, Nat.lt_floor_add_one x]
    rw [← h1, Nat.primesLE_one, sum_empty, zero_sub, abs_neg, abs_of_nonneg (log_nonneg hx)]
    exact (log_le_log hx0 hx2.le).trans (log_two_lt_d9.le.trans (by norm_num))
  · have hlog_gap : (N : ℝ) * log x ≤ (N : ℝ) * log N + 1 := by
      have h1 := log_le_sub_one_of_pos (div_pos hx0 hN0)
      rw [log_div hx0.ne' hN0.ne', div_sub_one hN0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hN0.le
      rw [mul_div_cancel₀ _ hN0.ne'] at h2
      linarith [Nat.lt_floor_add_one x]
    have hlog12 : 2 < log 12 := (lt_log_iff_exp_lt (by norm_num)).mpr <| by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_gt_d9, exp_one_lt_three]
    have hlow_x : log x - 1 ≤ ∑ n ∈ Icc 1 N, Λ n / (n : ℝ) := le_of_mul_le_mul_left (by
      linarith [Stirling.le_log_factorial_stirling (by omega : N ≠ 0),
        (sum_vonMangoldt_mul_div_sub_bounds N).1,
        show log (12 : ℝ) = log 2 + log 6 by
          rw [show (12 : ℝ) = 2 * 6 by norm_num, log_mul (by norm_num) (by norm_num)],
        log_le_log (by norm_num) (by exact_mod_cast h2 : (2 : ℝ) ≤ N),
        log_le_log (by norm_num) (by linarith [pi_gt_three] : (6 : ℝ) ≤ 2 * π)]) hN0
    exact abs_le.mpr ⟨by linarith [log_le_log hN0 (Nat.floor_le (by linarith))],
      by linarith [(abs_le.mp (abs_sum_vonMangoldt_div_sub_log_le hN1)).2,
        log_le_log hN0 (Nat.floor_le (by linarith))]⟩

/-! ### Mertens' second theorem via Abel summation -/

private lemma primesLE_sum_monotone {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) :
    Monotone (fun t : ℝ => ∑ p ∈ Nat.primesLE ⌊t⌋₊, g p) := fun _ _ hxy =>
  sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hxy)) fun _ _ _ => hg _

private lemma hasDerivAt_inv_log {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun u => (log u)⁻¹) (-(t * log t ^ 2)⁻¹) t := by
  have hne : t ≠ 0 ∧ log t ≠ 0 := ⟨by linarith, (log_pos (by linarith)).ne'⟩
  exact ((hasDerivAt_log hne.1).inv hne.2).congr_deriv (by field_simp [hne.1, hne.2])

private lemma integrableOn_inv_mul_log_sq_Icc {a b : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t : ℝ => (t * log t ^ 2)⁻¹) (Set.Icc a b) := by
  refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousWithinAt.inv₀ ?_ ?_
  · have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := simp [ht0]))
  · exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (log_pos (by linarith [ht.1])).ne')

private lemma integral_Ioc_log_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in Set.Ioc (2 : ℝ) x, log t / (t * log t ^ 2) = log (log x) - log (log 2) := by
  have hne : ∀ t ∈ Set.uIcc (2 : ℝ) x, t ≠ 0 ∧ log t ≠ 0 := fun t ht => by
    rw [Set.uIcc_of_le hx] at ht
    exact ⟨by linarith [ht.1], (log_pos (by linarith [ht.1])).ne'⟩
  rw [← intervalIntegral.integral_of_le hx]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      ((hasDerivAt_log (hne t ht).1).log (hne t ht).2).congr_deriv (by
        field_simp [(hne t ht).1, (hne t ht).2]))
    (ContinuousOn.intervalIntegrable fun t ht =>
      (by fun_prop (disch := simp [(hne t ht).1, (hne t ht).2]) :
        ContinuousAt _ t).continuousWithinAt)

private theorem sum_primesLE_inv_eq_abel {x : ℝ} (_hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / (p : ℝ)) / log x +
        ∫ t in Set.Ioc 2 x, (∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ)) / (t * log t ^ 2) := by
  let c : ℕ → ℝ := fun n => if n.Prime then log n / (n : ℝ) else 0
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, c k = ∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ) :=
    fun t => by rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) x, deriv (fun u => (log u)⁻¹) t = -(t * log t ^ 2)⁻¹ :=
    fun t ht => (hasDerivAt_inv_log ht.1).deriv
  have habel := sum_mul_eq_sub_integral_mul₁ c (by simp [c]) (by simp [c, Nat.not_prime_one]) x
    (fun t ht => (hasDerivAt_inv_log ht.1).differentiableAt)
    (((integrableOn_inv_mul_log_sq_Icc le_rfl).neg).congr_fun
      (fun t ht => (hf_deriv t ht).symm) measurableSet_Icc)
  rw [show ∑ k ∈ Icc 0 ⌊x⌋₊, (log k)⁻¹ * c k = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ by
      rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter]
      exact sum_congr rfl fun k _ => by
        by_cases hk : k.Prime
        · simp only [c, hk, ↓reduceIte]
          field_simp [(log_pos (show (1 : ℝ) < k by exact_mod_cast hk.one_lt)).ne']
        · simp [c, hk],
    hsum_c x, show ∫ t in Set.Ioc (2 : ℝ) x,
      deriv (fun u => (log u)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc (2 : ℝ) x,
        (∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ)) / (t * log t ^ 2) by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [hf_deriv t (Set.Ioc_subset_Icc_self ht), hsum_c t]
        ring] at habel
  rw [habel]
  simp only [div_eq_mul_inv]
  ring

private lemma integral_Ioi_two_div_mul_log_sq {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t => 2 * (t * log t ^ 2)⁻¹) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, 2 * (t * log t ^ 2)⁻¹ = 2 / log a := by
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt (fun u => -(2 * (log u)⁻¹)) (2 * (t * log t ^ 2)⁻¹) t :=
    fun t ht => (((hasDerivAt_inv_log (ha.trans ht)).const_mul 2).fun_neg).congr_deriv (by ring)
  have hpos : ∀ t ∈ Set.Ioi a, 0 ≤ 2 * (t * log t ^ 2)⁻¹ := fun t ht => by
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have hlt0 : 0 < log t := log_pos (by linarith [Set.mem_Ioi.mp ht])
    positivity
  have htend : Tendsto (fun u => -(2 * (log u)⁻¹)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.div_atTop tendsto_log_atTop).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend,
    (integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend).trans ?_⟩
  ring

private lemma norm_mertensFirstErr_div_le {t : ℝ} (ht : 2 < t) :
    ‖((∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ)) - log t) / (t * log t ^ 2)‖ ≤
      2 * (t * log t ^ 2)⁻¹ := by
  have hden : 0 < t * log t ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (log_pos (by linarith)))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (abs_sum_primesLE_log_div_sub_log_le (by linarith))
    (inv_nonneg.mpr hden.le)

private lemma integrableOn_mertensFirstErr_div_Ioi {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t =>
      ((∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ)) - log t) / (t * log t ^ 2)) (Set.Ioi a) := by
  refine (integral_Ioi_two_div_mul_log_sq ha).1.mono' ?_ ?_
  · exact (((primesLE_sum_monotone fun p => div_nonneg (log_natCast_nonneg p)
      (Nat.cast_nonneg p)).measurable.sub measurable_log).div
      (measurable_id.mul (measurable_log.pow_const 2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_mertensFirstErr_div_le (ha.trans_lt (Set.mem_Ioi.mp ht))

private noncomputable def meisselMertensIntegral : ℝ :=
  1 - log (log 2) + ∫ t in Set.Ioi (2 : ℝ),
    ((∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ)) - log t) / (t * log t ^ 2)

private lemma abs_sum_primesLE_inv_sub_log_log_sub_integral_le {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ - log (log x) - meisselMertensIntegral| ≤ 4 / log x := by
  let S : ℝ → ℝ := fun t => ∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ)
  let f : ℝ → ℝ := fun t => (S t - log t) / (t * log t ^ 2)
  have hlogx : 0 < log x := log_pos (by linarith)
  have hint_full : IntegrableOn f (Set.Ioi 2) := integrableOn_mertensFirstErr_div_Ioi le_rfl
  have hint_tail : IntegrableOn f (Set.Ioi x) := hint_full.mono_set (Set.Ioi_subset_Ioi hx)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hint_full hint_tail
  rw [intervalIntegral.integral_of_le hx] at hsplit
  have hIoc_split : ∫ t in Set.Ioc 2 x, S t / (t * log t ^ 2) =
      (log (log x) - log (log 2)) + ∫ t in Set.Ioc 2 x, f t := by
    have h2 : IntegrableOn (fun t => log t / (t * log t ^ 2)) (Set.Ioc (2 : ℝ) x) := by
      refine ContinuousOn.integrableOn_Icc (fun t ht => ?_) |>.mono_set Set.Ioc_subset_Icc_self
      have hne : t ≠ 0 ∧ log t ≠ 0 := ⟨by linarith [ht.1], (log_pos (by linarith [ht.1])).ne'⟩
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := simp [hne.1, hne.2]))
    rw [← integral_Ioc_log_div_mul_log_sq hx,
      ← integral_add h2 (hint_full.mono_set Set.Ioc_subset_Ioi_self)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by simp only [f]; ring
  have heq : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ - log (log x) - meisselMertensIntegral =
      (S x - log x) / log x - ∫ t in Set.Ioi x, f t := by
    dsimp only [meisselMertensIntegral]
    rw [sum_primesLE_inv_eq_abel hx, hIoc_split, ← hsplit]
    have hdiv : S x / log x - 1 = (S x - log x) / log x := by field_simp [hlogx.ne']
    linarith
  have hhead : |(S x - log x) / log x| ≤ 2 / log x := by
    rw [abs_div, abs_of_pos hlogx]
    exact div_le_div_of_nonneg_right (abs_sum_primesLE_log_div_sub_log_le (by linarith)) hlogx.le
  obtain ⟨hint_g, hval⟩ := integral_Ioi_two_div_mul_log_sq hx
  have htail_bd : |∫ t in Set.Ioi x, f t| ≤ 2 / log x :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm f).trans
      ((setIntegral_mono_on hint_tail.norm hint_g measurableSet_Ioi fun t ht =>
        norm_mertensFirstErr_div_le (hx.trans_lt (Set.mem_Ioi.mp ht))).trans hval.le)
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add hhead htail_bd).trans_eq (by ring))

/-! ### Relating the Meissel–Mertens constant to `γ` via `ζ(s)` -/

private lemma abs_log_one_sub_add_le_sq {y : ℝ} (hy1 : y ≤ 1 / 2) :
    |-log (1 - y) - y| ≤ y ^ 2 := by
  have hlow := neg_sub_sq_le_log_one_sub hy1
  have hupp := log_le_sub_one_of_pos (by linarith : 0 < 1 - y)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_log_one_sub_prime_inv_le {p : ℕ} (hp : p.Prime) :
    |log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹| ≤ ((p : ℝ)⁻¹) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hinv_half : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hp2
  simpa only [← abs_neg (-log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹),
    show -(-log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹) = log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹ by ring] using
    abs_log_one_sub_add_le_sq hinv_half

/-- Convergence certificate for `meisselMertensConstant`: the series
`∑' p : Nat.Primes, (Real.log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)` converges absolutely. -/
theorem summable_log_one_sub_inv_add_inv :
    Summable (fun p : Nat.Primes => log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹) := by
  have hsq : Summable (fun p : Nat.Primes => ((p : ℝ)⁻¹) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      Nat.Primes.coe_nat_injective).congr fun p => by simp
  exact Summable.of_norm_bounded hsq fun p =>
    Real.norm_eq_abs _ ▸ abs_log_one_sub_prime_inv_le p.prop

/-- The **Meissel–Mertens constant**,
`M = γ + ∑' p : Nat.Primes, (Real.log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)`. -/
@[expose] noncomputable def meisselMertensConstant : ℝ :=
  Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)

private lemma norm_neg_log_one_sub_rpow_sub_le {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    ‖-log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)‖ ≤ (p : ℝ) ^ (-2 : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hy_half : (p : ℝ) ^ (-s) ≤ 1 / 2 :=
    (rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -s ≤ -1)).trans
      ((rpow_neg_one _).symm ▸ (by rw [one_div]; exact inv_anti₀ two_pos hp2))
  have hsq : ((p : ℝ) ^ (-s)) ^ 2 ≤ (p : ℝ) ^ (-2 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    refine rpow_le_rpow_of_exponent_le (by linarith) ?_
    norm_num
    linarith
  exact (Real.norm_eq_abs _).symm ▸ (abs_log_one_sub_add_le_sq hy_half).trans hsq

private lemma sum_primesLE_inv_le_one_add_log_rpow {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 1 ≤ t) :
    ∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹ ≤ (1 + δ⁻¹) * t ^ δ := by
  have hhar : ∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹ ≤ 1 + log t :=
    (sum_le_sum_of_subset_of_nonneg (fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩)
      fun _ _ _ => by positivity).trans <|
      (by rw [harmonic_eq_sum_Icc]; push_cast; rfl :
        ∑ i ∈ Icc 1 ⌊t⌋₊, (i : ℝ)⁻¹ = (harmonic ⌊t⌋₊ : ℝ)) ▸
        harmonic_floor_le_one_add_log t ht
  linarith [(log_le_rpow_div (by linarith) hδ : log t ≤ t ^ δ / δ),
    one_le_rpow ht hδ.le, show t ^ δ + t ^ δ / δ = (1 + δ⁻¹) * t ^ δ by ring]

private lemma integrableOn_primeRecip_mul_rpow {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t : ℝ => (∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) * t ^ (-s)) (Set.Ioi 2) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -1 - (s - 1) / 2) (by linarith) zero_lt_two).const_mul
    (1 + ((s - 1) / 2)⁻¹)).mono'
    (((primesLE_sum_monotone fun _ => by positivity).measurable.mul
      (measurable_id.pow_const (-s))).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sum_nonneg fun _ _ => by positivity),
    abs_of_nonneg (rpow_nonneg ht0.le _)]
  exact (mul_le_mul_of_nonneg_right (sum_primesLE_inv_le_one_add_log_rpow (δ := (s - 1) / 2)
    (by linarith) (by linarith [Set.mem_Ioi.mp ht])) (rpow_nonneg ht0.le _)).trans_eq (by
    rw [mul_assoc, ← rpow_add ht0]
    congr 2
    ring)

private lemma tendsto_primeRecip_rpow_zero {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (-(s - 1)) * ∑ k ∈ Icc 0 n, (if k.Prime then (k : ℝ)⁻¹ else 0)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (g := fun n : ℕ => (1 + ((s - 1) / 2)⁻¹) * (n : ℝ) ^ (-((s - 1) / 2))) ?_ <| by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (s - 1) / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (1 + ((s - 1) / 2)⁻¹))
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp_rw [norm_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (rpow_nonneg (by positivity) _), show ∑ k ∈ Icc 0 n,
      (if k.Prime then (k : ℝ)⁻¹ else 0) = ∑ p ∈ Nat.primesLE ⌊(n : ℝ)⌋₊, (p : ℝ)⁻¹ by
    rw [Nat.floor_natCast, Nat.primesLE_eq_filter_Icc_zero, sum_filter],
    abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  exact (mul_le_mul_of_nonneg_left (sum_primesLE_inv_le_one_add_log_rpow (δ := (s - 1) / 2)
    (by linarith) (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n))
    (rpow_nonneg (by positivity) _)).trans_eq
    (by rw [mul_left_comm, ← rpow_add (by positivity)]; congr 2; ring)

private lemma primeRecip_mul_deriv_rpow_isBigO {s : ℝ} (hs : 1 < s) :
    (fun t : ℝ => (-(s - 1) * t ^ (-s)) * ∑ k ∈ Icc 0 ⌊t⌋₊, if k.Prime then (k : ℝ)⁻¹ else 0)
      =O[atTop] (fun t : ℝ => t ^ (-1 - (s - 1) / 2)) := by
  refine Asymptotics.IsBigO.of_bound ((s - 1) * (1 + ((s - 1) / 2)⁻¹)) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  simp_rw [norm_mul, Real.norm_eq_abs]
  rw [show ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then (k : ℝ)⁻¹ else 0) =
      ∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹ by rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter],
    abs_neg, abs_of_pos (by linarith : 0 < s - 1), abs_of_nonneg (rpow_nonneg (by positivity) _),
    abs_of_nonneg (sum_nonneg fun _ _ => by positivity),
    abs_of_nonneg (rpow_nonneg (by positivity) _)]
  exact (mul_le_mul_of_nonneg_left (sum_primesLE_inv_le_one_add_log_rpow (δ := (s - 1) / 2)
    (by linarith) (by linarith)) (by positivity)).trans_eq (by
    rw [mul_assoc, mul_left_comm (t ^ (-s)), ← mul_assoc, ← rpow_add (by linarith)]
    congr 2; ring)

private lemma integral_Ioc_one_two_primeRecip_zero {s : ℝ} :
    ∫ t in (1 : ℝ)..2, (-(s - 1) * t ^ (-s)) *
      ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then (k : ℝ)⁻¹ else 0) = 0 := by
  rw [intervalIntegral.integral_of_le one_le_two, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have hfl : ⌊t⌋₊ ≤ 1 := Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith [ht.1])).mpr ht.2)
  have hemp : Nat.primesLE ⌊t⌋₊ = ∅ := by
    interval_cases ⌊t⌋₊ <;> simp [Nat.primesLE_zero, Nat.primesLE_one]
  rw [← sum_filter, ← Nat.primesLE_eq_filter_Icc_zero, hemp, sum_empty, mul_zero]

private theorem tsum_prime_rpow_neg_eq_abel {s : ℝ} (hs : 1 < s) :
    ∑' p : Nat.Primes, (p : ℝ) ^ (-s) =
      (s - 1) * ∫ t in Set.Ioi (2 : ℝ),
        (∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) * t ^ (-s) := by
  let c : ℕ → ℝ := fun n => if n.Prime then (n : ℝ)⁻¹ else 0
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), deriv (fun u : ℝ => u ^ (-(s - 1))) t =
      -(s - 1) * t ^ (-s) := fun t ht =>
    (((hasDerivAt_id' t).rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')).deriv).trans
      (by rw [one_mul, show -(s - 1) - 1 = -s by ring])
  have hf_int : LocallyIntegrableOn (deriv (fun u : ℝ => u ^ (-(s - 1)))) (Set.Ici (1 : ℝ)) :=
    (ContinuousOn.congr (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
      Or.inl (zero_lt_one.trans_le (Set.mem_Ici.mp ht)).ne'))
      fun t ht => hf_deriv t (zero_lt_one.trans_le ht)).locallyIntegrableOn measurableSet_Ici
  have hg_dom : (fun t => deriv (fun u : ℝ => u ^ (-(s - 1))) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
      =O[atTop] (fun t => t ^ (-1 - (s - 1) / 2)) :=
    (primeRecip_mul_deriv_rpow_isBigO hs).congr'
      (Eventually.mono (eventually_ge_atTop (2 : ℝ)) fun t ht =>
        congrArg (· * _) (hf_deriv t (Set.mem_Ioi.mpr (by linarith))).symm)
      (.of_forall fun _ => rfl)
  have hg_int : IntegrableAtFilter (fun t : ℝ => t ^ (-1 - (s - 1) / 2)) atTop volume :=
    ⟨Set.Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one⟩
  have habel := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c (by simp [c])
    (fun t ht => differentiableAt_fun_id.rpow_const (Or.inl (by linarith [Set.mem_Ici.mp ht])))
    hf_int (tendsto_primeRecip_rpow_zero hs) hg_dom hg_int
  have hfun : (fun k : ℕ => if k.Prime then (k : ℝ) ^ (-s) else 0) =
      fun k : ℕ => (k : ℝ) ^ (-(s - 1)) * c k := funext fun k => by
    by_cases hk : k.Prime
    · simp only [c, hk, ↓reduceIte]
      rw [← rpow_neg_one, ← rpow_add (by exact_mod_cast hk.pos), show -(s - 1) + -1 = -s by ring]
    · simp [c, hk]
  have hsum : HasSum (fun k : ℕ => (k : ℝ) ^ (-(s - 1)) * c k)
      (∑' p : Nat.Primes, (p : ℝ) ^ (-s)) :=
    hfun ▸ (Nat.Primes.hasSum_iff_hasSum_ite (fun k : ℕ => (k : ℝ) ^ (-s))).mp
      (Nat.Primes.summable_rpow.mpr (by linarith : -s < -1)).hasSum
  have hlhs := (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun n => by rw [Function.comp_apply, Nat.range_succ_eq_Icc_zero])
  have hloc := (integrableOn_Ici_iff_integrableOn_Ioi).mp <|
    (locallyIntegrableOn_mul_sum_Icc c zero_le_one hf_int).integrableOn_of_isBigO_atTop
      hg_dom hg_int
  have hsplit := intervalIntegral.integral_interval_add_Ioi hloc
    (hloc.mono_set (Set.Ioi_subset_Ioi one_le_two))
  have hIoc0 : ∫ t in (1 : ℝ)..2,
      deriv (fun u : ℝ => u ^ (-(s - 1))) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k = 0 :=
    (intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le one_le_two] at ht
      rw [hf_deriv t (Set.mem_Ioi.mpr (by linarith [ht.1]))]).trans
      (integral_Ioc_one_two_primeRecip_zero (s := s))
  have hIoi_eq : ∫ t in Set.Ioi (2 : ℝ),
      deriv (fun u : ℝ => u ^ (-(s - 1))) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      -(s - 1) * ∫ t in Set.Ioi (2 : ℝ), (∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) * t ^ (-s) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [hf_deriv t (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp ht])),
        Nat.primesLE_eq_filter_Icc_zero, sum_filter]; ring
  rw [show (s - 1) * ∫ t in Set.Ioi (2 : ℝ), (∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) * t ^ (-s) =
      0 - ∫ t in Set.Ioi (1 : ℝ),
        deriv (fun u : ℝ => u ^ (-(s - 1))) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k by linarith]
  exact tendsto_nhds_unique hlhs habel

private lemma tendsto_zeta_real_eulerProduct_log :
    Tendsto (fun s : ℝ =>
      (∑' p : Nat.Primes, (p : ℝ) ^ (-s) + log (s - 1)) +
        ∑' p : Nat.Primes, (-log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  refine ((Asymptotics.isLittleO_one_iff ℝ).mp
    log_riemannZeta_add_log_sub_isLittleO_ofReal).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have heul := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) (by simpa using hs)
  have hterm_c (p : Nat.Primes) : -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) =
      ((-log (1 - (p : ℝ) ^ (-s)) : ℝ) : ℂ) := by
    have hpos : 0 < 1 - (p : ℝ) ^ (-s) := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast p.prop.one_lt : (1 : ℝ) < p) (by linarith))
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log hpos.le, Complex.ofReal_neg]
  simp_rw [hterm_c, ← Complex.ofReal_tsum, ← Complex.ofReal_exp] at heul
  have hzeta_re : (riemannZeta (s : ℂ)).re = exp (∑' p : Nat.Primes, -log (1 - (p : ℝ) ^ (-s))) :=
    by rw [← heul, Complex.ofReal_re]
  rw [hzeta_re, log_exp]
  symm
  rw [add_right_comm, ← (Nat.Primes.summable_rpow.mpr (by linarith :
      -s < -1)).tsum_add (Summable.of_norm_bounded (Nat.Primes.summable_rpow.mpr
      (by norm_num : (-2 : ℝ) < -1)) (norm_neg_log_one_sub_rpow_sub_le hs))]
  exact congrArg (· + log (s - 1)) (tsum_congr fun _ => by ring)

private lemma tendsto_tsum_log_one_sub_inv_sub_inv :
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, (-log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑' p : Nat.Primes, (-log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹))) := by
  refine tendsto_tsum_of_dominated_convergence
    (Nat.Primes.summable_rpow.mpr (by norm_num : (-2 : ℝ) < -1)) (fun p => ?_)
    (Filter.Eventually.mono self_mem_nhdsWithin fun s hs p => norm_neg_log_one_sub_rpow_sub_le hs p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h1 : 0 < 1 - (p : ℝ) ^ (-1 : ℝ) := by
    rw [rpow_neg_one]
    linarith [inv_anti₀ two_pos hp2]
  have hc : ContinuousAt (fun s : ℝ => -log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)) 1 := by
    have hr : ContinuousAt (fun s : ℝ => (p : ℝ) ^ (-s)) 1 :=
      (continuousAt_const.rpow continuousAt_id.neg (Or.inl (by linarith))).comp continuousAt_id
    exact ((continuousAt_const.sub hr).log h1.ne').neg.sub hr
  simpa [rpow_neg_one] using hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_tsum_prime_rpow_add_log :
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, (p : ℝ) ^ (-s) + log (s - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (meisselMertensConstant - Real.eulerMascheroniConstant)) := by
  have hneg : -(∑' p : Nat.Primes, (-log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹)) =
      meisselMertensConstant - Real.eulerMascheroniConstant := by
    unfold meisselMertensConstant
    rw [← tsum_neg,
      show ∑' p : Nat.Primes, -(-log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹) =
        ∑' p : Nat.Primes, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹) from tsum_congr fun _ => by ring]
    ring
  simpa [zero_sub, hneg] using
    tendsto_zeta_real_eulerProduct_log.sub tendsto_tsum_log_one_sub_inv_sub_inv

private lemma exists_large_inv_log_lt {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ T : ℝ, 2 ≤ T ∧ c / log T < ε := by
  refine ⟨max 2 (exp (c / ε + 1)), le_max_left _ _, ?_⟩
  have hc_lt : c / ε < log (max 2 (exp (c / ε + 1))) :=
    lt_of_lt_of_le (by linarith) ((le_log_iff_exp_le (by positivity)).mpr (le_max_right _ _))
  exact (div_lt_iff₀ (lt_trans (by positivity) hc_lt)).mpr
    (((div_lt_iff₀ hε).mp hc_lt).trans_eq (mul_comm _ _))

private lemma integrableOn_mul_rpow_of_bound_div_log {f : ℝ → ℝ} {C s : ℝ}
    (hf_meas : Measurable f) (hs : 1 < s)
    (hbound : ∀ ⦃t : ℝ⦄, 2 ≤ t → |f t| ≤ C / log t) :
    IntegrableOn (fun t : ℝ => f t * t ^ (-s)) (Set.Ioi (2 : ℝ)) := by
  have hC : 0 ≤ C := by
    have h := (le_div_iff₀ (log_pos one_lt_two)).mp ((abs_nonneg (f 2)).trans (hbound le_rfl))
    linarith
  refine ((integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) zero_lt_two).const_mul
    (C / log 2)).mono' (hf_meas.aestronglyMeasurable.restrict.mul
      ((continuousOn_id.rpow_const fun t ht => Or.inl
        (zero_lt_two.trans (Set.mem_Ioi.mp ht)).ne').aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (by linarith) _)]
  exact mul_le_mul_of_nonneg_right ((hbound ht2).trans
    (div_le_div_of_nonneg_left hC (log_pos one_lt_two) (log_le_log zero_lt_two ht2)))
    (rpow_nonneg (by linarith) _)

private theorem tendsto_sub_one_mul_integral_Ioi_zero_of_bound_div_log {f : ℝ → ℝ} {C : ℝ}
    (hf_meas : Measurable f) (hbound : ∀ ⦃t : ℝ⦄, 2 ≤ t → |f t| ≤ C / log t) :
    Tendsto (fun s : ℝ => (s - 1) * ∫ t in Set.Ioi (2 : ℝ), f t * t ^ (-s))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 ≤ C := by
    have h := (le_div_iff₀ (log_pos one_lt_two)).mp ((abs_nonneg (f 2)).trans (hbound le_rfl))
    linarith
  let M := C + 1
  have hM_pos : 0 < M := by linarith
  have hboundM : ∀ ⦃t : ℝ⦄, 2 ≤ t → |f t| ≤ M / log t := fun t ht =>
    (hbound ht).trans (div_le_div_of_nonneg_right (by linarith) (log_nonneg (by linarith)))
  obtain ⟨T, hT2, hT_log⟩ := exists_large_inv_log_lt hM_pos (half_pos hε)
  have hdelta_lim : Tendsto (fun s : ℝ => (s - 1) * ((T - 2) * (M / log 2))) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
    by simpa using (((continuous_sub_right (1 : ℝ)).continuousAt.tendsto (x := (1 : ℝ))).mono_left
      nhdsWithin_le_nhds).mul_const ((T - 2) * (M / log 2))
  filter_upwards [self_mem_nhdsWithin,
    hdelta_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))] with s (hs : 1 < s) hsmall
  have hint_full := integrableOn_mul_rpow_of_bound_div_log hf_meas hs hboundM
  have hsplit := intervalIntegral.integral_interval_add_Ioi hint_full
    (hint_full.mono_set (Set.Ioi_subset_Ioi hT2))
  rw [intervalIntegral.integral_of_le hT2] at hsplit
  have hle : ∀ (S : Set ℝ) (g : ℝ → ℝ), MeasurableSet S → (∀ t ∈ S, 0 ≤ t) →
      IntegrableOn (fun t => f t * t ^ (-s)) S → IntegrableOn g S →
      (∀ t ∈ S, |f t| * t ^ (-s) ≤ g t) →
      |(s - 1) * ∫ t in S, f t * t ^ (-s)| ≤ (s - 1) * ∫ t in S, g t :=
    fun S g hSm hS0 hfi hgi hfg => by
      rw [abs_mul, abs_of_pos (by linarith : 0 < s - 1)]
      refine mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸
        norm_integral_le_integral_norm _).trans (setIntegral_mono_on hfi.norm hgi hSm
        fun t ht => ?_)) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (hS0 t ht) _)]
      exact hfg t ht
  have hnorm1 : |(s - 1) * ∫ t in Set.Ioc 2 T, f t * t ^ (-s)| < ε / 2 := by
    refine (hle _ _ measurableSet_Ioc (fun t ht => by linarith [ht.1])
      (hint_full.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_const (C := M / log 2) (by simp)) fun t ht => ?_).trans_lt ?_
    · exact (mul_le_mul_of_nonneg_right ((hboundM ht.1.le).trans (div_le_div_of_nonneg_left
        hM_pos.le (log_pos one_lt_two) (log_le_log zero_lt_two ht.1.le)))
        (rpow_nonneg (by linarith [ht.1]) _)).trans (mul_le_of_le_one_right (by positivity)
        (rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)))
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT2]
      exact hsmall
  have hnorm2 : |(s - 1) * ∫ t in Set.Ioi T, f t * t ^ (-s)| ≤ ε / 2 := by
    refine (hle _ _ measurableSet_Ioi (fun t ht => by linarith [Set.mem_Ioi.mp ht])
      (hint_full.mono_set (Set.Ioi_subset_Ioi hT2))
      ((integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) (by linarith)).const_mul (ε / 2))
      fun t ht => ?_).trans ?_
    · have htT : T ≤ t := (Set.mem_Ioi.mp ht).le
      exact mul_le_mul_of_nonneg_right ((hboundM (hT2.trans htT)).trans
        ((div_le_div_of_nonneg_left hM_pos.le (log_pos (by linarith))
          (log_le_log (by linarith) htT)).trans hT_log.le)) (rpow_nonneg (by linarith) _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -s) (by linarith) (by linarith),
        show (-s + 1 : ℝ) = 1 - s by ring, show (s - 1) * ((ε / 2) * (-(T ^ (1 - s)) / (1 - s))) =
          (ε / 2) * T ^ (1 - s) by field_simp [show 1 - s ≠ 0 by linarith]; ring]
      exact mul_le_of_le_one_right (by positivity)
        (rpow_le_one_of_one_le_of_nonpos (show 1 ≤ T by linarith) (show 1 - s ≤ 0 by linarith))
  simpa [Real.dist_eq, ← hsplit, mul_add] using (abs_add_le _ _).trans_lt (by linarith)

private lemma tendsto_rpow_Ioc_one_two_log_log_zero :
    Tendsto (fun s : ℝ => (s - 1) * ∫ t in Set.Ioc (1 : ℝ) 2, log (log t) * t ^ (-s))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  let I₂ := ∫ t in Set.Ioc (1 : ℝ) 2, 4 * ‖log (log t) * t ^ (-2 : ℝ)‖
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ (by simpa using (((continuous_sub_right (1 : ℝ)).continuousAt.tendsto
      (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const I₂))
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr hs)]
  refine mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on ((integrableOn_log_log_mul_rpow hs).mono_set
      Set.Ioc_subset_Ioi_self).norm (((integrableOn_log_log_mul_rpow one_lt_two).mono_set
      Set.Ioc_subset_Ioi_self).norm.const_mul 4) measurableSet_Ioc fun t ht => ?_)) (by linarith)
  have hpow : t ^ (-s) ≤ 4 * t ^ (-2 : ℝ) := (rpow_le_one_of_one_le_of_nonpos ht.1.le
    (by linarith)).trans <| by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, rpow_intCast]
      linarith [inv_anti₀ (pow_pos (by linarith [ht.1]) 2)
        (by nlinarith [ht.1, ht.2] : t ^ (2 : ℕ) ≤ 4),
        show (t ^ (-2 : ℤ) : ℝ) = (t ^ (2 : ℕ))⁻¹ by rw [zpow_neg]; norm_cast]
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (by linarith [ht.1] : 0 ≤ t) _),
    mul_left_comm] using mul_le_mul_of_nonneg_left hpow (abs_nonneg (log (log t)))

private lemma meisselMertensIntegral_eq_meisselMertensConstant :
    meisselMertensIntegral = meisselMertensConstant := by
  set M := meisselMertensIntegral
  let err : ℝ → ℝ := fun t => ∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹ - log (log t) - M
  have htail_zero := tendsto_sub_one_mul_integral_Ioi_zero_of_bound_div_log
    (((primesLE_sum_monotone fun _ => by positivity).measurable.sub
      (measurable_log.comp measurable_log)).sub measurable_const)
    fun _ ht => abs_sum_primesLE_inv_sub_log_log_sub_integral_le ht
  have heq : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      ∑' p : Nat.Primes, (p : ℝ) ^ (-s) + log (s - 1) - (M - Real.eulerMascheroniConstant) =
        (s - 1) * (∫ t in Set.Ioi (2 : ℝ), err t * t ^ (-s)) + M * ((2 : ℝ) ^ (1 - s) - 1) -
        (s - 1) * (∫ t in Set.Ioc (1 : ℝ) 2, log (log t) * t ^ (-s)) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have h1 := integrableOn_primeRecip_mul_rpow hs
    have h2 := (integrableOn_log_log_mul_rpow hs).mono_set (Set.Ioi_subset_Ioi one_le_two)
    have hint_diff : ∫ t in Set.Ioi (2 : ℝ), err t * t ^ (-s) =
        (∫ t in Set.Ioi (2 : ℝ), (∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) * t ^ (-s)) -
        (∫ t in Set.Ioi (2 : ℝ), log (log t) * t ^ (-s)) -
        (∫ t in Set.Ioi (2 : ℝ), M * t ^ (-s)) := by
      rw [← integral_sub h1 h2, ← integral_sub (g := fun t => M * t ^ (-s)) (by exact h1.sub h2)
        ((integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) zero_lt_two).const_mul M)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [err]; ring
    have hloglog_split :=
      intervalIntegral.integral_interval_add_Ioi (integrableOn_log_log_mul_rpow hs) h2
    rw [intervalIntegral.integral_of_le one_le_two] at hloglog_split
    have hconst_int : (s - 1) * ∫ t in Set.Ioi (2 : ℝ), M * t ^ (-s) = M * (2 : ℝ) ^ (1 - s) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -s) (by linarith) zero_lt_two,
        show (-s + 1 : ℝ) = 1 - s by ring]; field_simp [show 1 - s ≠ 0 by linarith]; ring
    rw [tsum_prime_rpow_neg_eq_abel hs, Real.eulerMascheroniConstant_eq_neg_integral_log_log hs,
      hint_diff, ← hloglog_split, mul_sub, mul_sub, hconst_int]; ring
  have h2pow : Tendsto (fun s : ℝ => M * ((2 : ℝ) ^ (1 - s) - 1)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using (by fun_prop : ContinuousAt
      (fun s : ℝ => M * ((2 : ℝ) ^ (1 - s) - 1)) 1).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_int : Tendsto (fun s : ℝ => ∑' p : Nat.Primes, (p : ℝ) ^ (-s) + log (s - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (M - Real.eulerMascheroniConstant)) := by
    simpa using (((htail_zero.add h2pow).sub tendsto_rpow_Ioc_one_two_log_log_zero).congr'
      (heq.mono fun _ h => h.symm)).add_const (M - Real.eulerMascheroniConstant)
  linarith [tendsto_nhds_unique hlim_int tendsto_tsum_prime_rpow_add_log]

/-- Unregistered supporting step toward `#18008` (not yet the registered cited endpoint), after
`[Mertens1874]` and `[MontgomeryVaughan2007]`: explicit bound
`|∑ p ∈ Nat.primesLE ⌊x⌋₊, p⁻¹ - log (log x) - meisselMertensConstant| ≤ 4 / log x`
for every real `x ≥ 2`. -/
theorem abs_sum_primesLE_inv_sub_log_log_sub_constant_le {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ - log (log x) - meisselMertensConstant| ≤ 4 / log x := by
  rw [← meisselMertensIntegral_eq_meisselMertensConstant]
  exact abs_sum_primesLE_inv_sub_log_log_sub_integral_le hx

/-- Unregistered supporting step toward `#18008` (not yet the registered cited endpoint), after
`[Mertens1874]` and `[MontgomeryVaughan2007]`: `ℕ`-indexed asymptotic limit
`∑ p ∈ Nat.primesLE N, p⁻¹ - Real.log (Real.log N) → meisselMertensConstant` as `N → ∞`. -/
theorem tendsto_sum_primesLE_inv_sub_log_log :
    Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ - log (log N))
      atTop (𝓝 meisselMertensConstant) := by
  rw [Metric.tendsto_atTop]; rintro ε hε
  obtain ⟨T, hT2, hT_lt⟩ := exists_large_inv_log_lt (by norm_num : (0 : ℝ) < 4) hε
  refine ⟨max 2 (⌊T⌋₊ + 1), fun N hN => ?_⟩
  have hm2 := Nat.floor_natCast (R := ℝ) N ▸
    abs_sum_primesLE_inv_sub_log_log_sub_constant_le (x := (N : ℝ))
      (by exact_mod_cast (le_max_left 2 _).trans hN)
  refine (Real.dist_eq _ _).trans_lt (hm2.trans_lt ((div_le_div_of_nonneg_left (by norm_num)
    (log_pos (by linarith)) (log_le_log (by linarith) ((Nat.lt_floor_add_one T).le.trans
      (by exact_mod_cast (le_max_right 2 (⌊T⌋₊ + 1)).trans hN)))).trans_lt hT_lt))

/-! ### Mertens' third theorem -/

private lemma abs_tsum_primes_gt_log_one_sub_inv_add_inv_le {N : ℕ} (hN : 2 ≤ N) :
    |∑' p : Nat.Primes, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹) -
        ∑ p ∈ Nat.primesLE N, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)| ≤ 1 / (N : ℝ) := by
  let g : ℕ → ℝ := fun k => if k.Prime then log (1 - (k : ℝ)⁻¹) + (k : ℝ)⁻¹ else 0
  have hg_sum : Summable g :=
    (Nat.Primes.summable_iff_summable_ite
      (fun k : ℕ => log (1 - (k : ℝ)⁻¹) + (k : ℝ)⁻¹)).mp summable_log_one_sub_inv_add_inv
  have hinv_sum : Summable (fun k : ℕ => 1 / (((k + (N + 1) : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff (N + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have htsum_le : ∑' k : ℕ, 1 / (((k + (N + 1) : ℕ) : ℝ) ^ 2) ≤ 1 / (N : ℝ) :=
    hinv_sum.tsum_le_of_sum_le fun s => by
      have hsub : s.image (· + (N + 1)) ⊆ Ico (N + 1) (s.sup id + (N + 2)) := fun m hm => by
        rcases mem_image.mp hm with ⟨k, hk, rfl⟩
        exact mem_Ico.mpr ⟨by omega, Nat.lt_of_le_of_lt
          (Nat.add_le_add_right (Finset.le_sup (f := id) hk) (N + 1)) (by omega)⟩
      exact ((sum_image fun a _ b _ hab => by omega).symm.trans_le
        (sum_le_sum_of_subset_of_nonneg hsub (f := fun m : ℕ => 1 / ((m : ℝ) ^ 2))
          fun _ _ _ => by positivity)).trans <|
        (Finset.sum_Ico_inv_sq_le (by omega)).trans_eq (by push_cast; ring)
  rw [Nat.Primes.tsum_eq_tsum_ite (fun k : ℕ => log (1 - (k : ℝ)⁻¹) + (k : ℝ)⁻¹),
    show ∑ p ∈ Nat.primesLE N, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹) =
      ∑ k ∈ range (N + 1), g k by rw [Nat.primesLE_eq_filter_range, sum_filter],
    show ∑' k : ℕ, g k - ∑ k ∈ range (N + 1), g k = ∑' k : ℕ, g (k + (N + 1)) by
      rw [← hg_sum.sum_add_tsum_nat_add (N + 1)]; ring, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff (N + 1)).mpr hg_sum).norm).trans
    ((((summable_nat_add_iff (N + 1)).mpr hg_sum).norm.tsum_le_tsum (fun k => ?_)
      hinv_sum).trans htsum_le)
  by_cases hp : (k + (N + 1)).Prime
  · simpa [g, hp, Real.norm_eq_abs, one_div, inv_pow] using abs_log_one_sub_prime_inv_le hp
  · simp only [g, hp, ↓reduceIte, norm_zero]; positivity

private lemma prod_primesLE_one_sub_inv_pos (N : ℕ) : 0 < ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹) :=
  prod_pos fun p hp =>
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp))

/-- Unregistered supporting step toward `#18008` (not yet the registered cited endpoint), after
`[Mertens1874]` and `[HardyWright2008]`: explicit logarithmic prime-product bound
`|Real.log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - p⁻¹)) + Real.log (Real.log x) + γ| ≤ 5 / Real.log x`
for every real `x ≥ 2`. -/
theorem mertens_third_log {x : ℝ} (hx : 2 ≤ x) :
    |log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)) + log (log x) +
      Real.eulerMascheroniConstant| ≤ 5 / log x := by
  set N := ⌊x⌋₊
  have hlog_prod : log (∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)) =
      -(∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) +
        ∑ p ∈ Nat.primesLE N, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹) := by
    rw [log_prod fun p hp => (sub_pos.mpr
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp))).ne',
      ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hN_inv : 1 / (N : ℝ) ≤ 1 / log x :=
    div_le_div_of_nonneg_left zero_le_one (log_pos (by linarith))
      ((log_le_log (by linarith) (Nat.lt_floor_add_one x).le).trans
        ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)))
  let A := ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ - log (log x) - meisselMertensConstant
  let B := ∑' p : Nat.Primes, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹) -
    ∑ p ∈ Nat.primesLE N, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)
  have htri := (abs_neg A ▸ abs_sub (-A) B : |-A - B| ≤ |A| + |B|)
  rw [show log (∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)) + log (log x) +
      Real.eulerMascheroniConstant = -A - B by
    simp only [A, B, hlog_prod]
    unfold meisselMertensConstant
    ring]
  linarith [abs_sum_primesLE_inv_sub_log_log_sub_constant_le hx,
    abs_tsum_primes_gt_log_one_sub_inv_add_inv_le (Nat.le_floor (by exact_mod_cast hx)),
    show (4 : ℝ) / log x + 1 / log x = 5 / log x by ring]

/-- Unregistered supporting step toward `#18008` (not yet the registered cited endpoint), after
`[Mertens1874]` and `[HardyWright2008]`: coarse explicit product corollary
`Real.exp (-9) / Real.log x ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - p⁻¹) ≤ 3 / Real.log x` for every
real `x ≥ 2`. -/
theorem mertens_third_bounds {x : ℝ} (hx : 2 ≤ x) :
    exp (-9) / log x ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹) ∧
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹) ≤ 3 / log x := by
  have hlogx : 0 < log x := log_pos (by linarith)
  have hprod_pos := prod_primesLE_one_sub_inv_pos ⌊x⌋₊
  have hm3 := abs_le.mp (mertens_third_log hx)
  refine ⟨?_, ?_⟩
  · have h9 : Real.eulerMascheroniConstant + 5 / log x ≤ 9 := by
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) < 0.69)
        ((log_two_gt_d9.le.trans' (by norm_num) : (0.69 : ℝ) ≤ log 2).trans
          (log_le_log zero_lt_two hx)),
        Real.eulerMascheroniConstant_lt_two_thirds]
    rw [← exp_log hprod_pos, div_eq_mul_inv, ← exp_log hlogx, ← exp_neg, ← exp_add]
    exact exp_le_exp.mpr (by linarith [hm3.1])
  · by_cases hx5 : log x ≤ 5
    · have h2mem : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
        Nat.mem_primesLE.mpr ⟨Nat.le_floor (by exact_mod_cast hx), Nat.prime_two⟩
      have htail_le : ∏ p ∈ (Nat.primesLE ⌊x⌋₊).erase 2, (1 - (p : ℝ)⁻¹) ≤ 1 :=
        Finset.prod_le_one₀ (fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀
          (by exact_mod_cast (Nat.one_lt_of_mem_primesLE (mem_of_mem_erase hp)).le : (1 : ℝ) ≤ p)))
          fun _ _ => sub_le_self _ (by positivity)
      have hprod_half : ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹) ≤ 1 / 2 := by
        rw [← mul_prod_erase (Nat.primesLE ⌊x⌋₊) _ h2mem,
          show 1 - ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num]
        exact mul_le_of_le_one_right (by norm_num) htail_le
      rw [le_div_iff₀ hlogx]; nlinarith
    · calc ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)
          = exp (log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹))) := (exp_log hprod_pos).symm
        _ ≤ exp (1 / 2 - log (log x)) := exp_le_exp.mpr (by linarith [hm3.2,
            Real.one_half_lt_eulerMascheroniConstant, (div_lt_one hlogx).mpr (lt_of_not_ge hx5)])
        _ = exp (1 / 2) / log x := by rw [exp_sub, exp_log hlogx]
        _ ≤ 3 / log x := div_le_div_of_nonneg_right
            ((exp_le_exp.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans exp_one_lt_three.le) hlogx.le

/-- Unregistered supporting step toward `#18008` (not yet the registered cited endpoint), after
`[Mertens1874]` and `[HardyWright2008]`: `ℕ`-indexed asymptotic prime-product limit
`Real.log N * ∏ p ∈ Nat.primesLE N, (1 - p⁻¹) → Real.exp (-γ)` as `N → ∞`. -/
theorem tendsto_log_mul_prod_primesLE_one_sub_inv :
    Tendsto (fun N : ℕ => log N * ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹))
      atTop (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  have hlog : Tendsto (fun N : ℕ => log (log N * ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ (tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) :
        Tendsto (fun N : ℕ => (5 : ℝ) / log N) atTop (𝓝 0)))
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hm3 := mertens_third_log (by exact_mod_cast hN : (2 : ℝ) ≤ N)
    rw [log_mul (log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
        (prod_primesLE_one_sub_inv_pos N).ne', Real.norm_eq_abs, sub_neg_eq_add,
      add_comm (log (log (N : ℝ))) _]
    simpa [Nat.floor_natCast] using hm3
  exact (continuous_exp.continuousAt.tendsto.comp hlog).congr'
    (Filter.Eventually.mono (eventually_ge_atTop 2) fun N hN =>
      exp_log (mul_pos (log_pos (by exact_mod_cast (by omega : 1 < N)))
        (prod_primesLE_one_sub_inv_pos N)))

/-! ### Non-vacuity checks -/

private example :
    |∑ p ∈ Nat.primesLE ⌊(100 : ℝ)⌋₊, log p / (p : ℝ) - log 100| ≤ 2 :=
  abs_sum_primesLE_log_div_sub_log_le (by norm_num)

private example :
    exp (-9) / log 100 ≤ ∏ p ∈ Nat.primesLE ⌊(100 : ℝ)⌋₊, (1 - (p : ℝ)⁻¹) ∧
      ∏ p ∈ Nat.primesLE ⌊(100 : ℝ)⌋₊, (1 - (p : ℝ)⁻¹) ≤ 3 / log 100 :=
  mertens_third_bounds (by norm_num)

end Cslib.ForMathlib.NumberTheory.Mertens
