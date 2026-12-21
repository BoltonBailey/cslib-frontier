/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.SqrtLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set

/-!
# Rescaling square-root-logarithm lower bounds

A natural-number bound at lengths `d * n` transfers to the usual real-valued
`N * √(log₂ N)` scale. If `n ≥ max d 512`, then `√(log₂ (d * n))` is at most twice
`Nat.sqrt (Nat.log 2 n)`. Consequently, a strict lower bound
`n * Nat.sqrt (Nat.log 2 (n + 2)) / K < f (d * n)` implies the real lower bound
`(d * n) * √(log₂ (d * n)) / (2 * K * d) < f (d * n)`.

The strict inequality removes the rounding loss: for natural numbers, `a / K < v`
is equivalent to `a < v * K` when `K > 0`. The infinitely-often version keeps the
coefficient `1 / (2 * K * d)` explicit. In particular, the budget `K = 12 * (A + 1)`
gives the coefficient `1 / (24 * (A + 1) * d)`.

Write `q(n) = Nat.sqrt (Nat.log 2 (n + 2))`. A size bound of
`3 * (n * q(n) / (12 * (A + 1))) + D * (n + 1) + n` permits three copies of a circuit
of size `n * q(n) / (12 * (A + 1))` and linear additional work. For any padded size `M`
between `n` and this bound, the shifted exponent `A * (M + 1) / q(M)` is at most `n / 2`
once `q(n) ≥ 8 * A * (D + 1)`.

These are natural-number inequalities, including every division and square-root rounding.
They provide the arithmetic for transferring the quantitative counting bound to a circuit
lower bound; they do not assert a complexity-class separation. The coefficient `A` remains
an explicit parameter. The overhead coefficient `D` affects the starting length, not the
coefficient `12 * (A + 1)` in the circuit-size budget.

Bounds on the scale `n / √⌊log₂ n⌋` that compare it with `n`, behind the separations of the counting
simulation at time `T · h` (#1833). The divisor `√⌊log₂ n⌋` tends to infinity
(`Cslib.ForMathlib.Nat.tendsto_sqrt_log_two_atTop`), so the scale is `o(n)`: every multiple `C * n`
is eventually at most `n * √⌊log₂ n⌋` (`Cslib.ForMathlib.Nat.eventually_mul_le_mul_sqrt_log_two`).

Multiplying `a` by a factor `b ≥ 1` keeps its scale below `a / C` as long as `C * b ≤ √⌊log₂ a⌋`
(`Cslib.ForMathlib.Nat.mul_mul_le_mul_sqrt_log_two_mul`). The fourth root `⌊√⌊√⌊log₂ n⌋⌋⌋` of the
logarithm is such a factor for every `C` from some `n` on
(`Cslib.ForMathlib.Nat.eventually_mul_sqrt_sqrt_log_two_le`), and it is positive from `n = 2` on
(`Cslib.ForMathlib.Nat.one_le_sqrt_sqrt_log_two`).

## Main results

* `Cslib.ForMathlib.Nat.sqrt_logb_mul_le_two_mul_sqrt_log_two`: an explicit comparison of real and
  natural square-root logarithms after a constant rescaling of the argument.
* `Cslib.ForMathlib.Nat.mul_sqrt_logb_div_lt_of_div_lt`: the pointwise transfer, including natural
  division.
* `Cslib.ForMathlib.Nat.frequently_mul_sqrt_logb_div_lt`: the transfer of an infinitely-often lower
  bound from the subsequence of lengths `d * n` to the full sequence.
* `Cslib.ForMathlib.Nat.two_mul_mul_succ_div_sqrt_log_two_le`: twice the shifted exponent is at most
  `n` under an explicit lower bound on `q(n)`.
* `Cslib.ForMathlib.Nat.two_mul_mul_succ_div_sqrt_log_two_le_of_pow_le`: the same conclusion once
  `2 ^ ((8 * A * (D + 1)) ^ 2) ≤ n + 2`.
* `Cslib.ForMathlib.Nat.tendsto_sqrt_log_two_atTop`: `√⌊log₂ n⌋` tends to infinity.
* `Cslib.ForMathlib.Nat.eventually_mul_le_mul_sqrt_log_two`: `C * n ≤ n * √⌊log₂ n⌋` eventually.
* `Cslib.ForMathlib.Nat.mul_mul_le_mul_sqrt_log_two_mul`: `C * b ≤ √⌊log₂ a⌋` and `1 ≤ b` give
  `C * (a * b) ≤ a * √⌊log₂ (a * b)⌋`.
* `Cslib.ForMathlib.Nat.eventually_mul_sqrt_sqrt_log_two_le`: `C * ⌊√⌊√⌊log₂ n⌋⌋⌋ ≤ √⌊log₂ n⌋`
  eventually.
-/

public section

namespace Cslib.ForMathlib.Nat

open _root_.Nat

/-- For `n ≥ max d 512`, rescaling the argument by `d` and removing both floors costs
at most a factor of two in the square-root logarithm. -/
theorem sqrt_logb_mul_le_two_mul_sqrt_log_two {d n : ℕ}
    (hd : 0 < d) (hdn : d ≤ n) (hn : 512 ≤ n) :
    Real.sqrt (Real.logb 2 ((d * n : ℕ) : ℝ)) ≤ 2 * (sqrt (log 2 n) : ℝ) := by
  set L := log 2 n
  set q := sqrt L
  have hn0 : 0 < n := by omega
  have hq : 3 ≤ q := le_sqrt.2 (by
    have hpow : 2 ^ 9 ≤ n := by norm_num; omega
    simpa only [show 3 * 3 = 9 by rfl] using le_log_of_pow_le one_lt_two hpow)
  have hlogn : Real.logb 2 (n : ℝ) < (L : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), ← Nat.cast_add_one,
      Real.rpow_natCast]
    exact_mod_cast lt_pow_succ_log_self one_lt_two n
  have hlogd : Real.logb 2 (d : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hd) (by exact_mod_cast hdn)
  have hlogdn : Real.logb 2 ((d * n : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    rw [Nat.cast_mul, Real.logb_mul (by exact_mod_cast hd.ne') (by exact_mod_cast hn0.ne')]
    linarith
  rw [Real.sqrt_le_left (by positivity)]
  cast_nlinarith [sq_nonneg ((q : ℝ) - 3), lt_succ_sqrt L]

/-- A strict natural-number lower bound at a rescaled length implies a real
`N * √(log₂ N)` lower bound, with the coefficient `1 / (2 * K * d)`. -/
theorem mul_sqrt_logb_div_lt_of_div_lt {K d n v : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hdn : d ≤ n) (hn : 512 ≤ n)
    (h : n * sqrt (log 2 (n + 2)) / K < v) :
    ((d * n : ℕ) : ℝ) * Real.sqrt (Real.logb 2 ((d * n : ℕ) : ℝ)) /
        (2 * (K : ℝ) * d) < v := by
  set q := sqrt (log 2 (n + 2))
  have hsqrt := sqrt_logb_mul_le_two_mul_sqrt_log_two hd hdn hn
  have hsqrt' : Real.sqrt (Real.logb 2 ((d * n : ℕ) : ℝ)) ≤ 2 * (q : ℝ) := by
    cast_linarith [sqrt_log_two_mono (show n ≤ n + 2 by omega)]
  rw [div_lt_iff₀ (by positivity)]
  have hle := mul_le_mul_of_nonneg_left hsqrt' (show (0 : ℝ) ≤ (d * n : ℕ) by positivity)
  cast_nlinarith [Nat.mul_lt_mul_of_pos_left ((div_lt_iff_lt_mul hK).1 h) (by omega : 0 < 2 * d)]

open Filter in
/-- Infinitely many strict natural-number lower bounds at lengths `d * n` yield
infinitely many real square-root-logarithm lower bounds with an explicit coefficient. -/
theorem frequently_mul_sqrt_logb_div_lt {f : ℕ → ℕ} {K d : ℕ}
    (hK : 0 < K) (hd : 0 < d)
    (h : ∃ᶠ n in atTop, n * sqrt (log 2 (n + 2)) / K < f (d * n)) :
    ∃ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.sqrt (Real.logb 2 N) / (2 * (K : ℝ) * d) < f N := by
  refine frequently_atTop.2 fun M => ?_
  obtain ⟨n, hn, hf⟩ := frequently_atTop.1 h (max M (max d 512))
  refine ⟨d * n, ?_, mul_sqrt_logb_div_lt_of_div_lt hK hd (by omega) (by omega) hf⟩
  have : n ≤ d * n := Nat.le_mul_of_pos_left n hd
  omega

/-- **An explicit size budget.** Three copies of a circuit with at most
`n * √⌊log₂ (n + 2)⌋ / (12 * (A + 1))` gates, plus linear overhead, give a shifted
exponent at most `n / 2`. The tested size is padded to be at least `n`. -/
theorem two_mul_mul_succ_div_sqrt_log_two_le {A D n M : ℕ}
    (hn : 1 ≤ n) (hnM : n ≤ M)
    (hM : M ≤ 3 * (n * sqrt (log 2 (n + 2)) / (12 * (A + 1))) + D * (n + 1) + n)
    (hq : 8 * A * (D + 1) ≤ sqrt (log 2 (n + 2))) :
    2 * (A * (M + 1) / sqrt (log 2 (M + 2))) ≤ n := by
  set q := sqrt (log 2 (n + 2))
  set s := n * q / (12 * (A + 1))
  have hs : 12 * (A + 1) * s ≤ n * q := by
    simpa only [s, mul_comm] using div_mul_le_self (n * q) (12 * (A + 1))
  have hDn : D ≤ D * n := Nat.le_mul_of_pos_right D hn
  have hM' : M + 1 ≤ 3 * s + (2 * D + 2) * n := by
    change M ≤ 3 * s + D * (n + 1) + n at hM
    nlinarith
  have hqn : 8 * A * (D + 1) * n ≤ n * q := by
    simpa only [mul_comm] using Nat.mul_le_mul_left n hq
  have hnum : 2 * (A * (M + 1)) ≤ n * q := by
    nlinarith [Nat.mul_le_mul_left (4 * A) hM']
  have hmono : q ≤ sqrt (log 2 (M + 2)) :=
    sqrt_log_two_mono (Nat.add_le_add_right hnM 2)
  calc
    2 * (A * (M + 1) / sqrt (log 2 (M + 2)))
        ≤ 2 * (A * (M + 1)) / sqrt (log 2 (M + 2)) :=
      mul_div_le_mul_div_assoc _ _ _
    _ ≤ n := Nat.div_le_of_le_mul (by
      calc
        2 * (A * (M + 1)) ≤ n * q := hnum
        _ ≤ n * sqrt (log 2 (M + 2)) := Nat.mul_le_mul_left n hmono
        _ = sqrt (log 2 (M + 2)) * n := mul_comm _ _)

/-- The size-budget inequality has the explicit starting-length condition
`2 ^ ((8 * A * (D + 1)) ^ 2) ≤ n + 2`. -/
theorem two_mul_mul_succ_div_sqrt_log_two_le_of_pow_le {A D n M : ℕ}
    (hn : 1 ≤ n) (hnM : n ≤ M)
    (hM : M ≤ 3 * (n * sqrt (log 2 (n + 2)) / (12 * (A + 1))) + D * (n + 1) + n)
    (hpow : 2 ^ ((8 * A * (D + 1)) ^ 2) ≤ n + 2) :
    2 * (A * (M + 1) / sqrt (log 2 (M + 2))) ≤ n := by
  apply two_mul_mul_succ_div_sqrt_log_two_le hn hnM hM
  exact le_sqrt'.2 (le_log_of_pow_le one_lt_two hpow)

section

open Filter

/-- The divisor `√⌊log₂ n⌋` tends to infinity. -/
theorem tendsto_sqrt_log_two_atTop : Tendsto (fun n => sqrt (log 2 n)) atTop atTop :=
  tendsto_atTop_atTop.2 fun C => ⟨2 ^ (C * C), fun _ hn =>
    le_sqrt.2 (le_log_of_pow_le one_lt_two hn)⟩

/-- **The scale `n / √⌊log₂ n⌋` is `o(n)`**: every multiple `C * n` is eventually at most
`n * √⌊log₂ n⌋`. -/
theorem eventually_mul_le_mul_sqrt_log_two (C : ℕ) :
    ∀ᶠ n in atTop, C * n ≤ n * sqrt (log 2 n) :=
  (tendsto_sqrt_log_two_atTop.eventually_ge_atTop C).mono fun n hn =>
    (Nat.mul_comm C n).trans_le (Nat.mul_le_mul_left n hn)

/-- **A factor below `√⌊log₂ a⌋ / C`**: if `b ≥ 1` and `C * b ≤ √⌊log₂ a⌋`, then
`C * (a * b) ≤ a * √⌊log₂ (a * b)⌋`, so the scale of `a * b` is at most `a / C`. -/
theorem mul_mul_le_mul_sqrt_log_two_mul {C a b : ℕ} (hb : 1 ≤ b) (h : C * b ≤ sqrt (log 2 a)) :
    C * (a * b) ≤ a * sqrt (log 2 (a * b)) :=
  calc C * (a * b) = a * (C * b) := by rw [Nat.mul_left_comm]
    _ ≤ a * sqrt (log 2 a) := Nat.mul_le_mul_left a h
    _ ≤ a * sqrt (log 2 (a * b)) :=
        Nat.mul_le_mul_left a (sqrt_log_two_mono (Nat.le_mul_of_pos_right a hb))

/-- The fourth root `⌊√⌊√⌊log₂ n⌋⌋⌋` of the logarithm is positive from `n = 2` on. -/
theorem one_le_sqrt_sqrt_log_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ sqrt (sqrt (log 2 n)) :=
  le_sqrt.2 ((Nat.one_mul 1).trans_le (one_le_sqrt_log_two hn))

/-- **The fourth root of the logarithm is `o(√log)`**: every multiple of `⌊√⌊√⌊log₂ n⌋⌋⌋` is
eventually at most `√⌊log₂ n⌋`. -/
theorem eventually_mul_sqrt_sqrt_log_two_le (C : ℕ) :
    ∀ᶠ n in atTop, C * sqrt (sqrt (log 2 n)) ≤ sqrt (log 2 n) :=
  (tendsto_sqrt_log_two_atTop.eventually_ge_atTop (C * C)).mono fun _ hn =>
    (Nat.mul_le_mul_right _ (le_sqrt.2 hn)).trans (sqrt_le _)

end

end Cslib.ForMathlib.Nat
