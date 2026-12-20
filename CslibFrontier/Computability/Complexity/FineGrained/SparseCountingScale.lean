/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.CountingScale
public import CslibFrontier.Computability.Complexity.FineGrained.ReplacementParams
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Analysis.Asymptotics.CostBoundCombinators
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic parameter schedules for sparse and general `k`-SAT counting

In Sections 6.3 and 6.4 of OpenAI's *The Exponential Time Hypothesis is False* [OpenAI2026ETH],
satisfiability counting on a `k`-CNF with `n` variables and `m` clauses reduces via disjoint
sparsification (Lemma 6.3) to counting sparse leaf formulas at the discrete parameter schedule
`λ_n = ⌈log₂ n⌉`, `ν_n = ⌈log₂ λ_n⌉`, and `s_n = ⌊√λ_n / ν_n²⌋`. Notice that `s_n` coincides with
the replacement-matrix group count `ReplacementParams.numGroups n` of Section 4.7, equation (4.17).

This module establishes the exact integer-comparison floor characterization and sharp permanent
threshold `2 ≤ numGroups n` (`640000 ≤ ⌈log₂ n⌉`), the tree-exponent bound
`n / numGroups n = O(interpolationScale n)`, the polylogarithmic absorption
`(log n)^d = o(interpolationScale n)` underlying equation `(6.4)`, the polylogarithmic
leaf-occurrence bound `B = O_k((s_n log s_n)^{k - 1}) ≤ λ_n^k` discharging Lemma 4.8 feasibility,
and the uniform runtime-composition theorems of Section 6.3 equation `(6.4)` (on the sparse
domain `m ≤ C_B * ⌈log₂ n⌉ ^ β * n`) and Proposition 6.4 (across all `n, m : ℕ`).

The runtime-composition theorems are real-arithmetic statements about an arbitrary function
`time : ℕ → ℕ → ℝ`: the hypothesis `htime` bounds `time n m` by the composed cost terms
(exhaustive-search fallback, sparsification tree, construction and candidate calls), and the
conclusion absorbs these into a single bound. These theorems mention no machine, algorithm or CNF
formula.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.SparseCountingScale.leafOccurrenceBound`:
  `C_k * (s * (⌈log₂ (2 s)⌉ + 1)) ^ (k - 1)`, the per-variable occurrence cap of Lemma 6.3
  at `σ = 1 / s`.

## Main results

* `numGroups_floor_bounds`, `le_numGroups_iff`, `numGroups_eq_iff`: exact integer comparison
  characterization `s_n² ν_n⁴ ≤ λ_n < (s_n + 1)² ν_n⁴` for `s_n = ReplacementParams.numGroups n`
  (from `ReplacementParams.sq_mul_pow_four_le_clog` and
  `ReplacementParams.clog_lt_succ_sq_mul_pow_four`).
* `two_le_numGroups_of_clog_ge`, `eventually_two_le_numGroups`, `tendsto_numGroups_atTop`:
  `2 ≤ numGroups n` permanently once `640000 ≤ ⌈log₂ n⌉`, and `numGroups n → ∞`.
* `isBigO_div_numGroups_interpolationScale`, `eventually_div_numGroups_le`,
  `exists_eventually_poly_mul_two_pow_div_numGroups_le`: tree-exponent and leaf-factor bounds
  against `interpolationScale`.
* `isLittleO_log_pow_interpolationScale`, `isLittleO_clog_pow_interpolationScale`,
  `eventually_query_overhead_le`: polylogarithmic and quasi-polynomial query absorption.
* `eventually_leafOccurrenceBound_le`, `eventually_leafOccurrenceBound_feasible`:
  `leafOccurrenceBound C_k k (numGroups n) ≤ ⌈log₂ n⌉ ^ k` eventually for `1 ≤ k`, directly
  discharging `ReplacementParams.Feasible` at `β = k`.
* `sparse_formula_time_bound`, `prop64_time_bound`: Section 6.3 equation `(6.4)` on the sparse
  domain `m ≤ C_B * ⌈log₂ n⌉ ^ β * n`, and the Proposition 6.4 runtime composition for all
  `n, m : ℕ`, as conditional bounds: any `time` satisfying the composed cost hypothesis `htime`
  is at most `C * (n + m + 1) ^ d * 2 ^ (A * interpolationScale n)`, with `0 < A`, on that domain.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH],
  Section 6.3 equation `(6.4)` and Proposition 6.4, pp. 43–44.
-/

@[expose] public section

namespace Cslib.Complexity.SubexponentialSAT

open Filter Asymptotics Cslib.ForMathlib.Asymptotics
open scoped Topology

namespace SparseCountingScale

open ReplacementParams

/-! ### Integer floor characterization of `numGroups` (`s_n = ⌊√λ_n / ν_n²⌋`) -/

private theorem one_le_clog_two_iff {n : ℕ} : 1 ≤ Nat.clog 2 n ↔ 2 ≤ n := by
  change 0 < Nat.clog 2 n ↔ 2 ≤ n
  rw [Nat.lt_clog_iff_pow_lt one_lt_two]
  omega

private theorem one_le_iter_clog_two_iff {n : ℕ} :
    1 ≤ Nat.clog 2 (Nat.clog 2 n) ↔ 3 ≤ n := by
  change 0 < Nat.clog 2 (Nat.clog 2 n) ↔ 3 ≤ n
  rw [Nat.lt_clog_iff_pow_lt one_lt_two, pow_zero, Nat.lt_clog_iff_pow_lt one_lt_two]
  omega

private theorem two_le_iter_clog_two_iff {n : ℕ} :
    2 ≤ Nat.clog 2 (Nat.clog 2 n) ↔ 5 ≤ n := by
  change 1 < Nat.clog 2 (Nat.clog 2 n) ↔ 5 ≤ n
  rw [Nat.lt_clog_iff_pow_lt one_lt_two, pow_one, Nat.lt_clog_iff_pow_lt one_lt_two]
  omega

/-- For `n < 3`, `ν_n = 0` and `numGroups n = 0`. -/
theorem numGroups_of_lt_three {n : ℕ} (hn : n < 3) : numGroups n = 0 := by
  have hnu : Nat.clog 2 (Nat.clog 2 n) = 0 := by
    by_contra h
    exact (one_le_iter_clog_two_iff.mp (Nat.one_le_iff_ne_zero.mpr h)).not_gt hn
  simp only [numGroups, hnu, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.div_zero]

/-- `numGroups n ≤ √⌈log₂ n⌉` for every natural number `n`. -/
theorem numGroups_le_sqrt (n : ℕ) : numGroups n ≤ (Nat.clog 2 n).sqrt :=
  Nat.div_le_self _ _

/-- `numGroups n ≤ ⌈log₂ n⌉` for every natural number `n`. -/
theorem numGroups_le_clog (n : ℕ) : numGroups n ≤ Nat.clog 2 n :=
  (numGroups_le_sqrt n).trans (Nat.sqrt_le_self _)

/-- `numGroups n ≤ n` for every natural number `n`. -/
theorem numGroups_le_self (n : ℕ) : numGroups n ≤ n :=
  (numGroups_le_clog n).trans (Nat.clog_le_self 2 n)

/-- Combined floor characterization `s_n² ν_n⁴ ≤ λ_n < (s_n + 1)² ν_n⁴` for `1 ≤ ν_n`. -/
theorem numGroups_floor_bounds {n : ℕ} (hnu : 1 ≤ Nat.clog 2 (Nat.clog 2 n)) :
    numGroups n ^ 2 * Nat.clog 2 (Nat.clog 2 n) ^ 4 ≤ Nat.clog 2 n ∧
      Nat.clog 2 n < (numGroups n + 1) ^ 2 * Nat.clog 2 (Nat.clog 2 n) ^ 4 :=
  ⟨sq_mul_pow_four_le_clog n, clog_lt_succ_sq_mul_pow_four hnu⟩

/-- Exact integer-comparison characterization of `numGroups n` (`s_n` in Proposition 6.4): when
`1 ≤ ν_n`, `numGroups n` is the largest natural number `m` satisfying `m² ν_n⁴ ≤ λ_n`. -/
theorem le_numGroups_iff {n : ℕ} (hnu : 1 ≤ Nat.clog 2 (Nat.clog 2 n)) (m : ℕ) :
    m ≤ numGroups n ↔ m ^ 2 * Nat.clog 2 (Nat.clog 2 n) ^ 4 ≤ Nat.clog 2 n := by
  refine ⟨fun hm => (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)).trans
    (sq_mul_pow_four_le_clog n), fun hm => ?_⟩
  by_contra hlt
  have hge : numGroups n + 1 ≤ m := by omega
  exact (clog_lt_succ_sq_mul_pow_four hnu).not_ge
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hge 2)).trans hm)

/-- Decidable equality characterization of `numGroups n` via pure integer comparisons for
`1 ≤ ν_n`. -/
theorem numGroups_eq_iff {n s : ℕ} (hnu : 1 ≤ Nat.clog 2 (Nat.clog 2 n)) :
    numGroups n = s ↔
      s ^ 2 * Nat.clog 2 (Nat.clog 2 n) ^ 4 ≤ Nat.clog 2 n ∧
        Nat.clog 2 n < (s + 1) ^ 2 * Nat.clog 2 (Nat.clog 2 n) ^ 4 := by
  rw [← le_numGroups_iff hnu s, ← not_le, ← le_numGroups_iff hnu (s + 1)]
  omega

private theorem sqrt_clog_lt_succ_mul_iter_clog_sq {n : ℕ} (hnu : 1 ≤ Nat.clog 2 (Nat.clog 2 n)) :
    Real.sqrt (Nat.clog 2 n : ℝ) <
      ((numGroups n : ℝ) + 1) * (Nat.clog 2 (Nat.clog 2 n) : ℝ) ^ 2 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hc : (Nat.clog 2 n : ℝ) <
      (((numGroups n + 1) ^ 2 * Nat.clog 2 (Nat.clog 2 n) ^ 4 : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (clog_lt_succ_sq_mul_pow_four hnu)
  linarith [show (((numGroups n : ℝ) + 1) * (Nat.clog 2 (Nat.clog 2 n) : ℝ) ^ 2) ^ 2 =
    (((numGroups n + 1) ^ 2 * Nat.clog 2 (Nat.clog 2 n) ^ 4 : ℕ) : ℝ) by push_cast; ring]

/-! ### Permanent positivity threshold and divergence of `numGroups` -/

private theorem four_mul_succ_pow_four_le_two_pow {m : ℕ} (hm : 20 ≤ m) :
    4 * (m + 1) ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact Nat.le.intro (by ring :
        (20 + k + 2) ^ 4 + (k ^ 4 + 80 * k ^ 3 + 2388 * k ^ 2 + 31496 * k + 154706) =
          2 * (20 + k + 1) ^ 4)
    calc
      4 * (m + 2) ^ 4 ≤ 4 * (2 * (m + 1) ^ 4) := Nat.mul_le_mul_left 4 hstep
      _ = 2 * (4 * (m + 1) ^ 4) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

/-- Exact permanent threshold in `λ_n = ⌈log₂ n⌉`: whenever `640000 ≤ Nat.clog 2 n`,
`2 ≤ numGroups n`. (Note `λ_n = 639999` still gives `ν_n = 20` and `s_n = 799 / 400 = 1`, so
`640000` is sharp.) -/
theorem two_le_numGroups_of_clog_ge {n : ℕ} (h : 640000 ≤ Nat.clog 2 n) :
    2 ≤ numGroups n := by
  have hk20 : 20 ≤ Nat.clog 2 (Nat.clog 2 n) := by nat_log
  rw [le_numGroups_iff (by omega) 2]
  obtain hk_eq | hk21 := eq_or_lt_of_le hk20
  · rw [← hk_eq]; omega
  · set m := Nat.clog 2 (Nat.clog 2 n) - 1
    have hm_eq : Nat.clog 2 (Nat.clog 2 n) = m + 1 := by omega
    have hpow_lt : 2 ^ m < Nat.clog 2 n :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
    rw [hm_eq]
    exact (four_mul_succ_pow_four_le_two_pow (by omega)).trans hpow_lt.le

/-- Explicit dyadic threshold: for `2 ^ 640000 ≤ n`, `2 ≤ numGroups n`. -/
theorem two_le_numGroups_of_pow_le {n : ℕ} (hn : 2 ^ 640000 ≤ n) :
    2 ≤ numGroups n :=
  two_le_numGroups_of_clog_ge (by nat_log)

/-- For all sufficiently large `n`, `2 ≤ numGroups n`. -/
theorem eventually_two_le_numGroups : ∀ᶠ n : ℕ in atTop, 2 ≤ numGroups n := by
  filter_upwards [eventually_ge_atTop (2 ^ 640000)] with n hn
  exact two_le_numGroups_of_pow_le hn

/-- When `2 ≤ numGroups n`, `5 ≤ n`. -/
theorem five_le_of_two_le_numGroups {n : ℕ} (hs : 2 ≤ numGroups n) : 5 ≤ n := by
  by_contra hlt
  have h4 : Nat.clog 2 n < 2 ^ 2 :=
    (Nat.clog_mono_right 2 (by omega : n ≤ 4)).trans_lt (by decide)
  exact (hs.trans (numGroups_le_sqrt n)).not_gt (Nat.sqrt_lt.mpr h4)

private theorem clog_two_le_three_mul_log (n : ℕ) :
    (Nat.clog 2 n : ℝ) ≤ 3 * Real.log ((n : ℝ) + 16) := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [Nat.le_zero.mp ((Nat.clog_le_iff_le_pow one_lt_two).mpr (by omega)), Nat.cast_zero]
    exact mul_nonneg (by norm_num) (log_add_sixteen_pos n).le
  · have h2 := CostIsBigO.cast_clog_two_le_mul_log hn
    have hlog : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 16) :=
      Real.log_le_log (by positivity) (by linarith)
    have hdiv : 2 / Real.log 2 ≤ 3 :=
      (div_le_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith [Real.log_two_gt_d9])
    nlinarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)]

/-- The discrete sparsification parameter `numGroups n` (`s_n`) tends to infinity, justifying the
finiteness of the exhaustive-search fallback `s_n < 2` in Proposition 6.4. -/
theorem tendsto_numGroups_atTop : Tendsto numGroups atTop atTop :=
  tendsto_atTop_atTop.mpr fun B => eventually_atTop.mp <| by
    filter_upwards [(Nat.tendsto_clog_atTop one_lt_two).eventually
      (Nat.eventually_mul_pow_clog_le (B ^ 2) 4 one_lt_two), eventually_ge_atTop 3] with n hn hn3
    exact (le_numGroups_iff (one_le_iter_clog_two_iff.mpr hn3) B).mpr hn

/-- For any bound `B`, there are only finitely many `n` with `numGroups n < B`. -/
theorem finite_numGroups_lt (B : ℕ) : {n : ℕ | numGroups n < B}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_numGroups_atTop.eventually_ge_atTop B)
  exact (Set.finite_lt_nat N).subset fun n hn => not_le.mp fun hge => (hN n hge).not_gt hn

/-! ### Core Section 6.4 tree-exponent bound (`n / numGroups n = O(interpolationScale n)`) -/

/-- When `1 ≤ numGroups n`, the integer floor gives `n / s_n ≤ 2 n ν_n² / √λ_n`. -/
theorem div_numGroups_le_two_mul {n : ℕ} (hs : 1 ≤ numGroups n) :
    (n : ℝ) / (numGroups n : ℝ) ≤
      2 * ((n : ℝ) * (Nat.clog 2 (Nat.clog 2 n) : ℝ) ^ 2 / Real.sqrt (Nat.clog 2 n : ℝ)) := by
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  have hnu1 : 1 ≤ nu := by
    by_contra h0
    simp only [numGroups, lam, nu, show nu = 0 by omega, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Nat.div_zero] at hs
    omega
  have hlam1 : 1 ≤ lam :=
    one_le_clog_two_iff.mpr (by have := one_le_iter_clog_two_iff.mp hnu1; omega)
  have hsqrt_le : Real.sqrt (lam : ℝ) ≤ 2 * (numGroups n : ℝ) * (nu : ℝ) ^ 2 :=
    (sqrt_clog_lt_succ_mul_iter_clog_sq hnu1).le.trans <|
      mul_le_mul_of_nonneg_right (by cast_linarith) (by positivity)
  rw [mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr hs)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hlam1))]
  linarith [mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem log_add_sixteen_le_clog_two {n : ℕ} (hn : 16 ≤ n) :
    Real.log ((n : ℝ) + 16) ≤ (Nat.clog 2 n : ℝ) := by
  set lam := Nat.clog 2 n
  have hlam4 : (4 : ℝ) ≤ lam := Nat.cast_le.mpr <|
    (Nat.clog_pow 2 4 one_lt_two).symm.le.trans (Nat.clog_mono_right 2 (by omega))
  have hpow : (n : ℝ) + 16 ≤ (2 : ℝ) ^ (lam + 1) := by
    rw [pow_succ]
    cast_linarith [show n ≤ 2 ^ lam from Nat.le_pow_clog one_lt_two n]
  have hlog2 : Real.log 2 ≤ 4 / 5 := by linarith [Real.log_two_lt_d9]
  real_log [hpow]

/-- Explicit constant tree-exponent inequality: whenever `640000 ≤ Nat.clog 2 n`,
`n / numGroups n ≤ 16 * interpolationScale n`. -/
theorem div_numGroups_le_interpolationScale_of_clog_ge {n : ℕ} (h : 640000 ≤ Nat.clog 2 n) :
    (n : ℝ) / (numGroups n : ℝ) ≤ 16 * interpolationScale n := by
  let lam := Nat.clog 2 n
  let nu := Nat.clog 2 lam
  let X := Real.log ((n : ℝ) + 16)
  let L := Real.log X
  have hs2 : 2 ≤ numGroups n := two_le_numGroups_of_clog_ge h
  have hn16 : 16 ≤ n := by have := Nat.clog_le_self 2 n; omega
  have hdiv : (n : ℝ) / (numGroups n : ℝ) ≤ 2 * ((n : ℝ) * (nu : ℝ) ^ 2 / Real.sqrt (lam : ℝ)) :=
    div_numGroups_le_two_mul (by omega)
  have hsqrt_ge : Real.sqrt X ≤ Real.sqrt (lam : ℝ) :=
    Real.sqrt_le_sqrt (log_add_sixteen_le_clog_two hn16)
  have hX_pos : 0 < X := log_add_sixteen_pos n
  have hL4 : 4 < L := by
    have hpow200 : (2 : ℝ) ^ (200 : ℕ) < (n : ℝ) + 16 := by
      have hlt : 2 ^ 200 < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega : 200 < lam)
      cast_linarith
    have hlog_pow : (200 : ℝ) * Real.log 2 < X := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_lt_log (by positivity) hpow200
    have hexp4 : Real.exp 4 < 81 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)).trans_eq
        (by norm_num)
    exact (Real.lt_log_iff_exp_lt hX_pos).mpr (by linarith [Real.log_two_gt_d9])
  have hlog3 : Real.log 3 < 2 := by
    have h3 : (3 : ℝ) < Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
    real_log [h3]
  have hnu2 : 2 ≤ nu := two_le_iter_clog_two_iff.mpr (by omega)
  let m := nu - 1
  have hm_eq : nu = m + 1 := by omega
  have hpow_m : (2 : ℝ) ^ m < 3 * X := by
    have hlt : (2 : ℝ) ^ m < lam := by
      exact_mod_cast (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega : m < nu)
    exact hlt.trans_le (clog_two_le_three_mul_log n)
  have hlog_m : (m : ℝ) * Real.log 2 < Real.log 3 + L := by real_log [L, hpow_m]
  have hscale_def : interpolationScale n = (n : ℝ) * L ^ 2 / Real.sqrt X := rfl
  clear_value lam nu X L m
  have hnu_le : (nu : ℝ) ≤ (5 / 2 : ℝ) * L := by
    have hm_le : (2 / 3 : ℝ) * m ≤ (m : ℝ) * Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) m]
    rw [hm_eq]; cast_linarith
  have hnu_sq : (nu : ℝ) ^ 2 ≤ 8 * L ^ 2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg nu) hnu_le 2, sq_nonneg L]
  have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hfrac : (n : ℝ) * (nu : ℝ) ^ 2 / Real.sqrt (lam : ℝ) ≤ 8 * interpolationScale n := by
    rw [hscale_def]
    exact (by gcongr : (n : ℝ) * (nu : ℝ) ^ 2 / Real.sqrt (lam : ℝ) ≤
      (n : ℝ) * (8 * L ^ 2) / Real.sqrt X).trans_eq (by ring)
  linarith

/-- Concrete eventual tree-exponent bound (`C = 16`): eventually
`n / numGroups n ≤ 16 * interpolationScale n`. -/
theorem eventually_div_numGroups_le :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / (numGroups n : ℝ) ≤ 16 * interpolationScale n := by
  filter_upwards [eventually_ge_atTop (2 ^ 640000)] with n hn
  exact div_numGroups_le_interpolationScale_of_clog_ge (by nat_log)

/-- Core Section 6.4 tree-exponent asymptotic bound:
`n / numGroups n = O(interpolationScale n)`. -/
theorem isBigO_div_numGroups_interpolationScale :
    (fun n : ℕ => (n : ℝ) / (numGroups n : ℝ)) =O[atTop] interpolationScale :=
  IsBigO.of_eventually_le_mul 16 (Eventually.of_forall fun _ => by positivity)
    eventually_div_numGroups_le

/-! ### Core Section 6.3 equation `(6.4)` polylogarithmic and quasi-polynomial absorption -/

/-- Any fixed power of `log (n + 16)` is `o(interpolationScale n)` (Section 6.3, p. 43). -/
theorem isLittleO_log_pow_interpolationScale (d : ℕ) :
    (fun n : ℕ => Real.log ((n : ℝ) + 16) ^ d) =o[atTop] interpolationScale := by
  set u : ℕ → ℝ := fun n => (n : ℝ) + 16
  have h1 : (fun n : ℕ => Real.log (u n) ^ ((d : ℝ) + 1 / 2)) =o[atTop] u := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) ((d : ℝ) + 1 / 2) one_pos).comp_tendsto
        (tendsto_atTop_add_const_right atTop (16 : ℝ) tendsto_natCast_atTop_atTop)
  have h2 : u =O[atTop] (fun n : ℕ => (n : ℝ)) :=
    IsBigO.of_eventually_le_mul 2 (Eventually.of_forall fun _ => by positivity)
      ((eventually_ge_atTop 16).mono fun n hn => by
        dsimp only [u]
        cast_linarith [hn])
  have h3 : (fun n : ℕ => (n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (Real.log (u n)) ^ 2) :=
    IsBigO.of_eventually_le (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      (Eventually.of_forall fun n => le_mul_of_one_le_right (Nat.cast_nonneg n)
        (one_le_pow₀ (one_lt_log_log_add_sixteen n).le))
  refine ((h1.trans_isBigO (h2.trans h3)).mul_isBigO
    (isBigO_refl (fun n : ℕ => (Real.sqrt (Real.log (u n)))⁻¹) atTop)).congr'
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => by
      simp only [interpolationScale, u, div_eq_mul_inv])
  have hpos : 0 < Real.log (u n) := log_add_sixteen_pos n
  dsimp only
  rw [Real.rpow_add hpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', mul_one]

/-- Any fixed power of `λ_n = ⌈log₂ n⌉` is `o(interpolationScale n)`. -/
theorem isLittleO_clog_pow_interpolationScale (d : ℕ) :
    (fun n : ℕ => (Nat.clog 2 n : ℝ) ^ d) =o[atTop] interpolationScale :=
  (IsBigO.of_eventually_le_mul ((3 : ℝ) ^ d) (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun n => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (clog_two_le_three_mul_log n) d)
    ).trans_isLittleO (isLittleO_log_pow_interpolationScale d)

/-- Every constant multiple of `log (n + 16) ^ d` is eventually bounded by
`ε * interpolationScale n` for any `ε > 0`. -/
theorem eventually_mul_log_pow_le_interpolationScale (C : ℝ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * Real.log ((n : ℝ) + 16) ^ d ≤ ε * interpolationScale n :=
  IsLittleO.eventually_mul_le_of_nonneg (isLittleO_log_pow_interpolationScale d)
    (Eventually.of_forall interpolationScale_nonneg) C hε

/-- Every constant multiple of `⌈log₂ n⌉ ^ d` is eventually bounded by `ε * interpolationScale n`
for any `ε > 0`. -/
theorem eventually_mul_clog_pow_le_interpolationScale (C : ℝ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (Nat.clog 2 n : ℝ) ^ d ≤ ε * interpolationScale n :=
  IsLittleO.eventually_mul_le_of_nonneg (isLittleO_clog_pow_interpolationScale d)
    (Eventually.of_forall interpolationScale_nonneg) C hε

/-- Quasi-polynomial base-`2` overhead `(2 : ℝ) ^ (C * ⌈log₂ n⌉ ^ d)` is eventually bounded by
`(2 : ℝ) ^ (ε * interpolationScale n)` for every `ε > 0`. -/
theorem eventually_two_pow_clog_pow_le (C : ℝ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (C * (Nat.clog 2 n : ℝ) ^ d) ≤
      (2 : ℝ) ^ (ε * interpolationScale n) :=
  (eventually_mul_clog_pow_le_interpolationScale C d hε).mono fun _ =>
    Real.rpow_le_rpow_of_exponent_le one_le_two

private theorem eventually_two_pow_succ_clog_pow_le (C : ℝ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (C * ((Nat.clog 2 n : ℝ) + 1) ^ d) ≤
      (2 : ℝ) ^ (ε * interpolationScale n) := by
  have ho : (fun n : ℕ => ((Nat.clog 2 n : ℝ) + 1) ^ d) =o[atTop] interpolationScale :=
    (IsBigO.of_eventually_le_mul ((2 : ℝ) ^ d) (Eventually.of_forall fun _ => by positivity)
      ((eventually_ge_atTop 2).mono fun n hn => by
        have h1 : (1 : ℝ) ≤ Nat.clog 2 n := Nat.one_le_cast.mpr (one_le_clog_two_iff.mpr hn)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) d)
      ).trans_isLittleO (isLittleO_clog_pow_interpolationScale d)
  exact (IsLittleO.eventually_mul_le_of_nonneg ho
      (Eventually.of_forall interpolationScale_nonneg) C hε).mono
    fun _ => Real.rpow_le_rpow_of_exponent_le one_le_two

/-- Concrete leaf-factor bound (`A_tree = 17`): for any polynomial degree `d`, eventually
`(n + numGroups n + 1) ^ d * 2 ^ (n / numGroups n) ≤ 2 ^ (17 * ρ(n))`. -/
theorem eventually_poly_mul_two_pow_div_numGroups_le (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + (numGroups n : ℝ) + 1) ^ d * (2 : ℝ) ^ ((n : ℝ) / (numGroups n : ℝ)) ≤
        (2 : ℝ) ^ (17 * interpolationScale n) := by
  filter_upwards [eventually_div_numGroups_le,
    eventually_mul_log_pow_le_interpolationScale (2 * d) 1 (Real.log_pos one_lt_two)]
    with n hdiv hlog
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [pow_one] at hlog
  have hbase_le : (n : ℝ) + (numGroups n : ℝ) + 1 ≤ ((n : ℝ) + 16) ^ 2 := by
    cast_linarith [numGroups_le_self n, sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  real_log [hbase_le]

/-- For any polynomial degree `d`, there exists `A_tree > 0` such that eventually the full
sparsification leaf factor `(n + numGroups n + 1) ^ d * 2 ^ (n / numGroups n)` is bounded by
`2 ^ (A_tree * interpolationScale n)`. -/
theorem exists_eventually_poly_mul_two_pow_div_numGroups_le (d : ℕ) :
    ∃ A_tree : ℝ, 0 < A_tree ∧ ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + (numGroups n : ℝ) + 1) ^ d * (2 : ℝ) ^ ((n : ℝ) / (numGroups n : ℝ)) ≤
        (2 : ℝ) ^ (A_tree * interpolationScale n) :=
  ⟨17, by norm_num, eventually_poly_mul_two_pow_div_numGroups_le d⟩

private def queryExpCoeff (C_B β C_P e_B e_μ : ℕ) : ℕ :=
  3 + (C_B + β + 4) * C_P * (C_B + 1) ^ e_B * (C_B + β + 4) ^ e_μ

private theorem query_count_le_two_pow_succ_clog_pow {n m B P C_B β C_P e_B e_μ : ℕ}
    (hm : m ≤ B * n) (hB : B ≤ C_B * Nat.clog 2 n ^ β)
    (hP : P ≤ C_P * B ^ e_B * Nat.clog 2 (2 * m + 4) ^ e_μ) :
    3 * n * (2 * m + 2) ^ P + 1 ≤
      2 ^ (queryExpCoeff C_B β C_P e_B e_μ * (Nat.clog 2 n + 1) ^ (β * e_B + e_μ + 1)) := by
  let lam1 := Nat.clog 2 n + 1
  have hlam1 : 1 ≤ lam1 := Nat.succ_pos _
  have hm_pow : 2 * m + 4 ≤ 2 ^ ((C_B + β + 4) * lam1) := by
    have : 1 + (C_B + Nat.clog 2 n * β + Nat.clog 2 n) + 1 ≤ (C_B + β + 4) * lam1 := by
      dsimp only [lam1]; nlinarith
    have : 3 ≤ (C_B + β + 4) * lam1 := by nlinarith
    nat_log
  have hclog : Nat.clog 2 (2 * m + 4) ≤ (C_B + β + 4) * lam1 := by nat_log
  have hB_le : B ≤ (C_B + 1) * lam1 ^ β :=
    hB.trans (Nat.mul_le_mul (Nat.le_succ C_B) (Nat.pow_le_pow_left (Nat.le_succ _) β))
  let K := C_P * (C_B + 1) ^ e_B * (C_B + β + 4) ^ e_μ
  have hP_le : P ≤ K * lam1 ^ (β * e_B + e_μ) :=
    (hP.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C_P (Nat.pow_le_pow_left hB_le e_B))
      (Nat.pow_le_pow_left hclog e_μ))).trans_eq
      (by simp only [K, mul_pow, ← pow_mul, pow_add]; ring)
  let E := (C_B + β + 4) * K * lam1 ^ (β * e_B + e_μ + 1)
  have hbase_pow : (2 * m + 2) ^ P ≤ 2 ^ E := by
    have : 2 * m + 2 ≤ 2 * m + 4 := by omega
    have : (C_B + β + 4) * lam1 * P ≤ E := by
      have := Nat.mul_le_mul_left ((C_B + β + 4) * lam1) hP_le
      dsimp only [E]; rw [pow_succ]; nlinarith
    nat_log
  have hlam_pow1 : lam1 ≤ lam1 ^ (β * e_B + e_μ + 1) := Nat.le_self_pow (by omega) lam1
  have hK_eq : queryExpCoeff C_B β C_P e_B e_μ * lam1 ^ (β * e_B + e_μ + 1) =
      3 * lam1 ^ (β * e_B + e_μ + 1) + E := by
    simp only [queryExpCoeff, K, E]; ring
  have : 2 + Nat.clog 2 n + E + 1 ≤
      queryExpCoeff C_B β C_P e_B e_μ * lam1 ^ (β * e_B + e_μ + 1) := by omega
  nat_log

private theorem query_term_le_two_pow_succ_clog {n m B P C_B β C_P e_B e_μ : ℕ}
    (hm : m ≤ B * n) (hB : B ≤ C_B * Nat.clog 2 n ^ β)
    (hP : P ≤ C_P * B ^ e_B * Nat.clog 2 (2 * m + 4) ^ e_μ) :
    3 * (n : ℝ) * (2 * (m : ℝ) + 2) ^ P + 1 ≤
      (2 : ℝ) ^ ((queryExpCoeff C_B β C_P e_B e_μ : ℝ) *
        ((Nat.clog 2 n : ℝ) + 1) ^ (β * e_B + e_μ + 1)) := by
  have hcast : ((3 * n * (2 * m + 2) ^ P + 1 : ℕ) : ℝ) ≤
      ((2 ^ (queryExpCoeff C_B β C_P e_B e_μ *
        (Nat.clog 2 n + 1) ^ (β * e_B + e_μ + 1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (query_count_le_two_pow_succ_clog_pow hm hB hP)
  have hlhs : 3 * (n : ℝ) * (2 * (m : ℝ) + 2) ^ P + 1 =
      ((3 * n * (2 * m + 2) ^ P + 1 : ℕ) : ℝ) := by push_cast; ring
  have hrhs : ((2 ^ (queryExpCoeff C_B β C_P e_B e_μ *
      (Nat.clog 2 n + 1) ^ (β * e_B + e_μ + 1)) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((queryExpCoeff C_B β C_P e_B e_μ : ℝ) *
        ((Nat.clog 2 n : ℝ) + 1) ^ (β * e_B + e_μ + 1)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
  exact (hlhs.trans_le hcast).trans hrhs.le

/-- General polynomial-exponent query overhead absorption: for any `C_B, β, C_P, e_B, e_μ : ℕ` and
every `ε > 0`, eventually in `n`, every `(m, B, P)` satisfying `m ≤ B * n`,
`B ≤ C_B * ⌈log₂ n⌉ ^ β`, and `P ≤ C_P * B ^ e_B * ⌈log₂ (2 m + 4)⌉ ^ e_μ` obeys
`3 * n * (2 * m + 2) ^ P + 1 ≤ 2 ^ (ε * interpolationScale n)`. -/
theorem eventually_query_overhead_poly_le (C_B β C_P e_B e_μ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m B P : ℕ,
      m ≤ B * n → B ≤ C_B * Nat.clog 2 n ^ β →
        P ≤ C_P * B ^ e_B * Nat.clog 2 (2 * m + 4) ^ e_μ →
          (3 * (n : ℝ) * (2 * (m : ℝ) + 2) ^ P + 1) ≤
            (2 : ℝ) ^ (ε * interpolationScale n) := by
  filter_upwards [eventually_two_pow_succ_clog_pow_le (queryExpCoeff C_B β C_P e_B e_μ : ℝ)
    (β * e_B + e_μ + 1) hε] with n hpow m B P hm hB hP
  exact (query_term_le_two_pow_succ_clog hm hB hP).trans hpow

/-- Query-count overhead absorption (`3 * n * (2 * m) ^ P + 1 ≤ 2 ^ (ε * interpolationScale n)`):
when `m ≤ B * n`, `B ≤ C_B * ⌈log₂ n⌉ ^ β`, and `P ≤ C_P * ⌈log₂ (2 m + 2)⌉`, the Lemma 6.2
candidate count is eventually bounded by `2 ^ (ε * interpolationScale n)` for every `ε > 0`. -/
theorem eventually_query_overhead_le (C_B β C_P : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m B P : ℕ,
      m ≤ B * n → B ≤ C_B * Nat.clog 2 n ^ β → P ≤ C_P * Nat.clog 2 (2 * m + 2) →
        (3 * (n : ℝ) * (2 * (m : ℝ)) ^ P + 1) ≤
          (2 : ℝ) ^ (ε * interpolationScale n) := by
  filter_upwards [eventually_query_overhead_poly_le C_B β C_P 0 1 hε] with n hn m B P hm hB hP
  have hP' : P ≤ C_P * B ^ 0 * Nat.clog 2 (2 * m + 4) ^ 1 := by
    simp only [pow_zero, mul_one, pow_one]
    exact hP.trans (Nat.mul_le_mul_left C_P (Nat.clog_mono_right 2 (by omega)))
  have hpow : (2 * (m : ℝ)) ^ P ≤ (2 * (m : ℝ) + 2) ^ P :=
    pow_le_pow_left₀ (by positivity) (by linarith) P
  have hle : 3 * (n : ℝ) * (2 * (m : ℝ)) ^ P + 1 ≤ 3 * (n : ℝ) * (2 * (m : ℝ) + 2) ^ P + 1 := by
    linarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ))]
  exact hle.trans (hn m B P hm hB hP')

/-! ### Section 6.4 leaf occurrence polylogarithmic bound -/

/-- The per-variable occurrence bound `C_k * (s * (⌈log₂ (2 s)⌉ + 1)) ^ (k - 1)` of Lemma 6.3
specialized to `σ = 1 / s` (printed p. 44). -/
def leafOccurrenceBound (C_k k s : ℕ) : ℕ :=
  C_k * (s * (Nat.clog 2 (2 * s) + 1)) ^ (k - 1)

/-- For every `5 ≤ n`, `numGroups n * (⌈log₂ (2 * numGroups n)⌉ + 1) ≤ ⌈log₂ n⌉`. -/
theorem numGroups_mul_clog_le_clog {n : ℕ} (hn : 5 ≤ n) :
    numGroups n * (Nat.clog 2 (2 * numGroups n) + 1) ≤ Nat.clog 2 n := by
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  have hnu2 : 2 ≤ nu := two_le_iter_clog_two_iff.mpr hn
  have hclog : Nat.clog 2 (2 * numGroups n) ≤ nu + 1 := by
    rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ']
    exact Nat.mul_le_mul_left 2 ((numGroups_le_clog n).trans (Nat.le_pow_clog one_lt_two lam))
  have hnu_sq : Nat.clog 2 (2 * numGroups n) + 1 ≤ nu ^ 2 :=
    calc
      Nat.clog 2 (2 * numGroups n) + 1 ≤ 2 * nu := by omega
      _ ≤ nu * nu := Nat.mul_le_mul_right nu hnu2
      _ = nu ^ 2 := (sq nu).symm
  calc
    numGroups n * (Nat.clog 2 (2 * numGroups n) + 1)
        ≤ numGroups n * nu ^ 2 := Nat.mul_le_mul_left _ hnu_sq
    _ ≤ lam.sqrt := Nat.div_mul_le_self lam.sqrt (nu ^ 2)
    _ ≤ lam := Nat.sqrt_le_self _

/-- Uniform polynomial occurrence bound: for every `5 ≤ n` (in particular whenever
`2 ≤ numGroups n`), `leafOccurrenceBound C_k k (numGroups n) ≤ C_k * ⌈log₂ n⌉ ^ (k - 1)`. -/
theorem leafOccurrenceBound_le_mul_pow {C_k k n : ℕ} (hn : 5 ≤ n) :
    leafOccurrenceBound C_k k (numGroups n) ≤ C_k * Nat.clog 2 n ^ (k - 1) :=
  Nat.mul_le_mul_left C_k
    (Nat.pow_le_pow_left (numGroups_mul_clog_le_clog hn) (k - 1))

/-- Explicit threshold form of the leaf occurrence bound (`β = k`): for `1 ≤ k`, `5 ≤ n`, and
`C_k ≤ ⌈log₂ n⌉`, `leafOccurrenceBound C_k k (numGroups n) ≤ ⌈log₂ n⌉ ^ k`. -/
theorem leafOccurrenceBound_le_of_le {C_k k n : ℕ} (hk : 1 ≤ k) (hn : 5 ≤ n)
    (hC : C_k ≤ Nat.clog 2 n) :
    leafOccurrenceBound C_k k (numGroups n) ≤ Nat.clog 2 n ^ k := by
  calc
    leafOccurrenceBound C_k k (numGroups n)
        ≤ C_k * Nat.clog 2 n ^ (k - 1) := leafOccurrenceBound_le_mul_pow hn
    _ ≤ Nat.clog 2 n * Nat.clog 2 n ^ (k - 1) := Nat.mul_le_mul_right _ hC
    _ = Nat.clog 2 n ^ k := by conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]

/-- Discharging Lemma 4.8's polylogarithmic occurrence hypothesis `b ≤ ⌈log₂ n⌉ ^ β` with explicit
exponent `β = k`: for `1 ≤ k` (including all `2 ≤ k` in Lemma 6.3 and Proposition 6.4), eventually
`leafOccurrenceBound C_k k (numGroups n) ≤ ⌈log₂ n⌉ ^ k`. -/
theorem eventually_leafOccurrenceBound_le (C_k : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, leafOccurrenceBound C_k k (numGroups n) ≤ Nat.clog 2 n ^ k := by
  filter_upwards [eventually_ge_atTop (max 5 (2 ^ C_k))] with n hn
  refine leafOccurrenceBound_le_of_le hk ((le_max_left 5 (2 ^ C_k)).trans hn) ?_
  exact (Nat.clog_pow 2 C_k one_lt_two).symm.le.trans
    (Nat.clog_mono_right 2 ((le_max_right 5 (2 ^ C_k)).trans hn))

/-- Direct Lemma 4.8 feasibility bridge: for `1 ≤ k`, the Proposition 6.4 leaf-occurrence cap
`leafOccurrenceBound C_k k (numGroups n)` eventually discharges the `b ≤ ⌈log₂ n⌉ ^ k` hypothesis
of `ReplacementParams.exists_feasible`, yielding `ReplacementParams.Feasible k n b w M`. -/
theorem eventually_leafOccurrenceBound_feasible (C_k : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ ⦃b w M : ℕ⦄,
      1 ≤ b → b ≤ leafOccurrenceBound C_k k (numGroups n) →
      1 ≤ w → w ≤ Nat.clog 2 n ^ k →
      n ≤ M → M ≤ b * n → ReplacementParams.Feasible k n b w M := by
  obtain ⟨n₀, _, hfeas⟩ := ReplacementParams.exists_feasible hk
  filter_upwards [eventually_ge_atTop n₀, eventually_leafOccurrenceBound_le C_k hk] with
    n hn hleaf b w M hb₁ hb₂ hw₁ hw₂ hnM hMbn
  exact hfeas hn hb₁ (hb₂.trans hleaf) hw₁ hw₂ hnM hMbn

/-! ### Section 6.3 equation `(6.4)` and Proposition 6.4 runtime composition -/

private theorem uniform_bound_of_eventually {time : ℕ → ℕ → ℝ} {G : ℕ → ℝ}
    {d C_large : ℕ} {A : ℝ}
    (hG : ∀ n m : ℕ, time n m ≤ ((n : ℝ) + (m : ℝ) + 1) ^ d * G n)
    (hev : ∀ᶠ n : ℕ in atTop, G n ≤ (C_large : ℝ) * (2 : ℝ) ^ (A * interpolationScale n)) :
    ∃ C_total : ℕ, ∀ n m : ℕ, time n m ≤
      (C_total : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d * (2 : ℝ) ^ (A * interpolationScale n) := by
  obtain ⟨C_total, hC⟩ := exists_nat_mul_le_of_eventually
    (fun _ => Real.rpow_pos_of_pos two_pos _) hev
  exact ⟨C_total, fun n m => (hG n m).trans
    ((mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans_eq (by ring))⟩

private theorem leaf_poly_le_input_poly {n m m_leaf B_n C_B β : ℕ} (d_leaf : ℕ)
    (hm : m_leaf ≤ B_n * n) (hB : B_n ≤ C_B * Nat.clog 2 n ^ β) :
    ((n : ℝ) + (m_leaf : ℝ) + 1) ^ d_leaf ≤
      (((C_B + 1) ^ d_leaf : ℕ) : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ ((β + 1) * d_leaf) := by
  have hm_le : m_leaf ≤ C_B * (n + m + 1) ^ (β + 1) := by
    have h1 : m_leaf ≤ C_B * n ^ (β + 1) :=
      (hm.trans (Nat.mul_le_mul_right n
        (hB.trans (Nat.mul_le_mul_left C_B (Nat.pow_le_pow_left (Nat.clog_le_self 2 n) β))))
        ).trans_eq (by rw [pow_succ]; ring)
    exact h1.trans (Nat.mul_le_mul_left C_B (Nat.pow_le_pow_left (by omega) (β + 1)))
  have hn1_le : n + 1 ≤ (n + m + 1) ^ (β + 1) :=
    (by omega : n + 1 ≤ n + m + 1).trans (Nat.le_self_pow (by omega) _)
  have hsum_real : (n : ℝ) + (m_leaf : ℝ) + 1 ≤
      ((C_B + 1 : ℕ) : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ (β + 1) := by
    exact_mod_cast (show n + m_leaf + 1 ≤ (C_B + 1) * (n + m + 1) ^ (β + 1) by nlinarith)
  exact (pow_le_pow_left₀ (by positivity) hsum_real d_leaf).trans_eq
    (by rw [mul_pow, ← pow_mul]; push_cast; rfl)

private theorem rpow_two_mul_le_add_one {x A : ℝ} (n : ℕ)
    (hx : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (1 * interpolationScale n)) :
    (2 : ℝ) ^ x * (2 : ℝ) ^ (A * interpolationScale n) ≤
      (2 : ℝ) ^ ((A + 1) * interpolationScale n) := by
  real_log [hx]

private theorem rpow_two_le_add_one {x A : ℝ} (n : ℕ) (hA : 0 ≤ A)
    (hx : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (1 * interpolationScale n)) :
    (2 : ℝ) ^ x ≤ (2 : ℝ) ^ ((A + 1) * interpolationScale n) :=
  (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow one_le_two (mul_nonneg hA (interpolationScale_nonneg n)))).trans
    (rpow_two_mul_le_add_one n hx)

private theorem uniform_tree_leaf_time_bound
    (fb : ℕ → Prop) (hfb_ev : ∀ᶠ n : ℕ in atTop, ¬ fb n)
    (T : ℕ → ℝ) (hT_nn : ∀ n : ℕ, 0 ≤ T n) (C_T : ℕ) (A_T : ℝ) (hA_T : 0 ≤ A_T)
    (hT_ev : ∀ᶠ n : ℕ in atTop, T n ≤ (C_T : ℝ) * (2 : ℝ) ^ (A_T * interpolationScale n))
    (C_exhaust d_exhaust C_node d_node C_init_coeff C_init d_init d_leaf
      C_B β C_P e_B e_μ : ℕ)
    (A_sys : ℝ) (time : ℕ → ℕ → ℝ)
    (htime : ∀ n m : ℕ,
      (fb n ∧ time n m ≤ (C_exhaust : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_exhaust * (2 : ℝ) ^ n) ∨
      (∃ B_n m_leaf P_leaf : ℕ,
        m_leaf ≤ B_n * n ∧ B_n ≤ C_B * Nat.clog 2 n ^ β ∧
        P_leaf ≤ C_P * B_n ^ e_B * Nat.clog 2 (2 * m_leaf + 4) ^ e_μ ∧
        time n m ≤ T n *
          ((C_node : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_node +
            (C_init_coeff : ℝ) * (2 : ℝ) ^ ((C_init : ℝ) * (Nat.clog 2 n : ℝ) ^ d_init) +
            ((n : ℝ) + (m_leaf : ℝ) + 1) ^ d_leaf *
              (3 * (n : ℝ) * (2 * (m_leaf : ℝ) + 2) ^ P_leaf + 1) *
              (2 : ℝ) ^ (A_sys * interpolationScale n)))) :
    ∃ (C_total d_total : ℕ) (A_total : ℝ), 0 < A_total ∧
      ∀ n m : ℕ, time n m ≤
        (C_total : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_total *
          (2 : ℝ) ^ (A_total * interpolationScale n) := by
  classical
  let d_total : ℕ := max d_exhaust (max d_node ((β + 1) * d_leaf))
  let A' : ℝ := max A_sys 0
  let A_total : ℝ := A' + A_T + 1
  have hA'_nn : 0 ≤ A' := le_max_right A_sys 0
  have hA_pos : 0 < A_total := by dsimp only [A_total]; linarith
  let C_q : ℕ := queryExpCoeff C_B β C_P e_B e_μ
  let d_q : ℕ := β * e_B + e_μ + 1
  let K_coeff : ℕ := C_node + C_init_coeff + (C_B + 1) ^ d_leaf
  let C_large : ℕ := C_T * K_coeff
  let F_main : ℕ → ℝ := fun n =>
    T n * ((C_node : ℝ) +
      (C_init_coeff : ℝ) * (2 : ℝ) ^ ((C_init : ℝ) * (Nat.clog 2 n : ℝ) ^ d_init) +
      (((C_B + 1) ^ d_leaf : ℕ) : ℝ) *
        (2 : ℝ) ^ ((C_q : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ^ d_q) *
        (2 : ℝ) ^ (A' * interpolationScale n))
  let G : ℕ → ℝ := fun n => if fb n then max ((C_exhaust : ℝ) * (2 : ℝ) ^ n) (F_main n)
    else F_main n
  have hG_ex (n : ℕ) (hcond : fb n) : (C_exhaust : ℝ) * (2 : ℝ) ^ n ≤ G n := by
    simp only [G, hcond, ↓reduceIte]; exact le_max_left _ _
  have hG_main (n : ℕ) : F_main n ≤ G n := by
    dsimp only [G]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  have hG_large (n : ℕ) (hnot : ¬ fb n) : G n = F_main n := by
    simp only [G, hnot, ↓reduceIte]
  have hC_cast : (C_large : ℝ) = (C_T : ℝ) *
      ((C_node : ℝ) + (C_init_coeff : ℝ) + (((C_B + 1) ^ d_leaf : ℕ) : ℝ)) := by
    dsimp only [C_large, K_coeff]; push_cast; rfl
  clear_value G K_coeff C_large
  obtain ⟨C_total, hC⟩ := uniform_bound_of_eventually (time := time) (G := G)
    (d := d_total) (C_large := C_large) (A := A_total)
    (fun n m => by
      have hbase1 : (1 : ℝ) ≤ (n : ℝ) + (m : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hpow (k : ℕ) (hk : k ≤ d_total) :
          ((n : ℝ) + (m : ℝ) + 1) ^ k ≤ ((n : ℝ) + (m : ℝ) + 1) ^ d_total :=
        pow_le_pow_right₀ hbase1 hk
      have hd_pos : (1 : ℝ) ≤ ((n : ℝ) + (m : ℝ) + 1) ^ d_total := one_le_pow₀ hbase1
      have hA_le : (2 : ℝ) ^ (A_sys * interpolationScale n) ≤
          (2 : ℝ) ^ (A' * interpolationScale n) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_right (le_max_left A_sys 0) (interpolationScale_nonneg n))
      have hd_ex := hpow d_exhaust (le_max_left _ _)
      have hd_node := hpow d_node ((le_max_left _ _).trans (le_max_right _ _))
      have hd_leaf_deg := hpow ((β + 1) * d_leaf) ((le_max_right _ _).trans (le_max_right _ _))
      clear_value d_total A' A_total
      rcases htime n m with ⟨hfb_cond, hfb⟩ | ⟨B_n, m_leaf, P_leaf, hm, hB, hP, htr⟩
      · exact (hfb.trans_eq (by ring)).trans
          (mul_le_mul hd_ex (hG_ex n hfb_cond) (by positivity) (by positivity))
      · have hleaf_poly : ((n : ℝ) + (m_leaf : ℝ) + 1) ^ d_leaf ≤
            (((C_B + 1) ^ d_leaf : ℕ) : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_total :=
          (leaf_poly_le_input_poly d_leaf hm hB).trans (by gcongr)
        have hq : 3 * (n : ℝ) * (2 * (m_leaf : ℝ) + 2) ^ P_leaf + 1 ≤
            (2 : ℝ) ^ ((C_q : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ^ d_q) :=
          query_term_le_two_pow_succ_clog hm hB hP
        clear_value C_q d_q
        refine htr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hG_main n) (by positivity)))
        calc _ ≤ T n * ((C_node : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_total +
              (C_init_coeff : ℝ) * (2 : ℝ) ^ ((C_init : ℝ) * (Nat.clog 2 n : ℝ) ^ d_init) *
                ((n : ℝ) + (m : ℝ) + 1) ^ d_total +
              (((C_B + 1) ^ d_leaf : ℕ) : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_total *
                (2 : ℝ) ^ ((C_q : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ^ d_q) *
                (2 : ℝ) ^ (A' * interpolationScale n)) := by
              refine mul_le_mul_of_nonneg_left ?_ (hT_nn n)
              gcongr ?_ + ?_ + ?_
              · gcongr
              · exact le_mul_of_one_le_right (by positivity) hd_pos
              · gcongr
          _ = ((n : ℝ) + (m : ℝ) + 1) ^ d_total * F_main n := by
              dsimp only [F_main]
              ring)
    (by
      clear_value C_q d_q d_total
      filter_upwards [hfb_ev, hT_ev,
        eventually_two_pow_clog_pow_le (C_init : ℝ) d_init one_pos,
        eventually_two_pow_succ_clog_pow_le (C_q : ℝ) d_q one_pos]
        with n hfb_n hT_n hinit_ev hq_ev
      rw [hG_large n hfb_n]
      have hrho := interpolationScale_nonneg n
      have h2 : (2 : ℝ) ^ (A_total * interpolationScale n) =
          (2 : ℝ) ^ (A_T * interpolationScale n) * (2 : ℝ) ^ ((A' + 1) * interpolationScale n) := by
        real_log [A_total]
      calc F_main n
          ≤ ((C_T : ℝ) * (2 : ℝ) ^ (A_T * interpolationScale n)) *
              ((C_node : ℝ) * (2 : ℝ) ^ ((A' + 1) * interpolationScale n) +
                (C_init_coeff : ℝ) * (2 : ℝ) ^ ((A' + 1) * interpolationScale n) +
                (((C_B + 1) ^ d_leaf : ℕ) : ℝ) * (2 : ℝ) ^ ((A' + 1) * interpolationScale n)) := by
            dsimp only [F_main]
            gcongr ?_ * (?_ + ?_ + ?_)
            · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
                (Real.one_le_rpow one_le_two (mul_nonneg (by positivity) hrho))
            · exact mul_le_mul_of_nonneg_left (rpow_two_le_add_one n hA'_nn hinit_ev)
                (Nat.cast_nonneg _)
            · rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (rpow_two_mul_le_add_one (A := A') n hq_ev)
                (Nat.cast_nonneg _)
        _ = (C_large : ℝ) * (2 : ℝ) ^ (A_total * interpolationScale n) := by
            rw [hC_cast, h2]
            ring)
  exact ⟨C_total, d_total, A_total, hA_pos, hC⟩

/-- **Section 6.3 equation `(6.4)` (counting one sparse formula)**: on the promised sparse domain
`m ≤ C_B * ⌈log₂ n⌉ ^ β * n`, combining the finite `n < N₀` fallback with Lemma 6.1 initial-test
construction `2 ^ (C_init * ⌈log₂ n⌉ ^ d_init)` and at most `3 n (2 m + 2) ^ P + 1` candidate
calls each bounded by `(n + m + 1) ^ d_call * 2 ^ (A_sys * interpolationScale n)` yields
a uniform bound `C_sparse * (n + m + 1) ^ d_sparse * 2 ^ (A_sparse * interpolationScale n)` on
`time n m` across all `n, m : ℕ` with `m ≤ C_B * ⌈log₂ n⌉ ^ β * n`, with `0 < A_sparse`. Here
`time : ℕ → ℕ → ℝ` is an arbitrary function and these component bounds are the hypothesis `htime`
on it, with `P ≤ C_P * B ^ e_B * ⌈log₂ (2 m + 4)⌉ ^ e_μ` for some `B ≤ C_B * ⌈log₂ n⌉ ^ β` with
`m ≤ B * n`. -/
theorem sparse_formula_time_bound
    (N₀ C_exhaust d_exhaust C_init d_init d_call C_B β C_P e_B e_μ : ℕ) (A_sys : ℝ)
    (time : ℕ → ℕ → ℝ)
    (htime : ∀ n m : ℕ, m ≤ C_B * Nat.clog 2 n ^ β * n →
      (n < N₀ ∧
        time n m ≤ (C_exhaust : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_exhaust * (2 : ℝ) ^ n) ∨
      (N₀ ≤ n ∧ ∃ B P : ℕ, m ≤ B * n ∧ B ≤ C_B * Nat.clog 2 n ^ β ∧
        P ≤ C_P * B ^ e_B * Nat.clog 2 (2 * m + 4) ^ e_μ ∧
        time n m ≤ (2 : ℝ) ^ ((C_init : ℝ) * (Nat.clog 2 n : ℝ) ^ d_init) +
          ((n : ℝ) + (m : ℝ) + 1) ^ d_call *
            (3 * (n : ℝ) * (2 * (m : ℝ) + 2) ^ P + 1) *
            (2 : ℝ) ^ (A_sys * interpolationScale n))) :
    ∃ (C_sparse d_sparse : ℕ) (A_sparse : ℝ), 0 < A_sparse ∧
      ∀ n m : ℕ, m ≤ C_B * Nat.clog 2 n ^ β * n →
        time n m ≤
          (C_sparse : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_sparse *
            (2 : ℝ) ^ (A_sparse * interpolationScale n) := by
  let time_sparse : ℕ → ℕ → ℝ := fun n m =>
    if m ≤ C_B * Nat.clog 2 n ^ β * n then time n m else 0
  obtain ⟨C_sparse, d_sparse, A_sparse, hA_pos, hC⟩ := uniform_tree_leaf_time_bound
    (fun n => n < N₀) (by filter_upwards [eventually_ge_atTop N₀] with n hn; omega)
    (fun _ => 1) (fun _ => zero_le_one) 1 0 le_rfl
    (Eventually.of_forall fun _ => by
      simp only [Nat.cast_one, zero_mul, Real.rpow_zero, mul_one, le_rfl])
    C_exhaust d_exhaust 0 0 1 C_init d_init d_call C_B β C_P e_B e_μ A_sys time_sparse
    (fun n m => by
      by_cases hm_dom : m ≤ C_B * Nat.clog 2 n ^ β * n
      · rcases htime n m hm_dom with ⟨hlt, hfb⟩ | ⟨_, B, P, hm, hB, hP, hsp⟩
        · exact Or.inl ⟨hlt, by simpa only [time_sparse, hm_dom, ↓reduceIte] using hfb⟩
        · refine Or.inr ⟨B, m, P, hm, hB, hP, ?_⟩
          simpa only [time_sparse, hm_dom, ↓reduceIte, CharP.cast_eq_zero, zero_mul, Nat.cast_one,
            one_mul, zero_add] using hsp
      · exact Or.inr ⟨0, 0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by
          simp only [time_sparse, hm_dom, ↓reduceIte]; positivity⟩)
  refine ⟨C_sparse, d_sparse, A_sparse, hA_pos, fun n m hm_dom => ?_⟩
  simpa only [time_sparse, hm_dom, ↓reduceIte] using hC n m

/-- **General Proposition 6.4 runtime-composition theorem** (including polynomial-exponent `P_leaf`
as in Lemma 6.1's `P = 20000 B² μ²` and optional per-leaf initial-matrix construction cost):
if an arbitrary function `time : ℕ → ℕ → ℝ` satisfies, for all `n, m : ℕ`, either the
exhaustive-search fallback bound (with `n < N₀` or `numGroups n < 2`) or the sparsification-tree
traversal bound (with `2 ≤ numGroups n`) of the hypothesis `htime`, then there are
`C_total, d_total : ℕ` and `A_total > 0` with
`time n m ≤ C_total * (n + m + 1) ^ d_total * 2 ^ (A_total * interpolationScale n)` for all
`n, m : ℕ`. -/
theorem prop64_time_bound_general
    (N₀ C_exhaust d_exhaust C_tree d_tree C_node d_node C_init_coeff C_init d_init d_leaf
      C_B β C_P e_B e_μ : ℕ)
    (A_sys : ℝ) (time : ℕ → ℕ → ℝ)
    (htime : ∀ n m : ℕ,
      ((n < N₀ ∨ numGroups n < 2) ∧
        time n m ≤ (C_exhaust : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_exhaust * (2 : ℝ) ^ n) ∨
      (2 ≤ numGroups n ∧ ∃ B_n m_leaf P_leaf : ℕ,
        m_leaf ≤ B_n * n ∧ B_n ≤ C_B * Nat.clog 2 n ^ β ∧
        P_leaf ≤ C_P * B_n ^ e_B * Nat.clog 2 (2 * m_leaf + 4) ^ e_μ ∧
        time n m ≤
          (C_tree : ℝ) * ((n : ℝ) + (numGroups n : ℝ) + 1) ^ d_tree *
            (2 : ℝ) ^ (n / numGroups n + 1 : ℕ) *
            ((C_node : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_node +
              (C_init_coeff : ℝ) * (2 : ℝ) ^ ((C_init : ℝ) * (Nat.clog 2 n : ℝ) ^ d_init) +
              ((n : ℝ) + (m_leaf : ℝ) + 1) ^ d_leaf *
                (3 * (n : ℝ) * (2 * (m_leaf : ℝ) + 2) ^ P_leaf + 1) *
                (2 : ℝ) ^ (A_sys * interpolationScale n)))) :
    ∃ (C_total d_total : ℕ) (A_total : ℝ), 0 < A_total ∧
      ∀ n m : ℕ, time n m ≤
        (C_total : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_total *
          (2 : ℝ) ^ (A_total * interpolationScale n) := by
  refine uniform_tree_leaf_time_bound
    (fun n => n < N₀ ∨ numGroups n < 2)
    (by filter_upwards [eventually_ge_atTop N₀, eventually_two_le_numGroups] with n hn hs; omega)
    (fun n => (C_tree : ℝ) * ((n : ℝ) + (numGroups n : ℝ) + 1) ^ d_tree *
      (2 : ℝ) ^ (n / numGroups n + 1 : ℕ))
    (fun _ => by positivity) (2 * C_tree) 17 (by norm_num)
    (by
      filter_upwards [eventually_poly_mul_two_pow_div_numGroups_le d_tree] with n htree
      have hdiv_pow :
          (2 : ℝ) ^ (n / numGroups n + 1 : ℕ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / (numGroups n : ℝ)) := by
        have hle : ((n / numGroups n : ℕ) : ℝ) ≤ (n : ℝ) / (numGroups n : ℝ) := Nat.cast_div_le
        real_log
      calc (C_tree : ℝ) * ((n : ℝ) + (numGroups n : ℝ) + 1) ^ d_tree *
              (2 : ℝ) ^ (n / numGroups n + 1 : ℕ)
          ≤ (C_tree : ℝ) * ((n : ℝ) + (numGroups n : ℝ) + 1) ^ d_tree *
              (2 * (2 : ℝ) ^ ((n : ℝ) / (numGroups n : ℝ))) := by gcongr
        _ = ((2 * C_tree : ℕ) : ℝ) * (((n : ℝ) + (numGroups n : ℝ) + 1) ^ d_tree *
              (2 : ℝ) ^ ((n : ℝ) / (numGroups n : ℝ))) := by push_cast; ring
        _ ≤ ((2 * C_tree : ℕ) : ℝ) * (2 : ℝ) ^ ((17 : ℝ) * interpolationScale n) := by gcongr)
    C_exhaust d_exhaust C_node d_node C_init_coeff C_init d_init d_leaf C_B β C_P e_B e_μ A_sys time
    fun n m => by
      rcases htime n m with hfb | ⟨_, B_n, m_leaf, P_leaf, hm, hB, hP, htr⟩
      · exact Or.inl hfb
      · exact Or.inr ⟨B_n, m_leaf, P_leaf, hm, hB, hP, htr⟩

/-- **Proposition 6.4 runtime-composition theorem** (printed pp. 43–44): combining
1. tree node/leaf count `≤ C_tree * (n + s_n + 1) ^ d_tree * 2 ^ (n / s_n + 1)`
   for `s_n = numGroups n`,
2. per-leaf sparse-formula count time
   `≤ (n + m_leaf + 1) ^ d_leaf * (3 * n * (2 * m_leaf + 2) ^ P_leaf + 1) * 2 ^ (A_sys * ρ(n))`
   with `m_leaf ≤ B_n * n`, `B_n ≤ C_B * ⌈log₂ n⌉ ^ β`, and `P_leaf ≤ C_P * ⌈log₂ (2 m_leaf + 4)⌉`,
3. per-node processing overhead `(n + m + 1) ^ d_node`, and
4. finite small-`n` / `numGroups n < 2` exhaustive-search fallback
   `C_exhaust * (n + m + 1) ^ d_exhaust * 2 ^ n`,
there exist `C_total, d_total : ℕ` and `A_total > 0` with
`time n m ≤ C_total * (n + m + 1) ^ d_total * 2 ^ (A_total * interpolationScale n)` for all
`n, m : ℕ`. Here `time : ℕ → ℕ → ℝ` is an arbitrary function and items 1–4 are the hypothesis
`htime` on it: for each `n, m`, either `time n m` is at most bound 4 with `n < N₀` or
`numGroups n < 2`, or `2 ≤ numGroups n` and, for some `m_leaf`, `B_n`, `P_leaf` as in item 2,
`time n m` is at most bound 1 times the sum of bounds 3 and 2. -/
theorem prop64_time_bound
    (N₀ C_exhaust d_exhaust C_tree d_tree d_node d_leaf C_B β C_P : ℕ) (A_sys : ℝ)
    (time : ℕ → ℕ → ℝ)
    (htime : ∀ n m : ℕ,
      ((n < N₀ ∨ numGroups n < 2) ∧
        time n m ≤ (C_exhaust : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_exhaust * (2 : ℝ) ^ n) ∨
      (2 ≤ numGroups n ∧ ∃ B_n m_leaf P_leaf : ℕ,
        m_leaf ≤ B_n * n ∧ B_n ≤ C_B * Nat.clog 2 n ^ β ∧
        P_leaf ≤ C_P * Nat.clog 2 (2 * m_leaf + 4) ∧
        time n m ≤
          (C_tree : ℝ) * ((n : ℝ) + (numGroups n : ℝ) + 1) ^ d_tree *
            (2 : ℝ) ^ (n / numGroups n + 1 : ℕ) *
            (((n : ℝ) + (m : ℝ) + 1) ^ d_node +
              ((n : ℝ) + (m_leaf : ℝ) + 1) ^ d_leaf *
                (3 * (n : ℝ) * (2 * (m_leaf : ℝ) + 2) ^ P_leaf + 1) *
                (2 : ℝ) ^ (A_sys * interpolationScale n)))) :
    ∃ (C_total d_total : ℕ) (A_total : ℝ), 0 < A_total ∧
      ∀ n m : ℕ, time n m ≤
        (C_total : ℝ) * ((n : ℝ) + (m : ℝ) + 1) ^ d_total *
          (2 : ℝ) ^ (A_total * interpolationScale n) := by
  refine prop64_time_bound_general N₀ C_exhaust d_exhaust C_tree d_tree 1 d_node 0 0 0 d_leaf
    C_B β C_P 0 1 A_sys time fun n m => ?_
  rcases htime n m with hfb | ⟨hs2, B_n, m_leaf, P_leaf, hm, hB, hP, htr⟩
  · exact Or.inl hfb
  · refine Or.inr ⟨hs2, B_n, m_leaf, P_leaf, hm, hB, ?_, ?_⟩
    · simpa only [pow_zero, mul_one, pow_one] using hP
    · simpa only [Nat.cast_one, one_mul, CharP.cast_eq_zero, zero_mul, add_zero] using htr

end SparseCountingScale

end Cslib.Complexity.SubexponentialSAT
