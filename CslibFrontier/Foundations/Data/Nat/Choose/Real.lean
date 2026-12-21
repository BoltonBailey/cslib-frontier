/-
Copyright (c) 2026 Samuel Schlesinger, Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, OpenAI, Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring

/-!
# Real bounds for partial binomial sums

The binomial generating function gives `∑ j ≤ e, q.choose j ≤ exp (q / T) * T ^ e`
for any real `T ≥ 1`. For `0 < e ≤ q`, choosing `T = q / e` gives `(exp 1 * q / e) ^ e`.
This bound remains valid above half the dimension. At radius zero the sum and bound are both one.

The generating-function proof is shared with the sparsification lemma. The logarithmic
consequences turn an exponential lower bound on the square of a partial binomial sum into
size-activity bounds for positive radius `1 ≤ e ≤ q`.

An exact integer logarithm test also bounds the tail of dimension `C * N` and radius
`Γ * N / M` by `2 ^ (N / B)` for every `N`. This is an original specialization of the
generating-function bound, motivated by the geometric thresholds in Appendix A.3 of
[OpenAI2026ETH]; it does not construct the parameters or bound the cost of selecting them.

## Main results

* `Cslib.sum_choose_le_exp_mul_pow`: a real-parameter generating-function bound.
* `Cslib.sum_choose_le_exp_one_mul_div_pow`: the bound with parameter `q / e`.
* `Nat.choose_le_exp_mul_div_pow`: its single-binomial-coefficient consequence, for all `n, k`.
* `Nat.choose_div_choose_le_pow`: real-division containment bound
  `C(M, j) / C(q, j) ≤ (M / q) ^ j` for `M ≤ q`, `0 < q`, `j ≤ q`.
* `Cslib.sum_choose_le_two_rpow_div`: the geometric tail under an exact integer budget test.
* `Cslib.sum_choose_le_two_pow_div_add_one`: its natural-number rounded form.
* `Cslib.le_mul_logb_of_two_pow_le_sum_choose_sq`: the logarithmic consequence.
* `Cslib.mul_rpow_le_of_two_pow_le_sum_choose_sq`: the rearranged size lower bound.
* `Cslib.div_pow_le_choose`, `Cslib.mul_logb_div_le_logb_choose`,
  `Cslib.logb_choose_le_mul_logb_exp_mul_div`, `Cslib.logb_add_choose_le`,
  `Cslib.logb_choose_sub_logb_choose_sub_le`,
  `Cslib.logb_choose_sub_logb_sub_three_mul_choose_sub_le`: power and base-2 logarithm bounds for
  individual binomial coefficients and binomial differences.
* `Cslib.log_add_choose_le_two_mul_sqrt`: `log C(m + n, n) ≤ 2 √(m n)` in natural logarithms, a
  step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026], proved as
  `Cslib.Query.exists_msf_program_countQueries_le` (the paper's Fact 2.1, §2, p. 11).
* `Real.exists_one_le_and_mul_pow_le_pow`: a polynomial is eventually below an exponential with base
  `r > 1`.

## References

* [*Threshold Circuits as Decision Trees and Finite-State Programs*, Theorem 3.2]
  [ThresholdCircuitRepresentations2026]
* [C. Calabro, R. Impagliazzo, R. Paturi, *A duality between clause width and clause density for
  SAT*][CalabroImpagliazzoPaturi2006]
* [OpenAI, *The Exponential Time Hypothesis is False*, Appendix A.3, pp. 46–47][OpenAI2026ETH]
* [S. Khanna, A. Putterman, J. Song, *A Deterministic Linear Time Algorithm for Minimum Spanning
  Tree*, Fact 2.1][KhannaPuttermanSong2026]
-/

public section

namespace Cslib

open Finset

/-- A partial binomial sum is at most `exp (q / T) * T ^ e` for every real `T ≥ 1`.
The radius `e` may exceed `q`. -/
theorem sum_choose_le_exp_mul_pow (q e : ℕ) (T : ℝ) (hT : 1 ≤ T) :
    (∑ j ∈ range (e + 1), (q.choose j : ℝ)) ≤ Real.exp (q / T) * T ^ e := by
  have hpartial : ∑ j ∈ range (e + 1), (q.choose j : ℝ) * (1 / T) ^ j ≤ (1 / T + 1) ^ q := by
    refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (le_max_left (e + 1) (q + 1)))
      fun _ _ _ => by positivity).trans_eq ?_
    rw [← sum_subset (range_subset_range.mpr (le_max_right (e + 1) (q + 1))) fun j _ hj => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_mul], add_pow]
    exact sum_congr rfl fun _ _ => by ring
  have h1 : (∑ j ∈ range (e + 1), (q.choose j : ℝ)) ≤
      (∑ j ∈ range (e + 1), (q.choose j : ℝ) * (1 / T) ^ j) * T ^ e := by
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hje : (j : ℝ) ≤ e := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    have : 1 ≤ (1 / T) ^ j * T ^ e := by real_log
    nlinarith [Nat.cast_nonneg (α := ℝ) (q.choose j)]
  exact h1.trans ((mul_le_mul_of_nonneg_right hpartial (by positivity)).trans
    (by real_log [Real.add_one_le_exp (1 / T)]))

/-- The standard bound `(exp 1 * q / e) ^ e` holds throughout `e ≤ q`, not just for
`e ≤ q / 2`. At `e = 0` both sides are one. -/
theorem sum_choose_le_exp_one_mul_div_pow {q e : ℕ} (heq : e ≤ q) :
    (∑ j ∈ range (e + 1), (q.choose j : ℝ)) ≤ (Real.exp 1 * q / e) ^ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · simp
  have _ : 0 < q := he0.trans_le heq
  have hT : (1 : ℝ) ≤ q / e := (one_le_div (by positivity)).mpr (by exact_mod_cast heq)
  exact (sum_choose_le_exp_mul_pow q e ((q : ℝ) / e) hT).trans_eq (by real_log)

end Cslib

namespace Nat

/-- A single binomial coefficient is at most `(exp 1 * n / k)^k`, including `k = 0`.
This follows from `Cslib.sum_choose_le_exp_one_mul_div_pow` when `k ≤ n`; otherwise the
coefficient vanishes. The statement is also present in
[Anthropic's formal source](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Util/Choose.lean#L52-L53);
this proof reuses the partial-sum bound. -/
theorem choose_le_exp_mul_div_pow (n k : ℕ) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  by_cases hkn : k ≤ n
  · exact (Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.mpr (by omega))).trans (Cslib.sum_choose_le_exp_one_mul_div_pow hkn)
  · rw [choose_eq_zero_of_lt (by omega), cast_zero]
    positivity

/-- Elementary binomial upper bound `(n.choose k : ℝ) ≤ (3 * n / k) ^ k`, including `k = 0`,
derived from `Nat.choose_le_exp_mul_div_pow` and `Real.exp_one_lt_three`. -/
theorem choose_le_three_mul_div_pow (n k : ℕ) :
    (n.choose k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
  refine (choose_le_exp_mul_div_pow n k).trans ?_
  gcongr
  exact Real.exp_one_lt_three.le

/-- Sampling-without-replacement containment bound: for `M ≤ q` and `0 < q`,
`C(M, j) / C(q, j) ≤ (M / q) ^ j` for all `j ≤ q`. Derived from `Nat.choose_mul_pow_le`. -/
theorem choose_div_choose_le_pow {M q : ℕ} (hMq : M ≤ q) (hq : 0 < q) (j : ℕ) (hj : j ≤ q) :
    (M.choose j : ℝ) / (q.choose j : ℝ) ≤ ((M : ℝ) / (q : ℝ)) ^ j := by
  rw [div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hj))
    (pow_pos (Nat.cast_pos.mpr hq) j), mul_comm ((M : ℝ) ^ j)]
  exact_mod_cast Nat.choose_mul_pow_le hMq j

end Nat

namespace Cslib

open Finset

/-- For any input size `N`, the tail with dimension `C * N` and radius `Γ * N / M` is at most
`2 ^ (N / B)` when the exact integer test `B * Γ * ⌈log₂ (4 * C * M)⌉ ≤ M` holds.
This is an original corollary of `sum_choose_le_exp_mul_pow`, motivated by Appendix A.3 of
[OpenAI2026ETH], rather than a verbatim result from that source. Zero input and zero radius are
included. The parameters are supplied; no parameter-selection or complexity bound is asserted. -/
theorem sum_choose_le_two_rpow_div {C Γ M B : ℕ} (hC : 4 ≤ C) (hΓ : 4 ≤ Γ)
    (hM : 0 < M) (hB : 1 ≤ B) (hbudget : B * Γ * Nat.clog 2 (4 * C * M) ≤ M)
    (N : ℕ) :
    (∑ j ∈ range (Γ * N / M + 1), ((C * N).choose j : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) / B) := by
  let h := Nat.clog 2 (4 * C * M)
  have hΓM : Γ ≤ M := by
    have hh : 0 < h := Nat.clog_pos (by decide : 1 < 2) (by nlinarith)
    nlinarith [Nat.le_mul_of_pos_left Γ hB]
  let T : ℝ := C * M / Γ
  have hT : 1 ≤ T := (one_le_div (by cast_linarith)).mpr (by cast_nlinarith)
  have hradius : ((Γ * N / M : ℕ) : ℝ) ≤ Γ * N / M :=
    (le_div_iff₀ (by cast_linarith)).mpr (by exact_mod_cast Nat.div_mul_le_self (Γ * N) M)
  have hbase : Real.exp 1 * T ≤ (2 : ℝ) ^ h := by
    refine le_trans (b := ((4 * C * M : ℕ) : ℝ)) ?_
      (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (4 * C * M))
    rw [mul_div_assoc', div_le_iff₀ (by cast_linarith)]
    cast_nlinarith [Real.exp_one_lt_three, show (0 : ℝ) ≤ (C : ℝ) * M by positivity]
  have hexponent : (h : ℝ) * (Γ * N / M) ≤ (N : ℝ) / B := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by cast_linarith) (by cast_linarith)]
    cast_linarith [Nat.mul_le_mul_right N hbudget]
  have hratio : ((C * N : ℕ) : ℝ) / T = Γ * N / M := by
    rw [Nat.cast_mul, show T = C * M / Γ from rfl]
    field_simp
  refine (sum_choose_le_exp_mul_pow (C * N) (Γ * N / M) T hT).trans ?_
  rw [hratio]
  real_log [hbase]

/-- The natural-number rounding of `sum_choose_le_two_rpow_div`, suitable for a discrete
leaf-count or round budget. The division in the conclusion is natural-number division. -/
theorem sum_choose_le_two_pow_div_add_one {C Γ M B : ℕ} (hC : 4 ≤ C) (hΓ : 4 ≤ Γ)
    (hM : 0 < M) (hB : 1 ≤ B) (hbudget : B * Γ * Nat.clog 2 (4 * C * M) ≤ M)
    (N : ℕ) :
    ∑ j ∈ range (Γ * N / M + 1), (C * N).choose j ≤ 2 ^ (N / B + 1) := by
  have hround : (N : ℝ) / B ≤ ((N / B + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ (by cast_linarith)).mpr
      (by cast_nlinarith [Nat.lt_mul_div_succ N (by omega : 0 < B)])
  have h := (sum_choose_le_two_rpow_div hC hΓ hM hB hbudget N).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hround)
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

/-- If the square of the radius-`e` binomial sum is at least `2 ^ m` with `1 ≤ e ≤ q`, then
`m / 2 ≤ e * log₂ (exp 1 * q / e)`. -/
theorem le_mul_logb_of_two_pow_le_sum_choose_sq {m q e : ℕ} (he0 : 1 ≤ e) (heq : e ≤ q)
    (h : 2 ^ m ≤ (∑ j ∈ range (e + 1), q.choose j) ^ 2) :
    (m : ℝ) / 2 ≤ e * Real.logb 2 (Real.exp 1 * q / e) := by
  have hpow : (2 : ℝ) ^ m ≤ ((Real.exp 1 * q / e) ^ e) ^ 2 :=
    (by exact_mod_cast h : (2 : ℝ) ^ m ≤ _).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (sum_choose_le_exp_one_mul_div_pow heq) 2)
  rw [Real.logb]
  real_log [hpow]

/-- The logarithmic partial-binomial-sum bound rearranged as a lower bound on `q`,
for `1 ≤ e ≤ q`. -/
theorem mul_rpow_le_of_two_pow_le_sum_choose_sq {m q e : ℕ} (he0 : 1 ≤ e) (heq : e ≤ q)
    (h : 2 ^ m ≤ (∑ j ∈ range (e + 1), q.choose j) ^ 2) :
    e / Real.exp 1 * (2 : ℝ) ^ ((m : ℝ) / (2 * e)) ≤ q := by
  have hlog := le_mul_logb_of_two_pow_le_sum_choose_sq he0 heq h
  rw [Real.logb] at hlog
  real_log [hlog]

/-- Real-division form of `Nat.choose_mul_pow_le` at `a = k`: `((N : ℝ) / k) ^ k ≤ N.choose k`. -/
theorem div_pow_le_choose {N k : ℕ} (hk : k ≤ N) : ((N : ℝ) / (k : ℝ)) ^ k ≤ (N.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp
  · rw [div_pow, div_le_iff₀ (pow_pos (by exact_mod_cast hpos) k)]
    exact_mod_cast (by simpa [Nat.choose_self] using Nat.choose_mul_pow_le hk k)

/-- Base-2 logarithmic form of `div_pow_le_choose` for `1 ≤ k ≤ N`. -/
theorem mul_logb_div_le_logb_choose {N k : ℕ} (hk₀ : 1 ≤ k) (hk : k ≤ N) :
    (k : ℝ) * Real.logb 2 ((N : ℝ) / (k : ℝ)) ≤ Real.logb 2 (N.choose k) := by
  have _ : 0 < N.choose k := Nat.choose_pos hk
  rw [Real.logb, Real.logb]
  real_log [div_pow_le_choose hk]

/-- Base-2 logarithmic form of `Nat.choose_le_exp_mul_div_pow` for `1 ≤ k ≤ N`. -/
theorem logb_choose_le_mul_logb_exp_mul_div {N k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ N) :
    Real.logb 2 (N.choose k) ≤ (k : ℝ) * Real.logb 2 (Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
  have _ : 0 < N.choose k := Nat.choose_pos hk
  rw [Real.logb, Real.logb]
  real_log [Nat.choose_le_exp_mul_div_pow N k]

/-- Base-2 logarithm of `(n + m).choose m` for `1 ≤ m ≤ n` ([LiLiangYuZhou2023], Section 5.2,
p. 25 / PDF p. 26): `log₂ C(n + m, m) ≤ 3 * m + m * log₂ (n / m)`. -/
theorem logb_add_choose_le {n m : ℕ} (hm₀ : 1 ≤ m) (hmn : m ≤ n) :
    Real.logb 2 ((n + m).choose m) ≤ 3 * (m : ℝ) + (m : ℝ) * Real.logb 2 ((n : ℝ) / (m : ℝ)) := by
  have _ : 0 < (n + m).choose m := Nat.choose_pos (Nat.le_add_left m n)
  have h2 : Real.exp 1 * ((n + m : ℕ) : ℝ) ≤ 8 * (n : ℝ) := by
    cast_nlinarith [Real.exp_one_lt_three]
  rw [Real.logb, Real.logb]
  real_log [Nat.choose_le_exp_mul_div_pow (n + m) m, h2]

/-- **The logarithm of a binomial coefficient is at most `2 √(m n)`**, a step in the proof of
Theorem 4.1 of [KhannaPuttermanSong2026] (the paper's Fact 2.1, §2, p. 11):
`log C(m + n, n) ≤ 2 √(m n)`, with the natural logarithm. The source states it for positive `m, n`;
it also holds when either is zero, where both sides vanish. The term `C(m + n, n) mᵐ nⁿ` of the
binomial expansion of `(m + n) ^ (m + n)` gives
`log C(m + n, n) ≤ m log (n / m + 1) + n log (m / n + 1)`, and `log (x + 1) ≤ √x`
(`Real.log_add_one_le_sqrt`) bounds each term by `√(m n)`. -/
theorem log_add_choose_le_two_mul_sqrt (m n : ℕ) :
    Real.log ((m + n).choose n) ≤ 2 * √(m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hterm : ((m + n).choose n : ℝ) * (m : ℝ) ^ m * (n : ℝ) ^ n ≤ ((m : ℝ) + n) ^ (m + n) := by
    rw [add_pow, ← Nat.choose_symm_add]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      single_le_sum (f := fun k => (m : ℝ) ^ k * (n : ℝ) ^ (m + n - k) * ((m + n).choose k))
        (fun _ _ => by positivity) (mem_range.2 (by omega : m < m + n + 1))
  have _ : 0 < (m + n).choose n := Nat.choose_pos (by omega)
  have h2 := Real.log_add_one_le_sqrt (by positivity : (0 : ℝ) ≤ n / m)
  have h3 := Real.log_add_one_le_sqrt (by positivity : (0 : ℝ) ≤ m / n)
  rw [div_add_one (Nat.cast_ne_zero.2 hm.ne'), add_comm (n : ℝ)] at h2
  rw [div_add_one (Nat.cast_ne_zero.2 hn.ne')] at h3
  have e2 : (m : ℝ) * √((n : ℝ) / m) = √(m * n) := by real_log
  have e3 : (n : ℝ) * √((m : ℝ) / n) = √(m * n) := by real_log
  real_log [hterm, h2, h3]

/-- Logarithmic form of `choose_le_two_pow_mul_choose_sub` ([LiLiangYuZhou2023], Section 5.2,
pp. 24–25 / PDF pp. 25–26): `log₂ C(U, k) - log₂ C(U - d, k) ≤ k`. -/
theorem logb_choose_sub_logb_choose_sub_le {U d k : ℕ} (hk : k ≤ U - d) (h : 2 * d + k ≤ U + 1) :
    Real.logb 2 (U.choose k) - Real.logb 2 ((U - d).choose k) ≤ (k : ℝ) := by
  have hlog := Real.logb_le_logb_add_of_le_mul_pow (a := ((U - d).choose k : ℝ)) (k := k)
    (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr (Nat.choose_pos (hk.trans (Nat.sub_le U d))))
    (by exact_mod_cast (Nat.mul_comm _ _ ▸ Nat.choose_le_two_pow_mul_choose_sub hk h))
  linarith

/-- Binomial difference estimate for simultaneously shrinking ground set by `3 * m` and subset size
by `m` ([LiLiangYuZhou2023], Section 8, p. 30 / PDF p. 31): for `3 * n ≤ U` and `1 ≤ m ≤ n`,
`log₂ C(U, n) - log₂ C(U - 3 * m, n - m) ≤ m * log₂ (U / n) + 5 * m`. -/
theorem logb_choose_sub_logb_sub_three_mul_choose_sub_le {U n m : ℕ}
    (hU : 3 * n ≤ U) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Real.logb 2 (U.choose n) - Real.logb 2 ((U - 3 * m).choose (n - m)) ≤
      (m : ℝ) * Real.logb 2 ((U : ℝ) / (n : ℝ)) + 5 * (m : ℝ) := by
  have _ : 0 < U := by omega
  have _ : 0 < U.choose n := Nat.choose_pos (by omega)
  have _ : 0 < (U - 3 * m).choose (n - m) := Nat.choose_pos (by omega)
  have _ : 0 < U.choose (n - m) := Nat.choose_pos (by omega)
  have _ : 0 < n.choose m := Nat.choose_pos hmn
  have _ : 0 < (U - (n - m)).choose m := Nat.choose_pos (by omega)
  have h1 : (U.choose (n - m) : ℝ) ≤ (2 : ℝ) ^ (3 * m) * ((U - 3 * m).choose (n - m) : ℝ) := by
    exact_mod_cast Nat.choose_le_two_pow_mul_choose_sub_of_two_mul_le
      (N := U) (d := 3 * m) (k := n - m) (by omega) (by omega)
  have habs : (U.choose n : ℝ) * (n.choose m : ℝ) =
      (U.choose (n - m) : ℝ) * (((U - (n - m)).choose m : ℕ) : ℝ) := by
    exact_mod_cast (by
      simpa [← Nat.choose_symm (Nat.sub_le n m), Nat.sub_sub_self hmn] using
        @Nat.choose_mul U n (n - m) (by omega))
  have hc_Um : (((U - (n - m)).choose m : ℕ) : ℝ) ≤ (3 * (U : ℝ) / m) ^ m :=
    (Nat.cast_le.mpr (Nat.choose_le_choose m (Nat.sub_le U _))).trans
      (Nat.choose_le_three_mul_div_pow U m)
  rw [Real.logb, Real.logb, Real.logb]
  real_log [h1, habs, div_pow_le_choose hmn, hc_Um, (by norm_num : (3 : ℝ) ≤ 4)]

end Cslib

namespace Real

open Filter

/-- A polynomial is eventually below an exponential with base `r > 1`. -/
theorem exists_one_le_and_mul_pow_le_pow (C : ℝ) (d : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ α : ℕ, 1 ≤ α ∧ C * (α : ℝ) ^ d ≤ r ^ α := by
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨α, hα, hα1⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt d hr).eventually
    (gt_mem_nhds (inv_pos.mpr hC))).and (eventually_ge_atTop 1)).exists
  refine ⟨α, hα1, ?_⟩
  rw [div_lt_iff₀ (pow_pos (by linarith) α)] at hα
  have h1 : (|C| + 1) * (α : ℝ) ^ d ≤ r ^ α := by
    simpa [mul_inv_cancel_left₀ hC.ne'] using mul_le_mul_of_nonneg_left hα.le hC.le
  nlinarith [le_abs_self C, pow_nonneg (Nat.cast_nonneg (α := ℝ) α) d]

end Real
