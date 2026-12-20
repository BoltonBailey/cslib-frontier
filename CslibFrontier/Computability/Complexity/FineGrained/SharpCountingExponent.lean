/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.CountingScale
import CslibFrontier.Computability.Complexity.FineGrained.SparseBranchAsymptotics
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The arbitrary-density exponent of Appendix D.3

`sharpCountingExponent n` is `n * log (log (n + 16)) / √(log (n + 16))`. `Real.log` is the
natural logarithm, and the argument is shifted by sixteen, the same convention as
`interpolationScale`. The arbitrary-density bound of [OpenAI2026ETH], Appendix D.3 (p. 57),
writes `n log log n / √log n`. The shift keeps the value defined at every natural number.
For `n ≥ 20` the two differ by a constant factor, which the `O_k` of that bound absorbs.

`div_mul_clog_le_sharpCountingExponent` is the arithmetic content of the sentence in the proof
of Lemma D.2 (p. 56) that `s / √log s = O(n ν / √λ)` is `O(n log log n / √log n)`, for
`s = n ν`, `λ = ⌈log₂ n⌉` and `ν = ⌈log₂ λ⌉`. This module does not construct a counter.
`ContractionCounting.exists_modelCounter` already gives the fixed-density half on `CNF.numVars`.
The declared-variable linear-density lift and one machine that meets both halves are
`Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`, which proves Theorem 1.1.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent`

## Main results

* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent_le_mul_log_log_div_sqrt`
* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent_le_interpolationScale`
* `Cslib.Complexity.SubexponentialSAT.two_pow_mul_sharpCountingExponent_le_interpolationScale`
* `Cslib.Complexity.SubexponentialSAT.one_le_sharpCountingExponent`
* `Cslib.Complexity.SubexponentialSAT.div_mul_clog_le_sharpCountingExponent`
* `Cslib.Complexity.SubexponentialSAT.exists_clogPow_le_sharpCountingExponent`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.3 (p. 57) and
  Lemma D.2 (p. 56).
-/

public section

namespace Cslib.Complexity.SubexponentialSAT

/-- The arbitrary-density exponent of Appendix D.3, with the natural logarithm and the same shift
by sixteen as `interpolationScale`. -/
@[expose]
noncomputable def sharpCountingExponent (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (Real.log ((n : ℝ) + 16)) / Real.sqrt (Real.log ((n : ℝ) + 16))

/-- The shifted exponent is zero at zero. -/
@[simp]
theorem sharpCountingExponent_zero : sharpCountingExponent 0 = 0 := by
  simp [sharpCountingExponent]

/-- The shifted exponent is nonnegative. -/
theorem sharpCountingExponent_nonneg (n : ℕ) : 0 ≤ sharpCountingExponent n :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_log_add_sixteen_pos n).le) (Real.sqrt_nonneg _)

/-- For `n ≥ 16`, the shifted exponent is at most twice the unshifted paper expression
`n log log n / √log n`. -/
theorem sharpCountingExponent_le_mul_log_log_div_sqrt {n : ℕ} (hn : 16 ≤ n) :
    sharpCountingExponent n ≤
      2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
  have hlog : 2 < Real.log (n : ℝ) := by
    real_log [Real.exp_one_lt_three, show (9 : ℝ) < n by cast_linarith]
  have hlogshift : Real.log ((n : ℝ) + 16) ≤ 2 * Real.log (n : ℝ) := by
    real_log [show (n : ℝ) + 16 ≤ (n : ℝ) ^ 2 by cast_nlinarith]
  have hll : Real.log (Real.log ((n : ℝ) + 16)) ≤ 2 * Real.log (Real.log (n : ℝ)) :=
    (Real.log_le_log (log_add_sixteen_pos n) (by nlinarith : Real.log ((n : ℝ) + 16) ≤
      Real.log (n : ℝ) ^ 2)).trans_eq (by simp [Real.log_pow])
  have hll0 : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
  have hden : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  rw [sharpCountingExponent, mul_assoc (2 : ℝ), mul_left_comm (2 : ℝ)]
  gcongr
  linarith

/-- The arbitrary-density exponent is at most the Section 6.4 interpolation scale. -/
theorem sharpCountingExponent_le_interpolationScale (n : ℕ) :
    sharpCountingExponent n ≤ interpolationScale n := by
  unfold sharpCountingExponent interpolationScale
  gcongr
  exact le_self_pow₀ (one_lt_log_log_add_sixteen n).le two_ne_zero

/-- For any natural coefficient `A`, `2 ^ (A * sharpCountingExponent n)` is at most
`2 ^ (A * interpolationScale n)`. -/
theorem two_pow_mul_sharpCountingExponent_le_interpolationScale (A n : ℕ) :
    (2 : ℝ) ^ ((A : ℝ) * sharpCountingExponent n) ≤
      (2 : ℝ) ^ ((A : ℝ) * interpolationScale n) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left (sharpCountingExponent_le_interpolationScale n) (Nat.cast_nonneg A))

/-- For `n ≥ 16`, the exponent is at least `1`. The comparison `n + 16 ≤ 2 ^ n` holds from
`n ≥ 5`; this proof uses `n + 16 ≤ 2 * n`. -/
theorem one_le_sharpCountingExponent {n : ℕ} (hn : 16 ≤ n) : 1 ≤ sharpCountingExponent n := by
  have hmul : 2 * n ≤ 2 ^ n := (Nat.two_mul_lt_two_pow (by omega : 3 ≤ n)).le
  have hLn : Real.log ((n : ℝ) + 16) ≤ n := by
    real_log [show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9],
      show (n : ℝ) + 16 ≤ (2 : ℝ) ^ n by exact_mod_cast (by omega : n + 16 ≤ 2 ^ n)]
  have hsqrt : Real.sqrt (Real.log ((n : ℝ) + 16)) ≤ Real.log ((n : ℝ) + 16) :=
    (Real.sqrt_le_left (log_add_sixteen_pos n).le).mpr (by nlinarith [one_lt_log_add_sixteen n])
  rw [sharpCountingExponent, le_div_iff₀ (Real.sqrt_pos.mpr (log_add_sixteen_pos n))]
  nlinarith [one_lt_log_log_add_sixteen n]

/-! ### Comparing the Lemma D.2 size with the exponent -/

/-- **Lemma D.2's size is `O` of the arbitrary-density exponent.** For `n ≥ 16`,
`n ⌈log₂ ⌈log₂ n⌉⌉ / √⌊log₂ n⌋ ≤ 16 * sharpCountingExponent n`. -/
theorem div_mul_clog_le_sharpCountingExponent {n : ℕ} (hn : 16 ≤ n) :
    ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) ≤
      16 * sharpCountingExponent n := by
  unfold sharpCountingExponent
  set s := Nat.sqrt (Nat.log 2 n)
  set X : ℝ := Real.log ((n : ℝ) + 16)
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by nat_log)
  have hspos : (0 : ℝ) < s := by cast_linarith
  have hden : 0 < Real.sqrt X := Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  rw [mul_div_assoc', div_le_div_iff₀ hspos hden]
  rcases lt_or_ge n 16384 with hlt | hge
  · have : Nat.clog 2 n ≤ 14 := by nat_log
    have : Nat.clog 2 (Nat.clog 2 n) ≤ 4 := by nat_log
    have hsqrt : Real.sqrt X ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by
      have : X ≤ 15 * Real.log 2 := by real_log [show (n : ℝ) + 16 ≤ 2 ^ 15 by cast_linarith]
      nlinarith [Real.log_two_lt_d9])
    have h1 : (Nat.clog 2 (Nat.clog 2 n) : ℝ) * Real.sqrt X ≤ 16 := by cast_nlinarith
    have h2 : (16 : ℝ) ≤ 16 * Real.log X * s := by cast_nlinarith [one_lt_log_log_add_sixteen n]
    cast_nlinarith
  · obtain ⟨_, _, hXlam, hnu⟩ := ReplacementParams.log_add_sixteen_bounds hge
    have : Nat.clog 2 n ≤ 2 * Nat.log 2 n := by nat_log
    have hsqrt : Real.sqrt X ≤ 2 * (s : ℝ) :=
      (Real.sqrt_le_left (by positivity)).mpr (by cast_nlinarith [Nat.lt_succ_sqrt' (Nat.log 2 n)])
    have hLpos : 0 < Real.log X := log_log_add_sixteen_pos n
    rw [Nat.cast_mul, mul_assoc (n : ℝ)]
    have : (n : ℝ) * ((Nat.clog 2 (Nat.clog 2 n) : ℝ) * Real.sqrt X) ≤
        (n : ℝ) * ((4 * Real.log X) * (2 * s)) := by gcongr
    nlinarith [mul_nonneg hLpos.le hspos.le]

/-- A fixed power of `⌈log₂ (n + 2)⌉` is `O(sharpCountingExponent n + 1)`. -/
theorem exists_clogPow_le_sharpCountingExponent (D : ℕ) :
    ∃ C : ℕ, ∀ n, (Nat.clog 2 (n + 2) : ℝ) ^ D ≤
      (C : ℝ) * (sharpCountingExponent n + 1) := by
  let M := max 5 (4 * (D + 1) ^ 2)
  let Cnat := (M + 3) ^ D
  refine ⟨max 64 Cnat, fun n => ?_⟩
  have hnonneg := sharpCountingExponent_nonneg n
  by_cases hbig : 2 ^ M ≤ n
  · have h16 : 16 ≤ n :=
      (by decide : 16 ≤ 2 ^ 5).trans ((Nat.pow_le_pow_right two_pos (le_max_left _ _)).trans hbig)
    set lam := Nat.clog 2 n
    have hlam : M ≤ lam := by nat_log
    have hpred : 2 ^ (lam - 1) < n := by nat_log
    have hclog : Nat.clog 2 (n + 2) ≤ lam + 1 := by nat_log
    have hmul : Nat.clog 2 (n + 2) ^ D * Nat.sqrt (Nat.log 2 n) ≤ 4 * (n * Nat.clog 2 lam) := by
      have h2 : 2 ^ (lam + 1) ≤ 4 * n := by
        rw [show lam + 1 = lam - 1 + 2 by omega, pow_add]
        linarith
      exact (((Nat.mul_le_mul (Nat.pow_le_pow_left hclog D)
          ((Nat.sqrt_le_self _).trans (by nat_log : Nat.log 2 n ≤ lam + 1))).trans_eq
          (pow_succ _ _).symm).trans ((Nat.pow_le_two_pow (by omega) (by omega)).trans h2)).trans
        (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right n (by nat_log)))
    have hspos : (0 : ℝ) < (Nat.log 2 n).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (by nat_log))
    have hsize := (div_le_iff₀ hspos).mp (div_mul_clog_le_sharpCountingExponent h16)
    have hstep : (Nat.clog 2 (n + 2) : ℝ) ^ D ≤ 64 * sharpCountingExponent n :=
      le_of_mul_le_mul_right (by cast_nlinarith) hspos
    cast_nlinarith [le_max_left 64 Cnat]
  · have hle : (Nat.clog 2 (n + 2) : ℝ) ^ D ≤ (max 64 Cnat : ℕ) := by
      exact_mod_cast (Nat.pow_le_pow_left (by nat_log : Nat.clog 2 (n + 2) ≤ M + 3) D).trans
        (le_max_right 64 Cnat)
    nlinarith

end Cslib.Complexity.SubexponentialSAT
