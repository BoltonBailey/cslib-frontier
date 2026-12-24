/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ThreeSum.SubsetConv.ErrorBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit parameters and Corollary 2.4 exponent bounds for §2.2 subset-convolution 3SUM

Explicit computable parameter selection (`paramT`, `paramS`, `paramD`, `paramTrials`,
`paramRounds`) and asymptotic entropy-exponent analysis for [ChanItakuraMaYu2026], Corollary 2.4
(§2.2, p. 9; an algebraic and finite-`PMF` expected-work step toward Corollary 2.4 tracked in
#4667).

With `γ = 1/5` (`paramT P = ⌊log₂(P) / 10⌋`),
`δ = 33/1000` (`paramS P = min (2 * paramT P) ⌊367 * log₂(P) / 2000⌋`),
`paramD P U = max 2 (paramT P + ⌈⌈log₂(240 * P * max 1 (log₂(3 * U)))⌉ / 2⌉)`,
`paramTrials d t = 16 * 2^(2 * d) / (C(d, 2t) * C(2t, t)) + 1`, and
`paramRounds N M = Nat.clog 2 (N * M)` (where `P = |A| * |B| = n̂^2`, `N = |A| + |B|`, `M = |C|`),
this module proves:

1. **Finite-`PMF` error probability `≤ 1 / N`** (with zero false positives) for `amplified` on
   every instance with `1 ≤ |A| + |B|` and `Bdd U A`, `Bdd U B`, `Bdd U C`
   (`prob_error_amplified_param_le`).
2. **Expected-work exponent step toward Corollary 2.4** (`exists_corollary24_work_bound`): for any
   polynomial universe degree `κ`, there exist constants `P₀` and `K` depending only on `κ` such
   that for all `A, B, C` with `Bdd U A`, `Bdd U B`, `|A| * |B| ≥ P₀`, `U ≤ N^κ`, and `|C| ≤ N^κ`,
   the total expected bad-bucket pair work plus six-call `TrimmedYates.program` convolution
   instruction budget across all `R` rounds is at most
   `K * (n̂ ^ (1965 / 1000) + N * n̂ ^ (899 / 1000) + |C| * n̂ ^ (965 / 1000))`
   where `n̂ = √(|A| * |B|)`.
3. **Balanced 3SUM specialization** (`exists_corollary24_balanced_bound`): when
   `|A| = |B| = |C| = n`, `Bdd U A`, `Bdd U B`, and `U ≤ (2 * n)^κ`, the expected work bound is
   `O_κ(n ^ (1965 / 1000))` (strictly subquadratic with exponent saving `0.035 > 0`, without matrix
   multiplication).

Because the outer prime-sampling and bad-bucket loop is not yet compiled into a standalone
randomized Word-RAM `Program` (tracked in #4667), these theorems are presented as an explicit step
toward Corollary 2.4 rather than as a complete Word-RAM running-time theorem.

## Main definitions

* `Cslib.Algorithms.ThreeSum.SubsetConv.paramT`, `paramS`, `paramOffset`, `paramD`, `paramTrials`,
  `paramRounds`: explicit computable parameter functions for Corollary 2.4.
* `Cslib.Algorithms.ThreeSum.SubsetConv.expectedTotalWork`: `R` times `expectedRoundWork` (the
  per-round expected bad-bucket pair work and six-call `TrimmedYates.program` instruction budget).

## Main results

* `Cslib.Algorithms.ThreeSum.SubsetConv.prob_error_amplified_param_le`: finite-`PMF` simultaneous
  error probability `≤ 1 / N` for all `c ∈ C` with zero false positives (step toward Corollary 2.4).
* `Cslib.Algorithms.ThreeSum.SubsetConv.exists_paramD_window`, `lowCount_paramD_le`,
  `highCount_paramT_le`, `paramTrials_le_of_window`, `paramTrials_mul_queryRatio_le_of_window`,
  `prod_div_two_pow_paramD_le`, `paramRounds_le_of_window`: reusable §2.2 parameter-window and
  entropy-envelope bounds for the `#4667` Word-RAM outer-loop follow-up.
* `Cslib.Algorithms.ThreeSum.SubsetConv.exists_corollary24_work_bound`: explicit expected-work
  exponent step toward Corollary 2.4 (`O_κ(n̂^1.965 + N * n̂^0.899 + |C| * n̂^0.965)`).
* `Cslib.Algorithms.ThreeSum.SubsetConv.exists_corollary24_balanced_bound`: balanced
  `O_κ(n^1.965)` specialization for `|A| = |B| = |C| = n`.

## References

* [T. M. Chan, R. Itakura, Z. Ma, Y. Yu, *3SUM Made Simpler (Without Matrix Multiplication),
  k-SUM Hypothesis Refuted for Odd k, and Real 3SUM/APSP Derandomized*][ChanItakuraMaYu2026],
  §2.2, Corollary 2.4, p. 9.
-/

public section

namespace Cslib.Algorithms.ThreeSum.SubsetConv

open Finset Real Cslib.Algorithms.ThreeSum Cslib.Algorithms.WordRAM.TrimmedYates

/-! ### Explicit computable parameters for Corollary 2.4 -/

/-- Hamming-weight parameter `t = ⌊log₂(P) / 10⌋ ≈ 0.2 * log₂ n̂` for `P = |A| * |B|`. -/
@[expose] def paramT (P : ℕ) : ℕ :=
  Nat.log 2 P / 10

/-- Trimming threshold `s = min (2 * paramT P) ⌊367 * log₂(P) / 2000⌋ ≈ 0.367 * log₂ n̂` for
`P = |A| * |B|`, capped at `2 * paramT P` so `s ≤ 2 * t` holds unconditionally for all `P`. -/
@[expose] def paramS (P : ℕ) : ℕ :=
  min (2 * paramT P) (367 * Nat.log 2 P / 2000)

/-- Auxiliary prime-window offset `e = ⌈⌈log₂(240 * P * max 1 (log₂(3 * U)))⌉ / 2⌉`. -/
@[expose] def paramOffset (P U : ℕ) : ℕ :=
  (Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) + 1) / 2

/-- Universe bit-length `d = max 2 (paramT P + paramOffset P U)`. -/
@[expose] def paramD (P U : ℕ) : ℕ :=
  max 2 (paramT P + paramOffset P U)

/-- Inner trial count `μ = ⌊16 * 2^(2 * d) / (C(d, 2t) * C(2t, t))⌋ + 1`. -/
@[expose] def paramTrials (d t : ℕ) : ℕ :=
  16 * 2 ^ (2 * d) / (d.choose (2 * t) * (2 * t).choose t) + 1

/-- Outer round count `R = ⌈log₂(N * M)⌉` for error probability `≤ 1 / N` across `M = |C|`
queries. -/
@[expose] def paramRounds (N M : ℕ) : ℕ :=
  Nat.clog 2 (N * M)

theorem two_le_paramD (P U : ℕ) : 2 ≤ paramD P U :=
  le_max_left 2 _

theorem paramS_le_two_mul_paramT (P : ℕ) : paramS P ≤ 2 * paramT P :=
  Nat.min_le_left _ _

private theorem three_fifths_log_le_paramD (P U : ℕ) : 3 * Nat.log 2 P / 5 ≤ paramD P U := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  have hL : 2 ^ Nat.log 2 P ≤ P := Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 ^ Nat.log 2 P ≤ 240 * P * max 1 (Nat.log 2 (3 * U)) := by
    have hmax : 1 ≤ max 1 (Nat.log 2 (3 * U)) := le_max_left 1 _
    calc
      2 ^ Nat.log 2 P ≤ P := hL
      _ ≤ 240 * P := by omega
      _ ≤ 240 * P * max 1 (Nat.log 2 (3 * U)) := Nat.le_mul_of_pos_right _ hmax
  have hclog : Nat.log 2 P ≤ Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) :=
    (Nat.clog_pow 2 (Nat.log 2 P) Nat.one_lt_two).symm.trans_le (Nat.clog_mono_right 2 h1)
  have hle : 3 * Nat.log 2 P / 5 ≤ paramT P + paramOffset P U := by
    unfold paramT paramOffset
    omega
  exact hle.trans (le_max_right 2 _)

theorem two_mul_paramT_le_paramD (P U : ℕ) : 2 * paramT P ≤ paramD P U := by
  have h : 2 * paramT P ≤ 3 * Nat.log 2 P / 5 := by
    unfold paramT
    omega
  exact h.trans (three_fifths_log_le_paramD P U)

/-- `paramD P U` unconditionally satisfies the `K = 10` Markov good-prime condition for
`P = |A| * |B|`. -/
theorem paramD_markov_cond (P U : ℕ) :
    120 * (paramD P U + 1) * P * (2 * paramT P).choose (paramT P) * Nat.log 2 (3 * U) ≤
      paramD P U * 2 ^ (2 * paramD P U) := by
  set t := paramT P
  set e := paramOffset P U
  set d := paramD P U
  have hd2 : 2 ≤ d := two_le_paramD P U
  have hte : t + e ≤ d := le_max_right 2 _
  have h2e_ge : Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) ≤ 2 * e := by
    unfold e paramOffset
    omega
  have hpow_e : 240 * P * Nat.log 2 (3 * U) ≤ 2 ^ (2 * e) := by
    calc
      240 * P * Nat.log 2 (3 * U)
          ≤ 240 * P * max 1 (Nat.log 2 (3 * U)) := Nat.mul_le_mul_left _ (le_max_right 1 _)
      _ ≤ 2 ^ Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) := Nat.le_pow_clog Nat.one_lt_two _
      _ ≤ 2 ^ (2 * e) := Nat.pow_le_pow_right Nat.two_pos h2e_ge
  have hch : (2 * t).choose t ≤ 2 ^ (2 * t) := Nat.choose_le_two_pow (2 * t) t
  have hd1 : d + 1 ≤ 2 * d := by omega
  calc
    120 * (d + 1) * P * (2 * t).choose t * Nat.log 2 (3 * U)
        ≤ 120 * (2 * d) * P * 2 ^ (2 * t) * Nat.log 2 (3 * U) := by
          gcongr
    _ = d * (2 ^ (2 * t) * (240 * P * Nat.log 2 (3 * U))) := by ring
    _ ≤ d * (2 ^ (2 * t) * 2 ^ (2 * e)) := by gcongr
    _ = d * 2 ^ (2 * (t + e)) := by
          rw [← pow_add]
          ring_nf
    _ ≤ d * 2 ^ (2 * d) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- `paramTrials d t` guarantees `exp (-μ * singleTrialProb d t) ≤ 1 / 10` whenever `2 * t ≤ d`. -/
theorem paramTrials_exp_le {d t : ℕ} (h2t : 2 * t ≤ d) :
    Real.exp (-(paramTrials d t : ℝ) * singleTrialProb d t) ≤ 1 / 10 := by
  have hpos_ch : 0 < d.choose (2 * t) * (2 * t).choose t :=
    Nat.mul_pos (Nat.choose_pos h2t) (Nat.choose_pos (by omega))
  have hdiv : 16 * 2 ^ (2 * d) < paramTrials d t * (d.choose (2 * t) * (2 * t).choose t) := by
    unfold paramTrials
    conv_rhs => rw [Nat.add_one_mul]
    exact Nat.lt_div_mul_add hpos_ch
  have h3 : (3 : ℝ) ≤ (paramTrials d t : ℝ) * singleTrialProb d t := by
    rw [singleTrialProb_eq]
    have hpow : ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ (2 * d) : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ, two_mul, pow_add]
      ring
    rw [hpow]
    have hdivR : (16 : ℝ) * ((2 ^ (2 * d) : ℕ) : ℝ) ≤
        (paramTrials d t : ℝ) * ((d.choose (2 * t) * (2 * t).choose t : ℕ) : ℝ) := by
      exact_mod_cast hdiv.le
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hexp3 : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 : (25 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (25 / 10 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h1 3
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow ⊢
    linarith
  calc
    Real.exp (-(paramTrials d t : ℝ) * singleTrialProb d t)
        ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
    _ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp3
    _ = 1 / 10 := by norm_num

/-- **Finite-`PMF` error-probability step toward [ChanItakuraMaYu2026], Corollary 2.4** (§2.2,
p. 9; tracked in #4667): with `t = paramT P`, `d = paramD P U`, `μ = paramTrials d t`, and
`R = paramRounds N |C|`, the finite `PMF` experiment `amplified` has zero false positives and
simultaneous error probability at most `1 / N` across all queries `c ∈ C` (for `1 ≤ N = |A| + |B|`,
giving non-trivial error `1 / N ≤ 1 / 2 < 1` whenever `N ≥ 2`; not yet compiled into a standalone
randomized Word-RAM program). -/
theorem prob_error_amplified_param_le {U : ℕ} {A B C : Finset ℤ}
    (hN : 1 ≤ #A + #B)
    (hA : Bdd U A) (hB : Bdd U B) (hC : Bdd U C) :
    let P := #A * #B
    let N := #A + #B
    let t := paramT P
    let d := paramD P U
    let μ := paramTrials d t
    let R := paramRounds N #C
    ((amplified d t μ A B C R).toOuterMeasure
        {S | S ≠ C.filter fun c => ∃ a ∈ A, ∃ b ∈ B, a + b = c}).toReal ≤
      1 / (N : ℝ) := by
  intro P N t d μ R
  have herr := prob_error_amplified_le (R := R) hA hB hC
    (paramD_markov_cond P U) (paramTrials_exp_le (two_mul_paramT_le_paramD P U))
  have h5 : (2 : ℝ) ^ R ≤ (5 : ℝ) ^ R := pow_le_pow_left₀ (by norm_num) (by norm_num) R
  have hclog : (N : ℝ) * (#C : ℝ) ≤ (2 : ℝ) ^ R := by
    exact_mod_cast Nat.le_pow_clog Nat.one_lt_two (N * #C)
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ R := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine herr.trans ?_
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h5pos, one_div]
  have hmul : (N : ℝ) * (#C : ℝ) ≤ (5 : ℝ) ^ R := hclog.trans h5
  rw [← mul_le_mul_iff_right₀ hNpos]
  calc
    (N : ℝ) * (#C : ℝ) ≤ (5 : ℝ) ^ R := hmul
    _ = (N : ℝ) * ((N : ℝ)⁻¹ * (5 : ℝ) ^ R) := by field_simp [hNpos.ne']

/-! ### Certified numerical binary-entropy bounds -/

private theorem le_log_of_expTaylorUpper {N m : ℕ} (hN : 0 < N) {x y : ℚ}
    (h0 : 0 ≤ y) (h1 : y ≤ 1) (hx : Real.expTaylorUpper N m y ≤ x) :
    ((m * y : ℚ) : ℝ) ≤ Real.log x := by
  have he : Real.exp ((m : ℝ) * (y : ℝ)) ≤ (x : ℝ) :=
    (Real.exp_le_expTaylorUpper hN m h0 h1).trans (by exact_mod_cast hx)
  have hxpos : (0 : ℝ) < (x : ℝ) := (Real.exp_pos _).trans_le he
  rw [← Real.exp_le_exp, Real.exp_log hxpos]
  simpa [Rat.cast_mul, Rat.cast_natCast] using he

private theorem rat_le_exp_of_expLower_pow {N m : ℕ} {x y : ℚ}
    (hy : 0 ≤ y) (hx : x ≤ Real.expLower N y ^ m) :
    (x : ℝ) ≤ Real.exp ((m * y : ℚ) : ℝ) := by
  have he := (by exact_mod_cast hx : (x : ℝ) ≤ ((Real.expLower N y ^ m : ℚ) : ℝ)).trans
    (Real.expLower_pow_le_exp N m hy)
  simpa [Rat.cast_mul, Rat.cast_natCast] using he

private theorem log_le_of_expLower_pow {N m : ℕ} {x y : ℚ}
    (hy : 0 ≤ y) (hxpos : 0 < x) (hx : x ≤ Real.expLower N y ^ m) :
    Real.log x ≤ ((m * y : ℚ) : ℝ) := by
  rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast hxpos)]
  exact rat_le_exp_of_expLower_pow hy hx

private theorem binEntropy_eq_mul_log_inv (p : ℝ) :
    Real.binEntropy p = p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.log_inv,
    Real.log_inv]
  ring

private theorem binEntropy_ge_of_expTaylorUpper {N₁ m₁ N₂ m₂ : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) {p y₁ y₂ : ℚ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1) (hy₂0 : 0 ≤ y₂) (hy₂1 : y₂ ≤ 1)
    (hx₁ : Real.expTaylorUpper N₁ m₁ y₁ ≤ p⁻¹) (hx₂ : Real.expTaylorUpper N₂ m₂ y₂ ≤ (1 - p)⁻¹) :
    ((p * (m₁ * y₁) + (1 - p) * (m₂ * y₂) : ℚ) : ℝ) ≤ Real.binEntropy (p : ℝ) := by
  have hl₁ := le_log_of_expTaylorUpper hN₁ hy₁0 hy₁1 hx₁
  have hl₂ := le_log_of_expTaylorUpper hN₂ hy₂0 hy₂1 hx₂
  rw [binEntropy_eq_mul_log_inv]
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0.le
  have h1pR : (0 : ℝ) ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) < 1 := by exact_mod_cast hp1
    linarith
  push_cast at hl₁ hl₂ ⊢
  nlinarith

private theorem binEntropy_le_of_expLower_pow {N₁ m₁ N₂ m₂ : ℕ} {p y₁ y₂ : ℚ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hx₁ : p⁻¹ ≤ Real.expLower N₁ y₁ ^ m₁) (hx₂ : (1 - p)⁻¹ ≤ Real.expLower N₂ y₂ ^ m₂) :
    Real.binEntropy (p : ℝ) ≤ ((p * (m₁ * y₁) + (1 - p) * (m₂ * y₂) : ℚ) : ℝ) := by
  have hu₁ := log_le_of_expLower_pow hy₁ (inv_pos.mpr hp0) hx₁
  have hu₂ := log_le_of_expLower_pow hy₂ (inv_pos.mpr (sub_pos.mpr hp1)) hx₂
  rw [binEntropy_eq_mul_log_inv]
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0.le
  have h1pR : (0 : ℝ) ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) < 1 := by exact_mod_cast hp1
    linarith
  push_cast at hu₁ hu₂ ⊢
  nlinarith

private theorem binEntropy_le_mul_log_two {N₁ m₁ N₂ m₂ : ℕ} {p y₁ y₂ c : ℚ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hx₁ : p⁻¹ ≤ Real.expLower N₁ y₁ ^ m₁) (hx₂ : (1 - p)⁻¹ ≤ Real.expLower N₂ y₂ ^ m₂)
    (hc : p * (m₁ * y₁) + (1 - p) * (m₂ * y₂) ≤ c * (6931471803 / 10000000000)) :
    Real.binEntropy (p : ℝ) ≤ (c : ℝ) * Real.log 2 := by
  have h := binEntropy_le_of_expLower_pow hp0 hp1 hy₁ hy₂ hx₁ hx₂
  have hcR : ((p * (m₁ * y₁) + (1 - p) * (m₂ * y₂) : ℚ) : ℝ) ≤
      (c : ℝ) * (6931471803 / 10000000000 : ℝ) := by
    simpa [Rat.cast_mul, Rat.cast_div] using (Rat.cast_le (K := ℝ)).mpr hc
  have hlog : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by
    have hsum : (0 : ℚ) ≤ p * (m₁ * y₁) + (1 - p) * (m₂ * y₂) := by
      have : (0 : ℚ) ≤ 1 - p := sub_nonneg.mpr hp1.le
      positivity
    have : (0 : ℚ) ≤ c := by linarith
    exact_mod_cast this
  nlinarith

private theorem binEntropy_3331_ge :
    (91805 / 100000 : ℝ) * Real.log 2 ≤ Real.binEntropy (3331 / 10000) := by
  have h := binEntropy_ge_of_expTaylorUpper (N₁ := 8) (m₁ := 2) (N₂ := 8) (m₂ := 1)
    (by decide) (by decide) (p := 3331 / 10000) (y₁ := 109931 / 200000) (y₂ := 40511 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Real.expTaylorUpper, Real.expLower, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Real.expTaylorUpper, Real.expLower, Finset.sum_range_succ, Nat.factorial])
  norm_num at h
  linarith [Real.log_two_lt_d9]

private theorem binEntropy_828_le :
    Real.binEntropy (828 / 10000) ≤ (4120 / 10000 : ℝ) * Real.log 2 := by
  simpa using binEntropy_le_mul_log_two (N₁ := 10) (m₁ := 4) (N₂ := 6) (m₂ := 1)
    (p := 828 / 10000) (y₁ := 24914 / 40000) (y₂ := 8644 / 100000) (c := 4120 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Real.expLower, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Real.expLower, Finset.sum_range_succ, Nat.factorial]) (by norm_num)

private theorem two_rpow_eq_exp_mul_log_two (x : ℝ) :
    (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

private theorem two_rpow_mul_two_rpow (a b x : ℝ) :
    (2 : ℝ) ^ (a * x) * (2 : ℝ) ^ (b * x) = (2 : ℝ) ^ ((a + b) * x) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private theorem one_le_of_log_two_pos {P : ℕ} (hL : 1 ≤ Nat.log 2 P) : 1 ≤ P := by
  by_contra h0
  have hP0 : P = 0 := by omega
  subst hP0
  simp at hL

private theorem one_le_mul_pow_two_rpow {κ L m : ℕ} {c : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ c) :
    (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ m * (2 : ℝ) ^ (c * (L : ℝ)) := by
  have hκ1 : (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ κ + 2)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hL)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * (L : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  calc
    (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ m * (2 : ℝ) ^ (c * (L : ℝ)) := by gcongr

private theorem paramT_bounds (P : ℕ) :
    (Nat.log 2 P : ℝ) / 10 - 1 ≤ (paramT P : ℝ) ∧ (paramT P : ℝ) ≤ (Nat.log 2 P : ℝ) / 10 := by
  set L := Nat.log 2 P
  constructor
  · have hnat : L < (paramT P + 1) * 10 := by
      rw [Nat.add_one_mul]
      exact Nat.lt_div_mul_add (by decide)
    have hreal : (L : ℝ) < ((paramT P : ℝ) + 1) * 10 := by exact_mod_cast hnat
    linarith
  · have hnat : paramT P * 10 ≤ L := Nat.div_mul_le_self L 10
    have hreal : (paramT P : ℝ) * 10 ≤ (L : ℝ) := by exact_mod_cast hnat
    linarith

private theorem two_rpow_tenth_le_two_mul_pow_paramT (P : ℕ) :
    (2 : ℝ) ^ ((1 / 10 : ℝ) * (Nat.log 2 P : ℝ)) ≤ 2 * ((2 ^ paramT P : ℕ) : ℝ) := by
  have hL_le : Nat.log 2 P ≤ 10 * paramT P + 9 := by
    unfold paramT
    omega
  have hL_leR : (Nat.log 2 P : ℝ) ≤ 10 * (paramT P : ℝ) + 9 := by exact_mod_cast hL_le
  have h1 : (2 : ℝ) ^ ((1 / 10 : ℝ) * (Nat.log 2 P : ℝ)) ≤ (2 : ℝ) ^ ((paramT P : ℝ) + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one] at h1
  simpa [mul_comm] using h1

private theorem paramD_eq_add {P U : ℕ} (hP : 1 ≤ P) :
    paramD P U = paramT P + paramOffset P U := by
  have hmax : 1 ≤ max 1 (Nat.log 2 (3 * U)) := le_max_left 1 _
  have hclog : 4 ≤ Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) :=
    (Nat.clog_pow 2 4 Nat.one_lt_two).symm.trans_le
      (Nat.clog_mono_right 2 (by nlinarith : 2 ^ 4 ≤ 240 * P * max 1 (Nat.log 2 (3 * U))))
  refine max_eq_right ?_
  unfold paramOffset
  omega

/-! ### Elementary combinatorial and polynomial-vs-exponential helpers -/

/-- Any `x^m` is absorbed into `C * 2^(c * x)` for every `c > 0` and `x ≥ 0`. -/
private theorem pow_le_const_mul_two_rpow {m : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → x ^ m ≤ K * (2 : ℝ) ^ (c * x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : 0 < c * Real.log 2 := mul_pos hc hlog2
  refine ⟨(m.factorial : ℝ) / (c * Real.log 2) ^ m, by positivity, fun x hx => ?_⟩
  have hexp : (c * Real.log 2 * x) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * Real.log 2 * x) :=
    Real.pow_div_factorial_le_exp _ (by positivity) m
  have hrpow : Real.exp (c * Real.log 2 * x) = (2 : ℝ) ^ (c * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  rw [hrpow, mul_pow, div_le_iff₀ (by positivity)] at hexp
  have hpow_pos : 0 < (c * Real.log 2) ^ m := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
  nlinarith

/-- For every `κ`, `paramD P U` lies in `[0.5999 L, 0.6001 L]` and `log₂(3U) ≤ (κ + 2) L` once
`L = log₂ P` is sufficiently large. -/
theorem exists_paramD_window (κ : ℕ) :
    ∃ L₀ : ℕ, 40000 ≤ L₀ ∧ κ + 2 ≤ L₀ ∧
      ∀ {P U N : ℕ}, N ≤ P + 1 → U ≤ N ^ κ → L₀ ≤ Nat.log 2 P →
        let L := Nat.log 2 P
        ((5999 / 10000 : ℝ) * L ≤ (paramD P U : ℝ) ∧
          (paramD P U : ℝ) ≤ (6001 / 10000 : ℝ) * L) ∧
        (Nat.log 2 (3 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) := by
  obtain ⟨K₂, hK₂pos, hK₂⟩ := pow_le_const_mul_two_rpow (m := 1) (c := 1 / 20000) (by norm_num)
  let B := Nat.ceil (480 * ((κ + 2 : ℕ) : ℝ) * K₂) + 1
  let L₀ := max 40000 (max (κ + 2) (20000 * (Nat.clog 2 B + 10)))
  refine ⟨L₀, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    fun {P U N} hNP hUN hL₀ => ?_⟩
  set L := Nat.log 2 P
  have hL40 : 40000 ≤ L := (le_max_left _ _).trans hL₀
  have hLκ : κ + 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL₀
  have hLbig : 20000 * (Nat.clog 2 B + 10) ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL₀
  have hP : 1 ≤ P := one_le_of_log_two_pos (by omega)
  have hP_lt : P < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two P
  have h3U : 3 * U ≤ 2 ^ (κ * (L + 1) + 2) := by
    calc
      3 * U ≤ 4 * (2 ^ (L + 1)) ^ κ :=
        Nat.mul_le_mul (by decide) (hUN.trans (Nat.pow_le_pow_left (by omega) κ))
      _ = 2 ^ (κ * (L + 1) + 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
            ring_nf
  have hlogU_le : Nat.log 2 (3 * U) ≤ (κ + 2) * L :=
    ((Nat.log_mono_right h3U).trans_eq (Nat.log_pow Nat.one_lt_two _)).trans (by nlinarith)
  have hmaxU : max 1 (Nat.log 2 (3 * U)) ≤ (κ + 2) * L := max_le (by nlinarith) hlogU_le
  have h480_pow : 480 * (κ + 2) * L ≤ 2 ^ (L / 10000 - 2) := by
    have hK : (L : ℝ) ≤ K₂ * (2 : ℝ) ^ ((1 / 20000 : ℝ) * L) := by
      simpa [pow_one] using hK₂ (L : ℝ) (Nat.cast_nonneg L)
    have hB : 480 * ((κ + 2 : ℕ) : ℝ) * K₂ ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have hBpow : (B : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 B : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.le_pow_clog Nat.one_lt_two B
    have hexp : (Nat.clog 2 B : ℝ) + (1 / 20000 : ℝ) * L ≤ ((L / 10000 - 2 : ℕ) : ℝ) := by
      have hnat : 20000 * Nat.clog 2 B + L ≤ 20000 * (L / 10000 - 2) := by omega
      have hR : 20000 * (Nat.clog 2 B : ℝ) + (L : ℝ) ≤ 20000 * ((L / 10000 - 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hR : 480 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ≤ ((2 ^ (L / 10000 - 2) : ℕ) : ℝ) := by
      calc
        480 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ)
            ≤ (480 * ((κ + 2 : ℕ) : ℝ) * K₂) * (2 : ℝ) ^ ((1 / 20000 : ℝ) * L) := by
              nlinarith [hK]
        _ ≤ (2 : ℝ) ^ (Nat.clog 2 B : ℝ) * (2 : ℝ) ^ ((1 / 20000 : ℝ) * L) := by
              gcongr
              exact hB.trans hBpow
        _ = (2 : ℝ) ^ ((Nat.clog 2 B : ℝ) + (1 / 20000 : ℝ) * L) :=
              (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ ≤ (2 : ℝ) ^ (((L / 10000 - 2 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((2 ^ (L / 10000 - 2) : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              norm_cast
    exact_mod_cast hR
  have hclog_le : Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) ≤ L + (L / 10000 - 2) := by
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    calc
      240 * P * max 1 (Nat.log 2 (3 * U))
          ≤ 240 * 2 ^ (L + 1) * ((κ + 2) * L) := by gcongr
      _ = 2 ^ L * (480 * (κ + 2) * L) := by
            rw [pow_succ]
            ring
      _ ≤ 2 ^ L * 2 ^ (L / 10000 - 2) := Nat.mul_le_mul_left _ h480_pow
      _ = 2 ^ (L + (L / 10000 - 2)) := (pow_add 2 _ _).symm
  have hlo_nat : 5999 * L ≤ 10000 * paramD P U := by
    have h35 : 3 * L / 5 ≤ paramD P U := three_fifths_log_le_paramD P U
    omega
  have hhi_nat : 10000 * paramD P U ≤ 6001 * L := by
    unfold paramD paramT paramOffset
    omega
  refine ⟨⟨?_, ?_⟩, by exact_mod_cast hlogU_le⟩
  · have hreal : 5999 * (L : ℝ) ≤ 10000 * (paramD P U : ℝ) := by exact_mod_cast hlo_nat
    linarith
  · have hreal : 10000 * (paramD P U : ℝ) ≤ 6001 * (L : ℝ) := by exact_mod_cast hhi_nat
    linarith

/-- Lower bound `2^(0.550738 L) ≤ L * C(⌊3 L / 5⌋, 2t)` for `40000 ≤ L = log₂ P`. -/
private theorem choose_three_fifths_ge {P : ℕ} (hL40 : 40000 ≤ Nat.log 2 P) :
    (2 : ℝ) ^ ((550738 / 1000000 : ℝ) * (Nat.log 2 P : ℝ)) ≤
      (Nat.log 2 P : ℝ) * ((3 * Nat.log 2 P / 5).choose (2 * paramT P) : ℝ) := by
  set L := Nat.log 2 P
  set t := paramT P
  set d₀ := 3 * L / 5
  have hL40R : (40000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL40
  have h2t_d₀ : 2 * t ≤ d₀ := by
    unfold t paramT d₀
    omega
  have hd₀_lo : 5999 * (L : ℝ) ≤ 10000 * (d₀ : ℝ) := by
    exact_mod_cast (by omega : 5999 * L ≤ 10000 * d₀)
  have hd₀_hi : 5 * (d₀ : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast (by omega : 5 * d₀ ≤ 3 * L)
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by linarith
  obtain ⟨ht_lo, ht_hi⟩ := paramT_bounds P
  have hratio_lo : (3331 / 10000 : ℝ) ≤ ((2 * t : ℕ) : ℝ) / (d₀ : ℝ) := by
    rw [le_div_iff₀ hd₀_pos]
    push_cast
    nlinarith
  have hratio_hi : ((2 * t : ℕ) : ℝ) / (d₀ : ℝ) ≤ 2⁻¹ := by
    rw [div_le_iff₀ hd₀_pos]
    push_cast
    linarith
  have hmono : Real.binEntropy (3331 / 10000) ≤ Real.binEntropy (((2 * t : ℕ) : ℝ) / (d₀ : ℝ)) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨by positivity, hratio_hi⟩ hratio_lo
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_le : (550738 / 1000000 : ℝ) * (L : ℝ) * Real.log 2 ≤
      (d₀ : ℝ) * Real.binEntropy (((2 * t : ℕ) : ℝ) / (d₀ : ℝ)) := by
    have h1 := binEntropy_3331_ge.trans hmono
    calc
      (550738 / 1000000 : ℝ) * (L : ℝ) * Real.log 2
          ≤ (d₀ : ℝ) * ((91805 / 100000 : ℝ) * Real.log 2) := by nlinarith
      _ ≤ (d₀ : ℝ) * Real.binEntropy (((2 * t : ℕ) : ℝ) / (d₀ : ℝ)) := by gcongr
  have hd₀1_le : ((d₀ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : d₀ + 1 ≤ L)
  rw [two_rpow_eq_exp_mul_log_two]
  calc
    Real.exp ((550738 / 1000000 : ℝ) * (L : ℝ) * Real.log 2)
        ≤ Real.exp ((d₀ : ℝ) * Real.binEntropy (((2 * t : ℕ) : ℝ) / (d₀ : ℝ))) :=
          Real.exp_le_exp.mpr hexp_le
    _ ≤ ((d₀ + 1 : ℕ) : ℝ) * (d₀.choose (2 * t) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            Cslib.exp_mul_binEntropy_le_succ_mul_choose h2t_d₀
    _ ≤ (L : ℝ) * (d₀.choose (2 * t) : ℝ) := by gcongr

/-- Upper bound `lowCount d (paramS P) ≤ 2^(0.533129 L)` whenever `d ≤ 0.6001 * log₂ P`. -/
theorem lowCount_paramD_le {P d : ℕ}
    (hd_hi : (d : ℝ) ≤ (6001 / 10000 : ℝ) * (Nat.log 2 P : ℝ)) :
    (lowCount d (paramS P) : ℝ) ≤ (2 : ℝ) ^ ((533129 / 1000000 : ℝ) * (Nat.log 2 P : ℝ)) := by
  set L := Nat.log 2 P
  set s := paramS P
  set p : ℝ := 3059 / 10000
  have hp0 : 0 < p := by norm_num [p]
  have h1p : 0 < 1 - p := by norm_num [p]
  have hlow : (lowCount d s : ℝ) = ∑ k ∈ Finset.range (min s d + 1), (d.choose k : ℝ) := by
    rw [lowCount, Nat.cast_sum]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
    simp only [Finset.mem_range, not_lt] at hk hnot
    exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
  have hsum : (lowCount d s : ℝ) * ((p / (1 - p)) ^ s * (1 - p) ^ d) ≤ 1 := by
    rw [hlow, Finset.sum_mul]
    calc
      ∑ k ∈ Finset.range (min s d + 1), (d.choose k : ℝ) * ((p / (1 - p)) ^ s * (1 - p) ^ d)
          ≤ ∑ k ∈ Finset.range (min s d + 1), (d.choose k : ℝ) * (p ^ k * (1 - p) ^ (d - k)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' := Finset.mem_range.mp hk
            have hpow : (p / (1 - p)) ^ s ≤ (p / (1 - p)) ^ k :=
              pow_le_pow_of_le_one (by positivity) (by norm_num [p]) (by omega)
            have heq : (p / (1 - p)) ^ k * (1 - p) ^ d = p ^ k * (1 - p) ^ (d - k) := by
              rw [div_pow, div_mul_eq_mul_div, ← pow_sub_mul_pow (1 - p) (by omega : k ≤ d)]
              field_simp [h1p.ne']
            rw [← heq]
            gcongr
      _ ≤ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (p ^ k * (1 - p) ^ (d - k)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by
              positivity
      _ = 1 := by
            conv_rhs => rw [← one_pow d, show (1 : ℝ) = p + (1 - p) by ring, add_pow]
            exact Finset.sum_congr rfl fun _ _ => by ring
  have hchern : (lowCount d s : ℝ) ≤ ((1 - p) / p) ^ s * (1 - p)⁻¹ ^ d := by
    rw [← inv_div, inv_pow, inv_pow, ← mul_inv]
    simpa only [one_mul] using (le_mul_inv_iff₀ (by positivity)).mpr hsum
  have hx1 : (1 - p) / p ≤ Real.exp (81940 / 100000 : ℝ) := by
    have h := rat_le_exp_of_expLower_pow (N := 8) (m := 2) (x := 6941 / 3059)
      (y := 81940 / 200000) (by norm_num)
      (by norm_num [Real.expLower, Finset.sum_range_succ, Nat.factorial])
    norm_num [p] at h ⊢
    exact h
  have hx2 : (1 - p)⁻¹ ≤ Real.exp (36515 / 100000 : ℝ) := by
    have h := rat_le_exp_of_expLower_pow (N := 8) (m := 1) (x := 10000 / 6941)
      (y := 36515 / 100000) (by norm_num)
      (by norm_num [Real.expLower, Finset.sum_range_succ, Nat.factorial])
    norm_num [p] at h ⊢
    exact h
  have hs_hi : (s : ℝ) * 2000 ≤ 367 * (L : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right 2000 (Nat.min_le_right _ _)).trans
      (Nat.div_mul_le_self (367 * L) 2000)
  have hlog2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [two_rpow_eq_exp_mul_log_two]
  calc
    (lowCount d s : ℝ) ≤ ((1 - p) / p) ^ s * (1 - p)⁻¹ ^ d := hchern
    _ ≤ (Real.exp (81940 / 100000 : ℝ)) ^ s * (Real.exp (36515 / 100000 : ℝ)) ^ d := by gcongr
    _ = Real.exp ((s : ℝ) * (81940 / 100000 : ℝ) + (d : ℝ) * (36515 / 100000 : ℝ)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    _ ≤ Real.exp ((533129 / 1000000 : ℝ) * (L : ℝ) * Real.log 2) :=
          Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) L])

/-- Upper bound `highCount (2 * paramT P) (paramS P) ≤ 2^(0.0824 L)` for `40000 ≤ log₂ P`. -/
theorem highCount_paramT_le {P : ℕ} (hL40 : 40000 ≤ Nat.log 2 P) :
    (highCount (2 * paramT P) (paramS P) : ℝ) ≤
      (2 : ℝ) ^ ((824 / 10000 : ℝ) * (Nat.log 2 P : ℝ)) := by
  set L := Nat.log 2 P
  set t := paramT P
  set s := paramS P
  have hs_2t : s ≤ 2 * t := paramS_le_two_mul_paramT P
  rw [← sum_range_sub_eq_highCount hs_2t, Nat.cast_sum]
  have hL40R : (40000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL40
  obtain ⟨ht_lo, ht_hi⟩ := paramT_bounds P
  have hs_lo : (367 / 2000 : ℝ) * (L : ℝ) - 1 ≤ (s : ℝ) := by
    have hs_eq : s = 367 * L / 2000 := min_eq_right (by
      unfold paramT
      omega)
    have hnat : 367 * L < (s + 1) * 2000 := by
      rw [hs_eq]
      omega
    have hreal : 367 * (L : ℝ) < ((s : ℝ) + 1) * 2000 := by exact_mod_cast hnat
    linarith
  have hsub_le : ((2 * t - s : ℕ) : ℝ) ≤ (828 / 10000 : ℝ) * ((2 * t : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs_2t]
    push_cast
    nlinarith
  have hent := Cslib.sum_choose_le_exp_mul_binEntropy (n := 2 * t) (r := 2 * t - s)
    (α := 828 / 10000) (by norm_num) (by norm_num) hsub_le
  have h0 : 0 ≤ Real.binEntropy (828 / 10000) :=
    Real.binEntropy_nonneg (by norm_num) (by norm_num)
  have h2t_le : ((2 * t : ℕ) : ℝ) ≤ (2 / 10 : ℝ) * (L : ℝ) := by
    push_cast
    linarith
  have hexp_le : ((2 * t : ℕ) : ℝ) * Real.binEntropy (828 / 10000) ≤
      (824 / 10000 : ℝ) * (L : ℝ) * Real.log 2 := by
    calc
      ((2 * t : ℕ) : ℝ) * Real.binEntropy (828 / 10000)
          ≤ (2 / 10 : ℝ) * (L : ℝ) * ((4120 / 10000 : ℝ) * Real.log 2) :=
            mul_le_mul h2t_le binEntropy_828_le h0 (by positivity)
      _ = (824 / 10000 : ℝ) * (L : ℝ) * Real.log 2 := by ring
  rw [two_rpow_eq_exp_mul_log_two]
  exact hent.trans (Real.exp_le_exp.mpr hexp_le)

/-- Bounds on `2^(2 * paramOffset P U)` relative to `P * max 1 (log₂(3U))`. -/
private theorem two_pow_two_mul_paramOffset_bounds {P U : ℕ} (hP : 1 ≤ P) :
    240 * (P : ℝ) * (max 1 (Nat.log 2 (3 * U)) : ℝ) ≤ ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) ∧
    ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) ≤ 960 * (P : ℝ) * (max 1 (Nat.log 2 (3 * U)) : ℝ) := by
  constructor
  · have h1 : Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) ≤ 2 * paramOffset P U := by
      unfold paramOffset
      omega
    exact_mod_cast (Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right Nat.two_pos h1)
  · have hpos : 2 ≤ 240 * P * max 1 (Nat.log 2 (3 * U)) := by
      have : 1 ≤ max 1 (Nat.log 2 (3 * U)) := le_max_left 1 _
      nlinarith
    have hlt := Nat.pow_pred_clog_lt_self 2
      (by omega : 1 < 240 * P * max 1 (Nat.log 2 (3 * U)))
    have h2e_le : 2 * paramOffset P U ≤
        Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) - 1 + 2 := by
      unfold paramOffset
      omega
    have hnat : 2 ^ (2 * paramOffset P U) ≤ 960 * P * max 1 (Nat.log 2 (3 * U)) := by
      calc
        2 ^ (2 * paramOffset P U)
            ≤ 2 ^ (Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) - 1 + 2) :=
              Nat.pow_le_pow_right Nat.two_pos h2e_le
        _ = 4 * 2 ^ (Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) - 1) := by
              rw [pow_add]
              norm_num
              ring
        _ ≤ 4 * (240 * P * max 1 (Nat.log 2 (3 * U))) := Nat.mul_le_mul_left 4 hlt.le
        _ = 960 * P * max 1 (Nat.log 2 (3 * U)) := by ring
    exact_mod_cast hnat

/-- Shared upper bound `2^(2 * paramOffset P U) ≤ 1920 * (κ + 2) * L * 2^L` and the exact
rational relaxation of `paramTrials d t` for `1 ≤ log₂ P`. -/
private theorem paramOffset_two_pow_and_trials_div {P U κ : ℕ}
    (hL : 1 ≤ Nat.log 2 P)
    (hlogU : (Nat.log 2 (3 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (Nat.log 2 P : ℝ)) :
    let L := Nat.log 2 P
    let t := paramT P
    let d := paramD P U
    ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) ≤
      1920 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ (L : ℝ) ∧
    (paramTrials d t : ℝ) ≤
      16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) + 1 := by
  intro L t d
  have hP : 1 ≤ P := one_le_of_log_two_pos hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hκ1 : (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ κ + 2)
  have h2t_d : 2 * t ≤ d := two_mul_paramT_le_paramD P U
  constructor
  · have hP_le : (P : ℝ) ≤ 2 * (2 : ℝ) ^ (L : ℝ) := by
      rw [Real.rpow_natCast]
      have hlt := (Nat.lt_pow_succ_log_self Nat.one_lt_two P).le
      rw [pow_succ'] at hlt
      exact_mod_cast hlt
    have hL_U_le : (max 1 (Nat.log 2 (3 * U)) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) :=
      max_le (by nlinarith) hlogU
    obtain ⟨_, h2e_hi⟩ := two_pow_two_mul_paramOffset_bounds (U := U) hP
    calc
      ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ)
          ≤ 960 * (P : ℝ) * (max 1 (Nat.log 2 (3 * U)) : ℝ) := h2e_hi
      _ ≤ 960 * (2 * (2 : ℝ) ^ (L : ℝ)) * (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) := by gcongr
      _ = 1920 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ (L : ℝ) := by ring
  · have hch_pos : (0 : ℝ) < (d.choose (2 * t) : ℝ) := by exact_mod_cast Nat.choose_pos h2t_d
    have hcb_pos : (0 : ℝ) < ((2 * t).choose t : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ 2 * t)
    unfold paramTrials
    rw [Nat.cast_add, Nat.cast_one]
    have hR : ((16 * 2 ^ (2 * d) / (d.choose (2 * t) * (2 * t).choose t) : ℕ) : ℝ) *
        ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) ≤ 16 * ((2 ^ (2 * d) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (16 * 2 ^ (2 * d)) (d.choose (2 * t) * (2 * t).choose t)
    have hle := (le_div_iff₀ (mul_pos hch_pos hcb_pos)).mpr hR
    linarith

private theorem two_pow_two_mul_paramT_le {P : ℕ} (hL : 1 ≤ Nat.log 2 P) :
    ((2 ^ (2 * paramT P) : ℕ) : ℝ) ≤
      (Nat.log 2 P : ℝ) * ((2 * paramT P).choose (paramT P) : ℝ) := by
  have h4 : ((2 ^ (2 * paramT P) : ℕ) : ℝ) ≤
      ((2 * paramT P + 1 : ℕ) : ℝ) * ((2 * paramT P).choose (paramT P) : ℝ) := by
    have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (paramT P)
    rw [Nat.centralBinom_eq_two_mul_choose,
      show (4 : ℕ) ^ paramT P = 2 ^ (2 * paramT P) by
        rw [pow_mul]
        norm_num] at h
    exact_mod_cast h
  have h2t1 : ((2 * paramT P + 1 : ℕ) : ℝ) ≤ (Nat.log 2 P : ℝ) := by
    have hnat : 2 * paramT P + 1 ≤ Nat.log 2 P := by
      unfold paramT
      omega
    exact_mod_cast hnat
  exact h4.trans (mul_le_mul_of_nonneg_right h2t1 (Nat.cast_nonneg _))

/-- Upper bound on the inner trial count `paramTrials (paramD P U) (paramT P)` for
`40000 ≤ log₂ P` and `log₂(3U) ≤ (κ + 2) * log₂ P`:
`μ ≤ 30721 * (κ + 2) * L^3 * 2^(0.449262 * L)`. -/
theorem paramTrials_le_of_window {P U κ : ℕ} (hL40 : 40000 ≤ Nat.log 2 P)
    (hlogU : (Nat.log 2 (3 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (Nat.log 2 P : ℝ)) :
    let L := Nat.log 2 P
    (paramTrials (paramD P U) (paramT P) : ℝ) ≤
      30721 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
        (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by
  intro L
  set t := paramT P
  set d := paramD P U
  have h2t_d : 2 * t ≤ d := two_mul_paramT_le_paramD P U
  have hd_eq : d = t + paramOffset P U := paramD_eq_add (one_le_of_log_two_pos (by omega))
  obtain ⟨hP_2e, hdiv⟩ := paramOffset_two_pow_and_trials_div (by omega : 1 ≤ L) hlogU
  have h4t := two_pow_two_mul_paramT_le (by omega : 1 ≤ L)
  have hchoose_lb : (2 : ℝ) ^ ((550738 / 1000000 : ℝ) * (L : ℝ)) ≤
      (L : ℝ) * (d.choose (2 * t) : ℝ) :=
    (choose_three_fifths_ge hL40).trans
      (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.choose_le_choose (2 * t) (three_fifths_log_le_paramD P U))
        (Nat.cast_nonneg L))
  have h2d2 : ((2 ^ (2 * d) : ℕ) : ℝ) =
      ((2 ^ (2 * t) : ℕ) : ℝ) * ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) := by
    rw [hd_eq, mul_add, pow_add]
    push_cast
    rfl
  have h2L_split : (2 : ℝ) ^ (L : ℝ) ≤
      (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) * ((L : ℝ) * (d.choose (2 * t) : ℝ)) := by
    have hsp : (2 : ℝ) ^ (L : ℝ) =
        (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) *
          (2 : ℝ) ^ ((550738 / 1000000 : ℝ) * (L : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [hsp]
    gcongr
  have hfrac :
      16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) ≤
        30720 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
          (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by
    have hdenom : (0 : ℝ) < (d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos h2t_d) (Nat.choose_pos (by omega : t ≤ 2 * t))
    rw [div_le_iff₀ hdenom, h2d2]
    calc
      16 * (((2 ^ (2 * t) : ℕ) : ℝ) * ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ))
          ≤ 16 * (((L : ℝ) * ((2 * t).choose t : ℝ)) *
              (1920 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ (L : ℝ))) := by gcongr
      _ ≤ 16 * (((L : ℝ) * ((2 * t).choose t : ℝ)) *
              (1920 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) *
                ((2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) *
                  ((L : ℝ) * (d.choose (2 * t) : ℝ))))) := by gcongr
      _ = 30720 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
            (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) *
            ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) := by ring
  have hone := one_le_mul_pow_two_rpow (κ := κ) (m := 3) (c := 449262 / 1000000)
    (by omega : 1 ≤ L) (by norm_num)
  linarith

/-- Upper bound on the query-side coefficient `paramTrials d t * C(d, 2t) / 2^d` for
`1 ≤ log₂ P` and `log₂(3U) ≤ (κ + 2) * log₂ P`:
`μ * C(d, 2t) / 2^d ≤ 1985 * (κ + 2) * L^2 * 2^(0.4 * L)`. -/
theorem paramTrials_mul_queryRatio_le_of_window {P U κ : ℕ}
    (hL : 1 ≤ Nat.log 2 P)
    (hlogU : (Nat.log 2 (3 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (Nat.log 2 P : ℝ)) :
    let L := Nat.log 2 P
    let t := paramT P
    let d := paramD P U
    (paramTrials d t : ℝ) * ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ≤
      1985 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) := by
  intro L t d
  have h2t_d : 2 * t ≤ d := two_mul_paramT_le_paramD P U
  have hd_eq : d = t + paramOffset P U := paramD_eq_add (one_le_of_log_two_pos hL)
  obtain ⟨hP_2e, hdiv⟩ := paramOffset_two_pow_and_trials_div hL hlogU
  have h4t := two_pow_two_mul_paramT_le hL
  have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  have h2t_lb := two_rpow_tenth_le_two_mul_pow_paramT P
  have h2e_ub : ((2 ^ paramOffset P U : ℕ) : ℝ) ≤
      44 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsqL : ((2 ^ paramOffset P U : ℕ) : ℝ) ^ 2 = ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) := by
      rw [two_mul, pow_add]
      push_cast
      ring
    have hsq2 : ((2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) ^ 2 = (2 : ℝ) ^ (L : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have hkl : (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < κ + 2) (by omega : 0 < L)
    have hsq_kl : ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
      nlinarith
    rw [hsqL, mul_pow, mul_pow, mul_pow, hsq2]
    calc
      ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ)
          ≤ 1920 * (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (2 : ℝ) ^ (L : ℝ) := by linarith [hP_2e]
      _ ≤ 44 ^ 2 * (((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2) * (2 : ℝ) ^ (L : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul (by norm_num) hsq_kl (by positivity) (by norm_num)) (by positivity)
      _ = 44 ^ 2 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2 * (2 : ℝ) ^ (L : ℝ) := by ring
  have hterm1 :
      (16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ))) *
        ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ≤
        1408 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) := by
    have hch_pos : (0 : ℝ) < (d.choose (2 * t) : ℝ) := by exact_mod_cast Nat.choose_pos h2t_d
    have hcb_pos : (0 : ℝ) < ((2 * t).choose t : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ 2 * t)
    have hsimp :
        (16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ))) *
          ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) =
        16 * ((2 ^ d : ℕ) : ℝ) / ((2 * t).choose t : ℝ) := by
      have h2d_sq : ((2 ^ (2 * d) : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) ^ 2 := by
        rw [two_mul, pow_add]
        push_cast
        ring
      rw [h2d_sq]
      field_simp [hch_pos.ne', hcb_pos.ne', h2d_pos.ne']
    rw [hsimp, div_le_iff₀ hcb_pos]
    have h2d_fac : ((2 ^ d : ℕ) : ℝ) = ((2 ^ t : ℕ) : ℝ) * ((2 ^ paramOffset P U : ℕ) : ℝ) := by
      rw [hd_eq, pow_add]
      push_cast
      rfl
    have h2t_sq : ((2 ^ (2 * t) : ℕ) : ℝ) = ((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) := by
      rw [two_mul, pow_add]
      push_cast
      rfl
    calc
      16 * ((2 ^ d : ℕ) : ℝ)
          = 16 * ((2 ^ t : ℕ) : ℝ) * ((2 ^ paramOffset P U : ℕ) : ℝ) := by
            rw [h2d_fac]
            ring
      _ ≤ 16 * ((2 ^ t : ℕ) : ℝ) *
            (44 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) := by gcongr
      _ = 704 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((2 ^ t : ℕ) : ℝ) * (2 : ℝ) ^ ((1 / 10 : ℝ) * (L : ℝ)) := by
            rw [show (1 / 2 : ℝ) = 4 / 10 + 1 / 10 by norm_num, ← two_rpow_mul_two_rpow]
            ring
      _ ≤ 704 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((2 ^ t : ℕ) : ℝ) * (2 * ((2 ^ t : ℕ) : ℝ)) := by gcongr
      _ = 1408 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((2 ^ (2 * t) : ℕ) : ℝ) := by
            rw [h2t_sq]
            ring
      _ ≤ 1408 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((L : ℝ) * ((2 * t).choose t : ℝ)) := by gcongr
      _ = 1408 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((2 * t).choose t : ℝ) := by ring
  have hterm2 : (d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ) ≤ 1 :=
    (div_le_one h2d_pos).mpr (by exact_mod_cast Nat.choose_le_two_pow d (2 * t))
  have hone := one_le_mul_pow_two_rpow (κ := κ) (m := 2) (c := 4 / 10)
    (by omega : 1 ≤ L) (by norm_num)
  have hmul :
      (paramTrials d t : ℝ) * ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ≤
        (16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) + 1) *
          ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) := by gcongr
  linarith

/-! ### Total expected work and Corollary 2.4 exponent theorem -/

/-- Total expected work across `R` independent rounds: `R` times `expectedRoundWork` (the per-round
expected bad-bucket pair work and six-call `TrimmedYates.program` instruction budget). -/
noncomputable def expectedTotalWork (d t s μ R : ℕ) (A B C : Finset ℤ) : ℝ :=
  (R : ℝ) * expectedRoundWork d t s μ A B C

/-- Definitional equation for `expectedTotalWork`. -/
theorem expectedTotalWork_eq (d t s μ R : ℕ) (A B C : Finset ℤ) :
    expectedTotalWork d t s μ R A B C = (R : ℝ) * expectedRoundWork d t s μ A B C := by
  rfl

/-- Unconditional upper bound on the bad-bucket pair work factor `P / 2^(paramD P U)`:
`P / 2^d ≤ 4 * 2^(0.4 * log₂ P)` for all `P, U : ℕ`. -/
theorem prod_div_two_pow_paramD_le (P U : ℕ) :
    (P : ℝ) / (2 ^ paramD P U : ℝ) ≤ 4 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (Nat.log 2 P : ℝ)) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp only [Nat.cast_zero, zero_div]
    positivity
  set L := Nat.log 2 P
  set t := paramT P
  set d := paramD P U
  set nHat := Real.sqrt (P : ℝ)
  have hnHat_pos : 0 < nHat := Real.sqrt_pos.mpr (by exact_mod_cast hP)
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  obtain ⟨h2e_lo, _⟩ := two_pow_two_mul_paramOffset_bounds (U := U) hP
  have h2e_ge_nHat : nHat ≤ ((2 ^ paramOffset P U : ℕ) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hm : (1 : ℝ) ≤ (max 1 (Nat.log 2 (3 * U)) : ℝ) := by exact_mod_cast le_max_left 1 _
    have hsq : ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) = ((2 ^ paramOffset P U : ℕ) : ℝ) ^ 2 := by
      rw [two_mul, pow_add]
      push_cast
      ring
    have hP_le_prod : (P : ℝ) ≤ 240 * (P : ℝ) * (max 1 (Nat.log 2 (3 * U)) : ℝ) := by nlinarith
    linarith
  have hnHat_ub : nHat ≤ 2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hP_le : (P : ℝ) ≤ 2 * (2 : ℝ) ^ (L : ℝ) := by
      rw [Real.rpow_natCast]
      have hlt := (Nat.lt_pow_succ_log_self Nat.one_lt_two P).le
      rw [pow_succ'] at hlt
      exact_mod_cast hlt
    have hsq2 : ((2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) ^ 2 = (2 : ℝ) ^ (L : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have hsq : (2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) ^ 2 = 4 * (2 : ℝ) ^ (L : ℝ) := by
      rw [mul_pow, hsq2]
      norm_num
    linarith
  have h2t_lb := two_rpow_tenth_le_two_mul_pow_paramT P
  rw [div_le_iff₀ h2d_pos]
  have h2d_ge : ((2 ^ t : ℕ) : ℝ) * ((2 ^ paramOffset P U : ℕ) : ℝ) ≤ (2 ^ d : ℝ) := by
    have hnat : 2 ^ t * 2 ^ paramOffset P U ≤ 2 ^ d := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right Nat.two_pos (le_max_right 2 _)
    exact_mod_cast hnat
  have hP_sq : (P : ℝ) = nHat * nHat := (Real.mul_self_sqrt (Nat.cast_nonneg P)).symm
  rw [hP_sq]
  calc
    nHat * nHat
        ≤ (2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) * ((2 ^ paramOffset P U : ℕ) : ℝ) :=
          mul_le_mul hnHat_ub h2e_ge_nHat hnHat_pos.le (by positivity)
    _ = 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) * (2 : ℝ) ^ ((1 / 10 : ℝ) * (L : ℝ)) *
          ((2 ^ paramOffset P U : ℕ) : ℝ) := by
          rw [show (1 / 2 : ℝ) = 4 / 10 + 1 / 10 by norm_num, ← two_rpow_mul_two_rpow]
          ring
    _ ≤ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) * (2 * ((2 ^ t : ℕ) : ℝ)) *
          ((2 ^ paramOffset P U : ℕ) : ℝ) := by gcongr
    _ = 4 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
          (((2 ^ t : ℕ) : ℝ) * ((2 ^ paramOffset P U : ℕ) : ℝ)) := by ring
    _ ≤ 4 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) * (2 ^ d : ℝ) := by gcongr

/-- Upper bound on the outer round count `paramRounds N M` when `N ≤ P + 1`, `M ≤ N^κ`, and
`κ + 1 ≤ log₂ P`. -/
theorem paramRounds_le_of_window {P N M κ : ℕ} (hNP : N ≤ P + 1) (hM : M ≤ N ^ κ)
    (hLκ : κ + 1 ≤ Nat.log 2 P) :
    (paramRounds N M : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (Nat.log 2 P : ℝ) := by
  set L := Nat.log 2 P
  have hN_le : N ≤ 2 ^ (L + 1) := by
    have hlt : P < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two P
    omega
  have hNM : N * M ≤ 2 ^ ((κ + 1) * (L + 1)) := by
    calc
      N * M ≤ N * N ^ κ := Nat.mul_le_mul_left N hM
      _ = N ^ (κ + 1) := (pow_succ' N κ).symm
      _ ≤ (2 ^ (L + 1)) ^ (κ + 1) := Nat.pow_le_pow_left hN_le (κ + 1)
      _ = 2 ^ ((κ + 1) * (L + 1)) := by
            rw [← pow_mul, mul_comm]
  have hRnat : paramRounds N M ≤ (κ + 1) * (L + 1) :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hNM
  have hRle : paramRounds N M ≤ (κ + 2) * L := hRnat.trans (by nlinarith)
  exact_mod_cast hRle

/-- Absorbs `c * (κ + 2)^2 * (log₂ P)^m * a * 2^(α * log₂ P)` into
`C * (κ + 2)^2 * Kp * (a * (√P)^β)` whenever `m ≤ 6`, `0 ≤ a`, `c ≤ C`, `0 ≤ C`, and
`α + 1 / 10000 ≤ β / 2`. -/
private theorem coeff_poly_two_rpow_le_nHat {P κ m : ℕ} {Kp a c C α β : ℝ} (hP : 1 ≤ P)
    (hL1 : (1 : ℝ) ≤ (Nat.log 2 P : ℝ)) (hm : m ≤ 6) (hKp_pos : 0 < Kp)
    (hL6 : (Nat.log 2 P : ℝ) ^ 6 ≤ Kp * (2 : ℝ) ^ ((1 / 10000 : ℝ) * (Nat.log 2 P : ℝ)))
    (ha : 0 ≤ a) (hc : c ≤ C) (hC0 : 0 ≤ C) (hβ : 0 ≤ β) (hαβ : α + 1 / 10000 ≤ β / 2) :
    c * ((κ + 2 : ℕ) : ℝ) ^ 2 * (Nat.log 2 P : ℝ) ^ m * a *
        (2 : ℝ) ^ (α * (Nat.log 2 P : ℝ)) ≤
      C * ((κ + 2 : ℕ) : ℝ) ^ 2 * Kp * (a * Real.sqrt (P : ℝ) ^ β) := by
  set L := Nat.log 2 P
  set nHat := Real.sqrt (P : ℝ)
  have hP_ge : (2 : ℝ) ^ (L : ℝ) ≤ (P : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hLm6 : (L : ℝ) ^ m ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 hm
  have hsq : nHat ^ (2 : ℝ) = (P : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Real.sq_sqrt (Nat.cast_nonneg P)
  have h2L : (2 : ℝ) ^ ((β / 2) * (L : ℝ)) ≤ nHat ^ β := by
    calc
      (2 : ℝ) ^ ((β / 2) * (L : ℝ)) = ((2 : ℝ) ^ (L : ℝ)) ^ (β / 2) := by
            rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (P : ℝ) ^ (β / 2) := Real.rpow_le_rpow (by positivity) hP_ge (by linarith)
      _ = (nHat ^ (2 : ℝ)) ^ (β / 2) := by rw [hsq]
      _ = nHat ^ β := by
            rw [← Real.rpow_mul (Real.sqrt_nonneg _), mul_div_cancel₀ _ (by norm_num)]
  have hcore : (L : ℝ) ^ m * (2 : ℝ) ^ (α * (L : ℝ)) ≤ Kp * nHat ^ β := by
    calc
      (L : ℝ) ^ m * (2 : ℝ) ^ (α * (L : ℝ))
          ≤ (L : ℝ) ^ 6 * (2 : ℝ) ^ (α * (L : ℝ)) := by gcongr
      _ ≤ Kp * (2 : ℝ) ^ ((1 / 10000 : ℝ) * (L : ℝ)) * (2 : ℝ) ^ (α * (L : ℝ)) := by gcongr
      _ = Kp * (2 : ℝ) ^ ((α + 1 / 10000) * (L : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2
            ring
      _ ≤ Kp * (2 : ℝ) ^ ((β / 2) * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg L))) hKp_pos.le
      _ ≤ Kp * nHat ^ β := by gcongr
  calc
    c * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ m * a * (2 : ℝ) ^ (α * (L : ℝ))
        = (c * ((κ + 2 : ℕ) : ℝ) ^ 2) * a * ((L : ℝ) ^ m * (2 : ℝ) ^ (α * (L : ℝ))) := by ring
    _ ≤ (C * ((κ + 2 : ℕ) : ℝ) ^ 2) * a * (Kp * nHat ^ β) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ha)
            hcore (by positivity) (mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) ha)
    _ = C * ((κ + 2 : ℕ) : ℝ) ^ 2 * Kp * (a * nHat ^ β) := by ring

/-- **Corollary 2.4 expected-work exponent step** (step toward [ChanItakuraMaYu2026], Corollary
2.4, p. 9; tracked in #4667): for any polynomial universe degree `κ`, there exist constants `P₀`
and `K` depending only on `κ` such that for all `A, B, C` with `Bdd U A`, `Bdd U B`,
`P = |A| * |B| ≥ P₀`, `N = |A| + |B|`, `U ≤ N^κ`, and `|C| ≤ N^κ`, the expected total bad-bucket
pair work plus six-call `TrimmedYates.program` convolution instruction budget across all
`paramRounds N |C|` rounds is at most
`K * (n̂ ^ (1965 / 1000) + N * n̂ ^ (899 / 1000) + |C| * n̂ ^ (965 / 1000))`
where `n̂ = √(|A| * |B|)`. -/
theorem exists_corollary24_work_bound (κ : ℕ) :
    ∃ P₀ : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ {U : ℕ} {A B C : Finset ℤ},
        Bdd U A → Bdd U B →
        P₀ ≤ #A * #B → U ≤ (#A + #B) ^ κ → #C ≤ (#A + #B) ^ κ →
        let P := #A * #B
        let N := #A + #B
        let nHat := Real.sqrt (P : ℝ)
        let t := paramT P
        let s := paramS P
        let d := paramD P U
        let μ := paramTrials d t
        let R := paramRounds N #C
        expectedTotalWork d t s μ R A B C ≤
          K * (nHat ^ (1965 / 1000 : ℝ) +
            (N : ℝ) * nHat ^ (899 / 1000 : ℝ) +
            (#C : ℝ) * nHat ^ (965 / 1000 : ℝ)) := by
  obtain ⟨L₀, hL₀40, hL₀κ, hwindow⟩ := exists_paramD_window κ
  obtain ⟨Kp, hKp_pos, hKp⟩ := pow_le_const_mul_two_rpow (m := 6) (c := 1 / 10000) (by norm_num)
  refine ⟨2 ^ L₀, 50000000 * ((κ + 2 : ℕ) : ℝ) ^ 2 * Kp + 1, by positivity,
    fun {U A B C} hA hB hP₀ hU hC => ?_⟩
  intro P N nHat t s d μ R
  have hP1 : 1 ≤ P := (Nat.one_le_two_pow (n := L₀)).trans hP₀
  have hNP : N ≤ P + 1 := by
    dsimp only [N, P]
    nlinarith [Nat.pos_of_ne_zero (fun h => by simp [P, h] at hP1 : #A ≠ 0),
      Nat.pos_of_ne_zero (fun h => by simp [P, h] at hP1 : #B ≠ 0)]
  set L := Nat.log 2 P
  have hL_ge : L₀ ≤ L := Nat.le_log_of_pow_le Nat.one_lt_two hP₀
  have hL40 : 40000 ≤ L := hL₀40.trans hL_ge
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨⟨_, hd_hi⟩, hlogU⟩ := hwindow hNP hU hL_ge
  have hR_le : (R : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) :=
    paramRounds_le_of_window hNP hC (by omega)
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
    have : (40000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL40
    push_cast
    linarith [hd_hi]
  have hμ_le := paramTrials_le_of_window hL40 hlogU
  have hL6_le := hKp (L : ℝ) (Nat.cast_nonneg L)
  suffices hmain : expectedTotalWork d t s μ R A B C ≤
      50000000 * ((κ + 2 : ℕ) : ℝ) ^ 2 * Kp * (nHat ^ (1965 / 1000 : ℝ) +
        (N : ℝ) * nHat ^ (899 / 1000 : ℝ) + (#C : ℝ) * nHat ^ (965 / 1000 : ℝ)) from
    hmain.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hround := expectedRoundWork_le (d := d) (t := t) (s := s) (μ := μ) (C := C)
    (le_trans (by decide) (two_le_paramD P U)) hA hB
  rw [Nat.max_eq_right (highCount_pos (paramS_le_two_mul_paramT P))] at hround
  refine (mul_le_mul_of_nonneg_left hround (Nat.cast_nonneg R)).trans ?_
  rw [show (#A : ℝ) + (#B : ℝ) = (N : ℝ) by exact_mod_cast rfl, mul_add,
    mul_add (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ)),
    mul_add (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ)),
    mul_add (R : ℝ), mul_add (R : ℝ)]
  refine (add_le_add
    (b := 3918500 * ((κ + 2 : ℕ) : ℝ) ^ 2 * Kp * ((N : ℝ) * nHat ^ (899 / 1000 : ℝ))) ?_
    (add_le_add (add_le_add
      (b := 46081500 * ((κ + 2 : ℕ) : ℝ) ^ 2 * Kp * ((N : ℝ) * nHat ^ (899 / 1000 : ℝ))) ?_
      (d := 50000000 * ((κ + 2 : ℕ) : ℝ) ^ 2 * Kp * (1 * nHat ^ (1965 / 1000 : ℝ))) ?_)
      (d := 50000000 * ((κ + 2 : ℕ) : ℝ) ^ 2 * Kp * ((#C : ℝ) * nHat ^ (965 / 1000 : ℝ))) ?_)).trans
    (by linarith)
  · have hd2 : 2 ≤ d := two_le_paramD P U
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd_ratio : ((d + 1 : ℕ) : ℝ) / (d : ℝ) ≤ 2 :=
      (div_le_iff₀ hd_pos).mpr (by exact_mod_cast (by omega : d + 1 ≤ 2 * d))
    have hlog2U : (Nat.log 2 (2 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) :=
      le_trans (by exact_mod_cast Nat.log_mono_right (by omega : 2 * U ≤ 3 * U)) hlogU
    have hP_div := prod_div_two_pow_paramD_le P U
    calc
      _ = (R : ℝ) * (3 * (((d + 1 : ℕ) : ℝ) / (d : ℝ)) * (Nat.log 2 (2 * U) : ℝ) *
            (N : ℝ) * ((P : ℝ) / (2 ^ d : ℝ))) := by
            rw [show (#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2 = (N : ℝ) * (P : ℝ) by
              exact_mod_cast (show #A ^ 2 * #B + #A * #B ^ 2 = (#A + #B) * (#A * #B) by ring)]
            field_simp [hd_pos.ne', pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (3 * 2 * (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) *
            (N : ℝ) * (4 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)))) := by gcongr
      _ = 24 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2 * (N : ℝ) *
            (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) := by ring
      _ ≤ _ := coeff_poly_two_rpow_le_nHat hP1 hL1 (by decide) hKp_pos hL6_le (Nat.cast_nonneg N)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · calc
      _ ≤ (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (1500 * (L : ℝ) ^ 2 *
            (30721 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
              (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ))) * (N : ℝ)) := by gcongr
      _ = 46081500 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 6 * (N : ℝ) *
            (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by ring
      _ ≤ _ := coeff_poly_two_rpow_le_nHat hP1 hL1 (by decide) hKp_pos hL6_le (Nat.cast_nonneg N)
            le_rfl (by norm_num) (by norm_num) (by norm_num)
  · have hlow_ub := lowCount_paramD_le hd_hi
    calc
      _ ≤ (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (1500 * (L : ℝ) ^ 2 *
            (30721 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
              (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ))) *
            (2 : ℝ) ^ ((533129 / 1000000 : ℝ) * (L : ℝ))) := by gcongr
      _ = 46081500 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 6 * 1 *
            (2 : ℝ) ^ (((449262 / 1000000 : ℝ) + 533129 / 1000000) * (L : ℝ)) := by
            rw [← two_rpow_mul_two_rpow]
            ring
      _ ≤ _ := coeff_poly_two_rpow_le_nHat hP1 hL1 (by decide) hKp_pos hL6_le (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hμq_le := paramTrials_mul_queryRatio_le_of_window (by omega : 1 ≤ L) hlogU
    have hhigh_ub := highCount_paramT_le hL40
    calc
      _ = (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 *
            ((μ : ℝ) * ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ))) *
            (#C : ℝ) * (highCount (2 * t) s : ℝ)) := by
            rw [show (2 ^ d : ℝ) = ((2 ^ d : ℕ) : ℝ) by norm_cast]
            ring
      _ ≤ (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (1500 * (L : ℝ) ^ 2 *
            (1985 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ))) *
            (#C : ℝ) * (2 : ℝ) ^ ((824 / 10000 : ℝ) * (L : ℝ))) := by gcongr
      _ = 2977500 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 5 * (#C : ℝ) *
            (2 : ℝ) ^ (((4 / 10 : ℝ) + 824 / 10000) * (L : ℝ)) := by
            rw [← two_rpow_mul_two_rpow]
            ring
      _ ≤ _ := coeff_poly_two_rpow_le_nHat hP1 hL1 (by decide) hKp_pos hL6_le (Nat.cast_nonneg _)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Balanced 3SUM specialization of Corollary 2.4** (step toward [ChanItakuraMaYu2026], §2.2,
p. 9; tracked in #4667): when `|A| = |B| = |C| = n`, `Bdd U A`, `Bdd U B`, and `U ≤ (2 * n)^κ`,
the expected total bad-bucket pair work and six-call `TrimmedYates.program` convolution
instruction budget across all `paramRounds (2 * n) n` rounds is `O_κ(n ^ (1965 / 1000))`
(strictly subquadratic with exponent saving `0.035 > 0`), while `prob_error_amplified_param_le`
guarantees error probability at most `1 / (2 * n)` and zero false positives when `Bdd U C` also
holds. -/
theorem exists_corollary24_balanced_bound (κ : ℕ) :
    ∃ n₀ : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ {n U : ℕ} {A B C : Finset ℤ},
        n₀ ≤ n → #A = n → #B = n → #C = n →
        Bdd U A → Bdd U B → U ≤ (2 * n) ^ κ →
        let P := n * n
        expectedTotalWork (paramD P U) (paramT P) (paramS P)
            (paramTrials (paramD P U) (paramT P)) (paramRounds (2 * n) n) A B C ≤
          K * (n : ℝ) ^ (1965 / 1000 : ℝ) := by
  obtain ⟨P₀, K, hKpos, hbound⟩ := exists_corollary24_work_bound (max 1 κ)
  refine ⟨max 1 (P₀ + 1), 4 * K, by positivity,
    fun {n U A B C} hn hA_c hB_c hC_c hA hB hU => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hP₀ : P₀ ≤ #A * #B := by
    rw [hA_c, hB_c]
    have : P₀ + 1 ≤ n := (le_max_right 1 _).trans hn
    nlinarith
  have hN_eq : #A + #B = 2 * n := by omega
  have hU' : U ≤ (#A + #B) ^ max 1 κ := by
    rw [hN_eq]
    exact hU.trans (Nat.pow_le_pow_right (by omega) (le_max_right 1 κ))
  have hC' : #C ≤ (#A + #B) ^ max 1 κ := by
    rw [hC_c, hN_eq]
    exact (by omega : n ≤ 2 * n).trans (Nat.le_self_pow (by omega) (2 * n))
  have hmain := hbound hA hB hP₀ hU' hC'
  dsimp only at hmain
  rw [hA_c, hB_c, hC_c, show n + n = 2 * n by omega] at hmain
  have hsqrt : Real.sqrt ((n * n : ℕ) : ℝ) = (n : ℝ) := by
    push_cast
    exact Real.sqrt_mul_self (Nat.cast_nonneg n)
  rw [hsqrt] at hmain
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : (2 * n : ℕ) * (n : ℝ) ^ (899 / 1000 : ℝ) ≤ 2 * (n : ℝ) ^ (1965 / 1000 : ℝ) := by
    push_cast
    have hmul : (n : ℝ) * (n : ℝ) ^ (899 / 1000 : ℝ) = (n : ℝ) ^ (1899 / 1000 : ℝ) := by
      conv_lhs =>
        arg 1
        rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1
      norm_num
    have hle : (n : ℝ) ^ (1899 / 1000 : ℝ) ≤ (n : ℝ) ^ (1965 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    linarith
  have h2 : (n : ℝ) * (n : ℝ) ^ (965 / 1000 : ℝ) = (n : ℝ) ^ (1965 / 1000 : ℝ) := by
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1
    norm_num
  have hsum :
      (n : ℝ) ^ (1965 / 1000 : ℝ) + ((2 * n : ℕ) : ℝ) * (n : ℝ) ^ (899 / 1000 : ℝ) +
        (n : ℝ) * (n : ℝ) ^ (965 / 1000 : ℝ) ≤ 4 * (n : ℝ) ^ (1965 / 1000 : ℝ) := by
    linarith
  exact hmain.trans (by nlinarith)

end Cslib.Algorithms.ThreeSum.SubsetConv
