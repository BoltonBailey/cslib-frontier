/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.SharpCountingExponent
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bounded-density exponent of Theorem 1.1

`boundedDensityExponent n` is `n / √(log (n + 16))`. `Real.log` is the natural logarithm, and
the argument is shifted by sixteen, the same convention as `sharpCountingExponent`. Theorem 1.1
of [OpenAI2026ETH] (`main_full_version.tex`, lines 73–85, at `7ef5c0cc5c`) writes
`n / √log n` for inputs with `m ≤ D n` clauses. The last paragraph of
`quantitative-reduction.tex` (lines 363–369) obtains that shape because the clause network then
has `s = O_D(n)` wires. For `n ≥ 20` the shifted exponent and `n / √log n` differ by at most a
factor of two, which `O_{k,D}` absorbs.

The defining equation is `boundedDensityExponent_mul_sqrt_eq`: multiplying by
`√(log (n + 16))` returns `n`.

To our knowledge the comparison is a formalization of the exponent arithmetic in OpenAI's
argument.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.boundedDensityExponent`

## Main results

* `Cslib.Complexity.SubexponentialSAT.boundedDensityExponent_mul_sqrt_eq`
* `Cslib.Complexity.SubexponentialSAT.div_sqrt_log_le_two_mul_boundedDensityExponent`
* `Cslib.Complexity.SubexponentialSAT.occurrences_div_le_boundedDensityExponent`
* `Cslib.Complexity.SubexponentialSAT.occurrences_div_le_sharpCountingExponent`
* `Cslib.Complexity.SubexponentialSAT.le_two_pow_of_clog_clog_lt`
* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent_le_mul_boundedDensityExponent`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem 1.1 and the last
  paragraph of Appendix D.3 (`quantitative-reduction.tex`, lines 363–369, at `7ef5c0cc5c`).
-/

public section

namespace Cslib.Complexity.SubexponentialSAT

/-- The bounded-density exponent of Theorem 1.1, with the natural logarithm and the same shift
by sixteen as `sharpCountingExponent`. -/
@[expose]
noncomputable def boundedDensityExponent (n : ℕ) : ℝ :=
  (n : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 16))

/-- **Defining equation.** Multiplying the bounded-density exponent by `√(log (n + 16))`
returns `n`. -/
theorem boundedDensityExponent_mul_sqrt_eq (n : ℕ) :
    boundedDensityExponent n * Real.sqrt (Real.log ((n : ℝ) + 16)) = (n : ℝ) := by
  unfold boundedDensityExponent
  have hsqrt : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  field_simp

/-- The arbitrary-density exponent is the bounded-density exponent times one further logarithm. -/
private theorem sharpCountingExponent_eq_boundedDensityExponent_mul (n : ℕ) :
    sharpCountingExponent n =
      boundedDensityExponent n * Real.log (Real.log ((n : ℝ) + 16)) := by
  unfold sharpCountingExponent boundedDensityExponent
  have hsqrt : Real.sqrt (Real.log ((n : ℝ) + 16)) ≠ 0 :=
    (Real.sqrt_pos.mpr (log_add_sixteen_pos n)).ne'
  field_simp

theorem boundedDensityExponent_nonneg (n : ℕ) : 0 ≤ boundedDensityExponent n := by
  unfold boundedDensityExponent
  positivity

/-- For `n ≥ 20`, the bounded-density exponent is at least `1`. -/
theorem one_le_boundedDensityExponent {n : ℕ} (hn : 20 ≤ n) :
    1 ≤ boundedDensityExponent n := by
  have hden : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) := Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  have hlog : Real.log ((n : ℝ) + 16) ≤ (n : ℝ) + 15 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) + 16 by positivity)]
  have hsq : Real.sqrt (Real.log ((n : ℝ) + 16)) ≤ n :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (20 : ℝ) ≤ n by exact_mod_cast hn]⟩
  rwa [boundedDensityExponent, le_div_iff₀ hden, one_mul]

/-- For `n ≥ 20`, `n / √log n` is at most twice the shifted bounded-density exponent, and the
shifted exponent is at most `n / √log n`. -/
theorem div_sqrt_log_le_two_mul_boundedDensityExponent {n : ℕ} (hn : 20 ≤ n) :
    boundedDensityExponent n ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ∧
      (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤ 2 * boundedDensityExponent n := by
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hden : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogn
  have hden16 : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) := Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  refine ⟨?_, ?_⟩
  · unfold boundedDensityExponent
    gcongr
    linarith
  · have hL : Real.log ((n : ℝ) + 16) ≤ 2 * Real.log (n : ℝ) := by
      have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
      have hle : Real.log ((n : ℝ) + 16) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show n + 16 ≤ 2 * n by omega))
      rw [Real.log_mul (by norm_num) (by positivity)] at hle
      linarith
    have hsqrt : Real.sqrt (Real.log ((n : ℝ) + 16)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hlogn.le]; linarith⟩
    rw [boundedDensityExponent, mul_div_assoc', div_le_div_iff₀ hden hden16]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- On `2 ≤ m ≤ M`, `m / √⌊log₂ m⌋` is at most eight times the same quotient at `M`.
`Nat.sqrt` jumps, so the quotient is not monotone and the factor eight is the comparison. -/
private theorem div_sqrt_log_le_of_le {m M : ℕ} (hm2 : 2 ≤ m) (hmM : m ≤ M) :
    (m : ℝ) / ↑(Nat.sqrt (Nat.log 2 m)) ≤
      (8 * (M : ℝ)) / ↑(Nat.sqrt (Nat.log 2 M)) := by
  set s := Nat.sqrt (Nat.log 2 m)
  set q := Nat.sqrt (Nat.log 2 M)
  have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr (Nat.log_pos one_lt_two hm2)
  have hq1 : 1 ≤ q := Nat.sqrt_pos.mpr (Nat.log_pos one_lt_two (hm2.trans hmM))
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hs1) (Nat.cast_pos.mpr hq1)]
  by_cases hcase : q ≤ 4 * (s + 1)
  · have hqs : (q : ℝ) ≤ 8 * s := by exact_mod_cast (show q ≤ 8 * s by omega)
    have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
    nlinarith
  · set t := s + 1
    have hloglt : Nat.log 2 m < t ^ 2 := by
      simpa only [t, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (Nat.log 2 m)
    have hm_pow : m ≤ 2 ^ (t ^ 2) :=
      ((Nat.lt_pow_succ_log_self one_lt_two m).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : Nat.log 2 m + 1 ≤ t ^ 2))).le
    have hMpow : 2 ^ (q ^ 2) ≤ M :=
      (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le' (Nat.log 2 M))).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hmq : m * q ≤ 8 * M * s := by
      have hexp : t ^ 2 + q ≤ q ^ 2 := by nlinarith
      calc m * q ≤ 2 ^ (t ^ 2) * 2 ^ q := Nat.mul_le_mul hm_pow Nat.lt_two_pow_self.le
        _ = 2 ^ (t ^ 2 + q) := (Nat.pow_add ..).symm
        _ ≤ 2 ^ (q ^ 2) := Nat.pow_le_pow_right (by decide) hexp
        _ ≤ M := hMpow
        _ ≤ 8 * M * s := by nlinarith
    exact_mod_cast hmq

/-- For `n ≥ 20`, `(n + 2) / √⌊log₂ (n + 2)⌋` is at most eight times the bounded-density
exponent. -/
private theorem add_two_div_sqrt_log_le_boundedDensityExponent {n : ℕ} (hn : 20 ≤ n) :
    ((n + 2 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (n + 2))) ≤
      8 * boundedDensityExponent n := by
  set s := Nat.sqrt (Nat.log 2 (n + 2))
  set l := Nat.log 2 (n + 2)
  have hs2 : 2 ≤ s :=
    Nat.le_sqrt.mpr ((by decide : 4 ≤ 4).trans
      (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n + 2)))
  have hpow : n + 16 ≤ 2 ^ (l + 2) := by
    have hlt : n + 2 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 2)
    rw [Nat.pow_succ _ (l + 1)]
    omega
  have hlog : Real.log ((n : ℝ) + 16) ≤ (l : ℝ) + 2 := by
    calc Real.log ((n : ℝ) + 16) ≤ Real.log ((2 : ℝ) ^ (l + 2)) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hpow)
      _ = ((l : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ (l : ℝ) + 2 := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hsqrt : Real.sqrt (Real.log ((n : ℝ) + 16)) ≤ 2 * s := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hlt : (l : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' l
    nlinarith [show (2 : ℝ) ≤ s by exact_mod_cast hs2]
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  rw [boundedDensityExponent, mul_div_assoc',
    div_le_div_iff₀ hspos (Real.sqrt_pos.mpr (log_add_sixteen_pos n))]
  have hfour : ((n + 2 : ℕ) : ℝ) ≤ 4 * n := by exact_mod_cast (show n + 2 ≤ 4 * n by omega)
  nlinarith [Real.sqrt_nonneg (Real.log ((n : ℝ) + 16))]

/-- `N + 1` over `√⌊log₂ (N + 2)⌋` is at most eight times `M` over `√⌊log₂ n⌋`, for `2 ≤ n ≤ M`
and `N + 2 ≤ M`. This is the quotient comparison shared by both occurrence bounds. -/
private theorem occurrences_div_le_div_of_le {N M n : ℕ} (hn : 2 ≤ n) (hnM : n ≤ M)
    (hNM : N + 2 ≤ M) :
    ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) ≤
      8 * (M : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) := by
  have hsqrt : (0 : ℝ) < Nat.sqrt (Nat.log 2 n) :=
    Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (Nat.log_pos one_lt_two hn))
  calc ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2)))
      ≤ ((N + 2 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) := by gcongr; norm_cast
    _ ≤ (8 * (M : ℝ)) / ↑(Nat.sqrt (Nat.log 2 M)) := div_sqrt_log_le_of_le (by omega) hNM
    _ ≤ 8 * (M : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) := by gcongr

/-- A linear number of literal occurrences has quotient `O_B(boundedDensityExponent n)`. -/
theorem occurrences_div_le_boundedDensityExponent {B n N : ℕ} (hn : 20 ≤ n)
    (hN : N ≤ B * n) :
    ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) ≤
      ((128 * (B + 1) : ℕ) : ℝ) * boundedDensityExponent n := by
  have hnM : n + 2 ≤ (B + 1) * (n + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hb : 0 ≤ ((B : ℝ) + 1) * boundedDensityExponent n :=
    mul_nonneg (by positivity) (boundedDensityExponent_nonneg n)
  calc ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2)))
      ≤ 8 * (((B + 1) * (n + 2) : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (n + 2))) :=
        occurrences_div_le_div_of_le (by omega) hnM (by nlinarith)
    _ = 8 * ((B + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (n + 2)))) := by
        push_cast; ring
    _ ≤ 8 * ((B + 1 : ℕ) : ℝ) * (8 * boundedDensityExponent n) := by
        gcongr; exact add_two_div_sqrt_log_le_boundedDensityExponent hn
    _ ≤ ((128 * (B + 1) : ℕ) : ℝ) * boundedDensityExponent n := by push_cast; linarith

/-- Below the clause-network threshold `n · ⌈log₂ ⌈log₂ n⌉⌉`, a linear number of literal
occurrences has quotient `O_B(sharpCountingExponent n)`. -/
theorem occurrences_div_le_sharpCountingExponent {B n N : ℕ} (hn : 20 ≤ n)
    (hN : N ≤ B * n * Nat.clog 2 (Nat.clog 2 n)) :
    ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) ≤
      ((128 * (B + 1) : ℕ) : ℝ) * sharpCountingExponent n := by
  set ν := Nat.clog 2 (Nat.clog 2 n)
  have hν : 1 ≤ ν := by
    have hclog : 2 ≤ Nat.clog 2 n :=
      (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 2 ≤ n)).trans (Nat.log_le_clog 2 n)
    exact Nat.succ_le_of_lt (Nat.clog_pos one_lt_two (by omega : 1 < Nat.clog 2 n))
  have hnν : n ≤ n * ν := Nat.le_mul_of_pos_right n hν
  have hnM : n ≤ (B + 1) * (n * ν) := hnν.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsharp := div_mul_clog_le_sharpCountingExponent (n := n) (by omega)
  have hs := sharpCountingExponent_nonneg n
  calc ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2)))
      ≤ 8 * (((B + 1) * (n * ν) : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) :=
        occurrences_div_le_div_of_le (by omega) hnM (by nlinarith)
    _ = 8 * ((B + 1 : ℕ) : ℝ) * (((n * ν : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n))) := by
        push_cast; ring
    _ ≤ 8 * ((B + 1 : ℕ) : ℝ) * (16 * sharpCountingExponent n) := by gcongr
    _ = ((128 * (B + 1) : ℕ) : ℝ) * sharpCountingExponent n := by push_cast; ring

/-- Below `2 ^ (2 ^ D)` variables, one further logarithm is at most `D + 4`. -/
private theorem log_log_add_sixteen_le_of_le_two_pow {D n : ℕ} (hn : n ≤ 2 ^ (2 ^ D)) :
    Real.log (Real.log ((n : ℝ) + 16)) ≤ (D : ℝ) + 4 := by
  have h2 : 2 ≤ 2 ^ (2 ^ D) := Nat.le_self_pow (Nat.two_pow_pos D).ne' 2
  have hbound : (n : ℝ) + 16 ≤ (2 : ℝ) ^ (2 ^ D + 4) := by
    exact_mod_cast (show n + 16 ≤ 2 ^ (2 ^ D + 4) by rw [Nat.pow_add]; omega)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : Real.log ((n : ℝ) + 16) ≤ 5 * (2 : ℝ) ^ D := by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    calc Real.log ((n : ℝ) + 16) ≤ Real.log ((2 : ℝ) ^ (2 ^ D + 4)) :=
          Real.log_le_log (by positivity) hbound
      _ = ((2 ^ D + 4 : ℕ) : ℝ) * Real.log 2 := Real.log_pow ..
      _ ≤ ((2 : ℝ) ^ D + 4) * 1 := by push_cast; gcongr
      _ ≤ 5 * (2 : ℝ) ^ D := by linarith
  have hlog5 : Real.log 5 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr <| by
    have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (27 / 10 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by gcongr
    rw [← Real.exp_natCast_mul] at hsq
    norm_num at hsq
    linarith
  calc Real.log (Real.log ((n : ℝ) + 16))
      ≤ Real.log (5 * (2 : ℝ) ^ D) := Real.log_le_log (log_add_sixteen_pos n) hL
    _ = Real.log 5 + (D : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero D (by norm_num)), Real.log_pow]
    _ ≤ 2 + (D : ℝ) * 1 := by gcongr
    _ ≤ (D : ℝ) + 4 := by linarith

/-- If `⌈log₂ ⌈log₂ n⌉⌉ < D`, then `n ≤ 2 ^ (2 ^ (D - 1))`. -/
theorem le_two_pow_of_clog_clog_lt {D n : ℕ}
    (hν : Nat.clog 2 (Nat.clog 2 n) < D) :
    n ≤ 2 ^ (2 ^ (D - 1)) := by
  have hclog : Nat.clog 2 n ≤ 2 ^ (D - 1) := by
    have hle : Nat.clog 2 (Nat.clog 2 n) ≤ D - 1 := by omega
    exact (Nat.le_pow_clog one_lt_two (Nat.clog 2 n)).trans
      (Nat.pow_le_pow_right (by decide) hle)
  exact (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right (by decide) hclog)

/-- Below `2 ^ (2 ^ D)` variables, the arbitrary-density exponent is at most `D + 4` times the
bounded-density exponent. -/
theorem sharpCountingExponent_le_mul_boundedDensityExponent {D n : ℕ}
    (hn : n ≤ 2 ^ (2 ^ D)) :
    sharpCountingExponent n ≤ ((D : ℝ) + 4) * boundedDensityExponent n := by
  rw [sharpCountingExponent_eq_boundedDensityExponent_mul, mul_comm ((D : ℝ) + 4)]
  exact mul_le_mul_of_nonneg_left (log_log_add_sixteen_le_of_le_two_pow hn)
    (boundedDensityExponent_nonneg n)

end Cslib.Complexity.SubexponentialSAT
