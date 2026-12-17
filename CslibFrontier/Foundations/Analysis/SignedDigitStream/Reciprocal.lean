/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Multiplication

/-!
# Early-word reciprocal on signed-digit streams

This module formalizes the reciprocal algorithm of [OpenAI2026LogSpace, Section 10.4, Lemma 10.5].
The normalized decompositions of the polynomial switches and the rational ramp of the estimator into
stream operations are the normalized expressions of `Cslib.SignedDigitStream.NumExpr`
(`NumFunctions`).

## Main definitions

* `Cslib.SignedDigitStream.recipCutoff`: early-word truncation place `t / 2 + 7` at clock `t`.
* `Cslib.SignedDigitStream.recipPrefixRat`, `recipAlpha`, `recipBeta`: rational early prefix
  `x^{[t / 2 + 7]}` and normalized first-order Taylor coefficients for `1 / (64 * x)` on
  `x ∈ [1 / 4, 1]`.
* `Cslib.SignedDigitStream.recip64Approx`, `recip64Stream`: scaled integer approximations and
  exact signed-digit stream for `1 / (64 * streamVal x)` when `streamVal x ∈ [1 / 4, 1]`.

## Main results

* `Cslib.SignedDigitStream.recipCutoff_clock_payment`: for `j ≤ recipCutoff t`,
  `recipCutoff t + 1 ≤ 22 + 2 * (t - j)` (early-word suspended-record payment).
* `Cslib.SignedDigitStream.recip64Approx_isScaledApprox`, `streamVal_recip64Stream`:
  **Lemma 10.5** for normalized reciprocals on `[1 / 4, 1]`.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 10.4, Equations (10.13)--(10.16), and Lemma 10.5 (23 September 2026,
  revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Cslib.SignedDigitStream

section EarlyWordReciprocal

/-- Early-word truncation cutoff `k(t) = t / 2 + 7` for `1 / (64 * x)` on `[1 / 4, 1]`
[OpenAI2026LogSpace, Lemma 10.5]. -/
@[expose] def recipCutoff (t : ℕ) : ℕ :=
  t / 2 + 7

/-- **Early-word clock payment** [OpenAI2026LogSpace, (10.16)]: every query `j ≤ recipCutoff t`
during formation of the `(recipCutoff t + 1)`-place integer prefix is paid for by `2 * (t - j)`
with constant additive slack. -/
theorem recipCutoff_clock_payment {t j : ℕ} (hj : j ≤ recipCutoff t) :
    ((recipCutoff t + 1 : ℕ) : ℤ) ≤ 22 + 2 * ((t : ℤ) - (j : ℤ)) := by
  rw [recipCutoff] at hj ⊢; omega

/-- Also `t + 1` itself is bounded by `15 + 2 * (t - j)` on every early-word query
`j ≤ recipCutoff t` [OpenAI2026LogSpace, (10.16)]. -/
theorem clock_succ_le_early_payment {t j : ℕ} (hj : j ≤ recipCutoff t) :
    ((t + 1 : ℕ) : ℤ) ≤ 15 + 2 * ((t : ℤ) - (j : ℤ)) := by
  rw [recipCutoff] at hj; omega

/-- Rational early prefix `x^{[recipCutoff t]}` formed from digits `0 .. recipCutoff t`. -/
@[expose] def recipPrefixRat (x : ℕ → ℤ) (t : ℕ) : ℚ :=
  (intPrefix x (recipCutoff t) : ℚ) / (2 : ℚ) ^ recipCutoff t

/-- Normalized constant Taylor coefficient `α = 1 / (64 * x^0)` for `1 / (64 * x)`. -/
@[expose] def recipAlpha (x : ℕ → ℤ) (t : ℕ) : ℚ :=
  1 / (64 * recipPrefixRat x t)

/-- Normalized linear Taylor coefficient `β = -1 / (64 * (x^0) ^ 2)` for `1 / (64 * x)`. -/
@[expose] def recipBeta (x : ℕ → ℤ) (t : ℕ) : ℚ :=
  -1 / (64 * (recipPrefixRat x t) ^ 2)

/-- Product stream representing `recipBeta x t * (streamVal x - streamPrefix x (recipCutoff t))`. -/
@[expose] def recipProdStream (x : ℕ → ℤ) (t : ℕ) : ℕ → ℤ :=
  diffDigit (mulApprox (ratStream (recipBeta x t)) (suffixStream x (recipCutoff t)))

/-- Half-sum stream representing `(recipAlpha x t + recipBeta x t * e) / 2`. -/
@[expose] def recipHalfStream (x : ℕ → ℤ) (t : ℕ) : ℕ → ℤ :=
  diffDigit (pairAvgApprox (ratStream (recipAlpha x t)) (recipProdStream x t))

/-- Scaled integer approximation to `1 / (64 * streamVal x)` at clock `t`
[OpenAI2026LogSpace, (10.15)]. -/
@[expose] def recip64Approx (x : ℕ → ℤ) (t : ℕ) : ℤ :=
  shiftClipApprox 1 (recipHalfStream x t) (t + 3) / 8

/-- Exact signed-digit stream representing `1 / (64 * streamVal x)` for
`streamVal x ∈ [1 / 4, 1]`. -/
@[expose] def recip64Stream (x : ℕ → ℤ) : ℕ → ℤ :=
  diffDigit (recip64Approx x)

theorem recipPrefixRat_cast (x : ℕ → ℤ) (t : ℕ) :
    (recipPrefixRat x t : ℝ) = streamPrefix x (recipCutoff t) := by
  simp [recipPrefixRat, streamPrefix_eq_intPrefix_div]

theorem abs_tail_recipCutoff_le {x : ℕ → ℤ} (hx : IsSignedStream x) (t : ℕ) :
    |streamVal x - (recipPrefixRat x t : ℝ)| ≤ 3 / 64 := by
  rw [recipPrefixRat_cast]
  have herr := abs_streamVal_sub_streamPrefix_le hx (recipCutoff t)
  have hpow : (128 : ℝ) ≤ (2 : ℝ) ^ recipCutoff t := by
    unfold recipCutoff
    calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (t / 2 + 7) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiv : (6 : ℝ) / (2 : ℝ) ^ recipCutoff t ≤ 6 / 128 := by gcongr
  linarith

theorem recipPrefixRat_mem_Icc {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    (recipPrefixRat x t : ℝ) ∈ Set.Icc (3 / 16 : ℝ) (17 / 16) := by
  obtain ⟨hlo, hhi⟩ := hx_mem
  obtain ⟨he1, he2⟩ := abs_sub_le_iff.mp (abs_tail_recipCutoff_le hx t)
  exact ⟨by linarith, by linarith⟩

private theorem abs_recipAlpha_cast_le {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    |(recipAlpha x t : ℝ)| ≤ 1 / 12 := by
  have hmem := (recipPrefixRat_mem_Icc hx hx_mem t).1
  unfold recipAlpha
  push_cast
  rw [abs_of_pos (one_div_pos.2 (by linarith)), one_div_le_one_div (by linarith) (by norm_num)]
  linarith

theorem abs_recipAlpha_le_one {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    |recipAlpha x t| ≤ 1 := by
  exact_mod_cast (abs_recipAlpha_cast_le hx hx_mem t).trans (by norm_num : (1 / 12 : ℝ) ≤ 1)

theorem abs_recipBeta_le_one {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    |recipBeta x t| ≤ 1 := by
  have hmem := (recipPrefixRat_mem_Icc hx hx_mem t).1
  suffices |(recipBeta x t : ℝ)| ≤ 1 by exact_mod_cast this
  unfold recipBeta
  push_cast
  have hsq : (3 / 16 : ℝ) ^ 2 ≤ (recipPrefixRat x t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hmem 2
  rw [neg_div, abs_neg, abs_of_pos (one_div_pos.2 (by linarith)), div_le_one (by linarith)]
  linarith

private theorem abs_recipProdVal_le {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    |(recipBeta x t : ℝ) * streamVal (suffixStream x (recipCutoff t))| ≤ 3 / 64 := by
  have hβ : |(recipBeta x t : ℝ)| ≤ 1 := by exact_mod_cast abs_recipBeta_le_one hx hx_mem t
  have he : |streamVal (suffixStream x (recipCutoff t))| ≤ 3 / 64 := by
    rw [streamVal_suffixStream hx, ← recipPrefixRat_cast]
    exact abs_tail_recipCutoff_le hx t
  rw [abs_mul]
  exact (mul_le_mul hβ he (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Certificate for `recipProdStream = diffDigit N`: its value is bounded by `1` and `N` is a scaled
approximation of it. -/
private theorem recipProdStream_certificate {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    |(recipBeta x t : ℝ) * streamVal (suffixStream x (recipCutoff t))| ≤ 1 ∧
      IsScaledApprox ((recipBeta x t : ℝ) * streamVal (suffixStream x (recipCutoff t)))
        (mulApprox (ratStream (recipBeta x t)) (suffixStream x (recipCutoff t))) := by
  have hm := mulApprox_isScaledApprox (ratStream_isSignedStream (abs_recipBeta_le_one hx hx_mem t))
    (suffixStream_isSignedStream hx (recipCutoff t))
  rw [streamVal_ratStream (abs_recipBeta_le_one hx hx_mem t)] at hm
  exact ⟨(abs_recipProdVal_le hx hx_mem t).trans (by norm_num), hm⟩

theorem recipProdStream_isSignedStream {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    IsSignedStream (recipProdStream x t) :=
  (recipProdStream_certificate hx hx_mem t).elim diffDigit_isSignedStream

theorem streamVal_recipProdStream {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    streamVal (recipProdStream x t) =
      (recipBeta x t : ℝ) * (streamVal x - (recipPrefixRat x t : ℝ)) := by
  obtain ⟨hbound, hm⟩ := recipProdStream_certificate hx hx_mem t
  rw [recipProdStream, streamVal_diffDigit hbound hm, streamVal_suffixStream hx,
    ← recipPrefixRat_cast]

/-- Certificate for `recipHalfStream = diffDigit N`: its value is bounded by `1` and `N` is a scaled
approximation of it. -/
private theorem recipHalfStream_certificate {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    |((recipAlpha x t : ℝ) + streamVal (recipProdStream x t)) / 2| ≤ 1 ∧
      IsScaledApprox (((recipAlpha x t : ℝ) + streamVal (recipProdStream x t)) / 2)
        (pairAvgApprox (ratStream (recipAlpha x t)) (recipProdStream x t)) := by
  have havg := pairAvgApprox_isScaledApprox
    (ratStream_isSignedStream (abs_recipAlpha_le_one hx hx_mem t))
    (recipProdStream_isSignedStream hx hx_mem t)
  rw [streamVal_ratStream (abs_recipAlpha_le_one hx hx_mem t)] at havg
  refine ⟨?_, havg⟩
  have hα_le : |(recipAlpha x t : ℝ)| ≤ 1 := by exact_mod_cast abs_recipAlpha_le_one hx hx_mem t
  have hp_le : |streamVal (recipProdStream x t)| ≤ 3 / 64 := by
    rw [streamVal_recipProdStream hx hx_mem t, recipPrefixRat_cast, ← streamVal_suffixStream hx]
    exact abs_recipProdVal_le hx hx_mem t
  rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  linarith [abs_add_le (recipAlpha x t : ℝ) (streamVal (recipProdStream x t))]

theorem recipHalfStream_isSignedStream {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    IsSignedStream (recipHalfStream x t) :=
  (recipHalfStream_certificate hx hx_mem t).elim diffDigit_isSignedStream

theorem streamVal_recipHalfStream {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    streamVal (recipHalfStream x t) =
      ((recipAlpha x t : ℝ) +
        (recipBeta x t : ℝ) * (streamVal x - (recipPrefixRat x t : ℝ))) / 2 := by
  obtain ⟨hbound, havg⟩ := recipHalfStream_certificate hx hx_mem t
  rw [recipHalfStream, streamVal_diffDigit hbound havg, streamVal_recipProdStream hx hx_mem t]

private theorem abs_recipTaylor_remainder_le {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) :
    (2 : ℝ) ^ t * |((recipAlpha x t : ℝ) +
        (recipBeta x t : ℝ) * (streamVal x - (recipPrefixRat x t : ℝ))) -
        1 / (64 * streamVal x)| ≤ 1 / 128 := by
  set x₀ : ℝ := (recipPrefixRat x t : ℝ)
  set xVal : ℝ := streamVal x
  set e : ℝ := xVal - x₀
  have hx₀_mem := recipPrefixRat_mem_Icc hx hx_mem t
  have hx₀_pos : 0 < x₀ := by linarith [hx₀_mem.1]
  have hxVal_pos : 0 < xVal := by linarith [hx_mem.1]
  have hα_eq : (recipAlpha x t : ℝ) = 1 / (64 * x₀) := by simp [recipAlpha, x₀]
  have hβ_eq : (recipBeta x t : ℝ) = -1 / (64 * x₀ ^ 2) := by simp [recipBeta, x₀]
  have halg : (1 / (64 * x₀) + (-1 / (64 * x₀ ^ 2)) * e) - 1 / (64 * xVal) =
      -(e ^ 2 / (64 * x₀ ^ 2 * xVal)) := by
    dsimp only [e]
    field_simp; ring
  rw [hα_eq, hβ_eq, halg, abs_neg, abs_div, abs_of_nonneg (sq_nonneg e),
    abs_of_pos (by positivity : 0 < 64 * x₀ ^ 2 * xVal)]
  have he' : (2 : ℝ) ^ recipCutoff t * |e| ≤ 6 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    simpa only [e, xVal, x₀, recipPrefixRat_cast] using
      abs_streamVal_sub_streamPrefix_le hx (recipCutoff t)
  have hk : (2 : ℝ) ^ (t + 13) ≤ ((2 : ℝ) ^ recipCutoff t) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold recipCutoff; omega)
  have hnum : (2 : ℝ) ^ t * e ^ 2 * 2 ^ 13 ≤ 36 := by
    calc (2 : ℝ) ^ t * e ^ 2 * 2 ^ 13 = 2 ^ (t + 13) * |e| ^ 2 := by rw [sq_abs, pow_add]; ring
      _ ≤ ((2 : ℝ) ^ recipCutoff t * |e|) ^ 2 := by rw [mul_pow]; gcongr
      _ ≤ 6 ^ 2 := by gcongr
      _ = 36 := by norm_num
  have hx₀_sq : (3 / 16 : ℝ) ^ 2 ≤ x₀ ^ 2 := pow_le_pow_left₀ (by norm_num) hx₀_mem.1 2
  have hden : (9 / 16 : ℝ) ≤ 64 * x₀ ^ 2 * xVal := by nlinarith [hx_mem.1]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 10.5 (early-word scaled reciprocal)** [OpenAI2026LogSpace, Lemma 10.5]: for any
signed-digit stream `x` with `streamVal x ∈ [1 / 4, 1]`, `recip64Approx x` approximates
`1 / (64 * streamVal x)` within scaled error `< 2`. -/
theorem recip64Approx_isScaledApprox {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) :
    IsScaledApprox (1 / (64 * streamVal x)) (recip64Approx x) := by
  intro t
  unfold recip64Approx
  set A := shiftClipApprox 1 (recipHalfStream x t) (t + 3)
  set T : ℝ := (recipAlpha x t : ℝ) +
    (recipBeta x t : ℝ) * (streamVal x - (recipPrefixRat x t : ℝ))
  have hhalf := recipHalfStream_isSignedStream hx hx_mem t
  have hsc := shiftClipApprox_isScaledApprox 1 hhalf (t + 3)
  have hT_bound : |T| ≤ 1 := by
    have hα_le := abs_recipAlpha_cast_le hx hx_mem t
    have hp_le : |(recipBeta x t : ℝ) * (streamVal x - (recipPrefixRat x t : ℝ))| ≤ 3 / 64 := by
      rw [recipPrefixRat_cast, ← streamVal_suffixStream hx]
      exact abs_recipProdVal_le hx hx_mem t
    linarith [abs_add_le (recipAlpha x t : ℝ)
      ((recipBeta x t : ℝ) * (streamVal x - (recipPrefixRat x t : ℝ)))]
  have hclip_eq : shiftClipVal 1 (streamVal (recipHalfStream x t)) = T := by
    rw [streamVal_recipHalfStream hx hx_mem t]
    unfold shiftClipVal
    have h2 : (2 : ℝ) ^ (1 : ℤ) * (T / 2) = T := by norm_num; ring
    rw [h2, min_eq_right (le_of_abs_le hT_bound), max_eq_right (neg_le_of_abs_le hT_bound)]
  rw [hclip_eq] at hsc
  have hfl := abs_ediv_sub_div_lt_one A (by decide : (0 : ℤ) < 8)
  push_cast at hfl
  have hsc' := abs_lt.mp ((by ring : (2 : ℝ) ^ (t + 3) = 8 * (2 : ℝ) ^ t) ▸ hsc)
  have hA_err : |(A : ℝ) / 8 - (2 : ℝ) ^ t * T| < 1 / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hrem : |(2 : ℝ) ^ t * T - (2 : ℝ) ^ t * (1 / (64 * streamVal x))| ≤ 1 / 128 := by
    simpa only [T, ← mul_sub, abs_mul, abs_of_pos (pow_pos (zero_lt_two : (0 : ℝ) < 2) t)] using
      abs_recipTaylor_remainder_le hx hx_mem t
  linarith [abs_sub_le ((A / 8 : ℤ) : ℝ) ((A : ℝ) / 8) ((2 : ℝ) ^ t * T),
    abs_sub_le ((A / 8 : ℤ) : ℝ) ((2 : ℝ) ^ t * T) ((2 : ℝ) ^ t * (1 / (64 * streamVal x)))]

/-- The target value `1 / (64 * streamVal x)` of `recip64Stream` is bounded by `1`. -/
private theorem abs_one_div_sixtyfour_mul_le_one {x : ℕ → ℤ}
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) :
    |1 / (64 * streamVal x)| ≤ 1 := by
  have hx_pos : 0 < streamVal x := by linarith [hx_mem.1]
  rw [abs_of_pos (by positivity)]
  have hden : (16 : ℝ) ≤ 64 * streamVal x := by linarith [hx_mem.1]
  exact (one_div_le_one_div_of_le (by norm_num) hden).trans (by norm_num)

theorem recip64Stream_isSignedStream {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) :
    IsSignedStream (recip64Stream x) :=
  diffDigit_isSignedStream (abs_one_div_sixtyfour_mul_le_one hx_mem)
    (recip64Approx_isScaledApprox hx hx_mem)

theorem streamVal_recip64Stream {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) :
    streamVal (recip64Stream x) = 1 / (64 * streamVal x) :=
  streamVal_diffDigit (abs_one_div_sixtyfour_mul_le_one hx_mem)
    (recip64Approx_isScaledApprox hx hx_mem)

theorem recip64Approx_emod_eq (x : ℕ → ℤ) (t q : ℕ) :
    recip64Approx x t % (2 : ℤ) ^ q =
      (shiftClipApprox 1 (recipHalfStream x t) (t + 3) % (2 : ℤ) ^ (q + 3)) / 8 :=
  ediv_two_pow_emod_eq (shiftClipApprox 1 (recipHalfStream x t) (t + 3)) q 3

end EarlyWordReciprocal

end Cslib.SignedDigitStream
