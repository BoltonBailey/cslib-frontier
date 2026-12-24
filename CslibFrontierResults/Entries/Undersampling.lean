/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.Undersampling

/-!
# The error of sampling too slowly
-/

register_result "undersampling-error" where
  title := "Aliasing and the error of the sampling series below the Nyquist rate"
  topic := "signal processing"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Exercise 8.13 (The Error Due to Sub-Nyquist Sampling), part (ii), the first \
        identity of part (iii), and part (iv)",
      locator := "Ch. 8, §8.9, pp. 164-165" }
  ]
  theorems := [
    Cslib.SamplingTheorem.hasSum_sample_mul_sinc_aliasFreq,
    Cslib.SamplingTheorem.hasSum_sample_mul_sinc_tsum,
    Cslib.SamplingTheorem.norm_sub_tsum_sample_mul_sinc_le
  ]
  corollaries := [
    Cslib.SamplingTheorem.summable_norm_sample_sq,
    Cslib.SamplingTheorem.exists_norm_sub_tsum_sample_mul_sinc_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-75 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statements at \
    5f738b58b29b0446799069b83b7c4e0d5ef39c0a, unchanged at \
    09163d42d9cc8eb88a1eabef683831fcabf24925, on 2026-12-23 against Lapidoth, A Foundation in \
    Digital Communication, 2nd ed., printed pp. 164-165 (Exercise 8.13) and Section 6.4 \
    (Definition 6.4.1 and Propositions 6.4.5-6.4.6). Accepted deviations: an integrable spectrum \
    with square-summable samples in place of finite energy and a bounded band, the sum over bands \
    in part (iii) written as one integral, the sign of the summation index, and unconditional \
    sums. The corollaries were reviewed as original statements, without a source. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21744#issuecomment-8021197878"
  scope := "The signal x is the inverse Fourier transform of an integrable complex spectrum X, \
    and T > 0 is the sampling period. The samples x(nT) are assumed to be square summable; this \
    is proved for a square-integrable X that vanishes at almost every frequency above some W, \
    with no relation between W and T, which is the source's hypothesis. At every time t, the sum \
    over the integers n of x(nT) sinc(pi (t/T - n)), with sinc u = sin u / u, is the integral \
    over |f| <= 1/(2T) of exp(2 pi i f t) times the sum over the integers m of X(f + m/T). It \
    differs from x(t) by at most twice the integral of |X| over |f| > 1/(2T). The \
    series is also the integral over all f of exp(2 pi i a(f) t) X(f), where a(f) = f - \
    round(f T)/T is the alias of f; the source writes this as a sum over the bands of width 1/T, \
    in the first identity of part (iii). All sums over n converge unconditionally. Not in the \
    source: the weaker hypothesis and, for every T, a signal with a nonzero bound that attains it \
    at some time. Part (i) and the second identity of part (iii) are steps of the source's proof \
    and are not stated separately. Noise and quantization are not included."
