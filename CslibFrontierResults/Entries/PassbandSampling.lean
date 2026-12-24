/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.PassbandSampling

/-!
# The sampling theorem for passband signals
-/

register_result "passband-sampling" where
  title := "The sampling theorem for passband signals"
  topic := "signal processing"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Theorem 9.3.1 (The Sampling Theorem for Passband Signals); Theorem 7.7.12 (vi)",
      locator := "Ch. 9, §9.3, p. 172; Ch. 7, §7.7.3, p. 141" }
  ]
  theorems := [
    Cslib.SamplingTheorem.hasSum_baseband_mul_sinc,
    Cslib.SamplingTheorem.tendsto_integral_sub_sum_baseband_sq,
    Cslib.SamplingTheorem.hasSum_norm_baseband_sq,
    Cslib.SamplingTheorem.hasSum_baseband_mul_conj
  ]
  corollaries := [
    Cslib.SamplingTheorem.baseband_eq_convolution
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-80 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statements at \
    e6af9ab99b8bd4df926962df46f4d0ef8841cba7, unchanged at \
    d6229b8f2e6210410945915964df6e1a7c24c723, on 2026-12-24 against Lapidoth, A Foundation in \
    Digital Communication, 2nd ed., printed p. 172 (Theorem 9.3.1), pp. 140-141 (Theorem \
    7.7.12), pp. 137-139 (sections 7.7.2 and 7.7.3), p. 119 (Definition 7.6.1), p. 106 \
    (Definition 7.2.1) and p. 135 (Proposition 7.7.2). Accepted deviations: the spectral \
    description of a passband signal, any sampling period with W <= 1/T, any real carrier \
    frequency, unconditional sums, and a corollary that does not need a real signal. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21787#issuecomment-8024195889"
  scope := "The real signal x is the inverse Fourier transform of a square-integrable spectrum \
    that vanishes at almost every frequency f with | |f| - f0 | > W/2, where f0 is the carrier \
    frequency. Its baseband representation is the part of x at positive frequencies, with \
    every frequency lowered by f0. The four theorems are parts (i) to (iv) of the source's \
    theorem: x at every time, x in energy, the energy of x, and the inner product of two such \
    signals, from the samples of the baseband representation at the multiples of T. The source \
    has T = 1/W and 0 < W/2 < f0; here T is any real number with W <= 1/T, and f0 is any real \
    number. All sums converge unconditionally. The corollary is the source's (9.2), Theorem \
    7.7.12 (vi): the baseband representation is the output of an ideal low-pass filter with a \
    cutoff frequency from W/2 to 2 f0 - W/2, applied to x with every frequency lowered by f0; \
    such a cutoff exists only if W/2 <= f0, and x need not be real there. The equivalence of \
    the source's definition of a passband signal with the one used here is not proved. Noise, \
    quantization and filters that are not ideal are not included."
