/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.ConvolutionSamples

/-!
# Convolution from samples
-/

register_result "convolution-samples" where
  title := "The convolution of two band-limited signals from their samples"
  topic := "signal processing"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Theorem 8.5.1 (The Samples of a Convolution)",
      locator := "Ch. 8, §8.5, p. 156" }
  ]
  theorems := [
    Cslib.SamplingTheorem.hasSum_sample_mul_sample_sub
  ]
  corollaries := [
    Cslib.SamplingTheorem.hasSum_sample_mul_conj_of_add_le,
    Cslib.SamplingTheorem.exists_not_hasSum_sample_mul_conj
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-78 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statement at \
    3af6694c4e44978a4f9d5ccc8494d11ea3ad0ba9, unchanged at \
    5e1f26e0137ddd15240b0ab5b1ce1da7d8d66d8c, on 2026-12-24 against Lapidoth, A Foundation in \
    Digital Communication, 2nd ed., printed p. 156 (Theorem 8.5.1), p. 155 (Theorem 8.4.3 and \
    Note 8.4.4), p. 81 (Definition 6.4.1) and p. 84 (Proposition 6.4.5). Accepted deviations: the \
    spectral description of a bandlimited signal, two bandwidths, any sampling period and time, \
    and unconditional sums. The corollaries were reviewed as original statements, without a \
    source. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21767#issuecomment-8022962751"
  scope := "The signals x and y are the inverse Fourier transforms of square-integrable complex \
    spectra that vanish at almost every frequency above W and W' in absolute value, and T is the \
    sampling period. If W + W' <= 1/T, then at every time t the convolution of x and y is the sum \
    over the integers n of T x(nT) y(t - nT). The source has W = W' = 1/(2T) and t a multiple of \
    T. All sums converge unconditionally. Not in the source's theorem: the weaker condition, \
    under which one signal may be sampled below twice its bandwidth; the times between the \
    samples; the inner product of x and y under the same condition; and, whenever W and W' are \
    positive with W + W' > 1/T, two signals for which the formulas for the inner product and for \
    the convolution at time 0 fail. The equivalence of the source's definition of a bandlimited \
    signal with the one used here is not proved. Noise, quantization and finite sums are not \
    included."
