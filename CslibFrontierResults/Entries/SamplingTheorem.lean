/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.SamplingTheorem

/-!
# The sampling theorem
-/

register_result "sampling-theorem" where
  title := "The sampling theorem for bandlimited signals of finite energy"
  topic := "signal processing"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Theorem 8.4.3 (L2-Sampling Theorem) with Note 8.4.4, and the case of \
        energy-limited signals of Theorem 8.4.5 (Pointwise Sampling Theorem)",
      locator := "Ch. 8, §8.4, pp. 155-156; bandlimited signals of finite energy, \
        (8.18)-(8.20), p. 152; the energy-limited case of Theorem 8.4.5, Exercise 8.12, p. 164" }
  ]
  theorems := [
    Cslib.SamplingTheorem.hasSum_sample_mul_sinc,
    Cslib.SamplingTheorem.tendsto_integral_norm_sub_sum_sq,
    Cslib.SamplingTheorem.hasSum_norm_sample_sq,
    Cslib.SamplingTheorem.hasSum_sample_mul_conj
  ]
  corollaries := [
    Cslib.SamplingTheorem.integral_norm_sub_sum_sq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-73 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statements at \
    b23654d52bdabf05ae95835d20835cff6eefd504 on 2026-12-23 against Lapidoth, A Foundation in \
    Digital Communication, 2nd ed., printed pp. 152, 155-156 and 164 (Section 8.4 and Exercise \
    8.12), pp. 80-84 (Definition 6.4.1 and Proposition 6.4.5) and p. 61 (the definition of sinc). \
    Accepted deviations: unconditional sums, the band condition at almost every frequency and \
    with 1/(2T), the sign of the summation index, a square-integrable spectrum in the pointwise \
    theorem, and signals described by (8.18)-(8.20), whose equivalence with Definition 6.4.1 is \
    not proved. The corollary was reviewed as an original statement, without a source. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21724#issuecomment-8020224886"
  scope := "The signal x is the inverse Fourier transform of a square-integrable complex \
    spectrum that vanishes at almost every frequency above 1/(2T), where T > 0 is the sampling \
    period; this is the source's description (8.18)-(8.20) of a signal of finite energy \
    bandlimited to W, with T <= 1/(2W) as in Note 8.4.4. At every time t, x(t) is the sum over \
    the integers n of x(nT) sinc(pi (t/T - n)), with sinc u = sin u / u. The energy of the \
    difference between x and the part of this series over a finite set of integers tends to zero \
    along all finite sets, and equals T times the energy of the samples outside the set; the \
    equality is not in the source. The energy of x is T times the sum of |x(nT)|^2, and the \
    inner product of two such signals is T times that of their samples. All sums converge \
    unconditionally, where the source sums from -L to L. The source's Theorem 8.4.5 needs only \
    an integrable spectrum; spectra that are integrable but not square integrable are not \
    covered. Sampling below this rate, noise and quantization are not included."
