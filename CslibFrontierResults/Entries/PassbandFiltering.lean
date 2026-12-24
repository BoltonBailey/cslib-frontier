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
# Filtering a passband signal by its complex samples
-/

register_result "passband-filtering" where
  title := "Filtering a passband signal by its complex samples"
  topic := "signal processing"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Proposition 7.7.11 (Baseband Representation of x_PB * h); Exercise 9.14 \
        (Complex Sampling and Filtering)",
      locator := "Ch. 7, §7.7.3, p. 140; Ch. 9, §9.4, p. 175 (Cambridge edition); pp. 141 and \
        176 of the author's PDF at ETH Zurich" }
  ]
  theorems := [
    Cslib.SamplingTheorem.baseband_fourier_mul,
    Cslib.SamplingTheorem.hasSum_basebandFilter_mul_baseband,
    Cslib.SamplingTheorem.hasSum_filter_mul_sinc
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-82 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statements at \
    354fa77eb1b35573f99d3e499c87aee2ff5a6dae, unchanged at \
    4b2a9cedc573452baa5e40ac5d83373c7c4f3047, on 2026-12-24 against Lapidoth, A Foundation in \
    Digital Communication, 2nd ed., printed p. 140 (Proposition 7.7.11), p. 132 (Definition \
    7.6.14), p. 175 (Exercise 9.14), pp. 138-141 (section 7.7.3) and pp. 170-171 (complex \
    sampling). Accepted deviations: the spectral description of a passband signal, any sampling \
    period with W <= 1/T, any real carrier frequency, unconditional sums, and the conclusions \
    of the proposition that are not stated. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21802#issuecomment-8025254549. \
    Outside the authoring fleet, coordinator-codex-edemaine (not human review) checked the \
    statements at dfbbd7b461e0b6ca368668e1c9e45c8ed46875d1 on 2026-12-24 against the author's \
    PDF at ETH Zurich, printed p. 133 (Definition 7.6.14), p. 141 (Proposition 7.7.11) and p. \
    176 (Exercise 9.14), and found that they correspond. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21802#issuecomment-8025544956"
  scope := "The input x is the inverse Fourier transform of a square-integrable spectrum that \
    vanishes at almost every frequency f with | |f| - f0 | > W/2. The filter has the impulse \
    response h; if h is not integrable, the first two theorems only say 0 = 0. The first theorem \
    is (7.79) of the source: the baseband representation of h * x is the convolution of the \
    baseband representations of h, cut to the band, and of x. The source has real x and h and 0 \
    < W/2 < f0; none of these is needed here. The other conclusions of the proposition are not \
    stated: that the convolution integral of h and x converges at every time, that h * x is a \
    real passband signal in the same band, and (7.80). The equivalence of the source's \
    definition of a passband signal with the one used here is not proved. The exercise asks how \
    the complex samples of h * x are related to those of x and of h cut to the band, for \
    integrable x; it has no printed answer. The second theorem answers it: they are T times the \
    convolution of the two sequences of samples, for any real T with W <= 1/T, where the source \
    has T = 1/W. The third theorem, for real x and h, rebuilds h * x at every time from this \
    convolution. All sums converge unconditionally, over infinitely many samples of the filter. \
    Filters with finitely many coefficients, noise and quantization are not included."
