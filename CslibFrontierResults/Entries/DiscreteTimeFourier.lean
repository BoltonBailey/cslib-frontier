/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.DiscreteTime

/-!
# The discrete-time Fourier transform: filtering and downsampling
-/

register_result "discrete-time-fourier-filtering" where
  title := "Filtering and downsampling under the discrete-time Fourier transform"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Eigenfunctions for linear time-invariant systems, the convolution theorem, and \
        sampling rate reduction by an integer factor",
      locator := "Ch. 2, §2.6.1, (2.103)-(2.104), p. 40; §2.9.6, (2.163)-(2.164), p. 60; Ch. 4, \
        §4.6.1, (4.77)-(4.78), p. 181" }
  ]
  theorems := [
    Cslib.DiscreteTime.convolution_tone,
    Cslib.DiscreteTime.dtft_convolution,
    Cslib.DiscreteTime.dtft_decimate,
    Cslib.DiscreteTime.dtft_decimate_of_bandLimited
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-56 (Claude Fable 5.2, authoring \
    fleet, not human review) checked all four statements at \
    cc58180032c6e640913ed3920d318fafc7382c72 on 2026-12-23 against Oppenheim and Schafer, \
    Discrete-Time Signal Processing, 3rd ed., MIT OpenCourseWare release, printed pp. 40, 48, \
    50, 60 and 180-181. Accepted deviations: frequency in cycles per sample, no stability \
    hypothesis for tones, shifts of the opposite sign, the largest band edge with the spectrum \
    written out, summable sequences only, and a direct proof of downsampling. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21248#issuecomment-7985366872"
  scope := "Signals are functions from the integers to the complex numbers, a filter is the \
    convolution with its impulse response, and the frequency f is in cycles per sample where \
    the source uses the angle 2 pi f. A complex exponential passes through a filter multiplied \
    by the transform of the impulse response. The source assumes a stable filter; the \
    statement needs no hypothesis because both sides are zero when the impulse response is not \
    summable. For summable sequences the transform of the convolution is the product of the \
    transforms, and the transform of every Mth sample is the average of M shifted copies of \
    the spectrum, with shifts i/M where the source has -i/M; the sums agree because the \
    spectrum has period one. If the spectrum vanishes for frequencies of absolute value from \
    1/(2M) to 1/2, one copy remains; the source allows any smaller band edge and says only \
    that aliasing is avoided. Summability is the source's sufficient condition for the \
    transform to exist (pp. 48 and 50). Square-summable sequences, the inverse transform, \
    upsampling and the relation to continuous-time signals are not included."
