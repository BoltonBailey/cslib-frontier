/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Gaussian.WhiteNoise

/-!
# White Gaussian noise
-/

register_result "integrals-of-gaussian-processes" where
  title := "Integrals of a Gaussian process are jointly Gaussian"
  topic := "probability"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Theorem 25.12.1 (Linear Functionals of a Gaussian SP Are Jointly Gaussian)",
      locator := "Ch. 25, §25.12, Theorem 25.12.1, p. 591" }
  ]
  theorems := [Cslib.ForMathlib.ProbabilityTheory.IsGaussianProcess.sumElim_integral]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    codex-white-noise-source-21598 at 40996c8416e563ee55f3d4b403efbb53dd715af9 on 2026-12-23, \
    against the author-hosted PDF of the second edition \
    (https://www.afidc.ethz.ch/A_Foundation_in_Digital_Communication/docs/afidc2.pdf), p. 594 \
    in its page numbers, which differ from the Cambridge page numbers of the locator: \
    https://github.com/cslib-community/cslib-frontier/pull/21598#issuecomment-8013606861. \
    Accepted deviations: stationarity replaced by bounded second moments, any \
    index space with an s-finite measure. Earlier check by fable-reviewer-65 \
    (Claude Fable 5.2, authoring fleet) at 6970a90afd against pp. 590-594 of the \
    Cambridge edition: \
    https://github.com/cslib-community/cslib-frontier/pull/21598#issuecomment-8013001547"
  scope := "For a jointly measurable real Gaussian process with bounded second moments, indexed \
    by any space with an s-finite measure. The source has a stationary process on the real line; \
    stationarity is not assumed here. The values of the process and its integrals against any \
    family of integrable weights form one Gaussian process. The functionals of the source, which \
    add finitely many values of the process to an integral, are finite linear combinations of \
    members of this family."

register_result "gaussian-process-with-power-spectral-density" where
  title := "Power spectral densities: existence of a Gaussian process, and the covariance of \
    integrals"
  topic := "probability"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Proposition 25.7.3: existence of a Gaussian process with a given power spectral \
        density, with the joint measurability that the text states without proof; Theorem \
        25.12.2 (ii), (25.93): the covariance of two integral functionals",
      locator := "Ch. 25, §25.7, Definition 25.7.2 and Proposition 25.7.3, pp. 571-572; §25.9, \
        p. 577, and §25.15.1, footnote 14, p. 603, for measurability; §25.12, Theorem 25.12.2, \
        pp. 593-594" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.exists_hasPowerSpectralDensity,
    Cslib.ForMathlib.ProbabilityTheory.HasPowerSpectralDensity.covariance_integral
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    codex-white-noise-source-21598 at 40996c8416e563ee55f3d4b403efbb53dd715af9 on 2026-12-23, \
    against the author-hosted PDF of the second edition \
    (https://www.afidc.ethz.ch/A_Foundation_in_Digital_Communication/docs/afidc2.pdf), \
    pp. 574-576 and 596-597 in its page numbers, \
    which differ from the Cambridge page numbers of the locator: \
    https://github.com/cslib-community/cslib-frontier/pull/21598#issuecomment-8013606861. \
    Accepted deviations: continuity of the autocovariance function and stationarity in law not \
    stated, joint measurability proved, a different proof of existence. Earlier check by \
    fable-reviewer-65 \
    (Claude Fable 5.2, authoring fleet) at 6970a90afd against pp. 571-573, 576-577, \
    590-594 and 603 of the Cambridge edition: \
    https://github.com/cslib-community/cslib-frontier/pull/21598#issuecomment-8013001547"
  scope := "A process with a power spectral density is a real wide-sense stationary process on \
    the line, with square-integrable values, whose autocovariance function is the inverse \
    Fourier transform of a nonnegative, even and integrable function. The existence theorem \
    gives a jointly measurable centered Gaussian process; that its autocovariance function is \
    continuous and that it is stationary in law are not stated. The covariance formula is for \
    jointly measurable processes with a power spectral density, Gaussian or not, and integrable \
    weights. The variance (25.91) is the case of equal weights; the other formulas of Theorem \
    25.12.2 are not included."

register_result "white-gaussian-noise" where
  title := "White Gaussian noise: existence and the law of its integrals against signals"
  topic := "probability"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Proposition 25.15.2 (i)-(iii) (Key Properties of White Gaussian Noise)",
      locator := "Ch. 25, §25.15.1, Definition 25.15.1 and Proposition 25.15.2, pp. 603-605" }
  ]
  theorems := [
    Cslib.IsWhiteNoise.isGaussianProcess_integral,
    Cslib.IsWhiteNoise.covariance_integral,
    Cslib.IsWhiteNoise.hasLaw_integral,
    Cslib.IsWhiteNoise.iIndepFun_integral
  ]
  corollaries := [
    Cslib.exists_isWhiteNoise,
    Cslib.IsWhiteNoise.sq_norm_div_variance_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    codex-white-noise-source-21598 at 40996c8416e563ee55f3d4b403efbb53dd715af9 on 2026-12-23, \
    against the author-hosted PDF of the second edition \
    (https://www.afidc.ethz.ch/A_Foundation_in_Digital_Communication/docs/afidc2.pdf), pp. 606-608 \
    in its page numbers, which differ from the Cambridge page numbers of the locator: \
    https://github.com/cslib-community/cslib-frontier/pull/21598#issuecomment-8013606861. \
    Accepted deviations: stationarity in law not stated, any index type, \
    parts (iv) and (v) not included. Earlier check by fable-reviewer-65 \
    (Claude Fable 5.2, authoring fleet) at 6970a90afd against pp. 88-90 and 603-606 \
    of the Cambridge edition: \
    https://github.com/cslib-community/cslib-frontier/pull/21598#issuecomment-8013001547"
  scope := "White noise is defined with respect to a bandwidth W, as in the source: a jointly \
    measurable centered Gaussian process on the real line with a power spectral density that is \
    N0/2 at the frequencies up to W. Stationarity in law is not a separate hypothesis and is not \
    stated. Its integrals against integrable signals are jointly Gaussian. For integrable \
    signals that are bandlimited to W the covariances are N0/2 times the inner products, so one \
    integral has the law N(0, N0/2 times the energy), and the integrals against pairwise \
    orthogonal signals are independent, for any index type. Parts (iv) and (v) of Proposition \
    25.15.2 are not included. The bound 2E/N0 for the squared magnitude of the filtered signal \
    over the variance of the filtered noise, for filters with a bandlimited impulse response, \
    combines these results with the matched filter bound that is registered as \
    matched-filter-orthonormal-pulses, and is not a numbered statement of the source. Existence, \
    for every N0 >= 0 and every W, follows from Proposition 25.7.3, as recalled after Definition \
    25.15.1, p. 603."
