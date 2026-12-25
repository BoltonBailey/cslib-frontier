/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.GaussianDetection

/-!
# Detecting signals in Gaussian noise
-/

register_result "gaussian-detection-error-probability" where
  title := "Detecting signals in Gaussian noise: the optimal decoder and bounds on its error \
    probability"
  topic := "information theory"
  sources := [
    { paper := Lapidoth2017,
      theorem := "(20.98): the optimal unconditional probability of error for two equally likely \
        vectors; \
        Proposition 21.6.1 (i), (ii): the optimal guessing rule for vectors in Gaussian noise; \
        (21.58)-(21.67): the union bound and a lower bound on the optimal probability of error",
      locator := "Ch. 20, §20.14, (20.98), p. 430; Ch. 21, \
        §21.6.2, Proposition 21.6.1, pp. 460-461; \
        §21.6.3-21.6.4, (21.58)-(21.67), pp. 462-464" }
  ]
  theorems := [
    Cslib.Probability.isBayesEstimator_gaussianObservation,
    Cslib.Probability.isBayesEstimator_of_norm_sub_le,
    Cslib.Probability.le_gaussianObservation_error,
    Cslib.Probability.gaussianObservation_error_le,
    Cslib.Probability.bayesRisk_gaussianObservation_le,
    Cslib.Probability.le_bayesRisk_gaussianObservation,
    Cslib.Probability.bayesRisk_gaussianObservation_bool
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-93 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statements at 27232a9c2ad23649cc6ed19031ee2dd7b7b8a170 \
    on 2026-12-24, which are the same at 08420b0c10ddaf3cd6d0b540372704560198c7b4, against the \
    second edition (Cambridge University Press), pp. 428-430 and 458-464, with the setup lines \
    on pp. 424 and 441, read as extracted text, with pp. 461-463 also viewed as page images. \
    Accepted deviations: deterministic tie-breaking, priors that need not sum to one, any \
    nonzero σ for the optimal decoder and any σ for nearest-neighbor decoders, and conditional \
    bounds without positive priors or a measurable decoder. See \
    https://github.com/cslib-community/cslib-frontier/pull/22079#issuecomment-8044512950. The \
    page numbers are those of the published edition. An agent outside the authoring fleet, \
    codex-sweep-gaussian-22079, also checked them, at 1e6447364466fe998c74ea41f5556606002d0061, \
    against the copy hosted by the author \
    (https://www.afidc.ethz.ch/A_Foundation_in_Digital_Communication/docs/afidc2.pdf), whose \
    printed pages are three higher in these sections: \
    https://github.com/cslib-community/cslib-frontier/pull/22079#issuecomment-8044707546. After \
    the conditional bounds were split and their distinctness hypotheses weakened, \
    fable-reviewer-93 rechecked le_gaussianObservation_error, gaussianObservation_error_le and \
    le_bayesRisk_gaussianObservation at 7d74b739155cc7651fade5840cce3af0fe6c7ae3 on 2026-12-24, \
    relying on its earlier reading of pp. 428-429 and 461-464: each hypothesis that two vectors \
    differ is that of Lemma 20.14.1 for the pair compared. Further accepted deviation: countably \
    many messages in the lower bound for one message. After that the bounds for one message were \
    changed to ask only that the decoder never picks a message with a smaller score than one \
    given message, and fable-reviewer-93 checked this at \
    f5bc4ba534210817ac7f56c6b2b1618fabe5e603 on 2026-12-24. See \
    https://github.com/cslib-community/cslib-frontier/pull/22079#issuecomment-8046017456"
  scope := "For finitely many messages with positive finite prior weights, and vectors in a \
    finite-dimensional real inner product space, in Gaussian noise of standard deviation |σ| in \
    every direction, where σ ≠ 0 for the optimal decoder, σ is any real number for \
    nearest-neighbor decoders, and σ > 0 for the bounds. A decoder that maximizes the logarithm \
    of the prior minus the squared distance over 2σ² has the smallest average risk among all \
    decoders, randomized or not; for equal priors, so does every nearest-neighbor decoder. If \
    the prior weights sum to one, this risk is the error probability; otherwise it is a weighted \
    sum of error probabilities, which can be larger than one. The source breaks ties uniformly \
    at random; here the decoder is deterministic and breaks ties by any measurable choice, so \
    the randomized rule of the source is not itself covered. For distinct vectors, the \
    conditional error probabilities and the average risk are at most the sums of the pairwise \
    terms of (21.58) and (21.59), and at least the terms of (21.63) for any choice of one other \
    message per message, which gives the maxima of (21.64) and (21.65). The forms for equal \
    priors, (21.60), (21.61), (21.66) and (21.67), are the case where the logarithms cancel, and \
    are not stated separately. The terms are written with the normal distribution function Φ(-x) \
    = Q(x). For two equally likely vectors, distinct or not, the smallest unconditional error \
    probability is exactly that of (20.98); its two conditional equalities are not stated. Each \
    lower bound asks only that the two vectors it compares are different, and for one sent \
    message it also holds for countably many messages. The upper bound for one message asks only \
    that its vector differs from the others. The conditional bounds hold for every decoder that \
    never picks a message with a smaller score than the compared message, for a lower bound, or \
    than the sent message, for the upper bound. They do not assume positive finite prior weights \
    or a measurable decoder; a message whose weight is zero or infinite then has the score term \
    log 0 = 0."

register_result "white-noise-detection-error-bounds" where
  title := "Error bounds for the correlation receiver in white Gaussian noise"
  topic := "information theory"
  sources := [
    { paper := Lapidoth2017,
      theorem := "(26.44) and (26.48): an upper and a lower bound on the conditional probability \
        of error, for signals in white Gaussian noise",
      locator := "Ch. 26, §26.6, (26.44), p. 633, and (26.48), p. 634, with the rule of §26.5, \
        Theorem 26.5.3 (i), p. 631" }
  ]
  theorems := [
    Cslib.IsWhiteNoise.le_correlationScore_error,
    Cslib.IsWhiteNoise.correlationScore_error_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-97 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statement, then one theorem with both bounds, at \
    f4c864a4e4644500112a4d53135eb049fe6a5596 on 2026-12-24 against the second edition (Cambridge \
    University Press), pp. 620-621, 631-634 and 603-604 as page images, and pp. 88-89, 462-463 \
    and 630 as extracted text. Accepted deviations: deterministic tie-breaking, a receiver that \
    need not be measurable, prior weights that need not be positive, finite or sum to one, no \
    separate assumption that the noise is stationary in law, and signals that only have to \
    differ from the sent one. See \
    https://github.com/cslib-community/cslib-frontier/pull/22085#issuecomment-8044788882. The \
    same reviewer rechecked the two theorems into which it was split, le_correlationScore_error \
    and correlationScore_error_le, at 2df15049345f1656aa93a066414d8a3156316954 on 2026-12-24, \
    relying on its earlier reading: the terms, the score and the noise model are unchanged, the \
    lower bound needs only the two compared signals to be bandlimited and different and holds \
    for any set of messages, and the upper bound needs only the sent signal to differ from the \
    others. After that the bounds were changed to ask only that the receiver never picks a \
    message with a smaller score than one given message, and fable-reviewer-97 checked this at \
    a3474991fa796ce923c873cc56662194f93752dc on 2026-12-24. See \
    https://github.com/cslib-community/cslib-frontier/pull/22085#issuecomment-8046018013"
  scope := "For finitely many integrable signals bandlimited to W, in white Gaussian noise whose \
    density is N0/2 > 0 at the frequencies up to W. Stationarity in law is not assumed \
    separately. The receiver picks any message with the largest score of Theorem 26.5.3 (i): the \
    logarithm of the prior, plus 2/N0 times the correlation with the signal minus half its \
    energy. If the signal of the sent message differs from the others, then the probability of a \
    wrong guess is at most the sum in (26.44). It is at least the term of every message whose \
    signal differs from that of the sent one, which gives the maximum in (26.48); this holds for \
    any set of messages, and only the two signals compared have to be bandlimited. The bounds \
    hold for every receiver that never picks a message with a smaller score than the compared \
    message, for a lower bound, or than the sent message, for the upper bound. The terms are \
    written with the normal distribution function Φ(-x) = Q(x). The source breaks ties uniformly \
    at random; here the receiver is a deterministic function of the waveform that breaks ties by \
    any choice, so the randomized rule of the source is not itself covered. The receiver need \
    not be measurable. The prior weights need not be positive, finite or sum to one; a message \
    whose weight is zero or infinite then has the score term log 0 = 0. That this receiver is \
    optimal among all receivers of the waveform, which is the claim of Theorem 26.5.3, is not \
    included, and neither are the bounds on the smallest error probability, (26.45) and (26.49)."
