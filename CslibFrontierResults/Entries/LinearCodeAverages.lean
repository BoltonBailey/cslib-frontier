/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.RandomLinear
import CslibFrontier.Probability.Coding.SymmetricChannel

/-!
# Averages over linear codes
-/

register_result "linear-code-average-error-ball" where
  title := "Average decoding error of linear codes on a Hamming ball"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemmas 4.15 and 4.16",
      locator := "Ch. 4, §4.7, pp. 115–117" }
  ]
  theorems := [Cslib.Code.sum_linearCodes_toOuterMeasure_div_le]
  corollaries := [Cslib.Code.card_filter_linearCodes_div_le]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-125, non-author, separate \
    context; not human review) at 54fe27bedf, against Roth 2006 (DOI \
    10.1017/CBO9780511808968): pp. 115–117 (Lemmas 4.15 and 4.16 with proofs). \
    Deviations: joint probability with the factor μ(wt ≤ t) instead of Roth's \
    conditional probability; constant (q^k − 1) V_q(n, t) / q^n with ≤, which implies \
    Roth's strict q^(k−n) V_q(n, t); the event (some nonzero codeword u with wt(e − u) ≤ \
    wt e) contains every nearest-codeword decoding error; Lemma 4.15 is derived from \
    4.16 at a point mass; the average is 0 by convention when k > n. Later commits leave \
    the statements unchanged. \
    https://github.com/cslib-community/cslib-frontier/pull/22425#issuecomment-8065887711"
  scope := "For any noise law μ on Fⁿ, radius t and dimension k, the average over all linear [n, \
    k] codes C of the probability that the error has weight at most t and some nonzero \
    codeword u satisfies wt(e − u) ≤ wt(e) is at most μ(wt ≤ t) · (q^k − 1) V_q(n, t) / \
    q^n. This event contains every nearest-codeword decoding error with any \
    tie-breaking. Roth states the bound conditioned on wt(e) ≤ t, with the weaker \
    constant q^(k−n) V_q(n, t). The corollary is Lemma 4.15 (p. 115), stated as the \
    fraction of codes misled by a fixed error of weight at most t."

register_result "shannon-linear-codes-average" where
  title := "Shannon coding theorem for the q-ary symmetric channel, averaged over linear codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.17 and Corollary 4.18",
      locator := "Ch. 4, §4.7, pp. 117–118" }
  ]
  theorems := [Cslib.Code.sum_linearCodes_qaryNoise_div_lt,
    Cslib.Code.card_filter_linearCodes_qaryNoise_lt]
  corollaries := [Cslib.Code.memorylessError_qarySymmetric_le]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-125, non-author, separate \
    context; not human review) at 54fe27bedf, against Roth 2006 (DOI \
    10.1017/CBO9780511808968): pp. 117–118 (Theorem 4.17, Corollary 4.18 and proofs), \
    with pp. 115–117 for P_err. Deviations: the averaged quantity is a code-only noise \
    event that bounds P_err(C) for every injective encoder and nearest decoder; no \
    factor 2; k ≤ rn instead of k = nR; p = 0 admitted, where qaryInnerExponent is 1 − r \
    and the left side is 0; n = 0 admitted; Corollary 4.18 for every ρ > 0. Later \
    commits leave the statements unchanged. \
    https://github.com/cslib-community/cslib-frontier/pull/22425#issuecomment-8065888167"
  scope := "For 0 ≤ p < 1 − 1/q, r < 1 − H_q(p) and k ≤ rn, the average over all linear [n, k] \
    codes of the probability of noise that can mislead a nearest-codeword decoder is \
    below q^(−n E_q(p, r)); Roth's bound is 2 q^(−n E_q(p, r)) for k = nr and p > 0; at \
    p = 0 the left side is 0 and E_q is 1 − r. For every ρ > 0, fewer than a fraction ρ \
    of the codes have that probability at least q^(−n E_q(p, r)) / ρ; Roth states ρ ∈ \
    (0, 1] with the factor 2. The corollary bounds the decoding error of every message, \
    for every injective encoder into the code and every nearest decoder, by that noise \
    probability."
