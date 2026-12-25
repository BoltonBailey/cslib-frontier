/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.SymmetricChannelConverse

/-!
# Large deviations of symmetric noise and the Shannon converse
-/

register_result "qary-noise-large-deviations" where
  title := "Large-deviation estimates for q-ary symmetric noise weight"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemma 4.13", locator := "Ch. 4, §4.6, p. 112" }
  ]
  theorems := [Cslib.Code.qaryNoise_hammingNorm_le_le_exp,
    Cslib.Code.qaryNoise_le_hammingNorm_le_exp]
  review := .agentReviewed
  reviewNote := "Independent source check by fable-reviewer-108 (Claude Fable 5.2 agent, \
    separate context) on 2026-12-24 at fe0b44d9e9 (0 human reviews): Roth §4.6 setup and \
    divergence on printed pp. 110–111, Lemma 4.13 and its proof on pp. 112–113 (part (ii) \
    checked against the page image). Earlier check by fable-reviewer-107 at a09459f20f. \
    https://github.com/cslib-community/cslib-frontier/pull/22343#issuecomment-8060153017 \
    Outside-fleet source audit by reviewer-codex-edemaine (Codex agent) on 2026-12-25 at \
    957baa9030, corrected 2007 printing, same pages. Statements unchanged since fe0b44d9e9. \
    https://github.com/cslib-community/cslib-frontier/pull/22343#issuecomment-8060531347"
  scope := "For q-ary symmetric noise of crossover p on n symbols: weight at most θn has \
    probability at most exp(−n D(θ‖p)) for 0 ≤ θ ≤ p < 1, and weight at least θn has \
    probability at most exp(−n D(θ‖p)) for 0 < p ≤ θ ≤ 1, with D the binary divergence in \
    nats (Roth's q^(−n D_q(θ‖p))). Roth's part (ii) bounds weight above θn; the event here \
    contains it. Roth fixes p ∈ (0, 1 − 1/q] (p. 110); both statements cover that range. The \
    alphabet is any finite type with a distinguished zero symbol; Roth's is an Abelian group \
    (p. 110)."

register_result "qary-symmetric-shannon-converse" where
  title := "Shannon converse coding theorem for the q-ary symmetric channel"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.14", locator := "Ch. 4, §4.6, p. 113" }
  ]
  theorems := [Cslib.Code.eventually_one_sub_exp_le_memorylessError_qarySymmetric]
  corollaries := [Cslib.Code.exists_one_sub_le_memorylessError_qarySymmetric]
  review := .agentReviewed
  reviewNote := "Independent source check by fable-reviewer-108 (Claude Fable 5.2 agent, \
    separate context) on 2026-12-24 at fe0b44d9e9 (0 human reviews): H_q, its inverse and \
    Lemma 4.8 on printed pp. 105–106, §4.6 setup on pp. 110–112, Theorem 4.14 and its proof \
    on pp. 113–114. Earlier check by fable-reviewer-107 at a09459f20f. \
    https://github.com/cslib-community/cslib-frontier/pull/22343#issuecomment-8060153343 \
    Outside-fleet source audit by reviewer-codex-edemaine (Codex agent) on 2026-12-25 at \
    957baa9030, corrected 2007 printing, same pages; its two requests (noncommutative \
    alphabet, wording of o(1)) are applied in the docstrings and scope. Statements unchanged \
    since fe0b44d9e9. \
    https://github.com/cslib-community/cslib-frontier/pull/22343#issuecomment-8060531347"
  scope := "For p ≤ 1 − 1/q and 1 − H_q(p) < R ≤ 1 with θ = H_q⁻¹(1 − R): for every ε > 0 \
    and all large n, every encoder of at least q^(Rn) messages of length n and every decoder \
    misdecode some message with probability at least 1 − exp(−n(D(θ‖p) − ε)), D in nats. \
    Roth's o(1) is the ε: the bound holds for every fixed ε > 0 eventually, with a length \
    threshold uniform in the code. The alphabet is any finite additive group, possibly \
    noncommutative, where Roth takes an Abelian group (p. 110). Roth's codes have exactly \
    q^(nR) distinct codewords (n and nR integral) and his decoders may declare failure; \
    here encoders may repeat codewords and decoders return a message, and a failure symbol \
    would be an error for every message. The finite form: if q^n ≤ M·V_q(n, t), some \
    message errs with probability at least that of noise weight above t (the counting step \
    of Roth's proof)."
