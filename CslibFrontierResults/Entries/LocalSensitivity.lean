/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.LocalSensitivity

/-!
# Collected results: local sensitivity, Propose-Test-Release, and stability-based mechanisms
-/

register_result "vadhan2016-local-sensitivity-and-stability" where
  title := "Local sensitivity lower bound, Propose-Test-Release, releasing stable values, and \
    stability-based mode"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 3 Proposition 3.1, Section 3.2 Proposition 3.2, and Section 3.3 \
        Propositions 3.3–3.4",
      locator := "August 9, 2016 tutorial manuscript, §§3, 3.2–3.3, printed pp. 20–24 \
        (PDF pp. 21–25)" }
  ]
  theorems := [
    Cslib.Privacy.DifferentiallyPrivate.localSensitivity_pair_lower_bound,
    Cslib.Privacy.DifferentiallyPrivate.localSensitivity_lower_bound,
    Cslib.Privacy.differentiallyPrivate_proposeTestRelease,
    Cslib.Privacy.differentiallyPrivate_stableValueMechanism,
    Cslib.Privacy.exists_differentiallyPrivate_mode
  ]
  corollaries := [
    Cslib.Privacy.proposeTestRelease_toOuterMeasure_none_le,
    Cslib.Privacy.stableValueMechanism_toOuterMeasure_some_ge,
    Cslib.Privacy.stableValueMechanism_mode_accuracy
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-20468 at commit 06aae2b9c4b4b6367a0d7c0a9700329bd7a6db62 on PR #20468 \
    (https://github.com/cslib-community/cslib-frontier/pull/20468#issuecomment-7965859300; \
    not human review): SOURCE PASS against Salil Vadhan, The Complexity of Differential Privacy, \
    August 9, 2016 tutorial manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §3 printed pp. 20–21 / \
    PDF pp. 21–22 Proposition 3.1, §3.2 printed pp. 22–23 / PDF pp. 23–24 Proposition 3.2, and \
    §3.3 printed pp. 23–24 / PDF pp. 24–25 Propositions 3.3–3.4), opening LocalSensitivityAt, \
    localSensitivity, Cslib.Hamming.distToProperty, proposeTestRelease, stableValueMechanism, \
    IsMode, DifferentiallyPrivate, Sensitivity, HammingAdjacent, rowCount, discreteLaplace, and \
    addNoise; Springer 2017 published pagination not inspected."
  scope := "Ideal discrete PMF mechanisms (no sampling or runtime bounds). For Proposition 3.1, \
    localSensitivity_pair_lower_bound holds on arbitrary (D, Adj) and arbitrary ε : ℝ, δ : ℝ≥0∞, \
    and localSensitivity_lower_bound adds [Finite D] and hrefl : Adj x x; both prove the sharper \
    (exp ε + δ) / (1 + exp ε) bound (which for 0 ≤ ε equals (1 + exp (-ε) · δ) / (1 + exp (-ε)) \
    ≤ (1 + δ) / (1 + exp (-ε))). Propositions 3.2–3.4 are discrete-Laplace PMF analogues of \
    Vadhan's continuous Lap mechanisms under HammingAdjacent ([Fintype ι] [DecidableEq X], \
    arbitrary possibly infinite universe X), requiring strict ε > 0, δ > 0 (and β > 0 for PTR) \
    rather than the manuscript's informal ≥ 0 and using Cslib.Hamming.distToProperty on nonempty \
    bad sets so globally bounded sensitivity or constant queries bypass abort cleanly. \
    proposeTestRelease restricts queries to integer-valued q : (ι → X) → ℤ returning \
    PMF (Option ℤ), and proposeTestRelease_toOuterMeasure_none_le proves the non-abort probability \
    bound (not additive error of the released value). exists_differentiallyPrivate_mode requires \
    [Nonempty X] (and [DecidableEq X]), maps none to an arbitrary default element to return PMF X, \
    and uses the ceiling gap 4 * ⌈Real.log (1 / δ) / ε⌉₊."
