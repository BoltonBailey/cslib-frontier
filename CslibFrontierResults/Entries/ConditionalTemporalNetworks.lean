/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Propagation

/-! # Dynamic consistency of conditional simple temporal networks -/

register_result "hunsberger-posenato-cstn-dynamic-consistency" where
  title := "Three propagation rules characterize the dynamic consistency of a conditional simple \
    temporal network within a given horizon (after Hunsberger and Posenato 2018)"
  topic := "graph algorithms"
  sources := [
    { paper := HunsbergerPosenato2018Simpler,
      theorem := "Theorem 1",
      locator := "Section 4.2, p. 1329; Definitions 1-6, p. 1325, 9-18, pp. 1326-1327, and 19, \
        p. 1328; Table 1, p. 1326; Lemmas 2-4, p. 1327, and 6, p. 1328" },
    { paper := CairoCominRizzi2016,
      theorem := "The definition of pi-dynamic consistency (background)",
      locator := "Definitions 14-16 of the arXiv version, 1608.04132v4" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTN.isDynamicallyConsistent_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTN.IsDynamicallyConsistent.not_hasContradiction
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 2945e1873f0a4a91eb044ed2271a2cc27a23bf76, \
    recorded on #21571 \
    (https://github.com/cslib-community/cslib-frontier/pull/21571#issuecomment-8011493636). \
    It read Sections 1-4 of Hunsberger and Posenato (2018), Definitions 1-9 and 14-16 of \
    the arXiv version of Cairo, Comin and Rizzi (2016), and Lemmas 16 and 17 of Cairo et \
    al. (TIME 2017). It did not build the code."
  scope := "Theorem 1 of the source for a given horizon, and for what the rules derive. Dynamic \
    consistency is pi-dynamic consistency: an observation can be used at the time at which it is \
    made, and the strategy orders the observations made at one time. Finitely \
    many time-points, hence finitely many propositions, each with its own observation, and labels \
    on constraints only, as in the source. For two time-points and a label there is one bound, \
    instead of a set of constraints. All times are between 0 and the horizon. The source has no \
    horizon in its definition or in Theorem 1. Its algorithm (Algorithm 1, p. 1328) adds the \
    constraint 0 <= X <= M * n, for the largest absolute value M of a negative bound and the \
    number n of time-points, and the source cites a proof, for rational bounds, that the upper \
    limit keeps a consistent network consistent. That is not proved here. The lower limit does \
    matter: a network with a time-point that has to come before the one at 0 is not consistent \
    here. Bounds and times lie in any Archimedean linearly ordered commutative group, such as the \
    real numbers; the source has real times and assumes rational bounds. An example shows that \
    the rules are not complete without the Archimedean property. They are still sound then, also \
    for infinitely many time-points and countably many propositions. A strategy orders the \
    observations by any different natural numbers, where the source uses 1 to k. Soundness \
    follows Lemmas 2-4. Completeness uses the Spreading Lemma (Lemma 6) and an earliest-first \
    strategy like Algorithm 2 (p. 1329), but executes the time-points one by one and checks each \
    constraint directly instead of looking at negative loops. The existence of a greatest derived \
    bound is proved without termination of the algorithm. Algorithm 1 is not formalized, and \
    there is no claim about termination or running time."
