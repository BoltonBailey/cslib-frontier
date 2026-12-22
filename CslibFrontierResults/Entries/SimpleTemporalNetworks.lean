/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork

/-! # Path consistency decides simple temporal networks -/

register_result "dechter-meiri-pearl-stp-consistency" where
  title := "A simple temporal network is consistent iff path consistency closes its matrix \
    (after Dechter, Meiri and Pearl 1991)"
  topic := "graph algorithms"
  sources := [
    { paper := DechterMeiriPearl1991,
      theorem := "Theorem 3.1, with the Floyd-Warshall consistency test",
      locator := "Section 3: Theorem 3.1, p. 69; the test in the paragraph before Fig. 4, p. 72; \
        Section 5: Theorem 5.2, p. 77" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_iff_close_eq_inr
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.exists_isWalk_walkWeight_neg_of_close_eq_inl,
    Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_schedule
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by an agent, not a human review: \
    frontier-stn-delta-18139 (SamuelSchlesinger's account), 2026-12-19, at commit \
    46cb51bb287c596db499799a407128f1d31f2e50, recorded on #18139 \
    (https://github.com/cslib-community/cslib-frontier/pull/18139#issuecomment-7862749580). It \
    read Theorem 3.1 and Corollary 3.2 (p. 69), the consistency test and Fig. 4 (p. 72) and \
    Theorem 5.2 (p. 77), and did not build the code. An earlier check by a non-author agent of \
    the authoring fleet, Claude (Fable 5.2), on 2026-12-18 at commit a27a9fe625 read the same \
    passages in the R-113-L reprint of Artificial Intelligence 49 (1991) 61-95."
  scope := "Theorem 3.1 is credited in the source to Shostak, to Liao and Wong, and to Leiserson \
    and Saxe. Distance matrices over WithTop G for a linearly ordered cancellative commutative \
    monoid G (the source uses the reals; the certificates need no cancellation), with a schedule \
    as a feasible potential of the distance graph. Path consistency runs Floyd-Warshall rounds \
    through a list of pivots containing every time-point, in any order and possibly repeated, \
    and stops before the round through the first pivot whose current diagonal entry is negative; \
    the diagonal is never reset to 0, so negative self-loops are handled. There is no reference \
    time-point: each time-point is read off at 0 or at the least entry into it, in the role of \
    the source's scenario S1 (Corollary 3.2) for the network extended by a fresh reference \
    point; that correspondence is not proved. Both answers are certified: a stop yields a \
    negative closed walk of the original distance graph, and a closed matrix a schedule. No \
    running-time claim."
