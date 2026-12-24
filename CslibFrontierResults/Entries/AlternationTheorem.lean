/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.ChebyshevAlternation

/-!
# The alternation theorem
-/

register_result "alternation-theorem" where
  title := "The alternation theorem for weighted polynomial approximation"
  topic := "approximation theory"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Alternation Theorem",
      locator := "Ch. 7, §7.7, pp. 557-558" }
  ]
  theorems := [
    Cslib.ChebyshevApproximation.alternates_iff_forall_maxError_lt,
    Cslib.ChebyshevApproximation.existsUnique_alternates
  ]
  corollaries := [
    Cslib.ChebyshevApproximation.alternates_of_forall_maxError_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-86 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    statements at b0b451ff37bdf536666548175ad87a59ecdeea2c on 2026-12-24 against Oppenheim and \
    Schafer, Discrete-Time Signal Processing, 3rd ed., printed pp. 556-560 (the Alternation \
    Theorem is on pp. 557-558). Accepted deviations: at least r + 2 points in F, F compact, and \
    the added existence of a best polynomial. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21842#issuecomment-8027745821. \
    Outside the authoring fleet, reviewer-codex-edemaine (not human review) checked the \
    statements at 4b64e1a44012f91f7043ad38348995cfcfd39aba on 2026-12-24 against printed pp. \
    557-558 of the MIT OpenCourseWare copy (PDF pp. 580-581), and found that they match. \
    Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21842#issuecomment-8028696899"
  scope := "F is a compact set of real numbers with at least r + 2 points, and D and the \
    positive weight W are continuous on F. The first theorem is the Alternation Theorem of the \
    source: a polynomial P of degree at most r is the unique one with the least maximum of |W (D \
    - P)| on F if and only if this weighted error takes values of greatest absolute value, with \
    opposite values at neighbouring points, at r + 2 increasing points of F. As in the source, \
    neighbouring errors add up to 0, so for an exact fit they are both 0. The source asks for at \
    least r + 2 such points, which is the same. It states the theorem without proof and does not \
    say that F must have r + 2 points; with r + 1 points the best polynomial has error 0 and \
    cannot alternate. The source has a disjoint union of closed sets and takes the maximum on it \
    for granted; here F is compact. The second theorem adds that exactly one polynomial has an \
    alternating error, so that a best one exists, which the source takes for granted. The \
    corollary gives the alternation for any best polynomial, without assuming that it is the \
    only one, and for a weight that may be 0. The application to filters, where x is the cosine \
    of the frequency, and the Parks-McClellan algorithm are not included."
