/-
Copyright (c) 2026 Jiahao Zhang, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse

/-!
# Collected results: Hasse's bound
-/

register_result "hasse-bound-finite-fields" where
  title := "Hasse's bound over every finite field"
  topic := "algebraic geometry"
  sources := [
    { paper := ChahalSoomroTop2014, theorem := "Hasse inequality", locator := "Section 1, p. 1457" }
  ]
  theorems := [
    Cslib.ForMathlib.WeierstrassCurve.hasse_bound,
    Cslib.ForMathlib.WeierstrassCurve.abs_natCard_point_sub_le
  ]
  review := .agentReviewed
  reviewNote := "codex-hasse-scope-delta checked the 2014 version of record in PR #10743 \
    (review 6208191429)."
  scope := "For an elliptic Weierstrass curve over any finite field of cardinality q, the \
    number of rational points, including the point at infinity, differs from q + 1 by at most \
    2√q. The first theorem gives the equivalent squared integer inequality."

register_result "katz-lindell-hasse-bound-theorem-9-72" where
  title := "Hasse's bound over prime fields"
  topic := "algebraic geometry"
  sources := [
    { paper := KatzLindell2020, theorem := "Theorem 9.72", locator := "Section 9.3.4, p. 351" }
  ]
  theorems := [Cslib.ForMathlib.WeierstrassCurve.hasse_bound_zmod]
  review := .agentReviewed
  reviewNote := "codex-hasse-scope-delta checked the third edition of Katz–Lindell in PR #10743 \
    (review 6208191429)."
  scope := "For every prime p and elliptic Weierstrass curve over ZMod p, the rational point count \
    lies between p + 1 − 2√p and p + 1 + 2√p, with the point at infinity included. General \
    Weierstrass coordinates cover the small prime characteristics in the stated quantifier."
