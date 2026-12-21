/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofConvexity

/-!
# Collected results: Rademacher's Phragmén–Lindelöf strip convexity
-/

register_result "phragmen-lindelof-convexity" where
  title := "Rademacher's Phragmen-Lindelof convexity theorem on vertical strips"
  topic := "complex analysis"
  sources := [
    { paper := Rademacher1959,
      theorem := "§§2–4, Theorems 1, 2, and 2a (eqs. (2.1)–(2.33), (3.1)–(3.4), (4.1)–(4.7))",
      locator := "Math. Z. 72 (1959), pp. 192–197 (PDF pp. 2–7)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.rademacher_strip_interpolant,
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow,
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth,
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_lt
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (agent review, not human review; 0 \
    human reviews): codex-source-19042-r2 SOURCE PASS at commit \
    ebfedaf1f02a1487f5d05f16f3288c6f9bbd0def \
    (https://github.com/cslib-community/cslib-frontier/pull/19338#pullrequestreview-6435010792), \
    verifying the standalone strip layer delta against the outside-fleet audit at commit \
    54e888a5aa9b8668dbf77a6aef9eb46bffdef3aa \
    (https://github.com/cslib-community/cslib-frontier/pull/19042#pullrequestreview-6429416585), \
    alongside the independent agent 6-point primary-source check PASS (Gemini, separate fresh \
    non-author context up-src-19338, 2026-12-21 UTC) at commit \
    2ba60227db8742b183400cb506517ad9f6377f4d against GDZ PDF PPN266833020_0072 (SHA-256 \
    4a665740901fa6534818e9428d5dc54748f95910969e9074a099bee1eb7ecad6, printed pp. 192–197 / \
    PDF pp. 2–7; §5 Lemmas 1–3 and §§6–8 out of scope): \
    https://github.com/cslib-community/cslib-frontier/pull/19338#issuecomment-7899522674"
  scope := "Formalizes Theorem 1 (strip interpolant φ for γ ≤ δ with |φ(a+it)| = \
    |Q+a+it|^γ, |φ(b+it)| = |Q+b+it|^δ, |Q+s|^L(σ) ≤ |φ(s)|, and logarithmic exponent growth; \
    Rademacher §2 calls φ regular analytic on the closed strip a ≤ s.re ≤ b, whereas Lean's \
    DiffContOnCl proves analyticity on the open strip {s : ℂ | a < s.re ∧ s.re < b} and \
    continuity on the closed strip a ≤ s.re ≤ b), Theorem 2 (β ≤ α convexity bound under \
    Mathlib's c < π / (b - a) double-exponential growth or its narrower quadratic-exponential \
    growth wrapper), and Theorem 2a (α < β with explicit factor \
    M_Q^2 = (max (((Q + a) / (Q + b)) ^ α) (((Q + b) / (Q + a)) ^ β)) ^ 2, eq. (4.3); \
    auxiliary monotonicity/limit eq. (4.4) not separately formalized). \
    Uses the one-sided zero-right-boundary helper `exists_strip_harmonic_holomorphic_extension` \
    in StripPoissonExtension.lean (eqs. (2.4)–(2.7) and (2.51)–(2.53) specialized to zero on \
    Re z = 1 under continuous bounded derivative and logarithmic vertical growth on Re z = 0)."
