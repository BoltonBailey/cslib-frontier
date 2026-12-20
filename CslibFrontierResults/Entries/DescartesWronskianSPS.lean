/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Polynomial.DescartesWronskianSPS

/-!
# Collected results: Wronskian–Rolle real-root bounds for sparse polynomial combinations
-/

register_result "kpt-wronskian-real-root-bound" where
  title := "Wronskian–Rolle bound on positive real roots of polynomial linear combinations"
  topic := "algebraic complexity"
  sources := [
    { paper := KoiranPortierTavenas2015,
      theorem := "Section 2, Theorem 8, eq. (2) (specialized to real polynomials on (0, ∞))",
      locator := "arXiv:1205.1015v3, Section 2, pp. 5–6" }
  ]
  theorems := [
    Cslib.ForMathlib.Polynomial.SPS.posRootsCard_linearComb_le_of_wronskian,
    Cslib.ForMathlib.Polynomial.SPS.posRootsCard_linearComb_le_of_linearIndependent
  ]
  corollaries := [
    Cslib.ForMathlib.Polynomial.SPS.polyWronskian_ne_zero,
    Cslib.ForMathlib.Polynomial.SPS.prefixWronskian_ne_zero
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against KoiranPortierTavenas2015 primary PDF arXiv:1205.1015v3 \
    (https://arxiv.org/pdf/1205.1015v3, SHA-256 f5b411f4, §2 Theorem 8 eq. (2) pp. 5–6) and Lean \
    declarations posRootsCard_linearComb_le_of_wronskian, \
    posRootsCard_linearComb_le_of_linearIndependent, polyWronskian_ne_zero, and \
    prefixWronskian_ne_zero. Confirmed faithful polynomial specialization on (0, ∞). JSC 2015 \
    journal pagination was not inspected directly."
  scope := "For real polynomials f : Fin k → ℝ[X] with nonvanishing prefix Wronskians (or \
    ℝ-linear independence) and any nonzero coefficient vector c : Fin k → ℝ, the number of \
    distinct positive real roots of ∑ i, c i • f i is at most \
    (k - 1) + k * ∑ j, posRootsCard (prefixWronskian f j), matching Theorem 8 eq. (2) of \
    Koiran–Portier–Tavenas (arXiv:1205.1015v3, pp. 5-6) specialized to real polynomials on \
    (0, ∞). The sharper Theorem 9 and Theorem 12 bounds (including root multiplicity) and \
    analytic-function generality are not formalized here (tracked in #13394)."
