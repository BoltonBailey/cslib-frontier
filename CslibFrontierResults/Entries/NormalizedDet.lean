/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet
import CslibFrontier.Algorithms.LatticeReduction.NormalizedDet

/-!
# Collected results: normalized determinants of lattices (Paper 4 Definition 1.1(a), Lemma 2.4)
-/

register_result "lattice-normalized-det-lemma-2-4" where
  title := "Normalized determinant bounds: Minkowski, dual, and Gram–Schmidt inequalities"
  topic := "cryptography"
  sources := [
    { paper := AnthropicLattices2026P04,
      theorem := "Definition 1.1(a) and Lemma 2.4(a), (c), (d)",
      locator := "Section 1.1, pp. 1–2 (Definition 1.1(a)); Section 2.1, p. 8 (Siegel/LLL \
        reduced); Section 2.2, p. 9 (Lemma 2.4)" }
  ]
  theorems := [
    Cslib.ForMathlib.ZLattice.minNormalizedDet_le_minimum,
    Cslib.ForMathlib.ZLattice.minimum_div_sqrt_finrank_le_minNormalizedDet,
    Cslib.ForMathlib.ZLattice.minNormalizedDet_le_minNormalizedDet_map,
    Cslib.ForMathlib.ZLattice.latticeDet_inf_orthogonal_le_mul,
    Cslib.ForMathlib.ZLattice.minNormalizedDet_dualSubmodule_eq_inv,
    Cslib.ForMathlib.ZLattice.iInf_norm_gramSchmidt_le_minNormalizedDet
  ]
  corollaries := [
    ZLattice.rpow_mul_minNormalizedDet_le_norm_gramSchmidt,
    ZLattice.norm_zero_le_mul_minNormalizedDet
  ]
  review := .agentReviewed
  reviewNote := "Verified against AnthropicLattices2026P04 (commit \
    6bb031d7ecd6f25331359cd20e5d4333f389da9b, 04-pke-from-gapsvp-classical.pdf, SHA-256 \
    a3722f255c79b4c4e604e0e5ec00971e133239b9bf83c14ed4bf6beb1bb38968, §1.1 Def. 1.1(a)–(b) \
    pp. 1–2, §2.1 pp. 7–8, §2.2 Lemma 2.4(a)–(d) & eq. (2.1) p. 9, Lemma 2.5 p. 10) by \
    independent 6-point check w5-verifier at 1775e5684c96e60c621d8d6799b6c7262d3193d8: \
    https://github.com/cslib-community/cslib-frontier/pull/16775#issuecomment-7748499381 \
    (2026-12-15 UTC; 0 human reviews)."
  scope := "Formalizes Definition 1.1(a) (latticeDet, normalizedDet, minNormalizedDet) and \
    Lemma 2.4(a), (c), (d) over real inner product spaces. Lemma 2.4(a) covers \
    λ₁(L)/√(rk L) ≤ nd_min(L) ≤ λ₁(L) and monotonicity nd_min(L) ≤ nd_min(P L) under linear maps \
    norm-nondecreasing on span ℝ L (generalized beyond Pᵀ P ⪰ I and omitting \
    [FiniteDimensional ℝ E] / [DiscreteTopology L] in minNormalizedDet_le_minimum and *_map). \
    Lemma 2.4(c) (latticeDet_inf_orthogonal_le_mul, minNormalizedDet_dualSubmodule_eq_inv) is \
    restricted to full-rank discrete lattices [DiscreteTopology Γ] [IsZLattice ℝ Γ] (with \
    [FiniteDimensional ℝ E] [Nontrivial E] on the dual inverse) because Mathlib's dualSubmodule \
    is ambient in E. Lemma 2.4(d) covers ⨅ i, ‖b*ᵢ‖ ≤ nd_min(L) (for [NeZero r]) and, as a \
    cross-module corollary in Algorithms.LatticeReduction.NormalizedDet, \
    2^(-(r-1)/4) * nd_min(L) ≤ ‖b*ᵢ‖ under Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) \
    (3/4-LLL-reduced bases, which imply Paper 4 §2.1 p. 8 Siegel-reduced bases). Companion \
    corollary norm_zero_le_mul_minNormalizedDet combines Lemma 2.4(a) with LLL Proposition (1.11) \
    (IsReduced.norm_le_sqrt_two_pow_mul). Documented boundary convention: normalizedDet U = 1 when \
    finrank ℤ U = 0 (excluded from minNormalizedDet via U ≠ ⊥). Lemma 2.4(b) (tensor products) \
    and Lemma 2.5 (2^{O(n)} algorithm) are omitted and remain open under #16720."
