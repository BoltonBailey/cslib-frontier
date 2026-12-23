/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Lattice.TensorProductLowRank

/-!
# Collected results: de Shalit–Parzanchevski Theorem 0.1 and corank-`≤ 3` duality
-/

register_result "deshalit-parzanchevski-low-rank" where
  title := "Low-rank and low-corank sublattice bounds for tensor products of Euclidean lattices"
  topic := "cryptography"
  sources := [
    { paper := deShalitParzanchevski2012,
      theorem := "Theorem 0.1, Lemma 1.3, and §1.5 corank-≤ 3 duality corollary",
      locator := "arXiv:1211.3454v1 (7 pp., printed = PDF pp.): §0 Theorem 0.1 eq. (0.3) (p. 1), \
        §1.4 Lemma 1.3 eq. (1.21) (pp. 4–5), and §1.5 eq. (1.32) (pp. 6–7)" }
  ]
  theorems := [
    Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_finrank_le_three,
    Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three
  ]
  corollaries := [
    Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_corank_le_three,
    Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_corank_le_three,
    Cslib.ForMathlib.ZLattice.two_mul_det_hadamard_fin_three
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source delta \
    check; 0 human reviews; not human review) on 2026-12-23 at commit aac324fae6 against \
    deShalitParzanchevski2012 (https://arxiv.org/pdf/1211.3454v1.pdf, 7 pp., printed = PDF pp. \
    1–7, SHA-256 ff3fc9793695e3ba9c056d017f6f6f0db20eb466699f37a53fef00fdbc611e6d: §0 Theorem 0.1 \
    eq. (0.3) p. 1, §1.4 Lemma 1.3 eq. (1.21) pp. 4–5, §1.5 eq. (1.32) pp. 6–7), building on prior \
    outside-authoring-fleet agent source check PASS by src-comm-19059 (SamuelSchlesinger) at \
    aa65dfc1d13343717ab8439ed18106700ba39e2d on 2026-12-20 \
    (https://github.com/cslib-community/cslib-frontier/pull/19059#issuecomment-7879544288; 0 human \
    reviews). Checked both rank-≤ 3 lattice tensor-product normalizedDet theorems, corank-≤ 3 \
    duality corollaries, and the weakened G.IsSymm ∨ H.IsSymm hypothesis in \
    two_mul_det_hadamard_fin_three (PR #20001) in \
    CslibFrontier.Foundations.Analysis.Lattice.TensorProductLowRank."
  scope := "Formalizes de Shalit and Parzanchevski Theorem 0.1 (eq. (0.3), p. 1) and its §1.5 \
    corank-≤ 3 duality corollary (eq. (1.32), pp. 6–7) for discrete Euclidean lattices L₁, L₂ \
    of arbitrary finite ranks, together with the general non-semistable extensions \
    nd_min L₁ * nd_min L₂ ≤ nd S and the 18-term 3 × 3 Hadamard Gram identity \
    (§1.4 Lemma 1.3 eq. (1.21), cleared of the factor 1 / 2 over any commutative ring whenever \
    G.IsSymm ∨ H.IsSymm). \
    In multiplicative slope coordinates nd L = exp (-μ(L)), normalizedDet (tensorLattice L₁ L₂) \
    ≤ normalizedDet S encodes μ(S) ≤ μ(L₁ ⊗ L₂). Both the rank-≤ 3 and corank-≤ 3 statements \
    hold unconditionally for every nonzero sublattice S ≤ tensorLattice L₁ L₂ (the hypothesis \
    S ≠ ⊥ rules out Lean's normalizedDet ⊥ = 1 junk value; L₁ ≠ ⊥ and L₂ ≠ ⊥ are deduced), \
    covering saturated torsion-free-quotient sublattices of corank ≤ 3 as a special case. \
    Rank-1 and rank-2 cases reuse TensorProduct.lean and TensorProductRankTwo.lean directly, and \
    the rank-(2, 2)/(2, 3) Bost semistability endpoints in BostLowRank.lean and BostTwoThree.lean \
    remain untouched. Sublattices of rank ≥ 4 and corank ≥ 4 (the general Bost conjecture) are \
    out of scope."
