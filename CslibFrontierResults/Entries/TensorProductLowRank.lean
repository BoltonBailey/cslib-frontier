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
      locator := "arXiv:1211.3454v1: §0 Theorem 0.1 eq. (0.3) (p. 1), §1.4 Lemma 1.3 eq. (1.21) \
        (pp. 4–5), and §1.5 eq. (1.32) (pp. 6–7)" }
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
  review := .recorded
  reviewNote := "Outside-authoring-fleet agent source check PASS by src-comm-19059 \
    (SamuelSchlesinger) at aa65dfc1d13343717ab8439ed18106700ba39e2d on 2026-12-20 against \
    de Shalit–Parzanchevski arXiv:1211.3454v1 \
    (https://github.com/cslib-community/cslib-frontier/pull/19059#issuecomment-7879544288; \
    0 human reviews). All 4 rank-≤ 3 and corank-≤ 3 lattice theorems, referenced definitions, \
    and manual/sources.md remain unchanged from aa65dfc1d133; corollary \
    two_mul_det_hadamard_fin_three weakened its symmetry hypothesis from \
    (hG : G.IsSymm) (hH : H.IsSymm) to (h : G.IsSymm ∨ H.IsSymm) per PR #20001 review \
    (strictly more general over any commutative ring; pending delta re-check)."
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
