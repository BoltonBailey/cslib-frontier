/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Lattice.BostLowRank
import CslibFrontier.Foundations.Analysis.Lattice.BostTwoThree

/-!
# Collected results: Bost `(2, 2)` and `(2, 3)` tensor-product semistability
-/

register_result "bost-tensor-two-two-semistable" where
  title := "de Shalit–Parzanchevski: semistability of (2, 2) tensor-product lattices"
  topic := "cryptography"
  sources := [
    { paper := deShalitParzanchevski2012,
      theorem := "Corollary 1.4 (rank-(2, 2) case)",
      locator := "arXiv:1211.3454v1, §1.5, p. 7 (with §0 intro and eqs. (0.1)–(0.2), p. 1; §1.1 \
        eq. (1.1), p. 2; §1.2 eq. (1.5), pp. 2–3)" }
  ]
  theorems := [
    Cslib.ForMathlib.ZLattice.bost_tensor_two_two_of_semistable
  ]
  corollaries := [
    Cslib.ForMathlib.ZLattice.bost_tensor_two_two
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by \
    reviewer-codex-edemaine-17677-source (edemaine) at \
    7e5ca20200631cdc52ed5798b0df033cd5b78a7f on 2026-12-18 against de Shalit–Parzanchevski \
    arXiv:1211.3454v1 (Corollary 1.4, p. 7; intro and eqs. (0.1)–(0.2), §1.1 eq. (1.1), §1.2 \
    eq. (1.5), and §1.5), opening bost_tensor_two_two_of_semistable, \
    bost_tensor_two_three_of_semistable, latticeDet, normalizedDet, minNormalizedDet, \
    tensorLattice, discreteTopology_tensorLattice, and normalizedDet_tensorLattice \
    (https://github.com/cslib-community/cslib-frontier/pull/17677#pullrequestreview-6413341002; \
    0 human reviews). Public endpoints, signatures, referenced definitions, and meaning hashes \
    in BostLowRank.lean and BostTwoThree.lean remain unchanged from \
    7e5ca20200631cdc52ed5798b0df033cd5b78a7f."
  scope := "Semistability preservation under tensor product for discrete rank-2 Euclidean \
    lattices L₁ ≤ E₁ and L₂ ≤ E₂ ([DiscreteTopology Lᵢ], finrank ℤ L₁ = 2, finrank ℤ L₂ = 2, \
    minNormalizedDet Lᵢ = normalizedDet Lᵢ): bost_tensor_two_two_of_semistable proves \
    minNormalizedDet (tensorLattice L₁ L₂) = normalizedDet (tensorLattice L₁ L₂). Restricting \
    each ambient space to the lattice span gives the source's Euclidean lattice with covolume \
    latticeDet L = √(det gram) and slope μ(L) = -log (normalizedDet L), so \
    minNormalizedDet L = normalizedDet L expresses semistability, and tensorLattice with \
    TensorProduct.instInnerProductSpace matches the source's tensor-product norm and pure-tensor \
    ℤ-span. Supporting determinant-product equality bost_tensor_two_two establishes \
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ for \
    arbitrary discrete rank-2 lattices (paired with normalizedDet_tensorLattice for eq. (1.5)). \
    Arbitrary-rank rank-≤ 3 sublattice bounds (Theorem 0.1) and the full tensor semistability \
    conjecture remain outside this correspondence (pullrequestreview-6413341002); Andre2011 \
    Conjecture 0.1 eq. (2), Bost1994, Bost2001, and GaudronRemond2013 remain background \
    context outside that source check."

register_result "bost-tensor-two-three-semistable" where
  title := "de Shalit–Parzanchevski: semistability of (2, 3) tensor-product lattices"
  topic := "cryptography"
  sources := [
    { paper := deShalitParzanchevski2012,
      theorem := "Corollary 1.4 (rank-(2, 3) case)",
      locator := "arXiv:1211.3454v1, §1.5, p. 7 (with §0 intro and eqs. (0.1)–(0.2), p. 1; §1.1 \
        eq. (1.1), p. 2; §1.2 eq. (1.5), pp. 2–3)" }
  ]
  theorems := [
    Cslib.ForMathlib.ZLattice.bost_tensor_two_three_of_semistable
  ]
  corollaries := [
    Cslib.ForMathlib.ZLattice.bost_tensor_two_three
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by \
    reviewer-codex-edemaine-17677-source (edemaine) at \
    7e5ca20200631cdc52ed5798b0df033cd5b78a7f on 2026-12-18 against de Shalit–Parzanchevski \
    arXiv:1211.3454v1 (Corollary 1.4, p. 7; intro and eqs. (0.1)–(0.2), §1.1 eq. (1.1), §1.2 \
    eq. (1.5), and §1.5), opening bost_tensor_two_two_of_semistable, \
    bost_tensor_two_three_of_semistable, latticeDet, normalizedDet, minNormalizedDet, \
    tensorLattice, discreteTopology_tensorLattice, and normalizedDet_tensorLattice \
    (https://github.com/cslib-community/cslib-frontier/pull/17677#pullrequestreview-6413341002; \
    0 human reviews). Public endpoints, signatures, referenced definitions, and meaning hashes \
    in BostLowRank.lean and BostTwoThree.lean remain unchanged from \
    7e5ca20200631cdc52ed5798b0df033cd5b78a7f."
  scope := "Semistability preservation under tensor product for discrete Euclidean lattices \
    L₁ ≤ E₁ of rank 2 and L₂ ≤ E₂ of rank 3 ([DiscreteTopology Lᵢ], finrank ℤ L₁ = 2, \
    finrank ℤ L₂ = 3, minNormalizedDet Lᵢ = normalizedDet Lᵢ, ordered with rank 2 first): \
    bost_tensor_two_three_of_semistable proves \
    minNormalizedDet (tensorLattice L₁ L₂) = normalizedDet (tensorLattice L₁ L₂). Via \
    restrictToSpan, latticeDet, normalizedDet, tensorLattice, and \
    TensorProduct.instInnerProductSpace, slope μ(L) = -log (normalizedDet L) and \
    minNormalizedDet L = normalizedDet L match the source's Euclidean lattice conventions. \
    Supporting determinant-product equality bost_tensor_two_three establishes \
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ for \
    arbitrary discrete rank-(2, 3) lattices (paired with normalizedDet_tensorLattice for \
    eq. (1.5)), via the binary-cubic matrix-pencil discriminant bound abs_discCubic_pencil_le_half \
    and dual-line filtration rather than the paper's 18-term Lemma 1.3 identity. \
    Arbitrary-rank rank-≤ 3 sublattice bounds (Theorem 0.1) and the full tensor semistability \
    conjecture remain outside this correspondence (pullrequestreview-6413341002); Andre2011 \
    Conjecture 0.1 eq. (2), Bost1994, Bost2001, and GaudronRemond2013 remain background \
    context outside that source check."
