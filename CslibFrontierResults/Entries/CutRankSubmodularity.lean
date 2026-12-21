/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRankSubmodularity

/-!
# Cut-rank submodularity and bipartite matroid connectivity
-/

register_result "oum-cut-rank-submodularity-and-bipartite-connectivity" where
  title := "Cut-rank submodularity and equivalence with systematic column-matroid connectivity"
  topic := "matrix analysis"
  sources := [
    { paper := Oum2022,
      theorem := "Section 1 (p. 3) and Proposition 2.1 (Section 2, p. 3)",
      locator := "arXiv:2011.03205v4 (2022), Section 1, p. 3, and Section 2, \
        Proposition 2.1, p. 3" },
    { paper := OumSurvey2016,
      theorem := "Section 2.1, eqs. (1)-(2), and Section 2.3",
      locator := "arXiv:1601.03800v2 (2016), Section 2.1, p. 2, and Section 2.3, p. 4" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.blockRank_union_inter_add_inter_union_le,
    Cslib.ForMathlib.Matrix.cutRank_submodular,
    Cslib.ForMathlib.Matrix.IsSymm.cutRank_sdiff_add_sdiff_le,
    Cslib.ForMathlib.Matrix.colConnectivity_fromCols_one_eq_cutRank,
    Cslib.ForMathlib.Matrix.colConnectivity_submodular
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b (not human \
    review). Verified against open preprints Oum2022 (arXiv:2011.03205v4, SHA-256 1c907859, \
    Section 1 p. 3 and Section 2 Proposition 2.1 p. 3) and OumSurvey2016 (arXiv:1601.03800v2, \
    SHA-256 c08d60a4, Sections 2.1 and 2.3). Oum2005 (J. Combin. Theory Ser. B 95(1):79-100) \
    is paywalled/unverified and credited historically in scope."
  scope := "Proved over an arbitrary field K and finite index types without assuming matrix \
    symmetry for blockRank_union_inter_add_inter_union_le and cutRank_submodular (posimodularity \
    IsSymm.cutRank_sdiff_add_sdiff_le assumes M.IsSymm). For any B : Matrix m n K, the unshifted \
    linear matroid connectivity colConnectivity (fromCols 1 B) A of the systematic matrix \
    [I_m | B] equals the bipartite cut-rank (fromBlocks 0 B Bᵀ 0).cutRank A (originally \
    introduced for binary matroids in Oum2005), and colConnectivity is symmetric submodular."
