/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BCHCode

/-!
# BCH codes and their redundancy
-/

register_result "bch-code-dimension" where
  title := "BCH construction, excess roots and redundancy bounds"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Examples 8.2–8.3 and equations (8.5)–(8.7)",
      locator := "Ch. 8, §8.1, pp. 243–244 and §8.4, pp. 250–252" }
  ]
  theorems := [
    Cslib.Code.mem_bchCode_iff,
    Cslib.Code.mem_bchCode_iff_map,
    Cslib.Code.mem_bchCode_iff_reedSolomon,
    Cslib.Code.isCyclicSubmodule_bchCode,
    Cslib.Code.le_minDist_bchCode,
    Cslib.Code.finrank_bchCode,
    Cslib.Code.card_excessRoots,
    Cslib.Code.redundancy_bchCode_le,
    Cslib.Code.redundancy_bchCode_binary_narrow,
    Cslib.Code.redundancy_bchCode_binary_normalized
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-bch-source-1 (Codex GPT-6, authoring fleet) checked \
    Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint 2007, pp. 243–244 \
    and 250–252. The comparison includes the scaling convention on pp. 151–152. See \
    https://github.com/brandonweeks/cslib-frontier/commit/5d576091e09fcaef239ac8ef0c75a500b455583a"
  scope := "Roth takes positive n, an element of order n, integer b and 1 ≤ D ≤ n. \
    Lean uses representatives of b modulo n. The cyclic subfield subcode has distance \
    at least D for positive dimension. Lean assigns infinite distance to the zero code. \
    Multiplying the embedded coefficient at i by xᵢ^b / xᵢ, \
    with xᵢ = α^i, tests membership in the unweighted evaluation RS code. The \
    excess-root count equals the dimension loss. Beyond a full period both are zero. \
    For an extension of degree m the redundancy is at most (D - 1)m. The binary \
    bounds are tm for b = 1 and D = 2t + 1, and 1 + (t - 1)m for b = 0 and D = 2t \
    with t positive. Taking Roth's splitting field gives his m. A larger extension \
    can give a weaker numerical bound."
