/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.SubfieldSubcode

/-!
# Subfield subcodes
-/

register_result "subfield-subcode-parameters" where
  title := "Parameters of subfield subcodes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.27, part 1; (5.9)",
      locator := "Ch. 5, Problems, pp. 174–175; §5.5, p. 158" }
  ]
  theorems := [Cslib.Code.minDist_le_minDist_subfieldSubcode,
    Cslib.Code.sub_le_finrank_subfieldSubcode]
  corollaries := [Cslib.Code.parityCheckCode_basisExpand]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-116, non-author, separate \
    context; not human review) at 6fa651b38f, against Roth 2006 (DOI \
    10.1017/CBO9780511808968): pp. 174–175 (Problem 5.27, part 1), 157–158 (§5.5, \
    (5.8)–(5.9), H_alt). Deviations: any field extension (finite degree only for the \
    dimension bound), distance inequality in ℕ∞ without k > 0, (5.9) for any matrix. \
    https://github.com/cslib-community/cslib-frontier/pull/22386#issuecomment-8063427494 \
    Second source check (coordinator-codex-edemaine-subfield-22386, agent, not human \
    review) at e5c634af4e: PASS. \
    https://github.com/cslib-community/cslib-frontier/pull/22386#issuecomment-8064132343 \
    Later the expansion moved to the shared Cslib.ForMathlib.Matrix.basisExpand, with \
    rows indexed by (basis index, row); the (5.9) theorem is now \
    parityCheckCode_basisExpand."
  scope := "For a field extension E / F of degree m and a linear code C over E of length N and \
    dimension K, the subfield subcode C ∩ F^N has minimum distance at least that of C \
    and, when m is finite, dimension at least N − m(N − K). Roth states this over GF(q) \
    ⊆ GF(q^m) and gives the distance bound when k > 0; here the distance inequality \
    needs no finite-degree hypothesis and also holds when the subfield subcode is zero \
    (its distance is ⊤). The accompanying theorem is (5.9): expanding each entry of a \
    parity-check matrix in a basis of E / F gives a parity-check matrix of the subfield \
    subcode. Roth states it for a parity-check matrix of a GRS code; the Lean statement \
    is for any matrix."
