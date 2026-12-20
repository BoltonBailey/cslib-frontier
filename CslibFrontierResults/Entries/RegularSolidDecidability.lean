/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularSolid

/-!
# Collected results: deciding solid and comma-free codes for regular languages
-/

register_result "regular-solid-comma-free-decidability" where
  title := "Decidability of solid and comma-free codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_solid, L regular; row L_inter_n for n = 1, L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; classes defined on pp. 554–555" }
  ]
  theorems := [
    Cslib.Language.isOverlapFree_accepts_iff,
    Cslib.Language.isCommaFree_accepts_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19466 at commit \
    f11cb2c16d against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 550–557, 575–576 and 592; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19466#pullrequestreview-6431110778; \
    agent review, not human review."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable instances \
    Cslib.Language.instDecidableIsOverlapFreeAccepts, instDecidableIsSolidAccepts and \
    instDecidableIsCommaFreeAccepts decide IsOverlapFree, IsSolid and IsCommaFree of M.accepts. \
    Solid codes are decided as nonempty-word infix codes (the existing infix procedure) that are \
    overlap-free; comma-freeness goes through Cslib.Language.isCommaFree_iff_straddle \
    (comma-free iff infix code of nonempty words with no straddling occurrence) and a nested \
    reachability condition on M and M.inter M. Comma-free codes are the intercodes of index 1 \
    (p. 554), so this is only the n = 1 case of the table's L_inter_n row (every n is decided in \
    the entry regular-intercode-decidability); the undecidability entries for linear languages \
    are not formalized. The table \
    cites [64] and [125] and gives no procedure; these procedures are not taken from the source. \
    IsOverlapFree admits the empty word; IsSolid and IsCommaFree exclude it. The source assumes \
    an alphabet with |X| > 1 (p. 522); the results here hold for every finite alphabet."
