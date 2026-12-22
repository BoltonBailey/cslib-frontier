/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularPSCodes

/-!
# Collected results: deciding 2-ps-codes and 3-ps-codes for regular languages
-/

register_result "regular-two-three-ps-code-decidability" where
  title := "Decidability of 2-ps-codes and 3-ps-codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (rows L_2-ps and L_3-ps, L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; classes defined on pp. 550–551" }
  ]
  theorems := [
    Cslib.Language.isNPSCode_two_accepts_iff,
    Cslib.Language.isNPSCode_three_accepts_iff
  ]
  corollaries := [
    Cslib.Language.isNPSCode_two_iff_forall_wordPow,
    Cslib.Language.isNPSCode_three_iff_forall_append
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20697 at commit \
    0be8f96e88 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 550–551 and 576, pp. 551 and 576 from the rendered page images; scan SHA-256 \
    10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20697#issuecomment-7944732558. \
    Independent primary-source check outside the authoring fleet, part of the review by \
    codex-edemaine-20697-regular (Codex, for Erik Demaine) at commit 56e757f662, reading \
    rendered pp. 522, 550–551, 575–576 and 602 of the same scan: \
    https://github.com/cslib-community/cslib-frontier/pull/20697#issuecomment-7945441019. \
    Agent reviews, not human review."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable instances \
    Cslib.Language.instDecidableIsNPSCodeTwoAccepts and instDecidableIsNPSCodeThreeAccepts \
    decide IsNPSCode 2 M.accepts and IsNPSCode 3 M.accepts (condition C_n-ps of p. 550: \
    every subset with at most n elements is prefix-free or suffix-free). The source cites \
    [49] and gives no procedure; the procedures here are this formalization's own. They \
    rest on word-level characterizations: a language is a 2-ps-code iff it contains no \
    pair (ab)^k a, (ab)^(k+1) a with ab nonempty (isNPSCode_two_iff_forall_wordPow, from \
    condition C_d of p. 551 via Lyndon's theorem), and a 3-ps-code iff it is a 2-ps-code \
    avoiding two explicit patterns on three words x, y, z \
    (isNPSCode_three_iff_forall_append). Membership is read off in the transition monoid \
    M.TransMonoid, the procedures quantify over the finitely many pairs of a transition \
    and a nonemptiness flag (wordTransFinset), and the powers (ab)^k are handled by \
    reachability in a one-letter automaton (iterateDFA). The table's row also lists \
    L_g-3-ps, which is not formalized (its definition from [49] is not available; as \
    printed on p. 551 its displayed condition coincides with L_3-ps, see \
    isNPSCode_three_iff, and the prose gloss after it, read literally, gives L_2-ps). The \
    case n ≥ 4 is regular-bifix-outfix-decidability. The predicate admits the empty word, \
    which the source excludes by assuming L ⊆ X⁺ (equivalently M.start ∉ M.accept). The \
    source assumes an alphabet with |X| > 1 (p. 522); the results here hold for every \
    finite alphabet."
