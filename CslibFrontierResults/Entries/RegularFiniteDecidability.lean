/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularFinite

/-!
# Collected results: Table 9.1 rows decided by finite checks
-/

register_result "finite-n-code-decidability" where
  title := "Decidability of the n-code property for finite languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_n-code, L finite)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; n-codes defined in §6, p. 549" }
  ]
  theorems := [
    Cslib.Language.isNCode_coe_iff_forall_powerset
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20424 at commit \
    f3c0d70e17 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 549, 552–554 and 573–577, Table 9.1 from the rendered page image; scan SHA-256 \
    10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20424#issuecomment-7916883402; \
    agent review, not human review."
  scope := "For a finite language given as a Finset S of words over an alphabet with decidable \
    equality and every n, the computable instance \
    Cslib.Language.instDecidableIsNCodeFinset decides IsNCode n S: by \
    isNCode_coe_iff_forall_powerset it runs the Sardinas–Patterson procedure \
    (instDecidableIsUniquelyDecodableFinset) on every subset of S with at most n elements. \
    The table states decidability only and gives no procedure; this one is not taken from \
    the source. The table's remark that the problem is open for regular L and n > 2 is not \
    addressed. The source assumes an alphabet with |X| > 1 (p. 522); the result here holds \
    for every alphabet."

register_result "regular-hypercode-shuffle-code-decidability" where
  title := "Decidability of hypercodes and shuffle codes of index n for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (rows L_pn, L_in, L_on, L_sn for n > 1, L regular; row L_h)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; classes defined in §6, pp. 552–553; \
        finiteness from Theorem 6.2(a), (b), (e), p. 553" }
  ]
  theorems := [
    Cslib.Language.coe_shortAccepts_of_isOutfixFree,
    Cslib.Language.iff_isOutfixFree_and_shortAccepts,
    Cslib.Language.pShuffle_succ_iff,
    Cslib.Language.sShuffle_succ_iff,
    Cslib.Language.iShuffle_iff_exists_drop,
    Cslib.Language.oShuffle_iff_exists_take_drop
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20424 at commit \
    f3c0d70e17 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 549, 552–554 and 573–577, Table 9.1 from the rendered page image; scan SHA-256 \
    10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20424#issuecomment-7916883402; \
    agent review, not human review."
  scope := "For any Mathlib DFA M over a finite alphabet with decidable equality, with finitely \
    many states, decidable state equality and decidable acceptance, the computable \
    instances Cslib.Language.instDecidableIsHypercodeAccepts, \
    instDecidableIsAntichainPShuffleAccepts, instDecidableIsAntichainSShuffleAccepts, \
    instDecidableIsAntichainIShuffleAccepts and instDecidableIsAntichainOShuffleAccepts \
    decide IsHypercode M.accepts and IsAntichain (PShuffle (n + 2)) M.accepts, and \
    likewise for SShuffle (n + 2), IShuffle (n + 2) and OShuffle (n + 1) (index n ≥ 1 for \
    o_n, which includes the outfix codes, decidable for regular L by the table's row L_o; \
    the table lists n > 1 for o_n). Following the table's remark 'regular implies finite', \
    each procedure decides outfix-freeness of M.accepts \
    (instDecidableIsOutfixFreeAccepts); an outfix-free M.accepts equals the finite set \
    shortAccepts M of its words shorter than the number of states \
    (coe_shortAccepts_of_isOutfixFree, by a pumping argument; cf. Theorem 6.2(a), which \
    states finiteness and refers to [50] for the proof), on which the class is checked \
    pairwise. The shuffle relations are decided by recursion on the index \
    (pShuffle_succ_iff, sShuffle_succ_iff, iShuffle_iff_exists_drop, \
    oShuffle_iff_exists_take_drop). The table lists L_h as decidable 'always' (hypercodes \
    are finite); only the regular-language instance is formalized, and the finite-language \
    one is the existing decidableIsHypercode. The table gives no procedures; these are not \
    taken from the source. All predicates admit the singleton empty-word language, which \
    the table excludes by assuming L ⊆ X⁺ (equivalently M.start ∉ M.accept). The source \
    assumes an alphabet with |X| > 1 (p. 522); the results here hold for every finite \
    alphabet."
