/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ShuffleCodeFiniteness

/-!
# Collected results: finiteness of shuffle codes of index `n`, and hypercodes
-/

register_result "finite-shuffle-codes-of-index-n" where
  title := "Finiteness of regular and context-free shuffle codes of index n, and hypercodes as \
    iₙ-codes for all n"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition (C_h); Theorem 6.2(b)–(d)",
      locator := "Section 6, pp. 553–554" }
  ]
  theorems := [
    Cslib.Language.isHypercode_iff_forall_isAntichain_iShuffle,
    Cslib.Language.finite_of_isAntichain_pShuffle_of_isRegular,
    Cslib.Language.finite_of_isAntichain_sShuffle_of_isRegular,
    Cslib.Language.finite_of_isAntichain_iShuffle_of_isRegular,
    Cslib.Language.finite_of_isAntichain_oShuffle_of_isRegular,
    Cslib.Language.finite_of_isAntichain_oShuffle_two_of_isContextFree,
    Cslib.Language.finite_of_isAntichain_pShuffle_of_isContextFree,
    Cslib.Language.finite_of_isAntichain_sShuffle_of_isContextFree,
    Cslib.Language.finite_of_isAntichain_iShuffle_of_isContextFree,
    Cslib.Language.finite_of_isAntichain_oShuffle_of_isContextFree
  ]
  corollaries := [
    Cslib.Language.sublist_iff_exists_iShuffle
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by co18898-shuffle-source at commit \
    a08bc36235 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 552–554, with pp. 516 and 522; scan SHA-256 10c9ada5…a83bab), which passed (C_h) and \
    Theorem 6.2(b)–(d) and blocked only on the Fig. 6.1 scope, \
    https://github.com/cslib-community/cslib-frontier/pull/17422#issuecomment-7878359953; the \
    statements moved unchanged from #17422 at the checker's request, which carries this source \
    evidence over to them, \
    https://github.com/cslib-community/cslib-frontier/pull/17422#issuecomment-7879025306. \
    Since then, at reviewer request, the class predicate `IsShuffleFree R L` was replaced by \
    the equivalent Mathlib `IsAntichain R L` and the theorems renamed accordingly; hypotheses \
    and conclusions are otherwise unchanged. Agent review, not human review."
  scope := "Uses the shuffle-code classes of the entry `shuffle-codes-of-index-n` \
    (`IsAntichain` for `IShuffle`, `OShuffle`, `PShuffle`, `SShuffle`), which do not exclude \
    the empty word. Proves that shuffle codes of index `n ≥ 2` (`n ≥ 1` for `oₙ`) are outfix \
    codes, hence Theorem 6.2(b) over finite alphabets via Theorem 6.2(a), with regularity \
    expressed by finite-state DFA acceptance; that context-free `o₂`-codes are finite \
    (Theorem 6.2(c)) via the Bar-Hillel pumping lemma, and, since shuffle codes of index \
    `n ≥ 3` are `o₂`-codes, Theorem 6.2(d), extended for `oₙ` to every `n ≥ 2` by \
    monotonicity; and that hypercodes are the languages that are `iₙ`-codes for all `n`. \
    Deviation: the context-free finiteness theorems drop the source's standing finite-alphabet \
    assumption, which is not needed because a Mathlib `ContextFreeGrammar` has finitely many \
    rules and hence generates words over a finite set of terminals; the regular ones keep it, \
    where it is necessary. Extensions: the source assumes an alphabet with more than one letter \
    (p. 522) and indices starting at `1` (p. 516); the Lean statements admit empty and unary \
    alphabets and index `0`. Index `0` is harmless for the hypercode characterization: freeness \
    at index `1` implies freeness at index `0` (`isAntichain_iShuffle_of_succ`)."
