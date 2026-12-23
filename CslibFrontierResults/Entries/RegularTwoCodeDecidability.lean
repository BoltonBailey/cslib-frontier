/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularTwoCode

/-!
# Collected results: deciding 2-codes for regular languages
-/

register_result "regular-two-code-decidability" where
  title := "Decidability of 2-codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_2-code, L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; 2-codes defined and characterized on p. 549" }
  ]
  theorems := [
    Cslib.Language.isNCode_two_accepts_iff
  ]
  corollaries := [
    Cslib.Language.isNCode_two_iff_wordPow
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21285 at commit \
    9ebcfb88b8 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. 522, \
    546–549 and 576 from rendered page images; scan SHA-256 10c9ada5…a83bab); the decision \
    procedure is original (the table cites [48], not consulted): \
    https://github.com/cslib-community/cslib-frontier/pull/21285#issuecomment-7988643135; agent \
    review, not human review."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable instance \
    Cslib.Language.instDecidableIsNCodeTwoAccepts decides IsNCode 2 M.accepts (condition \
    C_n-code of p. 549 for n = 2: every subset with at most two elements is a code). The \
    table cites [48] (not consulted here) and gives no procedure; the procedure is this \
    formalization's own. It rests on the characterization stated on p. 549 (at most one \
    power of each primitive word, isNCode_two_iff_primitive), in the equivalent form that no \
    nonempty word has two distinct positive powers in the language \
    (isNCode_two_iff_wordPow). Membership of a power w^k is read off in the transition \
    monoid M.TransMonoid; the procedure quantifies over the transitions of nonempty words \
    (wordTransFinset) and finds two accepting states on the orbit of M.start by nested \
    reachability in a one-letter automaton (iterateDFA). As in the source, a 2-code does \
    not contain the empty word. The source assumes an alphabet with |X| > 1 (p. 522); the \
    results here hold for every finite alphabet."
