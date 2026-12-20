/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.BifixSemaphore

/-!
# Collected results: maximal bifix infix codes are semaphore codes
-/

register_result "maximal-bifix-infix-codes-semaphore" where
  title := "Maximal bifix infix codes are right or left semaphore codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3(k)",
      locator := "Vol. 1, Ch. 8, §10, p. 584" }
  ]
  theorems := [
    Cslib.Language.IsMaximalBifixCode.isRightSemaphore_or_isLeftSemaphore
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by cf-jk-source-17420 at 71f04590, \
    which read Jürgensen–Konstantinidis 1997 Ch. 8, §10, pp. 582–584 and the definitions on pp. \
    522, 528, 550–551 and 556–557 directly, matched Theorem 10.3(k) (p. 584) against \
    IsMaximalBifixCode.isRightSemaphore_or_isLeftSemaphore including the order of the two \
    conjunctions, and accepted the stronger alphabet generality: \
    https://github.com/cslib-community/cslib-frontier/pull/17420#issuecomment-7861103062. The \
    whole Lean review is at \
    https://github.com/cslib-community/cslib-frontier/pull/17420#pullrequestreview-6421160373."
  scope := "Over an arbitrary alphabet (the source fixes a finite alphabet with more than one \
    letter; over an empty alphabet only the empty language qualifies), proves that a maximal bifix \
    code (`IsMaximalBifixCode`) that is infix-free is a right semaphore code and s-infix, or a \
    left semaphore code and p-infix. The proof uses Theorem 10.3(j) and that a p-infix (s-infix) \
    maximal prefix (suffix) code equals the right (left) semaphore code it generates; those steps \
    are the direction of Theorem 10.3(g), (i) needed here and are not registered as results of \
    this entry."
