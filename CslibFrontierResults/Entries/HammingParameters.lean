/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.CyclicHamming

/-!
# Parameters of cyclic Hamming codes
-/

register_result "cyclic-hamming-parameters" where
  title := "Power checks for cyclic Hamming codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Examples 8.4, 8.8 and 8.9",
      locator := "Ch. 8, §8.1, p. 244 and §8.5, pp. 253–254" }
  ]
  theorems := [
    Cslib.Code.three_le_minDist_cyclicCodeOfGen_minpoly_iff,
    Cslib.Code.cyclicHamming_parameters
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-cyclic-hamming-source-1 (Codex GPT-6, authoring \
    fleet) checked Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint \
    2007, pp. 244 and 253–254. See \
    https://github.com/brandonweeks/cslib-frontier/commit/ae2fbaac88f6079215f99ccb1a7b763388af2833"
  scope := "For an element of positive order n over the field of q elements the code of \
    multiples of its minimal polynomial has distance at least three iff n and q - \
    1 are coprime. For extension degree m > 1 and n(q - 1) = q^m - 1, coprimality \
    gives a cyclic code of dimension n - m and distance three covering all words \
    at radius one. The equivalence extends Example 8.4 to arbitrary positive \
    orders, including length one with infinite minimum distance. Example 8.9 assumes \
    coprimality. Covering follows from equality in the Hamming bound."
