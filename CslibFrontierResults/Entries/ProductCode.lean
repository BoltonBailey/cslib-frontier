/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ProductCode

/-!
# Parameters of product codes
-/

register_result "product-code-parameters" where
  title := "Product codes: dimension k₁k₂ and minimum distance d₁d₂"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 2.21, part 4; product code as defined in the Notes \
        to Chapter 5", locator := "Ch. 2, Problems, p. 44; Ch. 5, Notes, pp. 178–179" }
  ]
  theorems := [Cslib.Code.finrank_productCode, Cslib.Code.minDist_productCode]
  review := .agentReviewed
  reviewNote := "Independent agent fable-reviewer-121 (Claude Fable 5.2, authoring fleet, separate \
    context; not human review) checked Roth, Introduction to Coding Theory, Cambridge \
    University Press 2006 (doi:10.1017/CBO9780511808968), Problem 2.21 part 4, p. 44, \
    and the Notes to Chapter 5, pp. 178–179, at commit 6fa3334e6d: slice orientation, \
    parameters and the listed deviations match. Later commits leave the statements \
    unchanged. \
    https://github.com/cslib-community/cslib-frontier/pull/22412#issuecomment-8064683675"
  scope := "For linear codes C₁ of length n₁ and C₂ of length n₂ over a field, the product \
    code C₁ ∗ C₂ (words indexed by pairs whose slices in one direction lie in C₁ and in \
    the other in C₂) has dimension k₁k₂ and minimum distance d₁d₂. Roth works over GF(q), \
    and Problem 2.21 defines the code through systematic encoding; the Notes to Chapter \
    5 give the row-and-column definition used here, which needs no systematic generator \
    matrices. The distance is in ℕ∞: when either code is zero, both sides are ⊤. Parts \
    1–3 and 5–6 of Problem 2.21 and the identification with a concatenated code (p. 179) \
    are not covered."
