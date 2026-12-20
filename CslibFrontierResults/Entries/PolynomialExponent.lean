/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentSplittingField
import CslibFrontier.Foundations.FieldTheory.Finite.PolynomialExponent

/-!
# Polynomial exponents and splitting fields
-/

register_result "polynomial-exponent" where
  title := "Exponent of a polynomial over a finite field"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 8.5",
      locator := "Ch. 8, §8.3, p. 247" }
  ]
  theorems := [
    Cslib.orderOf_root_pos_iff,
    Cslib.isLeast_orderOf_root,
    Cslib.dvd_X_pow_sub_one_iff_orderOf_root_dvd
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent src-comm-19146 (Gemini) checked Roth, Introduction to Coding \
    Theory, Cambridge 2006, corrected reprint 2007, printed pp. 247–248 and 255–256. See \
    https://github.com/cslib-community/cslib-frontier/pull/19146#issuecomment-7883562120"
  scope := "For a polynomial coprime to X over a finite field, the order of X in the \
    quotient is the least positive e with a dividing X^e - 1. Divisibility at any \
    n is equivalent to e dividing n. The equivalence holds over any commutative \
    ring."

register_result "polynomial-exponent-separable" where
  title := "Simple roots from the polynomial exponent"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 8.6(i)",
      locator := "Ch. 8, §8.3, p. 248" }
  ]
  theorems := [
    Cslib.separable_of_coprime_orderOf_root
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent src-comm-19146 (Gemini) checked Roth, Introduction to Coding \
    Theory, Cambridge 2006, corrected reprint 2007, printed pp. 247–248 and 255–256. See \
    https://github.com/cslib-community/cslib-frontier/pull/19146#issuecomment-7883562120"
  scope := "If the exponent is coprime to the alphabet size, the polynomial is separable, \
    hence has only simple roots in every field extension. The proof works over \
    finite commutative rings."

register_result "polynomial-exponent-splitting" where
  title := "Splitting degree from the polynomial exponent"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 8.6(ii)",
      locator := "Ch. 8, §8.3, p. 248" }
  ]
  theorems := [
    Cslib.isLeast_finrank_of_isSplittingField
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent src-comm-19146 (Gemini) checked Roth, Introduction to Coding \
    Theory, Cambridge 2006, corrected reprint 2007, printed pp. 247–248 and 255–256. See \
    https://github.com/cslib-community/cslib-frontier/pull/19146#issuecomment-7883562120"
  scope := "Over a field of q elements, an exponent e coprime to q is positive and forces \
    coprimality with X. Every splitting field has degree the least positive m \
    with e dividing q^m - 1, hence size q^m."
