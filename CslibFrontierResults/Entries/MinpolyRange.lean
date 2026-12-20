/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.FieldTheory.Finite.MinpolyRange

/-!
# Minimal polynomials in a finite extension
-/

register_result "finite-field-minpoly-range" where
  title := "Minimal polynomials in a finite field are the monic irreducibles of dividing degree"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 7.9", locator := "Ch. 7, §7.1, p. 222" }
  ]
  theorems := [Cslib.mem_range_minpoly_iff]
  review := .agentReviewed
  reviewNote := "Independent agent codex-minpoly-source-1 (Codex GPT-6, separate context within \
    the authoring fleet) read Roth, Introduction to Coding Theory, Cambridge 2006, corrected \
    reprint 2007, Ch. 7, doi 10.1017/CBO9780511808968.008, pp. 218–223, 228–229 and 240. \
    Compared Proposition 7.9 with the equivalence and checked the minimal polynomial \
    convention on pp. 219–221. \
    Independent source check at \
    https://github.com/cslib-community/cslib-frontier/pull/18930#issuecomment-7877980293"
  scope := "For a finite field L over F and any polynomial p over F, some element of L has \
    minimal polynomial p exactly when p is monic and irreducible and its degree divides \
    [L : F]. Finiteness of L implies that F is finite and the extension degree is positive. \
    Roth's product over conjugates agrees with the monic minimal polynomial by Propositions \
    7.3–7.5. The proof realizes p by embedding its root field in L."
