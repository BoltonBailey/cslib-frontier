/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.AFAEquations

/-! # Collected results: language equations of alternating finite automata -/

register_result "afa-language-equations" where
  title := "AFA language equations have a unique, regular solution whose start component is L(A)"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorems 2.6, 2.7 and 2.8",
      locator := "Vol. 1, Ch. 2, §2.3.2, pp. 58–59" }
  ]
  theorems := [
    Cslib.Automata.AFA.isSolution_iff,
    Cslib.Automata.AFA.isRegular_of_isSolution,
    Cslib.Automata.AFA.eq_accepts_of_isSolution
  ]
  corollaries := [
    Cslib.Automata.AFA.isSolution_stateLang
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by fidelity-rev-16620 at commit \
    ecf74aca12 against Yu1997 §2.3.2, pp. 58–59; \
    https://github.com/cslib-community/cslib-frontier/pull/16620#issuecomment-7674324655; agent \
    review is not human review."
  scope := "A system X_i = ∑_a a · f_i^(a)(X) + ε_i of the form (2.3.2) is given by the data of a \
    Frontier AFA (Cslib.Automata.AFA: Boolean functions g q a on vectors Set σ, and the final \
    states, i.e. ε_q = λ), so Theorem 2.8 holds by definition; Cslib.Automata.AFA.IsSolution X \
    says [] ∈ X q iff q is final and a :: w ∈ X q iff g q a {p | w ∈ X p}, the pointwise reading \
    of the Boolean operations. Theorem 2.6: the state languages Cslib.Automata.AFA.stateLang are \
    the unique solution (any state set), and each component is regular for finitely many states. \
    Theorem 2.7: the start component of a solution is L(A). The chapter cites [19] and [44] \
    without proof. The finite alphabet and the indexing 0, …, n of the chapter are generalized to \
    arbitrary types."
