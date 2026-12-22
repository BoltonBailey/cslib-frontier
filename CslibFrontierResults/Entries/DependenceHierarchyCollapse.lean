/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.DependenceHierarchy

/-!
# Collected results: collapse of hierarchies built from dependence systems
-/

register_result "dependence-system-hierarchy-collapse" where
  title := "Collapse of the hierarchies 𝓛_{m,𝔻} built from finitely many n-dependence systems"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Finite bounds in Proposition 7.1 and Theorem 7.5(b), and Theorem 7.6(a)",
      locator := "Section 7, pp. 562 and 565–566" }
  ]
  theorems := [
    Cslib.Language.isMIndependent_iff_exists_notMem,
    Cslib.Language.forall_isMIndependent_iff_exists_notMem
  ]
  corollaries := [
    Cslib.Language.IsMIndependent.anti,
    Cslib.Language.IsMIndependent.of_subset,
    Cslib.Language.IsMIndependent.of_notMem
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by \
    claude-source-dependence-system-hierarchy-collapse at commit 2ce9e36e0a against \
    JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan SHA-256 10c9ada5…a83bab, pages relied on \
    read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957782187; \
    agent review, not human review."
  scope := "For a family D of sets of subsets of S, IsMIndependent tests subsets of size < m. \
    Proposition 7.1 and Theorem 7.5(b) are proved for natural bounds. The latter assumes a \
    finite index type and m > ∑ᵢ (nᵢ - 1), equal to the source threshold when all nᵢ ≥ 1. \
    Theorem 7.6(a) expresses the ℵ₀ test by quantifying over all finite bounds and uses \
    Order.IsOfFiniteCharacter for the union of the independent classes. The auxiliary lemma \
    of_notMem needs upward closure only at one index. Proposition 7.2, Theorem 7.5(a), \
    Theorem 7.6(b), and the lattice results of Lemma 7.1 and Theorem 7.2 are in the entry \
    dependence-system-lattice-gap-theorem."
