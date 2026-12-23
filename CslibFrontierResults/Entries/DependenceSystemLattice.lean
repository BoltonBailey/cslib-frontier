/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.DependenceLattice

/-!
# Collected results: the lattice of n-dependence systems and the gap theorem
-/

register_result "dependence-system-lattice-gap-theorem" where
  title := "The lattice of n-dependence systems and the gap theorem"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Lemmas 7.1 and 7.2, Theorem 7.2(a)–(e), Theorem 7.3, Proposition 7.2, \
        Theorem 7.5(a), and Theorem 7.6(b)",
      locator := "Vol. 1, Ch. 8, §7, pp. 561–566" }
  ]
  theorems := [
    Cslib.Language.isGreatest_nDependenceCore,
    Cslib.Language.nDependenceCore_eq_of_le,
    Cslib.Language.isGreatest_sUnion_compl_subset,
    Cslib.Language.nDependenceCore_compl_eq_upperClosure,
    Cslib.Language.exists_minimal_compl_subset,
    Cslib.Language.isLeast_compl_subset_iff,
    Cslib.Language.compl_ne_of_ssubset_compl_nDependenceCore,
    Cslib.Language.IsMIndependent.sigma,
    Cslib.Language.IsMIndependent.of_subset_iInter,
    Cslib.Language.exists_lt_isMIndependent_not_isMIndependent
  ]
  corollaries := [
    Cslib.Language.IsNDependenceSystem.mono,
    Cslib.Language.IsNDependenceSystem.sUnion,
    Cslib.Language.isGreatest_setOf_nonempty,
    Cslib.Language.nDependenceCore_eq_self_iff,
    Cslib.Language.nDependenceCore_mono,
    Cslib.Language.isNDependenceSystem_upperClosure,
    Cslib.Language.nDependenceCore_compl_subset_upperClosure
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20200 at commit \
    2f30938b9c against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 516, 522, 546–549 and 561–567; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20200#issuecomment-7909178545; \
    agent review, not human review."
  scope := "n-dependence systems on an arbitrary type, with bounds n ∈ ℕ∞; the source's \
    n = ℵ₀ is n = ⊤, collected in the entry dependence-system-lattice-aleph-zero. A dependence \
    system is its family of dependent sets, so the class 𝓛_D is the complement of D. \
    nDependenceCore n E is the largest n-dependence system inside E; the source's meet ⋀ₙ 𝒟 \
    is nDependenceCore n (⋂₀ 𝒟) and D_𝓛^(n) is nDependenceCore n 𝓛ᶜ. \
    Theorem 7.2(b) assumes that ψₙ(𝓛) is nonempty, as it is \
    empty when ∅ ∉ 𝓛. Theorem 7.2(c) and (e) assume only that 𝓛 is closed under subsets instead of \
    Sub_ℵ₀-determined; (d) uses finite character. Lemma 7.1's maximum, the nonempty sets, is \
    stated for 2 ≤ n, since for n ≤ 1 only ∅ is an n-dependence system. Theorem 7.5(a) is \
    stated for every E contained in all Dᵢ. Theorem 7.6(b) is stated as a proper inclusion \
    beyond m for a dependence system that is not an m-dependence system; for one that is no \
    n-dependence system with natural n, this gives a proper inclusion beyond every bound. \
    Proposition 7.2 is stated for one family 𝔻ⱼ at a time. The infix/outfix \
    collapse of Example 7.2 is in the entry code-class-dependence-systems."
