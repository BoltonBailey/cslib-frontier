/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Dependence

/-!
# Collected results: dependence systems and maximal codes
-/

register_result "code-dependence-systems-maximal-extension" where
  title := "Dependence systems for codes and extension to maximal independent sets"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 6.1–6.3, Example 6.1, Remark 6.1, Lemma 6.1 and Theorem 10.4",
      locator := "Vol. 1, Ch. 8, §6, pp. 546–548, and §10, pp. 584–585" }
  ]
  theorems := [
    Cslib.Language.exists_maximal_independent,
    Cslib.Language.exists_isMaximalCode_superset,
    Cslib.Language.exists_isMaximalPrefixCode_superset,
    Cslib.Language.isDependenceSystem_notCode,
    Cslib.Language.IsNDependenceSystem.union,
    Cslib.Language.DependsOn.exists_finite
  ]
  corollaries := [
    Cslib.Language.IsDependenceSystem.isOfFiniteCharacter_compl,
    Cslib.Language.IsNDependenceSystem.isDependenceSystem,
    Cslib.Language.IsDependenceSystem.mem_of_subset,
    Cslib.Language.IsDependenceSystem.empty_notMem,
    Cslib.Language.subset_depSpan,
    Cslib.Language.depSpan_mono,
    Cslib.Language.isSpanClosed_sInter,
    Cslib.Language.depSpan_not_idempotent_example,
    Cslib.Language.isNDependenceSystem_prefix,
    Cslib.Language.notMem_prefixDependent_iff
  ]
  review := .recorded
  scope := "Dependence systems (Definition 6.1) and n-dependence systems (Definition 6.2, finite \
    n only) on an arbitrary type, with dependent sets as members of D. Covered: the union of an \
    n- and an n'-dependence system is a max n n'-dependence system (Remark 6.1); the span \
    depSpan of Definition 6.3; Lemma 6.1(a) and (b); the closure-system part of Lemma 6.1(c), \
    i.e. intersections of closed sets are closed (algebraicity is in the entry \
    code-dependence-transitivity); and the example after \
    Lemma 6.1 on {0, 1, 2} whose span is not idempotent. Example 6.1: the non-codes form a \
    dependence system on List α (the empty word is allowed in the ambient set). Theorem 10.4 \
    is proved via Mathlib's Teichmüller–Tukey lemma, with the consequences that every code \
    lies in a maximal code (IsMaximalCode) and every prefix code of nonempty words in a \
    maximal prefix code (IsMaximalPrefixCode), prefix dependence being a 3-dependence system. \
    Theorem 6.1 is in the entry code-dependence-transitivity. ℵ₀-dependence beyond \
    Definition 6.1 and the dependence systems of the other code classes in §6 are not \
    formalized."
