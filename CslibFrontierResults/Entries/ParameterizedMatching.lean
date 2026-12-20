/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Basic
import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Search
import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Compatible

/-!
# Parameterized pattern matching and compatibility-tolerant matching
-/

section
open Cslib.Algorithms.Lean.ParameterizedMatching

register_result "baker-prev-encoding-equivalence" where
  title := "Baker's prev encoding characterizes parameterized string equivalence"
  topic := "string algorithms"
  sources := [
    { paper := Baker1996,
      theorem := "Unnumbered statement in Section 2: p-match iff equal prev encodings",
      locator := "Section 2, p. 30" }
  ]
  theorems := [
    pPrevEncode_eq_iff_isPMatch,
    isPMatch_iff_exists_perm,
    isPMatch_iff_exists_equiv,
    getElem_pPrevEncode_drop
  ]
  corollaries := [
    prevEncode_eq_iff_isIsomorph,
    isIsomorph_iff_exists_perm
  ]
  scope := "Over arbitrary static alphabet σ and potentially distinct parameter alphabets α, β \
    with decidable parameter equality, pPrevEncode u = pPrevEncode v holds iff IsPMatch u v; \
    when α = β (finite or infinite), IsPMatch u v holds iff some global permutation \
    π : Equiv.Perm α renames parameters of u to v while fixing static symbols. Suffix \
    restriction t.drop s clips prev offsets exceeding the local index k to 0, matching Baker's \
    transform f. Baker defines p-matches by a renaming bijection on finite disjoint alphabets and \
    states the prev characterization without proof, crediting it to her 1993 STOC paper; here \
    the alphabets are arbitrary types and the statement is proved."

register_result "parameterized-kmp-correctness" where
  title := "Functional correctness of parameterized Knuth–Morris–Pratt matching"
  topic := "string algorithms"
  sources := [
    { paper := AmirFarachMuthukrishnan1994,
      theorem := "Correctness part of Theorem 2.4 (KMP with the previous-occurrence comparison)",
      locator := "Section 2, pp. 113–114" }
  ]
  theorems := [
    mem_pKmpMatches_iff,
    pairwise_lt_pKmpMatches,
    getElem_computePPrefix,
    pBorderLen_succ,
    maxPPrefixSuffixUpTo_append_singleton
  ]
  corollaries := [
    pKmpMatchesList_map_inl,
    mem_isomorphMatchesList_iff,
    no_injOn_infix_of_isomorphMatchesList_eq_nil
  ]
  scope := "Over any static alphabet σ and heterogeneous parameter alphabets α, β with \
    decidable equality, computePPrefix constructs the 0-indexed parameterized border table \
    and pKmpMatches returns all 0-indexed parameterized match shifts in strictly increasing \
    order (including empty patterns and overlapping matches), agreeing with KMP.kmpMatchesList \
    on static words. Amir, Farach and Muthukrishnan run KMP with a previous-occurrence comparison \
    on parameter-only strings and reduce static symbols to that case (Lemma 2.3); here the \
    comparison is applied to prev codes over σ ⊕ α directly, computed for p and t up front. \
    The clipped comparison follows Baker's transform f (Baker 1996, Section 2, p. 30). \
    Functional correctness only: their O(n log min(m, |Π|)) running-time bound is not \
    formalized."

register_result "compatible-parameterized-matching-cnf" where
  title := "Candidate-pruned search and equisatisfiable CNF/LRUP reduction for \
    compatibility-tolerant parameterized matching"
  topic := "string algorithms"
  original := true
  sources := []
  theorems := [
    hasCompatibleIsomorph_eq_true_iff,
    mem_compatibleIsomorphMatches_iff,
    satisfiable_compatibleIsomorphCNF_iff
  ]
  corollaries := [
    isSat_solve_compatibleIsomorphCNF_iff,
    not_isCompatibleIsomorphIn_of_checkLRUP,
    isCompatibleIsomorph_eq_iff,
    no_compatible_injOn_infix_of_eq_nil,
    no_compatible_injOn_infix_of_forall₂,
    no_injOn_infix_of_forall₂_of_eq_nil
  ]
  scope := "Library-original generalization of pure-parameter (isomorph) matching to an \
    arbitrary decidable ternary compatibility relation compat : α → β → γ → Prop over a target \
    domain dom : List β, with decidable equality on α and β, supporting both observation noise \
    and per-letter side conditions. \
    Certifies unconditional soundness and completeness of candidate-pruned backtracking search \
    (hasCompatibleIsomorph, compatibleIsomorphMatches), List.Forall₂ infix refutation bridges \
    (which require dom to contain every letter of the realized text ct), \
    and equisatisfiability of compatibleIsomorphCNF : CNF ℕ, enabling kernel-verified DPLL and \
    LRUP refutation certificates via CNF.checkLRUP."

end
