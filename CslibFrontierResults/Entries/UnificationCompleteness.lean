/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.Unification.Completeness

/-!
# Collected results: logspace P-completeness of explicit finite unifiability
-/

register_result "explicit-finite-unification-logspace-p-complete" where
  title := "Explicit finite first-order unifiability is P-complete under logspace reductions"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984,
      theorem := "Unification on strings, Proposition 1, naive-unification and Theorem 2 \
        (finite decision adaptation)",
      locator := "Abstract and §§1, 2.2, 3 and 4, printed pp. 35–36, 39, 42 and 45–46 \
        (PDF pp. 1–2, 5, 8 and 11–12)" }
  ]
  theorems := [Cslib.Complexity.Unification.logSpaceComplete]
  corollaries := [
    Cslib.Complexity.Unification.mem_unifiable_iff_validEquivalence,
    Cslib.Complexity.Unification.isLeast_related,
    Cslib.Complexity.Unification.solve_eq_true_iff_homogeneous_and_acyclic,
    Cslib.Complexity.Unification.solve_eq_true_iff,
    Cslib.Complexity.Unification.computableInPolyTime_solve,
    Cslib.Complexity.Unification.mem_P,
    Cslib.Complexity.Unification.logSpaceHard_of_subset,
    Cslib.Complexity.Unification.logSpaceHard,
    Cslib.Complexity.Unification.mcvToUnification_mem_iff,
    Cslib.Complexity.Unification.mcvToUnification_mem_unifiable_iff,
    Cslib.Complexity.Unification.computableInLogSpace_mcvToUnification,
    Cslib.Complexity.Unification.logSpaceReducible_compl_monotoneCircuitValue
  ]
  scope := "Logspace many-one P-completeness of deciding unifiability for two explicit \
    finite terms over one binary constructor and two constants. Each prefix symbol is a \
    framed binary number. The multitape upper bound uses Horn forward chaining and extends \
    to any signature with polynomial-time access to the variable tag and function arity."
  review := .recorded
  reviewNote := "DKM use RAM conventions and ask for a most general unifier graph on success \
    (p. 40). We use the string representation (p. 38) and the decision predicate (p. 39). \
    DKM cite earlier work for membership in P. We implement §3 by Horn saturation. \
    The same circuit reduction gives the lower bound for possibly infinite solutions \
    on explicit inputs in explicit-unrestricted-unification-logspace-p-complete. \
    The term-dag-finite-unification and term-dag-unrestricted-unification entries cover \
    the two forms of unifiability on shared inputs."
