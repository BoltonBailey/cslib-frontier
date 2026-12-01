/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.Schaefer
import CslibFrontier.Computability.Complexity.FineGrained.SharpSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.SharpTwoSATPower
import CslibFrontier.Computability.Complexity.FineGrained.WeakExponentialTimeHypothesis

/-!
# Collected results: the Satisfiability Hypothesis
-/

register_result "sh-fixed-width-size" where
  title := "The decision Satisfiability Hypothesis in terms of fixed-width formula size"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Lemma 2.1 (decision case)",
      locator := "arXiv:2611.02650v2, §2.1, p. 5" }
  ]
  theorems := [Cslib.Complexity.SH_iff_KSAT]
  scope := "On CNF ℕ with native binary labels (encCNF), unrestricted SAT has exponent measure \
    (occurring variables + clauses + literal occurrences), with polynomial overhead in encoded \
    input length. For each fixed k ≥ 3, SH is equivalent to the lack of a deterministic \
    multitape k-SAT solver with a fixed power saving in the exponent measured in occurring \
    variables plus clauses, with the same kind of polynomial overhead."

register_result "sharp-sh-fixed-width-size" where
  title := "The counting Satisfiability Hypothesis in terms of fixed-width formula size"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Lemma 2.1 (counting case)",
      locator := "arXiv:2611.02650v2, §2.1, p. 5" }
  ]
  theorems := [Cslib.Complexity.SharpSH_iff_SharpKSAT]
  scope := "With native binary CNF inputs (encCNF) and binary outputs (encNat), exact counts \
    range over occurring variables. The unrestricted exponent measures occurring variables, \
    clauses, and literal occurrences. For each fixed k ≥ 3, the equivalent fixed-width \
    exponent measures occurring variables plus clauses. The deterministic multitape bounds \
    allow polynomial overhead in encoded input length, and the width-guarded counter returns \
    zero on inputs outside the width bound."

register_result "sh-iff-weak-eth" where
  title := "The Satisfiability Hypothesis is equivalent to Weak ETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 2.4 (decision case)",
      locator := "arXiv:2611.02650v2, §2.3, p. 7" }
  ]
  theorems := [Cslib.Complexity.SH_iff_WeakETH]
  scope := "On native binary CNF inputs (encCNF), SH for unrestricted SAT is equivalent to \
    ruling out any fixed power saving in the exponent measured in occurring variables \
    for deterministic multitape 3SAT solvers. Both bounds allow polynomial overhead in \
    encoded input length. The 3SAT language rejects wider formulas."

register_result "sh-iff-weak-k-eth" where
  title := "The Satisfiability Hypothesis is equivalent to Weak k-ETH at every fixed width k ≥ 3"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 2.5",
      locator := "arXiv:2611.02650v2, §2.3, p. 7" }
  ]
  theorems := [Cslib.Complexity.SH_iff_WeakKETH]
  scope := "For fixed k ≥ 3, SH and Weak ETH are each equivalent to ruling out any fixed \
    power saving in the exponent measured in occurring variables for deterministic \
    multitape k-SAT solvers. Inputs use the native binary CNF encoding (encCNF), with \
    polynomial overhead in encoded input length and rejection of wider formulas."

register_result "sharp-sh-iff-weak-sharp-eth" where
  title := "The counting Satisfiability Hypothesis is equivalent to Weak #ETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 2.4 (counting case)",
      locator := "arXiv:2611.02650v2, §2.3, p. 7" }
  ]
  theorems := [Cslib.Complexity.SharpSH_iff_WeakSharpETH]
  scope := "With native binary CNF input (encCNF) and binary counts (encNat), #SH measures \
    occurring variables, clauses, and literal occurrences of unrestricted formulas. Weak #ETH \
    measures occurring variables of width-at-most-three formulas. Both rule out fixed power \
    savings for deterministic multitape counters with polynomial overhead in the encoded \
    input length. The width-three counter returns zero on wider formulas."

register_result "sh-implies-sharp-sh" where
  title := "The Satisfiability Hypothesis implies its counting counterpart"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Decision-to-counting implication",
      locator := "arXiv:2611.02650v2, §2, p. 5" }
  ]
  theorems := [Cslib.Complexity.SH.sharpSH]
  scope := "For deterministic multitape machines on native binary CNF inputs (encCNF), \
    a positive binary model count (encNat) decides satisfiability. Both hypotheses measure \
    occurring variables plus clauses plus literal occurrences and allow polynomial overhead in \
    the encoded input length. The polynomial bit-length bound for the count lets the positivity \
    test preserve the exponent power."

register_result "sh-exponent-transfer" where
  title := "Exponent transfer under the Satisfiability Hypothesis"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 3.1",
      locator := "arXiv:2611.02650v2, §3, p. 8" }
  ]
  theorems := [Cslib.Complexity.SH.not_decidableInPowerExpTime_of_reduction]
  scope := "Under SH, a deterministic multitape many-one reduction from ThreeSAT, with source \
    size s = occurring variables + clauses, time 2 ^ O((s + 1) ^ q) times a polynomial in the \
    source encoding length, and target parameter N = O((s + 1) ^ (b + η)) for every η > 0, \
    rules out a deterministic target solver in 2 ^ O((N + 1) ^ p) times a polynomial in the \
    target encoding length whenever b > 0, p > 0 and b * p < 1. The hypothesis q < 1 allows \
    q = 0 for polynomial-time reductions. The reduction's time bounds the length it writes."

register_result "rsh-fixed-width-size" where
  title := "The randomized Satisfiability Hypothesis in terms of fixed-width formula size"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Lemma 2.1 and Theorem 7.1(a) (fixed-width size step)",
      locator := "arXiv:2611.02650v2, §2.1, p. 5 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.rSH_iff_KSAT]
  scope := "For each fixed k ≥ 3, rSH for unrestricted SAT is equivalent to ruling out any \
    fixed power saving for k-SAT measured in occurring variables plus clauses. The seeded \
    multitape solvers have two-sided error at most one third and a worst-case time bound over \
    all seeds. The native binary CNF encoding allows polynomial overhead in actual input \
    length. The fixed-width language rejects wider formulas."

register_result "rsh-weak-rketh-equivalence" where
  title := "Randomized SH is equivalent to Weak randomized ETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(a) (decision equivalences)",
      locator := "arXiv:2611.02650v2, §7, pp. 10–11" }
  ]
  theorems := [Cslib.Complexity.rSH_iff_WeakRKETH, Cslib.Complexity.rSH_iff_WeakRETH]
  scope := "For each fixed k ≥ 3, randomized SH is equivalent to the absence of a fixed \
    power saving for bounded-error k-SAT in the number of occurring variables. Width three \
    gives Weak randomized ETH. The seeded multitape solvers have two-sided error at most \
    one third and worst-case time bounds. The native binary encoding uses occurring \
    variables and charges polynomial overhead in the actual encoded length, including \
    repeated clauses and large labels. The fixed-width language rejects wider formulas. \
    The entry covers the decision equivalences."

register_result "rsharp-sh-fixed-width-size" where
  title := "Randomized counting SH in terms of fixed-width formula size"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Lemma 2.1 and Theorem 7.1(a) (counting fixed-width size step)",
      locator := "arXiv:2611.02650v2, §2.1, pp. 5–6 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.rSharpSH_iff_SharpKSAT]
  scope := "For each fixed k ≥ 3, randomized counting SH is equivalent to ruling out a fixed \
    power saving for exact #kSAT measured in occurring variables plus clauses. The unrestricted \
    measure also includes literal occurrences. The seeded multitape machines have worst-case \
    time bounds and error at most one third for the exact binary count. The native CNF encoding \
    allows polynomial overhead in actual input length. The width-guarded counter returns zero \
    on wider formulas."

register_result "rsharp-sh-iff-weak-rsharp-eth" where
  title := "Randomized counting SH is equivalent to Weak randomized #ETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(a) (counting equivalence)",
      locator := "arXiv:2611.02650v2, §7, pp. 10–11" }
  ]
  theorems := [Cslib.Complexity.rSharpSH_iff_WeakRSharpETH]
  scope := "Randomized counting SH for unrestricted CNF is equivalent to ruling out a fixed \
    power saving in occurring variables for exact #3SAT. Both hypotheses use worst-case seeded \
    multitape time, exact binary outputs with error at most one third, and polynomial overhead \
    in the encoded input length. Counts are over occurring variables, and the width-three \
    counter returns zero on wider formulas."

register_result "rsh-exponent-transfer" where
  title := "Exponent transfer under the randomized Satisfiability Hypothesis"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(b) (exponent transfer)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_of_reduction]
  scope := "Under rSH, a deterministic reduction from 3SAT with source size s = occurring \
    variables + clauses, time 2 ^ O((s + 1) ^ q) times a polynomial in source encoding length, \
    and target parameter N = O((s + 1) ^ (b + η)) for every η > 0 rules out worst-case seeded \
    target time 2 ^ O((N + 1) ^ p) times a polynomial in target encoding length when q < 1, \
    b > 0, p > 0, and b * p < 1. The target may be a promise problem. The solver must run within \
    the bound on every seed and has two-sided error at most one third on promised inputs."

register_result "sh-iff-schaefer-cspsat" where
  title := "SH is equivalent to variable-count lower bounds for hard Boolean constraint languages"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 4.1",
      locator := "arXiv:2611.02650v2, §4, p. 9" }
  ]
  theorems := [Cslib.Complexity.SH_iff_CSPSAT_numVars]
  scope := "For each fixed finite Boolean constraint language without a common Schaefer \
    polymorphism, SH is equivalent to the absence of a deterministic multitape solver with any \
    fixed power saving in the exponent measured in occurring variables. The native CSP encoding \
    uses binary variable labels and the time bound allows polynomial overhead in encoded input \
    length. The exact-arity language permits repeated variables and constraints and rejects \
    malformed scopes."

register_result "sharp-sh-three-occurrence-sharp-two-sat" where
  title := "The counting Satisfiability Hypothesis gives a bounded-degree #2SAT lower bound"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 6.1",
      locator := "arXiv:2611.02650v2, §6, p. 10" }
  ]
  theorems := [Cslib.Complexity.SharpSH.not_computableInPowerExpTime_sharpTwoSAT_threeOccurrence]
  scope := "Under #SH, for every fixed 0 < p < 1 a deterministic multitape machine cannot count \
    satisfying assignments in time 2 ^ O((n + m + 1) ^ p) times a polynomial in the encoded input \
    length, where n counts occurring variables and m counts clauses. The promise requires width \
    at most two and at most three literal occurrences per variable. Only promised inputs require \
    correct binary counts (encNat) within the time bound. The subtype encoding sends only the \
    ordinary binary CNF word (encCNF)."

register_result "rsharp-sh-three-occurrence-sharp-two-sat" where
  title := "Randomized counting SH gives a bounded-degree #2SAT lower bound"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(c)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.rSharpSH.not_computesWithErrorInPowerExpTime_sharpTwoSAT_threeOccurrence
  ]
  scope := "Under randomized counting SH, for every fixed 0 < p < 1 there is no seeded \
    multitape solver for exact #2SAT with worst-case time 2 ^ O((n + m + 1) ^ p) times a \
    polynomial in the encoded input length and error at most one third. Here n counts occurring \
    variables and m counts clauses. The bound applies even on formulas of width at most two \
    and at most three literal occurrences per variable. Both guarantees apply only on the \
    promise. The solver reads the ordinary binary CNF word (encCNF) and returns binary \
    counts (encNat)."
