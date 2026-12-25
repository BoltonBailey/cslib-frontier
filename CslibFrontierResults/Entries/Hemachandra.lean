/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.Hemachandra

/-!
# Collected result: Hemachandra's theorem `P^{NP[O(log n)]} = P^{NP}_{tt}`
-/

register_result "hemachandra-pnplog-eq-pnptt" where
  title := "Hemachandra's theorem: P^{NP[O(log n)]} = P^{NP}_{tt}"
  topic := "complexity classes"
  sources := [
    { paper := BussHay1991, theorem := "Theorem 7", locator := "§2.3, p. 94" },
    { paper := HemaspaandraOgihara2002, theorem := "Proposition 1.13", locator := "§1.2, p. 19" }
  ]
  theorems := [Cslib.Complexity.PNPLog_eq_PNPtt]
  corollaries := [
    Cslib.Complexity.PWithParallelQueries_eq_setOf_polyTimeTruthTableReducible,
    Cslib.Complexity.PNPLog_eq_setOf_polyTimeTruthTableReducible_of_npComplete,
    Cslib.Complexity.PNPLog_eq_setOf_polyTimeTruthTableReducible_SAT,
    Cslib.Complexity.PNPLog_eq_iUnion_PWithOracleQueries_of_npComplete,
    Cslib.Complexity.PolyTimeTruthTableReducible.mem_PNPLog
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-authoring-fleet six-point primary-source check by \
    codex-source-22171 at commit 6a21d1d6d7b9577392ac95353a565f836d3888bf on PR #22171 \
    (https://github.com/cslib-community/cslib-frontier/pull/22171; agent review, not human \
    review, 0 human reviews): verified BussHay1991 (Information and Computation 91(1), §2.3, \
    Theorem 7, p. 94, and §2.1, pp. 88–89 circuit/one-round convention, also covering \
    PNPLog_eq_setOf_polyTimeTruthTableReducible_SAT) and HemaspaandraOgihara2002 (The \
    Complexity Theory Companion, ch. 1 p. 1, §1.2 Proposition 1.13 p. 19, and §1.5 p. 27 \
    bibliographic notes crediting Hemachandra 1989), plus Hemachandra's 1988 Columbia report \
    CUCS-343-88 (§2.1, Theorem 2.1, p. 60, attributing to STOC 1987). Hemachandra (1989 \
    JCSS) and Wagner (1990 SIAM J. Comput.) journal bodies were paywalled/unavailable and \
    remain unchecked. All Lean theorem statements, definitions, and proofs in CslibFrontier/ \
    are unchanged since 6a21d1d6d7b9577392ac95353a565f836d3888bf."
  scope := "Unconditional over every instance encoding enc : α ↪ List Bool (with encBits \
    recovering binary strings). Matches polynomial time making at most c * Nat.log 2 |enc a| + c \
    adaptive queries to an NP encBits oracle (Cslib.Complexity.PNPLog) with polynomial-time \
    truth-table reducibility to NP encBits (Cslib.Complexity.PNPtt, defined directly via \
    Cslib.Complexity.PolyTimeTruthTableReducible), and via Cook–Levin with truth-table \
    reducibility to SAT or any NP-complete language, single-oracle NP-complete PNPLog, and \
    truth-table closure of PNPLog. Accepted model conventions: encoded instances, a concrete \
    deterministic multitape clock and NP encBits verifier, and indexed query generation (r, q) \
    with a polynomial-time algorithmic combiner matching the Buss–Hay §2.1 circuit/one-round \
    truth-table convention (input-specialized polytime combiners compile uniformly to polysize \
    circuits on the answer bits and vice versa). Historical credit: Hemachandra (1989 JCSS; \
    also in 1988 Columbia technical report CUCS-343-88, §2.1, Theorem 2.1, p. 60, attributing \
    to STOC 1987) and Wagner (1990 SIAM J. Comput.); the 1989 JCSS and 1990 SIAM J. Comput. \
    journal bodies were paywalled/unavailable (abstracts only) and their exact statements and \
    locators remain unchecked."
