/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Dichotomy
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.DichotomyDoubleExp

/-! # Collected results: consequences of a search algorithm and a proof system -/

register_result "fortnow-two-queries-dichotomy" where
  title := "Fortnow: consequences of a SAT search algorithm and a scaled proof system that \
    cannot both fail: coNP sets are unions of an NP set and a P/1 set, a tally obstruction \
    to NP = coNP, and long stretches of scales where the algorithm is perfect or misses"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Corollary 16 (every A in coNP is B ∪ C with B in NP and C in P/1, agreeing \
        with A at every length), Theorem 17 (NP = coNP iff the tally set F of scales where \
        the algorithm misses is in coNP, and the same for its subset F2 on the scales \
        2^(2^j)), Theorem 18 (if NP ≠ \
        coNP, then for every k there are infinitely many n such that every m in [n, n^k] is \
        in F, and infinitely many such that no m in [n, n^k] is in F; in particular the \
        search algorithm is correct on all inputs of lengths in [n, n^k] for infinitely many \
        n)",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers, \
        Sections 7.1 and 7.2, pp. 9–11 (the definitions and Theorem 15 on p. 9, Corollary 16 \
        on p. 10, Theorems 17 and 18 on p. 11)" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.Dichotomy.coNP_eq_union,
    Cslib.Complexity.TwoQueries.Dichotomy.NP_eq_coNP_iff_missScales_mem_coNP,
    Cslib.Complexity.TwoQueries.Dichotomy.frequently_missScales,
    Cslib.Complexity.TwoQueries.Dichotomy.frequently_not_missScales,
    Cslib.Complexity.TwoQueries.Dichotomy.robustly_often
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.Dichotomy.NP_eq_coNP_iff_missScalesDblExp_mem_coNP,
    Cslib.Complexity.TwoQueries.Dichotomy.missScalesDblExp_mem_NP,
    Cslib.Complexity.TwoQueries.Dichotomy.compl_image_SAT_mem_NP_of_dblExp,
    Cslib.Complexity.TwoQueries.dblExp_mem_P,
    Cslib.Complexity.TwoQueries.exists_dblExp_between,
    Cslib.Complexity.TwoQueries.Dichotomy.missScales_mem_NP,
    Cslib.Complexity.TwoQueries.Dichotomy.compl_image_SAT_mem_NP,
    Cslib.Complexity.TwoQueries.Dichotomy.proofs_mem_NP,
    Cslib.Complexity.TwoQueries.Dichotomy.complete_of_misses,
    Cslib.Complexity.TwoQueries.Dichotomy.D_iff_of_not_misses,
    Cslib.Complexity.TwoQueries.npComplete_image_SAT,
    Cslib.Complexity.TwoQueries.NP_eq_coNP_of_compl_image_SAT_mem_NP
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The source is an \
    unrefereed preprint of December 2026 (AI-assisted by its own account)."
  scope := "The pair (D, P) of condition (b) of the paper's Theorem 15 is a hypothesis here, the \
    structure Dichotomy, and Corollary 16 and Theorems 17 and 18 are proved for every such pair; \
    nothing else is assumed. The implication (a) ⇒ (b) of Theorem 15, which gives such a pair \
    from P^{NP[1]} = P^{NP[2]}, and the implication (b) ⇒ (a) are not in this entry. The search \
    algorithm is in decision form: search (n, z) says that D(1^n, z) returns an assignment, and \
    it may do so only for satisfiable z, which is what the paper's D gives (its assignments are \
    checked), so the hypothesis is weaker and the statements stronger. Strings that do not \
    encode a CNF formula count as unsatisfiable, and the formulas are CNF formulas in place of \
    circuits. coNP_eq_union is Corollary 16 in the form that every A in coNP over any encoding \
    is the union of B in NP and C in P/1 such that at every length A agrees with B or with C. \
    NP_eq_coNP_iff_missScales_mem_coNP is Theorem 17 for the set F of unary scales where the \
    algorithm misses, which is in NP (missScales_mem_NP): NP = coNP exactly when F is in coNP; \
    the paper's printed statement assumes P^{NP[1]} = P^{NP[2]}, which is only used through the \
    pair. NP_eq_coNP_iff_missScalesDblExp_mem_coNP is the same for the paper's second tally set \
    F2, the intersection of F with the scales 2^(2^j), which are recognized in polynomial time \
    in unary (dblExp_mem_P) and have one in [n, max 2 n^2] (exists_dblExp_between). \
    frequently_missScales and frequently_not_missScales are the two halves of Theorem 18 and \
    robustly_often is its last sentence (for every k, for infinitely many n the search algorithm \
    at scale |z| is correct on every z with |z| in [n, n^k]). The paper assumes P^{NP[1]} = \
    P^{NP[2]} and NP ≠ coNP in Theorem 18; the first is only used through the pair. \
    frequently_not_missScales and robustly_often assume NP ≠ coNP, as the paper does, and \
    frequently_missScales assumes only P ≠ NP, which NP ≠ coNP implies: its proof decides \
    satisfiability in polynomial time if the claim fails."
