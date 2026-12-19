/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphPigeonholeSize
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ResLogPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.WeakPigeonholeExpander
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.WeakPigeonholeSize
import CslibFrontier.Logics.Propositional.Pigeonhole.Graph

/-! # Collected results: weak pigeonhole principle, sparsification, and `Res(log)` lower bounds -/

register_result "weak-pigeonhole-sparse-boundary-expander" where
  title := "Alekseev et al.: random sparse bipartite boundary expanders for the weak pigeonhole \
    principle"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Lemma 7.4",
      locator := "ECCC TR26-316, Section 7.2, Lemma 7.4 (p. 52), proof in Appendix D (p. 73)" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.tendsto_prob_isSparseBoundaryExpander,
    Cslib.Logic.PL.SemanticPC.prob_not_isSparseBoundaryExpander_le
  ]
  corollaries := [
    Cslib.Logic.PL.SemanticPC.prob_forall_edge_of_finset
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by codex-source-18417 (under \
    edemaine) against the official 10 November 2026 ECCC TR26-316 PDF (Section 7.2 p. 52 and \
    Appendix D p. 73): full reading passed at efc869535efdff2310a3cef7db39dbe80b570f9c in \
    https://github.com/cslib-community/cslib-frontier/pull/18417#issuecomment-7865771020 and \
    carried forward with source delta PASS at 6a3200edb48e7ca498c03dadbc30f48745ca6877 \
    (2026-12-19) in \
    https://github.com/cslib-community/cslib-frontier/pull/18417#pullrequestreview-6425414828. \
    Agent review is not human review. TR26-316 is a preprint that is not peer reviewed."
  scope := "Random bipartite graphs bipartiteRandomGraph (2 * n) n p between 2 n pigeons and n \
    holes where each edge is included independently with probability p = Δ / n. For every n ≥ 2 \
    and 24 ln (2 n) ≤ Δ ≤ n, the probability of failing IsSparseBoundaryExpander G Δ — left \
    degree ≤ 2 Δ, right degree ≤ 4 Δ, and (n / (4 Δ), Δ / 4)-boundary expansion via \
    Bipartite.uniqueNeighbors — is at most 1 / (2 n) (prob_not_isSparseBoundaryExpander_le). For \
    Δ = ⌈24 ln (2 n)⌉ and p = min 1 (Δ / n), the success probability tends to 1 as n → ∞ \
    (tendsto_prob_isSparseBoundaryExpander). Corollary prob_forall_edge_of_finset gives the exact \
    edge-subset inclusion probability p ^ |S| used in Lemma 7.13."

register_result "graph-pigeonhole-sigma-pi-sigma-pi-size" where
  title := "Alekseev et al.: exponential lower bound for semantic ΣΠΣΠ[w]-PC refutations of the \
    graph pigeonhole principle"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Theorem 7.5",
      locator := "ECCC TR26-316, Section 7.2, Theorem 7.5 (pp. 53–54)" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.eventually_exp_le_ncard_topProductTerms_graphPigeonhole,
    Cslib.Logic.PL.SemanticPC.exp_le_ncard_topProductTerms_graphPigeonhole
  ]
  corollaries := [
    Cslib.Logic.PL.SemanticPC.finrank_range_expansionOperator_graphPHPCluster_ge,
    Cslib.Logic.PL.PC.isStandard_nDivisionIdeal,
    Cslib.Logic.PL.CNF.not_satisfiable_graphPigeonhole
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by codex-source-18417 (under \
    edemaine) against the official 10 November 2026 ECCC TR26-316 PDF (Section 7.2, Theorem 7.5, \
    pp. 53–54): initial reading at efc869535efdff2310a3cef7db39dbe80b570f9c in \
    https://github.com/cslib-community/cslib-frontier/pull/18417#issuecomment-7865771020, \
    followed by source delta PASS at 6a3200edb48e7ca498c03dadbc30f48745ca6877 (2026-12-19) \
    verifying the printed p. 53 linear-base denominator w Δ (C₀ Δ) ^ w and p. 54/p. 59 \
    square-base distinction in \
    https://github.com/cslib-community/cslib-frontier/pull/18417#pullrequestreview-6425414828. \
    Agent review is not human review. TR26-316 is a preprint that is not peer reviewed."
  scope := "Over ZMod 2. For a bipartite graph G between 2 n pigeons and n holes, \
    CNF.graphPigeonhole G encodes PHP(G) on the edge variables {e : Fin (2 * n) × Fin n // \
    G e.1 e.2 = true}. Whenever IsSparseBoundaryExpander G Δ holds with 24 ln (2 n) ≤ Δ ≤ n / 512 \
    and 1 ≤ w ≤ n / 512, every semantic ΣΠΣΠ[w]-PC refutation π of PHP(G) (lines in \
    SigmaPiSigmaPi whose bottom gates lie in BitString.lowDegree (ZMod 2) _ w) satisfies \
    (1 / 4) exp (n / (2048 w (4096 Δ) ^ w)) ≤ (topProductTerms π).ncard \
    (exp_le_ncard_topProductTerms_graphPigeonhole). Theorem 7.5's second paragraph (soundness \
    only on the padded hole domain Ω_{F₀} for PHP'(G)) is used internally via nDivisionPoints \
    in the proof rather than exported as a separate public theorem. In TR26-316, the printed \
    statement of Theorem 7.5 on p. 53 has linear-base denominator w Δ (C₀ Δ) ^ w, whereas the \
    estimates at the end of its proof on p. 54 (from choosing B₀ = ⌊s / 32⌋ and k = ⌊s / 512⌋) \
    and the invocation on p. 59 use the weaker square-base denominator w Δ (C₀ Δ ^ 2) ^ w. \
    Choosing B = ⌊n / 32⌋ - 1 and k = ⌊n / 256⌋ (exploiting c s / 2 = n / 32 on the padded \
    n-division Fin n × Fin (4 * Δ)) proves the explicit linear-base bound \
    (1 / 4) exp (n / (2048 w (4096 Δ) ^ w)) (dropping the outer Δ factor), which directly implies \
    the printed p. 53 linear-base asymptotic statement \
    (1 / 4) exp (c₀ n / (w Δ (C₀ Δ) ^ w)) for 1 ≤ w ≤ ln n / ln ln n \
    (eventually_exp_le_ncard_topProductTerms_graphPigeonhole) and a fortiori the p. 54 / p. 59 \
    square-base estimate."

register_result "weak-pigeonhole-sigma-pi-sigma-pi-size" where
  title := "Alekseev et al.: sparsification and quasi-polynomial lower bound for semantic ΣΠΣΠ-PC \
    refutations of the weak pigeonhole principle"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Lemma 7.13 and Theorem 7.14",
      locator := "ECCC TR26-316, Section 7.4, Lemma 7.13 (pp. 58–59) and Theorem 7.14 (p. 59)" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.eventually_exp_le_max_sigmaPiSigmaPi_pigeonhole,
    Cslib.Logic.PL.SemanticPC.eventually_exists_sparse_expander_and_lowDegree
  ]
  corollaries := [
    Cslib.Logic.PL.SemanticPC.exists_sparse_expander_and_lowDegree,
    Cslib.Logic.PL.SemanticPC.prob_sparsification_ge,
    Cslib.Logic.PL.SemanticPC.isSemanticRefutation_restrictSigmaPiSigmaPi,
    Cslib.Logic.PL.CNF.eval_pigeonhole_extendByFalse
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by codex-source-18417 (under \
    edemaine) against the official 10 November 2026 ECCC TR26-316 PDF (Section 7.4, Lemma 7.13 \
    and Theorem 7.14, pp. 58–59): initial reading at efc869535efdff2310a3cef7db39dbe80b570f9c in \
    https://github.com/cslib-community/cslib-frontier/pull/18417#issuecomment-7865771020, \
    followed by source delta PASS at 6a3200edb48e7ca498c03dadbc30f48745ca6877 (2026-12-19) \
    verifying the top-product/bottom-monomial count vs. circuit-DAG size and p. 59 comparison in \
    https://github.com/cslib-community/cslib-frontier/pull/18417#pullrequestreview-6425414828. \
    Agent review is not human review. TR26-316 is a preprint that is not peer reviewed."
  scope := "Over ZMod 2, on the complete weak unary pigeonhole principle CNF.pigeonhole (2 * n) n. \
    Matching SigmaPiSigmaPiSize.lean, lines are recorded by the functions computed by their bottom \
    gates rather than as circuit DAG syntax trees, and size is measured by \
    max (topProductTerms π).ncard (bottomMonomials π).ncard, where bottomMonomials π collects the \
    distinct multilinear monomials occurring with non-zero coefficient in bottom gates. Any ΣΠΣΠ \
    circuit DAG whose bottom Π gates are variable monomials has size at least this maximum; \
    arbitrary circuit DAGs or literal-product bottom gates are not covered by this count alone. \
    Lemma 7.13 (prob_sparsification_ge, exists_sparse_expander_and_lowDegree, \
    eventually_exists_sparse_expander_and_lowDegree) restricts non-edge variables to false along a \
    random bipartite graph from Lemma 7.4 to kill all bottom monomials of degree > w, preserving \
    soundness on the full edge cube {0, 1}^{E(G)} (stronger than the report's restricted domain \
    Ω_G). Theorem 7.14 \
    (eventually_exp_le_max_sigmaPiSigmaPi_pigeonhole) proves exp (γ (ln n) ^ 2 / ln ln n) ≤ \
    max (topProductTerms π).ncard (bottomMonomials π).ncard for every fixed 0 < γ < 1 and all \
    sufficiently large n, strictly covering p. 59's 0 < γ < 1 / 2 because Theorem 7.14 on p. 59 \
    invokes the p. 54 square-base estimate w Δ (C₀ Δ ^ 2) ^ w, whereas our explicit Theorem 7.5 \
    achieves the linear-base exponent denominator 2048 w (4096 Δ) ^ w (matching the printed p. 53 \
    statement and dropping the outer Δ factor)."

register_result "weak-pigeonhole-res-log-size" where
  title := "Alekseev et al.: simulation of Res(log) by semantic ΣΠΣΠ-PC and quasi-polynomial \
    lower bound for the weak pigeonhole principle"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Proposition 7.15 and Corollary 7.16",
      locator := "ECCC TR26-316, Section 7.4, Proposition 7.15 (p. 60) and Corollary 7.16 \
        (pp. 60–61)" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.eventually_exp_le_resLog_pigeonhole,
    Cslib.Logic.PL.SemanticPC.eventually_exp_le_resSIsProof_pigeonhole,
    Cslib.Logic.PL.SemanticPC.IsSemanticResSRefutation.exists_sigmaPiSigmaPi_of_resLog,
    Cslib.Logic.PL.SemanticPC.IsSemanticResSRefutation.exists_sigmaPiSigmaPi
  ]
  corollaries := [
    Cslib.Logic.PL.SemanticPC.toSemanticResSRefutation_of_resSIsProof
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by codex-source-18417 (under \
    edemaine) against the official 10 November 2026 ECCC TR26-316 PDF (Section 7.4, Proposition \
    7.15 and Corollary 7.16, pp. 60–61): full reading passed at \
    efc869535efdff2310a3cef7db39dbe80b570f9c in \
    https://github.com/cslib-community/cslib-frontier/pull/18417#issuecomment-7865771020 and \
    carried forward with source delta PASS at 6a3200edb48e7ca498c03dadbc30f48745ca6877 \
    (2026-12-19) in \
    https://github.com/cslib-community/cslib-frontier/pull/18417#pullrequestreview-6425414828. \
    Agent review is not human review. TR26-316 is a preprint that is not peer reviewed."
  scope := "Over ZMod 2. A semantic Res(s) refutation IsSemanticResSRefutation s φ D of a CNF φ \
    consists of L DNF lines whose terms have list length at most s, forming an \
    IsSemanticRefutation from the clauses of φ; syntactic ResSIsProof refutations translate to \
    semantic Res(s) refutations with identical total symbol size \
    (toSemanticResSRefutation_of_resSIsProof), and IsSemanticResSRefutation allows arbitrary \
    tautologies and sound binary rules so it also subsumes syntactic Res(log) systems with \
    tautology axioms beyond ResSIsProof. Line symbol size is \
    DNF.symbolSize d = max 1 (d.map fun t => max 1 t.length).sum (counting literal occurrences \
    rather than ∧/∨ connectives, with empty terms and empty DNFs weighted 1), so total symbol \
    size S satisfies 1 ≤ L ≤ S. Proposition 7.15 translates any semantic Res(s) refutation into a \
    semantic ΣΠΣΠ-PC refutation π with (topProductTerms π).ncard ≤ S and \
    (bottomMonomials π).ncard ≤ 1 + S * 2 ^ s (exists_sigmaPiSigmaPi); for Res(log) where \
    s = Nat.clog 2 S, max (topProductTerms π).ncard (bottomMonomials π).ncard ≤ 3 * S ^ 2 \
    (exists_sigmaPiSigmaPi_of_resLog), replacing TR26-316's O(S ^ 2) circuit-DAG size bound with \
    the exact count lower-bounded by Theorem 7.14. Corollary 7.16 proves symbol size at least \
    exp (δ (ln n) ^ 2 / ln ln n) for every fixed 0 < δ < 1 / 2 and all sufficiently large n, \
    strictly covering the report's 0 < δ < 1 / 4, for both semantic \
    (eventually_exp_le_resLog_pigeonhole) and syntactic \
    (eventually_exp_le_resSIsProof_pigeonhole) Res(log) refutations of \
    CNF.pigeonhole (2 * n) n."
