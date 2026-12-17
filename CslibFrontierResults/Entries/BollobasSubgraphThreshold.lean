/-
Copyright (c) 2026 Samuel Schlesinger, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.SubgraphThreshold

/-!
# Collected results: Bollobás's small-subgraph threshold theorem
-/

register_result "bollobas-subgraph-threshold" where
  title := "Bollobás's small-subgraph threshold theorem in binomial random graphs"
  topic := "probability"
  sources := [
    { paper := FriezeKaronski2016,
      theorem := "Theorem 5.3",
      locator := "Chapter 5, Section 5.1, Theorem 5.3 (pp. 75–79, Small Subgraphs: Thresholds)" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_isContained_zero,
    Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_isContained_one
  ]
  review := .recorded
  scope := "For any finite simple graph H : SimpleGraph W ([Finite W]) and edge-probability \
    sequence p : ℕ → unitInterval, proves both halves of Bollobás's small-subgraph threshold \
    in G(Fin n, p n) against FriezeKaronski2016 §5.1 Theorem 5.3 (pp. 75–79, author-hosted \
    August 7, 2026 PDF, source check verified in ja-claude-rev-17320-1216 \
    #issuecomment-7763463714; 0-statement also matching Theorem 5.2 and the proof of \
    Theorem 5.3): the 0-statement if some subgraph J of H satisfies \
    n ^ v(J) * p(n) ^ e(J) → 0, and the 1-statement if every nonempty-edge subgraph J of H \
    satisfies n ^ v(J) * p(n) ^ e(J) → ∞. Deviation from Frieze–Karoński Theorem 5.3: \
    hypotheses are stated directly per subgraph rather than via \
    p(n) * n ^ (1 / m(H)) → 0 / ∞, and the equivalence between these formulations (when \
    H.edgeSet.Nonempty) is not proved in Lean. Edgeless boundary (H.edgeSet = ∅): every subgraph \
    J has e(J) = 0 so n ^ v(J) * p(n) ^ 0 ≥ 1 for n ≥ 1 (making the 0-statement hypothesis \
    unsatisfiable), while the 1-statement holds with probability 1 for all n ≥ |W| since ⊥ ⊑ G \
    whenever |W| ≤ n. AlonSpencer2016 §4.4 Theorem 4.4.2 covers the balanced-graph special case; \
    JansonLuczakRucinski2000 Chapter 3 gives a parallel exposition."
