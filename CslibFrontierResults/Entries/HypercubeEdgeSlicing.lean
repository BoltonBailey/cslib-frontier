/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing

/-! # Collected result: hypercube edge slicing needs `Ω(n / log n)` hyperplanes -/

register_result "hypercube-edge-slicing-wang-zhang" where
  title := "Hypercube edge slicing needs n / (20⌊log₃ n⌋ + 8) hyperplanes"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := WangZhang2026,
      theorem := "Theorem 1.1, inequality (2)",
      locator := "§1.1, p. 2 (statement); §2, pp. 2–7 (proof, assembled in §2.4, p. 7) \
        (arXiv:2612.20555v1)" }
  ]
  theorems := [
    Cslib.BitString.EdgeSlicing.slicing_bound
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by \
    reviewer-codex-edemaine-17837-source, requested by edemaine on 2026-12-19: \
    https://github.com/cslib-community/cslib-frontier/pull/17837#pullrequestreview-6421108000 \
    (not human review, no rebuild or full proof review). It compared the statement with \
    arXiv:2612.20555v1, Theorem 1.1, inequality (2), §1.1, p. 2, and its specialization in \
    §2.4, p. 7; the Lean statement, the locator and the n = 0 case match. Earlier, an \
    author-commissioned agent check in a separate context (Claude Code, 2026-12-18, paper and \
    public statements only) found the statement faithful. The source is an unrefereed preprint \
    whose main result and proofs the authors state were produced by AI models and verified by \
    the human author (§3, p. 7)."
  scope := "For real offsets b : Fin m → ℝ and coefficients a : Fin m → Fin n → ℝ such that the \
    affine forms L_j(x) = b_j + Σ_k a_jk · signVal (x k) slice every edge of the cube strictly \
    (for every x and every coordinate i some j has L_j(x) · L_j(update x i (!x i)) < 0), proves \
    n ≤ (20 · Nat.log 3 n + 8) · m, the division-free form of S(n) ≥ n / (20⌊log₃ n⌋ + 8); the \
    source states it for n ≥ 1, and for n = 0 it is trivial. Only inequality (2) is formalized; \
    inequality (1) (general a > 1, k ≥ 1), n = O(m log(2h)) and (3) are not stated. Proof \
    deviations: expectations are replaced by unnormalized sums; Lemma 2.1 is proved by finite \
    sums over the cube (splitting into coordExpect and derivative) instead of by Fourier \
    analysis; Lemma 2.3 is summed over all rows instead of the support of each column, which \
    gives the same final constant since that support has size at most m."
