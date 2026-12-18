/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.IMM

/-! # Influence Maximization via Martingales on the randomized word RAM -/

register_result "imm-word-ram" where
  title := "IMM on a preprocessed indexed-Bernoulli Word-RAM"
  topic := "algorithmic game theory"
  sources := [
    { paper := TangShiXiao2015, theorem := "Theorem 4",
      locator := "SIGMOD 2015, §3.4, p. 1545, Algorithms 1–3 and §2.2, pp. 1540–1541" }
  ]
  theorems := [Cslib.Algorithms.WordRAM.immRun_spec]
  review := .externalAgentReviewed
  reviewNote := "On 2026-12-18 the outside-fleet agent reviewer-codex-edemaine-18086-source \
    checked immRun_spec at commit 628a87615a69b02fa6da2f64da50dd74f652568b against the SIGMOD \
    2015 proceedings, §§2.2–2.3, Algorithms 1–3, equations (5), (6), (9), Theorem 4 and its \
    proof on pp. 1553–1554. The agent accepted the preprocessed sampling model in this review \
    https://github.com/cslib-community/cslib-frontier/pull/18086#pullrequestreview-6405765222 \
    Earlier on 2026-12-18, a non-author Codex agent in the authoring fleet checked the files \
    matching 609e963d3a except for removal of an unused proof import in FloorMul. \
    The earlier check records the reviewed blobs at \
    https://github.com/cslib-community/cslib-frontier/pull/18086#issuecomment-7828052536"
  scope := "For any triggering model on n ≥ 2 vertices and m edges, 1 ≤ k ≤ n, \
    0 < ε ≤ 1 and ℓ ≥ 0, the same program returns exactly k seeds, achieves a \
    (1 − 1/e − ε) approximation with probability at least 1 − n^(−ℓ), and takes at most \
    256 · 66050 (n + m)(k + ℓ) ln(n)/ε² instructions in expectation through the first halt. \
    The approximation factor is positive for ε < 1 − 1/e and the probability lower bound \
    is positive for ℓ > 0. A uniform root draw and an indexed Bernoulli trial at an exact \
    conditional bias each cost one instruction. The program builds the thresholds from \
    four floor-preserving ratios. Their entries and the sample horizon are polynomial \
    in n, k, ℓ and 1/ε. The width condition 2^w > immWordBound requires \
    w = Ω(log(n + m + ℓ + 1/ε) + Δ), where Δ is the maximum in-degree. Row histories \
    require Ω(n) bits for linear Δ even under independent cascade. The bias index space \
    can span the CSR stride times 2^max(1,Δ) slots. Graph and bias preprocessing, \
    parameter conversion, fair-bit simulation and external decoding are outside the clock."
