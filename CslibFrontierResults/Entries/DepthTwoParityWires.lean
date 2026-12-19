/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.DepthTwoParityWires

/-! # Collected result: depth-two threshold circuits for parity need `Ω(n² / log n)` wires -/

register_result "depth-two-threshold-parity-skip-wire-elimination" where
  title := "Skip-wire elimination: depth-two parity circuits slice the cube"
  topic := "circuit complexity"
  sources := [
    { paper := ZhouLi2026,
      theorem := "Lemma C.1 (Depth-2 Skip-Wire Elimination)",
      locator := "Appendix C, p. 19 (arXiv:2612.00239v3)" },
    { paper := PaturiSaks1994,
      theorem := "Lemmas 1–2 and the remark on Problem 1",
      locator := "Information and Computation 112(2):257–272 (1994), §4, pp. 262–263" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.D2.exists_slices_of_flip
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by source17838_9b781b at head \
    9b781bf, requested by edemaine on 2026-12-19: \
    https://github.com/cslib-community/cslib-frontier/pull/17838#issuecomment-7869422627 \
    (PASS; not human review, no rebuild or full proof review). It compared the statement with \
    arXiv:2612.00239v3, Appendix C, Lemma C.1, p. 19, and with PaturiSaks1994 (Information and \
    Computation 112(2), 1994), §4, Lemmas 1–2 and the remark on Problem 1, pp. 262–263."
  scope := "For a depth-two threshold circuit on N + 1 bits with arbitrary real bottom weights and \
    thresholds, arbitrary real skip wires from the inputs to the output and arbitrary real output \
    weights (WeightedThreshold.D2), whose output flips whenever one input bit flips (so it \
    computes parity or its negation), constructs for every input i a family of 2 · r_i affine \
    forms on Fin N → Bool that slices every edge of the cube (Cslib.BitString.EdgeSlicing.Slices), \
    where r_i is the number of bottom gates reading i with nonzero weight; the source states this \
    as: input i is read by at least S(N) / 2 bottom gates. The forms in the proof are the \
    witnesses ± w_gi + Σ_l w_g,succAbove(l) y_l − θ'_g, two per reader g. ZhouLi2026 Lemma C.1 \
    assumes at least three inputs; the Lean statement holds for every N, so it extends the source \
    to one and two inputs. Gates fire at ≥ threshold. PaturiSaks1994 works with integer weights \
    and layered circuits; the real-weight version with skip wires is the one of ZhouLi2026."

register_result "depth-two-threshold-parity-wire-count" where
  title := "Depth-two threshold circuits for parity on N + 1 bits need \
    (N + 1)N / (2(20 · Nat.log 3 N + 8)) wires"
  topic := "circuit complexity"
  sources := [
    { paper := ZhouLi2026,
      theorem := "Lemma C.1 (Depth-2 Skip-Wire Elimination)",
      locator := "Appendix C, p. 19 (arXiv:2612.00239v3)" },
    { paper := PaturiSaks1994,
      theorem := "Lemmas 1–2 and the remark on Problem 1",
      locator := "Information and Computation 112(2):257–272 (1994), §4, pp. 262–263" },
    { paper := WangZhang2026,
      theorem := "Theorem 1.1, inequality (2)",
      locator := "§1.1, p. 2 (arXiv:2612.20555v1)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.mul_le_wireCount_of_computes_parity_of_depth_le_two
  ]
  corollaries := [
    Cslib.Circuits.Boolean.WeightedThreshold.D2.inputWires_ge,
    Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.mul_le_wires_of_parity
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by source17838_9b781b at head \
    9b781bf, requested by edemaine on 2026-12-19: \
    https://github.com/cslib-community/cslib-frontier/pull/17838#issuecomment-7869422627 \
    (PASS; not human review, no rebuild or full proof review). It compared the statement with \
    arXiv:2612.00239v3, Appendix C, Lemma C.1, p. 19; PaturiSaks1994 (Information and \
    Computation 112(2), 1994), §4, Lemmas 1–2 and the remark on Problem 1, pp. 262–263; and \
    arXiv:2612.20555v1, §1.1, p. 2, inequality (2). No source states this bound with these \
    constants; it combines the skip-wire elimination with WangZhang2026 Theorem 1.1 (2)."
  scope := "Every c : Circuit WeightedThreshold.signature (N + 1) 1 with c.depth ≤ 2 computing \
    parity (N + 1) has (N + 1) · N ≤ 2 · (20 · Nat.log 3 N + 8) · c.wireCount; the same bound \
    holds for the input wires of a WeightedThreshold.D2 circuit whose output flips with every \
    input bit (D2.inputWires_ge) and for a gate of level at most two of a leveled circuit \
    (ImpagliazzoPaturiSaks.mul_le_wires_of_parity). Every input is read by at least \
    N / (2 · (20 · Nat.log 3 N + 8)) bottom gates; WangZhang2026 supplies the factor \
    20 · Nat.log 3 N + 8 for N ≥ 1, and for N = 0 the inequality is trivial. This improves \
    le_of_computes_parity_of_depth_le_two (n ≤ 6K² for n · K wires, about n^(3/2) wires) \
    asymptotically; for small n the two exact inequalities can order differently. The \
    existing construction exists_goldenRatio_parity_circuit at depth two uses O(n²) wires, so \
    the bound is tight up to the logarithmic factor."
