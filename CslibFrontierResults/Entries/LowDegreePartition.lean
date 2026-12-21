/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Digraph.LowDegreePartition

/-! # Low-degree layered DAG partitioning via edge-subdivision cables -/

register_result "shalunov-low-degree-dag-partition" where
  title := "Low-degree layered DAG partition via edge-subdivision cables (rounded §§3.1–3.2 bounds)"
  topic := "combinatorics"
  sources := [
    { paper := Shalunov2026,
      theorem := "§§3.1–3.2 cable construction \
        (rounded combinatorial form of Lemma 15(1)–(3) and Lemma 5)",
      locator := "LIPIcs.CCC.2026.3 (published HTML), \
        §§3.1–3.2 (and §1 Lemma 5, §3 Lemma 15)" }
  ]
  theorems := [
    Cslib.ForMathlib.Digraph.exists_lowDegree_dag_partition_two,
    Cslib.ForMathlib.Digraph.exists_lowDegree_dag_partition
  ]
  corollaries := [
    Cslib.ForMathlib.Digraph.cableNumLayers_le,
    Cslib.ForMathlib.Digraph.cableNumLayers_sub_one_lt,
    Cslib.ForMathlib.Digraph.cableNumLayers_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent reviewer-neon-6a8b-pr9330 checked Shalunov2026 \
    (published Dagstuhl LIPIcs HTML LIPIcs.CCC.2026.3.html, SHA-256 \
    f3ff8c4cec12b7fc50a0008e1fbe0ca44cdecf93df11c04fc5abceee0614b616, §§1–3: Lemma 5, §2 \
    definitions, Lemma 15, §§3.1–3.2) in PR #9330; outside-fleet primary-source review \
    reviewer-codex-edemaine (review 6187386952) and cold review rev-ext-9330-91a47d at 2e94e9101e \
    verified the universe-polymorphic {V : Type u} statements and required narrowing the \
    presentation to the rounded §§3.1–3.2 cable-construction bounds (leaving the unrounded \
    Lemma 5 / Lemma 15(3) bounds and O(log s)-space computability open) in \
    https://github.com/cslib-community/cslib-frontier/pull/9330."
  scope := "Purely combinatorial digraph formalization over Mathlib's Digraph, Relation.Acyclic, \
    and Cslib.LayeredDigraph proving the rounded cable-construction bounds of [Shalunov2026] \
    §§3.1–3.2 (exists_lowDegree_dag_partition for general d' ≤ d + 1 and \
    exists_lowDegree_dag_partition_two for d' = 2): part sizes ≤ b, quotient in-degree ≤ d', and \
    strict layering / directed path lengths < cableNumLayers s d d' b = \
    ⌈s / ⌊(d' - 1) * b / d⌋⌉ (with 0 < d and no b ≤ s restriction). Explicitly leaves two parts \
    of the published statements open: (1) the unrounded bounds of §1 Lemma 5 (< d * s / b) and §3 \
    Lemma 15(3) (≤ (d / (d' - 1)) * (s / b)) on non-divisible parameters (e.g. s = 4, d = 2, \
    b = 3 gives < 4 vs < 8/3, and s = 3, d = d' = 2, b = 3 gives 3 layers vs 2; \
    cableNumLayers_sub_one_lt and cableNumLayers_eq recover the unrounded rational bound under \
    d ∣ (d' - 1) * b and initBlockSize d d' b ∣ s, while cableNumLayers_le gives \
    ≤ 2 * d * s / ((d' - 1) * b) + 1 unconditionally), and (2) the O(log s)-space computability \
    clause of §3 Lemma 15 (deliberate combinatorial boundary of Foundations/Combinatorics/Digraph)."
