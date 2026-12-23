/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii

/-!
# Collected results: Nepomnjascii's theorem
-/

register_result "nepomnjascii-tisp-alternating-linear-time" where
  title := "Nepomnjascii's theorem: polynomial time and sublinear space within \
    constant-alternation linear time"
  topic := "structural complexity"
  sources := [
    { paper := VanMelkebeek2007,
      theorem := "Lemma 3.4 (deterministic DTISP, multi-tape TM specialization) and eq. (3.6) \
        (deterministic divide-and-conquer, multi-tape TM)",
      locator := "Foundations and Trends in TCS 2(3), 2007, author PDF sat-lb-survey-fttcs.pdf \
        (SHA-256 3bed6f57), §3.2, printed pp. 231–232 / PDF pp. 35–36" },
    { paper := FortnowVanMelkebeek2000,
      theorem := "Section 3.1, eq. (3) (k-round deterministic divide-and-conquer Σ_{2k} \
        simulation, multi-tape TM specialization)",
      locator := "CCC 2000 author PostScript sat-ts-ccc00.ps (SHA-256 068d7f46), §3.1, p. 4" }
  ]
  theorems := [
    Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_sublinear_space,
    Cslib.Complexity.TISP_subset_ATIME_linear_of_sublinear_space
  ]
  corollaries := [
    Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_rpow
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against VanMelkebeek2007 \
    (https://pages.cs.wisc.edu/~dieter/Papers/sat-lb-survey-fttcs.pdf, SHA-256 3bed6f57: \
    §3.2 Lemma 3.4 & eq. (3.6) printed p. 231 / PDF p. 35, recursive discussion printed p. 232 / \
    PDF p. 36) and FortnowVanMelkebeek2000 \
    (https://pages.cs.wisc.edu/~dieter/Papers/sat-ts-ccc00.ps, SHA-256 068d7f46, §3.1 eq. (3), \
    p. 4). Opened TISP, SigmaKTIME, ATIME, and all three theorems. Historical original \
    Nepomnjascii1970 moved out of sources into scope (not inspected directly)."
  scope := "Native deterministic multi-tape Turing machines (TISP encBits), k-quantifier \
    verifier-form alternating time (SigmaKTIME over encBits, with externally quantified block \
    length L ≥ c * t n + c and verifier clocked linearly in |encProd encBits encBits (x, w)|, \
    matching native all-branches-halting alternating time only for time-constructible t n ≥ n), \
    and native alternating multi-tape machines (ATIME over encBits); the cited sources state the \
    simulation on random-access Turing machines, whereas this formalization proves it on native \
    multi-tape Turing machines. For every natural k and real ε > 0 (without requiring \
    ε < 1), TISP_subset_SigmaKTIME_linear_of_sublinear_space proves \
    TISP((n + 1)^k, ⌊n^(1 - ε)⌋₊) ⊆ SigmaKTIME c encBits id for a constant c depending on k and \
    ε (at the time-constructible bound t = id), and TISP_subset_ATIME_linear_of_sublinear_space \
    embeds the same class into native linear alternating time ATIME encBits id via \
    SigmaKTIME_id_subset_ATIME. The quantitative \
    rational-exponent form TISP_subset_SigmaKTIME_linear_of_rpow proves \
    TISP encBits t s ⊆ SigmaKTIME (2 * (2 * q * k + 2 * q + 2)) encBits id whenever \
    t n ≤ C * (n + 1)^k and s n ^ q ≤ C * (n + 1)^r with r < q. VanMelkebeek2007 Lemma 3.4 \
    states the nondeterministic superset NTS(n^d, n^(1 - ε)) ⊆ Σ_k T(n), while \
    FortnowVanMelkebeek2000 §3.1 eq. (3) and VanMelkebeek2007 eq. (3.6) give the deterministic \
    DTISP divide-and-conquer simulation formalized here. Historical credit: Nepomnjascii1970 \
    (not inspected directly)."
