/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
import CslibFrontier.Computability.Complexity.Classes.BPP.HardnessTradeoffs

/-!
# Collected results: targeted HSG refutation and worst-case hardness-vs-randomness tradeoffs
-/

register_result "chen-tell-williams-targeted-hsg-refutation" where
  title := "Equivalence of PromiseBPP ⊆ PromiseP, class-uniform DTIME[n^k] targeted hitting-set \
    generators, and dense-relation single-witness finding (after Chen–Tell–Williams)"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ChenTellWilliams2023,
      theorem := "Theorem 3.16 and Section 6.1 / Theorem 6.4",
      locator := "ECCC TR23-105, §3.3 printed p. 23 (PDF p. 25) and §6.1 printed p. 50 \
        (PDF p. 52)" }
  ]
  theorems := [
    Cslib.Complexity.PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation
  ]
  corollaries := [
    Cslib.Complexity.BPP_eq_P_of_targetedHSGExists,
    Cslib.Complexity.RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG
  ]
  review := .recorded
  reviewNote := "Primary ECCC TR23-105 PDF (SHA-256 5f5f68585d2a76c7; FOCS 2023 pagination \
    unverified; AndreevClementiRolim1998 paywalled/unverified) read by authoring agent on \
    2026-12-07 UTC; definitions upgraded from per-verifier to class-uniform DTIME[n^k] targeted \
    HSGs with universal-TM union bridge; not yet independently re-checked against the primary \
    ECCC PDF or human-reviewed."
  scope := "Native multi-tape Turing-machine equivalence on encBits between PromiseBPP encBits ⊆ \
    PromiseP encBits, class-uniform TargetedHSGExists (∀ p k, ∃ H ∈ FP, ∀ D ∈ DTIME (· ^ k), \
    ∀ᶠ N, ∀ x of length N, density ≥ 1 / 2 → H x hits D (x, ·)), and SingleWitnessRefuterExists \
    (deterministic polynomial-time single-witness finding for ≥ 1 / 2-dense polynomial-time \
    relations). Likewise FrequentlyTargetedHSGExists quantifies a single H and shared infinite \
    length set S before ∀ D ∈ DTIME (· ^ k). Combines Theorem 3.16's bit-by-bit prefix-density \
    search-to-decision witness finding with universal-TM enumeration and Lautemann shift-covering \
    (historical credit: AndreevClementiRolim1998, paywalled/unverified). Streaming str-TISP and \
    TC⁰ hard-function refutation characterizations (Chen–Tell–Williams Theorems 1.1–1.2, 6.1, \
    Corollary 6.5) are not formalized here."

register_result "arora-barak-hardness-randomness-tradeoffs" where
  title := "Worst-case E circuit hardness implies BPP ⊆ QP, BPP ⊆ SUBEXP, and infinitely-often \
    derandomization"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := AroraBarak07,
      theorem := "Corollary 16.6, Theorem 16.10, Corollary 17.25, and Theorem 17.31",
      locator := "web draft dated 2007-01-08, §16.1–16.2 printed pp. 285–287 (PDF pp. 301–303) \
        and §17.6–17.8 printed pp. 341, 346 (PDF pp. 357, 362)" },
    { paper := ImpagliazzoWigderson1997,
      theorem := "Theorems 2–4",
      locator := "STOC 1997 author PDF, §2 p. 4" }
  ]
  theorems := [
    Cslib.Complexity.BPP_subset_quasiPoly_of_eventually_two_pow_rpow_le_complexity,
    Cslib.Complexity.BPP_subset_subexp_of_forall_poly_le_complexity
  ]
  corollaries := [
    Cslib.Complexity.PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity,
    Cslib.Complexity.BPP_subset_ioP_of_frequently_two_pow_le_complexity,
    Cslib.Complexity.MA_subset_ioNP_of_frequently_two_pow_le_complexity
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source verification by up-rev-12185-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377) \
    against AroraBarak07 web draft 2007-01-08 PDF (SHA-256 da0881782a35bde6) and \
    ImpagliazzoWigderson1997 STOC 1997 author PDF (SHA-256 96f01e08264ed90d; ACM proceedings \
    pagination and SudanTrevisanVadhan2001 JCSS 62(2) not checked), extending the Lean \
    statement audit by up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260); \
    not human review."
  scope := "Arbitrary type α and encoding enc : α ↪ List Bool, using De Morgan circuit gate count \
    (Cslib.Circuits.Boolean.complexity) on the hardness side and native MultiTapeTM classes \
    (E encBits, DTIME, BPP, PromiseBPP, MA, NP, SUBEXP, InfinitelyOften, InfinitelyOftenPromise) \
    on the derandomization side. Proves subexponential worst-case E hardness (2 ^ (n ^ ε)) implies \
    BPP ⊆ QP and superpolynomial worst-case E hardness (∀ k, n ^ k) implies BPP ⊆ SUBEXP via \
    scheduled Nisan–Wigderson PRGs and variable-block STV encoding (historical credit: \
    SudanTrevisanVadhan2001), plus infinitely-often exponential E hardness implications for \
    i.o.-PromiseP, i.o.-P, and i.o.-NP."
