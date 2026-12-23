/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.MCSP.SharpMagnification.AsymptoticHash
import CslibFrontier.Computability.MCSP.SharpMagnification.AsymptoticMagnification
import CslibFrontier.Computability.MCSP.SharpMagnification.ExplicitExpanderWalkHash

/-!
# Collected results: Chen–Li–Yang explicit sharp `B₂` hash family and asymptotic magnification
-/

register_result "cly22-polylog-seed-b2-hash" where
  title := "Chen–Li–Yang: explicit o(log⁵ n)-seed (2n + O(n / log log n))-size almost-universal \
    B₂ hash family"
  topic := "circuit complexity"
  sources := [
    { paper := ChenLiYang2022,
      theorem := "Construction 5 and Theorem 3.9 (explicit polylogarithmic-seed almost-universal \
        B₂ hash family); Construction 4 and Lemma 3.5 (expander-walk B₂ hash)",
      locator := "CCC 2022 (LIPIcs Vol. 234, Art. 23, DOI 10.4230/LIPIcs.CCC.2022.23), §3.3, \
        printed pp. 23:20–23:22 (PDF pp. 20–22)" }
  ]
  theorems := [
    Cslib.MCSP.SharpMagnification.clyFinalHashB2_asymptotic_step,
    Cslib.MCSP.SharpMagnification.clyFinalSeedLen_isLittleO_log_pow_five,
    Cslib.MCSP.SharpMagnification.computableInPolyTime_clyFinalHashEval
  ]
  corollaries := [
    Cslib.MCSP.SharpMagnification.explicitExpanderWalkHashB2_asymptotic_step
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against ChenLiYang2022 \
    (https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.23/\
    LIPIcs.CCC.2022.23.pdf, LIPIcs Vol. 234 Art. 23, 37 pp., printed p. 23:k = PDF p. k, SHA-256 \
    160f471faa3d451081fab41d73e16fb56cad059bd978ab7f1d8e49d73b5d4992: §3.3 Construction 4 & Lemma \
    3.5 printed p. 23:20 / PDF p. 20, Construction 5 & Theorem 3.9 printed pp. 23:21–23:22 / PDF \
    pp. 21–22; secondary ECCC TR22-086 mirror was anti-bot-gated and not re-fetched). Checked \
    clyFinalHashB2_asymptotic_step, clyFinalSeedLen_isLittleO_log_pow_five, and \
    computableInPolyTime_clyFinalHashEval; scope discloses β = 2 specialization, omitted CC⁰[2] \
    depth/wire bounds, and internal substitutes."
  scope := "Constructs a uniform polynomial-time computable (ComputableInPolyTime) binary-seeded \
    almost-universal B₂ hash family clyFinalHashB2 / clyFinalHashEval for every output-length \
    schedule ℓ eventually satisfying 1 ≤ ℓ n ≤ (Nat.log 2 n) ^ 2 / \
    (1280 * Nat.log 2 (Nat.log 2 n)). \
    Achieves B₂ circuit size at most 2 * n + 2 * (n / (Nat.log 2 n) ^ 2) * ℓ n + 1 ≤ \
    2 * n + n / (32 * Nat.log 2 (Nat.log 2 n)) + 1, collision probability at most \
    3 * Real.exp (-(ℓ n : ℝ) / 20480), and binary seed length clyFinalSeedLen n (ℓ n) ≤ \
    7000000 * ℓ n * (Nat.log 2 n) ^ 3 = o((Nat.log 2 n) ^ 5). Deviations from CLY22 §3.3 \
    Theorem 3.9 and Lemma 3.5: specializes Theorem 3.9 to β = 2 (rather than arbitrary \
    β ∈ (0, 2]); omits CC⁰[2] wire-complexity bounds and B₂ depth log n + O(1); does not assert \
    𝔽₂-linearity in the registered theorem types; certifies polynomial-time evaluation \
    (ComputableInPolyTime) of expwHashEval / clyFinalHashEval rather than polynomial-time \
    circuit-description sampling (circuits are extracted via Classical.choose); uses alternative \
    internal components inside clyModerateHashB2 (greedy high-girth graphs, iterated Luby–Rackoff \
    Feistel walks, and exact k-wise independent polynomial hashing instead of Constructions 2–3's \
    Lazebnik–Ustimenko / KNR / AGHP k-wise components) and a 1/10-biased powering space with the \
    lazy 16-regular shear-translation expander in explicitExpanderWalkHashB2_asymptotic_step; and \
    states concrete library constants rather than asymptotic O-notation."

register_result "cly22-asymptotic-hardness-magnification" where
  title := "Chen–Li–Yang: asymptotic sharp hardness magnification for sparse NTIME languages and \
    explicit B₂ obstructions"
  topic := "circuit complexity"
  sources := [
    { paper := ChenLiYang2022,
      theorem := "Theorems 4.1, 4.5, 1.2, and 1.3; Lemma 4.2; Definition 4.4",
      locator := "CCC 2022 (LIPIcs Vol. 234, Art. 23, DOI 10.4230/LIPIcs.CCC.2022.23), §1.2 \
        printed pp. 23:5–23:7 (PDF pp. 5–7), §4.1 printed pp. 23:24–23:26 (PDF pp. 24–26), and \
        §4.3 printed pp. 23:27–23:28 (PDF pp. 27–28)" }
  ]
  theorems := [
    Cslib.MCSP.SharpMagnification.exists_probB2_of_hashedSlice_complexity_le,
    Cslib.MCSP.SharpMagnification.asymptotic_sparse_NTIME_magnification_theorem41,
    Cslib.MCSP.SharpMagnification.asymptotic_sparse_NP_magnification_subexp,
    Cslib.MCSP.SharpMagnification.asymptotic_sparse_NP_not_SizeAtTop_pow,
    Cslib.MCSP.SharpMagnification.asymptotic_sparse_subexp_NTIME_not_NEXP_subset_PPoly,
    Cslib.MCSP.SharpMagnification.asymptotic_explicitObstruction_magnification_theorem45,
    Cslib.MCSP.SharpMagnification.asymptotic_polyTime_explicitObstruction_magnification,
    Cslib.MCSP.SharpMagnification.asymptotic_quasipoly_explicitObstruction_not_EXP_subset_PPoly
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against ChenLiYang2022 \
    (https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.23/\
    LIPIcs.CCC.2022.23.pdf, LIPIcs Vol. 234 Art. 23, 37 pp., printed p. 23:k = PDF p. k, SHA-256 \
    160f471faa3d451081fab41d73e16fb56cad059bd978ab7f1d8e49d73b5d4992: §1.2 Theorems 1.2–1.3 \
    printed pp. 23:5–23:7 / PDF pp. 5–7, §4.1 Theorem 4.1 & Lemma 4.2 printed pp. 23:24–23:26 / \
    PDF pp. 24–26, §4.3 Definition 4.4 & Theorem 4.5 printed pp. 23:27–23:28 / PDF pp. 27–28; \
    secondary ECCC TR22-086 mirror was anti-bot-gated and not re-fetched). Checked all eight \
    magnification theorems in AsymptoticMagnification.lean; scope discloses concrete library \
    constants, β = 2, and padding/monotonicity hypotheses."
  scope := "Formalizes CLY22 Lemma 4.2, Theorem 4.1, Theorem 1.2, Theorem 1.3, Definition 4.4 \
    (ExplicitObstruction), and Theorem 4.5 with its P and EXP corollaries over multi-tape Turing \
    machines (DTIME, NTIME, P, NP, EXP, NEXP over encBits) and fan-in-2 circuits (B₂ circuits \
    fullInterpretation on the hardness side; eventual De Morgan circuit-size class \
    Boolean.SizeAtTop and Boolean.PPolyOn on the conclusion side, ruling out finite-language \
    degeneracies). Uses concrete B₂ lower-bound threshold \
    2 * n + n / (16 * Nat.log 2 (Nat.log 2 n)), literal 1/5 exponent via Nat.nthRoot 5, sparsity \
    schedules 1 ≤ s n with 61440 * s n ≤ clyPolylogMaxOutputLength n (sparse NTIME) and \
    81920 * s n ≤ clyPolylogMaxOutputLength n (explicit obstructions), and one-sided error \
    (2 ^ s n : ℝ)⁻¹. Deviations from CLY22: (1) asymptotic_sparse_NTIME_magnification_theorem41 \
    specializes exists_probB2_of_hashedSlice_complexity_le's sharper s(n)-dependent bound \
    2 * n + 2 * clyModerateWidth n * (61440 * s n) + 1 + (sizeD + 2) to the uniform worst-case \
    threshold 2 * n + n / (16 * Nat.log 2 (Nat.log 2 n)) matching Theorems 1.2, 1.3, and 4.5, \
    which yields a stronger hardness hypothesis (weaker magnification) whenever \
    s(n) = o(log² n / log log n); (2) fixing β = 2 and concrete library constants tightens \
    admitted sparsity to n^{α(n) / 78,643,200} (sparse NTIME) and obstruction size to \
    n^{α(n) / 104,857,600} compared with Theorems 1.2 and 1.3's literal n^{α(n)}; (3) Theorem 4.1 \
    uses an explicit unary-padding schedule (P, PT) with existential outer exponent ^ d on \
    m + PT m + 1, and Theorem 4.5 assumes Monotone T and includes an additive \
    2 ^ (K * (Nat.nthRoot 5 m + 1)) term and outer exponent ^ D; (4) uses Boolean.SizeAtTop with \
    integer 5th roots and encodes explicit obstructions via encObstructionList from unary 1 ^ n \
    in ComputableInOWithOutput time and workspace O(T n)."
