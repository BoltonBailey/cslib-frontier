/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSegregator
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup

/-!
# Collected results: PPST multi-pushdown segregator and `Σ₄TIME` speedup
-/

register_result "ppst-multi-pushdown-segregator" where
  title := "Paul–Pippenger–Szemerédi–Trotter: O(r·N / log* N) segregator for multi-pushdown \
    computation graphs"
  topic := "time complexity"
  sources := [
    { paper := PaulPippengerSzemerediTrotter1983,
      theorem := "Theorem 2.1 and Lemma 2.2 (Segregator Theorem for H_r(N))",
      locator := "FOCS 1983 author copy 34.pdf (Georgia Tech, 10 pp., SHA-256 9189e594), \
        Section 2 printed pp. 430–432 (PDF pp. 2–4; Thm. 2.1 & Lemma 2.2 p. 431 / PDF p. 3, \
        proof pp. 431–432 / PDF pp. 3–4)" }
  ]
  theorems := [
    Cslib.Complexity.PPST.exists_segregator_multiPushdown_logStar
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against PaulPippengerSzemerediTrotter1983 \
    https://trotter.math.gatech.edu/papers/34.pdf (10 pp., SHA-256 9189e594, FOCS 1983 §2 \
    printed pp. 430–432 / PDF pp. 2–4, Thm. 2.1 & Lemma 2.2 printed p. 431 / PDF p. 3). \
    Paywalled HopcroftPaulValiant1977 moved out of sources as historical credit. Verified \
    MultiPushdownGraph, ancestorsAvoiding, and exists_segregator_multiPushdown_logStar."
  scope := "For every r : ℕ, there exists N₀ ≥ 1 such that every r-pushdown computation DAG \
    G : MultiPushdownGraph r N (a union of r non-crossing DAGs on Fin N) with N ≥ N₀ admits a \
    segregator J : Finset (Fin N) containing ⟨N - 1, _⟩ with \
    #J ≤ 8 * (r + 1) * N / (Nat.logStar N + 1) + 2 and every surviving ancestor cone bounded by \
    #(ancestorsAvoiding G J v) ≤ 1 + 16 * r * N / (Nat.logStar N + 1) (matching the O(r·N / \
    log* N) order of Theorem 2.1, which gives 15 r N / log* N and 6 N / log* N for N ≥ 16). \
    Historical credit for block-respecting computation graphs and separator methods: \
    Hopcroft–Paul–Valiant (1977) (paywalled, not in sources)."

register_result "ppst-dtime-sigma-four-speedup" where
  title := "Paul–Pippenger–Szemerédi–Trotter: DTIME(t) within Σ₄TIME(n + t / log* t)"
  topic := "time complexity"
  sources := [
    { paper := PaulPippengerSzemerediTrotter1983,
      theorem := "Theorem 3.3 (Δ_0(f) ⊆ Σ_4(f / log* f)), Lemmas 3.1–3.2, and Section 4 \
        (Theorem 4.3 instantiation)",
      locator := "FOCS 1983 author copy 34.pdf (Georgia Tech, 10 pp., SHA-256 9189e594), \
        Section 3 printed pp. 433–434 (PDF pp. 5–6) and Section 4 printed pp. 434–435 (PDF \
        pp. 6–7; Thm. 4.3 p. 435 / PDF p. 7)" }
  ]
  theorems := [
    Cslib.Complexity.PPST.DTIME_subset_SigmaFourTIME_div_logStar,
    Cslib.Complexity.PPST.DTIME_mul_logStar_subset_SigmaFourTIME_id
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against PaulPippengerSzemerediTrotter1983 \
    https://trotter.math.gatech.edu/papers/34.pdf (10 pp., SHA-256 9189e594, FOCS 1983 §3 \
    Lemmas 3.1–3.2 p. 433 / PDF p. 5, Thm. 3.3 pp. 433–434 / PDF pp. 5–6, §4 Thm. 4.3 \
    pp. 434–435 / PDF pp. 6–7). Verified DTIME, SigmaKTIME, \
    DTIME_subset_SigmaFourTIME_div_logStar, and DTIME_mul_logStar_subset_SigmaFourTIME_id."
  scope := "Native deterministic multi-tape Turing machines (DTIME encBits t, arbitrary fixed \
    number of work tapes, constant factors absorbed) simulated in 4-quantifier (3-alternation) \
    verifier time (SigmaKTIME 4 encBits, a threshold-monotone verifier class with externally \
    quantified block length L ≥ c * s(n) + c and verifier clocked linearly in \
    |encProd encBits encBits (x, w)| = Θ(n + L)). DTIME_subset_SigmaFourTIME_div_logStar proves \
    DTIME encBits t ⊆ SigmaKTIME 4 encBits (fun n => n + t n / (Nat.logStar (t n) + 1)) for \
    every t : ℕ → ℕ with no time-constructibility hypothesis and without assuming t n ≥ n \
    (the explicit n + term absorbs linear input reading); however, SigmaKTIME 4 encBits s matches \
    native all-branches-halting Σ₄-ATM time O(s(n)) only when \
    s(n) = n + t(n) / (Nat.logStar (t n) + 1) is time-constructible (for non-constructible s, L \
    acts as a free unary clock), and only the s = id bridge SigmaKTIME_id_subset_ATIME is \
    currently formalized in Lean. DTIME_mul_logStar_subset_SigmaFourTIME_id derives the \
    linear-time corollary DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ SigmaKTIME 4 \
    encBits id (which embeds into native ATIME encBits id via SigmaKTIME_id_subset_ATIME). \
    Theorem 4.3's strict linear-time separation Δ_0(n) ⊊ Σ_{1,2}(n) is not formalized here."
