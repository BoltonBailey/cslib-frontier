/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NIH.Disjointness
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Foundations.Data.BitString.Positions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal `Ω(n ^ (1 - 2 / k) / p)` streaming lower bounds for frequency moments `F_k` (`k ≥ 3`)

This module combines the multiparty number-in-hand (NIH) unique set-disjointness lower bound in
`CslibFrontier.Computability.Communication.NIH.Disjointness` with the `t`-player `p`-pass
streaming-to-NIH simulation in `CslibFrontier.Computability.Communication.NIH.Protocol` to prove
the optimal **Bar-Yossef–Jayram–Kumar–Sivakumar** (2004) and **Jayram** (2009) polynomial streaming
space lower bounds for approximating higher frequency moments `F_k` (`k ≥ 3`)
[BarYossefJayramKumarSivakumar2004, Section 3, Theorem 3.1, pp. 708–709; Section 7, Theorem 7.1],
[Jayram2009], sharpening the Alon–Matias–Szegedy `Ω(n ^ (1 - 5 / k))`
(`k ≥ 6`) bound [AlonMatiasSzegedy1999, Section 3]:

1. **`F_k` separation on `UniqueDisjointDomain t n` (`disjStream`,
   `length_disjStream_le_of_mem_uniqueDisjoint`, `freqMoment_disjStream_le_of_disjoint`,
   `pow_le_freqMoment_disjStream_of_not_disjoint`):**
   Encoding each player's `n`-bit vector as the list of its `true` indices via
   `BitString.positions` produces a concatenated stream `disjStream x : List (Fin n)` of length at
   most `n + t - 1` on every `x ∈ UniqueDisjointDomain t n`, with
   `freqMoment k (disjStream x) ≤ n` when the players are disjoint and
   `t ^ k ≤ freqMoment k (disjStream x)` when they share a unique common coordinate.
2. **Optimal `Ω(n ^ (1 - 2 / k) / p)` `p`-pass and one-pass lower bounds for `F_k` (`k ≥ 3`):**
   Choosing `t = ⌈(3 * n) ^ (1 / k)⌉` forces any randomized `p`-pass streaming algorithm (`p ≥ 1`)
   approximating `freqMoment k` (`k ≥ 3`) within relative error `0 ≤ ε < 1 / 2` and failure
   probability at most `1 / 3` on streams of length at most `2 * n` over `Fin n` to satisfy
   `(n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((p * b + 1 : ℕ) : ℝ)`
   (`freqMoment_multiPass_rpow_lower_bound`). Specializing to `p = 1` via `Algorithm.toMultiPass`
   gives the one-pass bound directly on canonical `Cslib.Streaming.Randomized`
   (`freqMoment_onePass_rpow_lower_bound`).

## Scope

Lower bounds are stated directly on `Cslib.Streaming.MultiPass.Randomized` (`PMF (MultiPass σ α β)`)
and `Cslib.Streaming.Randomized` (`PMF (Algorithm σ α β)`) using their canonical `Solves` predicates
and the standard `(1 ± ε)` frequency-moment approximation relation
`fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s`. Public randomness is free and only the
working memory `b` between stream items is charged, so the bounds apply immediately with zero
overhead to up-front / two-way-tape randomized algorithms and seed-charged algorithms (cf.
`CslibFrontier.Computability.Streaming.SeedChargedMomentLowerBound`). Because each drawn algorithm
has time-homogeneous `update : σ → α → σ` and pass-homogeneous `endPass : σ → σ`, reducing an online
fresh-coin (per-item private-coin) `p`-pass streaming algorithm (`σ → α → PMF σ`) to
`MultiPass.Randomized` by storing a `(pass, pos)` counter on streams of length at most `m` incurs
`⌈log₂ (p * (m + 1))⌉` additional bits (`⌈log₂ (m + 1)⌉` for `p = 1`, see
`CslibFrontier.Computability.Streaming.Basic`; `⌈log₂ p⌉` for pass-dependent steps), which can
dominate the `Ω(n ^ (1 - 2 / k) / p)` bound whenever `p = Ω(n ^ (1 - 2 / k) / log n)`.

## Main definitions

* `Cslib.Streaming.disjStream`: reduction from `t`-party unique set disjointness to a stream over
  `Fin n` via `BitString.positions`.

## Main results

* `Cslib.Streaming.length_disjStream_le_of_mem_uniqueDisjoint`,
  `Cslib.Streaming.freqMoment_disjStream_le_of_disjoint`,
  `Cslib.Streaming.pow_le_freqMoment_disjStream_of_not_disjoint`: stream length and `F_k` gap on
  `UniqueDisjointDomain t n`.
* `Cslib.Streaming.freqMoment_multiPass_space_lower_bound`: parametric `(t, δ)` lower bound for
  `p`-pass `F_k` approximation.
* `Cslib.Streaming.freqMoment_multiPass_rpow_lower_bound`: optimal `Ω(n ^ (1 - 2 / k) / p)`
  `p`-pass streaming lower bound for all `k ≥ 3`.
* `Cslib.Streaming.freqMoment_onePass_rpow_lower_bound`: optimal `Ω(n ^ (1 - 2 / k))` one-pass
  streaming lower bound on `Cslib.Streaming.Randomized` for all `k ≥ 3`.

## References

* [N. Alon, Y. Matias, M. Szegedy, *The space complexity of approximating the frequency
  moments*, Section 3][AlonMatiasSzegedy1999]
* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, D. Sivakumar, *An information statistics approach to
  data stream and communication complexity*, Section 3, Theorem 3.1, pp. 708–709; Section 7,
  Theorem 7.1][BarYossefJayramKumarSivakumar2004]
* [T. S. Jayram, *Hellinger strikes back: a note on the multi-party information complexity of
  AND*][Jayram2009]
-/

public section

namespace Cslib.Streaming

open Cslib.Communication

/-! ### Section 1: Reduction from `UniqueDisjointDomain t n` to `freqMoment k` -/

section DisjointnessReduction

/-- The concatenated `t`-player stream over `Fin n` encoding a `t`-party disjointness instance via
`BitString.positions`. -/
@[expose] def disjStream {t n : ℕ} (x : Fin t → BitString n) : List (Fin n) :=
  NIH.fullStream (fun _ => BitString.positions) x

private theorem count_positions {n : ℕ} (v : BitString n) (i : Fin n) :
    (BitString.positions v).count i = if v i = true then 1 else 0 := by
  simp only [List.Nodup.count (BitString.nodup_positions v), BitString.mem_positions]

private theorem count_disjStream {t n : ℕ} (x : Fin t → BitString n) (i : Fin n) :
    (disjStream x).count i = (Finset.univ.filter fun j : Fin t => x j i = true).card := by
  unfold disjStream NIH.fullStream
  rw [List.count_flatMap]
  have hmap : ((List.finRange t).map (List.count i ∘ fun j => BitString.positions (x j))).sum =
      ∑ j : Fin t, (if x j i = true then 1 else 0) := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => count_positions (x j) i
  rw [hmap, Finset.sum_boole, Nat.cast_id]

private theorem count_disjStream_eq_t {t n : ℕ} {x : Fin t → BitString n} {i : Fin n}
    (hi : ∀ j : Fin t, x j i = true) : (disjStream x).count i = t := by
  simp [count_disjStream, hi]

private theorem count_disjStream_le_one {t n : ℕ} {x : Fin t → BitString n}
    (hx : x ∈ NIH.UniqueDisjointDomain t n) {i : Fin n} (hne : ¬ ∀ j : Fin t, x j i = true) :
    (disjStream x).count i ≤ 1 := by
  rw [count_disjStream]
  rcases hx.1 i with huniq | hall
  · exact Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ =>
      huniq j₁ j₂ (Finset.mem_filter.1 hj₁).2 (Finset.mem_filter.1 hj₂).2
  · exact absurd hall hne

/-- On any input in `UniqueDisjointDomain t n` (`1 ≤ t`), the concatenated stream `disjStream x`
has length at most `n + t - 1`. -/
theorem length_disjStream_le_of_mem_uniqueDisjoint {t n : ℕ} (ht : 1 ≤ t)
    {x : Fin t → BitString n} (hx : x ∈ NIH.UniqueDisjointDomain t n) :
    (disjStream x).length ≤ n + t - 1 := by
  have hlen : (disjStream x).length = ∑ i : Fin n, (disjStream x).count i :=
    (List.sum_toFinset_count_eq_length (disjStream x)).symm.trans
      (Finset.sum_subset (Finset.subset_univ _) fun _ _ hi =>
        List.count_eq_zero.2 (mt List.mem_toFinset.2 hi))
  rw [hlen]
  by_cases hall : ∃ i₀ : Fin n, ∀ j : Fin t, x j i₀ = true
  · obtain ⟨i₀, hi₀⟩ := hall
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hc0 := count_disjStream_eq_t hi₀
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (disjStream x).count i ≤ n - 1 := by
      refine (Finset.sum_le_sum fun i hi => count_disjStream_le_one hx fun hall_i =>
        (Finset.mem_erase.1 hi).1 (hx.2 i i₀ hall_i hi₀)).trans_eq ?_
      simp [Finset.card_erase_of_mem]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ i₀)
    omega
  · have hle : ∑ i : Fin n, (disjStream x).count i ≤ n :=
      (Finset.sum_le_sum fun i _ => count_disjStream_le_one hx (not_exists.1 hall i)).trans_eq
        (by simp)
    omega

/-- On any disjoint instance (`disjointness t n x = true`) in `UniqueDisjointDomain t n`, every
coordinate occurs at most once, so `freqMoment k (disjStream x) ≤ n` for every `k ≥ 1`. -/
theorem freqMoment_disjStream_le_of_disjoint {t n k : ℕ} (hk : 1 ≤ k)
    {x : Fin t → BitString n} (hx : x ∈ NIH.UniqueDisjointDomain t n)
    (hdisj : NIH.disjointness t n x = true) :
    freqMoment k (disjStream x) ≤ n := by
  rw [freqMoment_eq_sum_of_subset (by omega : k ≠ 0) (Finset.subset_univ _)]
  have hfa : ∀ i : Fin n, ∃ j : Fin t, x j i = false := by
    simpa [NIH.disjointness] using hdisj
  refine (Finset.sum_le_sum fun i _ =>
    show (disjStream x).count i ^ k ≤ 1 from ?_).trans_eq (by simp)
  have hc1 := count_disjStream_le_one hx fun hall =>
    let ⟨j, hj⟩ := hfa i; Bool.noConfusion (hj.symm.trans (hall j))
  simpa only [one_pow] using Nat.pow_le_pow_left hc1 k

/-- On any intersecting instance (`disjointness t n x = false`), some coordinate occurs `t` times,
so `t ^ k ≤ freqMoment k (disjStream x)` for every `k ≥ 1`. -/
theorem pow_le_freqMoment_disjStream_of_not_disjoint {t n k : ℕ} (hk : 1 ≤ k)
    {x : Fin t → BitString n} (hnd : NIH.disjointness t n x = false) :
    t ^ k ≤ freqMoment k (disjStream x) := by
  have hex : ∃ i : Fin n, ∀ j : Fin t, x j i = true := by
    have hnot : ¬ ∀ i : Fin n, ∃ j : Fin t, x j i = false := by
      simpa [NIH.disjointness] using hnd
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact ⟨i, fun j => Bool.eq_true_of_not_eq_false (hi j)⟩
  obtain ⟨i₀, hi₀⟩ := hex
  rw [freqMoment_eq_sum_of_subset (by omega : k ≠ 0) (Finset.subset_univ _)]
  have hsingle : (disjStream x).count i₀ ^ k ≤ ∑ i : Fin n, (disjStream x).count i ^ k :=
    Finset.single_le_sum (f := fun i => (disjStream x).count i ^ k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  rwa [count_disjStream_eq_t hi₀] at hsingle

end DisjointnessReduction

/-! ### Section 2: Optimal `Ω(n ^ (1 - 2 / k) / p)` `p`-pass and one-pass `F_k` lower bounds -/

section FrequencyMomentBounds

/-- Reduction from `p`-pass `F_k` approximation to `t`-party NIH unique set disjointness. -/
private theorem nihEcomplexity_uniqueDisjoint_le_of_solves_freqMoment {σ : Type*}
    {n k p t m b : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hp : 0 < p) (ht : 2 ≤ t)
    (htk : 3 * n ≤ t ^ k) (hm : n + t - 1 ≤ m) {ε δ : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (μ : MultiPass.Randomized σ (Fin n) ℝ) (hSpace : μ.SpaceLE p m b)
    (hSolves : μ.Solves p δ (fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s) m) :
    ViewProtocol.PublicCoin.ecomplexity NIH.view δ (fun x z => NIH.disjointness t n x = z)
      (NIH.UniqueDisjointDomain t n) ≤ (p * t - 1) * b + 1 := by
  classical
  let thresh : ℝ := (3 / 2 : ℝ) * (n : ℝ)
  let d : ℝ → Bool := fun y => decide (y < thresh)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hdec : ∀ x ∈ NIH.UniqueDisjointDomain t n, ∀ y : ℝ,
      |y - freqMoment k (disjStream x)| ≤ ε * freqMoment k (disjStream x) →
        d y = NIH.disjointness t n x := by
    intro x hx y hy
    have hyb := abs_le.1 hy
    cases hdisj : NIH.disjointness t n x with
    | true =>
      have hFk : (freqMoment k (disjStream x) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast freqMoment_disjStream_le_of_disjoint hk hx hdisj
      have hlt : y < thresh := by
        dsimp only [thresh]
        have h1 : y ≤ (1 + ε) * (freqMoment k (disjStream x) : ℝ) := by linarith [hyb.2]
        have h2 : (1 + ε) * (freqMoment k (disjStream x) : ℝ) ≤ (1 + ε) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hFk (by linarith [hε₀])
        nlinarith
      simp [d, hlt]
    | false =>
      have hFk : (t ^ k : ℝ) ≤ (freqMoment k (disjStream x) : ℝ) := by
        exact_mod_cast pow_le_freqMoment_disjStream_of_not_disjoint hk hdisj
      have hge : thresh ≤ y := by dsimp only [thresh]; cast_nlinarith
      simp [d, not_lt.2 hge]
  have hlen : ∀ x ∈ NIH.UniqueDisjointDomain t n, (disjStream x).length ≤ m := fun x hx =>
    (length_disjStream_le_of_mem_uniqueDisjoint (by omega) hx).trans hm
  have herr : ∀ x ∈ NIH.UniqueDisjointDomain t n,
      μ.errorProb p (fun _ y => d y = NIH.disjointness t n x) (disjStream x) ≤ δ := by
    intro x hx
    unfold MultiPass.Randomized.errorProb
    refine (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ fun A ⟨hA, _⟩ => ?_)).trans (hSolves (disjStream x) (hlen x hx))
    exact fun happ => hA (hdec x hx _ happ)
  exact NIH.ecomplexity_le_of_multiPass_spaceLE μ (by omega : 0 < t) hp hSpace
    (fun _ => BitString.positions) (NIH.UniqueDisjointDomain t n) hlen d (NIH.disjointness t n) herr

/-- **Parametric `(t, δ)` `p`-pass streaming lower bound for `F_k`**
[BarYossefJayramKumarSivakumar2004, Section 3, Theorem 3.1, pp. 708–709; Section 7, Theorem 7.1],
[Jayram2009]: if `3 * n ≤ t ^ k` (`2 ≤ t`, `1 ≤ k`, `1 ≤ p`), `0 ≤ ε < 1 / 2`,
`0 ≤ δ ≤ 1 / 2`, and a randomized `p`-pass streaming algorithm `μ` uses at most `b` bits of memory
on streams of length at most `m` (`n + t - 1 ≤ m`) to approximate `freqMoment k` within relative
error `ε` and failure probability at most `δ`, then
`n * (√(1 - δ) - √δ)² / (4 * t) ≤ (p * t - 1) * b + 1`. -/
theorem freqMoment_multiPass_space_lower_bound {σ : Type*} {n k p t m b : ℕ}
    (hk : 1 ≤ k) (hp : 0 < p) (ht : 2 ≤ t) (htk : 3 * n ≤ t ^ k) (hm : n + t - 1 ≤ m)
    {ε δ : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (μ : MultiPass.Randomized σ (Fin n) ℝ) (hSpace : μ.SpaceLE p m b)
    (hSolves : μ.Solves p δ (fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s) m) :
    (n : ℝ) * ((Real.sqrt (1 - δ) - Real.sqrt δ) ^ 2 / (4 * t)) ≤
      ((p * t - 1) * b + 1 : ℕ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.cast_zero, zero_mul]
    positivity
  have hcc := nihEcomplexity_uniqueDisjoint_le_of_solves_freqMoment
    (Nat.pos_of_ne_zero hn0) hk hp ht htk hm hε₀ hε μ hSpace hSolves
  obtain ⟨π, hπ, hdepth⟩ := ViewProtocol.PublicCoin.ecomplexity_le_iff.mp hcc
  exact NIH.le_depth_of_solves_uniqueDisjoint ht hδ₀ hδ π hπ hdepth

/-- Helper: `2 ≤ ⌈(3 * n) ^ (1 / k)⌉`, `3 * n ≤ t ^ k`, `t ≤ n`, and
`t ^ 2 ≤ 12 * n ^ (2 / k)` for `k ≥ 3` and `n ≥ 4`. -/
private theorem optimal_players_bounds {n k : ℕ} (hk : 3 ≤ k) (hn : 4 ≤ n) :
    let t := Nat.ceil ((3 * n : ℝ) ^ (1 / (k : ℝ)))
    2 ≤ t ∧ 3 * n ≤ t ^ k ∧ t ≤ n ∧
      (t : ℝ) ^ 2 ≤ 12 * (n : ℝ) ^ (2 / (k : ℝ)) := by
  intro t
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3n_pos : (0 : ℝ) < (3 * n : ℝ) := by positivity
  have h3n_ge1 : (1 : ℝ) ≤ (3 * n : ℝ) := by cast_linarith
  have hr_ge1 : (1 : ℝ) ≤ (3 * n : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow h3n_ge1 (by positivity)
  have ht_ge2 : 2 ≤ t := by
    have hgt1 : ((1 : ℕ) : ℝ) < (3 * n : ℝ) ^ (1 / (k : ℝ)) := by
      have h3n_gt1 : (1 : ℝ) < (3 * n : ℝ) := by cast_linarith
      simpa only [Nat.cast_one] using Real.one_lt_rpow h3n_gt1 (by positivity)
    exact Nat.lt_ceil.2 hgt1
  have ht_pos : (0 : ℝ) < t := by cast_linarith
  have h3n_le_tk : 3 * n ≤ t ^ k := by
    have hle : (3 * n : ℝ) ^ (1 / (k : ℝ)) ≤ (t : ℝ) := Nat.le_ceil _
    exact_mod_cast (show (3 * n : ℝ) ≤ (t : ℝ) ^ k by real_log [hle])
  have ht_le_n : t ≤ n := by
    refine Nat.ceil_le.2 ?_
    have h3n_le_nk : (3 * n : ℝ) ≤ (n : ℝ) ^ k := by
      have h3n_le_n3 : 3 * n ≤ n ^ 3 := by
        have : n ^ 3 = n * (n * n) := by ring
        nlinarith
      have hn3_le_nk : n ^ 3 ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast h3n_le_n3.trans hn3_le_nk
    real_log [h3n_le_nk]
  have ht_sq : (t : ℝ) ^ 2 ≤ 12 * (n : ℝ) ^ (2 / (k : ℝ)) := by
    have ht_lt : (t : ℝ) < (3 * n : ℝ) ^ (1 / (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht_le2 : (t : ℝ) ≤ 2 * (3 * n : ℝ) ^ (1 / (k : ℝ)) := by linarith
    real_log [ht_le2, show (2 : ℝ) ≤ k by cast_linarith]
  exact ⟨ht_ge2, h3n_le_tk, ht_le_n, ht_sq⟩

/-- **Optimal `Ω(n ^ (1 - 2 / k) / p)` `p`-pass streaming space lower bound for `F_k` (`k ≥ 3`)**
[BarYossefJayramKumarSivakumar2004, Section 3, Theorem 3.1, pp. 708–709; Section 7, Theorem 7.1],
[Jayram2009]: for every `k ≥ 3`, `n ≥ 4`, `p ≥ 1`, and relative error
`0 ≤ ε < 1 / 2`, any randomized `p`-pass streaming algorithm approximating `freqMoment k` with
failure probability at most `1 / 3` on streams of length at most `2 * n` over `Fin n` using `b` bits
of memory satisfies `(n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((p * b + 1 : ℕ) : ℝ)`. -/
theorem freqMoment_multiPass_rpow_lower_bound {σ : Type*} {n k p b : ℕ}
    (hk : 3 ≤ k) (hn : 4 ≤ n) (hp : 0 < p) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (μ : MultiPass.Randomized σ (Fin n) ℝ) (hSpace : μ.SpaceLE p (2 * n) b)
    (hSolves : μ.Solves p (1 / 3) (fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s) (2 * n)) :
    (n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((p * b + 1 : ℕ) : ℝ) := by
  let t := Nat.ceil ((3 * n : ℝ) ^ (1 / (k : ℝ)))
  obtain ⟨ht2, h3n, htn, htsq⟩ := optimal_players_bounds hk hn
  have hcc := nihEcomplexity_uniqueDisjoint_le_of_solves_freqMoment
    (by omega : 0 < n) (by omega : 1 ≤ k) hp ht2 h3n (by omega : n + t - 1 ≤ 2 * n)
    hε₀ hε μ hSpace hSolves
  obtain ⟨π, hπ, hdepth⟩ := ViewProtocol.PublicCoin.ecomplexity_le_iff.mp hcc
  have hnat72 : n ≤ 72 * t * ((p * t - 1) * b + 1) :=
    NIH.le_depth_of_solves_uniqueDisjoint_one_third ht2 π hπ hdepth
  have h72 : (n : ℝ) ≤ 72 * (t : ℝ) * (((p * t - 1) * b + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat72
  have hcomb : ((t : ℝ)) * (((p * t - 1) * b + 1 : ℕ) : ℝ) ≤
      (t : ℝ) ^ 2 * ((p * b + 1 : ℕ) : ℝ) := by
    have hnat : t * ((p * t - 1) * b + 1) ≤ t * t * (p * b + 1) := by
      have hsub : (p * t - 1) * b ≤ p * t * b := Nat.mul_le_mul_right b (Nat.sub_le _ 1)
      have h1 : t * ((p * t - 1) * b + 1) ≤ t * (p * t * b + 1) :=
        Nat.mul_le_mul_left t (Nat.add_le_add_right hsub 1)
      have h2 : t * (p * t * b + 1) ≤ t * t * (p * b + 1) := by
        have ht1 : t ≤ t * t := Nat.le_mul_self t
        have hring : t * (p * t * b) = t * t * (p * b) := by ring
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, hring]
        exact Nat.add_le_add_left ht1 _
      exact h1.trans h2
    have hcast : (t : ℝ) * (((p * t - 1) * b + 1 : ℕ) : ℝ) ≤
        ((t * t : ℕ) : ℝ) * ((p * b + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [sq, Nat.cast_mul] using hcast
  have hn_le : (n : ℝ) ≤ 864 * (n : ℝ) ^ (2 / (k : ℝ)) * ((p * b + 1 : ℕ) : ℝ) := by
    calc (n : ℝ)
        ≤ 72 * ((t : ℝ) * (((p * t - 1) * b + 1 : ℕ) : ℝ)) := by linarith
      _ ≤ 72 * ((t : ℝ) ^ 2 * ((p * b + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomb (by norm_num)
      _ ≤ 72 * ((12 * (n : ℝ) ^ (2 / (k : ℝ))) * ((p * b + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_right htsq (Nat.cast_nonneg _)
      _ = 864 * (n : ℝ) ^ (2 / (k : ℝ)) * ((p * b + 1 : ℕ) : ℝ) := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow_split : (n : ℝ) = (n : ℝ) ^ (2 / (k : ℝ)) * (n : ℝ) ^ (1 - 2 / (k : ℝ)) := by real_log
  rw [hrpow_split] at hn_le
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 / (k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  nlinarith

/-- **Optimal `Ω(n ^ (1 - 2 / k))` one-pass streaming space lower bound for `F_k` (`k ≥ 3`)**
directly on canonical `Cslib.Streaming.Randomized`
[BarYossefJayramKumarSivakumar2004, Section 3, Theorem 3.1, pp. 708–709; Section 7, Theorem 7.1],
[Jayram2009]: for every `k ≥ 3`, `n ≥ 4`, and `0 ≤ ε < 1 / 2`, every one-pass
randomized streaming algorithm approximating `freqMoment k` within relative error `ε` and error at
most `1 / 3` on streams of length at most `2 * n` over `Fin n` using `b` bits of memory satisfies
`(n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((b + 1 : ℕ) : ℝ)`. -/
theorem freqMoment_onePass_rpow_lower_bound {σ : Type*} {n k b : ℕ}
    (hk : 3 ≤ k) (hn : 4 ≤ n) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (μ : Streaming.Randomized σ (Fin n) ℝ)
    (hSpace : μ.SpaceLE (2 * n) b)
    (hSolves : μ.Solves (1 / 3) (fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s) (2 * n)) :
    (n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((b + 1 : ℕ) : ℝ) := by
  simpa only [one_mul] using freqMoment_multiPass_rpow_lower_bound hk hn one_pos hε₀ hε
    (μ.map Algorithm.toMultiPass) (MultiPass.Randomized.spaceLE_map_toMultiPass hSpace)
    (MultiPass.Randomized.solves_map_toMultiPass hSolves)

end FrequencyMomentBounds

end Cslib.Streaming
