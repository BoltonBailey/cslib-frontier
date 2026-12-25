/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Yao / information-theoretic `Ω(k log (n / k))` heavy-hitter space lower bounds

This module proves one-pass streaming space lower bounds for heavy hitters and simultaneous
(for-all / `ℓ_∞`) additive point-query frequency estimation directly on canonical
`Cslib.Streaming.Randomized` algorithms (`CslibFrontier.Computability.Streaming.Basic`), matching
the deterministic upper bound of [MisraGries1982] in
`CslibFrontier.Computability.Streaming.MisraGries`:

* **Candidate-set recovery (`heavyHitters_randomized_space_lower_bound`):** any randomized
  public-coin streaming algorithm over `Fin n` (`1 ≤ k`, `1 ≤ n`) outputting a set `T` of size at
  most `2 * k` containing every `(1 / (2 * k))`-heavy hitter with error at most `1 / 3` on streams
  of length at most `k` requires `k * log₂ (n / (4 * k)) - 1 ≤ b` bits.
* **Simultaneous (for-all / `ℓ_∞`) point-query frequency estimation
  (`heavyHitters_pointQuery_randomized_space_lower_bound`):** any randomized public-coin streaming
  algorithm over `Fin n` (`1 ≤ k`, `1 ≤ n`) that simultaneously estimates every item count
  `a : Fin n` within additive error `≤ s.length / (2 * k + 1)` in a single random draw with error
  at most `1 / 3` on streams of length at most `k` requires `k * log₂ (n / (4 * k)) - 1 ≤ b` bits.
  By a union bound over `Fin n`, the same lower bound applies to per-query (for-each) estimators
  with failure probability at most `1 / (3 * n)`
  (`heavyHitters_pointQuery_forEach_randomized_space_lower_bound`).

## Scope

* **Insert-only public-coin model:** All lower bounds are proved on canonical insert-only
  `Cslib.Streaming.Randomized` algorithms over `List (Fin n)` with free public randomness;
  turnstile heavy-hitter algorithms are outside this module.
* **Simultaneous (for-all / `ℓ_∞`) vs. per-query (for-each) point queries:**
  `heavyHitters_pointQuery_randomized_space_lower_bound` places `∀ a : Fin n` inside `μ.Solves`,
  requiring all `n` point queries to succeed simultaneously in a single random draw. This is
  strictly stronger than the per-query (for-each) guarantee of
  `Cslib.Streaming.solves_countSketchRandom` in `CslibFrontier.Computability.Streaming.CountSketch`
  (where the query `a` is quantified outside `Solves`). Under the weaker for-each `1 / 3`
  guarantee, the `Ω(k log (n / k))` lower bound is false in public-coin `Cslib.Streaming.Randomized`
  (for example, at `k = 1`, hashing `Fin n` uniformly into `Fin 3` achieves for-each error `≤ 1 / 3`
  using `2` bits of state for every `n`); the union-bound threshold `1 / (3 * n)` is recorded in
  `heavyHitters_pointQuery_forEach_randomized_space_lower_bound`.

## Main results

* `Cslib.Streaming.heavyHitters_randomized_space_lower_bound`,
  `Cslib.Streaming.heavyHitters_pointQuery_randomized_space_lower_bound`,
  `Cslib.Streaming.heavyHitters_pointQuery_forEach_randomized_space_lower_bound`: `Ω(k log (n / k))`
  Yao / information-theoretic counting lower bounds for heavy hitters, simultaneous (for-all /
  `ℓ_∞`) additive point queries, and per-query (for-each) additive point queries at failure
  probability `≤ 1 / (3 * n)` (matching the upper bound of [MisraGries1982]).

## References

* [J. Misra and D. Gries, *Finding repeated elements*][MisraGries1982]
-/

public section

namespace Cslib.Streaming

open Finset
open scoped BigOperators ENNReal

/-- Yao averaging over a finite set `P`: if every `x ∈ P` fails `good A x` with probability at most
`1 / 3` under `μ`, then some `A ∈ μ.support` satisfies `good A x` on at least `(2 / 3) * |P|`
elements of `P`. -/
private theorem exists_alg_good_card_ge {α β : Type*}
    (μ : PMF α) (P : Finset β) (good : α → β → Prop) [∀ a b, Decidable (good a b)]
    (herr : ∀ x ∈ P, (μ.toOuterMeasure {a | ¬ good a x}).toReal ≤ 1 / 3) :
    ∃ a ∈ μ.support, (2 / 3 : ℝ) * (P.card : ℝ) ≤ ((P.filter fun x => good a x).card : ℝ) := by
  have hbad_sum : ∑ x ∈ P, (μ.toOuterMeasure {a | ¬ good a x}).toReal ≤
      (1 / 3 : ℝ) * (P.card : ℝ) := by
    calc ∑ x ∈ P, (μ.toOuterMeasure {a | ¬ good a x}).toReal
        ≤ ∑ _x ∈ P, (1 / 3 : ℝ) := Finset.sum_le_sum herr
      _ = (1 / 3 : ℝ) * (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_seed : Summable fun a => (μ a).toReal := Probability.PMF.summable_toReal μ
  have htsum_one : ∑' a, (μ a).toReal = 1 := Probability.PMF.tsum_toReal μ
  have hmeas_eq (x : β) :
      (μ.toOuterMeasure {a | ¬ good a x}).toReal =
        ∑' a, ({a | ¬ good a x} : Set α).indicator (fun a => (μ a).toReal) a := by
    rw [PMF.toOuterMeasure_apply]
    ennreal_to_real
  have hswap : ∑' a, (μ a).toReal * ((P.filter fun x => ¬ good a x).card : ℝ) ≤
      (1 / 3 : ℝ) * (P.card : ℝ) := by
    have heq : (∑' a, (μ a).toReal * ((P.filter fun x => ¬ good a x).card : ℝ)) =
        ∑ x ∈ P, (μ.toOuterMeasure {a | ¬ good a x}).toReal := by
      simp_rw [hmeas_eq]
      rw [← Summable.tsum_finsetSum fun x _ => hsum_seed.indicator _]
      refine tsum_congr fun a => ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases hx : ¬ good a x <;> simp [Set.indicator, hx]
    exact heq.le.trans hbad_sum
  by_contra hno
  push Not at hno
  have hbad_gt (a : α) (ha : a ∈ μ.support) :
      (1 / 3 : ℝ) * (P.card : ℝ) < ((P.filter fun x => ¬ good a x).card : ℝ) := by
    cast_linarith [hno a ha, Finset.card_filter_add_card_filter_not (s := P) (fun x => good a x)]
  have hgt : ∀ a, (μ a).toReal * ((1 / 3 : ℝ) * (P.card : ℝ)) ≤
      (μ a).toReal * ((P.filter fun x => ¬ good a x).card : ℝ) := fun a => by
    by_cases ha : a ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hbad_gt a ha).le ENNReal.toReal_nonneg
    · rw [(μ.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have hstrict : (μ a₀).toReal * ((1 / 3 : ℝ) * (P.card : ℝ)) <
      (μ a₀).toReal * ((P.filter fun x => ¬ good a₀ x).card : ℝ) :=
    mul_lt_mul_of_pos_left (hbad_gt a₀ ha₀)
      (ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (PMF.apply_ne_top μ a₀))
  have hsum_bad : Summable fun a => (μ a).toReal * ((P.filter fun x => ¬ good a x).card : ℝ) :=
    (hsum_seed.mul_right (P.card : ℝ)).of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
      (fun a => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ENNReal.toReal_nonneg)
  have hlt_tsum := Summable.tsum_lt_tsum hgt hstrict (hsum_seed.mul_right _) hsum_bad
  rw [tsum_mul_right, htsum_one, one_mul] at hlt_tsum
  linarith

/-- A deterministic `b`-bit algorithm recovering `k`-element subsets inside candidate sets of size
at most `2 * k` can succeed on at most `2 ^ b * 2 ^ (2 * k)` subsets of `Fin n`. -/
private theorem card_good_heavyHitters_le {σ : Type*} {n k b : ℕ}
    (A : Algorithm σ (Fin n) (Finset (Fin n))) (hsp : A.SpaceLE k b) :
    let P := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    (P.filter fun S => (A.run S.toList).card ≤ 2 * k ∧ S ⊆ A.run S.toList).card ≤
      2 ^ b * 2 ^ (2 * k) := by
  classical
  intro P
  obtain ⟨enc, henc⟩ := hsp
  set G := P.filter fun S => (A.run S.toList).card ≤ 2 * k ∧ S ⊆ A.run S.toList
  have hfiber_le (msg : Cslib.BitString b) :
      (G.filter fun S => enc (A.state S.toList) = msg).card ≤ 2 ^ (2 * k) := by
    by_cases hne : (G.filter fun S => enc (A.state S.toList) = msg).Nonempty
    · obtain ⟨S₀, hS₀⟩ := hne
      have hS₀_mem := Finset.mem_filter.mp hS₀
      have hS₀_good := (Finset.mem_filter.mp hS₀_mem.1).2
      have hsub : (G.filter fun S => enc (A.state S.toList) = msg) ⊆
          (A.run S₀.toList).powerset := by
        intro S hS
        have hSm := Finset.mem_filter.mp hS
        have hreachS : A.state S.toList ∈ A.reachable k :=
          A.state_mem_reachable (by
            rw [Finset.length_toList,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSm.1).1).2])
        have hreachS₀ : A.state S₀.toList ∈ A.reachable k :=
          A.state_mem_reachable (by
            rw [Finset.length_toList,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₀_mem.1).1).2])
        have hrun_eq : A.run S.toList = A.run S₀.toList :=
          congrArg A.output (henc hreachS hreachS₀ (hSm.2.trans hS₀_mem.2.symm))
        rw [Finset.mem_powerset, ← hrun_eq]
        exact (Finset.mem_filter.mp hSm.1).2.2
      calc (G.filter fun S => enc (A.state S.toList) = msg).card
          ≤ (A.run S₀.toList).powerset.card := Finset.card_le_card hsub
        _ = 2 ^ (A.run S₀.toList).card := Finset.card_powerset _
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hS₀_good.1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hpart := (Finset.sum_card_fiberwise_eq_card_filter G
    (Finset.univ : Finset (Cslib.BitString b))
    fun S => enc (A.state S.toList)).symm
  have hfilt : G.filter (fun S =>
      enc (A.state S.toList) ∈ (Finset.univ : Finset (Cslib.BitString b))) = G := by simp
  rw [hfilt] at hpart
  calc G.card = ∑ msg : Cslib.BitString b, (G.filter fun S => enc (A.state S.toList) = msg).card :=
      hpart
    _ ≤ ∑ _msg : Cslib.BitString b, 2 ^ (2 * k) := Finset.sum_le_sum fun msg _ => hfiber_le msg
    _ = 2 ^ b * 2 ^ (2 * k) := by simp [Fintype.card_bool, Fintype.card_fin]

private theorem log_lower_bound_of_choose_le {n k b : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hle : (2 / 3 : ℝ) * (n.choose k : ℝ) ≤ ((2 ^ b * 2 ^ (2 * k) : ℕ) : ℝ)) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) - 1 ≤ (b : ℝ) := by
  have hchoose_lb : ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := Cslib.div_pow_le_choose hkn
  have hpow : ((2 ^ b * 2 ^ (2 * k) : ℕ) : ℝ) = (2 : ℝ) ^ b * (4 : ℝ) ^ k := by
    push_cast
    rw [pow_mul]
    norm_num
  have hcomb : (1 / 2 : ℝ) * ((n : ℝ) / (4 * (k : ℝ))) ^ k ≤ (2 : ℝ) ^ b := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hrew : ((n : ℝ) / (4 * (k : ℝ))) ^ k * (4 : ℝ) ^ k = ((n : ℝ) / (k : ℝ)) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    have h1 : (2 / 3 : ℝ) * ((n : ℝ) / (k : ℝ)) ^ k ≤ (2 : ℝ) ^ b * (4 : ℝ) ^ k := by
      nlinarith [hchoose_lb, hle, hpow]
    have h2 : (1 / 2 : ℝ) * ((n : ℝ) / (4 * (k : ℝ))) ^ k * (4 : ℝ) ^ k ≤
        (2 : ℝ) ^ b * (4 : ℝ) ^ k := by
      have hnn : 0 ≤ ((n : ℝ) / (k : ℝ)) ^ k := by positivity
      nlinarith [hrew]
    exact le_of_mul_le_mul_right h2 h4k_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  real_log [Real.logb, hcomb]

/-- **Randomized `Ω(k log (n / k))` space lower bound for heavy hitters** (Yao /
information-theoretic counting bound, matching the deterministic upper bound of [MisraGries1982] in
`CslibFrontier.Computability.Streaming.MisraGries`): any randomized public-coin streaming algorithm
over `Fin n` (`1 ≤ k`, `1 ≤ n`) using at most `b` bits of memory on streams of length at most `k`
that outputs a candidate set `T` of size at most `2 * k` containing every `(1 / (2 * k))`-heavy
hitter (`s.length < 2 * k * s.count a → a ∈ T`) with error at most `1 / 3` satisfies
`k * log₂ (n / (4 * k)) - 1 ≤ b`. -/
theorem heavyHitters_randomized_space_lower_bound {σ : Type*} {n k b : ℕ}
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (μ : Randomized σ (Fin n) (Finset (Fin n)))
    (hsolves : μ.Solves (1 / 3) (fun s T =>
      T.card ≤ 2 * k ∧ ∀ a : Fin n, s.length < 2 * k * s.count a → a ∈ T) k)
    (hspace : μ.SpaceLE k b) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) - 1 ≤ (b : ℝ) := by
  classical
  by_cases hkn : k ≤ n
  · set P : Finset (Finset (Fin n)) := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    have hP_card : P.card = n.choose k := by
      simp [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let good (A : Algorithm σ (Fin n) (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
      (A.run S.toList).card ≤ 2 * k ∧ S ⊆ A.run S.toList
    have herr : ∀ S ∈ P, (μ.toOuterMeasure {A | ¬ good A S}).toReal ≤ 1 / 3 := fun S hS => by
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hlen : S.toList.length ≤ k := by rw [Finset.length_toList, hScard]
      refine (Probability.PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans
        (hsolves S.toList hlen)
      intro hspec
      apply hA
      refine ⟨hspec.1, fun a ha => hspec.2 a ?_⟩
      have hmem : a ∈ S.toList := Finset.mem_toList.mpr ha
      rw [Finset.length_toList, hScard, List.Nodup.count (Finset.nodup_toList S)]
      simp only [hmem, ↓reduceIte, mul_one]
      omega
    obtain ⟨A, hA_supp, hA_good⟩ := exists_alg_good_card_ge μ P good herr
    have hG_le : ((P.filter fun S => good A S).card : ℝ) ≤ ((2 ^ b * 2 ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast card_good_heavyHitters_le A (hspace A hA_supp)
    rw [hP_card] at hA_good
    exact log_lower_bound_of_choose_le hk1 hkn (hA_good.trans hG_le)
  · have hdiv_le : (n : ℝ) / (4 * (k : ℝ)) ≤ 1 := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [div_le_one (by positivity)]
      cast_linarith [Nat.lt_of_not_le hkn]
    have hlog_le : Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) ≤ 0 :=
      Real.logb_nonpos one_lt_two (by positivity) hdiv_le
    have hmul_le : (k : ℝ) * Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hlog_le
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith

/-- **Randomized `Ω(k log (n / k))` space lower bound for simultaneous (for-all / `ℓ_∞`) additive
point-query frequency estimation** (Yao / information-theoretic counting bound, matching the
deterministic upper bound of [MisraGries1982] via `Cslib.Streaming.MisraGries.count_sub_div_le_run`
at `2 * k` counters): any randomized public-coin streaming algorithm over `Fin n` (`1 ≤ k`,
`1 ≤ n`) with memory at most `b` bits on streams of length at most `k` that simultaneously
estimates every item frequency `a : Fin n` within additive error `≤ s.length / (2 * k + 1)` in a
single random draw (with `∀ a : Fin n` inside `μ.Solves`, unlike the per-query for-each guarantee
of `Cslib.Streaming.solves_countSketchRandom`) with failure probability at most `1 / 3` satisfies
`k * log₂ (n / (4 * k)) - 1 ≤ b`. -/
theorem heavyHitters_pointQuery_randomized_space_lower_bound {σ : Type*} {n k b : ℕ}
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (μ : Randomized σ (Fin n) (Fin n → ℝ))
    (hsolves : μ.Solves (1 / 3) (fun s est =>
      ∀ a : Fin n, |est a - (s.count a : ℝ)| ≤ (s.length : ℝ) / (2 * (k : ℝ) + 1)) k)
    (hspace : μ.SpaceLE k b) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) - 1 ≤ (b : ℝ) := by
  classical
  let post : (Fin n → ℝ) → Finset (Fin n) :=
    fun est => Finset.univ.filter fun a => (1 / 2 : ℝ) ≤ est a
  let μ' : Randomized σ (Fin n) (Finset (Fin n)) := μ.map fun A => A.reduce [] id post
  have hsp : μ'.SpaceLE k b :=
    Randomized.SpaceLE.map_reduce [] (by simpa using hspace) id post
  have hsol : μ'.Solves (1 / 3) (fun s T =>
      T.card ≤ 2 * k ∧ ∀ a : Fin n, s.length < 2 * k * s.count a → a ∈ T) k := by
    intro s hs
    have hhalf : (s.length : ℝ) / (2 * (k : ℝ) + 1) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
      cast_linarith [hs]
    refine (Randomized.errorProb_map_reduce_le μ [] id post s fun est hest => ?_).trans
      (by simpa using hsolves s hs)
    simp only [List.nil_append, List.map_id] at hest
    refine ⟨?_, ?_⟩
    · have hsub : post est ⊆ s.toFinset := by
        intro a ha
        have hge : (1 / 2 : ℝ) ≤ est a := (Finset.mem_filter.mp ha).2
        rw [List.mem_toFinset]
        by_contra hnot
        have hc0 : s.count a = 0 := List.count_eq_zero.mpr hnot
        have hle := hest a
        rw [hc0, Nat.cast_zero, sub_zero] at hle
        linarith [(abs_le.mp hle).2]
      calc (post est).card
          ≤ s.toFinset.card := Finset.card_le_card hsub
        _ ≤ s.length := List.toFinset_card_le s
        _ ≤ k := hs
        _ ≤ 2 * k := by omega
    · intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
      have hc1 : 1 ≤ s.count a := by
        by_contra h0
        push Not at h0
        have : s.count a = 0 := by omega
        rw [this, mul_zero] at ha
        omega
      cast_linarith [hc1, (abs_le.mp (hest a)).1]
  exact heavyHitters_randomized_space_lower_bound hk1 hn1 μ' hsol hsp

/-- **For-each union-bound corollary of `heavyHitters_pointQuery_randomized_space_lower_bound`**:
any randomized public-coin streaming algorithm over `Fin n` (`1 ≤ k`, `1 ≤ n`) with memory at most
`b` bits on streams of length at most `k` that achieves the per-query (for-each) additive error
bound `≤ s.length / (2 * k + 1)` with failure probability at most `1 / (3 * n)` for each fixed
`a : Fin n` satisfies the simultaneous (for-all / `ℓ_∞`) guarantee at error `1 / 3` by a union
bound over `Fin n`, and hence `k * log₂ (n / (4 * k)) - 1 ≤ b`. -/
theorem heavyHitters_pointQuery_forEach_randomized_space_lower_bound {σ : Type*} {n k b : ℕ}
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (μ : Randomized σ (Fin n) (Fin n → ℝ))
    (hsolves : ∀ a : Fin n, μ.Solves (1 / (3 * (n : ℝ))) (fun s est =>
      |est a - (s.count a : ℝ)| ≤ (s.length : ℝ) / (2 * (k : ℝ) + 1)) k)
    (hspace : μ.SpaceLE k b) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) - 1 ≤ (b : ℝ) := by
  refine heavyHitters_pointQuery_randomized_space_lower_bound hk1 hn1 μ (fun s hs => ?_) hspace
  let E : Fin n → Set (Algorithm σ (Fin n) (Fin n → ℝ)) := fun a =>
    {A | ¬ |A.run s a - (s.count a : ℝ)| ≤ (s.length : ℝ) / (2 * (k : ℝ) + 1)}
  have hsub : {A | ¬ ∀ a : Fin n, |A.run s a - (s.count a : ℝ)| ≤
      (s.length : ℝ) / (2 * (k : ℝ) + 1)} ⊆ ⋃ a : Fin n, E a := by
    intro A hA
    push Not at hA
    obtain ⟨a, ha⟩ := hA
    exact Set.mem_iUnion.mpr ⟨a, not_le.mpr ha⟩
  have hfin (a : Fin n) : μ.toOuterMeasure (E a) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [← (μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
      exact μ.toOuterMeasure.mono (Set.subset_univ _)
  have hunion : μ.toOuterMeasure (⋃ a : Fin n, E a) ≤ ∑ a : Fin n, μ.toOuterMeasure (E a) :=
    (MeasureTheory.measure_iUnion_le E).trans_eq (tsum_fintype _)
  have hle : (μ.toOuterMeasure {A | ¬ ∀ a : Fin n, |A.run s a - (s.count a : ℝ)| ≤
      (s.length : ℝ) / (2 * (k : ℝ) + 1)}).toReal ≤
      ∑ a : Fin n, (μ.toOuterMeasure (E a)).toReal := by
    rw [← ENNReal.toReal_sum fun a _ => hfin a]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun a _ => hfin a)
      ((μ.toOuterMeasure.mono hsub).trans hunion)
  have hsum : ∑ a : Fin n, (μ.toOuterMeasure (E a)).toReal ≤ 1 / 3 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ∑ a : Fin n, (μ.toOuterMeasure (E a)).toReal
        ≤ ∑ _a : Fin n, (1 / (3 * (n : ℝ))) := Finset.sum_le_sum fun a _ => hsolves a s hs
      _ = (n : ℝ) * (1 / (3 * (n : ℝ))) := by simp [nsmul_eq_mul]
      _ = 1 / 3 := by field_simp
  exact hle.trans hsum

end Cslib.Streaming
