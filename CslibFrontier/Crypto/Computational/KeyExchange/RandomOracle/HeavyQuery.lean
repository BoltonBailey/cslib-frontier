/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.AdaptiveEve

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Markov

/-!
# Heavy-Query Eavesdropper (`heavyQueryEve`)

This module defines the unconditioned Layer 2 heavy-query eavesdropper `heavyQueryEve P δ`
stepping toward the Impagliazzo–Rudich / Barak–Mahmoody random-oracle key-exchange separation
attacks tracked at https://github.com/cslib-community/cslib-frontier/issues/13735. Citations to
`[ImpagliazzoRudich1989]` and `[BarakMahmoody2009]` are from bibliographic metadata only
(`references.bib`). It proves expected-query bounds (`≤ totalBudget / δ`, hence
`≤ 2 * totalBudget ^ 2 / ε` for `δ = ε / (2 * totalBudget)`), Markov tail and truncation-loss
bounds, and the unconditional independent-intersection bound (`≤ P.partyBudget false * δ`)
across arbitrary rounds.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryPick`: greedy query selector
  picking an uncached `δ`-heavy query relative to the current transcript prefix.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve`: cache produced by running
  `heavyQueryPick` across all protocol rounds.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_expected_queries_le`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_expected_queries_quad`:
  expected-query upper bounds for `heavyQueryEve`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveCache_markov_tail`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_markov_tail`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.truncated_eve_recovery_loss_le`:
  Markov tail and truncation loss bounds for budget-capped execution.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryPick_valid_no_heavy`:
  round-halting no-heavy-query property.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_indep_intersection_le`:
  unconditional independent-intersection bound `≤ P.partyBudget false * δ` across arbitrary rounds.

## References

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Unconditioned Heavy-Query Eavesdropper (`heavyQueryEve`) -/

/-- Query picker for `heavyQueryEve δ`: selects an uncached query `q` with
`Pr_real[q ∈ Q_A ∪ Q_B | T_{≤ r+1}, E] ≥ δ` if one exists. -/
@[expose] noncomputable def heavyQueryPick (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds) (T_r : Fin (r.val + 1) → Msg) (E : ROCache Query Digest) :
    Option Query :=
  open Classical in
  if h : ∃ q : Query, E q = none ∧
      δ * realPrefixCacheProb P (r.val + 1) r.isLt E T_r ≤
        realPrefixQueryProb P (r.val + 1) r.isLt E T_r q then
    some (Classical.choose h)
  else none

/-- Cache produced by `heavyQueryEve δ` after running all rounds of protocol `P`. -/
@[expose] noncomputable def heavyQueryEve (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) : ROCache Query Digest :=
  eveMultiRoundCache P (heavyQueryPick P δ) H T

/-- **Expected Query Bound for `heavyQueryEve δ`**: across arbitrary rounds,
`E[|E_final|] ≤ P.totalBudget / δ`. -/
theorem heavyQueryEve_expected_queries_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      (μ x).toReal * ((roCacheDom (heavyQueryEve P δ H T)).card : ℝ)) ≤
      (P.totalBudget : ℝ) / δ := by
  apply adaptiveEve_expected_queries_le P (heavyQueryPick P δ) δ hδ
  intro r T_r E q hpick _
  unfold heavyQueryPick at hpick
  split_ifs at hpick with hex
  injection hpick with hq; rw [← hq]; exact (Classical.choose_spec hex).2

/-- Quadratic expected-query bound for `δ = ε / (2 * q)`: `E[|E_final|] ≤ 2 * q ^ 2 / ε`. -/
theorem heavyQueryEve_expected_queries_quad (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (ε : ℝ) (hε : 0 < ε) (hq : 0 < P.totalBudget) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let δ := ε / (2 * (P.totalBudget : ℝ))
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      (μ x).toReal * ((roCacheDom (heavyQueryEve P δ H T)).card : ℝ)) ≤
      2 * (P.totalBudget : ℝ) ^ 2 / ε := by
  intro μ δ
  have hqR : (0 : ℝ) < P.totalBudget := Nat.cast_pos.mpr hq
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hqR)
  refine (heavyQueryEve_expected_queries_le P δ hδ).trans_eq ?_
  rw [div_div_eq_mul_div, ← mul_assoc, mul_comm (P.totalBudget : ℝ) 2, mul_assoc, ← sq]

/-- Generic Markov tail bound for any deterministic cache `eveCache H T` whose expected support
size under `fullPrefixLaw P P.rounds le_rfl` is at most `B`. -/
theorem eveCache_markov_tail (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (eveCache : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest)
    (Q_max : ℕ) (hQ : 0 < Q_max) (B : ℝ)
    (hexp : (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        (fullPrefixLaw P P.rounds le_rfl x).toReal * ((roCacheDom (eveCache H T)).card : ℝ)) ≤ B) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (μ.toOuterMeasure
      {x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl |
        let (H, T, _, _) := x
        Q_max < (roCacheDom (eveCache H T)).card}).toReal ≤
      B / (Q_max : ℝ) := by
  intro μ
  have hmarkov : (Q_max : ℝ≥0∞) * μ.toOuterMeasure
        {x | let (H, T, _, _) := x; Q_max < (roCacheDom (eveCache H T)).card} ≤
      ∑ x, μ x * ((roCacheDom (eveCache x.1 x.2.1)).card : ℝ≥0∞) := by
    calc (Q_max : ℝ≥0∞) * μ.toOuterMeasure
          {x | let (H, T, _, _) := x; Q_max < (roCacheDom (eveCache H T)).card}
        ≤ (Q_max : ℝ≥0∞) * μ.toOuterMeasure
            {x | (Q_max : ℝ≥0∞) ≤ ((roCacheDom (eveCache x.1 x.2.1)).card : ℝ≥0∞)} :=
          mul_le_mul_of_nonneg_left
            (μ.toOuterMeasure.mono fun _ hx =>
              show (Q_max : ℝ≥0∞) ≤ _ from Nat.cast_le.mpr (Nat.le_of_lt hx)) zero_le
      _ ≤ ∑' x, μ x * ((roCacheDom (eveCache x.1 x.2.1)).card : ℝ≥0∞) :=
          Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum μ
            (fun x => ((roCacheDom (eveCache x.1 x.2.1)).card : ℝ≥0∞)) Q_max
      _ = ∑ x, μ x * ((roCacheDom (eveCache x.1 x.2.1)).card : ℝ≥0∞) := tsum_fintype _
  have hterm : ∀ x, μ x * ((roCacheDom (eveCache x.1 x.2.1)).card : ℝ≥0∞) ≠ ⊤ := fun _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.natCast_ne_top _)
  have hmarkovR := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun x _ => hterm x) hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun x _ => hterm x] at hmarkovR
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hmarkovR
  exact (le_div_iff₀ (Nat.cast_pos.mpr hQ)).mpr ((mul_comm _ _).trans_le (hmarkovR.trans hexp))

/-- Markov tail bound: probability that `heavyQueryEve δ` exceeds `Q_max` queries is at most
`P.totalBudget / (δ * Q_max)`. -/
theorem heavyQueryEve_markov_tail (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) (Q_max : ℕ) (hQ : 0 < Q_max) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (μ.toOuterMeasure
      {x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl |
        let (H, T, _, _) := x
        Q_max < (roCacheDom (heavyQueryEve P δ H T)).card}).toReal ≤
      (P.totalBudget : ℝ) / (δ * (Q_max : ℝ)) := by
  rw [← div_div]
  exact eveCache_markov_tail P (heavyQueryEve P δ) Q_max hQ _
    (heavyQueryEve_expected_queries_le P δ hδ)

/-- Posterior key probability always lies in `[0, 1]`. -/
theorem alicePosteriorKeyProb_bounds (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [DecidableEq Key]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg) (k : Key) :
    0 ≤ alicePosteriorKeyProb P E T k ∧ alicePosteriorKeyProb P E T k ≤ 1 := by
  unfold alicePosteriorKeyProb aliceIndepTotal
  dsimp only
  have hnn : ∀ vA : PartyRun P false P.rounds le_rfl,
      0 ≤ partyIndepWeight P false P.rounds le_rfl E T vA := fun _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have haPos : 0 < ∑ vA, partyIndepWeight P false P.rounds le_rfl E T vA :=
      lt_of_le_of_ne (Finset.sum_nonneg fun vA _ => hnn vA) (Ne.symm h0)
    refine ⟨div_nonneg (Finset.sum_nonneg fun vA _ => by
      split_ifs <;> [exact hnn vA; exact le_rfl]) haPos.le, ?_⟩
    rw [div_le_one haPos]
    exact Finset.sum_le_sum fun vA _ => by split_ifs <;> [exact le_rfl; exact hnn vA]

/-- Generic truncation-loss lemma: if an oracle computation `truncComp` reproduces `eveCache H T`
whenever `|roCacheDom (eveCache H T)| ≤ Q_max`, then truncating loses at most the Markov
tail. -/
theorem truncated_eve_recovery_loss_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (eveCache : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest)
    (truncComp : (Fin P.rounds → Msg) → ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest))
    (Q_max : ℕ)
    (hmatch : ∀ H T, (roCacheDom (eveCache H T)).card ≤ Q_max →
      (ProbComp.eval ((truncComp T).runLog fun q => pure (H q))).map Prod.fst =
        PMF.pure (eveCache H T)) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, vB) := x
        (μ x).toReal *
          alicePosteriorKeyProb P (eveCache H T) T (P.bobKey vB.lastState (List.ofFn T))) -
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, vB) := x
        (μ x).toReal *
          (((ProbComp.eval ((truncComp T).runLog fun q => pure (H q))).map Prod.fst)
            (eveCache H T)).toReal *
          alicePosteriorKeyProb P (eveCache H T) T (P.bobKey vB.lastState (List.ofFn T))) ≤
      (μ.toOuterMeasure
        {x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl |
          let (H, T, _, _) := x
          Q_max < (roCacheDom (eveCache H T)).card}).toReal := by
  classical
  intro μ
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_
  dsimp only
  simp only [Set.mem_ofPred_eq]
  by_cases hfit : (roCacheDom (eveCache H T)).card ≤ Q_max
  · simp only [not_lt.mpr hfit, ↓reduceIte, hmatch H T hfit, PMF.pure_apply_self,
      ENNReal.toReal_one, mul_one, sub_self, le_rfl]
  · have ⟨hpost_nn, hpost_le1⟩ := alicePosteriorKeyProb_bounds P (eveCache H T) T
      (P.bobKey vB.lastState (List.ofFn T))
    simp only [not_le.mp hfit, ↓reduceIte]
    exact (sub_le_self _ (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      hpost_nn)).trans (mul_le_of_le_one_right ENNReal.toReal_nonneg hpost_le1)

/-! ### Unconditional Independent-Intersection Bound Across Arbitrary Rounds -/

/-- After phase `r` of `heavyQueryPick P δ` reaches a valid cache `E`, no uncached query remains
`δ`-heavy on the `(T_{≤ r+1}, E)` fiber. -/
theorem heavyQueryPick_valid_no_heavy (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (δ : ℝ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : evePrefixValid P (heavyQueryPick P δ) T (r.val + 1) r.isLt E)
    (q : Query) (hq : q ∉ roCacheDom E) :
    realPrefixQueryProb P (r.val + 1) r.isLt E (truncateTranscript r.isLt T) q <
      δ * realPrefixCacheProb P (r.val + 1) r.isLt E (truncateTranscript r.isLt T) := by
  classical
  let H0 : Query → Digest := fun x => (E x).getD (Classical.choice inferInstance)
  have hEq : evePrefixCache P (heavyQueryPick P δ) H0 T (r.val + 1) r.isLt = E :=
    (evePrefixCache_eq_iff P (heavyQueryPick P δ) H0 T (r.val + 1) r.isLt E).mpr
      ⟨hv, fun x d hx => by simp only [H0, hx, Option.getD_some]⟩
  have hhalted := evePhaseLoop_halted (heavyQueryPick P δ r (truncateTranscript r.isLt T)) H0
    (Fintype.card Query) (evePrefixCache P (heavyQueryPick P δ) H0 T r.val (Nat.le_of_lt r.isLt))
    (Nat.sub_le _ _)
  dsimp only [evePrefixCache] at hEq
  rw [hEq] at hhalted
  have hnone : E q = none := by
    simpa only [roCacheDom, mem_filter, mem_univ, true_and, Option.isSome_iff_ne_none,
      not_not] using hq
  by_contra hge
  have hex : ∃ q', E q' = none ∧
      δ * realPrefixCacheProb P (r.val + 1) r.isLt E (truncateTranscript r.isLt T) ≤
        realPrefixQueryProb P (r.val + 1) r.isLt E (truncateTranscript r.isLt T) q' :=
    ⟨q, hnone, not_lt.mp hge⟩
  exact hhalted _ (by rw [heavyQueryPick, dite_eq_left hex]) (Classical.choose_spec hex).1

/-- Relating Bob's query-hit sum on fiber `(T, E)` to `realPrefixQueryProb`. -/
private theorem bob_query_sum_le_realPrefixQueryProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest) (q : Query) :
    (∑ vB : PartyRun P true P.rounds le_rfl, if q ∈ vB.queries then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) ≤
      realPrefixQueryProb P P.rounds le_rfl E T q := by
  classical
  simp_rw [realRunWithCacheProb_eq_sum_H P P.rounds le_rfl T E, realPrefixQueryProb,
    Fintype.sum_prod_type]
  have hite : ∀ vB : PartyRun P true P.rounds le_rfl, (if q ∈ vB.queries then
      ∑ vA : PartyRun P false P.rounds le_rfl, ∑ H, if roAgreesCache H E then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 else 0) =
      ∑ H, ∑ vA : PartyRun P false P.rounds le_rfl, if roAgreesCache H E ∧ q ∈ vB.queries then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 := fun vB => by
    rw [Finset.sum_comm]
    by_cases hqB : q ∈ vB.queries <;>
      simp only [hqB, ↓reduceIte, and_true, and_false, Finset.sum_const_zero]
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun H _ => Finset.sum_comm.le.trans ((sum_le_sum fun vA _ =>
    sum_le_sum fun vB _ => by
      by_cases h : roAgreesCache H E ∧ q ∈ vB.queries
      · simp only [h.1, h.2, ↓reduceIte,
          show truncateTranscript le_rfl T = T from funext fun _ => rfl, mem_union_right,
          and_self, le_rfl]
      · simp only [h, ↓reduceIte]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]).trans
    (Finset.single_le_sum (f := fun T' : Fin P.rounds → Msg =>
      ∑ vA : PartyRun P false P.rounds le_rfl, ∑ vB : PartyRun P true P.rounds le_rfl,
        if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T ∧ q ∈ vA.queries ∪ vB.queries then
          (fullPrefixLaw P P.rounds le_rfl (H, T', vA, vB)).toReal else 0)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (mem_univ T)))

/-- Per-fiber independent-intersection bound for `heavyQueryEve P δ`. -/
private theorem heavyQueryEve_indep_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      realPrefixQueryProb P P.rounds le_rfl E T q ≤
        δ * realPrefixCacheProb P P.rounds le_rfl E T) :
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      indepIntersectionCondProb P E T vB) ≤
      (P.partyBudget false : ℝ) * δ * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  let w := partyIndepWeight P false P.rounds le_rfl E T
  have hZ_nn : 0 ≤ realPrefixCacheProb P P.rounds le_rfl E T := Finset.sum_nonneg fun _ _ => by
    dsimp only
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  by_cases ha0 : ∑ vA, w vA = 0
  · exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp only [indepIntersectionCondProb, aliceIndepTotal, w, ha0, ↓reduceIte, mul_zero]).le.trans
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) hZ_nn)
  · have hinner (vA' : PartyRun P false P.rounds le_rfl) :
        (∑ vB, if HasIntersection vA'.queries vB.queries (roCacheDom E) then
            ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) ≤
          (P.partyBudget false : ℝ) * δ * realPrefixCacheProb P P.rounds le_rfl E T := by
      refine (Finset.sum_le_sum (g := fun vB => ∑ q ∈ vA'.queries \ roCacheDom E,
        if q ∈ vB.queries then ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0)
        fun vB _ => ?_).trans ?_
      · have hnn : ∀ q ∈ vA'.queries \ roCacheDom E, 0 ≤ if q ∈ vB.queries then
            ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0 := fun _ _ => by
          split_ifs <;> [exact sum_nonneg fun _ _ => ENNReal.toReal_nonneg; exact le_rfl]
        split_ifs with hi
        · rcases hi with ⟨q, hqA, hqB, hqE⟩
          simpa only [hqB, ↓reduceIte] using Finset.single_le_sum hnn (mem_sdiff.mpr ⟨hqA, hqE⟩)
        · exact sum_nonneg hnn
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun q hq => (bob_query_sum_le_realPrefixQueryProb P T E q).trans
        (hnoHeavy q (mem_sdiff.mp hq).2)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans vA'.card_queries_le)
        (mul_nonneg hδ hZ_nn)
    have hw_nn (vA) : 0 ≤ w vA := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    simp only [indepIntersectionCondProb, aliceIndepTotal, w, ha0, ↓reduceIte,
      Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm, ← one_mul (_ * _ * _), ← div_self ha0, Finset.sum_div, Finset.sum_mul]
    refine sum_le_sum fun vA' _ => (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (hinner vA')
      (div_nonneg (hw_nn vA') (sum_nonneg fun vA _ => hw_nn vA)))
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by
      split_ifs <;> [exact mul_comm _ _; simp only [mul_zero, zero_div]]

/-- **Unconditional Independent-Intersection Bound for `heavyQueryEve δ`**: for every protocol `P`
and `δ ≥ 0`, `Pr_indep[HasIntersection Q_A' Q_B (roCacheDom (heavyQueryEve P δ H T))]`
is at most `P.partyBudget false * δ`. -/
theorem heavyQueryEve_indep_intersection_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal * indepIntersectionCondProb P (heavyQueryEve P δ H T) T vB) ≤
      (P.partyBudget false : ℝ) * δ := by
  classical
  by_cases hR : P.rounds = 0
  · have hnil : List.finRange P.rounds = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun i _ => absurd i.isLt (by omega)
    exact (Finset.sum_eq_zero fun ⟨_, _, _, _⟩ _ => by
      simp only [indepIntersectionCondProb, HasIntersection, PartyRun.queries, PartyRun.allLog,
        hnil, List.flatMap_nil, roLogQueries, List.map_nil, List.toFinset_nil, notMem_empty,
        false_and, exists_false, ↓reduceIte, Finset.sum_const_zero, zero_div, ite_self,
        mul_zero]).le.trans (mul_nonneg (Nat.cast_nonneg _) hδ)
  · refine evePrefix_expectation_le_of_fiber P (heavyQueryPick P δ) P.rounds le_rfl
      (fun _ T E _ vB => indepIntersectionCondProb P E T vB) ((P.partyBudget false : ℝ) * δ) ?_
    rintro T E ⟨T', hT', hv⟩
    obtain rfl : T' = T := funext (congrFun hT')
    have htr (k : ℕ) (hk : k ≤ P.rounds) (heq : k = P.rounds) (T1 : Fin P.rounds → Msg) :
        truncateTranscript hk T1 = truncateTranscript hk T' ↔ T1 = T' :=
      ⟨fun h => funext fun i => congrFun h ⟨i.val, by omega⟩, fun h => h ▸ rfl⟩
    have htr0 : ∀ T1, truncateTranscript le_rfl T1 = T' ↔ T1 = T' := fun T1 =>
      (show truncateTranscript le_rfl T' = T' from funext fun _ => rfl) ▸ htr P.rounds le_rfl rfl T1
    refine le_trans (le_of_eq ?_) (heavyQueryEve_indep_fiber_le P δ hδ T' E fun q hq => ?_)
    · simp only [Fintype.sum_prod_type, htr0]
      rw [Finset.sum_comm, Finset.sum_eq_single T'
        (fun _ _ hne => by simp only [hne, and_false, ↓reduceIte, Finset.sum_const_zero])
        (fun h => absurd (mem_univ _) h), Finset.sum_comm]
      exact Finset.sum_congr rfl fun vA _ => Finset.sum_comm.trans <|
        Finset.sum_congr rfl fun vB _ => by
          rw [realRunWithCacheProb_eq_sum_H P P.rounds le_rfl T' E vA vB, Finset.sum_mul]
          exact Finset.sum_congr rfl fun H _ => by
            by_cases hH : roAgreesCache H E <;>
              simp only [hH, and_self, false_and, ↓reduceIte, zero_mul]
    · let rLast : Fin P.rounds := ⟨P.rounds - 1, Nat.sub_lt (Nat.pos_of_ne_zero hR) zero_lt_one⟩
      simpa only [realPrefixCacheProb, realPrefixQueryProb, htr0,
        htr (rLast.val + 1) rLast.isLt (by dsimp only [rLast]; omega)] using
        (heavyQueryPick_valid_no_heavy P rLast δ T' E
          ((show ∀ n hn, n = P.rounds → evePrefixValid P (heavyQueryPick P δ) T' n hn E from
            fun n hn h => by cases h; exact hv) (rLast.val + 1) rLast.isLt
            (by dsimp only [rLast]; omega)) q hq).le

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
