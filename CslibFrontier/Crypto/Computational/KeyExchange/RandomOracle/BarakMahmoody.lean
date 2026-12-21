/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMFailBound
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMTruncated

import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.HeavyQuery

/-!
# Barak–Mahmoody Seminormal Key-Recovery and Query-Bounded Attack in the ROM

This module proves the **seminormal-form intermediate step** toward the Barak–Mahmoody '09
arbitrary-round random-oracle key-exchange separation tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735. Every main theorem here assumes
`P.IsSeminormal` (`∀ r : Fin P.rounds, P.stepBound r ≤ 1`), corresponding to the seminormal-form
analysis step rather than the general arbitrary-round separation theorem:

## Main results

* **Seminormal Key-Recovery Inequalities (`barakMahmoody_seminormal_success_ge`,
  `barakMahmoody_seminormal_success_ge_six`)**:
  `Pr[k_E = k_B] ≥ P.agreementProb - 2 * η / (1 - 2 * η) ^ 2 - 2 * η` where
  `η = P.totalBudget * δ`, and `Pr[k_E = k_B] ≥ P.agreementProb - 6 * P.totalBudget * δ` whenever
  `P.totalBudget * δ ≤ 1 / 8`.
* **Seminormal Query-Bounded Attack (`barakMahmoody_seminormal_attack`)**:
  Markov truncation of `bmHeavyQueryEve` at `Q_max = ⌈48 * q ^ 2 / ε ^ 2⌉` produces an explicit
  strictly `ProbOracleComp.IsQueryBounded Q_max` eavesdropper `bmTruncatedOracleComp` outputting
  a query cache `E'` such that offline posterior key sampling (`alicePosteriorKeyProb`) achieves
  `Pr[k_E = k_B] ≥ P.agreementProb - ε` for `0 < ε ≤ 1`.

## Remaining Gaps on Issue #13735

This module does not yet establish the general arbitrary-round non-seminormal theorem from
`[BarakMahmoody2009]`; remaining gaps tracked under issue #13735 are:
* an arbitrary-to-seminormal protocol compiler (`toSeminormal`) splitting multi-query turns into
  single-query sub-turns,
* the general arbitrary-round separation theorem lifted through `toSeminormal`,
* concrete Merkle Puzzles instantiation (with `stepBound r = N > 1`), and
* primary-source theorem-locator verification and `CslibFrontierResults/Entries/` registration.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal

variable {Query Digest Msg Key : Type}

/-! ### Per-Fiber Key-Recovery Inequalities -/

/-- Independent-intersection fiber bound on any valid non-aborted final fiber `(T, E, false)`. -/
private theorem barakMahmoody_indep_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 ≤ δ)
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : bmValid P δ T P.rounds le_rfl E false) :
    open scoped Classical in
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      indepIntersectionCondProb P E T vB) ≤
    2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  obtain ⟨hG_nn, hG_le⟩ := bmPrefixGoodProb_bounds P P.rounds le_rfl E T
  have hZ_eq : (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * (1 : ℝ)) =
      realPrefixCacheProb P P.rounds le_rfl E T :=
    (prefix_fiber_eq_realRun_sum P P.rounds le_rfl T E _).symm.trans
      (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
        dsimp only
        split_ifs <;> simp only [mul_one])
  by_cases hR0 : P.rounds = 0
  · have hnil : List.finRange P.rounds = [] := hR0 ▸ rfl
    exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp only [indepIntersectionCondProb, HasIntersection, PartyRun.queries, PartyRun.allLog,
        hnil, List.flatMap_nil, roLogQueries, List.map_nil, List.toFinset_nil, notMem_empty,
        false_and, exists_false, ↓reduceIte, Finset.sum_const_zero, zero_div, ite_self,
        mul_zero]).le.trans
      (mul_nonneg (mul_nonneg two_pos.le (mul_nonneg (Nat.cast_nonneg _) hδ)) (hG_nn.trans hG_le))
  · let H0 : Query → Digest := fun q => (E q).getD (Classical.choice inferInstance)
    have hst0 := (bmPrefixState_eq_iff P δ H0 T P.rounds le_rfl E false).mpr
      ⟨hv, fun q d hq => by simp only [H0, hq, Option.getD_some]⟩
    have hnh := bmPrefixState_not_ab_no_heavy P δ H0 T P.rounds (Nat.pos_of_ne_zero hR0) le_rfl
      (congrArg Prod.snd hst0)
    rw [hst0, show truncateTranscript le_rfl T = T from funext fun _ => rfl] at hnh
    by_cases hpos : 0 < bmPrefixGoodProb P P.rounds le_rfl E T
    · refine (Finset.sum_le_sum fun vA _ => Finset.sum_le_sum fun vB _ =>
        mul_le_mul_of_nonneg_left (bmGood_indepIntersection_le P E T δ hδ hpos hnh.2 vB)
          ENNReal.toReal_nonneg).trans_eq ?_
      rw [← hZ_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => ((Finset.mul_sum ..).trans
        (Finset.sum_congr rfl fun _ _ => by
          rw [mul_one, mul_comm]
          rfl)).symm
    · have hC0 : realPrefixCacheProb P P.rounds le_rfl E T = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (hnh.1.trans (not_lt.mp hpos))
          (half_pos zero_lt_one)) (hG_nn.trans hG_le)
      have h2 (vA vB) : realRunWithCacheProb P P.rounds le_rfl E T vA vB = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            ENNReal.toReal_nonneg).mp
            ((Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              (mul_one _).symm).trans (hZ_eq.trans hC0)) vA (mem_univ _)) vB (mem_univ _)
      simp only [h2, hC0, zero_mul, Finset.sum_const_zero, mul_zero, le_rfl]

/-- Real intersection on a valid non-aborted final fiber `(T, E, false)` implies `BMFail`. -/
private theorem bmFail_of_valid_fiber_inter (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : bmValid P δ T P.rounds le_rfl E false)
    (H : Query → Digest) (T' : Fin P.rounds → Msg)
    (vA : PartyRun P false P.rounds le_rfl) (vB : PartyRun P true P.rounds le_rfl)
    (h : roAgreesCache H E ∧ truncateTranscript le_rfl T' = T)
    (h1 : HasIntersection (vA.truncate le_rfl le_rfl).queries
      (vB.truncate le_rfl le_rfl).queries (roCacheDom E)) :
    BMFail P δ (H, T', vA, vB) := by
  obtain ⟨hAg, hT'⟩ := h
  obtain rfl : T' = T := funext (congrFun hT')
  have hst : bmPrefixState P δ H T' P.rounds le_rfl = (E, false) :=
    (bmPrefixState_eq_iff P δ H T' P.rounds le_rfl E false).mpr ⟨hv, hAg⟩
  refine not_good_imp_bmFailPrefix P δ (H, T', vA, vB) P.rounds le_rfl E
    (fun j hj => ?_) (fun j hj => ?_) h1
  · by_contra hne
    have htr := bmPrefixState_ab_mono P δ H T' (Nat.le_of_lt hj) le_rfl
      (Bool.eq_true_of_not_eq_false hne)
    rw [hst] at htr
    cases htr
  · exact (bmPrefixState_dom_mono P δ H T' (Nat.le_of_lt hj) le_rfl).trans (hst ▸ Subset.rfl)

/-- Reindex a full-round `(T, E)` fiber sum of a function of `(T, vA, vB)` onto
`realRunWithCacheProb`. -/
private theorem full_fiber_sum_eq_realRun (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (f : (Fin P.rounds → Msg) →
      PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (fullPrefixLaw P P.rounds le_rfl x).toReal * f x.2.1 x.2.2.1 x.2.2.2 else 0) =
      ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T vA vB := by
  classical
  refine (Finset.sum_congr rfl fun ⟨H, T', vA, vB⟩ _ => ?_).trans
    (prefix_fiber_eq_realRun_sum P P.rounds le_rfl T E (fun vA vB => f T vA vB))
  dsimp only
  by_cases h : roAgreesCache H E ∧ truncateTranscript le_rfl T' = T
  · have hT : T' = T := funext fun i => congrFun h.2 i
    have hA : vA.truncate le_rfl le_rfl = vA := by cases vA; rfl
    have hB : vB.truncate le_rfl le_rfl = vB := by cases vB; rfl
    simp only [h, hT, hA, hB]
  · simp only [h, ↓reduceIte]

/-- Unified per-fiber recovery inequality covering both `ab = false` and `ab = true`. -/
private theorem barakMahmoody_agree_fiber (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest) (ab : Bool)
    (hv : ab = false →
      ∃ T', truncateTranscript le_rfl T' = T ∧ bmValid P δ T' P.rounds le_rfl E false) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
          P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0) else 0) ≤
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * alicePosteriorKeyProb P E x.2.1
          (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1)) else 0) +
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        if ab = true then (μ x).toReal else 0 else 0) +
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        if BMFail P δ (x.1, x.2.1, x.2.2.1, x.2.2.2) ∧ ab = false then (μ x).toReal else 0 else 0) +
    2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  intro μ
  cases ab
  · obtain ⟨T', hT', hv'⟩ := hv rfl
    have hvf : bmValid P δ T P.rounds le_rfl E false := (funext fun i => congrFun hT' i) ▸ hv'
    dsimp only [μ]
    rw [full_fiber_sum_eq_realRun P T E fun T' vA vB =>
        if P.aliceKey vA.lastState (List.ofFn T') = P.bobKey vB.lastState (List.ofFn T')
        then 1 else 0,
      full_fiber_sum_eq_realRun P T E fun T' _ vB =>
        alicePosteriorKeyProb P E T' (P.bobKey vB.lastState (List.ofFn T'))]
    simp only [Bool.false_eq_true, ↓reduceIte, ite_self, Finset.sum_const_zero, add_zero,
      and_true]
    refine (eve_fiber_recovery_le P T E).trans (add_le_add (add_le_add le_rfl ?_)
      (barakMahmoody_indep_fiber_le P δ hδ T E hvf))
    rw [← prefix_fiber_eq_realRun_sum P P.rounds le_rfl T E _]
    refine Finset.sum_le_sum fun ⟨H, T', vA, vB⟩ _ => ?_
    dsimp only
    split_ifs with h h1 hf <;> simp only [mul_one, mul_zero, le_refl, ENNReal.toReal_nonneg]
    exact absurd (bmFail_of_valid_fiber_inter P δ T E hvf H T' vA vB h h1) hf
  · simp only [↓reduceIte, Bool.true_eq_false, and_false, ite_self, Finset.sum_const_zero,
      add_zero]
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun ⟨_, T', _, _⟩ _ => by
        split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg (alicePosteriorKeyProb_bounds P E T' _).1
        · exact le_rfl)
      (Finset.sum_le_sum fun ⟨_, _, _, _⟩ _ => by
        split_ifs <;> [simp only [mul_one, le_rfl]; simp only [mul_zero, ENNReal.toReal_nonneg];
          exact le_rfl]))
      (mul_nonneg (mul_nonneg two_pos.le (mul_nonneg (Nat.cast_nonneg _) hδ))
        ((bmPrefixGoodProb_bounds P P.rounds le_rfl E T).1.trans
          (bmPrefixGoodProb_bounds P P.rounds le_rfl E T).2))

open scoped Classical in
/-- Partitioned agreement bound summing `barakMahmoody_agree_fiber` over all `(T, E, ab)`. -/
private theorem barakMahmoody_agree_partition_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key] (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (_, T, vA, vB) := x
      (μ x).toReal * (if P.aliceKey vA.lastState (List.ofFn T) =
        P.bobKey vB.lastState (List.ofFn T) then 1 else 0)) ≤
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, vB) := x
        (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
          (P.bobKey vB.lastState (List.ofFn T))) +
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        if (bmPrefixState P δ H T P.rounds le_rfl).2 = true then (μ x).toReal else 0) +
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        if BMFail P δ x ∧ (bmPrefixState P δ H T P.rounds le_rfl).2 = false then
          (μ x).toReal else 0) + 2 * ((P.totalBudget : ℝ) * δ) := by
  intro μ
  have hpA := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun _ T _ _ vA vB =>
    if P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T) then 1 else 0)
  have hpE := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun _ T E _ _ vB =>
    alicePosteriorKeyProb P E T (P.bobKey vB.lastState (List.ofFn T)))
  have hpAb := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun _ _ _ ab _ _ =>
    if ab = true then 1 else 0)
  have hpFN := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun H T _ ab vA vB =>
    if BMFail P δ (H, T, vA, vB) ∧ ab = false then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at hpAb hpFN
  dsimp only [bmHeavyQueryEve, μ] at hpA hpE hpAb hpFN ⊢
  rw [← bmValid_prefix_const_prob_sum P δ (2 * ((P.totalBudget : ℝ) * δ)) P.rounds le_rfl,
    hpA, hpE, hpAb, hpFN,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun E _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ab _ => ?_
  by_cases hex : ∃ T', truncateTranscript le_rfl T' = T ∧ bmValid P δ T' P.rounds le_rfl E ab
  · simp only [hex, ↓reduceIte]
    have hfib := barakMahmoody_agree_fiber P δ hδ T E ab fun hab => hab ▸ hex
    dsimp only at hfib
    refine (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).le.trans (hfib.trans_eq ?_)
    refine congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) <;>
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  · simp only [hex, ↓reduceIte, add_zero, le_rfl]

/-! ### Main Theorems: Seminormal Key-Recovery Bound and `O(q^2 / ε^2)`-Query Attack -/

open scoped Classical in
/-- **Barak–Mahmoody Key-Recovery Inequality for Seminormal Protocols** (intermediate step toward
issue #13735; `[BarakMahmoody2009]`): assuming `P.IsSeminormal` and `η = P.totalBudget * δ` with
`2 * η < 1`, `Pr[k_E = k_B] ≥ P.agreementProb - 2 * η / (1 - 2 * η) ^ 2 - 2 * η`. Does not
include the general arbitrary-round reduction (`toSeminormal`). -/
theorem barakMahmoody_seminormal_success_ge (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let η := (P.totalBudget : ℝ) * δ
    let prEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
        (P.bobKey vB.lastState (List.ofFn T))
    prEve ≥ P.agreementProb - 2 * η / (1 - 2 * η) ^ 2 - 2 * η := by
  intro μ η prEve
  let failSum (b : Bool) : ℝ := ∑ x,
    if BMFail P δ x ∧ (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = b then (μ x).toReal else 0
  let abSum : ℝ := ∑ x,
    if (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = true then (μ x).toReal else 0
  have hbound : 2 * failSum true + failSum false ≤
      2 * ∑ x, if BMFail P δ x then (μ x).toReal else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => by
      dsimp only
      by_cases h : BMFail P δ (H, T, vA, vB)
      · cases (bmPrefixState P δ H T P.rounds le_rfl).2 <;>
          simp only [h, Bool.false_eq_true, Bool.true_eq_false, true_and, ↓reduceIte,
            mul_zero, add_zero, zero_add, two_mul, le_rfl, ENNReal.toReal_nonneg,
            le_add_iff_nonneg_left]
      · simp only [h, false_and, ↓reduceIte, mul_zero, add_zero, le_rfl]
  have hab2 : abSum ≤ 2 * failSum true := by
    have h2 := mul_le_mul_of_nonneg_left (bmHeavyQueryEve_abort_le P δ P.rounds le_rfl) two_pos.le
    rwa [← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul] at h2
  have hmid : abSum + failSum false ≤ 2 * η / (1 - 2 * η) ^ 2 :=
    ((add_le_add hab2 le_rfl).trans hbound).trans
      ((mul_le_mul_of_nonneg_left (bmHeavyQueryEve_fail_le P hsemi δ hδ hη) two_pos.le).trans_eq
        (mul_div_assoc 2 η _).symm)
  have hpart : P.agreementProb ≤ prEve + abSum + failSum false + 2 * η := by
    rw [agreementProb_eq_fullPrefixLaw_sum P]
    exact barakMahmoody_agree_partition_le P δ hδ
  exact sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr
    ((hpart.trans (add_le_add ((add_assoc prEve _ _).trans_le
      (add_le_add le_rfl hmid)) le_rfl)).trans_eq (add_right_comm _ _ _)))

/-- Linearized seminormal key-recovery bound (intermediate step toward issue #13735): for
`P.IsSeminormal` and `P.totalBudget * δ ≤ 1 / 8`,
`Pr[k_E = k_B] ≥ P.agreementProb - 6 * P.totalBudget * δ`. -/
theorem barakMahmoody_seminormal_success_ge_six (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ)
    (hη8 : (P.totalBudget : ℝ) * δ ≤ 1 / 8) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
        (P.bobKey vB.lastState (List.ofFn T))
    prEve ≥ P.agreementProb - 6 * ((P.totalBudget : ℝ) * δ) := by
  intro μ prEve
  let η := (P.totalBudget : ℝ) * δ
  have h2η : 2 * η ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hη8 two_pos.le).trans_eq (by norm_num)
  have hsq : (1 / 2 : ℝ) ≤ (1 - 2 * η) ^ 2 :=
    (by norm_num : (1 / 2 : ℝ) ≤ (1 - 1 / 4) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) (sub_le_sub_left h2η 1) 2)
  have hdiv : 2 * η / (1 - 2 * η) ^ 2 ≤ 4 * η :=
    (div_le_iff₀ ((half_pos zero_lt_one).trans_le hsq)).mpr
      ((by rw [mul_right_comm, show (4 : ℝ) * (1 / 2) = 2 by norm_num] :
          2 * η = 4 * η * (1 / 2)).le.trans
        (mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num)
          (mul_nonneg (Nat.cast_nonneg _) hδ))))
  exact ((by rw [sub_sub, ← add_mul, show (4 : ℝ) + 2 = 6 by norm_num] :
      P.agreementProb - 6 * η = P.agreementProb - 4 * η - 2 * η).le.trans
    (sub_le_sub_right (sub_le_sub_left hdiv _) _)).trans
    (barakMahmoody_seminormal_success_ge P hsemi δ hδ (h2η.trans_lt (by norm_num)))

/-- **Barak–Mahmoody Seminormal `O(q^2 / ε^2)`-Query Attack** (intermediate step toward
issue #13735; `[BarakMahmoody2009]`): for any seminormal ROM key-agreement protocol `P` with
`q = P.totalBudget > 0` and any `0 < ε ≤ 1`, setting `δ = ε / (12 * q)` and
`Q_max = ⌈48 * q ^ 2 / ε ^ 2⌉` yields an explicit strictly `ProbOracleComp.IsQueryBounded Q_max`
eavesdropper `bmTruncatedOracleComp` outputting a query cache `E'` such that offline posterior key
sampling (`alicePosteriorKeyProb`) achieves `Pr[k_E = k_B] ≥ P.agreementProb - ε`. Does not include
the general arbitrary-round reduction (`toSeminormal`). -/
theorem barakMahmoody_seminormal_attack (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (hq : 0 < P.totalBudget)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    open scoped Classical in
    let δ := ε / (12 * (P.totalBudget : ℝ))
    let Q_max := Nat.ceil (48 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2)
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prTruncEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache Query Digest,
          (((ProbComp.eval ((bmTruncatedOracleComp P δ T Q_max).runLog
            fun q => pure (H q))).map Prod.fst) E').toReal *
            alicePosteriorKeyProb P E' T (P.bobKey vB.lastState (List.ofFn T))
    (∀ T, (bmTruncatedOracleComp P δ T Q_max).IsQueryBounded Q_max) ∧
      prTruncEve ≥ P.agreementProb - ε := by
  classical
  intro δ Q_max μ prTruncEve
  refine ⟨fun T => bmTruncatedOracleComp_isQueryBounded P δ T Q_max, ?_⟩
  have hqR : (0 : ℝ) < P.totalBudget := Nat.cast_pos.mpr hq
  have hδ : 0 < δ := div_pos hε0 (mul_pos (by norm_num) hqR)
  have hη : (P.totalBudget : ℝ) * δ = ε / 12 := by
    rw [mul_div_assoc', mul_comm (12 : ℝ), mul_div_mul_left _ _ hqR.ne']
  have hQ_ge : 48 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 ≤ (Q_max : ℝ) := Nat.le_ceil _
  have hQ_pos : 0 < Q_max := Nat.cast_pos.mp
    (lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hqR)) (sq_pos_of_pos hε0)) hQ_ge)
  have hsucc := barakMahmoody_seminormal_success_ge_six P hsemi δ hδ.le
    (hη ▸ (div_le_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr (hε1.trans (by norm_num)))
  rw [hη] at hsucc
  have htail : _ ≤ ε / 2 := (eveCache_markov_tail P
      (fun H T => (bmHeavyQueryEve P δ H T).1) Q_max hQ_pos _
      (bmHeavyQueryEve_expected_queries_le P δ hδ)).trans <|
    (div_le_iff₀ (Nat.cast_pos.mpr hQ_pos)).mpr <|
      (by
        dsimp only [δ]
        rw [div_div_eq_mul_div, div_mul_div_comm, sq, sq,
          show (48 : ℝ) = 2 * (2 * 12) by norm_num, mul_left_comm ε,
          mul_assoc (2 : ℝ) (2 * 12), mul_div_mul_left _ _ two_ne_zero,
          mul_left_comm (2 * 12 : ℝ) ε, mul_div_mul_left _ _ hε0.ne',
          mul_mul_mul_comm] :
        2 * (P.totalBudget : ℝ) / δ = (ε / 2) * (48 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2)).le.trans
      (mul_le_mul_of_nonneg_left hQ_ge (half_pos hε0).le)
  have hdiff := truncated_eve_recovery_loss_le P (fun H T => (bmHeavyQueryEve P δ H T).1)
    (fun T => bmTruncatedOracleComp P δ T Q_max) Q_max
    (fun H T hfit => bmTruncatedOracleComp_eq_of_card_le P δ H T Q_max hfit)
  have hε2 : P.agreementProb - ε = P.agreementProb - 6 * (ε / 12) - ε / 2 := by
    rw [sub_sub, ← mul_div_assoc, show (12 : ℝ) = 6 * 2 by norm_num,
      mul_div_mul_left _ _ (by norm_num), add_halves]
  refine (hε2.le.trans (sub_le_sub hsucc (hdiff.trans htail))).trans
    ((sub_sub_self _ _).le.trans (Finset.sum_le_sum fun ⟨H, T, _, vB⟩ _ => ?_))
  dsimp only
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun E' _ =>
    mul_nonneg ENNReal.toReal_nonneg (alicePosteriorKeyProb_bounds P E' T _).1)
    (Finset.mem_univ _)) ENNReal.toReal_nonneg

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate 2-turn seminormal `ROMKeyAgreement` over `Fin 4 → Bool`: Alice speaks on turn
`0` (querying `0`), Bob speaks on turn `1` (querying `1`), and both keys equal `H 0 ^^ H 1`. -/
private abbrev bmWitnessROKA : ROMKeyAgreement (Fin 4) Bool Bool Bool where
  rounds := 2
  speaker r := if r.val = 0 then false else true
  StateA := Bool
  StateB := Bool
  initA := false
  initB := false
  aliceStep _ _ _ := ProbOracleComp.query 0 >>= fun d => pure (d, d)
  bobStep _ _ _ := ProbOracleComp.query 1 >>= fun d => pure (d, d)
  aliceKey sA tr := xor sA (tr.getD 1 false)
  bobKey sB tr := xor (tr.getD 0 false) sB
  stepBound _ := 1
  aliceStep_bounded _ _ _ _ :=
    (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) Bool) 0).bind fun d =>
      OracleComp.IsCostBounded.pure (d, d) 0
  bobStep_bounded _ _ _ _ :=
    (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) Bool) 1).bind fun d =>
      OracleComp.IsCostBounded.pure (d, d) 0

/-- Concrete non-vacuity witness for `barakMahmoody_seminormal_attack` (`rounds = 2`,
`q = 2`, `ε = 1 / 4`, `Q_max = 3072`): both parties speak, keys depend non-trivially on oracle
outputs `H 0` and `H 1`, and recovery `≥ 3 / 4` strictly beats `1 / 2` random guessing. -/
private example :
    let δ := (1 / 4 : ℝ) / (12 * (bmWitnessROKA.totalBudget : ℝ))
    let Q_max := Nat.ceil (48 * (bmWitnessROKA.totalBudget : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2)
    let μ := bmWitnessROKA.fullPrefixLaw bmWitnessROKA.rounds le_rfl
    Q_max = 3072 ∧
    (∀ T, (bmWitnessROKA.bmTruncatedOracleComp δ T Q_max).IsQueryBounded Q_max) ∧
    (∑ x : (Fin 4 → Bool) × (Fin 2 → Bool) ×
        bmWitnessROKA.PartyRun false 2 le_rfl × bmWitnessROKA.PartyRun true 2 le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache (Fin 4) Bool,
          (((ProbComp.eval ((bmWitnessROKA.bmTruncatedOracleComp δ T Q_max).runLog
            fun q => pure (H q))).map Prod.fst) E').toReal *
            bmWitnessROKA.alicePosteriorKeyProb E' T
              (bmWitnessROKA.bobKey vB.lastState (List.ofFn T))) ≥ 3 / 4 := by
  intro δ Q_max μ
  have hbud : bmWitnessROKA.totalBudget = 2 := by decide
  have hbudR : (bmWitnessROKA.totalBudget : ℝ) = 2 := by exact_mod_cast hbud
  have hQ : Q_max = 3072 := by
    simp only [Q_max, hbudR]
    rw [show 48 * (2 : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2 = ((3072 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hagree : bmWitnessROKA.agreementProb = 1 :=
    (bmWitnessROKA.toKeyExchange_correct_iff).mp fun _ _ hmem => by
      simp only [toKeyExchange, jointFullLaw, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨x, ⟨H, _, hstep2⟩, rfl⟩
      rw [execPrefix] at hstep2
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep2
      rcases hstep2 with ⟨x1, hstep1, ⟨⟨m2, sB2⟩, raw2⟩, hrun2, rfl⟩
      rw [execPrefix] at hstep1
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep1
      rcases hstep1 with ⟨x0, hstep0, ⟨⟨m1, sA1⟩, raw1⟩, hrun1, rfl⟩
      rw [execPrefix, PMF.mem_support_pure_iff] at hstep0
      subst hstep0
      have hr1 : ((m1, sA1), raw1) ∈
          (ProbComp.eval ((ProbOracleComp.query (0 : Fin 4) >>= fun d =>
            pure (d, d)).runLog fun q => pure (H q))).support := hrun1
      have hr2 : ((m2, sB2), raw2) ∈
          (ProbComp.eval ((ProbOracleComp.query (1 : Fin 4) >>= fun d =>
            pure (d, d)).runLog fun q => pure (H q))).support := hrun2
      rw [eval_runLog_query_bind, eval_runLog_pure, PMF.mem_support_map_iff] at hr1 hr2
      simp only [PMF.mem_support_pure_iff] at hr1 hr2
      rcases hr1 with ⟨_, rfl, h1⟩
      rcases hr2 with ⟨_, rfl, h2⟩
      cases h1
      cases h2
      rfl
  have ⟨hb, hrec⟩ := bmWitnessROKA.barakMahmoody_seminormal_attack (fun _ => le_rfl) (by decide)
    (1 / 4) (by norm_num) (by norm_num)
  dsimp only [δ, Q_max, μ] at hrec ⊢
  rw [hagree] at hrec
  exact ⟨hQ, hb, (by norm_num : (3 / 4 : ℝ) = 1 - 1 / 4).le.trans hrec⟩

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
