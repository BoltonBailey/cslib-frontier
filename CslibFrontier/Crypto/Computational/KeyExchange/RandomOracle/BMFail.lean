/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMState

/-!
# Barak–Mahmoody Failure Events and Stopping-Time Abort Bound

This module defines the turn-by-turn failure events `BMFailAt`, `BMFailPrefix`, and `BMFail` for
`bmHeavyQueryEve` and proves the two structural lemmas of the Barak–Mahmoody '09 abort analysis
toward the roadmap tracked at https://github.com/cslib-community/cslib-frontier/issues/13735:

1. **Intersection-to-Failure Reduction (`not_good_imp_bmFailPrefix`)**: if Eve has not aborted
   before turn `k` and an intersection outside a cache `E` containing all prior Eve caches exists
   by turn `k`, then `BMFailPrefix P δ k` holds.
2. **Stopping-Time Abort Bound (`bmHeavyQueryEve_abort_le`)**: at every prefix `k ≤ P.rounds`,
   `(1 / 2) * Pr[ab_k = true] ≤ Pr[BMFailPrefix P δ k ∧ ab_k = true]`.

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
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Prefix Query Decomposition and Failure Events -/

/-- Zero-turn truncated queries of `party` are empty. -/
theorem partyRun_truncate_queries_zero {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} [DecidableEq Query] (hk : 0 ≤ P.rounds)
    (v : PartyRun P party P.rounds le_rfl) :
    (v.truncate hk le_rfl).queries = ∅ := by
  simp only [PartyRun.truncate, PartyRun.queries, PartyRun.allLog, roLogQueries,
    List.finRange_zero, List.flatMap_nil, List.map_nil, List.toFinset_nil]

/-- One-turn step decomposition of truncated queries of `party`. -/
private theorem partyRun_truncate_queries_succ {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} [DecidableEq Query] {k : ℕ} (hk : k + 1 ≤ P.rounds)
    (v : PartyRun P party P.rounds le_rfl) :
    (v.truncate hk le_rfl).queries =
      (v.truncate (Nat.le_of_succ_le hk) le_rfl).queries ∪
        roLogQueries (v.log ⟨k, hk⟩).entries := by
  ext q
  simp only [PartyRun.queries, PartyRun.allLog, PartyRun.truncate, roLogQueries, mem_union,
    List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, ⟨r, he⟩, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) r he
    · intro he'
      exact Or.inr ⟨e, he', rfl⟩
    · intro he'
      exact Or.inl ⟨e, ⟨j, he'⟩, rfl⟩
  · rintro (⟨e, ⟨j, he⟩, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, ⟨j.castSucc, he⟩, rfl⟩
    · exact ⟨e, ⟨Fin.last k, he⟩, rfl⟩

/-- On the other party's turn, `party`'s query log is empty. -/
private theorem idle_log_empty {P : ROMKeyAgreement Query Digest Msg Key} {party : Bool}
    [DecidableEq Query] (r : Fin P.rounds) (hsp : P.speaker r = !party)
    (v : PartyRun P party P.rounds le_rfl) : roLogQueries (v.log r).entries = ∅ := by
  have hlen : (v.log r).entries.length ≤ 0 := by
    have h0 : P.partyTurnBound party r = 0 := by
      cases party <;> simp only [partyTurnBound, hsp, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    simpa only [h0] using (v.log r).length_le
  simp only [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen), roLogQueries,
    List.map_nil, List.toFinset_nil]

/-- Turn-`r` failure event for `bmHeavyQueryEve`: before turn `r`, Eve has not aborted and no
intersection exists outside `E_r`, yet the turn-`r` speaker queries some `q` previously queried
by the other party outside `E_r`. -/
@[expose] def BMFailAt (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl) : Prop :=
  let (H, T, rA, rB) := x
  let st := bmPrefixState P δ H T r.val (Nat.le_of_lt r.isLt)
  let vA := rA.truncate (Nat.le_of_lt r.isLt) le_rfl
  let vB := rB.truncate (Nat.le_of_lt r.isLt) le_rfl
  st.2 = false ∧ ¬ HasIntersection vA.queries vB.queries (roCacheDom st.1) ∧
    if P.speaker r = false then
      ∃ q ∈ roLogQueries (rA.log r).entries, q ∈ vB.queries \ roCacheDom st.1
    else
      ∃ q ∈ roLogQueries (rB.log r).entries, q ∈ vA.queries \ roCacheDom st.1

/-- Failure occurs at some turn strictly before `k`. -/
@[expose] def BMFailPrefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl) : Prop :=
  ∃ r : Fin P.rounds, r.val < k ∧ BMFailAt P δ r x

/-- Overall failure event: some turn `r` triggers `BMFailAt`. -/
@[expose] def BMFail (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl) : Prop :=
  BMFailPrefix P δ P.rounds x

/-- If Eve has not aborted before turn `k`, all earlier caches are contained in `E`, and an
intersection outside `E` exists by turn `k`, then `BMFailPrefix P δ k x` holds. -/
theorem not_good_imp_bmFailPrefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl)
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (hnotAb : let (H, T, _, _) := x
      ∀ j (hj : j < k),
        (bmPrefixState P δ H T j (le_trans (Nat.le_of_lt hj) hk)).2 = false)
    (hdom : let (H, T, _, _) := x
      ∀ j (hj : j < k),
        roCacheDom (bmPrefixState P δ H T j (le_trans (Nat.le_of_lt hj) hk)).1 ⊆
          roCacheDom E)
    (hinter : let (_, _, rA, rB) := x
      HasIntersection (rA.truncate hk le_rfl).queries
        (rB.truncate hk le_rfl).queries (roCacheDom E)) :
    BMFailPrefix P δ k x := by
  rcases x with ⟨H, T, rA, rB⟩
  dsimp only at hnotAb hdom hinter
  induction k generalizing E with
  | zero =>
    rcases hinter with ⟨q, hqA, _, _⟩
    rw [partyRun_truncate_queries_zero] at hqA
    exact absurd hqA (notMem_empty q)
  | succ m ih =>
    let r : Fin P.rounds := ⟨m, hk⟩
    let st := bmPrefixState P δ H T m (Nat.le_of_succ_le hk)
    by_cases hprev : HasIntersection
        (rA.truncate (Nat.le_of_succ_le hk) le_rfl).queries
        (rB.truncate (Nat.le_of_succ_le hk) le_rfl).queries (roCacheDom st.1)
    · rcases ih (Nat.le_of_succ_le hk) st.1 (fun j hj => hnotAb j (Nat.lt_succ_of_lt hj))
        (fun j hj => bmPrefixState_dom_mono P δ H T (Nat.le_of_lt hj) (Nat.le_of_succ_le hk))
        hprev with ⟨r', hr', hf⟩
      exact ⟨r', Nat.lt_succ_of_lt hr', hf⟩
    · refine ⟨r, Nat.lt_succ_self m, hnotAb m (Nat.lt_succ_self m), hprev, ?_⟩
      rcases hinter with ⟨q, hqA, hqB, hqE⟩
      have hqSt : q ∉ roCacheDom st.1 := fun h => hqE (hdom m (Nat.lt_succ_self m) h)
      rw [partyRun_truncate_queries_succ hk] at hqA hqB
      cases hsp : P.speaker r with
      | false =>
        simp only [↓reduceIte]
        rw [idle_log_empty (party := true) r hsp, union_empty] at hqB
        rcases mem_union.mp hqA with hAold | hAnew
        · exact absurd ⟨q, hAold, hqB, hqSt⟩ hprev
        · exact ⟨q, hAnew, mem_sdiff.mpr ⟨hqB, hqSt⟩⟩
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        rw [idle_log_empty (party := false) r hsp, union_empty] at hqA
        rcases mem_union.mp hqB with hBold | hBnew
        · exact absurd ⟨q, hqA, hBold, hqSt⟩ hprev
        · exact ⟨q, hBnew, mem_sdiff.mpr ⟨hqA, hqSt⟩⟩

/-! ### Stopping-Time Bound on Abort Probability (`bmHeavyQueryEve_abort_le`) -/

/-- Stopping (`bmStop = true`) on an extension `E` of a valid non-aborted `(T_k, E_k)` fiber
implies `BMFailPrefix (k + 1)` has conditional probability at least `1 / 2`. -/
private theorem bmStop_true_imp_fail_ge_half (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k + 1 ≤ P.rounds) (T_k : Fin k → Msg) (E_k : ROCache Query Digest)
    (hex : ∃ T, truncateTranscript (Nat.le_of_succ_le hk) T = T_k ∧
      bmValid P δ T k (Nat.le_of_succ_le hk) E_k false)
    (m : Msg) (E : ROCache Query Digest) (hExt : ∀ q d, E_k q = some d → E q = some d)
    (hs : bmStop P ⟨k, hk⟩ (Fin.snoc T_k m) E = true) :
    (1 / 2 : ℝ) * realPrefixCacheProb P (k + 1) hk E (Fin.snoc T_k m) ≤
      ∑ x, let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E ∧ truncateTranscript hk T = Fin.snoc T_k m ∧
          BMFailPrefix P δ (k + 1) x then (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
  classical
  have hlt : bmPrefixGoodProb P (k + 1) hk E (Fin.snoc T_k m) <
      (1 / 2 : ℝ) * realPrefixCacheProb P (k + 1) hk E (Fin.snoc T_k m) := by
    simpa only [bmStop, decide_eq_true_eq] using hs
  let badSum := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
    let (H, T, vA, vB) := x
    if roAgreesCache H E ∧ truncateTranscript hk T = Fin.snoc T_k m ∧
        HasIntersection (vA.truncate hk le_rfl).queries
          (vB.truncate hk le_rfl).queries (roCacheDom E) then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0
  have hsplit : realPrefixCacheProb P (k + 1) hk E (Fin.snoc T_k m) =
      bmPrefixGoodProb P (k + 1) hk E (Fin.snoc T_k m) + badSum := by
    rw [realPrefixCacheProb, bmPrefixGoodProb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    by_cases h12 : roAgreesCache H E ∧ truncateTranscript hk T = Fin.snoc T_k m
    · by_cases h3 : HasIntersection (vA.truncate hk le_rfl).queries
          (vB.truncate hk le_rfl).queries (roCacheDom E) <;>
        simp only [h12.1, h12.2, h3, not_true_eq_false, not_false_eq_true, and_self, and_false,
          ↓reduceIte, zero_add, add_zero]
    · simp only [h12, ↓reduceIte]
      rw [ite_eq_right fun h => h12 ⟨h.1, h.2.1⟩, ite_eq_right fun h => h12 ⟨h.1, h.2.1⟩, add_zero]
  have hbad : (1 / 2 : ℝ) * realPrefixCacheProb P (k + 1) hk E (Fin.snoc T_k m) ≤ badSum :=
    le_of_add_le_add_left <| (add_le_add_left hlt.le _).trans_eq <|
      (by rw [← add_mul, add_halves, one_mul] : (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ = _).trans hsplit
  refine hbad.trans (Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_)
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    rcases h1 with ⟨hAg, hTk, hInt⟩
    have hTxk : truncateTranscript (Nat.le_of_succ_le hk) T = T_k :=
      funext fun i => (congrFun hTk i.castSucc).trans
        (Fin.snoc_castSucc (α := fun _ : Fin (k + 1) => Msg) m T_k i)
    rcases hex with ⟨T0, hT0, hv⟩
    have hst : bmPrefixState P δ H T k (Nat.le_of_succ_le hk) = (E_k, false) :=
      (bmPrefixState_eq_iff P δ H T k (Nat.le_of_succ_le hk) E_k false).mpr
        ⟨(bmValid_congr_prefix P δ T0 T k (Nat.le_of_succ_le hk) E_k false
          (hT0.trans hTxk.symm)).mp hv, fun q d hq => hAg q d (hExt q d hq)⟩
    exact h2 ⟨hAg, hTk, not_good_imp_bmFailPrefix P δ (H, T, vA, vB) (k + 1) hk E
      (fun j hj => Bool.eq_false_iff.mpr fun htr => by
        simpa only [hst, Bool.false_eq_true] using bmPrefixState_ab_mono P δ H T
          (Nat.le_of_lt_succ hj) (Nat.le_of_succ_le hk) htr)
      (fun j hj => (bmPrefixState_dom_mono P δ H T (Nat.le_of_lt_succ hj)
        (Nat.le_of_succ_le hk)).trans fun q hq => by
          rw [hst] at hq
          simp only [roCacheDom, mem_filter, mem_univ, true_and, Option.isSome_iff_exists] at hq ⊢
          exact hq.imp fun d => hExt q d) hInt⟩
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Per-fiber fresh-abort inequality for `bmHeavyQueryEve_abort_fresh_step`. -/
private theorem bmHeavyQueryEve_abort_fiber (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k + 1 ≤ P.rounds) (T_k : Fin k → Msg) (E_k : ROCache Query Digest)
    (hex : ∃ T, truncateTranscript (Nat.le_of_succ_le hk) T = T_k ∧
      bmValid P δ T k (Nat.le_of_succ_le hk) E_k false) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    let loop := fun (T : Fin P.rounds → Msg) (H : Query → Digest) =>
      evePhaseLoop
        (fun E => if bmStop P ⟨k, hk⟩ (truncateTranscript hk T) E then none
          else bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T) E)
        H (Fintype.card Query) E_k
    (1 / 2 : ℝ) * (∑ x, let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E_k ∧ truncateTranscript (Nat.le_of_succ_le hk) T = T_k then
          (μ x).toReal * (if bmStop P ⟨k, hk⟩ (truncateTranscript hk T) (loop T H) = true
            then 1 else 0) else 0) ≤
      ∑ x, let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E_k ∧ truncateTranscript (Nat.le_of_succ_le hk) T = T_k then
          (μ x).toReal * (if BMFailPrefix P δ (k + 1) x ∧
            bmStop P ⟨k, hk⟩ (truncateTranscript hk T) (loop T H) = true then 1 else 0)
        else 0 := by
  classical
  intro μ loop
  rw [fullPrefix_fiber_split_msg P hk E_k T_k, fullPrefix_fiber_split_msg P hk E_k T_k,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hst := evePhaseLoop_stopping_and_le P (k + 1) hk (Fin.snoc T_k m)
    (BMFailPrefix P δ (k + 1))
    (fun E => bmStop P ⟨k, hk⟩ (Fin.snoc T_k m) E = true)
    (fun E => if bmStop P ⟨k, hk⟩ (Fin.snoc T_k m) E then none
      else bmPick P δ ⟨k, hk⟩ (Fin.snoc T_k m) E)
    (1 / 2) (Fintype.card Query) E_k
    (fun E hExt hs => bmStop_true_imp_fail_ge_half P δ k hk T_k E_k hex m E hExt hs)
  dsimp only at hst
  refine (le_of_eq (congrArg _ (Finset.sum_congr rfl fun ⟨H, T, _, _⟩ _ => ?_))).trans
    (hst.trans (le_of_eq (Finset.sum_congr rfl fun ⟨H, T, _, _⟩ _ => ?_))) <;>
  · by_cases h1 : roAgreesCache H E_k ∧ truncateTranscript hk T = Fin.snoc T_k m
    · by_cases hs : bmStop P ⟨k, hk⟩ (Fin.snoc T_k m) (evePhaseLoop
          (fun E => if bmStop P ⟨k, hk⟩ (Fin.snoc T_k m) E then none
            else bmPick P δ ⟨k, hk⟩ (Fin.snoc T_k m) E)
          H (Fintype.card Query) E_k) = true
      · simp only [h1.1, h1.2, hs, and_self, and_true, true_and, ↓reduceIte, mul_one, mul_zero,
          mul_ite, μ, loop]
      · simp only [h1.1, h1.2, hs, Bool.false_eq_true, and_self, and_false, ↓reduceIte,
          mul_zero, μ, loop]
    · by_cases hAg : roAgreesCache H E_k
      · have hTm : truncateTranscript hk T ≠ Fin.snoc T_k m := fun h => h1 ⟨hAg, h⟩
        simp only [hAg, hTm, and_false, false_and, ↓reduceIte]
      · simp only [hAg, false_and, ↓reduceIte]

/-- Fresh-abort step `(ab_k = false ∧ ab_{k+1} = true)` for `bmHeavyQueryEve_abort_le`. -/
private theorem bmHeavyQueryEve_abort_fresh_step (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (1 / 2 : ℝ) * (∑ x, let (H, T, _, _) := x
        open Classical in
        if (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false ∧
          (bmPrefixState P δ H T (k + 1) hk).2 = true then (μ x).toReal else 0) ≤
      ∑ x, let (H, T, _, _) := x
        open Classical in
        if BMFailPrefix P δ (k + 1) x ∧
          (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false ∧
          (bmPrefixState P δ H T (k + 1) hk).2 = true then (μ x).toReal else 0 := by
  classical
  intro μ
  let step (H : Query → Digest) (T : Fin P.rounds → Msg) (E : ROCache Query Digest) : Prop :=
    bmStop P ⟨k, hk⟩ (truncateTranscript hk T) (evePhaseLoop
      (fun E' => if bmStop P ⟨k, hk⟩ (truncateTranscript hk T) E' then none
        else bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T) E')
      H (Fintype.card Query) E) = true
  have hrew (Q : _ → Prop) :
      (∑ x, let (H, T, _, _) := x
        if Q x ∧ (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false ∧
          (bmPrefixState P δ H T (k + 1) hk).2 = true then (μ x).toReal else 0) =
      ∑ x, let (H, T, _, _) := x
        (μ x).toReal * if Q x ∧ (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false ∧
          step H T (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).1 then 1 else 0 :=
    Finset.sum_congr rfl fun ⟨H, T, _, _⟩ _ => by
      dsimp only
      cases hab : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 <;>
        simp only [bmPrefixState, step, hab, Bool.false_eq_true, Bool.true_eq_false, true_and,
          false_and, and_false, ↓reduceIte, mul_one, mul_zero, μ, mul_ite]
  have hL := hrew (fun _ => True)
  simp only [true_and] at hL
  rw [hL, hrew (BMFailPrefix P δ (k + 1)),
    bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk)
      (fun H T E ab _ _ => if ab = false ∧ step H T E then 1 else 0),
    bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk)
      (fun H T E ab vA vB => if BMFailPrefix P δ (k + 1) (H, T, vA, vB) ∧ ab = false ∧
        step H T E then 1 else 0),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun T_k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun E_k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ab _ => ?_
  by_cases hex : ∃ T, truncateTranscript (Nat.le_of_succ_le hk) T = T_k ∧
      bmValid P δ T k (Nat.le_of_succ_le hk) E_k ab
  · simp only [hex, ↓reduceIte]
    cases ab with
    | true =>
      simp only [Bool.true_eq_false, false_and, and_false, ↓reduceIte, mul_zero, ite_self,
        Finset.sum_const_zero, le_rfl]
    | false =>
      have hf := bmHeavyQueryEve_abort_fiber P δ k hk T_k E_k hex
      dsimp only at hf
      exact (congrArg _ (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
        simp only [step, true_and])).le.trans
        (hf.trans (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by simp only [step, true_and]).le)
  · simp only [hex, ↓reduceIte, mul_zero, le_rfl]

/-- At every prefix `k ≤ P.rounds`, `(1 / 2) * Pr[ab_k = true] ≤ Pr[BMFailPrefix k ∧ ab_k]`. -/
theorem bmHeavyQueryEve_abort_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k ≤ P.rounds) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (1 / 2 : ℝ) * (∑ x, let (H, T, _, _) := x
        open Classical in
        if (bmPrefixState P δ H T k hk).2 = true then (μ x).toReal else 0) ≤
      ∑ x, let (H, T, _, _) := x
        open Classical in
        if BMFailPrefix P δ k x ∧ (bmPrefixState P δ H T k hk).2 = true then
          (μ x).toReal else 0 := by
  classical
  intro μ
  induction k with
  | zero =>
    simp only [bmPrefixState, Bool.false_eq_true, and_false, ↓reduceIte, Finset.sum_const_zero,
      mul_zero, le_rfl]
  | succ k ih =>
    have hLsplit : (∑ x, let (H, T, _, _) := x
          if (bmPrefixState P δ H T (k + 1) hk).2 = true then (μ x).toReal else 0) =
        (∑ x, let (H, T, _, _) := x
          if (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = true then (μ x).toReal else 0) +
        (∑ x, let (H, T, _, _) := x
          if (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false ∧
            (bmPrefixState P δ H T (k + 1) hk).2 = true then (μ x).toReal else 0) :=
      (Finset.sum_congr rfl fun ⟨H, T, _, _⟩ _ => by
        dsimp only
        cases hab : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 <;>
          simp only [bmPrefixState, hab, Bool.false_eq_true, Bool.true_eq_false, true_and,
            false_and, ↓reduceIte, add_zero, zero_add]).trans Finset.sum_add_distrib
    rw [hLsplit, mul_add]
    refine (add_le_add (ih (Nat.le_of_succ_le hk))
      (bmHeavyQueryEve_abort_fresh_step P δ k hk)).trans (Finset.sum_add_distrib.symm.trans_le
        (Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_))
    dsimp only
    cases hab : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 with
    | false =>
      simp only [Bool.false_eq_true, and_false, true_and, ↓reduceIte, zero_add]
      exact (ite_congr rfl (fun _ => rfl) (fun _ => rfl)).le
    | true =>
      by_cases h1 : BMFailPrefix P δ k (H, T, vA, vB)
      · have h1' : BMFailPrefix P δ (k + 1) (H, T, vA, vB) :=
          h1.imp fun _ ⟨hr, hf⟩ => ⟨Nat.lt_succ_of_lt hr, hf⟩
        simp only [bmPrefixState, hab, h1, h1', Bool.true_eq_false, false_and, and_false,
          and_self, ↓reduceIte, add_zero, le_rfl]
      · by_cases h2 : BMFailPrefix P δ (k + 1) (H, T, vA, vB) <;>
          simp only [bmPrefixState, hab, h1, h2, Bool.true_eq_false, and_false,
            and_true, ↓reduceIte, add_zero, le_rfl, ENNReal.toReal_nonneg]

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
