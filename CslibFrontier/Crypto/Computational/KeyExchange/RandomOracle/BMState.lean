/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMGoodViews

/-!
# Barak–Mahmoody Stop-on-Red Multi-Round Eavesdropper (`bmHeavyQueryEve`)

This module implements the stop-on-red heavy-query eavesdropper `bmHeavyQueryEve P δ` for
arbitrary-round ROM key-agreement protocols as unregistered intermediate steps toward the roadmap
tracked at https://github.com/cslib-community/cslib-frontier/issues/13735:

1. **Stop-on-Red Multi-Round State**: `bmStop`, `bmPick`, `bmPrefixState`, `bmHeavyQueryEve`,
   validity characterization (`bmPrefixState_eq_iff`, `bmValid_congr_prefix`), fiber partition
   (`bmPrefix_fiber_partition`), monotonicity (`bmPrefixState_dom_mono`, `bmPrefixState_ab_mono`),
   and post-round non-heaviness (`bmPrefixState_not_ab_no_heavy`).
2. **Expected Query Bound (`bmHeavyQueryEve_expected_queries_le`)**: every query asked while not
   red has conditional real probability `≥ δ / 2`, yielding
   `E[|(bmHeavyQueryEve P δ H T).1|] ≤ 2 * P.totalBudget / δ`.

## Scope

All theorems here are unregistered intermediate steps toward `#13735`; no cited key-exchange
endpoint is claimed.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Stop-on-Red Multi-Round Eavesdropper (`bmHeavyQueryEve`) -/

/-- Stop predicate ("red view") after turn `r`: `GViews` mass drops below `1 / 2` of fiber mass. -/
@[expose] noncomputable def bmStop (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_r : Fin (r.val + 1) → Msg) (E : ROCache Query Digest) : Bool :=
  open scoped Classical in
  decide (bmPrefixGoodProb P (r.val + 1) r.isLt E T_r <
    (1 / 2 : ℝ) * realPrefixCacheProb P (r.val + 1) r.isLt E T_r)

/-- Heavy-query picker with respect to `GViews` after turn `r`. -/
@[expose] noncomputable def bmPick (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds) (T_r : Fin (r.val + 1) → Msg) (E : ROCache Query Digest) :
    Option Query :=
  open scoped Classical in
  if h : ∃ q : Query, E q = none ∧
      δ * bmPrefixGoodProb P (r.val + 1) r.isLt E T_r ≤
        bmPrefixGoodQueryProb P (r.val + 1) r.isLt E T_r q then
    some (Classical.choose h)
  else none

/-- State `(E_k, ab_k)` of Barak–Mahmoody's stop-on-red heavy-query Eve after `k` turns. -/
@[expose] noncomputable def bmPrefixState (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest × Bool
  | 0, _ => (fun _ => none, false)
  | k + 1, hk =>
      let prev := bmPrefixState P δ H T k (Nat.le_of_succ_le hk)
      if prev.2 then (prev.1, true)
      else
        let E' := evePhaseLoop
          (fun E => if bmStop P ⟨k, hk⟩ (truncateTranscript hk T) E then none
            else bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T) E)
          H (Fintype.card Query) prev.1
        (E', bmStop P ⟨k, hk⟩ (truncateTranscript hk T) E')

/-- Final `(E_final, ab_final)` produced by Barak–Mahmoody's eavesdropper after all rounds. -/
@[expose] noncomputable def bmHeavyQueryEve (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) : ROCache Query Digest × Bool :=
  bmPrefixState P δ H T P.rounds le_rfl

/-- Oracle-independent validity predicate for `bmPrefixState`. -/
@[expose] def bmValid (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest → Bool → Prop
  | 0, _, E, ab => E = (fun _ => none) ∧ ab = false
  | k + 1, hk, E, ab =>
      ∃ E_prev ab_prev, bmValid P δ T k (Nat.le_of_succ_le hk) E_prev ab_prev ∧
        ((ab_prev = true ∧ E = E_prev ∧ ab = true) ∨
          (ab_prev = false ∧
            evePhaseValid
              (fun E' => if bmStop P ⟨k, hk⟩ (truncateTranscript hk T) E' then none
                else bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T) E')
              (Fintype.card Query) E_prev E ∧
            ab = bmStop P ⟨k, hk⟩ (truncateTranscript hk T) E))

/-- Cache domains only grow across rounds of `bmPrefixState`. -/
theorem bmPrefixState_dom_mono (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ P.rounds) :
    roCacheDom (bmPrefixState P δ H T k₁ (le_trans h12 hk₂)).1 ⊆
      roCacheDom (bmPrefixState P δ H T k₂ hk₂).1 := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp h12
    exact Finset.Subset.refl _
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact Finset.Subset.refl _
    · refine (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk₂)).trans ?_
      simp only [bmPrefixState]
      split_ifs
      · exact Finset.Subset.refl _
      · exact evePhaseLoop_dom_subset _ H _ _

/-- Abort flag is monotone: once `ab_k = true`, `ab_{k'} = true` for all `k' ≥ k`. -/
theorem bmPrefixState_ab_mono (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ P.rounds)
    (hab : (bmPrefixState P δ H T k₁ (le_trans h12 hk₂)).2 = true) :
    (bmPrefixState P δ H T k₂ hk₂).2 = true := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp h12
    exact hab
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact hab
    · have hprev := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk₂) hab
      simp only [bmPrefixState, hprev, ↓reduceIte]

/-- Exact characterization `bmPrefixState = (E, ab) ↔ bmValid ∧ roAgreesCache H E`. -/
theorem bmPrefixState_eq_iff (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (ab : Bool) :
    bmPrefixState P δ H T k hk = (E, ab) ↔ bmValid P δ T k hk E ab ∧ roAgreesCache H E := by
  induction k generalizing E ab with
  | zero =>
    simp only [bmPrefixState, bmValid, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, fun _ _ h => by cases h1.symm ▸ h⟩,
      fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩
  | succ k ih =>
    obtain ⟨hvPrev, hprevAg⟩ := (ih (Nat.le_of_succ_le hk)
      (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).1
      (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2).mp rfl
    constructor
    · intro heq
      simp only [bmPrefixState] at heq
      by_cases habp : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = true
      · simp only [habp, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨⟨_, _, hvPrev, Or.inl ⟨habp, rfl, rfl⟩⟩, hprevAg⟩
      · have hbf : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false :=
          Bool.eq_false_iff.mpr habp
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨hE, hAb⟩
        obtain ⟨hvStep, hAg⟩ := (evePhaseLoop_eq_iff _ H _ _ _ hprevAg).mp hE
        exact ⟨⟨_, _, hvPrev, Or.inr ⟨hbf, hvStep, hAb.symm.trans (congrArg _ hE)⟩⟩, hAg⟩
    · rintro ⟨⟨E_prev, ab_prev, hvPrev', hcase⟩, hAg⟩
      have hAgPrev : roAgreesCache H E_prev := by
        rcases hcase with ⟨_, rfl, _⟩ | ⟨_, hvStep, _⟩
        · exact hAg
        · exact fun x d hx => hAg x d (evePhaseValid_preserves _ _ _ _ hvStep x d hx)
      have hPrevEq := (ih (Nat.le_of_succ_le hk) E_prev ab_prev).mpr ⟨hvPrev', hAgPrev⟩
      simp only [bmPrefixState, hPrevEq]
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hvStep, rfl⟩
      · simp only [↓reduceIte]
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
        have hE := (evePhaseLoop_eq_iff _ H _ _ _ hAgPrev).mpr ⟨hvStep, hAg⟩
        exact ⟨hE, congrArg _ hE⟩

/-- `bmValid` at prefix `k` depends only on `truncateTranscript hk T`. -/
theorem bmValid_congr_prefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T₁ T₂ : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds)
    (E : ROCache Query Digest) (ab : Bool)
    (hT : truncateTranscript hk T₁ = truncateTranscript hk T₂) :
    bmValid P δ T₁ k hk E ab ↔ bmValid P δ T₂ k hk E ab := by
  induction k generalizing E ab with
  | zero => rfl
  | succ k ih =>
    simp only [bmValid, hT]
    have hprev : truncateTranscript (Nat.le_of_succ_le hk) T₁ =
        truncateTranscript (Nat.le_of_succ_le hk) T₂ :=
      funext fun r => congrFun hT ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
    constructor
    · rintro ⟨Ep, ap, h1, h2⟩
      exact ⟨Ep, ap, (ih (Nat.le_of_succ_le hk) Ep ap hprev).mp h1, h2⟩
    · rintro ⟨Ep, ap, h1, h2⟩
      exact ⟨Ep, ap, (ih (Nat.le_of_succ_le hk) Ep ap hprev).mpr h1, h2⟩

/-- Fiber partition of `fullPrefixLaw` by `(T_k, E_k, ab_k)` of `bmPrefixState`. -/
theorem bmPrefix_fiber_partition (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k ≤ P.rounds)
    (f : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest → Bool →
      PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, let (H, T, vA, vB) := x
      (μ x).toReal * f H T (bmPrefixState P δ H T k hk).1
        (bmPrefixState P δ H T k hk).2 vA vB) =
    ∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
      if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        ∑ x, let (H, T, vA, vB) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
            (μ x).toReal * f H T E ab vA vB else 0
      else 0 := by
  classical
  intro μ
  have h1 (T_k : Fin k → Msg) :
      (∑ E : ROCache Query Digest, ∑ ab : Bool,
        if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
          ∑ x, let (H, T, vA, vB) := x
            if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
              (μ x).toReal * f H T E ab vA vB else 0 else 0) =
      ∑ x, ∑ p : ROCache Query Digest × Bool, let (H, T, vA, vB) := x
        if (∃ T', truncateTranscript hk T' = T_k ∧ bmValid P δ T' k hk p.1 p.2) ∧
            roAgreesCache H p.1 ∧ truncateTranscript hk T = T_k then
          (μ x).toReal * f H T p.1 p.2 vA vB else 0 := by
    rw [← Fintype.sum_prod_type']
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨E, ab⟩ _ => ?_
    by_cases hv : ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab
    · simp only [hv, true_and, ↓reduceIte]
    · simp only [hv, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
  rw [Finset.sum_eq_single (truncateTranscript hk T)]
  · rw [Finset.sum_eq_single (bmPrefixState P δ H T k hk)]
    · obtain ⟨hv, hag⟩ := (bmPrefixState_eq_iff P δ H T k hk _ _).mp rfl
      have hex : ∃ T', truncateTranscript hk T' = truncateTranscript hk T ∧
          bmValid P δ T' k hk (bmPrefixState P δ H T k hk).1
            (bmPrefixState P δ H T k hk).2 := ⟨T, rfl, hv⟩
      simp only [hex, hag, and_self, ↓reduceIte]
    · rintro ⟨E, ab⟩ _ hne
      have hnot : ¬ ((∃ T', truncateTranscript hk T' = truncateTranscript hk T ∧
          bmValid P δ T' k hk E ab) ∧ roAgreesCache H E) := by
        rintro ⟨⟨T', hT', hvT⟩, hag⟩
        have hvx := (bmValid_congr_prefix P δ T' T k hk E ab hT').mp hvT
        exact hne ((bmPrefixState_eq_iff P δ H T k hk E ab).mpr ⟨hvx, hag⟩).symm
      simp only [and_true, hnot, ↓reduceIte]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro T_k _ hne
    exact Finset.sum_eq_zero fun _ _ => by simp only [Ne.symm hne, and_false, ↓reduceIte]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- When `bmPrefixState` finishes a nonempty prefix `k > 0` with `ab = false`, `stop` is `false`
and no uncached query is `δ`-heavy for `GViews`. -/
theorem bmPrefixState_not_ab_no_heavy (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    (k : ℕ) (hk0 : 0 < k) (hk : k ≤ P.rounds)
    (hnotAb : (bmPrefixState P δ H T k hk).2 = false) :
    let E := (bmPrefixState P δ H T k hk).1
    (1 / 2 : ℝ) * realPrefixCacheProb P k hk E (truncateTranscript hk T) ≤
      bmPrefixGoodProb P k hk E (truncateTranscript hk T) ∧
    ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P k hk E (truncateTranscript hk T) q ≤
        δ * bmPrefixGoodProb P k hk E (truncateTranscript hk T) := by
  classical
  cases k with
  | zero => omega
  | succ m =>
    intro E
    let pick := fun E' => if bmStop P ⟨m, hk⟩ (truncateTranscript hk T) E' then none
      else bmPick P δ ⟨m, hk⟩ (truncateTranscript hk T) E'
    let Eprev := (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).1
    have hprevNotAb : (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).2 = false :=
      Bool.eq_false_iff.mpr fun h => by
        simpa only [hnotAb, Bool.false_eq_true] using
          bmPrefixState_ab_mono P δ H T (Nat.le_succ m) hk h
    have hstep : bmPrefixState P δ H T (m + 1) hk =
        (evePhaseLoop pick H (Fintype.card Query) Eprev,
          bmStop P ⟨m, hk⟩ (truncateTranscript hk T)
            (evePhaseLoop pick H (Fintype.card Query) Eprev)) := by
      simp only [bmPrefixState, hprevNotAb, Bool.false_eq_true, ↓reduceIte, pick, Eprev]
    have hEeq : evePhaseLoop pick H (Fintype.card Query) Eprev = E := congrArg Prod.fst hstep.symm
    have hsf : bmStop P ⟨m, hk⟩ (truncateTranscript hk T) E = false := by
      simpa only [hnotAb, hEeq] using congrArg Prod.snd hstep.symm
    have hhalted := hEeq ▸ evePhaseLoop_halted pick H (Fintype.card Query) Eprev (Nat.sub_le _ _)
    refine ⟨by simpa only [bmStop, decide_eq_false_iff_not, not_lt] using hsf, fun q hq => ?_⟩
    have hnone : E q = none := by
      simpa only [roCacheDom, mem_filter, mem_univ, true_and, Option.isSome_iff_ne_none,
        not_not] using hq
    by_contra hgt
    have hex : ∃ q', E q' = none ∧
        δ * bmPrefixGoodProb P (m + 1) hk E (truncateTranscript hk T) ≤
          bmPrefixGoodQueryProb P (m + 1) hk E (truncateTranscript hk T) q' :=
      ⟨q, hnone, (not_le.mp hgt).le⟩
    exact hhalted _
      (by simp only [pick, hsf, Bool.false_eq_true, ↓reduceIte, bmPick, dite_eq_left hex])
      (Classical.choose_spec hex).1

/-! ### Expected Query Bound (`bmHeavyQueryEve_expected_queries_le`) -/

/-- **Expected Query Bound for `bmHeavyQueryEve`**: across arbitrary rounds,
`E[|(bmHeavyQueryEve P δ H T).1|] ≤ 2 * P.totalBudget / δ`. -/
theorem bmHeavyQueryEve_expected_queries_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, let (H, T, _, _) := x
      (μ x).toReal * ((roCacheDom (bmHeavyQueryEve P δ H T).1).card : ℝ)) ≤
      2 * (P.totalBudget : ℝ) / δ := by
  classical
  intro μ
  have htele (k : ℕ) (hk : k ≤ P.rounds) :
      0 ≤ ∑ x, let (H, T, vA, vB) := x
        (μ x).toReal * prefixPot P (δ / 2) (bmPrefixState P δ H T k hk).1 vA vB := by
    induction k with
    | zero =>
      simp only [prefixPot, bmPrefixState, roCacheDom, Option.isSome_none, Bool.false_eq_true,
        filter_false, inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_self,
        Finset.sum_const_zero, le_rfl]
    | succ k ih =>
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      rw [bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk)
        (fun _ _ E _ vA vB => prefixPot P (δ / 2) E vA vB)]
      let pick (T_next : Fin (k + 1) → Msg) (E' : ROCache Query Digest) :=
        if bmStop P ⟨k, hk⟩ T_next E' then none else bmPick P δ ⟨k, hk⟩ T_next E'
      simp only [bmPrefixState, apply_ite Prod.fst]
      rw [bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk) (fun H T E ab vA vB =>
        prefixPot P (δ / 2) (if ab then E else
          evePhaseLoop (pick (truncateTranscript hk T)) H (Fintype.card Query) E) vA vB)]
      refine Finset.sum_le_sum fun T_k _ => Finset.sum_le_sum fun E _ =>
        Finset.sum_le_sum fun ab _ => ?_
      split_ifs with hex hab
      · exact le_rfl
      · rw [fullPrefix_fiber_split_msg P hk E T_k, fullPrefix_fiber_split_msg P hk E T_k]
        refine Finset.sum_le_sum fun m _ =>
          (evePhaseLoop_potential_submartingale P (k + 1) hk (Fin.snoc T_k m)
            (pick (Fin.snoc T_k m)) (δ / 2) (fun E' q hp _ => by
              dsimp only [pick] at hp
              split_ifs at hp with hs
              unfold bmPick at hp
              split_ifs at hp with hexq
              rcases Option.some.inj hp with rfl
              exact (mul_one_div δ 2 ▸ mul_assoc δ (1 / 2 : ℝ) _).le.trans
                ((mul_le_mul_of_nonneg_left (by
                    simpa only [bmStop, decide_eq_false_iff_not, not_lt] using
                      Bool.eq_false_iff.mpr hs) hδ.le).trans
                  ((Classical.choose_spec hexq).2.trans
                    (bmPrefixGoodQueryProb_le_real P (k + 1) hk E' (Fin.snoc T_k m) _))))
            (Fintype.card Query) E).trans_eq (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ =>
              ite_congr rfl (fun h => by simp only [h.2]) (fun _ => rfl))
      · exact le_rfl
  have hfinal := htele P.rounds le_rfl
  unfold bmHeavyQueryEve
  simp only [prefixPot, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (δ / 2),
    ← Finset.mul_sum] at hfinal
  have hle : (δ / 2) * ∑ x, (μ x).toReal * ((roCacheDom (bmPrefixState P δ x.1 x.2.1
      P.rounds le_rfl).1).card : ℝ) ≤ (P.totalBudget : ℝ) :=
    (sub_nonneg.mp hfinal).trans <|
      (Finset.sum_le_sum fun ⟨_, _, vA, vB⟩ _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans
          (card_union_queries_le vA vB))) ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal μ, one_mul])
  rw [div_mul_eq_mul_div, div_le_iff₀ two_pos] at hle
  exact (le_div_iff₀ hδ).mpr ((mul_comm _ _).trans_le (hle.trans_eq (mul_comm _ _)))

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
