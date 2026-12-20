/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Ensemble
public import CslibFrontier.Foundations.Data.Code.LTCodes.Peeling

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformSplit
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PMFSwap

/-!
# LT Codes: Abstract Ripple Process and Exact Deferred-Decision Coupling

This module defines the abstract dart-throwing ripple process (`RippleState`, `rippleInit`,
`rippleUpdate`, `rippleStepPMF`, `rippleRunFrom`, `abstractRipplePMF`) driven by i.i.d. release
times from `releaseTimePMF hK μ` [Luby2002], and proves the exact deferred-decision coupling
theorem (`ltGraphPMF_peelFail_eq_abstractRippleFail`): the peeling failure probability of `ltPeel`
on `ltGraphPMF N μ` equals the probability that the abstract ripple becomes empty at some step.

## Main definitions

* `RippleState`, `rippleInit`, `rippleUpdate`: state and deterministic single-step transition of
  the abstract dart-throwing ripple process.
* `rippleStepPMF`, `rippleRunFrom`, `abstractRipplePMF`: one-step and `K`-step Markov transition
  kernels for the abstract ripple process.

## Main results

* `rippleUpdate_inv_of_subset`, `rippleRunFrom_preserves_hist`, `rippleRunFrom_support_inv`:
  single-step and multi-step history-preservation and support invariants of the ripple process.
* `ltGraphPMF_peelFail_eq_abstractRippleFail`: exact deferred-decision coupling between
  `ltGraphPMF` peeling failure and `abstractRipplePMF` ripple emptiness.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (coin natRatioI one_sub_natRatioI uniformOfFinset
  mem_support_uniformOfFinset_iff uniformPowersetCard_split
  uniformPowersetCard_one_eq_map_singleton)

/-! ### Abstract Dart-Throwing Ripple Process -/

/-- State of the abstract dart-throwing ripple process: `processed` is the set of processed input
indices, `ripplePre` is the carried ripple (`⊆ univ \ processed`), and `histRipple` records the
ripple at each completed step. -/
structure RippleState (K : ℕ) where
  /-- Already-processed input indices. -/
  processed : Finset (Fin K)
  /-- Carried-over ripple before the next step's arrivals. -/
  ripplePre : Finset (Fin K)
  /-- Recorded ripple sets for completed steps. -/
  histRipple : Fin K → Finset (Fin K)
deriving DecidableEq

/-- Initial empty ripple state at step `0`. -/
@[expose] def rippleInit (K : ℕ) : RippleState K :=
  ⟨∅, ∅, fun _ => ∅⟩

/-- Deterministic state update at step `t` given arrived targets `arrSet ⊆ univ \ st.processed`. -/
def rippleUpdate {K : ℕ} (t : ℕ) (st : RippleState K)
    (arrSet : Finset (Fin K)) : RippleState K :=
  let R := st.ripplePre ∪ arrSet
  let U := Finset.univ \ st.processed
  let hist' := if h : t < K then Function.update st.histRipple ⟨t, h⟩ R else st.histRipple
  if hR : R.Nonempty then
    let x := R.min' hR
    ⟨insert x st.processed, R.erase x, hist'⟩
  else if hU : U.Nonempty then
    let x := U.min' hU
    ⟨insert x st.processed, R.erase x, hist'⟩
  else
    ⟨st.processed, R, hist'⟩

/-- `histRipple` projection of `rippleUpdate`. -/
theorem rippleUpdate_histRipple_eq {K : ℕ} (t : ℕ) (st : RippleState K)
    (arr : Finset (Fin K)) (s : Fin K) :
    (rippleUpdate t st arr).histRipple s =
      if h : t < K then Function.update st.histRipple ⟨t, h⟩ (st.ripplePre ∪ arr) s
      else st.histRipple s := by
  dsimp only [rippleUpdate]
  split_ifs <;> rfl

/-- `processed` projection of `rippleUpdate`. -/
theorem rippleUpdate_processed_eq {K : ℕ} (t : ℕ) (st : RippleState K) (arr : Finset (Fin K)) :
    (rippleUpdate t st arr).processed =
      if hR : (st.ripplePre ∪ arr).Nonempty then insert ((st.ripplePre ∪ arr).min' hR) st.processed
      else if hU : (Finset.univ \ st.processed).Nonempty then
        insert ((Finset.univ \ st.processed).min' hU) st.processed
      else st.processed := by
  dsimp only [rippleUpdate]
  split_ifs <;> rfl

/-- `ripplePre` projection of `rippleUpdate`. -/
theorem rippleUpdate_ripplePre_eq {K : ℕ} (t : ℕ) (st : RippleState K) (arr : Finset (Fin K)) :
    (rippleUpdate t st arr).ripplePre =
      if hR : (st.ripplePre ∪ arr).Nonempty then
        (st.ripplePre ∪ arr).erase ((st.ripplePre ∪ arr).min' hR)
      else if hU : (Finset.univ \ st.processed).Nonempty then
        (st.ripplePre ∪ arr).erase ((Finset.univ \ st.processed).min' hU)
      else st.ripplePre ∪ arr := by
  dsimp only [rippleUpdate]
  split_ifs <;> rfl

/-- Absorbing `st.ripplePre` into `arr` does not change `rippleUpdate t st arr`. -/
theorem rippleUpdate_union_self {K : ℕ} (t : ℕ) (st : RippleState K) (arr : Finset (Fin K)) :
    rippleUpdate t st (st.ripplePre ∪ arr) = rippleUpdate t st arr := by
  simp only [rippleUpdate, ← Finset.union_assoc, Finset.union_self]

/-- Helper: erasing `x` from `R' ⊆ univ \ P` keeps `R'.erase x ⊆ univ \ insert x P`. -/
private theorem erase_subset_sdiff_insert {K : ℕ} {P R' : Finset (Fin K)} {x : Fin K}
    (hR' : R' ⊆ Finset.univ \ P) : R'.erase x ⊆ Finset.univ \ insert x P := by
  finset_card

/-- Single-step invariant preservation for `rippleUpdate` on `ripplePre ⊆ univ \ processed`. -/
theorem rippleUpdate_inv_of_subset {K : ℕ} (t : ℕ) (st : RippleState K)
    (arr : Finset (Fin K)) (hPc : st.processed.card = t)
    (hRU : st.ripplePre ⊆ Finset.univ \ st.processed)
    (hUne : (Finset.univ \ st.processed).Nonempty) (harrU : arr ⊆ Finset.univ \ st.processed) :
    (rippleUpdate t st arr).processed.card = t + 1 ∧
      (rippleUpdate t st arr).ripplePre ⊆ Finset.univ \ (rippleUpdate t st arr).processed := by
  have hRsub : st.ripplePre ∪ arr ⊆ Finset.univ \ st.processed := Finset.union_subset hRU harrU
  have hstep {x : Fin K} (hx : x ∈ Finset.univ \ st.processed) :
      (insert x st.processed).card = t + 1 ∧
        (st.ripplePre ∪ arr).erase x ⊆ Finset.univ \ insert x st.processed :=
    ⟨by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, hPc],
      erase_subset_sdiff_insert hRsub⟩
  rw [rippleUpdate_processed_eq, rippleUpdate_ripplePre_eq]
  by_cases hR : (st.ripplePre ∪ arr).Nonempty
  · simpa only [hR, ↓reduceDIte] using hstep (hRsub (Finset.min'_mem _ hR))
  · simpa only [hR, hUne, ↓reduceDIte] using hstep (Finset.min'_mem _ hUne)

/-- Single random step of the abstract ripple process at step `t` under release schedule `τ`. -/
@[expose] noncomputable def rippleStepPMF {K N : ℕ} (τ : Fin N → Fin K) (t : ℕ)
    (st : RippleState K) : PMF (RippleState K) :=
  if hU : (Finset.univ \ st.processed).Nonempty then
    (Cslib.Probability.PMF.pi fun _ : Fin N =>
      uniformOfFinset (Finset.univ \ st.processed) hU).map fun y =>
        rippleUpdate t st ((Finset.univ.filter fun j : Fin N => (τ j).val = t).image y)
  else
    PMF.pure st

/-- Run `m` steps of the abstract ripple process starting at step index `t`. -/
@[expose] noncomputable def rippleRunFrom {K N : ℕ} (τ : Fin N → Fin K) :
    ℕ → ℕ → RippleState K → PMF (RippleState K)
  | _, 0, st => PMF.pure st
  | t, m + 1, st => (rippleStepPMF τ t st).bind (rippleRunFrom τ (t + 1) m)

/-- Tail-split identity for `rippleRunFrom`. -/
theorem rippleRunFrom_add {K N : ℕ} (τ : Fin N → Fin K) (t m₁ m₂ : ℕ) (st : RippleState K) :
    rippleRunFrom τ t (m₁ + m₂) st =
      (rippleRunFrom τ t m₁ st).bind (rippleRunFrom τ (t + m₁) m₂) := by
  induction m₁ generalizing t st with
  | zero => simp [rippleRunFrom]
  | succ m₁ ih =>
    rw [Nat.succ_add, rippleRunFrom, rippleRunFrom, PMF.bind_bind]
    congr 1
    funext st'
    rw [ih (t + 1) st', show t + 1 + m₁ = t + (m₁ + 1) by omega]

/-- Full `K`-step **Abstract Dart-Throwing Ripple Process** with i.i.d. release times from
`releaseTimePMF hK μ`. -/
@[expose] noncomputable def abstractRipplePMF {K : ℕ} (N : ℕ) (hK : 1 ≤ K)
    (μ : PMF (Finset.Icc 1 K)) : PMF (RippleState K) :=
  (Cslib.Probability.PMF.pi fun _ : Fin N => releaseTimePMF hK μ).bind fun τ =>
    rippleRunFrom τ 0 K (rippleInit K)

/-- `rippleRunFrom` preserves `histRipple s₀` for all `s₀ < t`. -/
theorem rippleRunFrom_preserves_hist {K N : ℕ} (τ : Fin N → Fin K) (t k : ℕ)
    (st : RippleState K) {s₀ : Fin K} (hs₀ : s₀.val < t)
    {fin : RippleState K} (hfin : fin ∈ (rippleRunFrom τ t k st).support) :
    fin.histRipple s₀ = st.histRipple s₀ := by
  induction k generalizing t st with
  | zero => rw [(PMF.mem_support_pure_iff _ _).mp hfin]
  | succ k ih =>
    obtain ⟨st₁, hst₁, hfin₁⟩ := (PMF.mem_support_bind_iff _ _ _).mp hfin
    rw [ih (t + 1) st₁ (by omega) hfin₁]
    unfold rippleStepPMF at hst₁
    split_ifs at hst₁ with hU
    · obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst₁
      rw [rippleUpdate_histRipple_eq]
      split_ifs with ht
      · exact Function.update_of_ne (Fin.ne_of_val_ne (ne_of_lt hs₀)) _ _
      · rfl
    · rw [(PMF.mem_support_pure_iff _ _).mp hst₁]

/-- `rippleRunFrom` preserves `processed.card = t` and `ripplePre ⊆ univ \ processed`. -/
theorem rippleRunFrom_support_inv {K N : ℕ} (τ : Fin N → Fin K) (t k : ℕ)
    (st : RippleState K) (htk : t + k ≤ K) (hPc : st.processed.card = t)
    (hRU : st.ripplePre ⊆ Finset.univ \ st.processed)
    {fin : RippleState K} (hfin : fin ∈ (rippleRunFrom τ t k st).support) :
    fin.processed.card = t + k ∧ fin.ripplePre ⊆ Finset.univ \ fin.processed := by
  induction k generalizing t st with
  | zero =>
    rw [(PMF.mem_support_pure_iff _ _).mp hfin, add_zero]
    exact ⟨hPc, hRU⟩
  | succ k ih =>
    obtain ⟨st₁, hst₁, hfin₁⟩ := (PMF.mem_support_bind_iff _ _ _).mp hfin
    have hUne : (Finset.univ \ st.processed).Nonempty := by finset_card
    simp only [rippleStepPMF, hUne, ↓reduceDIte, PMF.mem_support_map_iff] at hst₁
    obtain ⟨y, hy, rfl⟩ := hst₁
    have harrU : (Finset.univ.filter fun j : Fin N => (τ j).val = t).image y ⊆
        Finset.univ \ st.processed := fun z hz => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact (mem_support_uniformOfFinset_iff _ _).mp
        ((Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j)
    have hstep := rippleUpdate_inv_of_subset t st _ hPc hRU hUne harrU
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (t + 1) _ (by omega) hstep.1 hstep.2 hfin₁

/-! ### Remaining-Steps Peeling Formulation -/

/-- Deterministic remaining-steps peeling predicate matching `ltPeelComplete`. -/
private def peelRem {K N : ℕ} :
    ℕ → Finset (Fin K) → Finset (Fin K) → (Fin N → Finset (Fin K)) → Bool
  | 0, _, _, _ => true
  | m + 1, P, R, S =>
    if h : R.Nonempty then
      let x := R.min' h
      let P' := insert x P
      let R' := (R.erase x) ∪ Finset.univ.filter (fun y => ∃ j : Fin N, S j \ P' = {y})
      peelRem m P' R' S
    else false

private theorem ltPeelGraphAt_succ_of_nonempty {K N : ℕ} (G : Fin N → Finset (Fin K)) (r : ℕ)
    (hne : (ltGraphRipple G (ltPeelGraphAt G r)).Nonempty) :
    insert ((ltGraphRipple G (ltPeelGraphAt G r)).min' hne) (ltPeelGraphAt G r) =
      ltPeelGraphAt G (r + 1) := by
  conv_rhs => rw [ltPeelGraphAt, Function.iterate_succ_apply', ← ltPeelGraphAt]
  simp [ltPeelGraphStep, hne]

/-- Single-step ripple match between `G` and its `≥ 2`-degree truncation `S₀`. -/
private theorem ripple_step_eq_trunc {K N : ℕ} (G : Fin N → Finset (Fin K)) (r : ℕ)
    (hne : (ltGraphRipple G (ltPeelGraphAt G r)).Nonempty) :
    let x := (ltGraphRipple G (ltPeelGraphAt G r)).min' hne
    let S₀ : Fin N → Finset (Fin K) := fun j => if 2 ≤ (G j).card then G j else ∅
    (ltGraphRipple G (ltPeelGraphAt G r)).erase x ∪
      Finset.univ.filter (fun y => ∃ j : Fin N, S₀ j \ insert x (ltPeelGraphAt G r) = {y}) =
      ltGraphRipple G (ltPeelGraphAt G (r + 1)) := by
  intro x S₀
  have hP' := ltPeelGraphAt_succ_of_nonempty G r hne
  have hsdiff (A : Finset (Fin K)) :
      A \ ltPeelGraphAt G (r + 1) = (A \ ltPeelGraphAt G r).erase x := by
    rw [← hP']
    finset_card
  rw [hP']
  ext y
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
    true_and, ltGraphRipple]
  constructor
  · rintro (⟨hyx, j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨j, by rw [hsdiff, hj, Finset.erase_eq_of_notMem (by simpa using hyx.symm)]⟩
    · by_cases h2 : 2 ≤ (G j).card
      · exact ⟨j, by simpa [S₀, h2] using hj⟩
      · simp only [S₀, h2, ↓reduceIte, Finset.empty_sdiff] at hj
        exact absurd hj.symm (Finset.singleton_nonempty y).ne_empty
  · rintro ⟨j, hj⟩
    by_cases h2 : 2 ≤ (G j).card
    · exact Or.inr ⟨j, by simpa [S₀, h2] using hj⟩
    · have hy := Finset.mem_sdiff.mp (hj.symm ▸ Finset.mem_singleton_self y)
      have hG1 : G j = {y} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy.1, fun z hz => Finset.card_le_one.mp (show (G j).card ≤ 1 by omega) z hz y hy.1⟩
      have hyx : y ≠ x := fun heq => hy.2 (hP' ▸ heq ▸ Finset.mem_insert_self x _)
      have hyP : y ∉ ltPeelGraphAt G r := fun hm => hy.2 (hP' ▸ Finset.mem_insert_of_mem hm)
      refine Or.inl ⟨hyx, j, ?_⟩
      rw [hG1]
      finset_card

/-- `peelRem` agrees with `ltPeelComplete` when started at `P = ∅`, `R = ltGraphRipple G ∅`, and
`S j = if 2 ≤ (G j).card then G j else ∅`. -/
private theorem peelRem_eq_ltPeelComplete {K N : ℕ} (G : Fin N → Finset (Fin K)) :
    peelRem K ∅ (ltGraphRipple G ∅) (fun j => if 2 ≤ (G j).card then G j else ∅) =
      decide (ltPeelGraphAt G K = Finset.univ) := by
  set S₀ : Fin N → Finset (Fin K) := fun j => if 2 ≤ (G j).card then G j else ∅
  have hgen : ∀ m r, r + m = K →
      peelRem m (ltPeelGraphAt G r) (ltGraphRipple G (ltPeelGraphAt G r)) S₀ =
        decide (∀ s, r ≤ s → s < K → (ltGraphRipple G (ltPeelGraphAt G s)).Nonempty) := by
    intro m
    induction m with
    | zero => exact fun r hrm => by rw [peelRem, decide_eq_true fun s h1 h2 => by omega]
    | succ m ih =>
      intro r hrm
      unfold peelRem
      by_cases hne : (ltGraphRipple G (ltPeelGraphAt G r)).Nonempty
      · simp only [hne, ↓reduceDIte]
        rw [ripple_step_eq_trunc G r hne, ltPeelGraphAt_succ_of_nonempty G r hne,
          ih (r + 1) (by omega), decide_eq_decide]
        exact ⟨fun h s h1 h2 => (eq_or_lt_of_le h1).elim (· ▸ hne) (h s · h2),
          fun h s h1 h2 => h s (by omega) h2⟩
      · simp only [hne, ↓reduceDIte]
        exact (decide_eq_false fun hall => hne (hall r le_rfl (by omega))).symm
  have h0 := hgen K 0 (zero_add K)
  rw [ltPeelGraphAt, Function.iterate_zero_apply] at h0
  have hu : ltPeelGraphAt G K = Finset.univ ↔ (ltPeelGraphAt G K).card = K :=
    ⟨fun h => by rw [h, Finset.card_univ, Fintype.card_fin],
      fun h => Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using h)⟩
  rw [h0, decide_eq_decide, hu, (card_ltPeelGraphAt_le_and_eq_iff G K).2]
  exact ⟨fun h s hs => h s (Nat.zero_le s) hs, fun h s _ hs => h s hs⟩

/-- `peelRem` congruence when `S₁ j \ P = S₂ j \ P` or `S₁ j \ P ⊆ R ∧ S₂ j = ∅`. -/
private theorem peelRem_congr_step {K N : ℕ} (m : ℕ) (P R : Finset (Fin K))
    (S₁ S₂ : Fin N → Finset (Fin K))
    (h : ∀ j, S₁ j \ P = S₂ j \ P ∨ (S₁ j \ P ⊆ R ∧ S₂ j = ∅)) :
    peelRem m P R S₁ = peelRem m P R S₂ := by
  induction m generalizing P R with
  | zero => rfl
  | succ m ih =>
    unfold peelRem
    split_ifs with hne
    · set x := R.min' hne
      set P' := insert x P
      have hsdiff (A : Finset (Fin K)) : A \ P' = (A \ P).erase x := by finset_card
      have hR' : (R.erase x) ∪ Finset.univ.filter (fun y => ∃ j : Fin N, S₁ j \ P' = {y}) =
          (R.erase x) ∪ Finset.univ.filter (fun y => ∃ j : Fin N, S₂ j \ P' = {y}) := by
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hy | ⟨j, hj⟩)
          · exact Or.inl hy
          · rcases h j with heq | ⟨hsub, _⟩
            · exact Or.inr ⟨j, by rwa [hsdiff, ← heq, ← hsdiff]⟩
            · exact Or.inl (Finset.erase_subset_erase x hsub (hsdiff (S₁ j) ▸ hj ▸
                Finset.mem_singleton_self y))
        · rintro (hy | ⟨j, hj⟩)
          · exact Or.inl hy
          · rcases h j with heq | ⟨_, h2⟩
            · exact Or.inr ⟨j, by rwa [hsdiff, heq, ← hsdiff]⟩
            · simp only [h2, Finset.empty_sdiff] at hj
              exact absurd hj.symm (Finset.singleton_nonempty y).ne_empty
      dsimp only
      rw [hR']
      refine ih P' _ fun j => (h j).imp (fun heq => by rw [hsdiff, hsdiff, heq]) fun ⟨hsub, h2⟩ =>
        ⟨hsdiff (S₁ j) ▸ (Finset.erase_subset_erase x hsub).trans Finset.subset_union_left, h2⟩
    · rfl

/-! ### One-Step Deferred-Decision Factorization -/

/-- Independent uniform `c j`-subsets of `U` at coordinates with `2 ≤ c j ≤ U.card`, and `∅`
elsewhere. -/
private noncomputable def subsetProfilePMF {K N : ℕ} (U : Finset (Fin K)) (c : Fin N → ℕ) :
    PMF (Fin N → Finset (Fin K)) :=
  Cslib.Probability.PMF.pi fun j =>
    if h : 2 ≤ c j ∧ c j ≤ U.card then
      uniformOfFinset (U.powersetCard (c j)) (Finset.powersetCard_nonempty.mpr h.2)
    else PMF.pure ∅

/-- A sample of `subsetProfilePMF U c` has coordinates inside `U`, of size `c j` when
`2 ≤ c j ≤ U.card` and empty otherwise. -/
private theorem mem_support_subsetProfilePMF {K N : ℕ} {U : Finset (Fin K)} {c : Fin N → ℕ}
    {S : Fin N → Finset (Fin K)} (hS : S ∈ (subsetProfilePMF U c).support) (j : Fin N) :
    S j ⊆ U ∧ if 2 ≤ c j ∧ c j ≤ U.card then (S j).card = c j else S j = ∅ := by
  have hSj := (Cslib.Probability.PMF.mem_support_pi_iff _ S).mp hS j
  split_ifs at hSj ⊢
  · exact Finset.mem_powersetCard.mp ((mem_support_uniformOfFinset_iff _ _).mp hSj)
  · rw [PMF.mem_support_pure_iff] at hSj
    exact ⟨hSj ▸ Finset.empty_subset U, hSj⟩

/-- Degree profile with the degree-`1` coordinates zeroed out. -/
private def initProfile {K N : ℕ} (d : Fin N → Finset.Icc 1 K) (j : Fin N) : ℕ :=
  if 2 ≤ (d j).val then (d j).val else 0

/-- Peeling success indicator for remaining `m` steps under real uniform subsets of `univ \ P`. -/
private noncomputable def realRemPMF {K N : ℕ} (m : ℕ) (P R : Finset (Fin K))
    (c : Fin N → ℕ) : PMF Bool :=
  (subsetProfilePMF (Finset.univ \ P) c).map (peelRem m P R)

/-- Abstract dart-throwing completion from step `t` (`m = K - t` steps left). -/
private noncomputable def abstractRemPMF {K N : ℕ} (hK : 1 ≤ K) (t m : ℕ) (P R : Finset (Fin K))
    (c : Fin N → ℕ) : PMF Bool :=
  (subsetProfilePMF (Finset.univ.filter fun s : Fin K => t ≤ s.val) c).bind fun A =>
      match m with
      | 0 => PMF.pure true
      | m' + 1 =>
        if hR : R.Nonempty then
          let x := R.min' hR
          let st' : RippleState K := ⟨insert x P, R.erase x, fun _ => ∅⟩
          (rippleRunFrom (fun j => releaseStep hK (A j)) (t + 1) m' st').map fun fin =>
            decide (∀ s : Fin K, t + 1 ≤ s.val → s.val < t + 1 + m' → (fin.histRipple s).Nonempty)
        else PMF.pure false

/-- Shared one-step coin distribution for splitting unreleased degree profile `c`. -/
private noncomputable def stepCoin {N : ℕ} (m : ℕ) (c : Fin N → ℕ) (hc : ∀ j, c j ≤ m + 1)
    (j : Fin N) : PMF Bool :=
  if 2 ≤ c j then coin (natRatioI (c j) (m + 1) (hc j)) else PMF.pure false

/-- Next remaining degree profile after revealing coin vector `b`. -/
private def stepNextC {N : ℕ} (c : Fin N → ℕ) (b : Fin N → Bool) (j : Fin N) : ℕ :=
  if 2 ≤ c j then if b j then (if c j = 2 then 0 else c j - 1) else c j else 0

/-- On the support of `pi (stepCoin m c hc)`, every `stepNextC c b j ≤ m`. -/
private theorem stepNextC_le {N : ℕ} {m : ℕ} {c : Fin N → ℕ} {hc : ∀ j, c j ≤ m + 1}
    {b : Fin N → Bool} (hb : b ∈ (Cslib.Probability.PMF.pi (stepCoin m c hc)).support)
    (j : Fin N) : stepNextC c b j ≤ m := by
  have hbj := (Cslib.Probability.PMF.mem_support_pi_iff _ b).mp hb j
  unfold stepNextC
  by_cases h2 : 2 ≤ c j
  · cases hbval : b j
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_contra hgt
      have heq : c j = m + 1 := by
        have := hc j
        omega
      simp only [stepCoin, h2, ↓reduceIte, PMF.mem_support_iff, hbval,
        Cslib.Probability.PMF.coin_apply, Bool.false_eq_true] at hbj
      rw [one_sub_natRatioI (hc j) (Nat.succ_pos m), heq, Nat.sub_self] at hbj
      simp at hbj
    · simp only [h2, ↓reduceIte]
      split_ifs <;> have := hc j <;> omega
  · simp [h2]

/-- Single-coordinate split kernel on a set `V` of size `m` after removing a pivot `v`. -/
private noncomputable def splitKer {α : Type*} [DecidableEq α] (V : Finset α) (v : α)
    {m : ℕ} (hV : V.card = m) (c : ℕ) (hc : c ≤ m + 1) (bj : Bool) : PMF (Finset α) :=
  if 2 ≤ c then
    if bj then
      (uniformOfFinset (V.powersetCard (c - 1))
        (Finset.powersetCard_nonempty.mpr (by omega))).map (insert v)
    else if hle : c ≤ V.card then
      uniformOfFinset (V.powersetCard c) (Finset.powersetCard_nonempty.mpr hle)
    else PMF.pure ∅
  else PMF.pure ∅

/-- Bernoulli splitting of every coordinate of `subsetProfilePMF U c` on a pivot `v ∈ U`. -/
private theorem subsetProfilePMF_eq_bind_splitKer {K N : ℕ} (U V : Finset (Fin K)) (v : Fin K)
    {m : ℕ} (hv : v ∈ U) (hU : U.card = m + 1) (hUV : U.erase v = V) (hV : V.card = m)
    (c : Fin N → ℕ) (hc : ∀ j, c j ≤ m + 1) :
    subsetProfilePMF U c = (Cslib.Probability.PMF.pi (stepCoin m c hc)).bind fun b =>
      Cslib.Probability.PMF.pi fun j => splitKer V v hV (c j) (hc j) (b j) := by
  rw [subsetProfilePMF, ← Cslib.Probability.PMF.pi_bind]
  congr 1
  funext j
  by_cases h2 : 2 ≤ c j
  · have hle : c j ≤ U.card := hU ▸ hc j
    subst hUV
    simp only [h2, hle, and_self, ↓reduceDIte, stepCoin, ↓reduceIte]
    convert uniformPowersetCard_split U hv (by omega : 1 ≤ c j) hle using 2
    · simp [natRatioI, hU]
    · funext bj
      simp [splitKer, h2]
  · simp [h2, stepCoin, splitKer]

/-- Pointwise peeling identity after isolating newly released degree-2 symbols at step `x`. -/
private theorem realRem_support_peelRem_eq {K N : ℕ} {m : ℕ} {P R : Finset (Fin K)}
    {c : Fin N → ℕ} {b : Fin N → Bool} {y : Fin N → Fin K} {S : Fin N → Finset (Fin K)}
    (hR : R.Nonempty) (hyU' : ∀ j, y j ∈ Finset.univ \ insert (R.min' hR) P)
    (hSsub : ∀ j, S j ⊆ Finset.univ \ insert (R.min' hR) P ∧ (S j = ∅ ∨ 2 ≤ (S j).card))
    (hSrel : ∀ j, c j = 2 ∧ b j = true → S j = ∅) :
    let x := R.min' hR
    let P' := insert x P
    let strip (j : Fin N) (A : Finset (Fin K)) : Finset (Fin K) :=
      if 2 ≤ c j ∧ b j = true ∧ c j ≠ 2 then insert x A else A
    peelRem (m + 1) P R
      (fun j => if c j = 2 ∧ b j = true then insert x {y j} else strip j (S j)) =
      peelRem m P'
        ((R.erase x) ∪ (Finset.univ.filter fun j : Fin N => c j = 2 ∧ b j = true).image y) S := by
  intro x P' strip
  conv_lhs => unfold peelRem
  simp only [hR, ↓reduceDIte]
  have hdiff_rel (j : Fin N) : (insert x {y j} : Finset (Fin K)) \ P' = {y j} := by
    have := hyU' j
    finset_card
  have hstrip_diff (j : Fin N) : strip j (S j) \ P' = S j := by
    have := (hSsub j).1
    unfold strip
    split_ifs <;> finset_card
  have hR'_eq : (R.erase x) ∪ Finset.univ.filter (fun z => ∃ j : Fin N,
      (if c j = 2 ∧ b j = true then insert x {y j} else strip j (S j)) \ P' = {z}) =
      (R.erase x) ∪ (Finset.univ.filter fun j : Fin N => c j = 2 ∧ b j = true).image y := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro (hz | ⟨j, hj⟩)
      · exact Or.inl hz
      · by_cases hrel : c j = 2 ∧ b j = true
        · simp only [hrel, and_self, ↓reduceIte, hdiff_rel j, Finset.singleton_inj] at hj
          exact Or.inr ⟨j, hrel, hj⟩
        · simp only [hrel, ↓reduceIte, hstrip_diff j] at hj
          rcases (hSsub j).2 with h0 | h2
          · exact absurd (h0 ▸ hj).symm (Finset.singleton_nonempty z).ne_empty
          · have := congrArg Finset.card hj
            rw [Finset.card_singleton] at this
            omega
    · rintro (hz | ⟨j, hrel, rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨j, by simp [hrel, hdiff_rel j]⟩
  rw [hR'_eq]
  refine peelRem_congr_step m P' _ _ S fun j => ?_
  by_cases hrel : c j = 2 ∧ b j = true
  · refine Or.inr ⟨?_, hSrel j hrel⟩
    simp only [hrel, and_self, ↓reduceIte, hdiff_rel j, Finset.singleton_subset_iff]
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, rfl⟩)
  · left
    have := (hSsub j).1
    simp only [hrel, ↓reduceIte, hstrip_diff j]
    finset_card

/-- Rewriting the `y`-conditioned real kernel as a deterministic map of `U'` uniform subsets. -/
private theorem realRem_kerY_eq_map {K N m : ℕ} {U' : Finset (Fin K)} {x : Fin K}
    {c : Fin N → ℕ} {hc : ∀ j, c j ≤ m + 1} {b : Fin N → Bool} (hU'card : U'.card = m)
    (hb : b ∈ (Cslib.Probability.PMF.pi (stepCoin m c hc)).support) (y : Fin N → Fin K) :
    (Cslib.Probability.PMF.pi fun j =>
      if c j = 2 ∧ b j = true then PMF.pure (insert x {y j})
      else splitKer U' x hU'card (c j) (hc j) (b j)) =
      (subsetProfilePMF U' (stepNextC c b)).map (fun S j =>
          if c j = 2 ∧ b j = true then insert x {y j}
          else if 2 ≤ c j ∧ b j = true ∧ c j ≠ 2 then insert x (S j) else S j) := by
  rw [subsetProfilePMF, ← Cslib.Probability.PMF.pi_map (f := fun j A =>
    if c j = 2 ∧ b j = true then insert x {y j}
    else if 2 ≤ c j ∧ b j = true ∧ c j ≠ 2 then insert x A else A)]
  congr 1
  funext j
  have hncle : stepNextC c b j ≤ U'.card := hU'card ▸ stepNextC_le hb j
  by_cases hrel : c j = 2 ∧ b j = true
  · simp [stepNextC, hrel, PMF.map]
  · simp only [hrel, ↓reduceIte, splitKer]
    by_cases h2 : 2 ≤ c j
    · cases hbj : b j
      · have hnc : stepNextC c b j = c j := by simp [stepNextC, h2, hbj]
        simp only [h2, hnc, hnc ▸ hncle, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          and_false, false_and, and_self]
        exact (PMF.map_id _).symm
      · have hne2 : c j ≠ 2 := fun h => hrel ⟨h, hbj⟩
        have hnc : stepNextC c b j = c j - 1 := by simp [stepNextC, h2, hbj, hne2]
        simp [h2, hne2, hnc, show 2 ≤ c j - 1 by omega, hnc ▸ hncle]
    · simp [h2, stepNextC, PMF.map]

/-- Support-property helper for `realRemPMF_step`. -/
private theorem realRem_next_support {K N : ℕ} {U' : Finset (Fin K)} {c : Fin N → ℕ}
    {b : Fin N → Bool} {S : Fin N → Finset (Fin K)}
    (hS : S ∈ (subsetProfilePMF U' (stepNextC c b)).support) :
    (∀ j, S j ⊆ U' ∧ (S j = ∅ ∨ 2 ≤ (S j).card)) ∧
      (∀ j, c j = 2 ∧ b j = true → S j = ∅) := by
  refine ⟨fun j => ?_, fun j hrel => by
    simpa [stepNextC, hrel] using (mem_support_subsetProfilePMF hS j).2⟩
  obtain ⟨hsub, hSj⟩ := mem_support_subsetProfilePMF hS j
  split_ifs at hSj with h
  · exact ⟨hsub, Or.inr (hSj ▸ h.1)⟩
  · exact ⟨hsub, Or.inl hSj⟩

/-- Factoring `splitKer` through a uniform choice `yj ← uniformOfFinset U'` for newly released
degree-`2` symbols (`c j = 2 ∧ b j = true`). -/
private theorem splitKer_factor_uniform {K m : ℕ} (U' : Finset (Fin K)) (x : Fin K)
    (hU'card : U'.card = m) (hU'ne : U'.Nonempty) (cj : ℕ) (hcj : cj ≤ m + 1) (bj : Bool) :
    splitKer U' x hU'card cj hcj bj =
      (uniformOfFinset U' hU'ne).bind fun yj =>
        if cj = 2 ∧ bj = true then PMF.pure (insert x {yj})
        else splitKer U' x hU'card cj hcj bj := by
  by_cases hrel : cj = 2 ∧ bj = true
  · simp only [splitKer, hrel.1, hrel.2, ↓reduceIte, show 2 ≤ 2 by omega]
    change (uniformOfFinset (U'.powersetCard 1)
      (Finset.powersetCard_nonempty.mpr hU'ne.card_pos)).map (insert x) = _
    rw [uniformPowersetCard_one_eq_map_singleton U' hU'ne, PMF.map_comp, PMF.map]
    rfl
  · simp only [hrel, ↓reduceIte, PMF.bind_const]

/-- Helper: remaining complement `univ \ insert x P` is nonempty when `t + (m + 1) = K`, `0 < m`,
and `P.card = t`. -/
private theorem univ_sdiff_insert_nonempty {K t m : ℕ} {P R : Finset (Fin K)}
    (htm : t + (m + 1) = K) (hPc : P.card = t) (hRU : R ⊆ Finset.univ \ P) (hR : R.Nonempty)
    (hm : 0 < m) : (Finset.univ \ insert (R.min' hR) P).Nonempty := by
  have := hRU (Finset.min'_mem R hR)
  finset_card

/-- One-step factorization of `realRemPMF (m + 1)` via `uniformPowersetCard_split`. -/
private theorem realRemPMF_step {K N : ℕ} {t m : ℕ} {P R : Finset (Fin K)} {c : Fin N → ℕ}
    (htm : t + (m + 1) = K) (hPc : P.card = t) (hRU : R ⊆ Finset.univ \ P)
    (hc : ∀ j, c j ≤ m + 1) (hR : R.Nonempty) :
    let x := R.min' hR
    let P' := insert x P
    let U' := Finset.univ \ P'
    realRemPMF (m + 1) P R c =
      (Cslib.Probability.PMF.pi (stepCoin m c hc)).bind fun b =>
        if hm : 0 < m then
          have hU'ne : U'.Nonempty := univ_sdiff_insert_nonempty htm hPc hRU hR hm
          (Cslib.Probability.PMF.pi fun _ : Fin N => uniformOfFinset U' hU'ne).bind fun y =>
            realRemPMF m P'
              ((R.erase x) ∪ (Finset.univ.filter fun j : Fin N => c j = 2 ∧ b j = true).image y)
              (stepNextC c b)
        else PMF.pure true := by
  intro x P' U'
  set U := Finset.univ \ P
  have hxU : x ∈ U := hRU (Finset.min'_mem R hR)
  have hUcard : U.card = m + 1 := by finset_card
  have hU'eq : U.erase x = U' := by finset_card
  have hU'card : U'.card = m := by finset_card
  rw [realRemPMF, subsetProfilePMF_eq_bind_splitKer U U' x hxU hUcard hU'eq hU'card c hc,
    PMF.map_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [lt_irrefl, ↓reduceDIte]
    refine (Cslib.Probability.PMF.map_congr_on_support _ _ _ fun S _ => ?_).trans
      (PMF.map_const _ true)
    simp [peelRem, hR]
  · simp only [hm, ↓reduceDIte]
    have hU'ne : U'.Nonempty := Finset.card_pos.mp (hU'card ▸ hm)
    rw [funext fun j => splitKer_factor_uniform U' x hU'card hU'ne (c j) (hc j) (b j),
      Cslib.Probability.PMF.pi_bind, PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    rw [realRem_kerY_eq_map hU'card hb y, PMF.map_comp, realRemPMF]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun S hS => ?_
    obtain ⟨hS1, hS2⟩ := realRem_next_support hS
    exact realRem_support_peelRem_eq hR (fun j => (mem_support_uniformOfFinset_iff _ _).mp
      ((Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j)) hS1 hS2

/-! ### Abstract-Side Factorization and Coupling Induction -/

/-- `releaseStep` is unchanged by inserting an element strictly below all elements of a set of
size `≥ 2`. -/
private theorem releaseStep_insert_lt {K : ℕ} (hK : 1 ≤ K) {a : Fin K} {T : Finset (Fin K)}
    (hT : 2 ≤ T.card) (hlt : ∀ s ∈ T, a < s) :
    releaseStep hK (insert a T) = releaseStep hK T := by
  set t := releaseStep hK T
  have ht1 : 1 ≤ t.val := by
    simp only [t, releaseStep, hT, ↓reduceDIte]
    exact Nat.succ_pos _
  obtain ⟨hpT, hcard⟩ := (releaseStep_eq_iff hK T ht1).mp rfl
  have hat : ¬ t.val ≤ a.val := by
    have : a.val < t.val - 1 := hlt _ hpT
    omega
  exact (releaseStep_eq_iff hK (insert a T) ht1).mpr
    ⟨Finset.mem_insert_of_mem hpT, by rw [Finset.filter_insert, ite_eq_right hat, hcard]⟩

private theorem rippleRunFrom_hist_head {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (P R arr : Finset (Fin K)) (h0 : Fin K → Finset (Fin K)) (htK : t < K)
    {fin : RippleState K}
    (hfin : fin ∈ (rippleRunFrom τ (t + 1) m (rippleUpdate t ⟨P, R, h0⟩ arr)).support) :
    fin.histRipple ⟨t, htK⟩ = R ∪ arr := by
  rw [rippleRunFrom_preserves_hist τ (t + 1) m _ (s₀ := ⟨t, htK⟩) (Nat.lt_succ_self t) hfin,
    rippleUpdate_histRipple_eq]
  simp [htK]

/-- Helper: drop step `t` from the non-emptiness check after `rippleUpdate t` when `R ∪ arr` is
nonempty. -/
private theorem rippleRunFrom_drop_head_check {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (P R arr : Finset (Fin K)) (h0 : Fin K → Finset (Fin K)) (htK : t < K)
    (hR' : (R ∪ arr).Nonempty) :
    (rippleRunFrom τ (t + 1) m (rippleUpdate t ⟨P, R, h0⟩ arr)).map (fun fin =>
        decide (∀ s : Fin K, t ≤ s.val → s.val < t + (m + 1) → (fin.histRipple s).Nonempty)) =
      (rippleRunFrom τ (t + 1) m (rippleUpdate t ⟨P, R, h0⟩ arr)).map (fun fin =>
        decide (∀ s : Fin K, t + 1 ≤ s.val → s.val < t + 1 + m → (fin.histRipple s).Nonempty)) := by
  refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun fin hfin => decide_eq_decide.mpr ?_
  have hcur := rippleRunFrom_hist_head τ t m P R arr h0 htK hfin
  exact ⟨fun h s h1 h2 => h s (by omega) (by omega), fun h s h1 h2 =>
    (eq_or_lt_of_le h1).elim (fun e => (show s = ⟨t, htK⟩ from Fin.ext e.symm) ▸ hcur ▸ hR')
      (fun l => h s l (by omega))⟩

/-- Helper: when `R ∪ arr` is empty at step `t < K`, the non-emptiness check is deterministically
`false`. -/
private theorem rippleRunFrom_empty_head_check {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (P R arr : Finset (Fin K)) (h0 : Fin K → Finset (Fin K)) (htK : t < K)
    (hR' : ¬ (R ∪ arr).Nonempty) :
    (rippleRunFrom τ (t + 1) m (rippleUpdate t ⟨P, R, h0⟩ arr)).map (fun fin =>
        decide (∀ s : Fin K, t ≤ s.val → s.val < t + (m + 1) → (fin.histRipple s).Nonempty)) =
      PMF.pure false := by
  refine (Cslib.Probability.PMF.map_congr_on_support _ _ _ fun fin hfin => ?_).trans
    (PMF.map_const _ false)
  have hcur := rippleRunFrom_hist_head τ t m P R arr h0 htK hfin
  exact decide_eq_false fun hall =>
    hR' (hcur ▸ hall ⟨t, htK⟩ le_rfl (Nat.lt_add_of_pos_right (Nat.succ_pos m)))

/-- Helper: when `K ≤ t`, no step `s : Fin K` satisfies `t ≤ s.val`, so the future ripple check
is vacuously `true`. -/
private theorem rippleRunFrom_map_check_triv {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (st : RippleState K) (hKt : K ≤ t) :
    (rippleRunFrom τ (t + 1) m st).map (fun fin =>
        decide (∀ s : Fin K, t ≤ s.val → s.val < t + (m + 1) → (fin.histRipple s).Nonempty)) =
      PMF.pure true :=
  (Cslib.Probability.PMF.map_congr_on_support _ _ _ fun _ _ =>
    decide_eq_true fun s hs _ => by omega).trans (PMF.map_const _ true)

/-- `rippleRunFrom` checks `histRipple` only on `[t, t + m)` and depends only on `τ` for values
`≥ t` whenever `P.card ≤ t`. -/
private theorem rippleRunFrom_map_check_indep_hist {K N : ℕ} (τ₁ τ₂ : Fin N → Fin K)
    (t m : ℕ) (P R : Finset (Fin K)) (h₁ h₂ : Fin K → Finset (Fin K))
    (hPc : P.card ≤ t) (hτ : ∀ j, t ≤ (τ₁ j).val ∨ t ≤ (τ₂ j).val → τ₁ j = τ₂ j) :
    (rippleRunFrom τ₁ t m ⟨P, R, h₁⟩).map (fun fin =>
        decide (∀ s : Fin K, t ≤ s.val → s.val < t + m → (fin.histRipple s).Nonempty)) =
      (rippleRunFrom τ₂ t m ⟨P, R, h₂⟩).map (fun fin =>
        decide (∀ s : Fin K, t ≤ s.val → s.val < t + m → (fin.histRipple s).Nonempty)) := by
  induction m generalizing t P R h₁ h₂ with
  | zero =>
    simp only [rippleRunFrom, PMF.map, PMF.pure_bind, Function.comp_apply]
    rw [decide_eq_true fun s h1 h2 => by omega, decide_eq_true fun s h1 h2 => by omega]
  | succ m ih =>
    simp only [rippleRunFrom, PMF.map_bind, rippleStepPMF]
    split_ifs with hU
    · simp only [PMF.bind_map]
      congr 1
      funext y
      simp only [Function.comp_apply]
      have hfilt : (Finset.univ.filter fun j : Fin N => (τ₁ j).val = t) =
          (Finset.univ.filter fun j : Fin N => (τ₂ j).val = t) := Finset.ext fun j => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rw [← hτ j (Or.inl h.ge), h], fun h => by rw [hτ j (Or.inr h.ge), h]⟩
      rw [hfilt]
      set arr := (Finset.univ.filter fun j : Fin N => (τ₂ j).val = t).image y
      by_cases htK : t < K
      · by_cases hR' : (R ∪ arr).Nonempty
        · rw [rippleRunFrom_drop_head_check τ₁ t m P R arr h₁ htK hR',
            rippleRunFrom_drop_head_check τ₂ t m P R arr h₂ htK hR']
          simp only [rippleUpdate, htK, hR', ↓reduceDIte]
          exact ih (t + 1) _ _ _ _ ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hPc 1))
            fun j hj => hτ j (hj.imp (by omega) (by omega))
        · rw [rippleRunFrom_empty_head_check τ₁ t m P R arr h₁ htK hR',
            rippleRunFrom_empty_head_check τ₂ t m P R arr h₂ htK hR']
      · rw [rippleRunFrom_map_check_triv τ₁ t m _ (by omega),
          rippleRunFrom_map_check_triv τ₂ t m _ (by omega)]
    · have hemp : (Finset.univ \ P).card = 0 := Finset.card_eq_zero.mpr (by simpa using hU)
      have hK_le : K ≤ t := by finset_card
      simp only [PMF.pure_bind, rippleRunFrom_map_check_triv _ t m _ hK_le]

/-- Helper: `releaseStep hK (insert ⟨t, _⟩ T) = ⟨t + 1, _⟩` when `T` is a singleton above
`t + 1`. -/
private theorem releaseStep_insert_tFin_eq {K : ℕ} (hK : 1 ≤ K) {t : ℕ} (ht1 : t + 1 < K)
    {T : Finset (Fin K)} (hTT' : T ⊆ Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val)
    (hTc : T.card = 1) :
    releaseStep hK (insert (⟨t, by omega⟩ : Fin K) T) = ⟨t + 1, ht1⟩ :=
  (releaseStep_eq_iff hK _ (t := ⟨t + 1, ht1⟩) (Nat.succ_pos t)).mpr
    ⟨Finset.mem_insert_self _ _, by
      have hf : (insert (⟨t, by omega⟩ : Fin K) T).filter (fun s : Fin K => t + 1 ≤ s.val) = T := by
        rw [Finset.filter_insert, ite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self t))]
        exact Finset.filter_true_of_mem fun s hs => (Finset.mem_filter.mp (hTT' hs)).2
      rw [hf, hTc]⟩

/-- On the support of `pi (splitKer Tail' tFin)`, the set of indices with `releaseStep = t + 1`
is deterministically `{j | c j = 2 ∧ b j = true}`. -/
private theorem absRem_rel_eq {K N t m' : ℕ} (hK : 1 ≤ K) (htm : t + (m' + 2) = K)
    {c : Fin N → ℕ} {hc : ∀ j, c j ≤ m' + 2} {b : Fin N → Bool}
    (hb : b ∈ (Cslib.Probability.PMF.pi (stepCoin (m' + 1) c hc)).support)
    (hT'card : (Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val).card = m' + 1)
    {A : Fin N → Finset (Fin K)}
    (hA : A ∈ (Cslib.Probability.PMF.pi fun j =>
      splitKer (Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val) ⟨t, by omega⟩ hT'card
        (c j) (hc j) (b j)).support) :
    (Finset.univ.filter fun j : Fin N => (releaseStep hK (A j)).val = t + 1) =
      Finset.univ.filter fun j : Fin N => c j = 2 ∧ b j = true := by
  set Tail' : Finset (Fin K) := Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val
  have hno {T : Finset (Fin K)} (hT : T ⊆ Tail') : (releaseStep hK T).val ≠ t + 1 := fun heq => by
    have hmem := (Finset.mem_filter.mp (hT ((releaseStep_eq_iff hK T (t := ⟨t + 1, by omega⟩)
      (Nat.succ_pos t)).mp (Fin.ext heq)).1)).2
    dsimp only at hmem
    omega
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hAj := (Cslib.Probability.PMF.mem_support_pi_iff _ A).mp hA j
  by_cases h2 : 2 ≤ c j
  · cases hbj : b j
    · have hle : c j ≤ (Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val).card := by
        have := stepNextC_le hb j
        simp [stepNextC, h2, hbj] at this
        omega
      simp only [splitKer, h2, hbj, hle, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
        mem_support_uniformOfFinset_iff, Finset.mem_powersetCard, and_false, iff_false] at hAj ⊢
      exact hno hAj.1
    · simp only [splitKer, h2, hbj, ↓reduceIte, PMF.mem_support_map_iff,
        mem_support_uniformOfFinset_iff, Finset.mem_powersetCard] at hAj
      obtain ⟨T, ⟨hTT', hTc⟩, hAT⟩ := hAj
      rw [← hAT]
      by_cases hc2 : c j = 2
      · simp only [hc2, and_self, iff_true]
        exact congrArg Fin.val (releaseStep_insert_tFin_eq hK (by omega) hTT' (by omega))
      · simp only [hc2, false_and, iff_false]
        rw [releaseStep_insert_lt hK (by omega) fun s hs => by
          change t < s.val
          have := (Finset.mem_filter.mp (hTT' hs)).2
          omega]
        exact hno hTT'
  · simp only [splitKer, h2, ↓reduceIte, PMF.mem_support_pure_iff] at hAj
    simp [hAj, releaseStep, show c j ≠ 2 by omega]

/-- Factoring `pi (splitKer Tail' tFin)` through the canonical `Tail'` uniform draws of
`stepNextC c b`. -/
private theorem absRem_kerR_factor {K N t m' : ℕ} (htm : t + (m' + 2) = K)
    {c : Fin N → ℕ} {hc : ∀ j, c j ≤ m' + 2} {b : Fin N → Bool}
    (hb : b ∈ (Cslib.Probability.PMF.pi (stepCoin (m' + 1) c hc)).support)
    (hT'card : (Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val).card = m' + 1) :
    let Tail' : Finset (Fin K) := Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val
    let tFin : Fin K := ⟨t, by omega⟩
    (Cslib.Probability.PMF.pi fun j => splitKer Tail' tFin hT'card (c j) (hc j) (b j)) =
      (subsetProfilePMF Tail' (stepNextC c b)).bind fun A' =>
          Cslib.Probability.PMF.pi fun j =>
            if c j = 2 ∧ b j = true then
              (uniformOfFinset (Tail'.powersetCard 1)
                (Finset.powersetCard_nonempty.mpr (by
                  rw [hT'card]
                  omega))).map (insert tFin)
            else PMF.pure (if 2 ≤ c j ∧ b j = true ∧ c j ≠ 2
              then insert tFin (A' j) else A' j) := by
  intro Tail' tFin
  rw [subsetProfilePMF, ← Cslib.Probability.PMF.pi_bind (kernel := fun j A'j =>
    if c j = 2 ∧ b j = true then
      (uniformOfFinset (Tail'.powersetCard 1)
        (Finset.powersetCard_nonempty.mpr (by
          rw [hT'card]
          omega))).map (insert tFin)
    else PMF.pure (if 2 ≤ c j ∧ b j = true ∧ c j ≠ 2 then insert tFin A'j else A'j))]
  congr 1
  funext j
  have hncle : stepNextC c b j ≤ Tail'.card := hT'card ▸ stepNextC_le hb j
  by_cases hrel : c j = 2 ∧ b j = true
  · simp [splitKer, stepNextC, hrel]
  · by_cases h2 : 2 ≤ c j
    · cases hbj : b j
      · have hnc : stepNextC c b j = c j := by simp [stepNextC, h2, hbj]
        simp [splitKer, h2, hnc, hnc ▸ hncle]
      · have hne2 : c j ≠ 2 := fun h => hrel ⟨h, hbj⟩
        have hnc : stepNextC c b j = c j - 1 := by simp [stepNextC, h2, hbj, hne2]
        simp [splitKer, h2, hne2, hnc, show 2 ≤ c j - 1 by omega, hnc ▸ hncle, PMF.map,
          Function.comp_def]
    · simp [splitKer, h2, hrel, stepNextC]

/-- Post-arrival continuation of `abstractRemPMF_step` for `m = m' + 1`: after revealing the coin
vector `b` and the targets `y`, the abstract process continues as `abstractRemPMF` from step
`t + 1` with the updated ripple. -/
private theorem absRem_step_post {K N t m' : ℕ} (hK : 1 ≤ K) {P R : Finset (Fin K)}
    {c : Fin N → ℕ} {hc : ∀ j, c j ≤ m' + 2} (htm : t + (m' + 2) = K) (hR : R.Nonempty)
    (hP'c : (insert (R.min' hR) P).card ≤ t + 1)
    {b : Fin N → Bool} (hb : b ∈ (Cslib.Probability.PMF.pi (stepCoin (m' + 1) c hc)).support)
    (hT'card : (Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val).card = m' + 1)
    (y : Fin N → Fin K) :
    let x := R.min' hR
    let P' := insert x P
    let R₁ := (R.erase x) ∪ (Finset.univ.filter fun j : Fin N => c j = 2 ∧ b j = true).image y
    (Cslib.Probability.PMF.pi fun j =>
        splitKer (Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val) ⟨t, by omega⟩ hT'card (c j)
          (hc j) (b j)).bind (fun A =>
        (rippleRunFrom (fun j => releaseStep hK (A j)) (t + 2) m'
          (rippleUpdate (t + 1) ⟨P', R.erase x, fun _ => ∅⟩
            ((Finset.univ.filter fun j : Fin N =>
              (releaseStep hK (A j)).val = t + 1).image y))).map
          fun fin => decide (∀ s : Fin K, t + 1 ≤ s.val → s.val < t + 1 + (m' + 1) →
            (fin.histRipple s).Nonempty)) =
      abstractRemPMF hK (t + 1) (m' + 1) P' R₁ (stepNextC c b) := by
  intro x P' R₁
  set Tail' : Finset (Fin K) := Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val
  by_cases hR₁ : R₁.Nonempty
  swap
  · rw [abstractRemPMF]
    simp only [hR₁, ↓reduceDIte, PMF.bind_const]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun A hA => ?_).trans
      (PMF.bind_const _ _)
    rw [absRem_rel_eq hK htm hb hT'card hA]
    exact rippleRunFrom_empty_head_check _ (t + 1) m' P' (R.erase x) _ _ (by omega) hR₁
  have hfac := absRem_kerR_factor htm hb hT'card
  rw [hfac, PMF.bind_bind, abstractRemPMF]
  simp only [hR₁, ↓reduceDIte]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun A' hA' =>
    (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun A hA => ?_).trans (PMF.bind_const _ _)
  have hAfull : A ∈ (Cslib.Probability.PMF.pi fun j =>
      splitKer Tail' ⟨t, by omega⟩ hT'card (c j) (hc j) (b j)).support :=
    (hfac ▸ (PMF.mem_support_bind_iff _ _ _).mpr ⟨A', hA', hA⟩)
  rw [absRem_rel_eq hK htm hb hT'card hAfull,
    rippleRunFrom_drop_head_check _ (t + 1) m' P' (R.erase x) _ _ (by omega) hR₁]
  simp only [rippleUpdate, show t + 1 < K by omega, hR₁, ↓reduceDIte, R₁]
  refine rippleRunFrom_map_check_indep_hist _ _ (t + 2) m' _ _ _ _
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hP'c 1)) fun j hj => ?_
  have hAj := (Cslib.Probability.PMF.mem_support_pi_iff _ A).mp hA j
  obtain ⟨hA'sub, hA'j⟩ := mem_support_subsetProfilePMF hA' j
  by_cases hrel : c j = 2 ∧ b j = true
  · simp only [hrel, and_self, ↓reduceIte, PMF.mem_support_map_iff,
      mem_support_uniformOfFinset_iff, Finset.mem_powersetCard] at hAj
    obtain ⟨T, ⟨hTT', hTc⟩, hAT⟩ := hAj
    have hA'0 : A' j = ∅ := by simpa [stepNextC, hrel] using hA'j
    rw [← hAT, releaseStep_insert_tFin_eq hK (by omega) hTT' hTc, hA'0] at hj
    simp only [releaseStep, Finset.card_empty, show ¬ (2 ≤ 0) by omega, ↓reduceDIte] at hj
    omega
  · simp only [hrel, ↓reduceIte, PMF.mem_support_pure_iff] at hAj
    rw [hAj]
    split_ifs with hw
    · have hnc : stepNextC c b j = c j - 1 := by simp [stepNextC, hw.1, hw.2.1, hw.2.2]
      rw [ite_eq_left ⟨by omega, hT'card ▸ stepNextC_le hb j⟩] at hA'j
      exact releaseStep_insert_lt hK (by omega) fun s hs => by
        change t < s.val
        have := (Finset.mem_filter.mp (hA'sub hs)).2
        omega
    · rfl

/-- One-step factorization of `abstractRemPMF hK t (m + 1)` via `uniformPowersetCard_split`. -/
private theorem abstractRemPMF_step {K N : ℕ} (hK : 1 ≤ K) {t m : ℕ} {P R : Finset (Fin K)}
    {c : Fin N → ℕ} (htm : t + (m + 1) = K) (hPc : P.card = t) (hRU : R ⊆ Finset.univ \ P)
    (hc : ∀ j, c j ≤ m + 1) (hR : R.Nonempty) :
    let x := R.min' hR
    let P' := insert x P
    let U' := Finset.univ \ P'
    abstractRemPMF hK t (m + 1) P R c =
      (Cslib.Probability.PMF.pi (stepCoin m c hc)).bind fun b =>
        if hm : 0 < m then
          have hU'ne : U'.Nonempty := univ_sdiff_insert_nonempty htm hPc hRU hR hm
          (Cslib.Probability.PMF.pi fun _ : Fin N => uniformOfFinset U' hU'ne).bind fun y =>
            abstractRemPMF hK (t + 1) m P'
              ((R.erase x) ∪ (Finset.univ.filter fun j : Fin N => c j = 2 ∧ b j = true).image y)
              (stepNextC c b)
        else PMF.pure true := by
  intro x P' U'
  set Tail : Finset (Fin K) := Finset.univ.filter fun s : Fin K => t ≤ s.val
  set tFin : Fin K := ⟨t, by omega⟩
  have htTail : tFin ∈ Tail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hTcard : Tail.card = m + 1 := by
    have hTc : Tail.card = K - t := Cslib.ForMathlib.Fin.card_filter_le_val t
    omega
  set Tail' : Finset (Fin K) := Finset.univ.filter fun s : Fin K => t + 1 ≤ s.val
  have hT'eq : Tail.erase tFin = Tail' := Finset.ext fun s => by
    simp only [Tail, Tail', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Fin.ext_iff, tFin]
    omega
  have hT'card : Tail'.card = m := by finset_card
  rw [abstractRemPMF,
    subsetProfilePMF_eq_bind_splitKer Tail Tail' tFin htTail hTcard hT'eq hT'card c hc,
    PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hR, rippleRunFrom]
  · simp only [hm, ↓reduceDIte]
    have hP'c : P'.card ≤ t + 1 := by finset_card
    have hU'ne' : (Finset.univ \ insert (R.min' hR) P).Nonempty :=
      univ_sdiff_insert_nonempty htm hPc hRU hR hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [hR, ↓reduceDIte, rippleRunFrom, PMF.map_bind, rippleStepPMF, hU'ne', PMF.bind_map]
    rw [PMF.bind_comm]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y _ =>
      absRem_step_post hK htm hR hP'c hb hT'card y

/-- **Core Inductive Coupling Theorem**: for every `t + m = K`, `P.card = t`, `R ⊆ univ \ P`, and
remaining degree profile `c`, `realRemPMF m P R c = abstractRemPMF hK t m P R c`. -/
private theorem realRemPMF_eq_abstractRemPMF {K N : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    ∀ t (P R : Finset (Fin K)) (c : Fin N → ℕ),
      t + m = K → P.card = t → R ⊆ Finset.univ \ P → (∀ j, c j ≤ m) →
      realRemPMF m P R c = abstractRemPMF hK t m P R c := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _
    simp only [realRemPMF, abstractRemPMF, peelRem, PMF.bind_const]
    exact PMF.map_const _ true
  | succ m ih =>
    intro t P R c htm hPc hRU hc
    by_cases hR : R.Nonempty
    · rw [realRemPMF_step htm hPc hRU hc hR, abstractRemPMF_step hK htm hPc hRU hc hR]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => ?_
      split_ifs with hm
      · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
        have hxU := hRU (Finset.min'_mem R hR)
        refine ih (t + 1) (insert (R.min' hR) P) _ (stepNextC c b) (by omega) (by finset_card)
          (Finset.union_subset (erase_subset_sdiff_insert hRU) fun z hz => ?_) (stepNextC_le hb)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        exact (mem_support_uniformOfFinset_iff _ _).mp
          ((Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j)
      · rfl
    · simp only [realRemPMF, abstractRemPMF, peelRem, hR, ↓reduceDIte, PMF.bind_const]
      exact PMF.map_const _ false

/-! ### Exact Deferred-Decision Coupling Theorem -/

/-- Support-point equality for `ltGraphPMF_map_complete_eq_realRem`. -/
private theorem ltGraph_init_support_eq {K N : ℕ} (d : Fin N → Finset.Icc 1 K)
    (y : Fin N → Fin K) {S : Fin N → Finset (Fin K)}
    (hS : S ∈ (subsetProfilePMF (Finset.univ \ ∅) (initProfile d)).support) :
    decide (ltPeelGraphAt (fun j => if (d j).val = 1 then {y j} else S j) K = Finset.univ) =
      peelRem K ∅ ((Finset.univ.filter fun j : Fin N => (d j).val = 1).image y) S := by
  rw [← peelRem_eq_ltPeelComplete]
  have hS_card (j : Fin N) (hne1 : (d j).val ≠ 1) : 2 ≤ (S j).card := by
    obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp (d j).property
    have hSj := (mem_support_subsetProfilePMF hS j).2
    simp only [initProfile, show 2 ≤ (d j).val by omega, ↓reduceIte, Finset.sdiff_empty,
      Finset.card_univ, Fintype.card_fin, hdK, and_self] at hSj
    omega
  have hR0 : ltGraphRipple (fun j => if (d j).val = 1 then {y j} else S j) ∅ =
      (Finset.univ.filter fun j : Fin N => (d j).val = 1).image y := Finset.ext fun z => by
    simp only [ltGraphRipple, Finset.sdiff_empty, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, h1, hz⟩ => ⟨j, by simp [h1, hz]⟩⟩
    by_cases h1 : (d j).val = 1
    · exact ⟨j, h1, by simpa [h1] using hj⟩
    · have := hS_card j h1
      have := congrArg Finset.card (by simpa [h1] using hj : S j = {z})
      simp only [Finset.card_singleton] at this
      omega
  have htrunc : (fun j =>
      if 2 ≤ (if (d j).val = 1 then ({y j} : Finset (Fin K)) else S j).card
      then (if (d j).val = 1 then {y j} else S j) else ∅) = S := funext fun j => by
    by_cases h1 : (d j).val = 1
    · have hSj : S j = ∅ := by simpa [initProfile, h1] using (mem_support_subsetProfilePMF hS j).2
      simp [h1, hSj]
    · simp [h1, hS_card j h1]
  rw [hR0, htrunc]

/-- Factoring the initial degree-1 draws out of `ltGraphPMF N μ` to match `realRemPMF K`. -/
private theorem ltGraphPMF_map_complete_eq_realRem {K N : ℕ} (hK : 1 ≤ K)
    (μ : PMF (Finset.Icc 1 K)) :
    let hU0 : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
    (ltGraphPMF N μ).map (fun G => decide (ltPeelGraphAt G K = Finset.univ)) =
      (Cslib.Probability.PMF.pi fun _ : Fin N => μ).bind fun d =>
        (Cslib.Probability.PMF.pi fun _ : Fin N => uniformOfFinset Finset.univ hU0).bind fun y =>
          realRemPMF K ∅ ((Finset.univ.filter fun j : Fin N => (d j).val = 1).image y)
            (initProfile d) := by
  intro hU0
  have hne (d : Finset.Icc 1 K) :
      ((Finset.univ : Finset (Fin K)).powersetCard d.val).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using (Finset.mem_Icc.mp d.property).2)
  rw [ltGraphPMF, ltSymbolPMF, Cslib.Probability.PMF.pi_bind, PMF.map_bind]
  congr 1
  funext d
  let ker1 (j : Fin N) (yj : Fin K) : PMF (Finset (Fin K)) :=
    if (d j).val = 1 then PMF.pure {yj}
    else uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard (d j).val) (hne (d j))
  have hfac (j : Fin N) : uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard (d j).val)
      (hne (d j)) = (uniformOfFinset Finset.univ hU0).bind (ker1 j) := by
    by_cases h1 : (d j).val = 1
    · simp only [ker1, h1, ↓reduceIte]
      rw [uniformPowersetCard_one_eq_map_singleton Finset.univ hU0, PMF.map]
      rfl
    · simp only [ker1, h1, ↓reduceIte, PMF.bind_const]
  simp_rw [hfac]
  rw [Cslib.Probability.PMF.pi_bind, PMF.map_bind]
  congr 1
  funext y
  have hmap_ker : (Cslib.Probability.PMF.pi fun j => ker1 j (y j)) =
      (subsetProfilePMF (Finset.univ \ ∅) (initProfile d)).map
        (fun S j => if (d j).val = 1 then {y j} else S j) := by
    rw [subsetProfilePMF,
      ← Cslib.Probability.PMF.pi_map (f := fun j Sj => if (d j).val = 1 then {y j} else Sj)]
    congr 1
    funext j
    obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp (d j).property
    by_cases h1 : (d j).val = 1
    · simp [ker1, initProfile, h1, PMF.map]
    · simp only [ker1, initProfile, h1, show 2 ≤ (d j).val by omega, Finset.sdiff_empty,
        ↓reduceIte, Finset.card_univ, Fintype.card_fin, hdK, and_self, ↓reduceDIte]
      exact (PMF.map_id _).symm
  rw [hmap_ker, PMF.map_comp, realRemPMF]
  exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun S hS => ltGraph_init_support_eq d y hS

/-- Step-0 release-time alignment when degree-1 symbols are factored out from `A`. -/
private theorem absInit_rel_props {K' N : ℕ} (hK : 1 ≤ K' + 1) (d : Fin N → Finset.Icc 1 (K' + 1))
    {A' A : Fin N → Finset (Fin (K' + 1))}
    (hA' : A' ∈ (subsetProfilePMF (Finset.univ.filter fun s : Fin (K' + 1) => 0 ≤ s.val)
      (initProfile d)).support)
    (hA : A ∈ (Cslib.Probability.PMF.pi fun j =>
      if (d j).val = 1 then
        uniformOfFinset ((Finset.univ : Finset (Fin (K' + 1))).powersetCard 1)
          (Finset.powersetCard_nonempty.mpr (by simp))
      else PMF.pure (A' j)).support) :
    (Finset.univ.filter fun j : Fin N => (releaseStep hK (A j)).val = 0) =
      (Finset.univ.filter fun j : Fin N => (d j).val = 1) ∧
    ∀ j, 1 ≤ (releaseStep hK (A j)).val ∨ 1 ≤ (releaseStep hK (A' j)).val →
      releaseStep hK (A j) = releaseStep hK (A' j) := by
  have hTail0 : (Finset.univ.filter fun s : Fin (K' + 1) => 0 ≤ s.val) = Finset.univ := by simp
  have hpt (j : Fin N) : ((releaseStep hK (A j)).val = 0 ↔ (d j).val = 1) ∧
      (1 ≤ (releaseStep hK (A j)).val ∨ 1 ≤ (releaseStep hK (A' j)).val →
        releaseStep hK (A j) = releaseStep hK (A' j)) := by
    have hAj := (Cslib.Probability.PMF.mem_support_pi_iff _ A).mp hA j
    have hA'j := (mem_support_subsetProfilePMF hA' j).2
    by_cases h1 : (d j).val = 1
    · simp only [h1, ↓reduceIte, mem_support_uniformOfFinset_iff, Finset.mem_powersetCard] at hAj
      simp only [initProfile, h1, show ¬ (2 ≤ 1) by omega, ↓reduceIte, show ¬ (2 ≤ 0) by omega,
        false_and] at hA'j
      exact ⟨by simp [releaseStep, show ¬ (2 ≤ (A j).card) by omega, h1],
        fun hj => by simp [releaseStep, show ¬ (2 ≤ (A j).card) by omega, hA'j] at hj⟩
    · obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp (d j).property
      simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff] at hAj
      simp only [initProfile, show 2 ≤ (d j).val by omega, ↓reduceIte, hTail0, Finset.card_univ,
        Fintype.card_fin, hdK, and_self] at hA'j
      exact ⟨by simp [hAj, releaseStep, show 2 ≤ (A' j).card by omega, h1], fun _ => by rw [hAj]⟩
  exact ⟨Finset.ext fun j => by simpa using (hpt j).1, fun j => (hpt j).2⟩

/-- Factoring degree-1 uniform draws out of the full product over `d`. -/
private theorem absInit_factor_A {K' N : ℕ} (d : Fin N → Finset.Icc 1 (K' + 1)) :
    (Cslib.Probability.PMF.pi fun j : Fin N =>
      uniformOfFinset ((Finset.univ : Finset (Fin (K' + 1))).powersetCard (d j).val)
        (Finset.powersetCard_nonempty.mpr (by
          simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp (d j).property).2))) =
      (subsetProfilePMF (Finset.univ.filter fun s : Fin (K' + 1) => 0 ≤ s.val)
        (initProfile d)).bind fun A' =>
          Cslib.Probability.PMF.pi fun j =>
            if (d j).val = 1 then
              uniformOfFinset ((Finset.univ : Finset (Fin (K' + 1))).powersetCard 1)
                (Finset.powersetCard_nonempty.mpr (by simp))
            else PMF.pure (A' j) := by
  rw [subsetProfilePMF, ← Cslib.Probability.PMF.pi_bind (kernel := fun j A'j =>
    if (d j).val = 1 then
      uniformOfFinset ((Finset.univ : Finset (Fin (K' + 1))).powersetCard 1)
        (Finset.powersetCard_nonempty.mpr (by simp))
    else PMF.pure A'j)]
  congr 1
  funext j
  obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp (d j).property
  by_cases h1 : (d j).val = 1
  · simp [initProfile, h1, show ¬ (2 ≤ 1) by omega]
  · simp [initProfile, h1, show 2 ≤ (d j).val by omega, hdK]

/-- Factoring the initial degree-1 draws out of `abstractRipplePMF N hK μ` to match
`abstractRemPMF hK 0 K`. -/
private theorem abstractRipplePMF_map_nonempty_eq_absRem {K N : ℕ} (hK : 1 ≤ K)
    (μ : PMF (Finset.Icc 1 K)) :
    let hU0 : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
    (abstractRipplePMF N hK μ).map (fun fin => decide (∀ s : Fin K, (fin.histRipple s).Nonempty)) =
      (Cslib.Probability.PMF.pi fun _ : Fin N => μ).bind fun d =>
        (Cslib.Probability.PMF.pi fun _ : Fin N => uniformOfFinset Finset.univ hU0).bind fun y =>
          abstractRemPMF hK 0 K ∅ ((Finset.univ.filter fun j : Fin N => (d j).val = 1).image y)
            (initProfile d) := by
  intro hU0
  rw [abstractRipplePMF, releaseTimePMF, Cslib.Probability.PMF.pi_map, PMF.bind_map, ltSymbolPMF,
    Cslib.Probability.PMF.pi_bind, PMF.bind_bind, PMF.map_bind]
  congr 1
  funext d
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [PMF.map_bind]
  simp only [Function.comp_apply, rippleRunFrom, PMF.map_bind, rippleStepPMF, rippleInit,
    Finset.sdiff_empty, hU0, ↓reduceDIte, PMF.bind_map]
  pmf_hoist (Cslib.Probability.PMF.pi fun _ : Fin N => uniformOfFinset Finset.univ hU0)
  congr 1
  funext y
  set R₀ := (Finset.univ.filter fun j : Fin N => (d j).val = 1).image y
  rw [absInit_factor_A d, PMF.bind_bind, abstractRemPMF]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun A' hA' =>
    (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun A hA => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hrel0, hrel_ge1⟩ := absInit_rel_props hK d hA' hA
  rw [hrel0]
  have hall_eq (fin : RippleState (K' + 1)) :
      decide (∀ s : Fin (K' + 1), (fin.histRipple s).Nonempty) =
      decide (∀ s : Fin (K' + 1), 0 ≤ s.val → s.val < 0 + (K' + 1) →
        (fin.histRipple s).Nonempty) :=
    decide_eq_decide.mpr ⟨fun h s _ _ => h s, fun h s => h s (Nat.zero_le _) (by omega)⟩
  simp_rw [hall_eq]
  by_cases hR : R₀.Nonempty
  · simp only [hR, ↓reduceDIte]
    rw [rippleRunFrom_drop_head_check _ 0 K' ∅ ∅ R₀ _ hK (by simpa using hR)]
    simp only [rippleUpdate, Finset.empty_union, hR, ↓reduceDIte, R₀]
    exact rippleRunFrom_map_check_indep_hist _ _ 1 K' _ _ _ _ (by simp) hrel_ge1
  · simp only [hR, ↓reduceDIte]
    exact rippleRunFrom_empty_head_check _ 0 K' ∅ ∅ R₀ _ hK (by simpa using hR)

/-- **Exact Deferred-Decision Coupling Theorem**:
the peeling failure probability of `ltPeel` on `ltGraphPMF N μ` equals the ripple-emptiness
probability of the abstract dart-throwing ripple process `abstractRipplePMF N hK μ`. -/
theorem ltGraphPMF_peelFail_eq_abstractRippleFail {K N : ℕ} (hK : 1 ≤ K)
    (μ : PMF (Finset.Icc 1 K)) :
    (ltGraphPMF N μ).toOuterMeasure {G | ¬ ltPeelComplete G} =
      (abstractRipplePMF N hK μ).toOuterMeasure
        {fin | ∃ s : Fin K, ¬ (fin.histRipple s).Nonempty} := by
  have hbool : (ltGraphPMF N μ).map (fun G => decide (ltPeelGraphAt G K = Finset.univ)) =
      (abstractRipplePMF N hK μ).map
        (fun fin => decide (∀ s : Fin K, (fin.histRipple s).Nonempty)) := by
    rw [ltGraphPMF_map_complete_eq_realRem hK μ, abstractRipplePMF_map_nonempty_eq_absRem hK μ]
    congr 1
    funext d
    congr 1
    funext y
    exact realRemPMF_eq_abstractRemPMF hK K 0 ∅ _ _ (zero_add K) Finset.card_empty (by simp)
      fun j => if h : 2 ≤ (d j).val then
        by simp [initProfile, h, (Finset.mem_Icc.mp (d j).property).2]
      else by simp [initProfile, h]
  rw [show {G | ¬ ltPeelComplete G} = {G | ¬ (ltPeelGraphAt G K = Finset.univ)} from rfl,
    ← Cslib.Probability.PMF.map_decide_apply_false, congrArg (· false) hbool,
    Cslib.Probability.PMF.map_decide_apply_false]
  simp only [not_forall]

end Cslib.Code.LTCodes
