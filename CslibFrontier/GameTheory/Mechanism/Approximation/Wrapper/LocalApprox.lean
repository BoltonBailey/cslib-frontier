/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Internal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Local-to-Global Approximation Reductions for Iterative Wrapper Mechanisms

Global welfare-approximation reductions from [Lavi2007] §12.5 (pp. 323–327): feasibility of proper
wrapper allocations (`WrapperProc.isFeasibleAlloc_of_isProperOn`), Lemma 12.38
(`WrapperProc.termRound_le_of_isProperOn`), Claim 12.44 (`WrapperProc.optWelfare_rBar_le`),
Claim 12.50 (`WrapperProc.optWelfare_shrunkLosers_le`), and Lemma 12.49
(`WrapperProc.optWelfare_le_of_firstTimeShrink`).

## References

* [R. Lavi, *Computationally Efficient Approximation Mechanisms*, Chapter 12, §12.5,
  pp. 321–327][Lavi2007]
-/

public section

namespace Cslib.GameTheory.Mechanism.Wrapper

open Finset Internal

variable {N M Strat : Type*}

section PrivateHelpers

variable [Fintype N]

private theorem optWelfareOn_le_mul [Fintype M] {X Y : Finset N} {val₁ val₂ : N → ℝ}
    {des₁ des₂ : N → Set (Finset M)} {α : ℝ} (hα : 0 ≤ α) (hXY : X ⊆ Y)
    (hval : ∀ i ∈ X, val₁ i ≤ α * val₂ i) (hnonneg : ∀ i ∈ Y, 0 ≤ val₂ i)
    (hdes : ∀ i ∈ X, des₁ i ⊆ des₂ i) :
    optWelfareOn X val₁ des₁ ≤ α * optWelfareOn Y val₂ des₂ :=
  optWelfareOn_le fun alloc hfeas => by
    classical
    have hsum : welfareOn X val₁ des₁ alloc ≤ α * welfareOn Y val₂ des₂ alloc := by
      rw [welfareOn, welfareOn, Finset.mul_sum]
      refine (Finset.sum_le_sum fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hXY fun i hi _ => by
          split_ifs
          exacts [mul_nonneg hα (hnonneg i hi), (mul_zero α).ge])
      rw [mul_ite, mul_zero]
      split_ifs with h1 h2
      exacts [hval i hi, (h2 (hdes i hi h1)).elim, mul_nonneg hα (hnonneg i (hXY hi)), le_rfl]
    exact hsum.trans (mul_le_mul_of_nonneg_left (welfareOn_le_optWelfareOn Y val₂ des₂ hfeas) hα)

private theorem optWelfareOn_mono [Fintype M] {X Y : Finset N} {val : N → ℝ}
    {des₁ des₂ : N → Set (Finset M)} (hXY : X ⊆ Y) (hnonneg : ∀ i ∈ Y, 0 ≤ val i)
    (hdes : ∀ i ∈ X, des₁ i ⊆ des₂ i) : optWelfareOn X val des₁ ≤ optWelfareOn Y val des₂ := by
  simpa only [one_mul] using optWelfareOn_le_mul zero_le_one hXY (fun _ _ => (one_mul _).symm.le)
    hnonneg hdes

private theorem optWelfareOn_biUnion_le {ι : Type*} [DecidableEq N] [Fintype M] (I : Finset ι)
    (f : ι → Finset N) {val : N → ℝ} {des : N → Set (Finset M)}
    (hval : ∀ t ∈ I, ∀ i ∈ f t, 0 ≤ val i) :
    optWelfareOn (I.biUnion f) val des ≤ ∑ t ∈ I, optWelfareOn (f t) val des :=
  optWelfareOn_le fun alloc hfeas => by
    classical
    refine (Finset.sum_biUnion_le_of_nonneg I f fun i hi => ?_).trans
      (Finset.sum_le_sum fun t _ => welfareOn_le_optWelfareOn (f t) val des hfeas)
    obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 hi
    split_ifs
    exacts [hval t ht i hit, le_rfl]

variable [DecidableEq N] {P : WrapperProc N M Strat} {σ : N → Strat}

private theorem not_terminatedAt_of_lt_termRound {j : ℕ} (h : j < termRound P σ) :
    ¬ TerminatedAt P σ j := fun ht => not_le_of_gt h (termRound_le_of_terminatedAt ht)

private theorem retireRound_eq_of_mem_retiredAt {j : ℕ} {i : N} (hi : i ∈ retiredAt P σ j) :
    retireRound P σ i = j := by
  classical
  obtain ⟨hi1, hi0⟩ := Finset.mem_sdiff.1 hi
  have hex : ∃ k, i ∈ (wrapperState P σ (k + 1)).losers := ⟨j, hi1⟩
  simp only [retireRound, hex, ↓reduceDIte]
  exact le_antisymm (Nat.find_min' hex hi1) (le_of_not_gt fun hlt =>
    hi0 (losers_mono P σ (Nat.succ_le_of_lt hlt) (Nat.find_spec hex)))

private theorem biUnion_retiredAt_eq_losers (J : ℕ) :
    (Finset.range J).biUnion (retiredAt P σ) = (wrapperState P σ J).losers := by
  induction J with
  | zero => simp only [Finset.range_zero, Finset.biUnion_empty, wrapperState, wrapperRunHist,
      initState]
  | succ J ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, retiredAt,
      Finset.sdiff_union_of_subset (losers_subset_succ P σ J)]

private theorem mem_retiredAt_retireRound {J : ℕ} {i : N}
    (hi : i ∈ (wrapperState P σ J).losers) :
    retireRound P σ i < J ∧ i ∈ retiredAt P σ (retireRound P σ i) := by
  obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.1 (biUnion_retiredAt_eq_losers (P := P) (σ := σ) J ▸ hi)
  rw [retireRound_eq_of_mem_retiredAt hij]
  exact ⟨Finset.mem_range.1 hj, hij⟩

private theorem sum_winners_val_succ_eq {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) :
    ∑ i ∈ (wrapperState P σ (j + 1)).winners, ((wrapperState P σ j).val i : ℝ) =
      ∑ i ∈ (wrapperState P σ (j + 1)).winners, ((wrapperState P σ (j + 1)).val i : ℝ) :=
  Finset.sum_congr rfl fun _ hi => by
    rw [wrapperState_succ_val_of_mem hnotT
      (Finset.mem_union_left _ (wrapperState_succ_winners hnotT ▸ hi))]

private theorem sum_winners_val_mono (himp : P.HasImprovementOn σ) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ (wrapperState P σ j).winners, ((wrapperState P σ j).val i : ℝ) ≤
      ∑ i ∈ (wrapperState P σ k).winners, ((wrapperState P σ k).val i : ℝ) :=
  monotone_nat_of_le_succ
    (f := fun m => ∑ i ∈ (wrapperState P σ m).winners, ((wrapperState P σ m).val i : ℝ))
    (fun m => by
      by_cases ht : TerminatedAt P σ m
      · rw [wrapperState_succ_of_terminatedAt ht]
      · rw [← sum_winners_val_succ_eq ht, wrapperState_succ_winners ht]
        exact_mod_cast himp m ht) hjk

private theorem socialWelfare_nonneg (players : N → SingleValuePlayer M) :
    0 ≤ P.socialWelfare σ players :=
  Finset.sum_nonneg fun i _ => (players i).eval_nonneg _

private theorem val_zero_or_pow_two (j : ℕ) (i : N) :
    (wrapperState P σ j).val i = 0 ∨ ∃ k, (wrapperState P σ j).val i = 2 ^ k :=
  wrapperState_ind (Q := fun st => st.val i = 0 ∨ ∃ k, st.val i = 2 ^ k) (Or.inr ⟨0, rfl⟩)
    (fun m ht ih => by
      rw [wrapperState_succ_val ht i]
      split_ifs
      · exact ih
      · exact ih.elim (fun _ => Or.inl (by omega)) fun ⟨k, hk⟩ =>
          Or.inr ⟨k + 1, by rw [hk, pow_succ, mul_comm]⟩
      · exact Or.inl rfl) j

end PrivateHelpers

section GenericReductions

variable [Fintype N] [DecidableEq N]

/-- Any proper wrapper procedure yields a feasible final allocation. -/
theorem WrapperProc.isFeasibleAlloc_of_isProperOn {P : WrapperProc N M Strat} {σ : N → Strat}
    (hproper : P.IsProperOn σ) : IsFeasibleAlloc (P.alloc σ) := by
  classical
  intro i₁ i₂ hne
  simp only [WrapperProc.alloc]
  split_ifs with hT h1 h2
  · exact winners_pairwiseDisjoint_of_isProperOn hproper (termRound P σ) h1 h2 hne
  all_goals simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right]

/-- **Lemma 12.38** ([Lavi2007], §12.5, p. 323): if `P` is proper along `σ` and every player's bid
never exceeds `v_max`, then the iterative wrapper terminates in at most
`2 * Nat.log 2 ⌊v_max⌋₊ + 1` iterations. -/
theorem WrapperProc.termRound_le_of_isProperOn {P : WrapperProc N M Strat} {σ : N → Strat}
    {v_max : ℝ} (hproper : P.IsProperOn σ)
    (hbound : ∀ j i, ((wrapperState P σ j).val i : ℝ) ≤ v_max) :
    Terminates P σ ∧ termRound P σ ≤ 2 * Nat.log 2 ⌊v_max⌋₊ + 1 := by
  set B := Nat.log 2 ⌊v_max⌋₊
  have hval_le_pow (j : ℕ) (i : N) : (wrapperState P σ j).val i ≤ 2 ^ B := by
    have hlt : (wrapperState P σ j).val i < 2 ^ (B + 1) := by
      have h1 : ⌊v_max⌋₊ < 2 ^ (B + 1) := Nat.lt_pow_succ_log_self (by decide) _
      exact_mod_cast (show ((wrapperState P σ j).val i : ℝ) < ((2 ^ (B + 1) : ℕ) : ℝ) by
        cast_linarith [hbound j i, h1, Nat.lt_floor_add_one v_max])
    rcases val_zero_or_pow_two (P := P) (σ := σ) j i with h0 | ⟨k, hk⟩
    · exact h0 ▸ Nat.zero_le _
    · exact hk ▸ Nat.pow_le_pow_right (by decide)
        (Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (hk ▸ hlt)))
  have hterm : TerminatedAt P σ (2 * B + 1) := by
    by_contra hnotT
    have hnotT_le {t : ℕ} (ht : t ≤ 2 * B) : ¬ TerminatedAt P σ t := fun h =>
      hnotT (terminatedAt_mono h (ht.trans (Nat.le_succ _)))
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : N, i₁ ∉ (wrapperState P σ (2 * B + 1)).winners ∪
        (wrapperState P σ (2 * B + 1)).losers := by
      simpa only [TerminatedAt, Finset.eq_univ_iff_forall, not_forall] using hnotT
    obtain ⟨hi₁W, hi₁L⟩ := Finset.notMem_union.1 hi₁
    have hnot2B := hnotT_le le_rfl
    have hi₁_not_mem : i₁ ∉ (wrapperProcRes P σ (2 * B)).1 ∪ (wrapperState P σ (2 * B)).losers :=
      Finset.notMem_union.2 ⟨wrapperState_succ_winners hnot2B ▸ hi₁W,
        fun h => hi₁L (losers_subset_succ P σ (2 * B) h)⟩
    obtain ⟨_, _, hpar2B, _⟩ := hproper (2 * B) hnot2B
    obtain ⟨i₂, hi₂W, hnotDisj⟩ := hpar2B i₁ hi₁_not_mem
    have hne12 : i₁ ≠ i₂ := fun h => hi₁_not_mem (Finset.mem_union_left _ (h ▸ hi₂W))
    have hi₂L : i₂ ∉ (wrapperState P σ (2 * B + 1)).losers :=
      Finset.disjoint_left.1 (disjoint_winners_losers_of_isProperOn hproper _)
        (wrapperState_succ_winners hnot2B ▸ hi₂W)
    have hnotDisj' : ¬ Disjoint ((wrapperState P σ (2 * B + 1)).bundle i₁)
        ((wrapperState P σ (2 * B + 1)).bundle i₂) := wrapperState_succ_bundle hnot2B ▸ hnotDisj
    have hprod : ∀ t ≤ 2 * B + 1,
        2 ^ t ≤ (wrapperState P σ t).val i₁ * (wrapperState P σ t).val i₂ := fun t ht => by
      induction t with
      | zero => simp only [pow_zero, wrapperState, wrapperRunHist, initState, mul_one, le_refl]
      | succ t ih =>
        have hnotTt := hnotT_le (Nat.le_of_lt_succ ht)
        have h1 := val_succ_of_not_mem_losers hnotTt fun h => hi₁L (losers_mono P σ ht h)
        have h2 := val_succ_of_not_mem_losers hnotTt fun h => hi₂L (losers_mono P σ ht h)
        have hor : i₁ ∉ (wrapperState P σ (t + 1)).winners ∨
            i₂ ∉ (wrapperState P σ (t + 1)).winners := by_contra fun h => by
          obtain ⟨h1W, h2W⟩ := not_or.1 h
          exact hnotDisj' ((winners_pairwiseDisjoint_of_isProperOn hproper (t + 1)
            (not_not.1 h1W) (not_not.1 h2W) hne12).mono
            (bundle_subset_of_isProperOn hproper ht i₁)
            (bundle_subset_of_isProperOn hproper ht i₂))
        rw [pow_succ, mul_comm]
        rcases hor with hw1 | hw2
        · nlinarith [ih (Nat.le_of_succ_le ht), h1.2 hw1, h2.1]
        · nlinarith [ih (Nat.le_of_succ_le ht), h2.2 hw2, h1.1]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (2 * B))).not_ge
      ((hprod (2 * B + 1) le_rfl).trans
        (two_mul B ▸ pow_add 2 B B ▸ Nat.mul_le_mul (hval_le_pow _ _) (hval_le_pow _ _)))
  exact ⟨⟨2 * B + 1, hterm⟩, termRound_le_of_terminatedAt hterm⟩

/-- **Claim 12.44** ([Lavi2007], §12.5, p. 324): under any `c`-local-approximation with `0 ≤ c`
and `1 ≤ v_max` bounding all player values, the optimal welfare of the retired restricted instance
`R̄` satisfies both `2 * J * c * SW` and `2 * (2 * Nat.log 2 ⌊v_max⌋₊ + 1) * c * SW`. -/
theorem WrapperProc.optWelfare_rBar_le [Fintype M] {P : WrapperProc N M Strat}
    {players : N → SingleValuePlayer M} {D : N → Set Strat} {c v_max : ℝ} {σ : N → Strat}
    (hloc : P.IsLocalApproxOn players D c) (hc : 0 ≤ c)
    (hval_le : ∀ i, (players i).value ≤ v_max) (hσ : ∀ i, σ i ∈ D i) :
    let J := termRound P σ
    Terminates P σ ∧
    J ≤ 2 * Nat.log 2 ⌊v_max⌋₊ + 1 ∧
    optWelfareOn (wrapperState P σ J).losers (fun i => (players i).value)
        (rBarDesired P σ players) ≤
      2 * (J : ℝ) * c * P.socialWelfare σ players ∧
    optWelfareOn (wrapperState P σ J).losers (fun i => (players i).value)
        (rBarDesired P σ players) ≤
      2 * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * c * P.socialWelfare σ players := by
  obtain ⟨hproper, himp, halg, hdes, hvalB, hretB⟩ := hloc σ hσ
  obtain ⟨hT, hJle⟩ := P.termRound_le_of_isProperOn hproper fun j i =>
    (hvalB j i).trans (hval_le i)
  set J := termRound P σ
  have hSW : P.socialWelfare σ players = ∑ i ∈ (wrapperState P σ J).winners, (players i).value :=
    socialWelfare_eq_sum_winners hT fun i _ => hdes J i
  have hper_round : ∀ j ∈ Finset.range J,
      optWelfareOn (retiredAt P σ j) (fun i => (players i).value) (rBarDesired P σ players) ≤
        2 * c * P.socialWelfare σ players := fun j hj => by
    have hj' : j < J := Finset.mem_range.1 hj
    have hnotT := not_terminatedAt_of_lt_termRound hj'
    calc optWelfareOn (retiredAt P σ j) (fun i => (players i).value) (rBarDesired P σ players)
      _ ≤ 2 * optWelfareOn (retiredAt P σ j) (fun i => ((wrapperState P σ j).val i : ℝ))
            (restrictedDesired (fun k => (players k).desired) (wrapperState P σ j).bundle) :=
          optWelfareOn_le_mul (by norm_num) Subset.rfl (fun i hi => by linarith [hretB j i hi])
            (fun i _ => Nat.cast_nonneg _) fun i hi => by
              simp only [rBarDesired, retireRound_eq_of_mem_retiredAt hi]
              exact Set.Subset.rfl
      _ ≤ 2 * (c * ∑ i ∈ (wrapperState P σ (j + 1)).winners, ((wrapperState P σ j).val i : ℝ)) :=
          mul_le_mul_of_nonneg_left (halg j hnotT) (by norm_num)
      _ = 2 * c * ∑ i ∈ (wrapperState P σ (j + 1)).winners,
            ((wrapperState P σ (j + 1)).val i : ℝ) := by
          rw [sum_winners_val_succ_eq hnotT, mul_assoc]
      _ ≤ 2 * c * P.socialWelfare σ players := by
          rw [hSW]
          gcongr
          exact (sum_winners_val_mono himp (Nat.succ_le_of_lt hj')).trans
            (Finset.sum_le_sum fun i _ => hvalB J i)
  have hboundJ : optWelfareOn (wrapperState P σ J).losers (fun i => (players i).value)
      (rBarDesired P σ players) ≤ 2 * (J : ℝ) * c * P.socialWelfare σ players := by
    rw [← biUnion_retiredAt_eq_losers J]
    refine ((optWelfareOn_biUnion_le _ _ fun _ _ i _ => value_nonneg (players i)).trans
      (Finset.sum_le_sum hper_round)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  refine ⟨hT, hJle, hboundJ, hboundJ.trans ?_⟩
  cast_nlinarith [hJle, mul_nonneg hc (socialWelfare_nonneg (P := P) (σ := σ) players)]

end GenericReductions

section FirstTimeShrink

variable [Fintype N] [LinearOrder N] [Fintype M]

/-- **Claim 12.50** ([Lavi2007], §12.5, p. 326): under first-time shrink starting from
`s_i^0 = Finset.univ`, the optimal unrestricted welfare of shrunk losing players is at most
`J * OPT(R̄)`. -/
theorem WrapperProc.optWelfare_shrunkLosers_le {P : WrapperProc N M Strat}
    {players : N → SingleValuePlayer M} {σ : N → Strat}
    (hinit : P.initBundle = fun _ => Finset.univ)
    (hproper : P.IsProperOn σ) (hfts : P.HasFirstTimeShrinkOn σ)
    (hdes : ∀ i, (wrapperState P σ (termRound P σ)).bundle i ∈ (players i).desired) :
    let J := termRound P σ
    let Pset := (wrapperState P σ J).losers.filter fun i =>
      ((wrapperState P σ J).bundle i).card < Fintype.card M
    optWelfareOn Pset (fun i => (players i).value) (fun i => (players i).desired) ≤
      (J : ℝ) * optWelfareOn (wrapperState P σ J).losers (fun i => (players i).value)
        (rBarDesired P σ players) := by
  classical
  set J := termRound P σ
  set L_J := (wrapperState P σ J).losers
  set Pset := L_J.filter fun i => ((wrapperState P σ J).bundle i).card < Fintype.card M
  let Pj : ℕ → Finset N := fun j => Pset.filter fun i =>
    ((wrapperState P σ j).bundle i).card = Fintype.card M ∧
    ((wrapperState P σ (j + 1)).bundle i).card < Fintype.card M
  have hcover : Pset ⊆ (Finset.range J).biUnion Pj := fun i hi => by
    have hex : ∃ t, ((wrapperState P σ t).bundle i).card < Fintype.card M :=
      ⟨J, (Finset.mem_filter.1 hi).2⟩
    cases hk : Nat.find hex with
    | zero =>
      have hspec := hk ▸ Nat.find_spec hex
      simp only [wrapperState, wrapperRunHist, initState, hinit, Finset.card_univ,
        lt_self_iff_false] at hspec
    | succ j =>
      have hj_le : j + 1 ≤ J := hk ▸ Nat.find_min' hex (Finset.mem_filter.1 hi).2
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega),
        Finset.mem_filter.2 ⟨hi, le_antisymm (Finset.card_le_univ _)
          (le_of_not_gt (Nat.find_min hex (hk ▸ Nat.lt_succ_self j))), hk ▸ Nat.find_spec hex⟩⟩
  have hper_j : ∀ j ∈ Finset.range J,
      optWelfareOn (Pj j) (fun i => (players i).value) (fun i => (players i).desired) ≤
        optWelfareOn L_J (fun i => (players i).value) (rBarDesired P σ players) := fun j hj => by
    have hj' : j < J := Finset.mem_range.1 hj
    let alloc : N → Finset M := fun i => if i ∈ Pj j then (wrapperState P σ J).bundle i else ∅
    have hfeas : IsFeasibleAlloc alloc := isFeasibleAlloc_ite_empty fun i₁ i₂ hne h1 h2 => by
      obtain ⟨_, h1eq, h1lt⟩ := Finset.mem_filter.1 h1
      obtain ⟨_, h2eq, h2lt⟩ := Finset.mem_filter.1 h2
      exact (hfts j (not_terminatedAt_of_lt_termRound hj') hne h1eq h1lt h2eq h2lt).mono
        (bundle_subset_of_isProperOn hproper (Nat.succ_le_of_lt hj') i₁)
        (bundle_subset_of_isProperOn hproper (Nat.succ_le_of_lt hj') i₂)
    have hsubL : Pj j ⊆ L_J := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hsum_le : ∑ i ∈ Pj j, (players i).value ≤
        welfareOn L_J (fun i => (players i).value) (rBarDesired P σ players) alloc :=
      (Finset.sum_congr rfl fun i hi => by
        have hmemR : alloc i ∈ rBarDesired P σ players i := by
          simp only [alloc, hi, ↓reduceIte, rBarDesired, restrictedDesired]
          exact ⟨hdes i, bundle_subset_of_isProperOn hproper
            (mem_retiredAt_retireRound (hsubL hi)).1.le i⟩
        simp only [hmemR, ↓reduceIte]).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hsubL fun i _ _ => by
          split_ifs
          exacts [value_nonneg (players i), le_rfl])
    exact (optWelfareOn_le_sum fun i _ => value_nonneg (players i)).trans
      (hsum_le.trans (welfareOn_le_optWelfareOn _ _ _ hfeas))
  refine ((optWelfareOn_mono hcover (fun i _ => value_nonneg (players i))
    fun _ _ => Set.Subset.rfl).trans
    ((optWelfareOn_biUnion_le (Finset.range J) Pj fun _ _ i _ =>
      value_nonneg (players i)).trans (Finset.sum_le_sum hper_j))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rfl

/-- **Lemma 12.49** ([Lavi2007], §12.5, pp. 326–327): given any `c`-local-approximation
starting from `s_i^0 = Finset.univ` that satisfies first-time shrink, every strategy profile in `D`
obtains an explicit `(1 + 2 * (2 ⌊log₂ v_max⌋ + 1) * (2 ⌊log₂ v_max⌋ + 2) * c)`-approximation. -/
theorem WrapperProc.optWelfare_le_of_firstTimeShrink
    {P : WrapperProc N M Strat} {players : N → SingleValuePlayer M} {D : N → Set Strat}
    {c v_max : ℝ} {σ : N → Strat}
    (hinit : P.initBundle = fun _ => Finset.univ)
    (hloc : P.IsLocalApproxOn players D c) (hc : 0 ≤ c)
    (hfts : P.HasFirstTimeShrinkOn σ)
    (hval_le : ∀ i, (players i).value ≤ v_max)
    (hσ : ∀ i, σ i ∈ D i) :
    Terminates P σ ∧ IsFeasibleAlloc (P.alloc σ) ∧
    optWelfare players ≤
      (1 + 2 * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 2) * c) *
        P.socialWelfare σ players := by
  obtain ⟨hproper, _, _, hdes, _, _⟩ := hloc σ hσ
  obtain ⟨hT, hJle, hrBar_J, _⟩ := P.optWelfare_rBar_le hloc hc hval_le hσ
  set J := termRound P σ
  set L_J := (wrapperState P σ J).losers
  set Uset := L_J.filter fun i => ¬ ((wrapperState P σ J).bundle i).card < Fintype.card M
  have hU_le_rBar : optWelfareOn Uset (fun i => (players i).value) (fun i => (players i).desired) ≤
      optWelfareOn L_J (fun i => (players i).value) (rBarDesired P σ players) :=
    optWelfareOn_mono (Finset.filter_subset _ _) (fun i _ => value_nonneg (players i))
      fun i hi b hb => by
        obtain ⟨hiL, hnotlt⟩ := Finset.mem_filter.1 hi
        have hunivJ : (wrapperState P σ J).bundle i = Finset.univ :=
          Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (le_of_not_gt hnotlt))
        exact ⟨hb, (Finset.subset_univ b).trans
          (hunivJ ▸ bundle_subset_of_isProperOn hproper (mem_retiredAt_retireRound hiL).1.le i)⟩
  have hsplit : optWelfareOn L_J (fun i => (players i).value) (fun i => (players i).desired) ≤
      optWelfareOn (L_J.filter fun i => ((wrapperState P σ J).bundle i).card < Fintype.card M)
        (fun i => (players i).value) (fun i => (players i).desired) +
      optWelfareOn Uset (fun i => (players i).value) (fun i => (players i).desired) := by
    have h := optWelfareOn_union_le
      (X := L_J.filter fun i => ((wrapperState P σ J).bundle i).card < Fintype.card M) (Y := Uset)
      (des := fun i => (players i).desired) fun i _ => value_nonneg (players i)
    rwa [Finset.filter_union_filter_not_eq] at h
  have hopt_bound_J : optWelfare players ≤
      (1 + 2 * (J : ℝ) * ((J : ℝ) + 1) * c) * P.socialWelfare σ players := by
    have h1 := optWelfare_le_socialWelfare_add_losers hT fun i _ => hdes J i
    have hP := P.optWelfare_shrunkLosers_le hinit hproper hfts (hdes J)
    have h2 := mul_le_mul_of_nonneg_left hrBar_J (by positivity : (0 : ℝ) ≤ (J : ℝ) + 1)
    linarith
  refine ⟨hT, P.isFeasibleAlloc_of_isProperOn hproper, hopt_bound_J.trans ?_⟩
  have hJJ : (J : ℝ) * ((J : ℝ) + 1) ≤
      (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 2) := by
    cast_nlinarith [hJle]
  nlinarith [mul_nonneg hc (socialWelfare_nonneg (P := P) (σ := σ) players)]

end FirstTimeShrink

end Cslib.GameTheory.Mechanism.Wrapper
