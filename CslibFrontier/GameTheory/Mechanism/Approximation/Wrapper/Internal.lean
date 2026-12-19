/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Basic
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.LinarithCast

/-!
# Shared Internal Lemmas for Iterative Wrapper Mechanisms

Private implementation substrate shared across `Wrapper.LocalApprox`, `Wrapper.Ksm`, and
`Wrapper.OneCa` (imported privately so none of these helpers leak into the public API).
-/

public section

namespace Cslib.GameTheory.Mechanism.Wrapper.Internal

open Finset Cslib.GameTheory.Mechanism.Wrapper

/-! ### Optimal Welfare and Feasibility Helpers -/

section OptHelpers

variable {N M : Type*}

/-- Every single-value player has nonnegative value. -/
theorem value_nonneg (p : SingleValuePlayer M) : 0 ≤ p.value :=
  zero_le_one.trans p.one_le_value

/-- Masking an allocation to `∅` outside a predicate preserves feasibility. -/
theorem isFeasibleAlloc_ite_empty {q : N → Prop} [DecidablePred q] {f : N → Finset M}
    (h : ∀ ⦃i j⦄, i ≠ j → q i → q j → Disjoint (f i) (f j)) :
    IsFeasibleAlloc (fun i => if q i then f i else ∅) := fun _ _ hne => by
  dsimp only
  split_ifs with h1 h2
  · exact h hne h1 h2
  all_goals simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right]

/-- `welfareOn` equals the sum of values over satisfied players. -/
theorem welfareOn_eq_sum_filter (X : Finset N) (val : N → ℝ) (des : N → Set (Finset M))
    (alloc : N → Finset M) [DecidablePred fun i => alloc i ∈ des i] :
    welfareOn X val des alloc = ∑ i ∈ X.filter (fun i => alloc i ∈ des i), val i := by
  classical
  simp only [welfareOn, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ => by congr 1

variable [Fintype N] [Fintype M]

/-- Upper bound on `optWelfareOn` from a uniform bound over feasible allocations. -/
theorem optWelfareOn_le {X : Finset N} {val : N → ℝ} {des : N → Set (Finset M)} {b : ℝ}
    (h : ∀ alloc, IsFeasibleAlloc alloc → welfareOn X val des alloc ≤ b) :
    optWelfareOn X val des ≤ b :=
  let ⟨alloc, hfeas, heq⟩ := exists_feasibleAlloc_eq_optWelfareOn X val des
  heq ▸ h alloc hfeas

/-- Subadditivity of `optWelfareOn` over binary unions. -/
theorem optWelfareOn_union_le [DecidableEq N] {X Y : Finset N} {val : N → ℝ}
    {des : N → Set (Finset M)} (hval : ∀ i ∈ X ∪ Y, 0 ≤ val i) :
    optWelfareOn (X ∪ Y) val des ≤ optWelfareOn X val des + optWelfareOn Y val des :=
  optWelfareOn_le fun alloc hfeas => by
    classical
    exact (Finset.sum_union_le_of_nonneg fun i hi => by
      split_ifs
      exacts [hval i (Finset.mem_union_left _ (Finset.mem_inter.1 hi).1), le_rfl]).trans
      (add_le_add (welfareOn_le_optWelfareOn X val des hfeas)
        (welfareOn_le_optWelfareOn Y val des hfeas))

/-- Optimal welfare on `X` is bounded above by the sum of player values on `X`. -/
theorem optWelfareOn_le_sum {X : Finset N} {val : N → ℝ} {des : N → Set (Finset M)}
    (hval : ∀ i ∈ X, 0 ≤ val i) : optWelfareOn X val des ≤ ∑ i ∈ X, val i :=
  optWelfareOn_le fun _ _ => by
    classical
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs
    exacts [le_rfl, hval i hi]

end OptHelpers

/-! ### Wrapper Step Equations and Invariants -/

section WrapperInvariants

variable {N M Strat : Type*} [Fintype N] [DecidableEq N]

/-- History of strictly earlier states before iteration `j`. -/
abbrev wrapperPast (P : WrapperProc N M Strat) (σ : N → Strat) (j : ℕ) : List (WrapperState N M) :=
  (wrapperRunHist P σ j).2

/-- Output `(W_{j+1}, s^{j+1})` of `P.proc` at iteration `j`. -/
abbrev wrapperProcRes (P : WrapperProc N M Strat) (σ : N → Strat) (j : ℕ) :
    Finset N × (N → Finset M) :=
  P.proc σ (wrapperPast P σ j) (wrapperState P σ j)

/-- Step-2 doubling decision queried for player `i` at iteration `j`. -/
abbrev wrapperChoose (P : WrapperProc N M Strat) (σ : N → Strat) (i : N) (j : ℕ) : Bool :=
  let res := wrapperProcRes P σ j
  P.chooseDouble (σ i) (wrapperPast P σ j) (wrapperState P σ j) res.1 res.2

variable {P : WrapperProc N M Strat} {σ : N → Strat}

/-- Once terminated at `j`, the wrapper state stays stationary at `j + 1`. -/
@[scoped grind =]
theorem wrapperState_succ_of_terminatedAt {j : ℕ} (h : TerminatedAt P σ j) :
    wrapperState P σ (j + 1) = wrapperState P σ j := by
  simp only [wrapperState, wrapperRunHist, wrapperNext, TerminatedAt] at h ⊢
  simp only [h, ↓reduceIte]

/-- Active-step induction principle on `wrapperState`. -/
theorem wrapperState_ind {Q : WrapperState N M → Prop} (h0 : Q (initState P.initBundle))
    (hstep : ∀ j, ¬ TerminatedAt P σ j → Q (wrapperState P σ j) →
      Q (wrapperState P σ (j + 1))) (j : ℕ) : Q (wrapperState P σ j) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    by_cases ht : TerminatedAt P σ j
    · rwa [wrapperState_succ_of_terminatedAt ht]
    · exact hstep j ht ih

private theorem wrapperState_succ_eq {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) :
    let res := wrapperProcRes P σ j
    let v' : N → ℕ := fun i =>
      if i ∈ res.1 ∪ (wrapperState P σ j).losers then (wrapperState P σ j).val i
      else if wrapperChoose P σ i j then 2 * (wrapperState P σ j).val i else 0
    wrapperState P σ (j + 1) = ⟨v', res.2, res.1, Finset.univ.filter fun i => v' i = 0⟩ := by
  simp only [wrapperState, wrapperRunHist, wrapperNext, TerminatedAt] at hnotT ⊢
  simp only [hnotT, ↓reduceIte]
  rfl

/-- Winners at iteration `j + 1` of a non-terminated iteration equal `(wrapperProcRes P σ j).1`. -/
@[scoped grind =]
theorem wrapperState_succ_winners {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) :
    (wrapperState P σ (j + 1)).winners = (wrapperProcRes P σ j).1 :=
  congrArg WrapperState.winners (wrapperState_succ_eq hnotT)

/-- Bundles at iteration `j + 1` of a non-terminated iteration equal `(wrapperProcRes P σ j).2`. -/
@[scoped grind =]
theorem wrapperState_succ_bundle {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) :
    (wrapperState P σ (j + 1)).bundle = (wrapperProcRes P σ j).2 :=
  congrArg WrapperState.bundle (wrapperState_succ_eq hnotT)

/-- Bid update equation for player `i` at a non-terminated iteration `j`. -/
theorem wrapperState_succ_val {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) (i : N) :
    (wrapperState P σ (j + 1)).val i =
      if i ∈ (wrapperProcRes P σ j).1 ∪ (wrapperState P σ j).losers then (wrapperState P σ j).val i
      else if wrapperChoose P σ i j then 2 * (wrapperState P σ j).val i else 0 :=
  congrFun (congrArg WrapperState.val (wrapperState_succ_eq hnotT)) i

/-- Winners and already-retired players keep their bids at iteration `j + 1`. -/
theorem wrapperState_succ_val_of_mem {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) {i : N}
    (hi : i ∈ (wrapperProcRes P σ j).1 ∪ (wrapperState P σ j).losers) :
    (wrapperState P σ (j + 1)).val i = (wrapperState P σ j).val i :=
  (wrapperState_succ_val hnotT i).trans (ite_eq_left hi)

/-- Active nonwinners either double or retire at iteration `j + 1`. -/
theorem wrapperState_succ_val_of_notMem {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) {i : N}
    (hi : i ∉ (wrapperProcRes P σ j).1 ∪ (wrapperState P σ j).losers) :
    (wrapperState P σ (j + 1)).val i =
      if wrapperChoose P σ i j then 2 * (wrapperState P σ j).val i else 0 :=
  (wrapperState_succ_val hnotT i).trans (ite_eq_right hi)

/-- Termination persists across all subsequent iterations. -/
theorem terminatedAt_mono {j k : ℕ} (h : TerminatedAt P σ j) (hjk : j ≤ k) :
    TerminatedAt P σ k := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ m _ ih => rwa [TerminatedAt, wrapperState_succ_of_terminatedAt ih]

/-- If the wrapper terminates and has not terminated by `j`, then `j + 1 ≤ termRound P σ`. -/
theorem succ_le_termRound_of_not_terminatedAt {j : ℕ} (hT : Terminates P σ)
    (hnotT : ¬ TerminatedAt P σ j) : j + 1 ≤ termRound P σ :=
  Nat.succ_le_of_lt <| lt_of_not_ge fun hle => hnotT (terminatedAt_mono (termRound_spec hT) hle)

/-- A player is in `losers` at iteration `j` iff her bid is `0`. -/
@[scoped grind =]
theorem mem_losers_iff_val_eq_zero (P : WrapperProc N M Strat) (σ : N → Strat) (j : ℕ) (i : N) :
    i ∈ (wrapperState P σ j).losers ↔ (wrapperState P σ j).val i = 0 :=
  wrapperState_ind (Q := fun st => i ∈ st.losers ↔ st.val i = 0)
    (by simp only [initState, Finset.notMem_empty, one_ne_zero])
    (fun _ ht _ => by
      simp only [wrapperState_succ_eq ht, Finset.mem_filter, Finset.mem_univ, true_and]) j

/-- Winners avoiding current losers keep positive bids and thus avoid the next losers. -/
theorem disjoint_succ_winners_losers {j : ℕ} (hnotT : ¬ TerminatedAt P σ j)
    (hdisj : Disjoint (wrapperProcRes P σ j).1 (wrapperState P σ j).losers) :
    Disjoint (wrapperState P σ (j + 1)).winners (wrapperState P σ (j + 1)).losers := by
  rw [wrapperState_succ_winners hnotT, Finset.disjoint_left]
  intro i hiW hiL
  have hval := wrapperState_succ_val_of_mem hnotT (Finset.mem_union_left _ hiW)
  exact Finset.disjoint_left.1 hdisj hiW (by grind)

/-- Retired players remain retired at the next iteration. -/
theorem losers_subset_succ (P : WrapperProc N M Strat) (σ : N → Strat) (j : ℕ) :
    (wrapperState P σ j).losers ⊆ (wrapperState P σ (j + 1)).losers := fun i hi => by
  by_cases ht : TerminatedAt P σ j
  · grind
  · have hval := wrapperState_succ_val_of_mem ht (Finset.mem_union_right _ hi)
    grind

/-- Retired player sets grow monotonically across iterations. -/
theorem losers_mono (P : WrapperProc N M Strat) (σ : N → Strat) {j k : ℕ} (hjk : j ≤ k) :
    (wrapperState P σ j).losers ⊆ (wrapperState P σ k).losers :=
  monotone_nat_of_le_succ (losers_subset_succ P σ) hjk

/-- A player who does not retire at iteration `j + 1` keeps or doubles her bid. -/
theorem val_succ_of_not_mem_losers {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) {i : N}
    (hi : i ∉ (wrapperState P σ (j + 1)).losers) :
    (wrapperState P σ j).val i ≤ (wrapperState P σ (j + 1)).val i ∧
      (i ∉ (wrapperState P σ (j + 1)).winners →
        (wrapperState P σ (j + 1)).val i = 2 * (wrapperState P σ j).val i) := by
  have hiL : i ∉ (wrapperState P σ j).losers := fun h => hi (losers_subset_succ P σ j h)
  have hval := wrapperState_succ_val hnotT i
  split_ifs at hval with hm hch
  · exact ⟨by omega, fun hnw => absurd ((Finset.mem_union.1 hm).resolve_right hiL) (by grind)⟩
  · exact ⟨by omega, fun _ => hval⟩
  · grind

private theorem val_mono_of_not_mem_losers {j k : ℕ} (hjk : j ≤ k) {i : N}
    (hi : i ∉ (wrapperState P σ k).losers) :
    (wrapperState P σ j).val i ≤ (wrapperState P σ k).val i := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine (ih fun h => hi (losers_subset_succ P σ m h)).trans ?_
    by_cases ht : TerminatedAt P σ m
    · grind
    · exact (val_succ_of_not_mem_losers ht hi).1

/-- Bundles shrink monotonically across iterations under a proper procedure. -/
theorem bundle_subset_of_isProperOn (hproper : P.IsProperOn σ) {j k : ℕ} (hjk : j ≤ k) (i : N) :
    (wrapperState P σ k).bundle i ⊆ (wrapperState P σ j).bundle i :=
  antitone_nat_of_succ_le (f := fun m => (wrapperState P σ m).bundle i) (fun m => by
    by_cases ht : TerminatedAt P σ m
    · rw [wrapperState_succ_of_terminatedAt ht]
    · obtain ⟨_, _, _, hsub⟩ := hproper m ht
      exact wrapperState_succ_bundle ht ▸ hsub i) hjk

/-- Winners and losers are disjoint at every iteration under a proper procedure. -/
theorem disjoint_winners_losers_of_isProperOn (hproper : P.IsProperOn σ) (j : ℕ) :
    Disjoint (wrapperState P σ j).winners (wrapperState P σ j).losers :=
  wrapperState_ind (Q := fun st => Disjoint st.winners st.losers) (Finset.disjoint_empty_left _)
    (fun m ht _ =>
      let ⟨_, hd, _, _⟩ := hproper m ht
      disjoint_succ_winners_losers ht hd) j

/-- Winners hold pairwise disjoint bundles at every iteration under a proper procedure. -/
theorem winners_pairwiseDisjoint_of_isProperOn (hproper : P.IsProperOn σ) (j : ℕ) :
    ((wrapperState P σ j).winners : Set N).PairwiseDisjoint (wrapperState P σ j).bundle :=
  wrapperState_ind (P := P) (σ := σ)
    (Q := fun st : WrapperState N M => (st.winners : Set N).PairwiseDisjoint st.bundle)
    (by simp only [initState, Finset.coe_empty, Set.pairwiseDisjoint_empty])
    (fun m ht _ => wrapperState_succ_winners ht ▸ wrapperState_succ_bundle ht ▸ (hproper m ht).1) j

/-- If player `i` never doubles strictly above `v` (`1 ≤ v`), her bid stays at most `v`. -/
theorem val_le_of_not_double_above {i : N} {v : ℝ} (hv : 1 ≤ v)
    (hno : ∀ past st W' s', v < 2 * (st.val i : ℝ) → P.chooseDouble (σ i) past st W' s' = false)
    (j : ℕ) : ((wrapperState P σ j).val i : ℝ) ≤ v :=
  wrapperState_ind (Q := fun st => (st.val i : ℝ) ≤ v)
    (by simpa only [initState, Nat.cast_one] using hv)
    (fun m ht ih => by
      rw [wrapperState_succ_val ht i]
      split_ifs with h1 h2
      · exact ih
      · exact by_contra fun hgt =>
          Bool.false_ne_true ((hno _ _ _ _ (by cast_linarith only [hgt])).symm.trans h2)
      · cast_linarith [hv]) j

/-- If player `i` always doubles strictly below `v / 2`, then `v / 2 ≤ v_i^j` upon retirement. -/
theorem half_le_val_of_retiredAt {i : N} {v : ℝ}
    (hdouble : ∀ past st W' s',
      2 * (st.val i : ℝ) < v → P.chooseDouble (σ i) past st W' s' = true)
    {j : ℕ} (hi : i ∈ retiredAt P σ j) : v / 2 ≤ ((wrapperState P σ j).val i : ℝ) := by
  obtain ⟨hi1, hi0⟩ := Finset.mem_sdiff.1 hi
  have hnotT : ¬ TerminatedAt P σ j := fun ht => hi0 (by grind)
  have hval := wrapperState_succ_val hnotT i
  by_contra hlt
  have hch : wrapperChoose P σ i j = true := hdouble _ _ _ _ (by linarith)
  simp only [hch, ↓reduceIte] at hval
  split_ifs at hval <;> grind

/-- Realized social welfare equals the sum of final winners' values when winners hold desired
bundles. -/
theorem socialWelfare_eq_sum_winners {players : N → SingleValuePlayer M} (hT : Terminates P σ)
    (hdes : ∀ i ∈ (wrapperState P σ (termRound P σ)).winners,
      (wrapperState P σ (termRound P σ)).bundle i ∈ (players i).desired) :
    P.socialWelfare σ players =
      ∑ i ∈ (wrapperState P σ (termRound P σ)).winners, (players i).value := by
  classical
  simp only [WrapperProc.socialWelfare, WrapperProc.alloc, hT, ↓reduceIte]
  rw [← Finset.sum_subset (Finset.subset_univ (wrapperState P σ (termRound P σ)).winners)]
  · exact Finset.sum_congr rfl fun i hi => by
      simp only [hi, ↓reduceIte, SingleValuePlayer.eval_of_mem (hdes i hi)]
  · exact fun _ _ hi => by simp only [hi, ↓reduceIte, SingleValuePlayer.eval_empty]

/-- Optimal social welfare is bounded by realized welfare plus optimal welfare over final losers. -/
theorem optWelfare_le_socialWelfare_add_losers [Fintype M] {players : N → SingleValuePlayer M}
    (hT : Terminates P σ)
    (hdes : ∀ i ∈ (wrapperState P σ (termRound P σ)).winners,
      (wrapperState P σ (termRound P σ)).bundle i ∈ (players i).desired) :
    optWelfare players ≤ P.socialWelfare σ players +
      optWelfareOn (wrapperState P σ (termRound P σ)).losers
        (fun i => (players i).value) (fun i => (players i).desired) := by
  rw [optWelfare, ← termRound_spec hT, socialWelfare_eq_sum_winners hT hdes]
  exact (optWelfareOn_union_le fun i _ => value_nonneg (players i)).trans
    (add_le_add (optWelfareOn_le_sum fun i _ => value_nonneg (players i)) le_rfl)

/-! ### Utility and First-Divergence Dominance Helpers -/

/-- Keeping a desired bundle while never bidding above `p.value` yields nonnegative utility. -/
theorem utility_nonneg_of_desired_of_val_le (p : SingleValuePlayer M) {i : N}
    (hdes : ∀ j, (wrapperState P σ j).bundle i ∈ p.desired)
    (hval : ∀ j, ((wrapperState P σ j).val i : ℝ) ≤ p.value) : 0 ≤ P.utility σ p i := by
  classical
  simp only [WrapperProc.utility, WrapperProc.alloc, WrapperProc.payment]
  split_ifs with hT hW
  · linarith [p.eval_of_mem (hdes (termRound P σ)), hval (termRound P σ)]
  all_goals simp only [SingleValuePlayer.eval_empty, sub_zero, le_refl]

/-- Utility is at most `0` whenever winning at termination implies `eval ≤ bid`. -/
theorem utility_le_zero_of_winner {p : SingleValuePlayer M} {i : N}
    (h : Terminates P σ → i ∈ (wrapperState P σ (termRound P σ)).winners →
      p.eval ((wrapperState P σ (termRound P σ)).bundle i) ≤
        ((wrapperState P σ (termRound P σ)).val i : ℝ)) : P.utility σ p i ≤ 0 := by
  classical
  simp only [WrapperProc.utility, WrapperProc.alloc, WrapperProc.payment]
  split_ifs with hT hW
  · linarith [h hT hW]
  all_goals simp only [SingleValuePlayer.eval_empty, sub_zero, le_refl]

/-- An active nonwinner at running iteration `j` who retires or doubles to `≥ p.value` earns
at most `0`. -/
theorem utility_le_zero_of_active_nonwinner (hproper : P.IsProperOn σ) (p : SingleValuePlayer M)
    {i : N} {j : ℕ} (hnotT : ¬ TerminatedAt P σ j)
    (hnotMem : i ∉ (wrapperProcRes P σ j).1 ∪ (wrapperState P σ j).losers)
    (hge : wrapperChoose P σ i j = true → p.value ≤ 2 * ((wrapperState P σ j).val i : ℝ)) :
    P.utility σ p i ≤ 0 :=
  utility_le_zero_of_winner fun hT hW => by
    have hJ_ge := succ_le_termRound_of_not_terminatedAt hT hnotT
    have hiNotL : i ∉ (wrapperState P σ (termRound P σ)).losers :=
      Finset.disjoint_left.1 (disjoint_winners_losers_of_isProperOn hproper _) hW
    have hval := wrapperState_succ_val_of_notMem hnotT hnotMem
    cases hch : wrapperChoose P σ i j
    · exact absurd (losers_mono P σ hJ_ge (by grind)) hiNotL
    · have hmono := val_mono_of_not_mem_losers hJ_ge hiNotL
      rw [hval, hch] at hmono
      simp only [↓reduceIte] at hmono
      cast_linarith [hge hch, hmono, p.eval_le_value ((wrapperState P σ (termRound P σ)).bundle i)]

/-- First-divergence dominance skeleton: if `σ₂` earns `≥ 0` and any earliest divergence gives
`utility σ₁ ≤ 0`, then `utility σ₁ ≤ utility σ₂`. -/
theorem utility_le_of_first_divergence {σ₁ σ₂ : N → Strat} {p : SingleValuePlayer M} {i : N}
    (hnonneg : 0 ≤ P.utility σ₂ p i)
    (hdiv : ∀ j, wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j →
      wrapperRunHist P σ₁ (j + 1) ≠ wrapperRunHist P σ₂ (j + 1) →
      ¬ TerminatedAt P σ₁ j → P.utility σ₁ p i ≤ 0) :
    P.utility σ₁ p i ≤ P.utility σ₂ p i := by
  by_cases heq : ∀ j, wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j
  · classical
    have hst (j : ℕ) : wrapperState P σ₁ j = wrapperState P σ₂ j := congrArg Prod.fst (heq j)
    have hTeq : Terminates P σ₁ ↔ Terminates P σ₂ := by simp only [Terminates, TerminatedAt, hst]
    have hreq : termRound P σ₁ = termRound P σ₂ := by
      simp only [termRound, hTeq]
      split_ifs with hT
      · exact Nat.find_congr' fun {n} => by simp only [TerminatedAt, hst]
      · rfl
    simp only [WrapperProc.utility, WrapperProc.alloc, WrapperProc.payment, hTeq, hreq, hst,
      le_refl]
  · obtain ⟨k, hk⟩ := not_forall.1 heq
    obtain ⟨j, -, -, hj_eq, hm_ne⟩ := Nat.exists_and_not_succ
      (P := fun j => wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j) (Nat.zero_le k) rfl hk
    refine (hdiv j hj_eq hm_ne fun ht => hm_ne ?_).trans hnonneg
    simp only [TerminatedAt, wrapperState] at ht
    simp only [wrapperRunHist, wrapperNext, ← hj_eq, ht, ↓reduceIte]

/-- Step-2 divergence lemma when two profiles agreeing off player `i` also agree on `P.proc` at
the first divergence iteration `j`. -/
theorem utility_le_zero_of_step_divergence {σ₁ σ₂ : N → Strat} {p : SingleValuePlayer M}
    {i : N} {j : ℕ} (hagree : ∀ k ≠ i, σ₁ k = σ₂ k) (hproper : P.IsProperOn σ₁)
    (hj_eq : wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j)
    (hm_ne : wrapperRunHist P σ₁ (j + 1) ≠ wrapperRunHist P σ₂ (j + 1))
    (hnotT : ¬ TerminatedAt P σ₁ j)
    (hproc : wrapperProcRes P σ₁ j = P.proc σ₂ (wrapperPast P σ₁ j) (wrapperState P σ₁ j))
    (hge : wrapperChoose P σ₁ i j = true →
      P.chooseDouble (σ₂ i) (wrapperPast P σ₁ j) (wrapperState P σ₁ j)
        (wrapperProcRes P σ₁ j).1 (wrapperProcRes P σ₁ j).2 = false →
      p.value ≤ 2 * ((wrapperState P σ₁ j).val i : ℝ)) : P.utility σ₁ p i ≤ 0 := by
  set res := wrapperProcRes P σ₁ j
  have hst_eq : wrapperState P σ₁ j = wrapperState P σ₂ j := congrArg Prod.fst hj_eq
  have hnotT₂ : ¬ TerminatedAt P σ₂ j := by rwa [TerminatedAt, ← hst_eq]
  have hres₂ : wrapperProcRes P σ₂ j = res := by
    rw [wrapperProcRes, wrapperPast, wrapperState, ← hj_eq]
    exact hproc.symm
  have hi_div : i ∉ res.1 ∪ (wrapperState P σ₁ j).losers ∧
      wrapperChoose P σ₁ i j ≠ wrapperChoose P σ₂ i j := by
    by_contra hall
    refine hm_ne (Prod.ext ?_ (by simp only [wrapperRunHist, hj_eq]))
    change wrapperState P σ₁ (j + 1) = wrapperState P σ₂ (j + 1)
    have hval_eq : (wrapperState P σ₁ (j + 1)).val = (wrapperState P σ₂ (j + 1)).val :=
      funext fun k => by
        rw [wrapperState_succ_val hnotT k, wrapperState_succ_val hnotT₂ k, hres₂, ← hst_eq]
        by_cases hm : k ∈ res.1 ∪ (wrapperState P σ₁ j).losers
        · simp only [res, hm, ↓reduceIte]
        · have hch_eq : wrapperChoose P σ₁ k j = wrapperChoose P σ₂ k j := by
            by_cases hki : k = i
            · exact hki ▸ not_not.1 fun h => hall ⟨hki ▸ hm, h⟩
            · simp only [wrapperChoose, wrapperPast, wrapperState, ← hj_eq, hres₂, res,
                hagree k hki]
          simp only [res, hm, ↓reduceIte, hch_eq]
    ext k
    · exact congrFun hval_eq k
    · grind
    · grind
    · simp only [mem_losers_iff_val_eq_zero, hval_eq]
  refine utility_le_zero_of_active_nonwinner hproper p hnotT hi_div.1 fun hch =>
    hge hch (Bool.eq_false_iff.2 fun h => hi_div.2 ?_)
  rw [hch, wrapperChoose, wrapperPast, wrapperState, ← hj_eq, hres₂]
  exact h.symm

end WrapperInvariants

end Cslib.GameTheory.Mechanism.Wrapper.Internal
