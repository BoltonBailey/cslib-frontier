/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic heavy-block kernel and overlap bound

**Original result**: for any finite probability space `(Ω, ν)`, finite universe `U`, query sets
`Q_ρ ⊆ U` of cardinality at most `q ≥ 1`, and parameters `α ∈ (0, 1)`, `β ∈ (0, 1]`, `p ∈ (0, 1]`,
there exist a kernel `K ⊆ U` and a high-probability event `D ⊆ Ω` with `ν(D) > 1 - α` such that
`|K| + 1 ≤ 2 (16 / (β p)) ^ (q / α) ≤ (32 / (β p)) ^ (q / α)` and every `ρ ∈ D` satisfies
`Φ_{D, K}(ρ) ≤ Φ_{Ω, K}(ρ) ≤ β / (|K| + 1)`, where
`Φ_{D, K}(ρ) = ∑_{ρ' ∈ D, (Q_{ρ'} \ K) ∩ (Q_ρ \ K) ≠ ∅} ν(ρ') p ^ (-|(Q_{ρ'} \ K) ∩ (Q_ρ \ K)|)`.

Sorting `U` by marginal query weight `w(u) = ν({ρ : u ∈ Q_ρ})` and considering dyadic prefix
kernels `K^{(k)} = {u_1, …, u_{2^k - 1}}` across `k ∈ {1, …, ⌈(q / α) log₂(16 / (β p))⌉}`,
at most `q - 1` scales have dyadic block marginal sum `> 1`, while for each `ρ ∈ Ω^+` an
inductive rank-shift count bounds the remaining violating scales by `q log₂(8 / (β p))`.
Averaging over `ρ ~ ν` yields a scale `k*` whose violator set has mass `< α`.

## Main definitions

* `Cslib.Code.jansonOverlap`: unweighted Janson overlap sum `Φ_{D, K}(ρ)`.

## Main results

* `Cslib.Code.exists_heavyBlock_kernel_jansonOverlap`: dyadic heavy-block kernel and overlap
  guarantee.
-/

public section

namespace Cslib.Code

open Finset

/-! ### Janson overlap sum -/

/-- Unweighted Janson overlap sum
`∑_{ρ' ∈ D, ¬Disjoint (Q ρ' \ K) (Q ρ \ K)} ν(ρ') · p ^ (-|(Q ρ' \ K) ∩ (Q ρ \ K)|)`. -/
@[expose] noncomputable def jansonOverlap {Ω U : Type*} [DecidableEq U] (ν : Ω → ℝ)
    (Q : Ω → Finset U) (p : ℝ) (D : Finset Ω) (K : Finset U) (ρ : Ω) : ℝ :=
  ∑ ρ' ∈ D, if ¬Disjoint (Q ρ' \ K) (Q ρ \ K)
    then ν ρ' * p⁻¹ ^ ((Q ρ' \ K) ∩ (Q ρ \ K)).card else 0

theorem jansonOverlap_le_of_subset {Ω U : Type*} [DecidableEq U] {ν : Ω → ℝ}
    (hν : ∀ ρ, 0 ≤ ν ρ) (Q : Ω → Finset U) {p : ℝ} (hp : 0 ≤ p) {D₁ D₂ : Finset Ω}
    (hD : D₁ ⊆ D₂) (K : Finset U) (ρ : Ω) :
    jansonOverlap ν Q p D₁ K ρ ≤ jansonOverlap ν Q p D₂ K ρ := by
  refine sum_le_sum_of_subset_of_nonneg hD fun ρ' _ _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hν ρ') (pow_nonneg (inv_nonneg.mpr hp) _)

/-! ### Inductive rank-shift bound for violating integer scales -/

private def badRankPred (Δ₀ Δ₁ : ℝ) (y : List ℝ) (k' : ℤ) : Prop :=
  ∃ a : Fin y.length, (k' : ℝ) ≤ y[a.val] ∧
    y[a.val] - (k' : ℝ) <
      Δ₀ + (((y.take (a.val + 1)).countP fun z => decide ((k' : ℝ) ≤ z) : ℕ) - 1 : ℝ) * Δ₁

private noncomputable def badRankSet (Δ₀ Δ₁ : ℝ) (y : List ℝ) : Finset ℤ := by
  classical
  exact if h : y = [] then ∅
  else
    let lo : ℤ := ⌊y.head h - Δ₀ - (y.length : ℝ) * Δ₁⌋
    let hi : ℤ := ⌈y.getLast h⌉
    (Finset.Icc lo hi).filter (badRankPred Δ₀ Δ₁ y)

private theorem mem_badRankSet_iff {Δ₀ Δ₁ : ℝ} (hΔ₁ : 0 ≤ Δ₁) {y : List ℝ}
    (hy : y.Pairwise (· ≤ ·)) {k' : ℤ} :
    k' ∈ badRankSet Δ₀ Δ₁ y ↔ badRankPred Δ₀ Δ₁ y k' := by
  classical
  rw [badRankSet]
  split_ifs with hnil
  · subst hnil; simp [badRankPred]
  · simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
    rintro ⟨a, hka, hlt⟩
    have hhead : y.head hnil ≤ y[a.val] := by
      rw [List.head_eq_getElem hnil]
      exact hy.rel_get_of_le (Nat.zero_le _)
    have hlast : y[a.val] ≤ y.getLast hnil := by
      rw [List.getLast_eq_getElem hnil]
      exact hy.rel_get_of_le (Nat.le_pred_of_lt a.isLt)
    have hcnt : ((y.take (a.val + 1)).countP fun z => decide ((k' : ℝ) ≤ z) : ℝ) ≤ y.length := by
      exact_mod_cast (List.countP_le_length.trans (by simp))
    have hlo : y.head hnil - Δ₀ - (y.length : ℝ) * Δ₁ < (k' : ℝ) := by
      have h1 : (((y.take (a.val + 1)).countP fun z => decide ((k' : ℝ) ≤ z) : ℕ) - 1 : ℝ) * Δ₁ ≤
          (y.length : ℝ) * Δ₁ := mul_le_mul_of_nonneg_right (by linarith) hΔ₁
      linarith
    have hlo' : ⌊y.head hnil - Δ₀ - (y.length : ℝ) * Δ₁⌋ ≤ k' :=
      Int.cast_le.mp ((Int.floor_le _).trans_lt hlo).le
    have hhi' : k' ≤ ⌈y.getLast hnil⌉ :=
      Int.le_ceil_iff.mpr (by linarith [hka.trans hlast])
    exact ⟨hlo', hhi'⟩

private theorem mem_badRankSet_of_split {Δ₀ Δ₁ : ℝ} (hΔ₁ : 0 ≤ Δ₁) {y₁ y₂ : List ℝ}
    (hy : (y₁ ++ y₂).Pairwise (· ≤ ·)) {k' : ℤ} (hy₁ : ∀ z ∈ y₁, z < (k' : ℝ))
    (hk : badRankPred Δ₀ Δ₁ (y₁ ++ y₂) k') :
    k' ∈ badRankSet Δ₀ Δ₁ y₂ := by
  rw [mem_badRankSet_iff hΔ₁ (List.pairwise_append.mp hy).2.1]
  rcases hk with ⟨a, hka, hlt⟩
  have hlen_app : (y₁ ++ y₂).length = y₁.length + y₂.length := List.length_append
  have hge : y₁.length ≤ a.val := by
    by_contra! ha1
    have hmem : (y₁ ++ y₂)[a.val] ∈ y₁ := by
      rw [List.getElem_append_left ha1]; exact List.getElem_mem ha1
    linarith [hy₁ _ hmem]
  have hb_lt : a.val - y₁.length < y₂.length := by have := a.isLt; omega
  have heq : (y₁ ++ y₂)[a.val] = y₂[a.val - y₁.length] := List.getElem_append_right hge
  refine ⟨⟨a.val - y₁.length, hb_lt⟩, heq ▸ hka, ?_⟩
  have htake : (y₁ ++ y₂).take (a.val + 1) = y₁ ++ y₂.take (a.val - y₁.length + 1) := by
    rw [List.take_append, List.take_of_length_le (by omega),
      show a.val + 1 - y₁.length = a.val - y₁.length + 1 by omega]
  have hzero : y₁.countP (fun z => decide ((k' : ℝ) ≤ z)) = 0 :=
    List.countP_eq_zero.mpr fun z hz => by simpa only [decide_eq_true_eq, not_le] using hy₁ z hz
  have hcnt : ((y₁ ++ y₂).take (a.val + 1)).countP (fun z => decide ((k' : ℝ) ≤ z)) =
      (y₂.take (a.val - y₁.length + 1)).countP (fun z => decide ((k' : ℝ) ≤ z)) := by
    rw [htake, List.countP_append, hzero, zero_add]
  simpa only [heq, hcnt] using hlt

private theorem list_pairwise_split {y : List ℝ} (hy : y.Pairwise (· ≤ ·)) (t : ℝ) :
    ∃ m ≤ y.length, (∀ z ∈ y.take m, z < t) ∧ (∀ z ∈ y.drop m, t ≤ z) := by
  induction y with
  | nil => exact ⟨0, le_rfl, by simp, by simp⟩
  | cons a ys ih =>
    have hy' := List.pairwise_cons.mp hy
    by_cases ha : a < t
    · obtain ⟨m, hm, h1, h2⟩ := ih hy'.2
      refine ⟨m + 1, by simp [hm], ?_, ?_⟩
      · intro z hz
        rw [List.take_succ_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact h1 z hz
      · simpa using h2
    · refine ⟨0, Nat.zero_le _, by simp, ?_⟩
      intro z hz
      rw [List.drop_zero, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact le_of_not_gt ha
      · exact (le_of_not_gt ha).trans (hy'.1 z hz)

private theorem badRankSet_step_le_of_split {Δ₀ Δ₁ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ : Δ₁ ≤ Δ₀ + 1)
    {y₂ : List ℝ} (hy₂ : y₂.Pairwise (· ≤ ·)) {kmin : ℤ}
    (hkmin : badRankPred Δ₀ Δ₁ y₂ kmin) (hge : ∀ z ∈ y₂, (kmin : ℝ) ≤ z) :
    ∃ a : Fin y₂.length,
      ∀ S : Finset ℤ, (∀ k' ∈ S, kmin ≤ k' ∧ badRankPred Δ₀ Δ₁ y₂ k') →
        ((S.filter fun k' : ℤ => (k' : ℝ) ≤ y₂[a.val]).card : ℝ) ≤
          ((a.val : ℝ) + 1) * (Δ₀ + 1) ∧
        ∀ k' ∈ S.filter (fun k' : ℤ => y₂[a.val] < (k' : ℝ)),
          k' ∈ badRankSet Δ₀ Δ₁ (y₂.drop (a.val + 1)) := by
  classical
  rcases hkmin with ⟨a, _, hlt⟩
  set ya : ℝ := y₂[a.val]
  refine ⟨a, fun S hS => ⟨?_, ?_⟩⟩
  · have hcnt : (y₂.take (a.val + 1)).countP (fun z => decide ((kmin : ℝ) ≤ z)) = a.val + 1 := by
      rw [List.countP_eq_length.mpr fun z hz => decide_eq_true (hge z (List.mem_of_mem_take hz)),
        List.length_take, Nat.min_eq_left a.isLt]
    rw [hcnt, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hlt
    have hsub : S.filter (fun k' : ℤ => (k' : ℝ) ≤ ya) ⊆ Finset.Icc kmin ⌊ya⌋ := fun k' hk' => by
      rw [Finset.mem_filter] at hk'
      exact Finset.mem_Icc.mpr ⟨(hS k' hk'.1).1, Int.le_floor.mpr hk'.2⟩
    have hicc : ((Finset.Icc kmin ⌊ya⌋).card : ℝ) ≤ ya - (kmin : ℝ) + 1 := by
      rw [Int.card_Icc]
      by_cases hle : kmin ≤ ⌊ya⌋
      · rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        push_cast
        linarith [Int.floor_le ya]
      · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
        linarith [hge ya (List.getElem_mem a.isLt)]
    have ha_mul := mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg a.val)
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hicc.trans (by linarith))
  · intro k' hk'
    rw [Finset.mem_filter] at hk'
    have hsplit : y₂.take (a.val + 1) ++ y₂.drop (a.val + 1) = y₂ := List.take_append_drop _ _
    refine mem_badRankSet_of_split hΔ₁.le (hsplit ▸ hy₂) (fun z hz => ?_)
      (by simpa only [hsplit] using (hS k' hk'.1).2)
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
    rw [List.length_take] at hj_lt
    have hle : y₂[j] ≤ ya := hy₂.rel_get_of_le (by omega : j ≤ a.val)
    simpa only [List.getElem_take] using hle.trans_lt hk'.2

private theorem card_badRankSet_le {Δ₀ Δ₁ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ : Δ₁ ≤ Δ₀ + 1) :
    ∀ n : ℕ, ∀ y : List ℝ, y.length ≤ n → y.Pairwise (· ≤ ·) →
      ((badRankSet Δ₀ Δ₁ y).card : ℝ) ≤ (y.length : ℝ) * (Δ₀ + 1) := by
  classical
  intro n
  induction n with
  | zero =>
    intro y hlen _
    obtain rfl : y = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    simp [badRankSet]
  | succ n ih =>
    intro y hlen hy
    by_cases hemp : (badRankSet Δ₀ Δ₁ y).Nonempty
    · set S := badRankSet Δ₀ Δ₁ y
      set kmin := S.min' hemp
      obtain ⟨m, _, hy1, hy2⟩ := list_pairwise_split hy (kmin : ℝ)
      have happ : y.take m ++ y.drop m = y := List.take_append_drop _ _
      set y₂ := y.drop m
      have hy₂ : y₂.Pairwise (· ≤ ·) := hy.sublist (List.drop_sublist _ _)
      have hy₂_pw : (y.take m ++ y₂).Pairwise (· ≤ ·) := by simpa only [happ] using hy
      have hsub_y₂ : ∀ k' ∈ S, kmin ≤ k' ∧ badRankPred Δ₀ Δ₁ y₂ k' := fun k' hk' => by
        have hk'1 : kmin ≤ k' := Finset.min'_le S k' hk'
        exact ⟨hk'1, (mem_badRankSet_iff hΔ₁.le hy₂).mp
          (mem_badRankSet_of_split hΔ₁.le hy₂_pw
            (fun z hz => (hy1 z hz).trans_le (Int.cast_le.mpr hk'1))
            (by simpa only [happ] using (mem_badRankSet_iff hΔ₁.le hy).mp hk'))⟩
      obtain ⟨a, ha_step⟩ := badRankSet_step_le_of_split hΔ₁ hΔ hy₂
        (hsub_y₂ kmin (Finset.min'_mem S hemp)).2 hy2
      have hstep := ha_step S hsub_y₂
      set ya : ℝ := y₂[a.val]
      set y₃ := y₂.drop (a.val + 1)
      have hy₃_len : y₃.length ≤ y.length - (a.val + 1) := by
        simp only [y₃, y₂, List.length_drop]; omega
      have hgt_card : ((S.filter fun k' : ℤ => ya < (k' : ℝ)).card : ℝ) ≤
          (y₃.length : ℝ) * (Δ₀ + 1) :=
        (Nat.cast_le.mpr (Finset.card_le_card hstep.2)).trans
          (ih y₃ (by omega) (hy₂.sublist (List.drop_sublist _ _)))
      have hsplit_card : (S.card : ℝ) = ((S.filter fun k' : ℤ => (k' : ℝ) ≤ ya).card : ℝ) +
          ((S.filter fun k' : ℤ => ya < (k' : ℝ)).card : ℝ) := by
        rw [← Nat.cast_add, show (S.filter fun k' : ℤ => ya < (k' : ℝ)) =
            S.filter fun k' : ℤ => ¬ (k' : ℝ) ≤ ya by simp only [not_le],
          Finset.card_filter_add_card_filter_not]
      have ha_le : a.val + 1 ≤ y.length := by
        have := a.isLt; simp only [y₂, List.length_drop] at this; omega
      have hy3_real : (y₃.length : ℝ) ≤ (y.length : ℝ) - ((a.val : ℝ) + 1) := by
        simpa only [Nat.cast_sub ha_le, Nat.cast_add, Nat.cast_one] using
          (Nat.cast_le (α := ℝ)).mpr hy₃_len
      have hgt_bound := hgt_card.trans (mul_le_mul_of_nonneg_right hy3_real (by linarith))
      linarith [hstep.1, hsplit_card]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

/-! ### Dyadic marginal-weight sorting and block-sum bounds -/

private def marginalWeight {Ω U : Type*} [Fintype Ω] [DecidableEq U] (ν : Ω → ℝ)
    (Q : Ω → Finset U) (u : U) : ℝ :=
  ∑ ρ : Ω, if u ∈ Q ρ then ν ρ else 0

private noncomputable def sortedDescList {U : Type*} (w : U → ℝ) (s : Finset U) : List U := by
  classical
  exact s.toList.mergeSort (fun u₁ u₂ => decide (w u₂ ≤ w u₁))

private theorem sortedDescList_spec {U : Type*} [DecidableEq U] (w : U → ℝ) (s : Finset U) :
    (sortedDescList w s).Perm s.toList ∧
      (sortedDescList w s).Nodup ∧
      (sortedDescList w s).toFinset = s ∧
      (sortedDescList w s).Pairwise (fun u₁ u₂ => w u₂ ≤ w u₁) := by
  classical
  have hperm : (sortedDescList w s).Perm s.toList := List.mergeSort_perm _ _
  have hnodup : (sortedDescList w s).Nodup := hperm.nodup_iff.mpr s.nodup_toList
  have hfin : (sortedDescList w s).toFinset = s := by
    ext u
    rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_toList]
  have hpw : (sortedDescList w s).Pairwise (fun u₁ u₂ => w u₂ ≤ w u₁) := by
    have h := List.pairwise_mergeSort (le := fun u₁ u₂ => decide (w u₂ ≤ w u₁))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h2.trans h1)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) s.toList
    exact h.imp fun hxy => by simpa only [decide_eq_true_eq] using hxy
  exact ⟨hperm, hnodup, hfin, hpw⟩

private theorem sum_marginalWeight_le {Ω U : Type*} [Fintype Ω] [Fintype U] [DecidableEq U]
    {ν : Ω → ℝ} (hν_nn : ∀ ρ, 0 ≤ ν ρ) (hν_sum : ∑ ρ, ν ρ = 1)
    {q : ℕ} {Q : Ω → Finset U} (hQ : ∀ ρ, (Q ρ).card ≤ q) :
    ∑ u : U, marginalWeight ν Q u ≤ (q : ℝ) := by
  classical
  simp only [marginalWeight]
  rw [Finset.sum_comm]
  calc ∑ ρ : Ω, ∑ u : U, (if u ∈ Q ρ then ν ρ else 0)
      = ∑ ρ : Ω, (Q ρ).card * ν ρ := Finset.sum_congr rfl fun ρ _ => by
        simp [Finset.sum_ite_mem]
    _ ≤ ∑ ρ : Ω, (q : ℝ) * ν ρ := Finset.sum_le_sum fun ρ _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hQ ρ)) (hν_nn ρ)
    _ = (q : ℝ) := by rw [← Finset.mul_sum, hν_sum, mul_one]

private def dyadicKernel {U : Type*} [DecidableEq U] (L : List U) (k : ℕ) : Finset U :=
  (L.take (2 ^ k - 1)).toFinset

private def dyadicBlockSum {U : Type*} (L : List U) (w : U → ℝ) (k : ℕ) : ℝ :=
  (((L.drop (2 ^ (k - 1) - 1)).take (2 ^ (k - 1))).map w).sum

private theorem card_dyadicKernel_add_one_le {U : Type*} [DecidableEq U] (L : List U) (k : ℕ) :
    (dyadicKernel L k).card + 1 ≤ 2 ^ k := by
  have h1 : (dyadicKernel L k).card ≤ (L.take (2 ^ k - 1)).length := List.toFinset_card_le _
  have h2 : (L.take (2 ^ k - 1)).length ≤ 2 ^ k - 1 := by
    rw [List.length_take]; exact Nat.min_le_left _ _
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

private theorem card_dyadicKernel_add_one_eq {U : Type*} [DecidableEq U] {L : List U}
    (hL : L.Nodup) {k : ℕ} (hk : 2 ^ k ≤ L.length) :
    (dyadicKernel L k).card + 1 = 2 ^ k := by
  rw [dyadicKernel, List.toFinset_card_of_nodup (hL.sublist (List.take_sublist _ _)),
    List.length_take, Nat.min_eq_left (by omega)]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

private theorem length_ge_of_notMem_dyadicKernel {U : Type*} [DecidableEq U] {L : List U}
    {u : U} (hu : u ∈ L) {k : ℕ} (hk : u ∉ dyadicKernel L k) :
    2 ^ k ≤ L.length := by
  by_contra hlt
  have hle : L.length ≤ 2 ^ k - 1 := by omega
  have htake : L.take (2 ^ k - 1) = L := List.take_of_length_le hle
  apply hk
  rw [dyadicKernel, htake, List.mem_toFinset]
  exact hu

private theorem sum_dyadicBlockSum_eq {U : Type*} (L : List U) (w : U → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, dyadicBlockSum L w k = ((L.take (2 ^ N - 1)).map w).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
    have hpow : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have hadd : 2 ^ (N + 1) - 1 = (2 ^ N - 1) + 2 ^ N := by
      rw [Nat.pow_succ, mul_two]; omega
    rw [hadd, List.take_add, List.map_append, List.sum_append]
    rfl

private theorem card_heavyScales_le {U : Type*} (L : List U) {w : U → ℝ} (hw_nn : ∀ u, 0 ≤ w u)
    {q M : ℕ} (hq : 1 ≤ q) (hsum : (L.map w).sum ≤ (q : ℝ)) :
    ((Finset.Icc 1 M).filter fun k => 1 < dyadicBlockSum L w k).card ≤ q - 1 := by
  set H := (Finset.Icc 1 M).filter fun k => 1 < dyadicBlockSum L w k
  have hsum_le : ∑ k ∈ H, dyadicBlockSum L w k ≤ ∑ k ∈ Finset.Icc 1 M, dyadicBlockSum L w k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
      List.sum_nonneg fun x hx => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact hw_nn u
  have htot : ∑ k ∈ Finset.Icc 1 M, dyadicBlockSum L w k ≤ (q : ℝ) := by
    rw [sum_dyadicBlockSum_eq]
    have hsub : (L.take (2 ^ M - 1) ++ L.drop (2 ^ M - 1)) = L := List.take_append_drop _ _
    have hdrop_nn : 0 ≤ ((L.drop (2 ^ M - 1)).map w).sum :=
      List.sum_nonneg fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact hw_nn u
    have hfull : ((L.take (2 ^ M - 1)).map w).sum + ((L.drop (2 ^ M - 1)).map w).sum =
        (L.map w).sum := by
      rw [← List.sum_append, ← List.map_append, hsub]
    linarith
  by_contra! hgt
  have hstrict : H.Nonempty := Finset.card_pos.mp (by omega)
  have hlt := Finset.sum_lt_sum_of_nonempty hstrict fun k hk => (Finset.mem_filter.mp hk).2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
  have hq_le : (q : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast (by omega : q ≤ H.card)
  linarith

private theorem marginalWeight_le_of_notMem_dyadicKernel {U : Type*} [DecidableEq U]
    {L : List U} {w : U → ℝ} (hL_pw : L.Pairwise fun u₁ u₂ => w u₂ ≤ w u₁)
    {k : ℕ} (hk : 1 ≤ k) (hB : dyadicBlockSum L w k ≤ 1) {u : U} (hu : u ∈ L)
    (huK : u ∉ dyadicKernel L k) :
    w u ≤ (2⁻¹ : ℝ) ^ (k - 1) := by
  have hlen : 2 ^ k ≤ L.length := length_ge_of_notMem_dyadicKernel hu huK
  obtain ⟨iu, hiu_lt, rfl⟩ := List.getElem_of_mem hu
  have hiu_ge : 2 ^ k - 1 ≤ iu := by
    by_contra hlt
    apply huK
    rw [dyadicKernel, List.mem_toFinset]
    exact List.mem_take_iff_getElem.mpr ⟨iu, by omega, rfl⟩
  let slice := (L.drop (2 ^ (k - 1) - 1)).take (2 ^ (k - 1))
  have hpow_k : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk_eq, Nat.pow_succ, mul_two]
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hslice_len : slice.length = 2 ^ (k - 1) := by
    simp only [slice, List.length_take, List.length_drop]
    omega
  have hslice_le : ∀ x ∈ slice.map w, w L[iu] ≤ x := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hv
    have hj_len : j < 2 ^ (k - 1) := by rw [hslice_len] at hj_lt; exact hj_lt
    have heq : slice[j] = L[2 ^ (k - 1) - 1 + j] := by
      simp only [slice, List.getElem_take, List.getElem_drop]
    have hidx_le : 2 ^ (k - 1) - 1 + j ≤ iu := by omega
    rw [heq]
    exact hL_pw.rel_get_of_le hidx_le
  have hmul_le : (slice.length : ℝ) * w L[iu] ≤ (slice.map w).sum := by
    simpa only [List.length_map, nsmul_eq_mul] using
      List.length_nsmul_le_sum (slice.map w) (w L[iu]) hslice_le
  have hbound : (2 : ℝ) ^ (k - 1) * w L[iu] ≤ 1 := by
    rw [hslice_len] at hmul_le
    exact_mod_cast hmul_le.trans hB
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := pow_pos two_pos _
  rw [inv_pow, inv_eq_one_div]
  exact (le_div_iff₀' h2pow).mpr hbound

/-! ### Subset-grouping bound on `jansonOverlap` -/

private theorem jansonOverlap_eq_fiberwise {Ω U : Type*} [Fintype Ω] [DecidableEq U]
    (ν : Ω → ℝ) (Q : Ω → Finset U) (p : ℝ) (K : Finset U) (ρ : Ω) :
    jansonOverlap ν Q p Finset.univ K ρ =
      ∑ T ∈ (Q ρ \ K).powerset.filter Finset.Nonempty, p⁻¹ ^ T.card *
        ∑ ρ' ∈ Finset.univ with (Q ρ' \ K) ∩ (Q ρ \ K) = T, ν ρ' := by
  classical
  set Pρ := Q ρ \ K
  set nonEmptySub := Pρ.powerset.filter Finset.Nonempty
  rw [jansonOverlap, ← Finset.sum_filter]
  have hmap : ∀ ρ' ∈ Finset.univ.filter (fun ρ' => ¬Disjoint (Q ρ' \ K) Pρ),
      (Q ρ' \ K) ∩ Pρ ∈ nonEmptySub := fun ρ' hρ' => by
    rw [Finset.mem_filter] at hρ'
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨inter_subset_right, Finset.not_disjoint_iff_nonempty_inter.mp hρ'.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mul_sum]
  have hcongr : (Finset.univ.filter (fun ρ' => ¬Disjoint (Q ρ' \ K) Pρ)).filter
      (fun ρ' => (Q ρ' \ K) ∩ Pρ = T) =
      Finset.univ.filter (fun ρ' => (Q ρ' \ K) ∩ Pρ = T) := by
    ext ρ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hEq
    rw [Finset.not_disjoint_iff_nonempty_inter, hEq]
    exact (Finset.mem_filter.mp hT).2
  rw [hcongr]
  refine Finset.sum_congr rfl fun ρ' hρ' => ?_
  rw [(Finset.mem_filter.mp hρ').2, mul_comm]

private theorem jansonOverlap_le_sum_sublist {Ω U : Type*} [Fintype Ω] [DecidableEq U]
    {ν : Ω → ℝ} (hν_nn : ∀ ρ, 0 ≤ ν ρ) (Q : Ω → Finset U) {p : ℝ} (hp : 0 < p)
    (K : Finset U) (ρ : Ω) (pList : List U) (hp_nodup : pList.Nodup)
    (hp_fin : pList.toFinset = Q ρ \ K) :
    jansonOverlap ν Q p Finset.univ K ρ ≤
      ∑ r : Fin pList.length,
        marginalWeight ν Q pList[r.val] * p⁻¹ * (1 + p⁻¹) ^ r.val := by
  classical
  by_cases hp_empty : pList = []
  · subst hp_empty
    simp [jansonOverlap, show Q ρ \ K = ∅ by simpa using hp_fin.symm]
  have hp_pos : 0 < pList.length := List.length_pos_of_ne_nil hp_empty
  set Pρ := Q ρ \ K
  set nonEmptySub := Pρ.powerset.filter Finset.Nonempty
  let idxSet (T : Finset U) : Finset (Fin pList.length) :=
    Finset.univ.filter fun r : Fin pList.length => pList.get r ∈ T
  have hidxSet_ne (T : Finset U) (hT : T ∈ nonEmptySub) : (idxSet T).Nonempty := by
    obtain ⟨u, huT⟩ := (Finset.mem_filter.mp hT).2
    have huP : u ∈ pList :=
      List.mem_toFinset.mp (hp_fin ▸ Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 huT)
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem huP
    exact ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huT⟩⟩
  let maxIdx (T : Finset U) : Fin pList.length :=
    if h : (idxSet T).Nonempty then (idxSet T).max' h else ⟨0, hp_pos⟩
  have hmaxIdx_mem (T : Finset U) (hT : T ∈ nonEmptySub) : pList.get (maxIdx T) ∈ T := by
    have hne := hidxSet_ne T hT
    rw [show maxIdx T = (idxSet T).max' hne from dite_eq_left hne]
    exact (Finset.mem_filter.mp ((idxSet T).max'_mem hne)).2
  have h1 : jansonOverlap ν Q p Finset.univ K ρ ≤
      ∑ T ∈ nonEmptySub, p⁻¹ ^ T.card * marginalWeight ν Q (pList.get (maxIdx T)) := by
    rw [jansonOverlap_eq_fiberwise]
    refine Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_
      (pow_nonneg (inv_nonneg.mpr hp.le) _)
    have hsubset : Finset.univ.filter (fun ρ' => (Q ρ' \ K) ∩ Pρ = T) ⊆
        Finset.univ.filter (fun ρ' => pList.get (maxIdx T) ∈ Q ρ') := fun ρ' hρ' => by
      rw [Finset.mem_filter] at hρ' ⊢
      have hTmem : pList.get (maxIdx T) ∈ (Q ρ' \ K) ∩ Pρ := hρ'.2.symm ▸ hmaxIdx_mem T hT
      exact ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hTmem).1).1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun ρ' _ _ => hν_nn ρ').trans_eq
      (by simp [marginalWeight, Finset.sum_filter])
  have hfib2 :
      (∑ T ∈ nonEmptySub, p⁻¹ ^ T.card * marginalWeight ν Q (pList.get (maxIdx T))) =
        ∑ r : Fin pList.length,
          marginalWeight ν Q (pList.get r) * ∑ T ∈ nonEmptySub with maxIdx T = r, p⁻¹ ^ T.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := nonEmptySub)
      (t := (Finset.univ : Finset (Fin pList.length))) (g := maxIdx)
      (fun _ _ => Finset.mem_univ _)
      (fun T => p⁻¹ ^ T.card * marginalWeight ν Q (pList.get (maxIdx T)))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2, mul_comm]
  refine h1.trans (hfib2.trans_le (Finset.sum_le_sum fun r _ => ?_))
  set ur := pList.get r
  have hmw : 0 ≤ marginalWeight ν Q ur :=
    Finset.sum_nonneg fun ρ' _ => by split_ifs; exacts [hν_nn ρ', le_rfl]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hmw
  let fiber := nonEmptySub.filter (fun T => maxIdx T = r)
  have hmem_r : ∀ T ∈ fiber, ur ∈ T := fun T hT => by
    have hT' := Finset.mem_filter.mp hT
    simpa only [ur, ← hT'.2] using hmaxIdx_mem T hT'.1
  have hrew : ∑ T ∈ fiber, p⁻¹ ^ T.card =
      p⁻¹ * ∑ T ∈ fiber, p⁻¹ ^ (T.erase ur).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT => by
      rw [← Finset.card_erase_add_one (hmem_r T hT), pow_succ']
  have hinj : Set.InjOn (fun T : Finset U => T.erase ur) fiber := fun T₁ hT₁ T₂ hT₂ hEq => by
    dsimp only at hEq
    rw [← Finset.insert_erase (hmem_r T₁ hT₁), ← Finset.insert_erase (hmem_r T₂ hT₂), hEq]
  have himage_sub : fiber.image (fun T => T.erase ur) ⊆
      (pList.take r.val).toFinset.powerset := fun T₀ hT₀ => by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT₀
    refine Finset.mem_powerset.mpr fun u hu => ?_
    rw [Finset.mem_erase] at hu
    have hT' := Finset.mem_filter.mp hT
    have huP : u ∈ pList :=
      List.mem_toFinset.mp (hp_fin ▸ Finset.mem_powerset.mp (Finset.mem_filter.mp hT'.1).1 hu.2)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huP
    have hne_idx : (⟨j, hj⟩ : Fin pList.length) ≠ r := fun h => hu.1 (by simp [ur, ← h])
    have hne := hidxSet_ne T hT'.1
    have hj_le : (⟨j, hj⟩ : Fin pList.length) ≤ r :=
      ((idxSet T).le_max' ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩)).trans_eq
        ((dite_eq_left hne).symm.trans hT'.2)
    have hj_lt : j < r.val := lt_of_le_of_ne hj_le (fun h => hne_idx (Fin.ext h))
    exact List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩)
  have hcard_take : (pList.take r.val).toFinset.card = r.val := by
    rw [List.toFinset_card_of_nodup (hp_nodup.sublist (List.take_sublist _ _)), List.length_take,
      Nat.min_eq_left r.isLt.le]
  have hsum_pow : (∑ T₀ ∈ (pList.take r.val).toFinset.powerset, p⁻¹ ^ T₀.card) =
      (1 + p⁻¹) ^ r.val := by
    simpa only [one_pow, mul_one, add_comm, hcard_take] using
      Finset.sum_pow_mul_eq_add_pow p⁻¹ (1 : ℝ) (pList.take r.val).toFinset
  rw [← hsum_pow, hrew, ← Finset.sum_image (f := fun T₀ : Finset U => p⁻¹ ^ T₀.card) hinj]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg himage_sub fun _ _ _ =>
      pow_nonneg (inv_nonneg.mpr hp.le) _)
    (inv_nonneg.mpr hp.le)

/-! ### Main dyadic heavy-block theorem -/

private theorem logb_sixteen_div_gt_four {q : ℕ} (hq : 1 ≤ q) {α β p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    4 < (q : ℝ) / α * Real.logb 2 (16 / (β * p)) := by
  have hbp : 0 < β * p := mul_pos hβ0 hp0
  have h16 : (16 : ℝ) ≤ 16 / (β * p) :=
    (le_div_iff₀ hbp).mpr
      (mul_le_of_le_one_right (by norm_num) ((mul_le_of_le_one_left hp0.le hβ1).trans hp1))
  have hlog : 4 ≤ Real.logb 2 (16 / (β * p)) :=
    (Real.le_logb_iff_rpow_le one_lt_two (div_pos (by norm_num) hbp)).mpr
      ((show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num).trans_le h16)
  have hqa : 1 < (q : ℝ) / α := (one_lt_div hα0).mpr (by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  calc (4 : ℝ) < (q : ℝ) / α * 4 := by linarith
    _ ≤ (q : ℝ) / α * Real.logb 2 (16 / (β * p)) := mul_le_mul_of_nonneg_left hlog (by linarith)

private theorem sum_inv_two_pow_eq (n : ℕ) :
    ∑ r : Fin n, (2⁻¹ : ℝ) ^ (r.val + 1) = 1 - (2⁻¹ : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have hcs : ∑ r : Fin n, (2⁻¹ : ℝ) ^ ((Fin.castSucc r).val + 1) = 1 - (2⁻¹ : ℝ) ^ n := by
      simpa only [Fin.val_castSucc] using ih
    rw [hcs, pow_succ]
    ring

private theorem rank_filter_list {U : Type*} (qList : List U)
    (P : U → Bool) (a : Fin qList.length) (hPa : P qList[a.val] = true) :
    ∃ r : Fin (qList.filter P).length,
      (qList.filter P)[r.val] = qList[a.val] ∧
      r.val + 1 = (qList.take (a.val + 1)).countP P := by
  have happ : qList.take a.val ++ qList[a.val] :: qList.drop (a.val + 1) = qList := by
    rw [List.getElem_cons_drop a.isLt, List.take_append_drop]
  have hfilt : qList.filter P =
      (qList.take a.val).filter P ++ [qList[a.val]] ++ (qList.drop (a.val + 1)).filter P := by
    conv_lhs => rw [← happ]
    rw [List.filter_append, List.filter_cons_of_pos hPa]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hlen : ((qList.take a.val).filter P).length < (qList.filter P).length := by
    rw [hfilt]; simp
  refine ⟨⟨((qList.take a.val).filter P).length, hlen⟩, ?_, ?_⟩
  · simp only [hfilt, List.append_assoc]
    rw [List.getElem_append_right le_rfl]
    simp
  · have htake : qList.take (a.val + 1) = qList.take a.val ++ [qList[a.val]] :=
      List.take_succ_eq_append_getElem a.isLt
    rw [htake, List.countP_append, List.countP_singleton, hPa, List.countP_eq_length_filter]
    simp

private theorem logb_rearr_violator {wval β p : ℝ} {k r : ℕ}
    (hβ0 : 0 < β) (hp0 : 0 < p)
    (hr_gt : (β / (2 : ℝ) ^ k) * (2⁻¹ : ℝ) ^ (r + 1) < wval * p⁻¹ * (1 + p⁻¹) ^ r) :
    -Real.logb 2 wval < ((k : ℤ) - 1 : ℝ) + Real.logb 2 (4 / (β * p)) +
      (r : ℝ) * Real.logb 2 (2 + 2 / p) := by
  have h1p : 0 < 1 + p⁻¹ := add_pos one_pos (inv_pos.mpr hp0)
  have hlhs_pos : 0 < (β / (2 : ℝ) ^ k) * (2⁻¹ : ℝ) ^ (r + 1) :=
    mul_pos (div_pos hβ0 (pow_pos two_pos k)) (pow_pos (inv_pos.mpr two_pos) _)
  have hw_pos : 0 < wval :=
    pos_of_mul_pos_left (pos_of_mul_pos_left (hlhs_pos.trans hr_gt) (pow_nonneg h1p.le r))
      (inv_nonneg.mpr hp0.le)
  have hlog := Real.logb_lt_logb one_lt_two hlhs_pos hr_gt
  rw [Real.logb_mul (div_pos hβ0 (pow_pos two_pos k)).ne' (pow_pos (inv_pos.mpr two_pos) _).ne',
    Real.logb_div hβ0.ne' (pow_pos two_pos k).ne',
    Real.logb_pow, Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one one_lt_two,
    Real.logb_mul (mul_pos hw_pos (inv_pos.mpr hp0)).ne' (pow_pos h1p r).ne',
    Real.logb_mul hw_pos.ne' (inv_pos.mpr hp0).ne', Real.logb_inv, Real.logb_pow] at hlog
  have hlog4 : Real.logb 2 (4 / (β * p)) = 2 - Real.logb 2 β - Real.logb 2 p := by
    rw [Real.logb_div (by norm_num) (mul_pos hβ0 hp0).ne',
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, Real.logb_mul hβ0.ne' hp0.ne']
    norm_num
    ring
  have hlog2p : Real.logb 2 (2 + 2 / p) = 1 + Real.logb 2 (1 + p⁻¹) := by
    rw [show 2 + 2 / p = 2 * (1 + p⁻¹) by rw [mul_add, mul_one, ← div_eq_mul_inv],
      Real.logb_mul two_ne_zero h1p.ne', Real.logb_self_eq_one one_lt_two]
  rw [hlog4, hlog2p]
  push_cast at hlog ⊢
  linarith

private theorem marginalWeight_pos_of_mem {Ω U : Type*} [Fintype Ω] [DecidableEq U]
    {ν : Ω → ℝ} (hν_nn : ∀ ρ, 0 ≤ ν ρ) (Q : Ω → Finset U) {ρ : Ω} (hρ_pos : 0 < ν ρ)
    {u : U} (hu : u ∈ Q ρ) : 0 < marginalWeight ν Q u := by
  have h1 : (if u ∈ Q ρ then ν ρ else 0) ≤ marginalWeight ν Q u :=
    Finset.single_le_sum (f := fun ρ' => if u ∈ Q ρ' then ν ρ' else 0)
      (fun ρ' _ => by split_ifs; exacts [hν_nn ρ', le_rfl]) (Finset.mem_univ ρ)
  have h2 : (if u ∈ Q ρ then ν ρ else 0) = ν ρ := by simp only [hu, ↓reduceIte]
  exact hρ_pos.trans_le (h2 ▸ h1)

private theorem negLogb_marginalWeight_pairwise {Ω U : Type*} [Fintype Ω] [DecidableEq U]
    {ν : Ω → ℝ} (hν_nn : ∀ ρ, 0 ≤ ν ρ) (Q : Ω → Finset U) {ρ : Ω} (hρ_pos : 0 < ν ρ)
    (qList : List U)
    (hq_pw : qList.Pairwise fun u₁ u₂ => marginalWeight ν Q u₂ ≤ marginalWeight ν Q u₁)
    (hq_fin : qList.toFinset = Q ρ) :
    (qList.map fun u => -Real.logb 2 (marginalWeight ν Q u)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  refine hq_pw.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hle => ?_
  rw [← List.mem_toFinset, hq_fin] at hu₁ hu₂
  exact neg_le_neg (Real.logb_le_logb_of_le one_lt_two
    (marginalWeight_pos_of_mem hν_nn Q hρ_pos hu₂) hle)

private theorem exists_rank_of_violator {Ω U : Type*} [Fintype Ω] [DecidableEq U]
    {ν : Ω → ℝ} (hν_nn : ∀ ρ, 0 ≤ ν ρ) (Q : Ω → Finset U)
    {β p : ℝ} (hβ0 : 0 < β) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (uList : List U) (hu_nodup : uList.Nodup) (hu_mem : ∀ u, u ∈ uList)
    (hu_pw : uList.Pairwise fun u₁ u₂ => marginalWeight ν Q u₂ ≤ marginalWeight ν Q u₁)
    {ρ : Ω} (qList : List U) (hq_nodup : qList.Nodup)
    (hq_pw : qList.Pairwise fun u₁ u₂ => marginalWeight ν Q u₂ ≤ marginalWeight ν Q u₁)
    (hq_fin : qList.toFinset = Q ρ) (hρ_pos : 0 < ν ρ)
    {k : ℕ} (hk : 1 ≤ k) (hB : dyadicBlockSum uList (marginalWeight ν Q) k ≤ 1)
    (hviol : β / ((dyadicKernel uList k).card + 1 : ℝ) <
      jansonOverlap ν Q p Finset.univ (dyadicKernel uList k) ρ) :
    ((k : ℤ) - 1) ∈ badRankSet (Real.logb 2 (4 / (β * p))) (Real.logb 2 (2 + 2 / p))
      (qList.map fun u => -Real.logb 2 (marginalWeight ν Q u)) := by
  classical
  let w := marginalWeight ν Q
  let K := dyadicKernel uList k
  let P : U → Bool := fun u => decide (u ∉ K)
  let pList := qList.filter P
  have hp_nodup : pList.Nodup := hq_nodup.filter P
  have hp_fin : pList.toFinset = Q ρ \ K := by ext u; simp [pList, P, hq_fin]
  have hPne : (Q ρ \ K).Nonempty := by
    by_contra hemp
    have hemp' : Q ρ \ K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have h0 : jansonOverlap ν Q p Finset.univ K ρ = 0 := by simp [jansonOverlap, hemp']
    rw [h0] at hviol
    linarith [div_nonneg hβ0.le (add_nonneg (Nat.cast_nonneg K.card) zero_le_one)]
  obtain ⟨u₀, hu₀⟩ := hPne
  have hKcard : (K.card + 1 : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast card_dyadicKernel_add_one_eq hu_nodup
      (length_ge_of_notMem_dyadicKernel (hu_mem u₀) (Finset.mem_sdiff.mp hu₀).2)
  have hsum_gt : β / (2 : ℝ) ^ k <
      ∑ r : Fin pList.length, w pList[r.val] * p⁻¹ * (1 + p⁻¹) ^ r.val := by
    rw [hKcard] at hviol
    exact hviol.trans_le (jansonOverlap_le_sum_sublist hν_nn Q hp0 K ρ pList hp_nodup hp_fin)
  have hterm_exists : ∃ r : Fin pList.length,
      (β / (2 : ℝ) ^ k) * (2⁻¹ : ℝ) ^ (r.val + 1) <
        w pList[r.val] * p⁻¹ * (1 + p⁻¹) ^ r.val := by
    by_contra! hle
    have h1 : ∑ r : Fin pList.length, w pList[r.val] * p⁻¹ * (1 + p⁻¹) ^ r.val ≤
        (β / (2 : ℝ) ^ k) * ∑ r : Fin pList.length, (2⁻¹ : ℝ) ^ (r.val + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ => hle r
    have hlt1 : ∑ r : Fin pList.length, (2⁻¹ : ℝ) ^ (r.val + 1) < 1 := by
      rw [sum_inv_two_pow_eq]
      linarith [pow_pos (inv_pos.mpr (two_pos (α := ℝ))) pList.length]
    have h2 := mul_lt_mul_of_pos_left hlt1 (div_pos hβ0 (pow_pos two_pos k))
    linarith
  obtain ⟨r, hr_gt⟩ := hterm_exists
  have hw_pos : ∀ u ∈ Q ρ, 0 < w u := fun u hu => marginalWeight_pos_of_mem hν_nn Q hρ_pos hu
  have hvr_mem : pList[r.val] ∈ Q ρ := by
    have h1 := List.getElem_mem r.isLt
    rw [← List.mem_toFinset, hp_fin] at h1
    exact (Finset.mem_sdiff.mp h1).1
  obtain ⟨a, ha_lt, ha_eq⟩ := List.getElem_of_mem ((List.mem_toFinset.mp (hq_fin ▸ hvr_mem)))
  have ha_filter : P qList[a] = true := by
    have h1 := List.getElem_mem r.isLt
    rw [← ha_eq] at h1
    exact (List.mem_filter.mp h1).2
  obtain ⟨r', hr'_eq, hr'_cnt⟩ := rank_filter_list qList P ⟨a, ha_lt⟩ ha_filter
  dsimp only at hr'_cnt
  have hr_eq : r = r' := Fin.ext (hp_nodup.getElem_inj.mp (by rw [hr'_eq, ha_eq]))
  subst hr_eq
  have hlog_gt := logb_rearr_violator hβ0 hp0 hr_gt
  let xList := qList.map fun u => -Real.logb 2 (w u)
  have hx_pw : xList.Pairwise (· ≤ ·) :=
    negLogb_marginalWeight_pairwise hν_nn Q hρ_pos qList hq_pw hq_fin
  have h2p : 2 ≤ 2 / p := (le_div_iff₀ hp0).mpr (mul_le_of_le_one_right zero_le_two hp1)
  have hΔ₁ : 0 ≤ Real.logb 2 (2 + 2 / p) := Real.logb_nonneg one_lt_two (by linarith)
  let k' : ℤ := (k : ℤ) - 1
  have hk_nat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hk_int : (k' : ℝ) = (k : ℝ) - 1 := by
    simp only [k', Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have hneg_logb {x : ℝ} (hx : 0 < x) (hle : x ≤ (2⁻¹ : ℝ) ^ (k - 1)) :
      (k' : ℝ) ≤ -Real.logb 2 x := by
    have h1 := Real.logb_le_logb_of_le one_lt_two hx hle
    rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one one_lt_two, mul_neg_one, hk_nat] at h1
    linarith
  change k' ∈ badRankSet (Real.logb 2 (4 / (β * p))) (Real.logb 2 (2 + 2 / p)) xList
  rw [mem_badRankSet_iff hΔ₁ hx_pw]
  refine ⟨⟨a, by simpa [xList] using ha_lt⟩, ?_, ?_⟩
  · have hle_w := marginalWeight_le_of_notMem_dyadicKernel hu_pw hk hB (hu_mem _)
      (by simpa [P] using ha_filter)
    rw [List.getElem_map]
    exact hneg_logb (hw_pos _ (ha_eq ▸ hvr_mem)) hle_w
  · have hcnt_le : (qList.take (a + 1)).countP P ≤
        (xList.take (a + 1)).countP (fun z => decide ((k' : ℝ) ≤ z)) := by
      have htake : xList.take (a + 1) = (qList.take (a + 1)).map (fun u => -Real.logb 2 (w u)) :=
        (List.map_take).symm
      rw [htake, List.countP_map]
      refine List.countP_mono_left fun u hu hPu => ?_
      simp only [Function.comp_apply, decide_eq_true_eq]
      have hle_w := marginalWeight_le_of_notMem_dyadicKernel hu_pw hk hB (hu_mem u)
        (by simpa [P] using hPu)
      have huQ : u ∈ Q ρ := by
        rw [← hq_fin, List.mem_toFinset]; exact List.mem_of_mem_take hu
      exact hneg_logb (hw_pos u huQ) hle_w
    have hr_le : (r.val : ℝ) ≤
        ((xList.take (a + 1)).countP (fun z => decide ((k' : ℝ) ≤ z)) : ℝ) - 1 := by
      have hnat : ((r.val + 1 : ℕ) : ℝ) ≤
          ((xList.take (a + 1)).countP (fun z => decide ((k' : ℝ) ≤ z)) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      rw [Nat.cast_add, Nat.cast_one] at hnat
      linarith
    have hmul_le := mul_le_mul_of_nonneg_right hr_le hΔ₁
    dsimp only
    rw [List.getElem_map, ha_eq]
    rw [Int.cast_natCast] at hlog_gt
    linarith

private theorem violator_scales_card_lt {Ω U : Type*} [Fintype Ω] [DecidableEq U]
    {ν : Ω → ℝ} (hν_nn : ∀ ρ, 0 ≤ ν ρ) (Q : Ω → Finset U)
    {q : ℕ} (hq : 1 ≤ q) (hQ : ∀ ρ, (Q ρ).card ≤ q) {α β p : ℝ} (hα0 : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) (uList : List U)
    (hu_nodup : uList.Nodup) (hu_mem : ∀ u, u ∈ uList)
    (hu_pw : uList.Pairwise fun u₁ u₂ => marginalWeight ν Q u₂ ≤ marginalWeight ν Q u₁)
    {L : ℕ} (hL_bound : (q : ℝ) / α * Real.logb 2 (16 / (β * p)) ≤ L)
    (H : Finset ℕ) (hH_card : H.card ≤ q - 1)
    (hH_def : ∀ k ∈ Finset.Icc 1 L, k ∉ H → dyadicBlockSum uList (marginalWeight ν Q) k ≤ 1)
    {ρ : Ω} (hρ_pos : 0 < ν ρ) :
    (((Finset.Icc 1 L).filter fun k =>
        β / ((dyadicKernel uList k).card + 1 : ℝ) <
          jansonOverlap ν Q p Finset.univ (dyadicKernel uList k) ρ).card : ℝ) < α * L := by
  classical
  let w := marginalWeight ν Q
  let V := (Finset.Icc 1 L).filter fun k =>
    β / ((dyadicKernel uList k).card + 1 : ℝ) <
      jansonOverlap ν Q p Finset.univ (dyadicKernel uList k) ρ
  obtain ⟨hq_perm, hq_nodup, hq_toFinset, hq_pw⟩ := sortedDescList_spec w (Q ρ)
  let qList := sortedDescList w (Q ρ)
  set Δ₀ := Real.logb 2 (4 / (β * p))
  set Δ₁ := Real.logb 2 (2 + 2 / p)
  have hbp : 0 < β * p := mul_pos hβ0 hp0
  have h2p : 2 ≤ 2 / p := (le_div_iff₀ hp0).mpr (mul_le_of_le_one_right zero_le_two hp1)
  have hΔ₁_pos : 0 < Δ₁ := Real.logb_pos one_lt_two (by linarith)
  have hΔ_le : Δ₁ ≤ Δ₀ + 1 := by
    have h8bp : 2 + 2 / p ≤ 2 * (4 / (β * p)) := by
      rw [← mul_div_assoc, le_div_iff₀ hbp]
      have hmul : (2 + 2 / p) * (β * p) = (2 * p + 2) * β := by
        rw [add_mul, mul_left_comm (2 / p) β p, div_mul_cancel₀ _ hp0.ne']
        ring
      rw [hmul]
      exact (mul_le_mul_of_nonneg_right (by linarith : 2 * p + 2 ≤ 4) hβ0.le).trans (by linarith)
    calc Δ₁ ≤ Real.logb 2 (2 * (4 / (β * p))) :=
          Real.logb_le_logb_of_le one_lt_two (by linarith) h8bp
      _ = Δ₀ + 1 := by
          rw [Real.logb_mul two_ne_zero (div_pos (by norm_num) hbp).ne',
            Real.logb_self_eq_one one_lt_two, add_comm]
  let xList := qList.map fun u => -Real.logb 2 (w u)
  have hx_pw : xList.Pairwise (· ≤ ·) :=
    negLogb_marginalWeight_pairwise hν_nn Q hρ_pos qList hq_pw hq_toFinset
  have hbad_card := card_badRankSet_le hΔ₁_pos hΔ_le xList.length xList le_rfl hx_pw
  have hxlen : xList.length = (Q ρ).card := by
    rw [List.length_map, hq_perm.length_eq, Finset.length_toList]
  have hVH : (V \ H).card ≤ (badRankSet Δ₀ Δ₁ xList).card := by
    refine Finset.card_le_card_of_injOn (fun k => (k : ℤ) - 1) (fun k hk => ?_)
      (fun a _ b _ h => ?_)
    · rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hk
      exact exists_rank_of_violator hν_nn Q hβ0 hp0 hp1 uList hu_nodup hu_mem
        hu_pw qList hq_nodup hq_pw hq_toFinset hρ_pos (Finset.mem_Icc.mp hk.1.1).1
        (hH_def k hk.1.1 hk.2) hk.1.2
    · have hab : (a : ℤ) = (b : ℤ) := by linarith
      exact Int.ofNat.inj hab
  have hV_le : V.card ≤ (V \ H).card + H.card := Finset.card_le_card_sdiff_add_card
  have hV_real : (V.card : ℝ) ≤ (q - 1 : ℝ) + (q : ℝ) * (Δ₀ + 1) := by
    have h1 : (V.card : ℝ) ≤ ((badRankSet Δ₀ Δ₁ xList).card : ℝ) + (H.card : ℝ) := by
      exact_mod_cast hV_le.trans (Nat.add_le_add_right hVH _)
    have h2 : (H.card : ℝ) ≤ (q : ℝ) - 1 := by
      simpa only [Nat.cast_sub hq, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hH_card
    have h4 := hbad_card.trans (mul_le_mul_of_nonneg_right
      (show (xList.length : ℝ) ≤ q by exact_mod_cast hxlen ▸ hQ ρ) (by linarith))
    linarith
  have h16 : (q : ℝ) * (Δ₀ + 1) + (q : ℝ) = (q : ℝ) * Real.logb 2 (16 / (β * p)) := by
    have hlog16 : Real.logb 2 (16 / (β * p)) = 2 + Δ₀ := by
      rw [show 16 / (β * p) = (2 : ℝ) ^ (2 : ℕ) * (4 / (β * p)) by ring,
        Real.logb_mul (by norm_num) (div_pos (by norm_num) hbp).ne',
        Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      dsimp only [Δ₀]
      norm_num
    rw [hlog16]; ring
  have hL : (q : ℝ) * Real.logb 2 (16 / (β * p)) ≤ α * L := by
    have hmul := mul_le_mul_of_nonneg_left hL_bound hα0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hα0.ne'] at hmul
  linarith

/-- **Dyadic heavy-block kernel and overlap guarantee**: for any finite probability distribution
`ν` on `Ω`, query sets `Q_ρ ⊆ U` of size at most `q ≥ 1`, and `α ∈ (0, 1)`, `β ∈ (0, 1]`,
`p ∈ (0, 1]`, there exist `K ⊆ U` and `D ⊆ Ω` with `ν(D) > 1 - α`,
`|K| + 1 ≤ 2 (16 / (β p)) ^ (q / α) ≤ (32 / (β p)) ^ (q / α)`, and
`Φ_{D, K}(ρ) ≤ Φ_{Ω, K}(ρ) ≤ β / (|K| + 1)` for all `ρ ∈ D`. -/
theorem exists_heavyBlock_kernel_jansonOverlap {Ω U : Type*} [Fintype Ω] [Finite U]
    [DecidableEq U] (ν : Ω → ℝ) (hν_nn : ∀ ρ, 0 ≤ ν ρ) (hν_sum : ∑ ρ, ν ρ = 1)
    {q : ℕ} (hq : 1 ≤ q) (Q : Ω → Finset U) (hQ : ∀ ρ, (Q ρ).card ≤ q)
    {α β p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ (K : Finset U) (D : Finset Ω),
      1 - α < ∑ ρ ∈ D, ν ρ ∧
      (K.card + 1 : ℝ) ≤ 2 * (16 / (β * p)) ^ ((q : ℝ) / α) ∧
      (K.card + 1 : ℝ) ≤ (32 / (β * p)) ^ ((q : ℝ) / α) ∧
      ∀ ρ ∈ D, jansonOverlap ν Q p D K ρ ≤ jansonOverlap ν Q p Finset.univ K ρ ∧
        jansonOverlap ν Q p Finset.univ K ρ ≤ β / (K.card + 1 : ℝ) := by
  classical
  let := Fintype.ofFinite U
  let w := marginalWeight ν Q
  obtain ⟨hu_perm, hu_nodup, _, hu_pw⟩ := sortedDescList_spec w (Finset.univ : Finset U)
  let uList := sortedDescList w (Finset.univ : Finset U)
  have hu_mem : ∀ u, u ∈ uList := fun u => by simp [uList, hu_perm.mem_iff]
  have hw_nn : ∀ u, 0 ≤ w u := fun u =>
    Finset.sum_nonneg fun ρ _ => by split_ifs; exacts [hν_nn ρ, le_rfl]
  have hu_sum : (uList.map w).sum ≤ (q : ℝ) := by
    rw [show uList = sortedDescList w Finset.univ from rfl, (hu_perm.map w).sum_eq]
    simpa only [Finset.sum_map_toList] using sum_marginalWeight_le hν_nn hν_sum hQ
  set L : ℕ := Nat.ceil ((q : ℝ) / α * Real.logb 2 (16 / (β * p)))
  have hgt4 := logb_sixteen_div_gt_four hq hα0 hα1 hβ0 hβ1 hp0 hp1
  have hL_bound : (q : ℝ) / α * Real.logb 2 (16 / (β * p)) ≤ L := Nat.le_ceil _
  let H := (Finset.Icc 1 L).filter fun k => 1 < dyadicBlockSum uList w k
  have hH_card : H.card ≤ q - 1 := card_heavyScales_le uList hw_nn hq hu_sum
  have hH_def : ∀ k ∈ Finset.Icc 1 L, k ∉ H → dyadicBlockSum uList w k ≤ 1 := fun k hk hkH =>
    not_lt.mp fun hgt => hkH (Finset.mem_filter.mpr ⟨hk, hgt⟩)
  let viol (k : ℕ) : Finset Ω := Finset.univ.filter fun ρ =>
    β / ((dyadicKernel uList k).card + 1 : ℝ) <
      jansonOverlap ν Q p Finset.univ (dyadicKernel uList k) ρ
  have havg : ∑ k ∈ Finset.Icc 1 L, ∑ ρ ∈ viol k, ν ρ < α * L := by
    have hswap : (∑ k ∈ Finset.Icc 1 L, ∑ ρ ∈ viol k, ν ρ) =
        ∑ ρ : Ω, ν ρ * (((Finset.Icc 1 L).filter fun k =>
          β / ((dyadicKernel uList k).card + 1 : ℝ) <
            jansonOverlap ν Q p Finset.univ (dyadicKernel uList k) ρ).card : ℝ) := by
      simp only [viol, Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => by simp [Finset.sum_ite, mul_comm]
    rw [hswap]
    have hΩ_ne : ∃ ρ₀ : Ω, 0 < ν ρ₀ := by
      by_contra! hle
      linarith [Finset.sum_eq_zero (s := (Finset.univ : Finset Ω)) fun ρ _ =>
        le_antisymm (hle ρ) (hν_nn ρ)]
    obtain ⟨ρ₀, hρ₀_pos⟩ := hΩ_ne
    have hlt_ρ {ρ : Ω} (hρ : 0 < ν ρ) := violator_scales_card_lt hν_nn Q hq hQ hα0 hβ0 hβ1 hp0
      hp1 uList hu_nodup hu_mem hu_pw hL_bound H hH_card hH_def hρ
    have hsum_lt :
        (∑ ρ : Ω, ν ρ * (((Finset.Icc 1 L).filter fun k =>
          β / ((dyadicKernel uList k).card + 1 : ℝ) <
            jansonOverlap ν Q p Finset.univ (dyadicKernel uList k) ρ).card : ℝ)) <
        ∑ ρ : Ω, ν ρ * (α * L) :=
      Finset.sum_lt_sum (fun ρ _ => by
        by_cases hρ : 0 < ν ρ
        · exact mul_le_mul_of_nonneg_left (hlt_ρ hρ).le hρ.le
        · rw [le_antisymm (not_lt.mp hρ) (hν_nn ρ), zero_mul, zero_mul])
      ⟨ρ₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt_ρ hρ₀_pos) hρ₀_pos⟩
    rwa [← Finset.sum_mul, hν_sum, one_mul] at hsum_lt
  have hex_k : ∃ k ∈ Finset.Icc 1 L, ∑ ρ ∈ viol k, ν ρ < α := by
    by_contra! hge
    have hsum_ge : α * L ≤ ∑ k ∈ Finset.Icc 1 L, ∑ ρ ∈ viol k, ν ρ :=
      (by simp [Finset.sum_const, Nat.card_Icc, mul_comm] : α * L = ∑ _k ∈ Finset.Icc 1 L, α) ▸
        Finset.sum_le_sum hge
    linarith
  obtain ⟨k, hk_mem, hk_lt⟩ := hex_k
  let K := dyadicKernel uList k
  let D := Finset.univ.filter fun ρ => jansonOverlap ν Q p Finset.univ K ρ ≤ β / (K.card + 1 : ℝ)
  have h16pos : 0 < 16 / (β * p) := div_pos (by norm_num) (mul_pos hβ0 hp0)
  have h2L : (K.card + 1 : ℝ) ≤ 2 * (16 / (β * p)) ^ ((q : ℝ) / α) := by
    have hkL : k ≤ L := (Finset.mem_Icc.mp hk_mem).2
    have hpow_le : (K.card + 1 : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (card_dyadicKernel_add_one_le uList k).trans
        (Nat.pow_le_pow_right (by norm_num) hkL)
    have hL_lt : (L : ℝ) < (q : ℝ) / α * Real.logb 2 (16 / (β * p)) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    calc (K.card + 1 : ℝ) ≤ (2 : ℝ) ^ (L : ℝ) := by rwa [Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((q : ℝ) / α * Real.logb 2 (16 / (β * p)) + 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hL_lt.le
      _ = 2 * ((2 : ℝ) ^ Real.logb 2 (16 / (β * p))) ^ ((q : ℝ) / α) := by
          rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm ((q : ℝ) / α),
            Real.rpow_mul two_pos.le, mul_comm]
      _ = 2 * (16 / (β * p)) ^ ((q : ℝ) / α) := by
          rw [Real.rpow_logb two_pos one_lt_two.ne' h16pos]
  have h32 : (K.card + 1 : ℝ) ≤ (32 / (β * p)) ^ ((q : ℝ) / α) := by
    have hqa : 1 < (q : ℝ) / α := (one_lt_div hα0).mpr (by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith)
    calc (K.card + 1 : ℝ) ≤ 2 * (16 / (β * p)) ^ ((q : ℝ) / α) := h2L
      _ ≤ (2 : ℝ) ^ ((q : ℝ) / α) * (16 / (β * p)) ^ ((q : ℝ) / α) :=
          mul_le_mul_of_nonneg_right
            (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hqa.le)
            (Real.rpow_nonneg h16pos.le _)
      _ = (32 / (β * p)) ^ ((q : ℝ) / α) := by
          rw [← Real.mul_rpow two_pos.le h16pos.le]
          congr 1
          ring
  refine ⟨K, D, ?_, h2L, h32, fun ρ hρ =>
    ⟨jansonOverlap_le_of_subset hν_nn Q hp0.le (Finset.subset_univ _) K ρ,
      (Finset.mem_filter.mp hρ).2⟩⟩
  have hunion := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ρ : Ω => jansonOverlap ν Q p Finset.univ K ρ ≤ β / (K.card + 1 : ℝ)) ν
  simp only [not_le] at hunion
  linarith [show ∑ ρ ∈ D, ν ρ + ∑ ρ ∈ viol k, ν ρ = 1 from by
    simpa only [D, viol, K, hν_sum] using hunion]

end Cslib.Code
