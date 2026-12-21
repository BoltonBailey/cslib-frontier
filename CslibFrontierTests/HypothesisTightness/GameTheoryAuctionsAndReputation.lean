/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.Market.BalancedFlow.TightSetSearch
public import CslibFrontier.GameTheory.Mechanism.Online.SecretaryAuction.Competitive
public import CslibFrontier.GameTheory.Reputation.PeerPrediction
public import CslibFrontier.GameTheory.Reputation.RankingSystems
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hypothesis-Tightness Counterexamples: Online Auctions, Balanced Flow, and Reputation

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of
flagship game-theoretic theorems in `SecretaryAuction/Competitive`, `BalancedFlow/TightSetSearch`,
`PeerPrediction`, `RankingSystems`, and `Sybilproof` (while keeping all remaining hypotheses
intact) makes the conclusion strictly `False`.

## Mapping from flagship theorems to counterexamples

* `Cslib.GameTheory.OnlineMechanism`:
  * `expectedWelfare_ge`: drop `hv_mono : StrictMono v`
    (`secretary_expectedWelfare_drop_strictMono_v`, `N = 6`, `k = 3`).
  * `expectedWelfare_floor_ge`: drop `hv_mono : StrictMono v`
    (`secretary_expectedWelfare_floor_drop_strictMono_v`, `N = 9`).
  * `binomialExpectedWelfare_ge`: drop `hv_mono : StrictMono v`
    (`secretary_binomialExpectedWelfare_drop_strictMono_v`, `N = 9`).
  * `expectedRevenue_ge`:
    * drop `h2k : 2 * k ≤ N + 1`: `secretary_expectedRevenue_drop_two_mul_k_le` (`N = 2`, `k = 4`).
    * drop `hv_mono : StrictMono v`: `secretary_expectedRevenue_drop_strictMono_v`
      (`N = 3`, `k = 2`).
* `Cslib.GameTheory.Market.LinearFisherMarket`:
  * `minCut_scaledSubnetwork_of_le_minTightRatio`: drop `hx : x ≤ M.minTightRatio p A hA`
    (`tightSet_minCut_drop_le_minTightRatio`).
  * `not_minCut_and_subset_of_minTightRatio_lt`: drop `hx : M.minTightRatio p A hA < x`
    (`tightSet_not_minCut_drop_minTightRatio_lt`).
  * `ssubset_of_minCut_at_avgRatio`:
    * drop `hx : M.minTightRatio p A hA < avgRatio`: `tightSet_ssubset_avgRatio_drop_lt`.
    * drop `hXmin`: `tightSet_ssubset_avgRatio_drop_isMinCut`.
* `Cslib.GameTheory.Reputation.PeerPredictionModel`:
  * `truthful_isStrictBayesNash_logPeerTransfer`:
    * drop `hr : ∀ i, r i ≠ i`: `peerPred_truthful_drop_no_self_ref`.
    * drop `hrel : M.StochasticallyRelevant`: `peerPred_truthful_drop_stochasticallyRelevant`.
    * drop `hα : 0 < α`: `peerPred_truthful_drop_alpha_pos`.
  * `constStrategy_isStrictBayesNash_logPeerTransfer`:
    * drop `hr : ∀ i, r i ≠ i`: `peerPred_const_drop_no_self_ref`.
    * drop `hdiag`: `peerPred_const_drop_diag_strict`.
    * drop `hα : 0 < α`: `peerPred_const_drop_alpha_pos`.
* `Cslib.GameTheory.Reputation.substochPageRank_rank_le_of_single_entry_le`:
  * drop `hle : G.weight u v ≤ G'.weight u v`: `substochPageRank_drop_entry_le`.
  * drop `hother`: `substochPageRank_drop_other_eq`.
* `Cslib.GameTheory.Reputation.GlobalRepFn`:
  * `not_isKRankSybilproof_of_isSymmetric`:
    * drop `hK : 1 ≤ K`: `not_isKRankSybilproof_drop_one_le_K` (`K = 0`, `inDegRep`).
    * drop `hNontriv : F.IsNontrivial`: `not_isKRankSybilproof_drop_isNontrivial`.
  * `not_isRankStrategyproof_of_isSymmetric`:
    * drop `hSym : F.IsSymmetric`: `not_isRankStrategyproof_drop_isSymmetric`.
    * drop `hNontriv : F.IsNontrivial`: `not_isRankStrategyproof_drop_isNontrivial`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Finset

/-! ### 1. Online Secretary Auction (`SecretaryAuction/Competitive.lean`) -/

section SecretaryAuction

open Cslib.GameTheory.OnlineMechanism Cslib.Probability.OptimalStopping.Secretary

private def unitPeakVal (N : ℕ) (j : Fin N) : ℝ :=
  if j.val = N - 1 then 1 else 0

private lemma unitPeakVal_nonneg (N : ℕ) (j : Fin N) : 0 ≤ unitPeakVal N j := by
  unfold unitPeakVal
  split_ifs <;> norm_num

private lemma not_strictMono_unitPeakVal {N : ℕ} (hN : 3 ≤ N) : ¬ StrictMono (unitPeakVal N) := by
  intro h
  have hlt := h (Fin.lt_def.mpr (show (0 : ℕ) < 1 by omega) :
    (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩)
  have h0 : unitPeakVal N ⟨0, by omega⟩ = 0 :=
    show (if (0 : ℕ) = N - 1 then (1 : ℝ) else 0) = 0 from ite_eq_right (by omega)
  have h1 : unitPeakVal N ⟨1, by omega⟩ = 0 :=
    show (if (1 : ℕ) = N - 1 then (1 : ℝ) else 0) = 0 from ite_eq_right (by omega)
  linarith

private lemma arr_id_cutoff {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) {θ : Fin N → AgentType (Fin N)}
    (harr : ∀ j, (θ j).arrival = j) :
    let τ : Fin N := ⟨k - 1, by omega⟩
    k ≤ (Finset.univ.filter fun j : Fin N => (θ j).arrival ≤ τ).card ∧
      ∀ s < τ, (Finset.univ.filter fun j : Fin N => (θ j).arrival ≤ s).card < k := by
  intro τ
  refine ⟨?_, fun s hs => ?_⟩
  · have heq : (Finset.univ.filter fun j : Fin N => (θ j).arrival ≤ τ) =
        Finset.univ.filter fun j : Fin N => j.val < k := by
      ext j
      simp only [mem_filter, mem_univ, true_and, harr j, τ, Fin.le_def]
      omega
    rw [heq, Fin.card_filter_val_lt, min_eq_right hkN.le]
  · have heq : (Finset.univ.filter fun j : Fin N => (θ j).arrival ≤ s) =
        Finset.univ.filter fun j : Fin N => j.val < s.val + 1 := by
      ext j
      simp only [mem_filter, mem_univ, true_and, harr j, Fin.le_def]
      omega
    rw [heq, Fin.card_filter_val_lt]
    have hs' : s.val < k - 1 := Fin.lt_def.mp hs
    omega

private lemma alloc_accepting_k {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k < N)
    {θ : Fin N → AgentType (Fin N)} (harr : ∀ j, (θ j).arrival = j)
    {wStar : Fin N} (hw_lt : wStar.val < k - 1) (hw_dep : (θ wStar).departure = wStar)
    (hw_top : ∀ j : Fin N, (θ j).arrival ≤ ⟨k - 1, by omega⟩ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j))
    (hk_val : (θ wStar).value ≤ (θ ⟨k, hkN⟩).value)
    {i₀ : Fin N} (hi₀ : i₀ ≠ ⟨k, hkN⟩) :
    (secretaryPolicy k).alloc θ i₀ = none := by
  obtain ⟨hτ_ge, hτ_min⟩ := arr_id_cutoff (N := N) (k := k) (by omega) hkN harr
  have hout := secretaryMechanism_accepting_outcome (by omega : 1 ≤ k) (θ := θ)
    (τ := ⟨k - 1, by omega⟩) (wStar := wStar) (w := ⟨k, hkN⟩) hτ_ge hτ_min
    (by
      simp only [harr, Fin.le_def]
      omega)
    hw_top
    (by
      rw [hw_dep]
      exact not_le.mpr (Fin.lt_def.mpr hw_lt))
    (by
      simp only [harr, Fin.lt_def]
      omega)
    hk_val
    (fun j hja _ hjw => by
      simp only [harr, Fin.lt_def] at hja ⊢
      have hne : j.val ≠ k := fun e => hjw (Fin.ext e)
      exact Or.inl (by omega))
  exact (hout.2.2 i₀ hi₀).1

private lemma welfare_unitPeak_le_one {N k : ℕ} (σ : Equiv.Perm (Fin N)) :
    welfare (randomOrderProfile id id (fun _ => le_rfl) (unitPeakVal N) (unitPeakVal_nonneg N) σ)
      ((secretaryPolicy k).alloc
        (randomOrderProfile id id (fun _ => le_rfl) (unitPeakVal N)
          (unitPeakVal_nonneg N) σ)) ≤ 1 := by
  classical
  let θ := randomOrderProfile id id (fun _ => le_rfl) (unitPeakVal N) (unitPeakVal_nonneg N) σ
  rw [welfare_eq_sum_filter (fun i t h => (secretaryPolicy k).alloc_in_window θ i t h)]
  have hle : ∑ i ∈ Finset.univ.filter (fun i => ((secretaryPolicy k).alloc θ i).isSome),
      (θ i).value ≤ ∑ _ ∈ Finset.univ.filter (fun i => ((secretaryPolicy k).alloc θ i).isSome),
      (1 : ℝ) := Finset.sum_le_sum fun i _ => by
    simp only [θ, randomOrderProfile, unitPeakVal]
    split_ifs <;> norm_num
  have hcard : (Finset.univ.filter (fun i => ((secretaryPolicy k).alloc θ i).isSome)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp (mem_filter.mp ha).2
    obtain ⟨t₂, ht₂⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hb).2
    exact secretaryPolicy_atMostOne k θ ht₁ ht₂
  refine hle.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard

private lemma expectedWelfare_unitPeak_le_one {N : ℕ} (k : ℕ) :
    expectedWelfare k (id : Fin N → Fin N) id (fun _ => le_rfl)
      (unitPeakVal N) (unitPeakVal_nonneg N) ≤ 1 := by
  unfold expectedWelfare
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos]
  calc ∑ σ : Equiv.Perm (Fin N),
        welfare (randomOrderProfile id id (fun _ => le_rfl) (unitPeakVal N)
          (unitPeakVal_nonneg N) σ)
          ((secretaryPolicy k).alloc (randomOrderProfile id id (fun _ => le_rfl) (unitPeakVal N)
            (unitPeakVal_nonneg N) σ))
      ≤ ∑ _ : Equiv.Perm (Fin N), (1 : ℝ) :=
        Finset.sum_le_sum fun σ _ => welfare_unitPeak_le_one σ
    _ = Fintype.card (Equiv.Perm (Fin N)) := by simp

private lemma welfare_unitPeak_eq_zero_of_ne {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k < N)
    (σ : Equiv.Perm (Fin N))
    (h1 : σ.symm ⟨N - 1, by omega⟩ ≠ ⟨k - 1, by omega⟩)
    (h2 : σ.symm ⟨N - 1, by omega⟩ ≠ ⟨k, hkN⟩) :
    welfare (randomOrderProfile id id (fun _ => le_rfl) (unitPeakVal N) (unitPeakVal_nonneg N) σ)
      ((secretaryPolicy k).alloc
        (randomOrderProfile id id (fun _ => le_rfl) (unitPeakVal N)
          (unitPeakVal_nonneg N) σ)) = 0 := by
  classical
  let θ := randomOrderProfile id id (fun _ => le_rfl) (unitPeakVal N) (unitPeakVal_nonneg N) σ
  let i₀ : Fin N := σ.symm ⟨N - 1, by omega⟩
  have hval_zero : ∀ j : Fin N, j ≠ i₀ → (θ j).value = 0 := fun j hj =>
    ite_eq_right fun e => hj (σ.eq_symm_apply.mpr (Fin.ext e))
  have hi₀_none : (secretaryPolicy k).alloc θ i₀ = none := by
    have h1' : i₀.val ≠ k - 1 := fun e => h1 (Fin.ext e)
    have h2' : i₀.val ≠ k := fun e => h2 (Fin.ext e)
    rcases lt_or_gt_of_ne h1' with hlt | hgt
    · by_contra hne
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
      obtain rfl : t = i₀ := le_antisymm ((secretaryPolicy k).alloc_in_window θ i₀ t ht).2
        ((secretaryPolicy k).alloc_in_window θ i₀ t ht).1
      let θ' := Function.update θ ⟨k, hkN⟩ ⟨⟨k, hkN⟩, ⟨k, hkN⟩, 1, le_rfl, zero_le_one⟩
      have harr' : ∀ j, (θ' j).arrival = j := fun j => by
        by_cases h : j = ⟨k, hkN⟩ <;> simp [θ', h, θ, randomOrderProfile]
      have hθ'_i₀ : θ' i₀ = θ i₀ := Function.update_of_ne h2 _ _
      have hvi₀ : (θ i₀).value = 1 := by simp [θ, randomOrderProfile, i₀, unitPeakVal]
      have hagree : ∀ j, (θ j).arrival ≤ i₀ ∨ (θ' j).arrival ≤ i₀ → θ j = θ' j := fun j hj => by
        have hle : j.val ≤ i₀.val :=
          hj.elim (Fin.le_def.mp ·) (fun h => Fin.le_def.mp (harr' j ▸ h))
        exact (Function.update_of_ne (Fin.ne_of_val_ne (show j.val ≠ k by omega)) _ _).symm
      have hnone := alloc_accepting_k hk2 hkN harr' hlt (congrArg AgentType.departure hθ'_i₀)
        (fun j hj hne => by
          have hle : j.val ≤ k - 1 := Fin.le_def.mp (harr' j ▸ hj)
          have hjk : j ≠ ⟨k, hkN⟩ := Fin.ne_of_val_ne (show j.val ≠ k by omega)
          rw [show θ' j = θ j from Function.update_of_ne hjk _ _, hθ'_i₀, hval_zero j hne, hvi₀]
          exact Or.inl zero_lt_one)
        (by simp [hθ'_i₀, hvi₀, θ']) h2
      exact Option.some_ne_none i₀
        (((secretaryPolicy_isCausal k i₀ θ θ' hagree i₀).mp ht).symm.trans hnone)
    · have h0_ne : (⟨0, by omega⟩ : Fin N) ≠ i₀ := Fin.ne_of_val_ne (show 0 ≠ i₀.val by omega)
      exact alloc_accepting_k hk2 hkN (fun _ => rfl) (wStar := ⟨0, by omega⟩)
        (show (0 : ℕ) < k - 1 by omega) rfl
        (fun j hj hne => by
          have hle : j.val ≤ k - 1 := Fin.le_def.mp hj
          rw [hval_zero j (Fin.ne_of_val_ne (by omega)), hval_zero ⟨0, by omega⟩ h0_ne]
          exact Or.inr ⟨rfl, Fin.lt_def.mpr (Nat.pos_of_ne_zero fun e => hne (Fin.ext e))⟩)
        (by rw [hval_zero ⟨0, by omega⟩ h0_ne, hval_zero ⟨k, hkN⟩ h2.symm]) h2
  rw [welfare_eq_sum_filter (fun i t h => (secretaryPolicy k).alloc_in_window θ i t h)]
  exact Finset.sum_eq_zero fun j hj => hval_zero j fun e =>
    Bool.false_ne_true (by simpa [e, hi₀_none] using (mem_filter.mp hj).2)

private lemma card_perm_symm_eq {N : ℕ} (a b : Fin N) :
    N * (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm a = b).card =
      Fintype.card (Equiv.Perm (Fin N)) := by
  have heq : ∀ c : Fin N,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm a = c).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm a = b).card := fun c => by
    refine Finset.card_bij (fun σ _ => σ * Equiv.swap b c) ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, hσ, Equiv.swap_apply_right]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * Equiv.swap b c, ?_, by simp [mul_assoc]⟩
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, hτ, Equiv.swap_apply_left]
  have hpart : ∑ c ∈ (Finset.univ : Finset (Fin N)),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm a = c).card =
      Fintype.card (Equiv.Perm (Fin N)) := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion
          (fun c : Fin N => Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm a = c) =
          Finset.univ := by
        ext σ
        simp only [mem_biUnion, mem_univ, true_and, mem_filter, exists_eq']
      rw [huniv, card_univ]
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun σ h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [← hpart]
  simp only [heq, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma expectedWelfare_unitPeak_le {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k < N) :
    expectedWelfare k (id : Fin N → Fin N) id (fun _ => le_rfl)
      (unitPeakVal N) (unitPeakVal_nonneg N) ≤ 2 / (N : ℝ) := by
  let last : Fin N := ⟨N - 1, by omega⟩
  let A := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm last = ⟨k - 1, by omega⟩
  let B := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm last = ⟨k, hkN⟩
  have hAB : ((A ∪ B).card : ℝ) * N ≤ 2 * Fintype.card (Equiv.Perm (Fin N)) := by
    have := Nat.mul_le_mul_left N (Finset.card_union_le A B)
    rw [mul_add, card_perm_symm_eq last _, card_perm_symm_eq last _] at this
    exact_mod_cast (show (A ∪ B).card * N ≤ 2 * Fintype.card (Equiv.Perm (Fin N)) by linarith)
  rw [expectedWelfare,
    div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (by omega))]
  refine (mul_le_mul_of_nonneg_right ((Finset.sum_le_sum
      (g := fun σ => if σ ∈ A ∪ B then (1 : ℝ) else 0) fun σ _ => ?_).trans_eq
      (by simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]))
      (Nat.cast_nonneg N)).trans hAB
  split_ifs with h
  · exact welfare_unitPeak_le_one σ
  · simp only [mem_union, mem_filter, mem_univ, true_and, not_or, A, B] at h
    rw [welfare_unitPeak_eq_zero_of_ne hk2 hkN σ h.1 h.2]

/-- Necessity of `hv_mono : StrictMono v` in `expectedWelfare_ge`: at `N = 6`, `k = 3`, with
`a = d = id` and tied values `v = ![0, 0, 0, 0, 0, 1]`, the non-strict accepting threshold lets a
zero-value bidder steal the item, yielding `expectedWelfare ≤ 1 / 3 < 47 / 120 = cutoffValue 6 3`.
-/
theorem secretary_expectedWelfare_drop_strictMono_v :
    ∃ (N T k : ℕ) (_ : 1 ≤ k) (hkN : k < N) (a d : Fin N → Fin T)
      (_ : StrictMono a) (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j),
      ¬ StrictMono v ∧
      ¬ (min ((k : ℝ) / N) (cutoffValue N k) * v ⟨N - 1, by omega⟩ ≤
        expectedWelfare k a d had v hv) := by
  refine ⟨6, 6, 3, by omega, by omega, id, id, strictMono_id, fun _ => le_rfl,
    unitPeakVal 6, unitPeakVal_nonneg 6, not_strictMono_unitPeakVal (by omega), ?_⟩
  have hle := expectedWelfare_unitPeak_le (N := 6) (k := 3) (by omega) (by omega)
  have hcv : cutoffValue 6 3 = 47 / 120 := by
    rw [cutoffValue_succ (by omega), cutoffValue_succ (by omega), cutoffValue_succ (by omega),
      cutoffValue_of_le le_rfl]
    norm_num
  have hmin : min ((3 : ℝ) / 6) (cutoffValue 6 3) = 47 / 120 := by
    rw [hcv]
    norm_num
  have hv5 : unitPeakVal 6 ⟨5, by omega⟩ = 1 := rfl
  simp only [Nat.cast_ofNat]
  rw [hmin, hv5, mul_one]
  linarith

/-- Necessity of `hv_mono : StrictMono v` in `expectedWelfare_floor_ge`: at `N = 9`
(`auction3Cutoff 9 = 3`), `unitPeakVal 9` gives `expectedWelfare ≤ 2 / 9 < exp (-1) - 1 / 9`. -/
theorem secretary_expectedWelfare_floor_drop_strictMono_v :
    ∃ (N T : ℕ) (_ : 3 ≤ N) (a d : Fin N → Fin T)
      (_ : StrictMono a) (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j),
      ¬ StrictMono v ∧
      ¬ ((Real.exp (-1) - 1 / (N : ℝ)) * v ⟨N - 1, by omega⟩ ≤
        expectedWelfare (auction3Cutoff N) a d had v hv) := by
  refine ⟨9, 9, by omega, id, id, strictMono_id, fun _ => le_rfl,
    unitPeakVal 9, unitPeakVal_nonneg 9, not_strictMono_unitPeakVal (by omega), ?_⟩
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hk_ge : 3 ≤ auction3Cutoff 9 := by
    unfold auction3Cutoff
    refine Nat.le_floor ?_
    push_cast
    rw [le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have hk_lt : auction3Cutoff 9 < 9 := by
    unfold auction3Cutoff
    refine (Nat.floor_lt (by positivity)).mpr ?_
    push_cast
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    linarith
  have hle := expectedWelfare_unitPeak_le (N := 9) (k := auction3Cutoff 9) (by omega) hk_lt
  have hexp : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) he1
  have hv8 : unitPeakVal 9 ⟨8, by omega⟩ = 1 := rfl
  rw [hv8, mul_one]
  linarith

/-- Necessity of `hv_mono : StrictMono v` in `binomialExpectedWelfare_ge`: at `N = 9`,
`unitPeakVal 9` achieves `binomialExpectedWelfare ≤ 1101 / 4608 < 1 / 4`. -/
theorem secretary_binomialExpectedWelfare_drop_strictMono_v :
    ∃ (N T : ℕ) (_ : 2 ≤ N) (a d : Fin N → Fin T)
      (_ : StrictMono a) (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j),
      ¬ StrictMono v ∧
      ¬ ((1 / 4 : ℝ) * v ⟨N - 1, by omega⟩ ≤ binomialExpectedWelfare a d had v hv) := by
  refine ⟨9, 9, by omega, id, id, strictMono_id, fun _ => le_rfl,
    unitPeakVal 9, unitPeakVal_nonneg 9, not_strictMono_unitPeakVal (by omega), ?_⟩
  unfold binomialExpectedWelfare
  have hterm : ∀ k ∈ Finset.range 10,
      ((Nat.choose 9 k : ℝ) / (2 : ℝ) ^ 9) *
        expectedWelfare k (id : Fin 9 → Fin 9) id (fun _ => le_rfl) (unitPeakVal 9)
          (unitPeakVal_nonneg 9) ≤
      ((Nat.choose 9 k : ℝ) / (2 : ℝ) ^ 9) * (if k ≤ 1 ∨ k = 9 then (1 : ℝ) else 2 / 9) := by
    intro k hk
    have hk9 : k ≤ 9 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with h
    · exact expectedWelfare_unitPeak_le_one k
    · push Not at h
      exact expectedWelfare_unitPeak_le (by omega) (by omega)
  have hsum_val : ∑ k ∈ Finset.range 10,
      ((Nat.choose 9 k : ℝ) / (2 : ℝ) ^ 9) * (if k ≤ 1 ∨ k = 9 then (1 : ℝ) else 2 / 9) =
      1101 / 4608 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, show Nat.choose 9 0 = 1 by decide,
      show Nat.choose 9 1 = 9 by decide, show Nat.choose 9 2 = 36 by decide,
      show Nat.choose 9 3 = 84 by decide, show Nat.choose 9 4 = 126 by decide,
      show Nat.choose 9 5 = 126 by decide, show Nat.choose 9 6 = 84 by decide,
      show Nat.choose 9 7 = 36 by decide, show Nat.choose 9 8 = 9 by decide,
      show Nat.choose 9 9 = 1 by decide]
    norm_num
  have hsum := (Finset.sum_le_sum hterm).trans_eq hsum_val
  have hv8 : unitPeakVal 9 ⟨8, by omega⟩ = 1 := rfl
  rw [hv8, mul_one]
  linarith

/-- Necessity of `h2k : 2 * k ≤ N + 1` in `expectedRevenue_ge`: at `N = 2`, `k = 4`
(`2 * 4 = 8 > 3`), `v = ![1, 2]` satisfies individual rationality so `revenue ≤ 1 + 2 = 3` on
every permutation, giving `expectedRevenue ≤ 3 < 6 = (4 * 3 / 2) * 1`. -/
theorem secretary_expectedRevenue_drop_two_mul_k_le :
    ∃ (N T k : ℕ) (_ : 2 ≤ N) (_ : 1 ≤ k) (a d : Fin N → Fin T)
      (_ : StrictMono a) (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ)
      (_ : StrictMono v) (hv : ∀ j, 0 ≤ v j),
      ¬ (2 * k ≤ N + 1) ∧
      ¬ ((((k * (k - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * v ⟨N - 2, by omega⟩ ≤
        expectedRevenue k a d had v hv) := by
  let v : Fin 2 → ℝ := ![1, 2]
  have hv_mono : StrictMono v := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [v]
  have hv_nn : ∀ j, 0 ≤ v j := fun j => by fin_cases j <;> norm_num [v]
  refine ⟨2, 2, 4, le_rfl, by omega, id, id, strictMono_id, fun _ => le_rfl, v, hv_mono, hv_nn,
    by omega, ?_⟩
  have hrev_le : ∀ σ : Equiv.Perm (Fin 2),
      revenue (secretaryMechanism 4)
        (randomOrderProfile id id (fun _ => le_rfl) v hv_nn σ) ≤ 3 := fun σ => by
    let θ := randomOrderProfile id id (fun _ => le_rfl) v hv_nn σ
    have hpay : ∀ i : Fin 2, (secretaryMechanism 4).payment θ i ≤ (θ i).value := fun i => by
      have hir := secretaryMechanism_isIR 4 i θ
      rw [Mechanism.utility] at hir
      have hrv : (θ i).realizedValue ((secretaryMechanism 4).policy.alloc θ i) ≤ (θ i).value := by
        cases ((secretaryMechanism 4).policy.alloc θ i) with
        | none => exact (θ i).value_nonneg
        | some t =>
          dsimp only [AgentType.realizedValue]
          split_ifs
          · exact le_rfl
          · exact (θ i).value_nonneg
      linarith
    have hsum_val : (θ 0).value + (θ 1).value = 3 := by
      have h := Equiv.sum_comp σ v
      simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      change v (σ 0) + v (σ 1) = 3
      linarith
    rw [revenue, Fin.sum_univ_two]
    linarith [hpay 0, hpay 1]
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin 2)) := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num
  have hexp_le : expectedRevenue 4 id id (fun _ => le_rfl) v hv_nn ≤ 3 := by
    unfold expectedRevenue
    rw [div_le_iff₀ hcard]
    calc ∑ σ : Equiv.Perm (Fin 2),
          revenue (secretaryMechanism 4) (randomOrderProfile id id (fun _ => le_rfl) v hv_nn σ)
        ≤ ∑ _ : Equiv.Perm (Fin 2), (3 : ℝ) := Finset.sum_le_sum fun σ _ => hrev_le σ
      _ = 3 * Fintype.card (Equiv.Perm (Fin 2)) := by simp [mul_comm]
  norm_num [v]
  linarith

private lemma revenue_fin3_unitMid_eq_zero (had : ∀ i : Fin 3, i ≤ 2)
    (hv_nn : ∀ j : Fin 3, 0 ≤ (![0, 1, 0] : Fin 3 → ℝ) j) (σ : Equiv.Perm (Fin 3)) :
    revenue (secretaryMechanism 2) (randomOrderProfile id (fun _ => 2) had ![0, 1, 0] hv_nn σ) =
      0 := by
  let v : Fin 3 → ℝ := ![0, 1, 0]
  let θ := randomOrderProfile id (fun _ => 2) had v hv_nn σ
  obtain ⟨hτ_ge, hτ_min⟩ := arr_id_cutoff (N := 3) (k := 2) (by omega) (by omega) (θ := θ)
    (fun _ => rfl)
  let wStar : Fin 3 := if σ 1 = 1 then 1 else 0
  have h0 : ∀ j : Fin 3, (θ j).arrival ≤ 1 → j ≠ wStar → (θ j).value = 0 := fun j hj hne => by
    have hne1 : σ j ≠ 1 := by
      dsimp only [wStar] at hne
      split_ifs at hne with h1
      · exact fun e => hne (σ.injective (e.trans h1.symm))
      · have hj1 : j = 1 := by
          fin_cases j
          · exact absurd rfl hne
          · rfl
          · dsimp only [θ, randomOrderProfile, id] at hj
            exact absurd hj (by decide)
        exact hj1 ▸ h1
    dsimp only [θ, randomOrderProfile]
    generalize σ j = y at hne1 ⊢
    fin_cases y <;> simp_all [v]
  have hout := secretaryMechanism_transition_outcome (k := 2) (by omega) (θ := θ) (τ := 1)
    (wStar := wStar) (q := 0) hτ_ge hτ_min
    (by
      dsimp only [θ, randomOrderProfile, id, wStar]
      split_ifs <;> decide)
    (fun j hj hne => by
      rw [h0 j hj hne]
      dsimp only [wStar] at hne ⊢
      split_ifs at hne ⊢ with h1
      · exact Or.inl (by simp [θ, randomOrderProfile, h1, v])
      · have hjpos : (0 : Fin 3) < j := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun e => hne (Fin.ext e))
        rcases (θ 0).value_nonneg.lt_or_eq with hpos | heq
        · exact Or.inl hpos
        · exact Or.inr ⟨heq, hjpos⟩)
    (by
      dsimp only [θ, randomOrderProfile]
      decide)
    le_rfl (fun j hj hne => (h0 j hj hne).le) (Or.inr rfl)
  rw [revenue]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = wStar
  · exact hi ▸ hout.2.1
  · exact (hout.2.2 i hi).2

/-- Necessity of `hv_mono : StrictMono v` in `expectedRevenue_ge`: at `N = 3`, `k = 2`,
`a = id`, `d = fun _ => 2`, `v = ![0, 1, 0]` has at most one nonzero value, so every permutation
wins at `τ = 1` with second-highest arrived value `0`, giving `expectedRevenue = 0 < 1 / 3`. -/
theorem secretary_expectedRevenue_drop_strictMono_v :
    ∃ (N T k : ℕ) (_ : 2 ≤ N) (_ : 1 ≤ k) (_ : 2 * k ≤ N + 1) (a d : Fin N → Fin T)
      (_ : StrictMono a) (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j),
      ¬ StrictMono v ∧
      ¬ ((((k * (k - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * v ⟨N - 2, by omega⟩ ≤
        expectedRevenue k a d had v hv) := by
  let v : Fin 3 → ℝ := ![0, 1, 0]
  have hv_nn : ∀ j, 0 ≤ v j := fun j => by fin_cases j <;> norm_num [v]
  have had : ∀ i : Fin 3, i ≤ 2 := fun i => Fin.le_def.mpr (by omega)
  refine ⟨3, 3, 2, by omega, by omega, by omega, id, fun _ => 2, strictMono_id, had, v, hv_nn,
    fun h => by have := h (show (1 : Fin 3) < 2 by decide); norm_num [v] at this, ?_⟩
  unfold expectedRevenue
  have hzero : ∀ σ : Equiv.Perm (Fin 3),
      revenue (secretaryMechanism 2) (randomOrderProfile id (fun _ => 2) had v hv_nn σ) = 0 :=
    revenue_fin3_unitMid_eq_zero had hv_nn
  simp only [hzero, Finset.sum_const_zero, zero_div]
  norm_num [v]

end SecretaryAuction

/-! ### 2. Balanced Flow Tight-Set Search (`BalancedFlow/TightSetSearch.lean`) -/

section TightSetSearch

open Cslib.GameTheory.Market Cslib.GameTheory.Market.LinearFisherMarket
  Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

private noncomputable def unitMarket1 : LinearFisherMarket (Fin 1) (Fin 1) :=
  LinearFisherMarket.unitSupply ![1] ![![1]] (fun i => by fin_cases i; norm_num)
    (fun i g => by fin_cases i; fin_cases g; norm_num)

private noncomputable def twoGoodMarket : LinearFisherMarket (Fin 2) (Fin 2) :=
  LinearFisherMarket.unitSupply ![10, 4] ![![4, 1], ![2, 2]]
    (fun i => by fin_cases i <;> norm_num)
    (fun i g => by fin_cases i <;> fin_cases g <;> norm_num)

private lemma unitMarket1_price_pos (A : Finset (Fin 1)) :
    ∀ g ∈ A, 0 < (![1] : Fin 1 → ℝ) g * unitMarket1.supply g := fun g _ => by
  fin_cases g
  norm_num [unitMarket1]

/-- Necessity of `hx : x ≤ M.minTightRatio p A hA` in
`minCut_scaledSubnetwork_of_le_minTightRatio`: on a 1-good, 1-buyer market, scaling above
`minTightRatio` makes `{.source}` strictly non-minimum. -/
theorem tightSet_minCut_drop_le_minTightRatio :
    ∃ (M : LinearFisherMarket (Fin 1) (Fin 1)) (p : Fin 1 → ℝ) (A : Finset (Fin 1))
      (hA : A.Nonempty) (x : ℝ),
      (∀ g ∈ A, 0 < p g * M.supply g) ∧ 0 ≤ x ∧ ¬ (x ≤ M.minTightRatio p A hA) ∧
      ↑(cutWeight (M.scaledSubnetwork p A x) ({.source} : Finset (FlowVertex (Fin 1) (Fin 1)))) ≠
        minRealCutBetween (M.scaledSubnetwork p A x) .source .sink := by
  have hA : ({0} : Finset (Fin 1)).Nonempty := Finset.singleton_nonempty 0
  have hp := unitMarket1_price_pos {0}
  let x := unitMarket1.minTightRatio ![1] {0} hA + 1
  have hxlt : unitMarket1.minTightRatio ![1] {0} hA < x := lt_add_one _
  exact ⟨unitMarket1, ![1], {0}, hA, x, hp,
    by linarith [minTightRatio_nonneg (M := unitMarket1) hA hp], not_le.mpr hxlt,
    (not_minCut_and_subset_of_minTightRatio_lt hA hp hxlt).1⟩

/-- Necessity of `hx : M.minTightRatio p A hA < x` in
`not_minCut_and_subset_of_minTightRatio_lt`: at `x = 0 ≤ minTightRatio`, `{.source}` IS a minimum
cut, refuting the first conjunct. -/
theorem tightSet_not_minCut_drop_minTightRatio_lt :
    ∃ (M : LinearFisherMarket (Fin 1) (Fin 1)) (p : Fin 1 → ℝ) (A : Finset (Fin 1))
      (hA : A.Nonempty) (x : ℝ),
      (∀ g ∈ A, 0 < p g * M.supply g) ∧ ¬ (M.minTightRatio p A hA < x) ∧
      ¬ (↑(cutWeight (M.scaledSubnetwork p A x) ({.source} : Finset (FlowVertex (Fin 1) (Fin 1)))) ≠
        minRealCutBetween (M.scaledSubnetwork p A x) .source .sink) := by
  have hA : ({0} : Finset (Fin 1)).Nonempty := Finset.singleton_nonempty 0
  have hp := unitMarket1_price_pos {0}
  have h0 : 0 ≤ unitMarket1.minTightRatio ![1] {0} hA := minTightRatio_nonneg hA hp
  exact ⟨unitMarket1, ![1], {0}, hA, 0, hp, not_lt.mpr h0,
    not_not.mpr (minCut_scaledSubnetwork_of_le_minTightRatio hA hp le_rfl h0)⟩

/-- Necessity of `hx : M.minTightRatio p A hA < avgRatio` in `ssubset_of_minCut_at_avgRatio`:
on the 1-good market `unitMarket1`, `minTightRatio = avgRatio = 1` and
`X = {.source, .good 0, .buyer 0}` is a minimum cut whose good set equals `A = {0}`, not a strict
subset. -/
theorem tightSet_ssubset_avgRatio_drop_lt :
    ∃ (M : LinearFisherMarket (Fin 1) (Fin 1)) (p : Fin 1 → ℝ) (A : Finset (Fin 1))
      (hA : A.Nonempty) (X : Finset (FlowVertex (Fin 1) (Fin 1))),
      (∀ g ∈ A, 0 < p g * M.supply g) ∧ FlowVertex.source ∈ X ∧ FlowVertex.sink ∉ X ∧
      ↑(cutWeight (M.scaledSubnetwork p A
          (M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A)) X) =
        minRealCutBetween (M.scaledSubnetwork p A
          (M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A)) .source .sink ∧
      ¬ (M.minTightRatio p A hA < M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A) ∧
      ¬ (A.filter (fun g => .good g ∈ X) ⊂ A) := by
  let p : Fin 1 → ℝ := ![1]
  let A : Finset (Fin 1) := Finset.univ
  have hA : A.Nonempty := Finset.univ_nonempty
  have hp := unitMarket1_price_pos A
  have hE : unitMarket1.IsEqualityEdge p 0 0 := fun g' => by
    rw [Subsingleton.elim g' 0]
  have hnbr : unitMarket1.buyerNeighborhood p A = Finset.univ := by
    ext i
    rw [Subsingleton.elim i 0]
    exact ⟨fun _ => mem_univ _, fun _ => mem_buyerNeighborhood.mpr ⟨0, mem_univ 0, hE⟩⟩
  have hbud : unitMarket1.budgetSum (unitMarket1.buyerNeighborhood p A) = 1 := by
    rw [hnbr, budgetSum]
    simp [unitMarket1]
  have hgv : unitMarket1.goodValue p A = 1 := by
    rw [goodValue]
    simp [A, p, unitMarket1]
  have havg : unitMarket1.budgetSum (unitMarket1.buyerNeighborhood p A) /
      unitMarket1.goodValue p A = 1 := by
    rw [hbud, hgv, div_one]
  have hmin_eq : unitMarket1.minTightRatio p A hA = 1 := by
    obtain ⟨_, hS_ne, hS_tight, _⟩ := tightSetAtMinRatio_spec hA hp
    have hS_univ : unitMarket1.tightSetAtMinRatio p A hA = A := by
      ext g
      obtain ⟨g', hg'⟩ := hS_ne
      rw [Subsingleton.elim g g']
      exact ⟨fun _ => mem_univ _, fun _ => hg'⟩
    rw [hS_univ, hbud, hgv, mul_one] at hS_tight
    exact hS_tight
  let X : Finset (FlowVertex (Fin 1) (Fin 1)) := {.source, .good 0, .buyer 0}
  have hsrc_min := minCut_scaledSubnetwork_of_le_minTightRatio hA hp (x := 1) zero_le_one hmin_eq.ge
  have hcw_eq : cutWeight (unitMarket1.scaledSubnetwork p A 1) X =
      cutWeight (unitMarket1.scaledSubnetwork p A 1)
        ({.source} : Finset (FlowVertex (Fin 1) (Fin 1))) := by
    rw [cutWeight_scaledSubnetwork_source, hgv, mul_one,
      scaledSubnetwork_univ_eq_equalityNetwork zero_lt_one hnbr]
    have hX : X = (Finset.univ : Finset (FlowVertex (Fin 1) (Fin 1))) \ {.sink} := by
      ext v
      cases v with
      | source => simp [X]
      | sink => simp [X]
      | good g => simp [X, Subsingleton.elim g 0]
      | buyer i => simp [X, Subsingleton.elim i 0]
    rw [hX, cutWeight_equalityNetwork_sink]
    simp [unitMarket1]
  refine ⟨unitMarket1, p, A, hA, X, hp, by simp [X], by simp [X], ?_, ?_, ?_⟩
  · rw [havg, hcw_eq, hsrc_min]
  · rw [hmin_eq, havg]
    exact lt_irrefl 1
  · intro hss
    have heq : A.filter (fun g => FlowVertex.good g ∈ X) = A := by
      ext g
      simp [A, X, Subsingleton.elim g 0]
    exact hss.ne heq

/-- Necessity of `hXmin` in `ssubset_of_minCut_at_avgRatio`: on `twoGoodMarket` at `p = ![2, 2]`,
`minTightRatio = 2 < 7 / 2 = avgRatio`, yet the non-minimum cut `X = {.source, .good 0, .good 1}`
contains all goods of `A`. -/
theorem tightSet_ssubset_avgRatio_drop_isMinCut :
    ∃ (M : LinearFisherMarket (Fin 2) (Fin 2)) (p : Fin 2 → ℝ) (A : Finset (Fin 2))
      (hA : A.Nonempty) (X : Finset (FlowVertex (Fin 2) (Fin 2))),
      (∀ g ∈ A, 0 < p g * M.supply g) ∧
      M.minTightRatio p A hA < M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A ∧
      FlowVertex.source ∈ X ∧ FlowVertex.sink ∉ X ∧
      ↑(cutWeight (M.scaledSubnetwork p A
          (M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A)) X) ≠
        minRealCutBetween (M.scaledSubnetwork p A
          (M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A)) .source .sink ∧
      ¬ (A.filter (fun g => .good g ∈ X) ⊂ A) := by
  let p : Fin 2 → ℝ := ![2, 2]
  let A : Finset (Fin 2) := Finset.univ
  have hA : A.Nonempty := Finset.univ_nonempty
  have hp : ∀ g ∈ A, 0 < p g * twoGoodMarket.supply g := fun g _ => by
    fin_cases g <;> norm_num [p, twoGoodMarket]
  have h00 : twoGoodMarket.IsEqualityEdge p 0 0 := fun g' => by
    fin_cases g'
    · exact le_rfl
    · simp only [twoGoodMarket, bangPerBuck_eq, p]
      norm_num
  have h01 : ¬ twoGoodMarket.IsEqualityEdge p 0 1 := fun h => by
    have := h 0
    simp only [twoGoodMarket, bangPerBuck_eq, p] at this
    norm_num at this
  have h11 : twoGoodMarket.IsEqualityEdge p 1 1 := fun g' => by
    fin_cases g' <;> simp [twoGoodMarket, bangPerBuck_eq, p]
  have hnbr1 : twoGoodMarket.buyerNeighborhood p {1} = {1} := by
    ext i
    fin_cases i <;> simp [mem_buyerNeighborhood, h01, h11]
  have hnbrA : twoGoodMarket.buyerNeighborhood p A = Finset.univ := by
    ext i
    fin_cases i
    · exact ⟨fun _ => mem_univ _, fun _ => mem_buyerNeighborhood.mpr ⟨0, mem_univ 0, h00⟩⟩
    · exact ⟨fun _ => mem_univ _, fun _ => mem_buyerNeighborhood.mpr ⟨1, mem_univ 1, h11⟩⟩
  have hle2 : twoGoodMarket.minTightRatio p A hA ≤ 2 := by
    have h1 := minTightRatio_mul_goodValue_le hA hp (Finset.subset_univ {1})
    have hgv1 : twoGoodMarket.goodValue p {1} = 2 := by simp [goodValue, twoGoodMarket, p]
    have hbud1 : twoGoodMarket.budgetSum (twoGoodMarket.buyerNeighborhood p {1}) = 4 := by
      rw [hnbr1, budgetSum]
      simp [twoGoodMarket]
    rw [hgv1, hbud1] at h1
    linarith
  have havg : twoGoodMarket.budgetSum (twoGoodMarket.buyerNeighborhood p A) /
      twoGoodMarket.goodValue p A = 7 / 2 := by
    rw [hnbrA, budgetSum, goodValue, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [twoGoodMarket, p]
  have hxlt : twoGoodMarket.minTightRatio p A hA <
      twoGoodMarket.budgetSum (twoGoodMarket.buyerNeighborhood p A) /
        twoGoodMarket.goodValue p A := by linarith
  let X : Finset (FlowVertex (Fin 2) (Fin 2)) := {.source, .good 0, .good 1}
  have hnot_ss : ¬ (A.filter (fun g => FlowVertex.good g ∈ X) ⊂ A) := fun hss => by
    have heq : A.filter (fun g => FlowVertex.good g ∈ X) = A := by
      ext g
      fin_cases g <;> simp [A, X]
    exact hss.ne heq
  exact ⟨twoGoodMarket, p, A, hA, X, hp, hxlt, by simp [X], by simp [X],
    fun hmin => hnot_ss (ssubset_of_minCut_at_avgRatio hA hp hxlt (by simp [X]) (by simp [X]) hmin),
    hnot_ss⟩

end TightSetSearch

/-! ### 3. Peer Prediction (`Reputation/PeerPrediction.lean`) -/

section PeerPrediction

open Cslib.GameTheory Cslib.GameTheory.Reputation

private noncomputable def symmPeerModel : PeerPredictionModel Bool Bool where
  prior _ := 1 / 2
  isMixedStrategy_prior := isMixedStrategy_iff.mpr ⟨fun _ => by norm_num, by simp⟩
  prior_pos _ := by norm_num
  likelihood θ s := if θ = s then 3 / 4 else 1 / 4
  isMixedStrategy_likelihood θ := isMixedStrategy_iff.mpr
    ⟨fun s => by split_ifs <;> norm_num, by cases θ <;> (simp; norm_num)⟩
  likelihood_pos θ s := by split_ifs <;> norm_num

private lemma symmPeerModel_peerPosterior_diag :
    symmPeerModel.peerPosterior false false = 5 / 8 ∧
      symmPeerModel.peerPosterior true true = 5 / 8 ∧
      symmPeerModel.peerPosterior false true = 3 / 8 ∧
      symmPeerModel.peerPosterior true false = 3 / 8 := by
  have hsig : ∀ s : Bool, symmPeerModel.signalProb s = 1 / 2 := fun s => by
    cases s <;> (simp [PeerPredictionModel.signalProb, symmPeerModel]; norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [PeerPredictionModel.peerPosterior, PeerPredictionModel.typePosterior, hsig,
      Fintype.sum_bool]; norm_num [symmPeerModel])

private lemma symmPeerModel_stochasticallyRelevant : symmPeerModel.StochasticallyRelevant := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂
  · rfl
  · exfalso
    have h0 := congrFun h false
    linarith [symmPeerModel_peerPosterior_diag.1, symmPeerModel_peerPosterior_diag.2.2.2]
  · exfalso
    have h0 := congrFun h false
    linarith [symmPeerModel_peerPosterior_diag.1, symmPeerModel_peerPosterior_diag.2.2.2]
  · rfl

private noncomputable def indepPeerModel : PeerPredictionModel Unit Bool where
  prior _ := 1
  isMixedStrategy_prior := isMixedStrategy_iff.mpr ⟨fun _ => by norm_num, by simp⟩
  prior_pos _ := by norm_num
  likelihood _ _ := 1 / 2
  isMixedStrategy_likelihood _ := isMixedStrategy_iff.mpr
    ⟨fun _ => by norm_num, by simp⟩
  likelihood_pos _ _ := by norm_num

private lemma indepPeerModel_peerPosterior (s s' : Bool) :
    indepPeerModel.peerPosterior s s' = 1 / 2 := by
  simp [PeerPredictionModel.peerPosterior, PeerPredictionModel.typePosterior,
    PeerPredictionModel.signalProb, indepPeerModel]

/-- Necessity of `hr : ∀ i, r i ≠ i` in `truthful_isStrictBayesNash_logPeerTransfer`: with
self-reference `r = id` on `symmPeerModel`, both reports `false` and `true` yield the same
self-posterior `5 / 8`, breaking strictness. -/
theorem peerPred_truthful_drop_no_self_ref :
    ∃ (M : PeerPredictionModel Bool Bool) (r : Fin 2 → Fin 2) (α β : ℝ),
      M.StochasticallyRelevant ∧ 0 < α ∧ ¬ (∀ i, r i ≠ i) ∧
      ¬ M.IsStrictBayesNashReporting (M.logPeerTransfer r α β)
        (PeerPredictionModel.truthfulStrategy (Fin 2)) := by
  refine ⟨symmPeerModel, id, 1, 0, symmPeerModel_stochasticallyRelevant, zero_lt_one,
    fun h => h 0 rfl, fun hbn => ?_⟩
  have hlt := hbn 0 false true (by decide)
  simp only [PeerPredictionModel.interimTransfer, PeerPredictionModel.logPeerTransfer,
    PeerPredictionModel.truthfulStrategy, id, Function.update_self,
    symmPeerModel_peerPosterior_diag.1, symmPeerModel_peerPosterior_diag.2.1] at hlt
  exact lt_irrefl _ hlt

/-- Necessity of `hrel : M.StochasticallyRelevant` in
`truthful_isStrictBayesNash_logPeerTransfer`: on the independent signal model `indepPeerModel`,
every report gives constant posterior `1 / 2`, so truthful reporting is not strictly optimal. -/
theorem peerPred_truthful_drop_stochasticallyRelevant :
    ∃ (M : PeerPredictionModel Unit Bool) (r : Fin 2 → Fin 2) (α β : ℝ),
      (∀ i, r i ≠ i) ∧ 0 < α ∧ ¬ M.StochasticallyRelevant ∧
      ¬ M.IsStrictBayesNashReporting (M.logPeerTransfer r α β)
        (PeerPredictionModel.truthfulStrategy (Fin 2)) := by
  refine ⟨indepPeerModel, fun i => i + 1, 1, 0, fun i => by fin_cases i <;> decide, zero_lt_one,
    fun h => Bool.false_ne_true (h (funext fun _ => by simp [indepPeerModel_peerPosterior])),
    fun hbn => ?_⟩
  have hlt := hbn 0 false true (by decide)
  simp only [PeerPredictionModel.interimTransfer, PeerPredictionModel.logPeerTransfer,
    PeerPredictionModel.truthfulStrategy, indepPeerModel_peerPosterior] at hlt
  exact lt_irrefl _ hlt

/-- Necessity of `hα : 0 < α` in `truthful_isStrictBayesNash_logPeerTransfer`: at `α = 0`, all
transfers are identically `0`, breaking strictness. -/
theorem peerPred_truthful_drop_alpha_pos :
    ∃ (M : PeerPredictionModel Bool Bool) (r : Fin 2 → Fin 2) (α β : ℝ),
      (∀ i, r i ≠ i) ∧ M.StochasticallyRelevant ∧ ¬ (0 < α) ∧
      ¬ M.IsStrictBayesNashReporting (M.logPeerTransfer r α β)
        (PeerPredictionModel.truthfulStrategy (Fin 2)) := by
  refine ⟨symmPeerModel, fun i => i + 1, 0, 0, fun i => by fin_cases i <;> decide,
    symmPeerModel_stochasticallyRelevant, by norm_num, fun hbn => ?_⟩
  have hlt := hbn 0 false true (by decide)
  simp only [PeerPredictionModel.interimTransfer, PeerPredictionModel.logPeerTransfer,
    zero_mul, add_zero] at hlt
  exact lt_irrefl _ hlt

/-- Necessity of `hr : ∀ i, r i ≠ i` in `constStrategy_isStrictBayesNash_logPeerTransfer`: with
`r = id` on `symmPeerModel`, misreporting `true` achieves the exact same `log (5 / 8)` transfer as
reporting `false`. -/
theorem peerPred_const_drop_no_self_ref :
    ∃ (M : PeerPredictionModel Bool Bool) (r : Fin 2 → Fin 2) (s₀ : Bool) (α β : ℝ),
      (∀ s, s ≠ s₀ → M.peerPosterior s s₀ < M.peerPosterior s₀ s₀) ∧ 0 < α ∧ ¬ (∀ i, r i ≠ i) ∧
      ¬ M.IsStrictBayesNashReporting (M.logPeerTransfer r α β) (fun _ _ => s₀) := by
  refine ⟨symmPeerModel, id, false, 1, 0, fun s hs => by
    cases s
    · exact absurd rfl hs
    · linarith [symmPeerModel_peerPosterior_diag.1, symmPeerModel_peerPosterior_diag.2.2.2],
    zero_lt_one, fun h => h 0 rfl, fun hbn => ?_⟩
  have hlt := hbn 0 false true (by decide)
  simp only [PeerPredictionModel.interimTransfer, PeerPredictionModel.logPeerTransfer, id,
    Function.update_self, symmPeerModel_peerPosterior_diag.1,
    symmPeerModel_peerPosterior_diag.2.1] at hlt
  exact lt_irrefl _ hlt

/-- Necessity of `hdiag` in `constStrategy_isStrictBayesNash_logPeerTransfer`: on `indepPeerModel`,
self-prediction is flat (`1 / 2 = 1 / 2`) so constantly reporting `false` is not strictly optimal.
-/
theorem peerPred_const_drop_diag_strict :
    ∃ (M : PeerPredictionModel Unit Bool) (r : Fin 2 → Fin 2) (s₀ : Bool) (α β : ℝ),
      (∀ i, r i ≠ i) ∧ 0 < α ∧
      ¬ (∀ s, s ≠ s₀ → M.peerPosterior s s₀ < M.peerPosterior s₀ s₀) ∧
      ¬ M.IsStrictBayesNashReporting (M.logPeerTransfer r α β) (fun _ _ => s₀) := by
  refine ⟨indepPeerModel, fun i => i + 1, false, 1, 0, fun i => by fin_cases i <;> decide,
    zero_lt_one, fun h => by
      have hlt := h true (by decide)
      simp only [indepPeerModel_peerPosterior] at hlt
      exact lt_irrefl _ hlt,
    fun hbn => ?_⟩
  have hlt := hbn 0 false true (by decide)
  simp only [PeerPredictionModel.interimTransfer, PeerPredictionModel.logPeerTransfer,
    indepPeerModel_peerPosterior] at hlt
  exact lt_irrefl _ hlt

/-- Necessity of `hα : 0 < α` in `constStrategy_isStrictBayesNash_logPeerTransfer`: at `α = 0`,
all transfers are `0`, breaking strictness. -/
theorem peerPred_const_drop_alpha_pos :
    ∃ (M : PeerPredictionModel Bool Bool) (r : Fin 2 → Fin 2) (s₀ : Bool) (α β : ℝ),
      (∀ i, r i ≠ i) ∧ (∀ s, s ≠ s₀ → M.peerPosterior s s₀ < M.peerPosterior s₀ s₀) ∧
      ¬ (0 < α) ∧
      ¬ M.IsStrictBayesNashReporting (M.logPeerTransfer r α β) (fun _ _ => s₀) := by
  refine ⟨symmPeerModel, fun i => i + 1, false, 0, 0, fun i => by fin_cases i <;> decide,
    fun s hs => by
      cases s
      · exact absurd rfl hs
      · linarith [symmPeerModel_peerPosterior_diag.1, symmPeerModel_peerPosterior_diag.2.2.2],
    by norm_num, fun hbn => ?_⟩
  have hlt := hbn 0 false true (by decide)
  simp only [PeerPredictionModel.interimTransfer, PeerPredictionModel.logPeerTransfer,
    zero_mul, add_zero] at hlt
  exact lt_irrefl _ hlt

end PeerPrediction

/-! ### 4. Substochastic PageRank Single-Entry Step (`Reputation/RankingSystems.lean`) -/

section RankingSystems

open Cslib.GameTheory.Reputation

private noncomputable def singleEdgeGraph (u v : Fin 2) (huv : u ≠ v) : TrustGraph (Fin 2) where
  weight i j := if i = u ∧ j = v then 1 / 2 else 0
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_diag i := by
    refine ite_eq_right fun ⟨h1, h2⟩ => huv (h1.symm.trans h2)

private lemma singleEdgeGraph_isSubstochastic (u v : Fin 2) (huv : u ≠ v) :
    (singleEdgeGraph u v huv).IsSubstochastic := fun i => by
  fin_cases u <;> fin_cases v <;> fin_cases i <;> simp [singleEdgeGraph] <;> norm_num

/-- Necessity of `hle : G.weight u v ≤ G'.weight u v` in
`substochPageRank_rank_le_of_single_entry_le`: lowering edge `(0, 1)` from `1 / 2` to `0` destroys
the strict rank advantage `rank 0 < rank 1`. -/
theorem substochPageRank_drop_entry_le :
    ∃ (ε : ℝ) (G G' : TrustGraph (Fin 2)) (u v w : Fin 2),
      0 < ε ∧ ε < 1 ∧ G.IsSubstochastic ∧ G'.IsSubstochastic ∧
      (∀ x y, (x, y) ≠ (u, v) → G'.weight x y = G.weight x y) ∧
      ¬ (G.weight u v ≤ G'.weight u v) ∧
      ¬ (substochPageRank ε G w < substochPageRank ε G v →
        substochPageRank ε G' w < substochPageRank ε G' v) := by
  let G := singleEdgeGraph 0 1 (by decide)
  let G' := TrustGraph.empty (Fin 2)
  have hG : G.IsSubstochastic := singleEdgeGraph_isSubstochastic 0 1 (by decide)
  have hG' : G'.IsSubstochastic := fun _ => by simp [G', TrustGraph.empty]
  refine ⟨1 / 2, G, G', 0, 1, 0, by norm_num, by norm_num, hG, hG',
    fun x y hxy => by
      have hnot : ¬ (x = 0 ∧ y = 1) := fun ⟨hx, hy⟩ => hxy (Prod.ext hx hy)
      simp [G, G', singleEdgeGraph, TrustGraph.empty, hnot],
    by norm_num [G, G', singleEdgeGraph, TrustGraph.empty], ?_⟩
  have hG0 := substochPageRank_fixedPoint (ε := 1 / 2) (by norm_num) (by norm_num) hG 0
  have hG1 := substochPageRank_fixedPoint (ε := 1 / 2) (by norm_num) (by norm_num) hG 1
  have hG'0 := substochPageRank_fixedPoint (ε := 1 / 2) (by norm_num) (by norm_num) hG' 0
  have hG'1 := substochPageRank_fixedPoint (ε := 1 / 2) (by norm_num) (by norm_num) hG' 1
  simp only [Fin.sum_univ_two] at hG0 hG1 hG'0 hG'1
  have hwG : G.weight 0 0 = 0 ∧ G.weight 1 0 = 0 ∧ G.weight 0 1 = 1 / 2 ∧ G.weight 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [G, singleEdgeGraph]
  have hwG' : ∀ i j : Fin 2, G'.weight i j = 0 := fun _ _ => rfl
  rw [hwG.1, hwG.2.1] at hG0
  rw [hwG.2.2.1, hwG.2.2.2] at hG1
  rw [hwG', hwG'] at hG'0 hG'1
  intro himp
  have hlt := himp (by linarith)
  linarith

/-- Necessity of `hother` in `substochPageRank_rank_le_of_single_entry_le`: keeping `(0, 1)` fixed
at `0` while raising `(1, 0)` from `0` to `1 / 2` flips `rank 0 ≤ rank 1` to `rank 1 < rank 0`. -/
theorem substochPageRank_drop_other_eq :
    ∃ (ε : ℝ) (G G' : TrustGraph (Fin 2)) (u v w : Fin 2),
      0 < ε ∧ ε < 1 ∧ G.IsSubstochastic ∧ G'.IsSubstochastic ∧
      G.weight u v ≤ G'.weight u v ∧
      ¬ (∀ x y, (x, y) ≠ (u, v) → G'.weight x y = G.weight x y) ∧
      ¬ (substochPageRank ε G w ≤ substochPageRank ε G v →
        substochPageRank ε G' w ≤ substochPageRank ε G' v) := by
  let G := TrustGraph.empty (Fin 2)
  let G' := singleEdgeGraph 1 0 (by decide)
  have hG : G.IsSubstochastic := fun _ => by simp [G, TrustGraph.empty]
  have hG' : G'.IsSubstochastic := singleEdgeGraph_isSubstochastic 1 0 (by decide)
  refine ⟨1 / 2, G, G', 0, 1, 0, by norm_num, by norm_num, hG, hG',
    by norm_num [G, G', singleEdgeGraph, TrustGraph.empty],
    fun h => by
      have h10 := h 1 0 (by decide)
      norm_num [G, G', singleEdgeGraph, TrustGraph.empty] at h10, ?_⟩
  have hG0 := substochPageRank_fixedPoint (ε := 1 / 2) (by norm_num) (by norm_num) hG 0
  have hG1 := substochPageRank_fixedPoint (ε := 1 / 2) (by norm_num) (by norm_num) hG 1
  have hG'0 := substochPageRank_fixedPoint (ε := 1 / 2) (by norm_num) (by norm_num) hG' 0
  have hG'1 := substochPageRank_fixedPoint (ε := 1 / 2) (by norm_num) (by norm_num) hG' 1
  simp only [Fin.sum_univ_two] at hG0 hG1 hG'0 hG'1
  have hwG : ∀ i j : Fin 2, G.weight i j = 0 := fun _ _ => rfl
  have hwG' : G'.weight 0 0 = 0 ∧ G'.weight 1 0 = 1 / 2 ∧ G'.weight 0 1 = 0 ∧
      G'.weight 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [G', singleEdgeGraph]
  rw [hwG, hwG] at hG0 hG1
  rw [hwG'.1, hwG'.2.1] at hG'0
  rw [hwG'.2.2.1, hwG'.2.2.2] at hG'1
  intro himp
  have hle := himp (by linarith)
  linarith

end RankingSystems

/-! ### 5. Sybilproofness Impossibilities (`Reputation/Sybilproof.lean`) -/

section Sybilproof

open Cslib.GameTheory.Reputation

private def inDegRep : GlobalRepFn :=
  fun G v => ∑ u, G.weight u v

private lemma inDegRep_isSymmetric : inDegRep.IsSymmetric := fun G e x => by
  simp only [inDegRep, TrustGraph.relabel_weight, Equiv.symm_apply_apply]
  exact Fintype.sum_equiv e.symm _ (fun u => G.weight u x) fun _ => rfl

private lemma inDegRep_isNontrivial : inDegRep.IsNontrivial := by
  let G : TrustGraph (Fin 2) :=
    { weight := fun i j => if i = 0 ∧ j = 1 then 1 else 0
      weight_nonneg := fun _ _ => by split_ifs <;> norm_num
      weight_diag := fun i => by fin_cases i <;> simp }
  refine ⟨Fin 2, inferInstance, inferInstance, G, 0, 1, ?_⟩
  simp [inDegRep, G]

private lemma sum_erase_eq_sum_subtype {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (f : α → ℝ) : ∑ x ∈ Finset.univ.erase a, f x = ∑ y : {x : α // x ≠ a}, f y.val :=
  Finset.sum_subtype (p := fun x => x ≠ a) (Finset.univ.erase a) (fun x => by simp) f

/-- Necessity of `hK : 1 ≤ K` in `GlobalRepFn.not_isKRankSybilproof_of_isSymmetric`: at `K = 0`,
every `0`-Sybil strategy has `S.sybils.card ≤ 1` (pure relabeling without cloning), so symmetric
nontrivial `inDegRep` IS `0`-rank-sybilproof. -/
theorem not_isKRankSybilproof_drop_one_le_K :
    ∃ (K : ℕ) (F : GlobalRepFn),
      F.IsSymmetric ∧ F.IsNontrivial ∧ ¬ (1 ≤ K) ∧ F.IsKRankSybilproof K := by
  refine ⟨0, inDegRep, inDegRep_isSymmetric, inDegRep_isNontrivial, by omega, ?_⟩
  intro V _ _ G v S hcard u hu w hw hlt
  have hsyb : S.sybils = {u} := by
    have h1 : S.sybils.card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨u, hu⟩)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    rw [ha] at hu ⊢
    rw [mem_singleton.mp hu]
  have hpart : ∀ x : S.Vertex, x ≠ u → S.collapse x ≠ v := fun x hx heq =>
    hx (mem_singleton.mp (hsyb ▸ S.mem_sybils.mpr heq))
  let e : {y : V // y ≠ v} ≃ {x : S.Vertex // x ≠ u} :=
    { toFun := fun y => ⟨S.honest y.val y.property, fun heq =>
        S.honest_notMem_sybils y.val y.property (heq ▸ hu)⟩
      invFun := fun x => ⟨S.collapse x.val, hpart x.val x.property⟩
      left_inv := fun y => Subtype.ext (S.collapse_honest y.val y.property)
      right_inv := fun x => Subtype.ext (S.honestEmbed_collapse x.val (hpart x.val x.property)) }
  have hsum_u : inDegRep S.graph u = inDegRep G v := by
    have h1 : ∑ x : S.Vertex, S.graph.weight x u =
        ∑ y : {y : V // y ≠ v}, S.graph.weight (S.honest y.val y.property) u := by
      rw [← Finset.add_sum_erase _ _ (mem_univ u), S.graph.weight_diag, zero_add,
        sum_erase_eq_sum_subtype u]
      exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    have h2 : ∑ y : V, G.weight y v = ∑ y : {y : V // y ≠ v}, G.weight y.val v := by
      rw [← Finset.add_sum_erase _ _ (mem_univ v), G.weight_diag, zero_add,
        sum_erase_eq_sum_subtype v]
    simp only [inDegRep, h1, h2]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsy := S.sum_weight_honest_sybils y.property
    rwa [hsyb, Finset.sum_singleton] at hsy
  have hsum_w : inDegRep S.graph (S.honest w hw) = inDegRep G w := by
    have h1 : ∑ x : S.Vertex, S.graph.weight x (S.honest w hw) =
        S.graph.weight u (S.honest w hw) +
          ∑ y : {y : V // y ≠ v}, S.graph.weight (S.honest y.val y.property) (S.honest w hw) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ u), sum_erase_eq_sum_subtype u]
      exact congrArg (S.graph.weight u (S.honest w hw) + ·)
        (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    have h2 : ∑ y : V, G.weight y w =
        G.weight v w + ∑ y : {y : V // y ≠ v}, G.weight y.val w := by
      rw [← Finset.add_sum_erase _ _ (mem_univ v), sum_erase_eq_sum_subtype v]
    simp only [inDegRep, h1, h2]
    have hvu := S.sum_weight_sybils_honest hw
    rw [hsyb, Finset.sum_singleton] at hvu
    rw [hvu]
    congr 1
    exact Finset.sum_congr rfl fun y _ => S.weight_honest_honest y.property hw
  linarith

/-- Necessity of `hNontriv : F.IsNontrivial` in `GlobalRepFn.not_isKRankSybilproof_of_isSymmetric`:
the constant-zero reputation function is symmetric and `K`-rank-sybilproof for `K = 1`. -/
theorem not_isKRankSybilproof_drop_isNontrivial :
    ∃ (K : ℕ) (F : GlobalRepFn),
      1 ≤ K ∧ F.IsSymmetric ∧ ¬ F.IsNontrivial ∧ F.IsKRankSybilproof K :=
  ⟨1, fun _ _ => 0, le_rfl, fun _ _ _ => rfl, fun ⟨_, _, _, _, _, _, hlt⟩ => lt_irrefl 0 hlt,
    fun _ _ _ _ _ _ _ _ hlt => absurd hlt (lt_irrefl 0)⟩

/-- Necessity of `hSym : F.IsSymmetric` in `GlobalRepFn.not_isRankStrategyproof_of_isSymmetric`:
a fixed label-based ranking on `Fin 2` (ignoring graph weights) is nontrivial and vacuously
rank-strategyproof, yet breaks symmetry under swapping `0` and `1`. -/
theorem not_isRankStrategyproof_drop_isSymmetric :
    ∃ F : GlobalRepFn,
      F.IsNontrivial ∧ ¬ F.IsSymmetric ∧ F.IsRankStrategyproof := by
  classical
  let F : GlobalRepFn := fun {V} _ _ _ v =>
    if h : V = Fin 2 then if h ▸ v = (0 : Fin 2) then 0 else 1 else 0
  refine ⟨F, ⟨Fin 2, inferInstance, inferInstance, TrustGraph.empty (Fin 2), 0, 1, by
      simp [F]⟩,
    fun hSym => by
      have h0 := hSym (TrustGraph.empty (Fin 2)) (Equiv.swap 0 1) 0
      simp [F] at h0,
    fun G G' v _ w => ⟨id, id⟩⟩

/-- Necessity of `hNontriv : F.IsNontrivial` in
`GlobalRepFn.not_isRankStrategyproof_of_isSymmetric`: the constant-zero reputation function is
symmetric and rank-strategyproof. -/
theorem not_isRankStrategyproof_drop_isNontrivial :
    ∃ F : GlobalRepFn,
      F.IsSymmetric ∧ ¬ F.IsNontrivial ∧ F.IsRankStrategyproof :=
  ⟨fun _ _ => 0, fun _ _ _ => rfl, fun ⟨_, _, _, _, _, _, hlt⟩ => lt_irrefl 0 hlt,
    fun _ _ _ _ _ => ⟨id, id⟩⟩

end Sybilproof

end CslibFrontierTests.HypothesisTightness
