/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Mutual Correlated Agreement and Universal Relaxed Ceiling for Curves

Establishes the positive curve proximity-gap theorems for general linear codes over arbitrary
fields using the discrete-Jensen Lagrange collinearity engine from
`CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine`:

1. `weighted_mca_curve_linear` (Theorem 1): weighted Mutual Correlated Agreement for degree-`r`
   curves up to `(A_thr / (B * n))^(r + 2) > 1 - d / n` with exception count at most
   `curveMcaBound n d r B A_thr`.
2. `unweighted_mca_line_beyond_unique` (Corollary 2): affine-line (`r = 1`) specialization up to
   `(1 - e / n)^3 > 1 - d / n`, strictly beating `δ / 3` for all `δ ∈ (0, 1)` and strictly
   exceeding the unique-decoding radius `δ / 2` whenever `δ > 3 - √5`.
3. `relaxed_correlatedAgreement_curve_universal` (Theorem 7): universal relaxed correlated
   agreement ceiling above `θ_{r + 2}(δ)` holding for every linear code without any minimum
   distance assumption.

## Main results

* `Cslib.Code.LinearCodeIOPP.weighted_mca_curve_linear`: weighted Mutual Correlated Agreement for
  degree-`r` curves in arbitrary linear codes.
* `Cslib.Code.LinearCodeIOPP.unweighted_mca_line_beyond_unique`: unweighted affine-line MCA up to
  `1 - (1 - δ)^(1/3)`.
* `Cslib.Code.LinearCodeIOPP.relaxed_correlatedAgreement_curve_universal`: universal relaxed
  correlated-agreement ceiling approaching `1 - (1 - θ)^(r + 1)`.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Scaled falling-factorial lower bound comparing `fallingMax (r + 2) (M * α)` against
`(α^(r + 2) - η / 2) * (r + 2)! * C(M, r + 2)`. -/
private lemma fallingMax_scaled_lower_bound {r M : ℕ} {α η : ℝ}
    (hM_ge : r + 2 ≤ M) (hα1 : α ≤ 1)
    (hrx_le : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))) ≤ η / 2)
    (hx_le_α : (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ)) ≤ α) :
    (α ^ (r + 2) - η / 2) *
        (((Nat.factorial (r + 2) : ℕ) : ℝ) * ((Nat.choose M (r + 2) : ℕ) : ℝ)) ≤
      fallingMax (r + 2) ((M : ℝ) * α) := by
  have hMsub_pos : (0 : ℝ) < (M : ℝ) - (r + 1 : ℝ) := by
    have hM_real : (r + 2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
    linarith
  set x : ℝ := (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))
  have hx0 : 0 ≤ x := by positivity
  rw [← fallingMax_natCast (r + 2) M]
  have hprod_M : fallingMax (r + 2) (M : ℝ) =
      ∏ j ∈ Finset.range (r + 2), ((M : ℝ) - (j : ℝ)) :=
    fallingMax_natCast_eq_prod hM_ge
  have hterm_ge : ∀ j ∈ Finset.range (r + 2),
      (α - x) * ((M : ℝ) - (j : ℝ)) ≤ max (0 : ℝ) ((M : ℝ) * α - (j : ℝ)) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (r + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hstep1 : (r + 1 : ℝ) ≤ x * ((M : ℝ) - (j : ℝ)) := by
      have hsub : (M : ℝ) - (r + 1 : ℝ) ≤ (M : ℝ) - (j : ℝ) := by linarith
      calc (r + 1 : ℝ) = x * ((M : ℝ) - (r + 1 : ℝ)) := by
            simp only [x]
            field_simp [hMsub_pos.ne']
        _ ≤ x * ((M : ℝ) - (j : ℝ)) := mul_le_mul_of_nonneg_left hsub hx0
    have hstep2 : (j : ℝ) * (1 - α) ≤ (r + 1 : ℝ) := by
      calc (j : ℝ) * (1 - α) ≤ (j : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
        _ = (j : ℝ) := mul_one _
        _ ≤ (r + 1 : ℝ) := hj_le
    exact le_trans (by nlinarith) (le_max_right _ _)
  have hprod_le : (α - x) ^ (r + 2) * fallingMax (r + 2) (M : ℝ) ≤
      fallingMax (r + 2) ((M : ℝ) * α) := by
    rw [hprod_M, show (α - x) ^ (r + 2) = ∏ _j ∈ Finset.range (r + 2), (α - x) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    unfold fallingMax
    refine Finset.prod_le_prod₀ (fun j hj => ?_) hterm_ge
    have hjM : (j : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_of_lt (Finset.mem_range.mp hj)) hM_ge
    exact mul_nonneg (by linarith) (by linarith)
  have hbern := pow_sub_ge_sub_mul hx0 hx_le_α hα1 (r + 2)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (fallingMax_nonneg _ _)) hprod_le

/-- Double-counting lower bound on average coordinate agreement frequency from bounded integer
weights `w i ≤ B` and per-point agreement threshold `A_thr`. -/
private lemma weighted_avg_agree_le {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {r B A_thr : ℕ} (hn : 0 < Fintype.card ι) (hB : 0 < B)
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S : Finset F)
    (hc : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β)) :
    (S.card : ℝ) * ((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) ≤
      (∑ i : ι, ((S.filter (fun β => curveEval u β i = c β i)).card : ℝ)) /
        (Fintype.card ι : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hnat_sum : S.card * A_thr ≤
      B * ∑ i : ι, (S.filter (fun β => curveEval u β i = c β i)).card := by
    calc S.card * A_thr
        = ∑ _β ∈ S, A_thr := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ β ∈ S, wtAgree w (curveEval u β) (c β) := Finset.sum_le_sum hc
      _ ≤ ∑ β ∈ S, B * (Finset.univ.filter (fun i => curveEval u β i = c β i)).card := by
          refine Finset.sum_le_sum (fun β _ => ?_)
          unfold wtAgree
          calc ∑ i ∈ Finset.univ.filter (fun i => curveEval u β i = c β i), w i
              ≤ ∑ _i ∈ Finset.univ.filter (fun i => curveEval u β i = c β i), B :=
                Finset.sum_le_sum (fun i _ => hw i)
            _ = B * (Finset.univ.filter (fun i => curveEval u β i = c β i)).card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = B * ∑ β ∈ S, (Finset.univ.filter (fun i => curveEval u β i = c β i)).card := by
          rw [Finset.mul_sum]
      _ = B * ∑ i : ι, (S.filter (fun β => curveEval u β i = c β i)).card := by
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  have hreal : (S.card : ℝ) * (A_thr : ℝ) ≤
      (B : ℝ) * ∑ i : ι, ((S.filter (fun β => curveEval u β i = c β i)).card : ℝ) := by
    exact_mod_cast hnat_sum
  rw [le_div_iff₀ hn_pos]
  have hcancel : (S.card : ℝ) * ((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) * Fintype.card ι =
      ((S.card : ℝ) * (A_thr : ℝ)) / (B : ℝ) := by
    field_simp [hB_pos.ne', hn_pos.ne']
  rw [hcancel, div_le_iff₀ hB_pos]
  linarith

/-- Double-counting identity between `k`-subsets of `S` extending into
`Good ⊆ S.powersetCard (k + 1)` and elements of `Good`. -/
private lemma sum_powersetCard_extensions {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) (Good : Finset (Finset α))
    (hGood : Good ⊆ S.powersetCard (k + 1)) :
    ∑ R ∈ S.powersetCard k, (S.filter (fun β => β ∉ R ∧ insert β R ∈ Good)).card =
      (k + 1) * Good.card := by
  have hL : ∑ R ∈ S.powersetCard k, (S.filter (fun β => β ∉ R ∧ insert β R ∈ Good)).card =
      ((S.powersetCard k).sigma
        (fun R => S.filter (fun β => β ∉ R ∧ insert β R ∈ Good))).card := by
    rw [Finset.card_sigma]
  have hR : (k + 1) * Good.card = (Good.sigma (fun T => T)).card := by
    rw [Finset.card_sigma]
    have hcards : ∑ T ∈ Good, T.card = ∑ _T ∈ Good, (k + 1) :=
      Finset.sum_congr rfl (fun T hT => (Finset.mem_powersetCard.mp (hGood hT)).2)
    rw [hcards, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hL, hR]
  refine Finset.card_bij (fun p _ => ⟨insert p.snd p.fst, p.snd⟩) ?_ ?_ ?_
  · rintro ⟨R, β⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
    exact ⟨hp.2.2.2, Finset.mem_insert_self β R⟩
  · rintro ⟨R₁, β₁⟩ hp₁ ⟨R₂, β₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨hins, hβeq⟩
    have hβeq' : β₁ = β₂ := eq_of_heq hβeq
    subst hβeq'
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
    have hR1 : R₁ = (insert β₁ R₁).erase β₁ := (Finset.erase_insert hp₁.2.2.1).symm
    have hR2 : R₂ = (insert β₁ R₂).erase β₁ := (Finset.erase_insert hp₂.2.2.1).symm
    ext
    · rw [hR1, hR2, hins]
    · rfl
  · rintro ⟨T, β⟩ hTβ
    simp only [Finset.mem_sigma] at hTβ
    refine ⟨⟨T.erase β, β⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter]
      have hTS := (Finset.mem_powersetCard.mp (hGood hTβ.1)).1
      have hTcard := (Finset.mem_powersetCard.mp (hGood hTβ.1)).2
      refine ⟨⟨Finset.Subset.trans (Finset.erase_subset β T) hTS, ?_⟩,
        hTS hTβ.2, Finset.notMem_erase β T, ?_⟩
      · rw [Finset.card_erase_of_mem hTβ.2, hTcard]
        omega
      · rw [Finset.insert_erase hTβ.2]
        exact hTβ.1
    · simp only [Finset.insert_erase hTβ.2]

/-- Discrete-Jensen lower bound on the number of `(r + 2)`-subsets of `S` with shared curve
agreement strictly exceeding `n - d`: whenever `|S| > r + 1 + 2 (r + 1)(r + 2) / η`, at least a
fraction `η / (2 δ)` of `S.powersetCard (r + 2)` has shared agreement `> n - d`. -/
private lemma card_goodTuples_ge_of_jensen {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {d r B A_thr : ℕ} (hn : 0 < Fintype.card ι) (hdn : d ≤ Fintype.card ι)
    (hB : 0 < B) (hA : A_thr ≤ B * Fintype.card ι)
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S : Finset F)
    (hc_agree : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β))
    (hη : 0 < ((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) ^ (r + 2) -
      (1 - (d : ℝ) / Fintype.card ι))
    (hM2 : 2 * (r + 1 : ℝ) * (r + 2 : ℝ) /
        (((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) ^ (r + 2) -
          (1 - (d : ℝ) / Fintype.card ι)) < (S.card : ℝ) - (r + 1 : ℝ)) :
    let n := Fintype.card ι
    let η := ((A_thr : ℝ) / ((B : ℝ) * n)) ^ (r + 2) - (1 - (d : ℝ) / n)
    let δ := (d : ℝ) / n
    let PT := S.powersetCard (r + 2)
    let GoodT := PT.filter (fun T =>
      n - d < (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card)
    (η / (2 * δ)) * (PT.card : ℝ) ≤ (GoodT.card : ℝ) := by
  classical
  intro n η δ PT GoodT
  set M := S.card
  set α : ℝ := (A_thr : ℝ) / ((B : ℝ) * n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le1 : α ≤ 1 := (div_le_one (mul_pos hB_pos hn_pos)).mpr (by exact_mod_cast hA)
  have hαpow_le1 : α ^ (r + 2) ≤ 1 := pow_le_one₀ hα_nonneg hα_le1
  have hd_pos : (0 : ℝ) < d :=
    (div_pos_iff_of_pos_right hn_pos).mp (by linarith : 0 < (d : ℝ) / n)
  have hδ_le1 : δ ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hdn)
  have hη_le_α : η ≤ α := by
    have h1 : α ^ (r + 2) ≤ α := by
      rw [pow_succ']
      exact mul_le_of_le_one_right hα_nonneg (pow_le_one₀ hα_nonneg hα_le1)
    linarith
  have hMsub_pos : (0 : ℝ) < (M : ℝ) - (r + 1 : ℝ) := lt_trans (by positivity) hM2
  have hM_ge : r + 2 ≤ M := by
    have h1 : ((r + 1 : ℕ) : ℝ) < (M : ℝ) := by
      push_cast
      linarith
    have h2 : r + 1 < M := Nat.cast_lt.mp h1
    omega
  set x : ℝ := (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))
  have hrx_le : ((r + 2 : ℕ) : ℝ) * x ≤ η / 2 := by
    have hmul := (div_lt_iff₀ hη).mp hM2
    rw [show ((r + 2 : ℕ) : ℝ) * x = ((r + 2 : ℝ) * (r + 1 : ℝ)) / ((M : ℝ) - (r + 1 : ℝ)) by
      simp only [x]
      push_cast
      ring, div_le_iff₀ hMsub_pos]
    linarith
  have hx_le_α : x ≤ α := by
    have h1 : (r + 2 : ℝ) * x ≤ η / 2 := by exact_mod_cast hrx_le
    have h2 : x ≤ (r + 2 : ℝ) * x := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  let g : ι → ℕ := fun i => (S.filter (fun β => curveEval u β i = c β i)).card
  have hjensen := jensen_choose_sum hn (r + 2) g ((M : ℝ) * α)
    (weighted_avg_agree_le hn hB w hw u c S hc_agree)
  have hfall := fallingMax_scaled_lower_bound hM_ge hα_le1 hrx_le hx_le_α
  let sharedAgree : Finset F → ℕ :=
    fun T => (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card
  have hPT_card : PT.card = Nat.choose M (r + 2) := Finset.card_powersetCard _ _
  have hsum_lb : (n : ℝ) * (α ^ (r + 2) - η / 2) * (PT.card : ℝ) ≤
      ∑ T ∈ PT, (sharedAgree T : ℝ) := by
    have hfact_pos : (0 : ℝ) < ((Nat.factorial (r + 2) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcast_double : (∑ T ∈ PT, (sharedAgree T : ℝ)) =
        ∑ i : ι, ((Nat.choose (g i) (r + 2) : ℕ) : ℝ) := by
      exact_mod_cast sum_sharedAgree_powersetCard u c S
    refine le_of_mul_le_mul_left ?_ hfact_pos
    rw [hcast_double]
    calc ((Nat.factorial (r + 2) : ℕ) : ℝ) * ((n : ℝ) * (α ^ (r + 2) - η / 2) * (PT.card : ℝ))
        = (n : ℝ) * ((α ^ (r + 2) - η / 2) *
            (((Nat.factorial (r + 2) : ℕ) : ℝ) * ((Nat.choose M (r + 2) : ℕ) : ℝ))) := by
          rw [hPT_card]
          ring
      _ ≤ (n : ℝ) * fallingMax (r + 2) ((M : ℝ) * α) := mul_le_mul_of_nonneg_left hfall hn_pos.le
      _ ≤ ((Nat.factorial (r + 2) : ℕ) : ℝ) * ∑ i : ι, ((Nat.choose (g i) (r + 2) : ℕ) : ℝ) :=
          hjensen
  have hGoodT_eq : GoodT = PT.filter (fun T => ((n - d : ℕ) : ℝ) < (sharedAgree T : ℝ)) := by
    ext T
    simp only [GoodT, sharedAgree, Finset.mem_filter, Nat.cast_lt]
  have hsum_ub := sum_filter_split_le_of_threshold PT (fun T => (sharedAgree T : ℝ))
    (n : ℝ) ((n - d : ℕ) : ℝ) (fun _ _ => by exact_mod_cast Finset.card_filter_le Finset.univ _)
  rw [← hGoodT_eq, Nat.cast_sub hdn] at hsum_ub
  have hηdef : α ^ (r + 2) = 1 - (d : ℝ) / n + η := by
    simp only [η]
    ring
  have h3 : (n : ℝ) * (α ^ (r + 2) - η / 2) - ((n : ℝ) - (d : ℝ)) = (n : ℝ) * (η / 2) := by
    rw [hηdef]
    field_simp [hn_pos.ne']
    ring
  have h2 : (n : ℝ) * (η / 2) * (PT.card : ℝ) ≤ (GoodT.card : ℝ) * (d : ℝ) := by nlinarith
  have hdiv : (η / (2 * δ)) * (PT.card : ℝ) = ((n : ℝ) * (η / 2) * (PT.card : ℝ)) / (d : ℝ) := by
    simp only [δ]
    field_simp [hn_pos.ne', hd_pos.ne']
  rw [hdiv, div_le_iff₀ hd_pos]
  exact h2

/-- Averaging over `(r + 1)`-subsets: if `GoodT ⊆ S.powersetCard (r + 2)` has density at least `ρ`,
then some `R ∈ S.powersetCard (r + 1)` extends into `GoodT` in at least `ρ * (|S| - (r + 1))`
ways. -/
private lemma exists_good_extension_base {α : Type*} [DecidableEq α]
    (S : Finset α) (r : ℕ) (hM : r + 2 ≤ S.card)
    (GoodT : Finset (Finset α)) (hGood : GoodT ⊆ S.powersetCard (r + 2))
    {ρ : ℝ} (hGood_lb : ρ * ((S.powersetCard (r + 2)).card : ℝ) ≤ (GoodT.card : ℝ)) :
    ∃ R ∈ S.powersetCard (r + 1),
      ρ * ((S.card : ℝ) - (r + 1 : ℝ)) ≤
        ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) := by
  let PR := S.powersetCard (r + 1)
  let PT := S.powersetCard (r + 2)
  have hPR_ne : PR.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (by omega))
  have hchoose_real : ((r + 2 : ℕ) : ℝ) * (PT.card : ℝ) =
      ((S.card : ℝ) - (r + 1 : ℝ)) * (PR.card : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    have hid : (r + 2) * Nat.choose S.card (r + 2) =
        (S.card - (r + 1)) * Nat.choose S.card (r + 1) := by
      linarith [Nat.choose_succ_right_eq S.card (r + 1)]
    have hsub : ((S.card - (r + 1) : ℕ) : ℝ) = (S.card : ℝ) - (r + 1 : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← hsub]
    exact_mod_cast hid
  have hsum_ext : (PR.card : ℝ) * (ρ * ((S.card : ℝ) - (r + 1 : ℝ))) ≤
      ∑ R ∈ PR, ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) := by
    have hcast : ∑ R ∈ PR, ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) =
        ((r + 2 : ℕ) : ℝ) * (GoodT.card : ℝ) := by
      exact_mod_cast sum_powersetCard_extensions S (r + 1) GoodT hGood
    rw [hcast]
    calc (PR.card : ℝ) * (ρ * ((S.card : ℝ) - (r + 1 : ℝ)))
        = ρ * (((S.card : ℝ) - (r + 1 : ℝ)) * (PR.card : ℝ)) := by ring
      _ = ((r + 2 : ℕ) : ℝ) * (ρ * (PT.card : ℝ)) := by
          rw [← hchoose_real]
          ring
      _ ≤ ((r + 2 : ℕ) : ℝ) * (GoodT.card : ℝ) :=
          mul_le_mul_of_nonneg_left hGood_lb (Nat.cast_nonneg _)
  exact Finset.exists_le_of_card_mul_le_sum hPR_ne hsum_ext

/-- Upgrade an `(r + 1)`-subset `R ⊆ S` with strictly more than `r * (B * n - A_thr + 1)` total
collinear extensions into `(r + 2)`-subsets of shared agreement `> n - d` to a weighted correlated
agreement codeword tuple explaining every `β ∈ R`. -/
private lemma corrAgreeWt_of_good_extensions {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d r B A_thr : ℕ}
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S R : Finset F)
    (hRS : R ⊆ S) (hRcard : R.card = r + 1)
    (hc_mem : ∀ β ∈ S, c β ∈ C) (hc_agree : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β))
    (GoodT : Finset (Finset F))
    (hGood : ∀ T ∈ GoodT, T ⊆ S ∧ T.card = r + 2 ∧
      Fintype.card ι - d <
        (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card)
    (hKgt : r * (B * Fintype.card ι - A_thr + 1) <
      r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card) :
    let v := lagrangeCodeTuple (r := r) R c
    IsCorrAgreeWt C w A_thr u v ∧ ∀ β ∈ R, c β = curveEval v β := by
  intro v
  let ExtR := S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)
  let A' := R ∪ ExtR
  have hdisj : Disjoint R ExtR :=
    Finset.disjoint_left.mpr (fun _ hR hE => (Finset.mem_filter.mp hE).2.1 hR)
  have hA'sub : A' ⊆ S := Finset.union_subset hRS (Finset.filter_subset _ _)
  have hA'card : A'.card = r + 1 + ExtR.card := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
  have hA'coll : ∀ β ∈ A', c β = curveEval v β := by
    intro β hβ
    rcases Finset.mem_union.mp hβ with hβR | hβE
    · exact (curveEval_lagrangeCodeTuple_at_node hRcard c hβR).symm
    · rcases hGood (insert β R) (Finset.mem_filter.mp hβE).2.2 with ⟨hTS, hTcard, hTagree⟩
      exact collinear_of_shared_agree_gt hmin u c (insert β R) hTcard
        (fun γ hγ => hc_mem γ (hTS hγ)) hTagree
        R (Finset.subset_insert β R) hRcard β (Finset.mem_insert_self β R)
  have hv_mem : ∀ j, v j ∈ C :=
    fun j => lagrangeCodeTuple_mem R c (fun β hβ => hc_mem β (hRS hβ)) j
  refine ⟨corrAgreeWt_of_collinear_subset w hw u v hv_mem A' (hA'card ▸ hKgt) (fun β hβ => ?_),
    fun β hβ => hA'coll β (Finset.mem_union_left _ hβ)⟩
  rw [← hA'coll β hβ]
  exact hc_agree β (hA'sub hβ)

/-- **Theorem 1 (Weighted Mutual Correlated Agreement for Degree-`r` Curves in General Linear
Codes).** For every linear code `C` with `d ≤ minDist C` over any field `F`, any degree `r ≥ 1`,
any `B`-bounded integer weight function `w : ι → {0, …, B}`, and any weighted agreement threshold
`A_thr ≤ B * n` satisfying `(A_thr / (B * n))^(r + 2) > 1 - d / n`, every finite set `S ⊆ F` of
Mutual Correlated Agreement exceptions on the degree-`r` curve `∑ β^j u_j` has cardinality at most
`curveMcaBound n d r B A_thr`. -/
theorem weighted_mca_curve_linear
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d r B A_thr : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hr : 1 ≤ r) (hB : 0 < B) (hA : A_thr ≤ B * Fintype.card ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (hη : 0 < ((A_thr : ℝ) / (B * Fintype.card ι)) ^ (r + 2) - (1 - (d : ℝ) / Fintype.card ι))
    (u : Fin (r + 1) → ι → F) (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, A_thr ≤ wtAgree w (curveEval u β) c ∧
      ∀ v : Fin (r + 1) → ι → F, IsCorrAgreeWt C w A_thr u v → c ≠ curveEval v β) :
    (S.card : ℝ) ≤ curveMcaBound (Fintype.card ι) d r B A_thr := by
  classical
  by_contra hgt
  push Not at hgt
  set n := Fintype.card ι
  set M := S.card
  set α : ℝ := (A_thr : ℝ) / ((B : ℝ) * n)
  set δ : ℝ := (d : ℝ) / n
  set η : ℝ := α ^ (r + 2) - (1 - δ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hδ_pos : 0 < δ := div_pos hd_pos hn_pos
  have hη_pos : 0 < η := by simpa only [α, δ, η, n] using hη
  have hMgt : (r + 1 : ℝ) +
      (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) + 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η <
      (M : ℝ) := by
    simpa only [curveMcaBound, α, δ, η, n, M] using hgt
  have hM_split : (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ)) / η +
      (2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η < (M : ℝ) - (r + 1 : ℝ) := by
    rw [← add_div]
    linarith
  have hM2 : 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η < (M : ℝ) - (r + 1 : ℝ) := by
    have : 0 ≤ 2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) / η := by positivity
    linarith
  have hM_ge_r2 : r + 2 ≤ M := by
    have hpos : (0 : ℝ) < 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η := by positivity
    have h1 : ((r + 1 : ℕ) : ℝ) < (M : ℝ) := by
      push_cast
      linarith
    have h2 : r + 1 < M := Nat.cast_lt.mp h1
    omega
  choose c_wit hc_mem hc_agree hc_unexp using hS
  let c : F → ι → F := fun β => if h : β ∈ S then c_wit β h else 0
  have hc_mem' : ∀ β ∈ S, c β ∈ C := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]
    exact hc_mem β hβ
  have hc_agree' : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β) := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]
    exact hc_agree β hβ
  have hc_unexp' : ∀ β ∈ S, ∀ v : Fin (r + 1) → ι → F,
      IsCorrAgreeWt C w A_thr u v → c β ≠ curveEval v β := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]
    exact hc_unexp β hβ
  let GoodT := (S.powersetCard (r + 2)).filter (fun T =>
    n - d < (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card)
  have hGoodT_lb := card_goodTuples_ge_of_jensen hn hdn hB hA w hw u c S hc_agree'
    hη_pos hM2
  obtain ⟨R, hRPR, hRext⟩ := exists_good_extension_base S r hM_ge_r2 GoodT
    (Finset.filter_subset _ _) hGoodT_lb
  have hKgt : r * (B * n - A_thr + 1) <
      r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card := by
    have hM1 : (2 * δ / η) * (r * ((B * n - A_thr + 1 : ℕ) : ℝ)) < (M : ℝ) - (r + 1 : ℝ) := by
      have : 0 < 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η := by positivity
      have heq : (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ)) / η =
          (2 * δ / η) * (r * ((B * n - A_thr + 1 : ℕ) : ℝ)) := by ring
      linarith
    have hmul := mul_lt_mul_of_pos_left hM1 (div_pos hη_pos (by positivity : 0 < 2 * δ))
    have hcancel : (η / (2 * δ)) * ((2 * δ / η) * ((r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ))) =
        (r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ) := by
      field_simp [hη_pos.ne', hδ_pos.ne']
    have hRext' : (η / (2 * δ)) * ((M : ℝ) - (r + 1 : ℝ)) ≤
        ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) := hRext
    have hreal : ((r * (B * n - A_thr + 1) : ℕ) : ℝ) <
        ((r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℕ) : ℝ) := by
      push_cast at hmul hcancel ⊢
      linarith
    exact_mod_cast hreal
  obtain ⟨hRS, hRcard⟩ := Finset.mem_powersetCard.mp hRPR
  obtain ⟨hcorr, hRcoll⟩ := corrAgreeWt_of_good_extensions hmin w hw u c S R hRS hRcard
    hc_mem' hc_agree' GoodT
    (fun T hT => ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1,
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2, (Finset.mem_filter.mp hT).2⟩)
    hKgt
  obtain ⟨β₀, hβ₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  exact hc_unexp' β₀ (hRS hβ₀) _ hcorr (hRcoll β₀ hβ₀)

/-- **Corollary 2 (Affine-Line MCA Beyond `δ/3` and Past the Unique-Decoding Radius `δ/2`).**
Instantiating Theorem 1 at `r = 1`, `B = 1`, `w ≡ 1` yields full unweighted Mutual Correlated
Agreement for affine lines in every linear code up to `(1 - e/n)^3 > 1 - d/n`, strictly beating
`δ/3` for all `δ ∈ (0, 1)` and strictly exceeding `δ/2` for all `δ > 3 - √5`. -/
theorem unweighted_mca_line_beyond_unique
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u : Fin 2 → ι → F) (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e ∧
      ∀ v : Fin 2 → ι → F, IsCorrAgree C e u v → c ≠ curveEval v β) :
    (S.card : ℝ) ≤ curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) := by
  have hη' : 0 < (((Fintype.card ι - e : ℕ) : ℝ) / ((1 : ℕ) * Fintype.card ι)) ^ (1 + 2) -
      (1 - (d : ℝ) / Fintype.card ι) := by
    rw [unitWeight_gap_eq hn he]
    exact hη
  refine weighted_mca_curve_linear hn hd hdn le_rfl one_pos (by omega) hmin
    (fun _ => 1) (fun _ => le_rfl) hη' u S (fun β hβ => ?_)
  rcases hS β hβ with ⟨c, hcC, hdist, hunexp⟩
  refine ⟨c, hcC, ?_, fun v hv => hunexp v (isCorrAgree_of_wt_one he hv)⟩
  have hcompl := wtAgree_one_add_hammingDist (curveEval u β) c
  omega

/-- **Theorem 7 (Universal Relaxed Correlated-Agreement Ceiling Above `θ_{r+2}(δ)`).**
For any linear code `C` (without any minimum-distance assumption) and any `M ≥ r + 1` points
`S ⊆ F` where `curveEval u β` lies within distance `e` of `C`, there exists a codeword tuple
`v : Fin (r + 1) → ι → F` in `C` whose correlated disagreement fraction is at most
`1 - (∏_{j=0}^r max 0 (M * (1 - e/n) - j)) / (∏_{j=0}^r (M - j))`. -/
theorem relaxed_correlatedAgreement_curve_universal
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {r e : ℕ}
    (hn : 0 < Fintype.card ι) (he : e ≤ Fintype.card ι)
    (u : Fin (r + 1) → ι → F) (S : Finset F) (hM : r + 1 ≤ S.card)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e) :
    ∃ v : Fin (r + 1) → ι → F, (∀ j, v j ∈ C) ∧
      ((Finset.univ.filter (fun i => ∃ j, u j i ≠ v j i)).card : ℝ) / (Fintype.card ι : ℝ) ≤
        1 - (∏ j ∈ Finset.range (r + 1),
              max (0 : ℝ) ((S.card : ℝ) * (1 - (e : ℝ) / Fintype.card ι) - (j : ℝ))) /
            (∏ j ∈ Finset.range (r + 1), ((S.card : ℝ) - (j : ℝ))) := by
  classical
  set n := Fintype.card ι
  set M := S.card
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  choose c_wit hc_mem hc_dist using hS
  let c : F → ι → F := fun β => if h : β ∈ S then c_wit β h else 0
  have hc_mem' : ∀ β ∈ S, c β ∈ C := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]
    exact hc_mem β hβ
  have hc_wt : ∀ β ∈ S, n - e ≤ wtAgree (fun _ => 1) (curveEval u β) (c β) := fun β hβ => by
    have hcompl := wtAgree_one_add_hammingDist (curveEval u β) (c β)
    have hdist : hammingDist (curveEval u β) (c β) ≤ e := by
      simp only [c, hβ, ↓reduceDIte]
      exact hc_dist β hβ
    omega
  let g : ι → ℕ := fun i => (S.filter (fun β => curveEval u β i = c β i)).card
  have hsum_g : (M : ℝ) * (1 - (e : ℝ) / n) ≤ (∑ i : ι, (g i : ℝ)) / n := by
    have havg := weighted_avg_agree_le hn one_pos (fun _ => 1) (fun _ => le_rfl) u c S hc_wt
    rwa [Nat.cast_one, one_mul, ← one_sub_natDiv_eq_sub_div hn he] at havg
  have hjensen := jensen_choose_sum hn (r + 1) g ((M : ℝ) * (1 - (e : ℝ) / n)) hsum_g
  let PR := S.powersetCard (r + 1)
  let sharedAgree : Finset F → ℕ :=
    fun R => (Finset.univ.filter (fun i : ι => ∀ β ∈ R, curveEval u β i = c β i)).card
  have hPR_card : PR.card = Nat.choose M (r + 1) := Finset.card_powersetCard _ _
  have hPR_pos : 0 < PR.card := by
    rw [hPR_card]
    exact Nat.choose_pos hM
  have hprod_M : (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ))) =
      ((Nat.factorial (r + 1) : ℕ) : ℝ) * (PR.card : ℝ) := by
    rw [hPR_card, ← fallingMax_natCast (r + 1) M, fallingMax_natCast_eq_prod hM]
  have hsum_ge : (PR.card : ℝ) * ((n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
      (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) ≤
      ∑ R ∈ PR, (sharedAgree R : ℝ) := by
    have hfact_pos : (0 : ℝ) < ((Nat.factorial (r + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hPR_ne : (PR.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hPR_pos).ne'
    have hcast : ∑ R ∈ PR, (sharedAgree R : ℝ) =
        ∑ i : ι, ((Nat.choose (g i) (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast sum_sharedAgree_powersetCard u c S
    rw [hcast, hprod_M,
      show (PR.card : ℝ) * ((n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          (((Nat.factorial (r + 1) : ℕ) : ℝ) * (PR.card : ℝ))) =
        (n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          ((Nat.factorial (r + 1) : ℕ) : ℝ) by field_simp [hfact_pos.ne', hPR_ne]]
    exact (div_le_iff₀' hfact_pos).mpr hjensen
  obtain ⟨R, hRPR, hRagr⟩ :=
    Finset.exists_le_of_card_mul_le_sum (Finset.card_pos.mp hPR_pos) hsum_ge
  obtain ⟨hRS, hRcard⟩ := Finset.mem_powersetCard.mp hRPR
  let v := lagrangeCodeTuple (r := r) R c
  refine ⟨v, fun j => lagrangeCodeTuple_mem R c (fun β hβ => hc_mem' β (hRS hβ)) j, ?_⟩
  have hcard_agr : sharedAgree R ≤
      (Finset.univ.filter (fun i : ι => ∀ j : Fin (r + 1), u j i = v j i)).card := by
    refine Finset.card_le_card (fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lagrange_coeff_eq_of_agree hRcard u c i hi
  have hcompl :
      (Finset.univ.filter (fun i : ι => ∀ j : Fin (r + 1), u j i = v j i)).card +
        (Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card = n := by
    convert card_disagree_add_agree u v
  have hdis_real :
      ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) ≤
      (n : ℝ) - (sharedAgree R : ℝ) := by
    have hle_nat : (Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card +
        sharedAgree R ≤ n := by omega
    have hcast :
        ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) +
        (sharedAgree R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_nat
    linarith
  rw [div_le_iff₀ hn_pos]
  have hRHS_eq : (1 - fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
      (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) * (n : ℝ) =
      (n : ℝ) - (n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
        (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ))) := by ring
  have hbound :
      ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) ≤
        (1 - fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) * (n : ℝ) := by
    rw [hRHS_eq]
    linarith
  simpa only [fallingMax, M, n] using hbound

end Cslib.Code.LinearCodeIOPP
