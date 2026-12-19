/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Khrapchenko
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Internal.Common
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogbSqrt

/-!
# Håstad's Conditional Size-Tail Estimate (Lemma 6.1)

Defines the size-tail event `sizeGe` and proves Håstad's conditional tail estimate
[Hastad1998, Lemma 6.1, author's PDF p. 7]: under any filter `Δ`,
`Pr[L(φ|_ρ) ≥ 2 | Δ] ≤ q² L √(log₂ L)` whenever `2 q √(L log₂ L) ≤ 1`.

## Main definitions

- `Cslib.Circuits.Formula.Hastad.sizeGe`: the event `{ρ | s ≤ L(φ|_ρ)}` of restrictions
  leaving at least `s` leaves in a simplified De Morgan formula.

## Main results

- `Cslib.Circuits.Formula.Hastad.rpCondProb_sizeGe_two_le`: a size-tail estimate from
  [Hastad1998, Lemma 6.1, author's PDF p. 7] bounding
  `Pr[L(φ|_ρ) ≥ 2 | Δ] ≤ q² L √(log₂ L)` under any filter `Δ` when `2 q √(L log₂ L) ≤ 1`.

## References

- [Hastad1998] J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1), 48–64 (1998).
-/

public section

namespace Cslib.Circuits.Formula.Hastad

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Finset Function
open Cslib.ForMathlib.Real (one_le_logb_two logb_two_mul sqrt_le_mul_sqrt)
open Internal

variable {n : ℕ}

/-- Restrictions leaving at least `s` leaves in `φ|_ρ`. -/
@[expose] def sizeGe (φ : DMFormula n) (s : ℕ) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ => s ≤ (simplifyRestrict ρ φ).leafSize

/-- Restrictions making `φ|_ρ` equal a single literal `(i, neg)`. -/
private def isLitSet (φ : DMFormula n) (i : Fin n) (neg : Bool) :
    Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ => simplifyRestrict ρ φ = .lit i neg

/-- Lemma 6.1 tail upper bound `q² L √(log₂ L)`. -/
private noncomputable abbrev sizeGe2Rhs (p : ℝ) (L : ℕ) : ℝ :=
  (qParam p) ^ 2 * (L : ℝ) * Real.sqrt (Real.logb 2 (L : ℝ))

private theorem sizeGe_dual (φ : DMFormula n) (s : ℕ) : sizeGe φ.dual s = sizeGe φ s :=
  Finset.ext fun _ => by simp [sizeGe, simplifyRestrict_dual, DMFormula.leafSize_dual]

private theorem sizeGe_and_comm (φ₁ φ₂ : DMFormula n) (s : ℕ) :
    sizeGe (φ₁.and φ₂) s = sizeGe (φ₂.and φ₁) s :=
  Finset.ext fun ρ => by
    simp only [sizeGe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [simplifyRestrict_and_comm_leafSize ρ φ₁ φ₂]

private theorem rpCondProb_sizeGe_one_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (hs2 : rpCondProb p (sizeGe φ 2) Δ ≤ sizeGe2Rhs p φ.leafSize)
    (hq : hastadThresh p φ.leafSize ≤ 1) :
    rpCondProb p (sizeGe φ 1) Δ ≤ qParam p * Real.sqrt (φ.leafSize : ℝ) := by
  have hsub : sizeGe φ 1 ⊆ Cset φ Finset.univ ∪ sizeGe φ 2 := fun ρ hρ => by
    simp only [sizeGe, Cset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hρ ⊢
    omega
  have hC : rpCondProb p (Cset φ Finset.univ) Δ ≤ qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
    rw [rpCondProb_Cset_univ]
    exact rpCondProb_leafSize_eq_one_le_half hp0 hp1 hΔ
  have hq0 := qParam_nonneg hp0 hp1
  have hmul := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ qParam p * Real.sqrt φ.leafSize)
  rw [hastadThresh, Real.sqrt_mul (Nat.cast_nonneg _)] at hmul
  have hsq : qParam p * Real.sqrt (φ.leafSize : ℝ) *
      (2 * qParam p * (Real.sqrt (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)))) =
      2 * sizeGe2Rhs p φ.leafSize := by
    rw [sizeGe2Rhs]
    linear_combination (2 * (qParam p) ^ 2 * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))) *
      Real.mul_self_sqrt (Nat.cast_nonneg φ.leafSize)
  linarith [rpCondProb_mono hp0 hp1.le hsub Δ,
    rpCondProb_union_le hp0 hp1.le (Cset φ Finset.univ) (sizeGe φ 2) Δ]

private theorem sqrt_log_step_bound {L₁ L₂ : ℕ} (h1 : 1 ≤ L₁) (h2 : 2 ≤ L₂) (h12 : L₁ ≤ L₂) :
    Real.sqrt (Real.logb 2 (L₁ : ℝ)) + 1 / (4 * Real.sqrt (Real.logb 2 (L₂ : ℝ))) ≤
      Real.sqrt (Real.logb 2 ((L₁ + L₂ : ℕ) : ℝ)) := by
  rw [Nat.cast_add]
  have hlog2 := one_le_logb_two (Nat.ofNat_le_cast.mpr h2)
  have hlog1 := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr h1)
  have h12r : (L₁ : ℝ) ≤ L₂ := Nat.cast_le.mpr h12
  have hlog_lo : Real.logb 2 (L₁ : ℝ) + 1 ≤ Real.logb 2 ((L₁ : ℝ) + L₂) := by
    have := logb_two_mul (Nat.cast_pos.mpr h1).ne'
    linarith [Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show 2 * (L₁ : ℝ) ≤ L₁ + L₂ by linarith)]
  have hlog_hi : Real.logb 2 ((L₁ : ℝ) + L₂) ≤ 4 * Real.logb 2 (L₂ : ℝ) := by
    have := logb_two_mul (Nat.cast_pos.mpr (by omega : 0 < L₂)).ne'
    linarith [Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show (L₁ : ℝ) + L₂ ≤ 2 * L₂ by linarith)]
  set u := Real.sqrt (Real.logb 2 (L₁ : ℝ))
  set v := Real.sqrt (Real.logb 2 ((L₁ : ℝ) + L₂))
  set w := Real.sqrt (Real.logb 2 (L₂ : ℝ))
  have hv1 : 1 ≤ v := by simpa [v] using Real.sqrt_le_sqrt (show 1 ≤ Real.logb 2 _ by linarith)
  have huv : u ^ 2 + 1 ≤ v ^ 2 := by
    rw [Real.sq_sqrt hlog1, Real.sq_sqrt (by linarith)]
    exact hlog_lo
  have hv_le_2w : v ≤ 2 * w := sqrt_le_mul_sqrt zero_le_two (by linarith)
  have h1_step : 1 / (2 * v) ≤ v - u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.sqrt_nonneg (Real.logb 2 (L₁ : ℝ)), hv1, huv]
  have h2_step : 1 / (4 * w) ≤ 1 / (2 * v) := one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

private theorem qParam_sqrt_quad_le {q L₁ L₂ log₂ t : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hlog : 0 < log₂) (ht : 0 ≤ t) :
    (1 - t) * (q ^ 2 * L₂ * Real.sqrt log₂) + q ^ 2 * Real.sqrt (L₁ * L₂) * Real.sqrt t ≤
      q ^ 2 * L₂ * Real.sqrt log₂ + q ^ 2 * L₁ / (4 * Real.sqrt log₂) := by
  set s := Real.sqrt log₂
  set r := Real.sqrt L₂ * Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr hlog
  have h : Real.sqrt L₁ * r - t * (L₂ * s) ≤ L₁ / (4 * s) := by
    rw [le_div_iff₀ (by positivity)]
    have hquad : 0 ≤ (2 * s * r - Real.sqrt L₁) ^ 2 := sq_nonneg _
    have hr : r ^ 2 = L₂ * t := by
      dsimp only [r]
      rw [mul_pow, Real.sq_sqrt hL₂, Real.sq_sqrt ht]
    rw [sub_sq, mul_pow, mul_pow, hr, Real.sq_sqrt hL₁] at hquad
    linarith
  have hq := mul_le_mul_of_nonneg_left h (sq_nonneg q)
  rw [Real.sqrt_mul hL₁]
  linarith [show q ^ 2 * (L₁ / (4 * s)) = q ^ 2 * L₁ / (4 * s) by ring]

private theorem rpCondProb_lit_inter_sizeGe_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} {Δ₀ : Finset (PartialAssignment (Fin n))} (hΔ₀ : IsFilter Δ₀)
    (i : Fin n) (neg : Bool) (hq2 : hastadThresh p ψ₂.leafSize ≤ 1)
    (ih : ∀ {χ : DMFormula n}, χ.NoConst → χ.leafSize ≤ ψ₂.leafSize →
      ∀ {Δ''}, IsFilter Δ'' → hastadThresh p χ.leafSize ≤ 1 →
      rpCondProb p (sizeGe χ 2) Δ'' ≤ sizeGe2Rhs p χ.leafSize) :
    rpProb p ((Δ₀ ∩ isLitSet ψ₁ i neg) ∩ sizeGe (ψ₁.and ψ₂) 2) ≤
      rpProb p (Δ₀ ∩ isLitSet ψ₁ i neg) * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
  let χ := simplifyRestrict (single i (!neg)) ψ₂
  have hsub_ev : (Δ₀ ∩ isLitSet ψ₁ i neg) ∩ sizeGe (ψ₁.and ψ₂) 2 ⊆
      sizeGe χ 1 ∩ (Δ₀ ∩ isLitSet ψ₁ i neg) := fun ρ hρ => by
    simp only [Finset.mem_inter, sizeGe, isLitSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hρ ⊢
    refine ⟨?_, hρ.1⟩
    have hcomp : Compatible ρ (single i (!neg)) :=
      (compatible_single_of_eq_none (eq_none_of_simplifyRestrict_eq_lit hρ.1.2)).symm
    rw [show simplifyRestrict ρ χ = simplifyRestrict (single i (!neg)) (simplifyRestrict ρ ψ₂) by
      rw [simplifyRestrict_simplifyRestrict ψ₂, simplifyRestrict_simplifyRestrict ψ₂,
        hcomp.union_comm]]
    by_contra hlt
    obtain ⟨c, hc_res⟩ := (isConstOrNoConst_simplifyRestrict (single i (!neg))
      (simplifyRestrict ρ ψ₂)).leafSize_eq_zero_iff.mp (by omega)
    rcases isConstOrNoConst_simplifyRestrict ρ ψ₂ with ⟨b, hb⟩ | hnc₂
    · rw [simplifyRestrict_and, hρ.1.2, hb] at hρ
      cases b <;> simp at hρ
    · have hne : ∀ b, simplifyRestrict ρ ψ₂ ≠ .const b := fun b hb => by
        rw [hb] at hnc₂
        exact hnc₂
      rw [simplifyRestrict_and_lit_nonconst hρ.1.2 hne, hc_res] at hρ
      cases c <;> simp at hρ
  have hEindep : ∀ ρ x, update ρ i x ∈ sizeGe χ 1 ↔ ρ ∈ sizeGe χ 1 := fun ρ x => by
    have hnotin : i ∉ χ.vars :=
      not_mem_vars_simplifyRestrict_of_eq_some (b := !neg) (by simp [single]) ψ₂
    simp only [sizeGe, Finset.mem_filter, Finset.mem_univ, true_and,
      simplifyRestrict_update_of_not_mem_vars ρ hnotin x]
  have hcond_le : rpCondProb p (sizeGe χ 1) (Δ₀ ∩ isLitSet ψ₁ i neg) ≤
      qParam p * Real.sqrt (ψ₂.leafSize : ℝ) := by
    rw [rpCondProb_eq_liftFilter hp0 (S := Δ₀ ∩ isLitSet ψ₁ i neg)
      (fun ρ hρ => eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_inter.mp hρ).2).2)
      hEindep]
    rcases isConstOrNoConst_simplifyRestrict (single i (!neg)) ψ₂ with ⟨b, hb⟩ | hχnc
    · have h0 : sizeGe χ 1 = ∅ := Finset.ext fun _ => by simp [sizeGe, χ, hb]
      rw [h0, rpCondProb_empty]
      exact mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _)
    · have hχ_le := leafSize_simplifyRestrict_le (single i (!neg)) ψ₂
      have hχq := hastadThresh_mono hp0.le hp1 hχnc.one_le_leafSize hχ_le hq2
      have hlift : IsFilter (liftFilter (Δ₀ ∩ isLitSet ψ₁ i neg) i) := by
        convert isFilter_liftFilter_eq_lit hΔ₀ ψ₁ i neg using 2
        ext ρ
        simp [isLitSet]
      exact (rpCondProb_sizeGe_one_le_mul hp0.le hp1 hlift (ih hχnc hχ_le hlift hχq) hχq).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hχ_le))
          (qParam_nonneg hp0.le hp1))
  calc rpProb p ((Δ₀ ∩ isLitSet ψ₁ i neg) ∩ sizeGe (ψ₁.and ψ₂) 2)
      ≤ rpProb p (sizeGe χ 1 ∩ (Δ₀ ∩ isLitSet ψ₁ i neg)) := rpProb_mono hp0.le hp1.le hsub_ev
    _ = rpCondProb p (sizeGe χ 1) (Δ₀ ∩ isLitSet ψ₁ i neg) * rpProb p (Δ₀ ∩ isLitSet ψ₁ i neg) :=
        (rpCondProb_mul_rpProb p _ _
          (rpProb_inter_eq_zero_of_rpProb_eq_zero hp0.le hp1.le _ _)).symm
    _ ≤ rpProb p (Δ₀ ∩ isLitSet ψ₁ i neg) * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hcond_le (rpProb_nonneg hp0.le hp1.le _)

private theorem rpCondProb_cset_inter_sizeGe_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} {Δ₀ : Finset (PartialAssignment (Fin n))} (hΔ₀ : IsFilter Δ₀)
    (hq2 : hastadThresh p ψ₂.leafSize ≤ 1)
    (ih : ∀ {χ : DMFormula n}, χ.NoConst → χ.leafSize ≤ ψ₂.leafSize →
      ∀ {Δ''}, IsFilter Δ'' → hastadThresh p χ.leafSize ≤ 1 →
      rpCondProb p (sizeGe χ 2) Δ'' ≤ sizeGe2Rhs p χ.leafSize) :
    rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ₀ ≤
      rpCondProb p (Cset ψ₁ Finset.univ) Δ₀ * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
  by_cases hΔ0 : rpProb p Δ₀ = 0
  · simp [rpCondProb, hΔ0]
  have hpart_ev : (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) ∩ Δ₀ ⊆
      (Finset.univ : Finset (Fin n × Bool)).biUnion
        fun q => (Δ₀ ∩ isLitSet ψ₁ q.1 q.2) ∩ sizeGe (ψ₁.and ψ₂) 2 := fun ρ hρ => by
    simp only [mem_inter, Cset, mem_filter, mem_univ, true_and] at hρ
    obtain ⟨i, neg, hlit⟩ := (isConstOrNoConst_simplifyRestrict ρ ψ₁).eq_lit_of_leafSize_eq_one
      hρ.1.1
    exact mem_biUnion.mpr ⟨⟨i, neg⟩, mem_univ _,
      mem_inter.mpr ⟨mem_inter.mpr ⟨hρ.2, by simp [isLitSet, hlit]⟩, hρ.1.2⟩⟩
  have hdisj : ((Finset.univ : Finset (Fin n × Bool)) : Set (Fin n × Bool)).PairwiseDisjoint
      fun q => Δ₀ ∩ isLitSet ψ₁ q.1 q.2 := fun q₁ _ q₂ _ hne =>
    Finset.disjoint_left.mpr fun ρ h1 h2 => by
      simp only [mem_inter, isLitSet, mem_filter, mem_univ, true_and] at h1 h2
      have heq := h1.2.symm.trans h2.2
      exact hne (Prod.ext (by injection heq) (by injection heq))
  have hsum_cset : ∑ q : Fin n × Bool, rpProb p (Δ₀ ∩ isLitSet ψ₁ q.1 q.2) ≤
      rpProb p (Cset ψ₁ Finset.univ ∩ Δ₀) := by
    unfold rpProb
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
      fun ρ _ _ => rpWeight_nonneg hp0.le hp1.le ρ
    rcases mem_biUnion.mp hρ with ⟨⟨i, neg⟩, _, hmem⟩
    simp only [mem_inter, isLitSet, Cset, mem_filter, mem_univ, true_and] at hmem ⊢
    exact ⟨by simp [hmem.2], hmem.1⟩
  have hprob_total : rpProb p ((Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) ∩ Δ₀) ≤
      rpProb p (Cset ψ₁ Finset.univ ∩ Δ₀) * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) :=
    calc _ ≤ ∑ q : Fin n × Bool, rpProb p ((Δ₀ ∩ isLitSet ψ₁ q.1 q.2) ∩ sizeGe (ψ₁.and ψ₂) 2) :=
          (rpProb_mono hp0.le hp1.le hpart_ev).trans (rpProb_biUnion_le hp0.le hp1.le _ _)
      _ ≤ (∑ q : Fin n × Bool, rpProb p (Δ₀ ∩ isLitSet ψ₁ q.1 q.2)) *
            (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun q _ =>
            rpCondProb_lit_inter_sizeGe_le hp0 hp1 hΔ₀ q.1 q.2 hq2 ih
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum_cset
          (mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _))
  simp only [rpCondProb, hΔ0, ↓reduceIte, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hprob_total (rpProb_nonneg hp0.le hp1.le _)

private theorem rpCondProb_sizeGe_two_le_one_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} (hL1_1 : ψ₁.leafSize = 1) (hL2_1 : ψ₂.leafSize = 1)
    {Δ' : Finset (PartialAssignment (Fin n))} (hΔ' : IsFilter Δ')
    (hsplit_lit : rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ))) :
    rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤ sizeGe2Rhs p (ψ₁.and ψ₂).leafSize := by
  have hsub2 : sizeGe (ψ₁.and ψ₂) 2 ⊆ Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2 := fun ρ hρ => by
    simp only [Finset.mem_inter, sizeGe, Cset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hρ ⊢
    have := leafSize_simplifyRestrict_and_le ρ ψ₁ ψ₂
    have := hL1_1 ▸ leafSize_simplifyRestrict_le ρ ψ₁
    have := hL2_1 ▸ leafSize_simplifyRestrict_le ρ ψ₂
    exact ⟨by omega, hρ⟩
  have hC : rpCondProb p (Cset ψ₁ Finset.univ) Δ' ≤ qParam p / 2 := by
    rw [rpCondProb_Cset_univ]
    simpa [hL1_1] using rpCondProb_leafSize_eq_one_le_half hp0 hp1 (φ := ψ₁) hΔ'
  have hsum_2 : (ψ₁.and ψ₂).leafSize = 2 := by simp [DMFormula.leafSize, hL1_1, hL2_1]
  calc rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ'
      ≤ rpCondProb p (Cset ψ₁ Finset.univ) Δ' * qParam p := by
        simpa [hL2_1] using (rpCondProb_mono hp0 hp1.le hsub2 Δ').trans hsplit_lit
    _ ≤ (qParam p / 2) * qParam p := mul_le_mul_of_nonneg_right hC (qParam_nonneg hp0 hp1)
    _ ≤ sizeGe2Rhs p (ψ₁.and ψ₂).leafSize := by
        simp only [sizeGe2Rhs, hsum_2, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two,
          Real.sqrt_one, mul_one]
        nlinarith [sq_nonneg (qParam p)]

private theorem sizeGe_and_two_subset (ψ₁ ψ₂ : DMFormula n) :
    sizeGe (ψ₁.and ψ₂) 2 ⊆ sizeGe ψ₁ 2 ∪ (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) ∪
      (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) := fun ρ hρ => by
  simp only [mem_union, mem_inter, sizeGe, Bset, Cset, mem_filter, mem_univ, true_and] at hρ ⊢
  rcases lt_trichotomy (simplifyRestrict ρ ψ₁).leafSize 1 with h0 | h1 | hgt1
  · obtain ⟨c, hc⟩ := (isConstOrNoConst_simplifyRestrict ρ ψ₁).leafSize_eq_zero_iff.mp (by omega)
    cases c <;> rw [simplifyRestrict_and, hc] at hρ
    · cases hρ
    · exact Or.inl (Or.inr ⟨hc, hρ⟩)
  · exact Or.inr ⟨h1, hρ⟩
  · exact Or.inl (Or.inl hgt1)

private theorem rpCondProb_sizeGe_two_le_and_ge_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hψ₂ : ψ₂.NoConst)
    (h12 : ψ₁.leafSize ≤ ψ₂.leafSize) (hL2_ge2 : 2 ≤ ψ₂.leafSize)
    {Δ' : Finset (PartialAssignment (Fin n))} (hΔ' : IsFilter Δ')
    (h1_ih : rpCondProb p (sizeGe ψ₁ 2) Δ' ≤ sizeGe2Rhs p ψ₁.leafSize)
    (h2_ih : rpCondProb p (sizeGe ψ₂ 2) (Bset ψ₁ Finset.univ ∩ Δ') ≤ sizeGe2Rhs p ψ₂.leafSize)
    (hsplit_lit : rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ))) :
    rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤ sizeGe2Rhs p (ψ₁.and ψ₂).leafSize := by
  set L₁ : ℝ := (ψ₁.leafSize : ℝ)
  set L₂ : ℝ := (ψ₂.leafSize : ℝ)
  set u := Real.sqrt (Real.logb 2 L₁)
  set v := Real.sqrt (Real.logb 2 L₂)
  set w := Real.sqrt (Real.logb 2 (L₁ + L₂))
  set q := qParam p
  set b := rpCondProb p (Bset ψ₁ Finset.univ) Δ'
  have hq0 : 0 ≤ q := qParam_nonneg hp0 hp1
  have hsum_ev : rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      rpCondProb p (sizeGe ψ₁ 2) Δ' + rpCondProb p (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) Δ' +
        rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' := by
    linarith [rpCondProb_mono hp0 hp1.le (sizeGe_and_two_subset ψ₁ ψ₂) Δ',
      rpCondProb_union_le hp0 hp1.le (sizeGe ψ₁ 2 ∪ (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2))
        (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ',
      rpCondProb_union_le hp0 hp1.le (sizeGe ψ₁ 2) (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) Δ']
  have hB : rpCondProb p (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) Δ' ≤ b * (q ^ 2 * L₂ * v) := by
    rw [Finset.inter_comm, rpCondProb_inter_eq_mul hp0 hp1.le]
    exact mul_le_mul_of_nonneg_left h2_ih (rpCondProb_nonneg hp0 hp1.le _ _)
  have hC : rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      q ^ 2 * Real.sqrt (L₁ * L₂) * Real.sqrt (1 - b) := by
    have hkw := rpCondProb_leafSize_eq_one_le hp0 hp1 (φ := ψ₁) hΔ'
    rw [← rpCondProb_Cset_univ, ← rpCondProb_Aset_univ, ← rpCondProb_Bset_univ] at hkw
    have hsum := rpCondProb_disjoint_add_le_one hp0 hp1.le (Aset_disjoint_Bset ψ₁ Finset.univ) Δ'
    have hC_kw : rpCondProb p (Cset ψ₁ Finset.univ) Δ' ≤ q * Real.sqrt (L₁ * (1 - b)) :=
      hkw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [rpCondProb_nonneg hp0 hp1.le (Aset ψ₁ Finset.univ) Δ',
            rpCondProb_nonneg hp0 hp1.le (Bset ψ₁ Finset.univ) Δ',
            rpCondProb_le_one hp0 hp1.le (Bset ψ₁ Finset.univ) Δ'])
          (Nat.cast_nonneg _))) hq0)
    calc _ ≤ (q * Real.sqrt (L₁ * (1 - b))) * (q * Real.sqrt L₂) :=
          hsplit_lit.trans (mul_le_mul_of_nonneg_right hC_kw (by positivity))
      _ = q ^ 2 * Real.sqrt (L₁ * L₂) * Real.sqrt (1 - b) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
          ring
  have hquad := qParam_sqrt_quad_le (q := q) (Nat.cast_nonneg ψ₁.leafSize)
    (Nat.cast_nonneg ψ₂.leafSize)
    (lt_of_lt_of_le zero_lt_one (one_le_logb_two (Nat.ofNat_le_cast.mpr hL2_ge2)))
    (sub_nonneg.mpr (rpCondProb_le_one hp0 hp1.le (Bset ψ₁ Finset.univ) Δ'))
  rw [show 1 - (1 - b) = b from by ring] at hquad
  have hL₁ := mul_le_mul_of_nonneg_left (show u + 1 / (4 * v) ≤ w by
    simpa only [u, v, w, L₁, L₂, Nat.cast_add] using
      sqrt_log_step_bound hψ₁.one_le_leafSize hL2_ge2 h12) (by positivity : 0 ≤ q ^ 2 * L₁)
  have hL₂ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.logb_le_logb_of_le one_lt_two
    (Nat.cast_pos.mpr hψ₂.one_le_leafSize) (by linarith [show 0 ≤ L₁ by positivity])) : v ≤ w)
    (by positivity : 0 ≤ q ^ 2 * L₂)
  rw [sizeGe2Rhs, DMFormula.leafSize_and, Nat.cast_add]
  simp only [div_eq_mul_inv, one_mul, mul_add] at hquad hL₁
  linarith only [hsum_ev, h1_ih, hB, hC, hquad, hL₁, hL₂]

/-- **Håstad (1998) Lemma 6.1:** Probability bound `Pr[L(φ|_ρ) ≥ 2 | Δ] ≤ q² L √(log₂ L)`
under any filter `Δ`, provided `2 q √(L log₂ L) ≤ 1`. -/
theorem rpCondProb_sizeGe_two_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : DMFormula n} (hφ : φ.NoConst)
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (hq : 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1) :
    rpCondProb p (sizeGe φ 2) Δ ≤
      (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) := by
  revert Δ hΔ hq
  refine dmFormula_noConst_ind_ordered
    (P := fun ψ => ∀ {Δ}, IsFilter Δ → hastadThresh p ψ.leafSize ≤ 1 →
      rpCondProb p (sizeGe ψ 2) Δ ≤ sizeGe2Rhs p ψ.leafSize)
    ?_ ?_ ?_ ?_ hφ
  · intro ψ h Δ hΔ hq
    simpa [sizeGe_dual, DMFormula.leafSize_dual] using
      h hΔ (by simpa [DMFormula.leafSize_dual] using hq)
  · intro ψ₁ ψ₂ h Δ hΔ hq
    have hcomm : (ψ₂.and ψ₁).leafSize = (ψ₁.and ψ₂).leafSize := Nat.add_comm _ _
    rw [sizeGe_and_comm, ← hcomm]
    exact h hΔ (by rwa [hcomm])
  · intro i neg Δ _ _
    have h0 : sizeGe (.lit i neg) 2 = ∅ := Finset.ext fun ρ => by
      have hle : (simplifyRestrict ρ (.lit i neg)).leafSize ≤ 1 := by
        rw [simplifyRestrict_lit]
        cases ρ i <;> simp
      simp only [sizeGe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      omega
    rw [h0, rpCondProb_empty]
    simp [sizeGe2Rhs]
  · intro ψ₁ ψ₂ hψ₁ hψ₂ h12 ih Δ' hΔ' hq'
    have h1p := hψ₁.one_le_leafSize
    have h2p := hψ₂.one_le_leafSize
    have hq1 := hastadThresh_mono hp0.le hp1 h1p (by simp [DMFormula.leafSize]) hq'
    have hq2 := hastadThresh_mono hp0.le hp1 h2p (by simp [DMFormula.leafSize]) hq'
    have hlt1 : ψ₁.leafSize < (ψ₁.and ψ₂).leafSize := Nat.lt_add_of_pos_right h2p
    have hlt2 : ψ₂.leafSize < (ψ₁.and ψ₂).leafSize := Nat.lt_add_of_pos_left h1p
    have hsplit := rpCondProb_cset_inter_sizeGe_le (ψ₁ := ψ₁) hp0 hp1 hΔ' hq2
      (fun {χ} hχnc hle {Δ''} hΔ'' hχq => ih χ hχnc (lt_of_le_of_lt hle hlt2) hΔ'' hχq)
    by_cases hL2_1 : ψ₂.leafSize = 1
    · exact rpCondProb_sizeGe_two_le_one_one hp0.le hp1 (by omega) hL2_1 hΔ' hsplit
    · have hBfilt := isFilter_inter (isFilter_filter_simplifyRestrict_eq_const ψ₁ true) hΔ'
      exact rpCondProb_sizeGe_two_le_and_ge_two hp0.le hp1 hψ₁ hψ₂ h12 (by omega) hΔ'
        (ih ψ₁ hψ₁ hlt1 hΔ' hq1) (ih ψ₂ hψ₂ hlt2 hBfilt hq2) hsplit

end Cslib.Circuits.Formula.Hastad
