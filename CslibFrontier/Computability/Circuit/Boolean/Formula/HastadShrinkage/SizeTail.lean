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

/-- Restrictions in `Δ` making `φ|_ρ` equal a single literal `(i, neg)`. -/
private def isLitSet (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n)))
    (i : Fin n) (neg : Bool) : Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun ρ => simplifyRestrict ρ φ = .lit i neg

/-- Lemma 6.1 tail upper bound `q² L √(log₂ L)`. -/
private noncomputable abbrev sizeGe2Rhs (p : ℝ) (L : ℕ) : ℝ :=
  (qParam p) ^ 2 * (L : ℝ) * Real.sqrt (Real.logb 2 (L : ℝ))

@[local simp] private theorem mem_sizeGe {φ : DMFormula n} {s : ℕ}
    {ρ : PartialAssignment (Fin n)} :
    ρ ∈ sizeGe φ s ↔ s ≤ (simplifyRestrict ρ φ).leafSize := by
  simp only [sizeGe, mem_filter, mem_univ, true_and]

private theorem mem_isLitSet {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))}
    {i : Fin n} {neg : Bool} {ρ : PartialAssignment (Fin n)} :
    ρ ∈ isLitSet φ Δ i neg ↔ ρ ∈ Δ ∧ simplifyRestrict ρ φ = .lit i neg := by
  simp only [isLitSet, mem_filter]

private theorem sizeGe_eq_empty {φ : DMFormula n} {s : ℕ} (h : φ.leafSize < s) :
    sizeGe φ s = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun ρ hρ =>
    not_le.mpr ((leafSize_simplifyRestrict_le ρ φ).trans_lt h) (mem_sizeGe.mp hρ)

private theorem rpCondProb_sizeGe_one_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (hs2 : rpCondProb p (sizeGe φ 2) Δ ≤ sizeGe2Rhs p φ.leafSize)
    (hq : hastadThresh p φ.leafSize ≤ 1) :
    rpCondProb p (sizeGe φ 1) Δ ≤ qParam p * Real.sqrt (φ.leafSize : ℝ) := by
  refine ((rpCondProb_mono hp0 hp1.le ?_ Δ).trans
    (rpCondProb_union_le hp0 hp1.le (Cset φ univ) (sizeGe φ 2) Δ)).trans
    ((add_le_add ((rpCondProb_Cset_univ p φ Δ).trans_le
      (rpCondProb_leafSize_eq_one_le_half hp0 hp1 hΔ)) (hs2.trans ?_)).trans_eq (add_halves _))
  · exact fun _ hρ => mem_union.mpr ((eq_or_lt_of_le (mem_sizeGe.mp hρ)).imp
      (fun h => mem_filter.mpr ⟨mem_univ _, h.symm⟩) mem_sizeGe.mpr)
  · refine (le_of_eq ?_).trans (mul_le_of_le_one_right
      (div_nonneg (mul_nonneg (qParam_nonneg hp0 hp1) (Real.sqrt_nonneg _)) zero_le_two) hq)
    rw [sizeGe2Rhs, hastadThresh, Real.sqrt_mul (Nat.cast_nonneg _)]
    exact (congrArg (fun x => (qParam p) ^ 2 * x * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)))
      (Real.mul_self_sqrt (Nat.cast_nonneg φ.leafSize)).symm).trans (by ring)

private theorem sqrt_log_step_bound {L₁ L₂ : ℕ} (h1 : 1 ≤ L₁) (h2 : 2 ≤ L₂) (h12 : L₁ ≤ L₂) :
    Real.sqrt (Real.logb 2 (L₁ : ℝ)) + 1 / (4 * Real.sqrt (Real.logb 2 (L₂ : ℝ))) ≤
      Real.sqrt (Real.logb 2 ((L₁ + L₂ : ℕ) : ℝ)) := by
  rw [Nat.cast_add]
  have h12r : (L₁ : ℝ) ≤ L₂ := Nat.cast_le.mpr h12
  have hL₁ : (0 : ℝ) < L₁ := Nat.cast_pos.mpr h1
  have hL₂ : (0 : ℝ) < L₂ := hL₁.trans_le h12r
  have hlog1 := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr h1)
  have hlog2 := one_le_logb_two (Nat.ofNat_le_cast.mpr h2)
  have hlo := (logb_two_mul hL₁.ne').symm.trans_le <| Real.logb_le_logb_of_le one_lt_two
    (mul_pos zero_lt_two hL₁) ((two_mul _).trans_le (add_le_add le_rfl h12r))
  have hhi := (Real.logb_le_logb_of_le one_lt_two (add_pos hL₁ hL₂)
    ((add_le_add h12r le_rfl).trans_eq (two_mul _).symm)).trans_eq (logb_two_mul hL₂.ne')
  have hlog_le := (le_add_of_nonneg_left zero_le_one).trans hlo
  have huv := Real.sqrt_le_sqrt hlog_le
  have hv2w := sqrt_le_mul_sqrt zero_le_two (hhi.trans <| (add_le_add hlog2 le_rfl).trans <|
    (two_mul _).symm.trans_le <|
      mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two two_ne_zero) (zero_le_one.trans hlog2))
  refine le_sub_iff_add_le'.mp <| (div_le_iff₀'
    (mul_pos four_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le hlog2)))).mpr <|
    ((le_sub_iff_add_le.mpr hlo).trans_eq ?_).trans <| mul_le_mul_of_nonneg_right
      ((add_le_add hv2w (huv.trans hv2w)).trans_eq
        ((add_mul (2 : ℝ) 2 _).symm.trans (congrArg (· * _) (Nat.cast_add (R := ℝ) 2 2).symm)))
      (sub_nonneg.mpr huv)
  rw [← sq_sub_sq, Real.sq_sqrt (hlog1.trans hlog_le), Real.sq_sqrt hlog1]

private theorem qParam_sqrt_quad_le {q L₁ L₂ log₂ b : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hlog : 0 < log₂) (hb : b ≤ 1) :
    b * (q ^ 2 * L₂ * Real.sqrt log₂) + q * Real.sqrt (L₁ * (1 - b)) * (q * Real.sqrt L₂) ≤
      q ^ 2 * L₂ * Real.sqrt log₂ + q ^ 2 * L₁ / (4 * Real.sqrt log₂) := by
  have hs : 0 < 4 * Real.sqrt log₂ := mul_pos four_pos (Real.sqrt_pos.mpr hlog)
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hs, Real.sqrt_mul hL₁]
  refine (mul_nonneg (sq_nonneg q)
    (sq_nonneg (2 * Real.sqrt log₂ * Real.sqrt L₂ * Real.sqrt (1 - b) - Real.sqrt L₁))).trans_eq ?_
  rw [sub_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL₁, Real.sq_sqrt hL₂,
    Real.sq_sqrt (sub_nonneg.mpr hb), sub_mul, add_mul, div_mul_cancel₀ _ hs.ne']
  ring

private theorem rpCondProb_lit_inter_sizeGe_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} {Δ₀ : Finset (PartialAssignment (Fin n))} (hΔ₀ : IsFilter Δ₀)
    (i : Fin n) (neg : Bool) (hq2 : hastadThresh p ψ₂.leafSize ≤ 1)
    (ih : ∀ {χ : DMFormula n}, χ.NoConst → χ.leafSize ≤ ψ₂.leafSize →
      ∀ {Δ''}, IsFilter Δ'' → hastadThresh p χ.leafSize ≤ 1 →
      rpCondProb p (sizeGe χ 2) Δ'' ≤ sizeGe2Rhs p χ.leafSize) :
    rpProb p (isLitSet ψ₁ Δ₀ i neg ∩ sizeGe (ψ₁.and ψ₂) 2) ≤
      rpProb p (isLitSet ψ₁ Δ₀ i neg) * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
  let χ := simplifyRestrict (single i (!neg)) ψ₂
  refine (rpProb_mono hp0.le hp1.le ?_).trans <|
    (rpCondProb_mul_rpProb p (sizeGe χ 1) (isLitSet ψ₁ Δ₀ i neg)
      (rpProb_inter_eq_zero_of_rpProb_eq_zero hp0.le hp1.le _ _)).symm.trans_le <|
    (mul_comm _ _).trans_le <| mul_le_mul_of_nonneg_left ?_ (rpProb_nonneg hp0.le hp1.le _)
  · intro ρ hρ
    rcases mem_inter.mp hρ with ⟨hlit, h2⟩
    refine mem_inter.mpr ⟨mem_sizeGe.mpr ?_, hlit⟩
    have hlit' := (mem_isLitSet.mp hlit).2
    rw [simplifyRestrict_simplifyRestrict ψ₂,
      (compatible_single_of_eq_none (eq_none_of_simplifyRestrict_eq_lit hlit')).union_comm,
      ← simplifyRestrict_simplifyRestrict ψ₂]
    simp only [mem_sizeGe, simplifyRestrict_and, hlit'] at h2
    repeat
      split at h2 <;> try first
        | exact absurd h2 (Nat.not_succ_le_zero 1)
        | exact absurd h2 (Nat.not_succ_le_self 1)
    exact Nat.le_of_add_le_add_left (a := 1) h2
  · rw [rpCondProb_eq_liftFilter hp0
      (fun _ hρ => eq_none_of_simplifyRestrict_eq_lit (mem_isLitSet.mp hρ).2)
      fun ρ x => by
        rw [mem_sizeGe, mem_sizeGe, simplifyRestrict_update_of_not_mem_vars ρ
          (not_mem_vars_simplifyRestrict_of_eq_some (single_self i (!neg)) ψ₂) x]]
    rcases isConstOrNoConst_simplifyRestrict (single i (!neg)) ψ₂ with ⟨_, hb⟩ | hχnc
    · rw [sizeGe_eq_empty ((congrArg DMFormula.leafSize hb).trans_lt zero_lt_one), rpCondProb_empty]
      exact mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _)
    · have hχ_le := leafSize_simplifyRestrict_le (single i (!neg)) ψ₂
      have hχq := hastadThresh_mono hp0.le hp1 hχnc.one_le_leafSize hχ_le hq2
      have hlift := isFilter_liftFilter_eq_lit hΔ₀ ψ₁ i neg
      exact (rpCondProb_sizeGe_one_le_mul hp0.le hp1 hlift (ih hχnc hχ_le hlift hχq) hχq).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hχ_le))
          (qParam_nonneg hp0.le hp1))

private theorem rpCondProb_cset_inter_sizeGe_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} {Δ₀ : Finset (PartialAssignment (Fin n))} (hΔ₀ : IsFilter Δ₀)
    (hq2 : hastadThresh p ψ₂.leafSize ≤ 1)
    (ih : ∀ {χ : DMFormula n}, χ.NoConst → χ.leafSize ≤ ψ₂.leafSize →
      ∀ {Δ''}, IsFilter Δ'' → hastadThresh p χ.leafSize ≤ 1 →
      rpCondProb p (sizeGe χ 2) Δ'' ≤ sizeGe2Rhs p χ.leafSize) :
    rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ₀ ≤
      rpCondProb p (Cset ψ₁ Finset.univ) Δ₀ * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
  by_cases hΔ0 : rpProb p Δ₀ = 0
  · simp only [rpCondProb, hΔ0, ↓reduceIte, zero_mul, le_refl]
  have hbiUnion : Cset ψ₁ univ ∩ Δ₀ =
      univ.biUnion fun q : Fin n × Bool => isLitSet ψ₁ Δ₀ q.1 q.2 := ext fun ρ => by
    simp only [mem_inter, Cset, mem_filter, mem_univ, true_and, mem_biUnion, mem_isLitSet]
    exact ⟨fun ⟨h1, hΔ⟩ =>
      let ⟨i, neg, hlit⟩ := (isConstOrNoConst_simplifyRestrict ρ ψ₁).eq_lit_of_leafSize_eq_one h1
      ⟨(i, neg), hΔ, hlit⟩, fun ⟨_, hΔ, hlit⟩ => ⟨by rw [hlit]; rfl, hΔ⟩⟩
  simp only [rpCondProb, hΔ0, ↓reduceIte, div_mul_eq_mul_div, inter_right_comm _ _ Δ₀, hbiUnion,
    biUnion_inter]
  refine div_le_div_of_nonneg_right ((rpProb_biUnion_le hp0.le hp1.le _ _).trans <|
    (sum_le_sum fun q _ => rpCondProb_lit_inter_sizeGe_le hp0 hp1 hΔ₀ q.1 q.2 hq2 ih).trans_eq ?_)
    (rpProb_nonneg hp0.le hp1.le _)
  refine (sum_mul ..).symm.trans <| congrArg (· * _) (sum_biUnion ?_).symm
  exact fun ⟨_, _⟩ _ ⟨_, _⟩ _ hne => disjoint_left.mpr fun _ h1 h2 =>
    let ⟨h1', h2'⟩ :=
      DMFormula.lit.inj ((mem_isLitSet.mp h1).2.symm.trans (mem_isLitSet.mp h2).2)
    hne (Prod.ext h1' h2')

private theorem sizeGe_and_two_subset (ψ₁ ψ₂ : DMFormula n) :
    sizeGe (ψ₁.and ψ₂) 2 ⊆ sizeGe ψ₁ 2 ∪ (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) ∪
      (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) := fun ρ hρ => by
  simp only [mem_union, mem_inter, mem_sizeGe, Bset, Cset, mem_filter, mem_univ, true_and] at hρ ⊢
  match h : (simplifyRestrict ρ ψ₁).leafSize with
  | 0 =>
    obtain ⟨_ | _, hc⟩ := (isConstOrNoConst_simplifyRestrict ρ ψ₁).leafSize_eq_zero_iff.mp h
    · exact absurd (by rwa [simplifyRestrict_and, hc] at hρ) (Nat.not_succ_le_zero 1)
    · exact Or.inl (Or.inr ⟨hc, by rwa [simplifyRestrict_and, hc] at hρ⟩)
  | 1 => exact Or.inr ⟨rfl, hρ⟩
  | _ + 2 => exact Or.inl (Or.inl (Nat.le_add_left 2 _))

private theorem rpCondProb_sizeGe_two_le_one_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} (hL1_1 : ψ₁.leafSize = 1) (hL2_1 : ψ₂.leafSize = 1)
    {Δ' : Finset (PartialAssignment (Fin n))} (hΔ' : IsFilter Δ')
    (hsplit_lit : rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ))) :
    rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤ sizeGe2Rhs p (ψ₁.and ψ₂).leafSize := by
  have hsub2 := sizeGe_and_two_subset ψ₁ ψ₂
  rw [sizeGe_eq_empty (hL1_1.trans_lt one_lt_two), sizeGe_eq_empty (hL2_1.trans_lt one_lt_two),
    inter_empty, empty_union, empty_union] at hsub2
  have hq := qParam_nonneg hp0 hp1
  have hC := (rpCondProb_Cset_univ p ψ₁ Δ').trans_le
    (rpCondProb_leafSize_eq_one_le_half hp0 hp1 hΔ')
  simp only [sizeGe2Rhs, DMFormula.leafSize_and, hL1_1, hL2_1, Nat.reduceAdd, Nat.cast_one,
    Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, Real.sqrt_one, mul_one] at hC hsplit_lit ⊢
  exact (rpCondProb_mono hp0 hp1.le hsub2 Δ').trans <| hsplit_lit.trans <|
    (mul_le_mul_of_nonneg_right (hC.trans (half_le_self hq)) hq).trans <|
    (sq (qParam p)).symm.trans_le (le_mul_of_one_le_right (sq_nonneg _) one_le_two)

private theorem rpCondProb_sizeGe_two_le_and_ge_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hψ₂ : ψ₂.NoConst)
    (h12 : ψ₁.leafSize ≤ ψ₂.leafSize) (hL2_ge2 : 2 ≤ ψ₂.leafSize)
    {Δ' : Finset (PartialAssignment (Fin n))} (hΔ' : IsFilter Δ')
    (h1_ih : rpCondProb p (sizeGe ψ₁ 2) Δ' ≤ sizeGe2Rhs p ψ₁.leafSize)
    (h2_ih : rpCondProb p (sizeGe ψ₂ 2) (Bset ψ₁ Finset.univ ∩ Δ') ≤ sizeGe2Rhs p ψ₂.leafSize)
    (hsplit_lit : rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ))) :
    rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤ sizeGe2Rhs p (ψ₁.and ψ₂).leafSize := by
  have hq0 := qParam_nonneg hp0 hp1
  have hB := (congrArg (rpCondProb p · Δ') (inter_comm ..)).trans_le <|
    (rpCondProb_inter_eq_mul hp0 hp1.le ..).trans_le
      (mul_le_mul_of_nonneg_left h2_ih (rpCondProb_nonneg hp0 hp1.le _ _))
  have hkw := rpCondProb_leafSize_eq_one_le hp0 hp1 (φ := ψ₁) hΔ'
  rw [← rpCondProb_Cset_univ, ← rpCondProb_Aset_univ, ← rpCondProb_Bset_univ] at hkw
  have hab := (mul_le_of_le_one_right (rpCondProb_nonneg hp0 hp1.le _ _)
    (rpCondProb_le_one hp0 hp1.le (Bset ψ₁ univ) Δ')).trans <| le_sub_iff_add_le.mpr
      (rpCondProb_disjoint_add_le_one hp0 hp1.le (Aset_disjoint_Bset ψ₁ univ) Δ')
  have hC := hsplit_lit.trans <| mul_le_mul_of_nonneg_right
    (hkw.trans <| mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <|
      (mul_assoc (ψ₁.leafSize : ℝ) _ _).trans_le
        (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _))) hq0)
    (mul_nonneg hq0 (Real.sqrt_nonneg _))
  refine ((rpCondProb_mono hp0 hp1.le (sizeGe_and_two_subset ψ₁ ψ₂) Δ').trans <|
    (rpCondProb_union_le hp0 hp1.le _ _ Δ').trans <|
    (add_le_add (rpCondProb_union_le hp0 hp1.le _ _ Δ') le_rfl).trans <|
    add_le_add (add_le_add h1_ih hB) hC).trans ?_
  rw [sizeGe2Rhs, sizeGe2Rhs, sizeGe2Rhs, DMFormula.leafSize_and, add_assoc]
  refine (add_le_add le_rfl (qParam_sqrt_quad_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (zero_lt_one.trans_le (one_le_logb_two (Nat.ofNat_le_cast.mpr hL2_ge2)))
    (rpCondProb_le_one hp0 hp1.le _ _))).trans <| (le_of_eq ?_).trans <| (add_le_add
    (mul_le_mul_of_nonneg_left (sqrt_log_step_bound hψ₁.one_le_leafSize hL2_ge2 h12)
      (mul_nonneg (sq_nonneg (qParam p)) (Nat.cast_nonneg ψ₁.leafSize)))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| Real.logb_le_logb_of_le one_lt_two
      (Nat.cast_pos.mpr hψ₂.one_le_leafSize) (Nat.cast_le.mpr (Nat.le_add_left _ ψ₁.leafSize)))
      (mul_nonneg (sq_nonneg (qParam p)) (Nat.cast_nonneg ψ₂.leafSize)))).trans_eq ?_
  · rw [mul_add, mul_one_div, add_assoc, add_comm (_ / _)]
  · rw [← add_mul, ← mul_add, Nat.cast_add]

/-- **Håstad (1998) Lemma 6.1:** Probability bound `Pr[L(φ|_ρ) ≥ 2 | Δ] ≤ q² L √(log₂ L)`
under any filter `Δ`, provided `2 q √(L log₂ L) ≤ 1`. -/
theorem rpCondProb_sizeGe_two_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : DMFormula n} (hφ : φ.NoConst)
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (hq : 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1) :
    rpCondProb p (sizeGe φ 2) Δ ≤
      (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) := by
  refine dmFormula_noConst_ind_ordered
    (P := fun ψ => ∀ {Δ}, IsFilter Δ → hastadThresh p ψ.leafSize ≤ 1 →
      rpCondProb p (sizeGe ψ 2) Δ ≤ sizeGe2Rhs p ψ.leafSize) ?_ ?_ ?_ ?_ hφ hΔ hq
  · rintro ψ h Δ hΔ hq
    rw [show sizeGe ψ 2 = sizeGe ψ.dual 2 from ext fun _ => by simp [DMFormula.leafSize_dual],
      ← DMFormula.leafSize_dual ψ]
    exact h hΔ (by rwa [DMFormula.leafSize_dual])
  · rintro ψ₁ ψ₂ h Δ hΔ hq
    have hsz : (ψ₁.and ψ₂).leafSize = (ψ₂.and ψ₁).leafSize := Nat.add_comm _ _
    rw [show sizeGe (ψ₁.and ψ₂) 2 = sizeGe (ψ₂.and ψ₁) 2 from
      ext fun _ => by simp [simplifyRestrict_and_comm_leafSize], hsz]
    exact h hΔ (hsz ▸ hq)
  · rintro i neg Δ _ _
    rw [sizeGe_eq_empty (Nat.lt_succ_self 1), rpCondProb_empty]
    simp [sizeGe2Rhs]
  · rintro ψ₁ ψ₂ hψ₁ hψ₂ h12 ih Δ' hΔ' hq'
    have hlt2 : ψ₂.leafSize < (ψ₁.and ψ₂).leafSize := Nat.lt_add_of_pos_left hψ₁.one_le_leafSize
    have hq2 := hastadThresh_mono hp0.le hp1 hψ₂.one_le_leafSize (Nat.le_add_left _ _) hq'
    have hsplit := rpCondProb_cset_inter_sizeGe_le (ψ₁ := ψ₁) hp0 hp1 hΔ' hq2
      fun {χ} hχnc hle {Δ''} hΔ'' hχq => ih χ hχnc (lt_of_le_of_lt hle hlt2) hΔ'' hχq
    rcases eq_or_lt_of_le hψ₂.one_le_leafSize with hL2_1 | hL2_ge2
    · exact rpCondProb_sizeGe_two_le_one_one hp0.le hp1
        (le_antisymm (h12.trans hL2_1.symm.le) hψ₁.one_le_leafSize) hL2_1.symm hΔ' hsplit
    · exact rpCondProb_sizeGe_two_le_and_ge_two hp0.le hp1 hψ₁ hψ₂ h12 hL2_ge2 hΔ'
        (ih ψ₁ hψ₁ (Nat.lt_add_of_pos_right hψ₂.one_le_leafSize) hΔ'
          (hastadThresh_mono hp0.le hp1 hψ₁.one_le_leafSize (Nat.le_add_right _ _) hq'))
        (ih ψ₂ hψ₂ hlt2 (isFilter_inter (isFilter_filter_simplifyRestrict_eq_const ψ₁ true) hΔ')
          hq2) hsplit

end Cslib.Circuits.Formula.Hastad
