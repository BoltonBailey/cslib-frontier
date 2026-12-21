/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.NearestDecoding
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Module.LinearMap.Defs
import CslibFrontier.Foundations.Data.Code.RandomLinear
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Positivity

/-!
# A common additive noise guarantee for linear codes

This is an original finite counting argument for arbitrary noise laws.
Split the noise space into a Hamming ball and its complement. A light noise word
can lead to an error only if some nonzero message has image in a translate of the
ball. Averaging that event over matrices gives one encoder for every message and
every resolution of nearest-word ties. No independence assumptions on noise are
needed. The bound is the tail probability plus the ball volume times `qᵏ/qⁿ`.
-/

public section

namespace Cslib.Code

open Finset Matrix BitString Cslib.Probability

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- A linear code selected by averaging. For a noise law `μ`, the same map works
for all messages and all nearest decoders. The bound is the mass of noise outside
the radius-`t` ball plus its volume times `qᵏ/qⁿ`. The common error bound
also implies injectivity whenever it is strictly less than one. -/
theorem exists_linear_nearest_error_le (μ : PMF (Fin n → F)) (k t : ℕ) :
    let q := (Fintype.card F : ℝ)
    let bound := ∑ e : Fin n → F, if hammingNorm e ≤ t then q ^ k / q ^ n else (μ e).toReal
    ∃ E : (Fin k → F) →ₗ[F] (Fin n → F), (bound < 1 → Function.Injective E) ∧
      ∀ D, IsNearestDecoder E D → ∀ m,
        (μ.toOuterMeasure {e | D (E m + e) ≠ m}).toReal ≤ bound := by
  classical
  intro q bound
  let B := {z : Fin n → F | hammingNorm z ≤ t}
  let ball : Finset (Fin n → F) := univ.filter (· ∈ B)
  let X : Finset (Fin k → F) := {x | x ≠ 0}
  -- A nonzero message difference hits the translate of the ball by the noise.
  let bad (e : Fin n → F) := X.biUnion fun x => ball.biUnion fun z =>
    {G : Matrix (Fin k) (Fin n) F | x ᵥ* G = e - z}
  let N := Fintype.card (Matrix (Fin k) (Fin n) F)
  have hN : N = Fintype.card F ^ (k * n) := by
    change Fintype.card (Fin k → Fin n → F) = _
    simp [← pow_mul, mul_comm]
  let β := q ^ k / q ^ n * ball.card
  have hβ : 0 ≤ β := by unfold β q; positivity
  have hcard (e : Fin n → F) : ((bad e).card : ℝ) ≤ N * β := by
    let Y := ball.image (e - ·)
    have hb : bad e = X.biUnion fun x => Y.biUnion fun y =>
        {G : Matrix (Fin k) (Fin n) F | x ᵥ* G = y} := by
      simp [bad, Y, image_biUnion]
    have h := card_biUnion_vecMul_le (X := X) (fun _ hx => (mem_filter.mp hx).2) Y
    rw [← hb, ← hN] at h
    have hx : #X ≤ Fintype.card F ^ k := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using card_le_univ X
    have h' : ((bad e).card : ℝ) * q ^ n ≤ q ^ k * ball.card * N := by
      unfold q
      exact_mod_cast h.trans (Nat.mul_le_mul_right N (Nat.mul_le_mul hx card_image_le))
    have hq : 0 < q := by unfold q; positivity
    unfold β
    rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (N : ℝ)]
    exact h'
  -- Average a single failure event independent of the sent message and decoder.
  let fail (G : Matrix (Fin k) (Fin n) F) := {e | e ∉ ball ∨ G ∈ bad e}
  have hsum : ∑ G, (μ.toOuterMeasure (fail G)).toReal ≤ ∑ _G : Matrix (Fin k) (Fin n) F,
      bound := by
    simp_rw [PMF.toOuterMeasure_apply_toReal]
    rw [sum_comm]
    have hb : bound = ∑ e, (μ e).toReal * β + ∑ e, if e ∈ ball then 0 else (μ e).toReal := by
      rw [← sum_mul, PMF.sum_toReal, one_mul]
      have he : β = ∑ e, if e ∈ ball then q ^ k / q ^ n else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
      rw [he, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      by_cases h : hammingNorm e ≤ t <;> simp [ball, B, h]
    rw [sum_const, card_univ, nsmul_eq_mul, hb, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro e _
    by_cases he : e ∈ ball
    · simp only [fail, Set.mem_ofPred_eq, he, not_true, false_or, ↓reduceIte, add_zero]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        mul_comm (μ e).toReal, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcard e) ENNReal.toReal_nonneg
    · simp only [fail, Set.mem_ofPred_eq, he, not_false_eq_true, true_or, ↓reduceIte,
        sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg ENNReal.toReal_nonneg hβ)) (Nat.cast_nonneg _)
  obtain ⟨G, _, hG⟩ := exists_le_of_sum_le univ_nonempty hsum
  have mem (e : Fin n → F) {x : Fin k → F} (hx : x ≠ 0) (hz : hammingNorm (e - x ᵥ* G) ≤ t) :
      G ∈ bad e := by
    refine mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, mem_biUnion.mpr
      ⟨e - x ᵥ* G, mem_filter.mpr ⟨mem_univ _, hz⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
    rw [sub_sub_cancel]
  -- A collision would make every noise pattern fail. A decoding error gives a
  -- nonzero difference between the decoded message and the transmitted one.
  refine ⟨G.vecMulLinear, fun hb a b hab => ?_, fun D hd m => ?_⟩
  · by_contra hne
    have hf : fail G = Set.univ := by
      refine Set.eq_univ_of_forall fun e => or_iff_not_imp_left.mpr fun he => ?_
      apply mem e (sub_ne_zero.mpr hne)
      rw [sub_vecMul, ← vecMulLinear_apply, ← vecMulLinear_apply, hab, sub_self, sub_zero]
      exact (mem_filter.mp (not_not.mp he)).2
    rw [hf, PMF.toOuterMeasure_apply_toReal] at hG
    simp only [Set.mem_univ, ↓reduceIte, PMF.sum_toReal] at hG
    exact hb.not_ge hG
  · refine (PMF.toOuterMeasure_toReal_mono μ ?_).trans hG
    intro e he
    refine or_iff_not_imp_left.mpr fun hn => ?_
    let b := D (G.vecMulLinear m + e)
    have h := hd (G.vecMulLinear m + e) m
    apply mem e (sub_ne_zero.mpr (show b ≠ m from he))
    have he' : hammingNorm e ≤ t := (mem_filter.mp (not_not.mp hn)).2
    rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm, neg_add_cancel_left] at h
    rw [← vecMulLinear_apply, map_sub, sub_eq_add_neg, neg_sub, add_comm e,
      sub_eq_neg_add, add_assoc]
    exact h.trans he'

end Cslib.Code
