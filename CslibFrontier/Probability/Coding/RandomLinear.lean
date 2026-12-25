/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.NearestDecoding
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Foundations.Data.Code.LinearCodeEnsemble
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

The same count, averaged over all linear codes of a given dimension instead of all matrices,
is [Roth2006], Lemmas 4.15 and 4.16. All linear `[n, k]` codes have equally many generator
matrices, and matrices of lower rank only add bad cases, so the average over codes is at most
the average over matrices.

## Main results

* `Cslib.Code.exists_linear_nearest_error_le`: one linear encoder with a common error bound.
* `Cslib.Code.card_filter_linearCodes_div_le`: a light error word misleads few linear codes,
  [Roth2006], Lemma 4.15.
* `Cslib.Code.sum_linearCodes_toOuterMeasure_div_le`: the average decoding error of linear
  codes on a Hamming ball, [Roth2006], Lemma 4.16.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §4.7][Roth2006]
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

/-- Few `k × n` matrices are bad for an error `e` of weight at most `t`: some nonzero message `u`
has `u G` at least as close to `e` as zero is. Each such `u G` lies in the radius-`t` ball around
`e`, so at most `(q ^ k - 1) V_q(n, t) q ^ (k n) / q ^ n` matrices are bad. -/
private theorem card_filter_vecMul_le {k t : ℕ} (e : Fin n → F) (he : hammingNorm e ≤ t) :
    (#{G : Matrix (Fin k) (Fin n) F | ∃ u ≠ 0, hammingNorm (e - u ᵥ* G) ≤ hammingNorm e} : ℝ) ≤
      (Fintype.card F : ℝ) ^ (k * n) * (((Fintype.card F : ℝ) ^ k - 1) *
        #{z : Fin n → F | hammingNorm z ≤ t} / (Fintype.card F : ℝ) ^ n) := by
  classical
  set q := Fintype.card F
  set V := #{z : Fin n → F | hammingNorm z ≤ t}
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  let X : Finset (Fin k → F) := {x | x ≠ 0}
  let Y := (univ.filter fun z : Fin n → F => hammingNorm z ≤ t).image (e - ·)
  have hsub : (univ.filter fun G : Matrix (Fin k) (Fin n) F =>
      ∃ u ≠ 0, hammingNorm (e - u ᵥ* G) ≤ hammingNorm e) ⊆
      X.biUnion fun x => Y.biUnion fun y => {G : Matrix (Fin k) (Fin n) F | x ᵥ* G = y} := by
    intro G hG
    obtain ⟨u, hu, hle⟩ := (mem_filter.1 hG).2
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, X, Y, mem_image]
    exact ⟨u, hu, _, ⟨_, hle.trans he, sub_sub_cancel _ _⟩, rfl⟩
  have hX : #X = q ^ k - 1 := by
    rw [show X = univ.erase 0 from filter_ne' _ _, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have h : #(univ.filter fun G : Matrix (Fin k) (Fin n) F =>
      ∃ u ≠ 0, hammingNorm (e - u ᵥ* G) ≤ hammingNorm e) * q ^ n ≤
      (q ^ k - 1) * V * q ^ (k * n) := (Nat.mul_le_mul_right (q ^ n) (card_le_card hsub)).trans
    ((card_biUnion_vecMul_le (X := X) (fun _ hx => (mem_filter.1 hx).2) Y).trans
      (by rw [hX]; gcongr; exact card_image_le))
  have hq1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ Fintype.card_pos
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast [Nat.cast_sub hq1] at h'
  rw [← le_div_iff₀ hqn] at h'
  refine h'.trans_eq ?_
  ring

/-- **The average decoding error of linear codes on a Hamming ball** [Roth2006], Lemma 4.16
(p. 116). Fix any noise law `μ` on `F ^ n` and a radius `t`. A nearest-codeword decoder for a
linear code `C`, with any tie-breaking, can fail on an error `e` only if some nonzero codeword
`u` lies at least as close to `e` as zero does: `wt (e - u) ≤ wt e`. Averaged over all linear
`[n, k]` codes, the probability of such an error of weight at most `t` is at most
`μ (wt ≤ t) · (q ^ k - 1) · V_q(n, t) / q ^ n`.

Roth bounds the probability conditioned on `wt e ≤ t` by `q ^ (k - n) V_q(n, t)`; dividing by
`μ (wt ≤ t)` gives his statement. Taking `μ = PMF.pure e` gives Lemma 4.15
(`card_filter_linearCodes_div_le`). For `k > n` there are no codes and the average reads as `0`. -/
theorem sum_linearCodes_toOuterMeasure_div_le (μ : PMF (Fin n → F)) (k t : ℕ) :
    (∑ C ∈ linearCodes F n k, (μ.toOuterMeasure {e | hammingNorm e ≤ t ∧
        ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal) /
        #(linearCodes F n k) ≤
      (μ.toOuterMeasure {e | hammingNorm e ≤ t}).toReal *
        (((Fintype.card F : ℝ) ^ k - 1) * #{z : Fin n → F | hammingNorm z ≤ t} /
          (Fintype.card F : ℝ) ^ n) := by
  classical
  set q := Fintype.card F
  set V := #{z : Fin n → F | hammingNorm z ≤ t}
  set s := (μ.toOuterMeasure {e | hammingNorm e ≤ t}).toReal with hs_def
  set K : ℝ := ((q : ℝ) ^ k - 1) * V / (q : ℝ) ^ n
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hqk : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hK : 0 ≤ K := by positivity
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  let bad (e : Fin n → F) : Finset (Matrix (Fin k) (Fin n) F) :=
    {G | ∃ u ≠ 0, hammingNorm (e - u ᵥ* G) ≤ hammingNorm e}
  let f (G : Matrix (Fin k) (Fin n) F) : ℝ :=
    (μ.toOuterMeasure {e | hammingNorm e ≤ t ∧ G ∈ bad e}).toReal
  have hcount (e : Fin n → F) (he : hammingNorm e ≤ t) :
      (#(bad e) : ℝ) ≤ (q : ℝ) ^ (k * n) * K := card_filter_vecMul_le e he
  -- Matrices with dependent rows are bad for every error.
  have hdep (G : Matrix (Fin k) (Fin n) F) (hG : ¬LinearIndependent F G.row) : f G = s := by
    obtain ⟨u, hu, h0⟩ := exists_ne_zero_vecMul_eq_zero hG
    have hset : {e | hammingNorm e ≤ t ∧ G ∈ bad e} = {e | hammingNorm e ≤ t} := by
      ext e
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      exact fun _ => mem_filter.2 ⟨mem_univ _, u, hu, by rw [h0, sub_zero]⟩
    simp only [f, hset, s]
  have hfs (G : Matrix (Fin k) (Fin n) F) : f G ≤ s :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun _ h => h.1
  -- Summing over all matrices.
  have htotal : ∑ G, f G ≤ (q : ℝ) ^ (k * n) * K * s := by
    simp only [f, PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq]
    rw [sum_comm, hs_def, PMF.toOuterMeasure_apply_toReal, mul_sum]
    refine sum_le_sum fun e _ => ?_
    by_cases he : hammingNorm e ≤ t
    · simp only [he, true_and, Set.mem_ofPred_eq, ite_true]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcount e he) ENNReal.toReal_nonneg
    · simp [he]
  -- Pass from matrices to codes.
  set P : Submodule F (Fin n → F) → ℝ := fun C => (μ.toOuterMeasure {e | hammingNorm e ≤ t ∧
    ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal
  have hPf (G : Matrix (Fin k) (Fin n) F) (_ : LinearIndependent F G.row) :
      P (LinearMap.range G.vecMulLinear) ≤ f G := by
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun e ⟨he, u, hu, hu0, hle⟩ =>
      ⟨he, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hu
    exact ⟨x, fun h => hu0 (by simp [h]), hle⟩
  have havg := sum_linearCodes_mul_le_sum_mul hPf (fun G _ => hfs G)
    fun G hG => (hdep G hG).ge
  rcases (linearCodes F n k).eq_empty_or_nonempty with h0 | hne
  · rw [h0, card_empty, Nat.cast_zero, div_zero]
    positivity
  have hcodes : (0 : ℝ) < #(linearCodes F n k) := by exact_mod_cast hne.card_pos
  have hpos : (0 : ℝ) < (q : ℝ) ^ (k * n) := by positivity
  rw [div_le_iff₀ hcodes]
  refine le_of_mul_le_mul_right ?_ hpos
  calc (∑ C ∈ linearCodes F n k, P C) * (q : ℝ) ^ (k * n)
      ≤ (∑ G, f G) * #(linearCodes F n k) := havg
    _ ≤ (q : ℝ) ^ (k * n) * K * s * #(linearCodes F n k) := by gcongr
    _ = s * K * #(linearCodes F n k) * (q : ℝ) ^ (k * n) := by ring

open Classical in
/-- **A light error word misleads few linear codes** [Roth2006], Lemma 4.15 (p. 115). For an error
word `e` of weight at most `t`, the fraction of linear `[n, k]` codes containing a nonzero codeword
`u` at least as close to `e` as zero (`wt (e - u) ≤ wt e`) is at most
`(q ^ k - 1) V_q(n, t) / q ^ n`, which is below Roth's `q ^ (k - n) V_q(n, t)`. A nearest-codeword
decoder for any other code decodes `c + e` correctly for every codeword `c`. -/
theorem card_filter_linearCodes_div_le {k t : ℕ} (e : Fin n → F) (he : hammingNorm e ≤ t) :
    (#{C ∈ linearCodes F n k | ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e} : ℝ) /
        #(linearCodes F n k) ≤
      ((Fintype.card F : ℝ) ^ k - 1) * #{z : Fin n → F | hammingNorm z ≤ t} /
        (Fintype.card F : ℝ) ^ n := by
  classical
  have h := sum_linearCodes_toOuterMeasure_div_le (PMF.pure e) k t
  simp only [PMF.toOuterMeasure_pure_apply] at h
  simpa [he, Finset.sum_ite, apply_ite ENNReal.toReal] using h

end Cslib.Code
