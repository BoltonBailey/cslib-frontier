/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Random-Threshold Score Distinguishing and Tail-to-Expectation Transfer

Given a real-valued score `x` compared against a threshold `θ` sampled uniformly from a
nondegenerate interval `[a, b]` (`a < b`), the acceptance probability
`thresholdAcceptProb a b x = max 0 (min 1 ((x - a) / (b - a)))` equals the exact normalized
interval integral `(b - a)⁻¹ * ∫ θ in a..b, if θ ≤ x then 1 else 0`
(`intervalIntegral_thresholdAcceptProb`).

Because clamping to `[0, 1]` is `1`-Lipschitz and taking a finite supremum over a nonempty key set
`K` is `1`-Lipschitz in the uniform norm (`abs_sup'_sub_sup'_le`), the random-threshold acceptance
probability contracts maximal score differences by `(b - a)⁻¹`
(`abs_thresholdAcceptProb_sup'_sub_le`) and transfers any high-probability pointwise score
agreement event into an expected acceptance-probability gap `≤ η + δ / (b - a)`
(`expected_abs_thresholdAcceptProb_sub_le`).

This is a reusable probabilistic building block for random-threshold score distinguishing,
motivated as background infrastructure for threshold-based distinguishing arguments such as
[AlonDinurVenkitasubramaniam2026].

## Main definitions

* `Cslib.Probability.RandomThresholdDistinguisher.thresholdAcceptProb`: probability that a uniform
  threshold `θ ∈ [a, b]` falls at or below `x`.

## Main results

* `Cslib.Probability.RandomThresholdDistinguisher.intervalIntegral_thresholdAcceptProb`: exact
  equivalence between `thresholdAcceptProb a b x` and the uniform interval integral over `[a, b]`.
* `Cslib.Probability.RandomThresholdDistinguisher.abs_thresholdAcceptProb_sub_le`:
  `(b - a)⁻¹`-Lipschitz contraction of `thresholdAcceptProb a b`.
* `Cslib.Probability.RandomThresholdDistinguisher.abs_sup'_sub_sup'_le`,
  `Cslib.Probability.RandomThresholdDistinguisher.abs_thresholdAcceptProb_sup'_sub_le`:
  finite-supremum uniform-norm contraction and score comparison.
* `Cslib.Probability.RandomThresholdDistinguisher.expected_abs_thresholdAcceptProb_sub_le`:
  weighted tail-to-expectation transfer `≤ η + δ / (b - a)`.

## References

* [B. Alon, I. Dinur, M. Venkitasubramaniam, *Lower Bounds on Black-Box Constructions of
  Pseudorandom Functions*][AlonDinurVenkitasubramaniam2026]
-/

public section

namespace Cslib.Probability.RandomThresholdDistinguisher

open Finset

section RandomThreshold

/-- Probability that a threshold `θ` drawn uniformly from `[a, b]` satisfies `θ ≤ x`:
clamps `(x - a) / (b - a)` to `[0, 1]`. -/
@[expose] noncomputable def thresholdAcceptProb (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x - a) / (b - a)))

/-- `thresholdAcceptProb a b x` is always nonnegative. -/
theorem thresholdAcceptProb_nonneg (a b x : ℝ) : 0 ≤ thresholdAcceptProb a b x :=
  le_max_left _ _

scoped grind_pattern thresholdAcceptProb_nonneg => thresholdAcceptProb a b x

/-- `thresholdAcceptProb a b x` is always at most `1`. -/
theorem thresholdAcceptProb_le_one (a b x : ℝ) : thresholdAcceptProb a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

scoped grind_pattern thresholdAcceptProb_le_one => thresholdAcceptProb a b x

/-- When `x ≤ a` and `a < b`, the acceptance probability is `0`. -/
theorem thresholdAcceptProb_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hxa : x ≤ a) :
    thresholdAcceptProb a b x = 0 := by
  have hdiv : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp only [thresholdAcceptProb, max_eq_left_iff]
  exact (min_le_right _ _).trans hdiv

/-- When `b ≤ x` and `a < b`, the acceptance probability is `1`. -/
theorem thresholdAcceptProb_eq_one_of_le {a b x : ℝ} (hab : a < b) (hbx : b ≤ x) :
    thresholdAcceptProb a b x = 1 := by
  have hdiv : 1 ≤ (x - a) / (b - a) := by
    rw [one_le_div (by linarith)]
    linarith
  simp only [thresholdAcceptProb, min_eq_left hdiv, max_eq_right zero_le_one]

/-- On `[a, b]` with `a < b`, `thresholdAcceptProb a b x = (x - a) / (b - a)`. -/
theorem thresholdAcceptProb_eq_div_of_mem_Icc {a b x : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    thresholdAcceptProb a b x = (x - a) / (b - a) := by
  have h0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have h1 : (x - a) / (b - a) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  simp only [thresholdAcceptProb, min_eq_right h1, max_eq_right h0]

/-- At the left endpoint `a < b`, `thresholdAcceptProb a b a = 0`. -/
@[simp, scoped grind =]
theorem thresholdAcceptProb_left {a b : ℝ} (hab : a < b) : thresholdAcceptProb a b a = 0 :=
  thresholdAcceptProb_eq_zero_of_le hab le_rfl

/-- At the right endpoint `a < b`, `thresholdAcceptProb a b b = 1`. -/
@[simp, scoped grind =]
theorem thresholdAcceptProb_right {a b : ℝ} (hab : a < b) : thresholdAcceptProb a b b = 1 :=
  thresholdAcceptProb_eq_one_of_le hab le_rfl

/-- For `a < b`, `thresholdAcceptProb a b` is monotone in its threshold argument `x`. -/
theorem thresholdAcceptProb_mono {a b x y : ℝ} (hab : a < b) (hxy : x ≤ y) :
    thresholdAcceptProb a b x ≤ thresholdAcceptProb a b y := by
  unfold thresholdAcceptProb
  have hdiv : (x - a) / (b - a) ≤ (y - a) / (b - a) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact max_le_max_left 0 (min_le_min_left 1 hdiv)

/-- Exact continuous uniform `[a, b]` integral representation of `thresholdAcceptProb`:
`(b - a)⁻¹ * ∫ θ in a..b, (if θ ≤ x then 1 else 0) = thresholdAcceptProb a b x`. -/
theorem intervalIntegral_thresholdAcceptProb {a b : ℝ} (hab : a < b) (x : ℝ) :
    (b - a)⁻¹ * ∫ θ in a..b, (if θ ≤ x then (1 : ℝ) else 0) = thresholdAcceptProb a b x := by
  have hba_ne : b - a ≠ 0 := by linarith
  by_cases hxa : x ≤ a
  · rw [thresholdAcceptProb_eq_zero_of_le hab hxa]
    have hcongr : ∫ θ in a..b, (if θ ≤ x then (1 : ℝ) else 0) = ∫ _ in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
      rw [Set.uIoc_of_le hab.le] at hθ
      exact ite_eq_right_iff.2 fun h => absurd (le_trans h hxa) (not_le.2 hθ.1)
    rw [hcongr, intervalIntegral.integral_zero, mul_zero]
  · by_cases hbx : b ≤ x
    · rw [thresholdAcceptProb_eq_one_of_le hab hbx]
      have hcongr : ∫ θ in a..b, (if θ ≤ x then (1 : ℝ) else 0) = ∫ _ in a..b, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
        rw [Set.uIoc_of_le hab.le] at hθ
        exact ite_eq_left_iff.2 fun h => absurd (le_trans hθ.2 hbx) h
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hba_ne]
    · push Not at hxa hbx
      rw [thresholdAcceptProb_eq_div_of_mem_Icc hab hxa.le hbx.le]
      have heq1 : Set.EqOn (fun _ : ℝ => (1 : ℝ)) (fun θ => if θ ≤ x then (1 : ℝ) else 0)
          (Set.uIoc a x) := fun θ hθ => by
        rw [Set.uIoc_of_le hxa.le] at hθ
        exact (ite_eq_left_iff.2 fun h => absurd hθ.2 h).symm
      have heq2 : Set.EqOn (fun _ : ℝ => (0 : ℝ)) (fun θ => if θ ≤ x then (1 : ℝ) else 0)
          (Set.uIoc x b) := fun θ hθ => by
        rw [Set.uIoc_of_le hbx.le] at hθ
        exact (ite_eq_right_iff.2 fun h => absurd h (not_le.2 hθ.1)).symm
      have hint1 : IntervalIntegrable (fun θ : ℝ => if θ ≤ x then (1 : ℝ) else 0)
          MeasureTheory.volume a x :=
        IntervalIntegrable.congr heq1 intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun θ : ℝ => if θ ≤ x then (1 : ℝ) else 0)
          MeasureTheory.volume x b :=
        IntervalIntegrable.congr heq2 intervalIntegrable_const
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hI1 : ∫ θ in a..x, (if θ ≤ x then (1 : ℝ) else 0) = x - a := by
        rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ =>
          (heq1 hθ).symm), intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hI2 : ∫ θ in x..b, (if θ ≤ x then (1 : ℝ) else 0) = 0 := by
        rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ =>
          (heq2 hθ).symm), intervalIntegral.integral_zero]
      rw [← hsplit, hI1, hI2, add_zero, div_eq_inv_mul]

/-- **Lipschitz contraction of random-threshold acceptance probability:** for `a < b`,
`|thresholdAcceptProb a b x - thresholdAcceptProb a b y| ≤ |x - y| / (b - a)`. -/
theorem abs_thresholdAcceptProb_sub_le {a b : ℝ} (hab : a < b) (x y : ℝ) :
    |thresholdAcceptProb a b x - thresholdAcceptProb a b y| ≤ |x - y| / (b - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v => by
    rw [max_comm 0 u, max_comm 0 v]
    exact abs_max_sub_max_le_abs u v 0
  have hmin : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := fun u v => by
    have h1 : min 1 u = -max (-u) (-1) := by rw [← min_neg_neg, neg_neg, neg_neg, min_comm]
    have h2 : min 1 v = -max (-v) (-1) := by rw [← min_neg_neg, neg_neg, neg_neg, min_comm]
    rw [h1, h2, neg_sub_neg, abs_sub_comm]
    simpa only [neg_sub_neg, abs_sub_comm] using abs_max_sub_max_le_abs (-u) (-v) (-1)
  calc |thresholdAcceptProb a b x - thresholdAcceptProb a b y|
      ≤ |min 1 ((x - a) / (b - a)) - min 1 ((y - a) / (b - a))| := hmax _ _
    _ ≤ |(x - a) / (b - a) - (y - a) / (b - a)| := hmin _ _
    _ = |(x - y) / (b - a)| := by
        congr 1
        ring
    _ = |x - y| / (b - a) := by rw [abs_div, abs_of_pos hba]

/-- Supremum of a real-valued score function is `1`-Lipschitz in the uniform norm on a nonempty
finite set `K`. -/
theorem abs_sup'_sub_sup'_le {κ : Type*} {K : Finset κ} (hK : K.Nonempty) (s₁ s₂ : κ → ℝ) :
    |K.sup' hK s₁ - K.sup' hK s₂| ≤ K.sup' hK (fun k => |s₁ k - s₂ k|) := by
  have hdir : ∀ f g : κ → ℝ,
      K.sup' hK f - K.sup' hK g ≤ K.sup' hK (fun k => |f k - g k|) := by
    intro f g
    rw [sub_le_iff_le_add]
    refine sup'_le hK _ fun k hk => ?_
    have h1 : g k ≤ K.sup' hK g := le_sup' g hk
    have h2 : |f k - g k| ≤ K.sup' hK (fun j => |f j - g j|) :=
      le_sup' (fun j => |f j - g j|) hk
    linarith [le_abs_self (f k - g k)]
  rw [abs_sub_le_iff]
  refine ⟨hdir s₁ s₂, ?_⟩
  have hsym := hdir s₂ s₁
  have hcongr : K.sup' hK (fun k => |s₂ k - s₁ k|) = K.sup' hK (fun k => |s₁ k - s₂ k|) :=
    sup'_congr hK rfl fun k _ => abs_sub_comm (s₂ k) (s₁ k)
  linarith

/-- **Finite-supremum score comparison:** the random-threshold acceptance probability difference
between maximal scores over a nonempty finite key set `K` is bounded by the maximal per-key score
gap divided by `b - a`. -/
theorem abs_thresholdAcceptProb_sup'_sub_le {κ : Type*} {K : Finset κ} (hK : K.Nonempty)
    {a b : ℝ} (hab : a < b) (s₁ s₂ : κ → ℝ) :
    |thresholdAcceptProb a b (K.sup' hK s₁) - thresholdAcceptProb a b (K.sup' hK s₂)| ≤
      K.sup' hK (fun k => |s₁ k - s₂ k|) / (b - a) :=
  (abs_thresholdAcceptProb_sub_le hab _ _).trans
    (div_le_div_of_nonneg_right (abs_sup'_sub_sup'_le hK s₁ s₂) (sub_nonneg.2 hab.le))

/-- **Tail-to-expectation transfer for random-threshold acceptance probabilities.**
Over any finite probability space `(Ω, w)` (`w ≥ 0`, `∑ w = 1`), if the bad event
`∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|` has total weight at most `η`, then the expected difference in
random-threshold acceptance probabilities is at most `η + δ / (b - a)`. -/
theorem expected_abs_thresholdAcceptProb_sub_le {Ω κ : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    {K : Finset κ} (hK : K.Nonempty) (s₁ s₂ : Ω → κ → ℝ)
    {a b δ η : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    (hbad : (Finset.univ.filter (fun ω => ∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|)).sum w ≤ η) :
    ∑ ω, w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
        thresholdAcceptProb a b (K.sup' hK (s₂ ω))| ≤
      η + δ / (b - a) := by
  classical
  let P : Ω → Prop := fun ω => ∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P)
    (f := fun ω => w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
      thresholdAcceptProb a b (K.sup' hK (s₂ ω))|)).symm
  rw [hsplit]
  have hbad_part :
      ∑ ω ∈ Finset.univ.filter P,
          w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
            thresholdAcceptProb a b (K.sup' hK (s₂ ω))| ≤ η := by
    calc ∑ ω ∈ Finset.univ.filter P,
            w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
              thresholdAcceptProb a b (K.sup' hK (s₂ ω))|
        ≤ ∑ ω ∈ Finset.univ.filter P, w ω * 1 := by
          refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw_nonneg ω)
          rw [abs_sub_le_iff]
          constructor <;> linarith [thresholdAcceptProb_nonneg a b (K.sup' hK (s₁ ω)),
            thresholdAcceptProb_le_one a b (K.sup' hK (s₁ ω)),
            thresholdAcceptProb_nonneg a b (K.sup' hK (s₂ ω)),
            thresholdAcceptProb_le_one a b (K.sup' hK (s₂ ω))]
      _ = (Finset.univ.filter P).sum w := by simp only [mul_one]
      _ ≤ η := hbad
  have hgood_part :
      ∑ ω ∈ Finset.univ.filter (fun ω => ¬ P ω),
          w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
            thresholdAcceptProb a b (K.sup' hK (s₂ ω))| ≤ δ / (b - a) := by
    have hdiv_nonneg : 0 ≤ δ / (b - a) := div_nonneg hδ (sub_nonneg.2 hab.le)
    calc ∑ ω ∈ Finset.univ.filter (fun ω => ¬ P ω),
            w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
              thresholdAcceptProb a b (K.sup' hK (s₂ ω))|
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ P ω), w ω * (δ / (b - a)) := by
          refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hw_nonneg ω)
          have hnotP : ¬ P ω := (mem_filter.1 hω).2
          have hsup : K.sup' hK (fun k => |s₁ ω k - s₂ ω k|) ≤ δ := by
            refine sup'_le hK _ fun k hk => ?_
            exact le_of_not_ge fun hge => hnotP ⟨k, hk, hge⟩
          exact (abs_thresholdAcceptProb_sup'_sub_le hK hab (s₁ ω) (s₂ ω)).trans
            (div_le_div_of_nonneg_right hsup (sub_nonneg.2 hab.le))
      _ = (Finset.univ.filter (fun ω => ¬ P ω)).sum w * (δ / (b - a)) := by rw [← sum_mul]
      _ ≤ (∑ ω, w ω) * (δ / (b - a)) := by
          refine mul_le_mul_of_nonneg_right ?_ hdiv_nonneg
          exact sum_le_univ_sum_of_nonneg hw_nonneg
      _ = δ / (b - a) := by rw [hw_sum, one_mul]
  linarith

end RandomThreshold

section Witnesses

-- Non-vacuity witness on `[4/5, 1]`: exact integral, Lipschitz contraction, and weighted
-- tail-to-expectation transfer (`η = 1/4`, `δ = 1/20`, total bound `1/4 + 5 * (1/20) = 1/2`).
private example :
    let w : Fin 3 → ℝ := fun ω => if ω.val = 0 then 1 / 2 else 1 / 4
    let s₁ : Fin 3 → Fin 2 → ℝ := fun ω k =>
      if ω.val = 2 then (if k.val = 0 then 1 else 0) else (9 / 10 : ℝ)
    let s₂ : Fin 3 → Fin 2 → ℝ := fun ω _ =>
      if ω.val = 2 then (4 / 5 : ℝ) else (88 / 100 : ℝ)
    ((1 : ℝ) - 4 / 5)⁻¹ * ∫ θ in (4 / 5 : ℝ)..1, (if θ ≤ (9 / 10 : ℝ) then (1 : ℝ) else 0) =
      1 / 2 ∧
    ∑ ω : Fin 3, w ω *
        |thresholdAcceptProb (4 / 5) 1 ((Finset.univ : Finset (Fin 2)).sup' univ_nonempty (s₁ ω)) -
          thresholdAcceptProb (4 / 5) 1
            ((Finset.univ : Finset (Fin 2)).sup' univ_nonempty (s₂ ω))| ≤
      1 / 2 := by
  intro w s₁ s₂
  have hw_nn : ∀ ω : Fin 3, 0 ≤ w ω := fun ω => by
    by_cases h0 : ω.val = 0 <;> simp only [w, h0, ite_true, ite_false] <;> norm_num
  have hw_sum : ∑ ω : Fin 3, w ω = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [w]
  have hbad : (Finset.univ.filter (fun ω : Fin 3 =>
      ∃ k ∈ (Finset.univ : Finset (Fin 2)), (1 / 20 : ℝ) ≤ |s₁ ω k - s₂ ω k|)).sum w ≤ 1 / 4 := by
    have hsub : Finset.univ.filter (fun ω : Fin 3 =>
        ∃ k ∈ (Finset.univ : Finset (Fin 2)), (1 / 20 : ℝ) ≤ |s₁ ω k - s₂ ω k|) ⊆ {2} := by
      intro ω hω
      obtain ⟨k, _, hk⟩ := (mem_filter.1 hω).2
      by_cases h2 : ω.val = 2
      · exact mem_singleton.2 (Fin.ext h2)
      · simp only [s₁, s₂, h2, ite_false] at hk
        norm_num at hk
    exact (sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hw_nn ω).trans_eq (by simp [w])
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral_thresholdAcceptProb (by norm_num),
      thresholdAcceptProb_eq_div_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · have h := expected_abs_thresholdAcceptProb_sub_le hw_nn hw_sum
      (K := (Finset.univ : Finset (Fin 2))) univ_nonempty s₁ s₂
      (a := 4 / 5) (b := 1) (δ := 1 / 20) (η := 1 / 4) (by norm_num) (by norm_num)
      (by convert hbad)
    norm_num at h
    exact h

-- Automation API witness (`@[simp]` and `scoped grind_pattern`).
open scoped Cslib.Probability.RandomThresholdDistinguisher in
private example {a b : ℝ} (hab : a < b) (x : ℝ) :
    0 ≤ thresholdAcceptProb a b x ∧ thresholdAcceptProb a b x ≤ 1 ∧
      thresholdAcceptProb a b a + thresholdAcceptProb a b b = 1 := by
  grind

end Witnesses

end Cslib.Probability.RandomThresholdDistinguisher
