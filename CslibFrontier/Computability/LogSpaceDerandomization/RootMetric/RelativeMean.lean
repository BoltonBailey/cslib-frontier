/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.FineProductMean
public import CslibFrontier.Computability.LogSpaceDerandomization.EstimatorSchedule
public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.DyadicEnvelope
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.Minkowski
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The relative error of a conditional mean at a scale

The raw row of a task at rate `a` sums tables of rate `b` over many scales `b / a`. Its error is
measured in units of the task, as `min 1 (|S - d| / (1 + d))` for the true entry `d`. Here the
contribution of one scale is bounded by the root distance of its tables. A coarse table (`b ≥ a`)
must be dominated by `d` and pays `b / a`, and a fine table (`b ≤ a`) pays `(b / a) ^ 3`, in fourth
powers. No power of the rate `a` alone occurs.

## Main results

* `Cslib.rowNormPow_relative_coarse_le`, `Cslib.rowNormPow_relative_fine_le`: the two cases.
* `Cslib.rowNormPow_preparation_le`: the second signal.
* `Cslib.LogSpaceEstimation.rowNormPow_relative_sum_le`: the sum over the scales of a prefix.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Lemma 7.3 (preprint, not peer reviewed).
-/

public section

open Finset
open scoped BigOperators

namespace Cslib

/-- The clipped relative error of a sum is at most the sum of the clipped relative errors. -/
private theorem min_relative_sum_le {I : Type*} (S : Finset I) (f g : I → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    min 1 (|∑ i ∈ S, f i - ∑ i ∈ S, g i| / (1 + d)) ≤
      ∑ i ∈ S, min 1 (|f i - g i| / (1 + d)) := by
  have hd' : 0 < 1 + d := by linarith
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih _)
    have h : |f i + ∑ j ∈ S, f j - (g i + ∑ j ∈ S, g j)| / (1 + d) ≤
        |f i - g i| / (1 + d) + |∑ j ∈ S, f j - ∑ j ∈ S, g j| / (1 + d) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hd'.le
      calc _ = |(f i - g i) + (∑ j ∈ S, f j - ∑ j ∈ S, g j)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have h₁ : 0 ≤ |f i - g i| / (1 + d) := by positivity
    have h₂ : 0 ≤ |∑ j ∈ S, f j - ∑ j ∈ S, g j| / (1 + d) := by positivity
    rcases min_cases 1 (|f i - g i| / (1 + d)) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases min_cases 1 (|∑ j ∈ S, f j - ∑ j ∈ S, g j| / (1 + d)) with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rw [e, e'] <;>
    first
      | exact (min_le_left _ _).trans (by linarith)
      | exact (min_le_right _ _).trans h

variable {Ω V : Type*} [Fintype Ω] [Fintype V] {s : ℕ} {N u : ℝ} {X Y : Ω → V → Prop}
  [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]

/-- **A coarse scale.** If the scaled true mean is at most `K₀` times the entry `G`, the relative
error of the scaled mean is bounded by the scale and the root distance of the tables. -/
theorem rowNormPow_relative_coarse_le (hs : s ≠ 0) (hN : 0 < N) (hu : 0 < u) {c K₀ : ℝ}
    (hc : 0 ≤ c) (hK₀ : 0 ≤ K₀) {G : V → V → ℝ} (hG : ∀ x y, 0 ≤ G x y) {H H' : Ω → V → V → ℝ}
    (hH : ∀ σ x y, 0 ≤ H σ x y) (hH' : ∀ σ x y, 0 ≤ H' σ x y)
    (hdom : ∀ x y, c * conditionalTableMean X Y H x y ≤ K₀ * G x y) :
    rowNormPow s N u X Y (fun _ x y => min 1 (|c * conditionalTableMean X Y H x y -
        c * conditionalTableMean X Y H' x y| / (1 + G x y))) ≤
      (2 * (3 * K₀ + 3) ^ (s - 1) * (s : ℝ) ^ s * (2 ^ (s - 1) * (s : ℝ) ^ s)) * c *
        rootDistPow s N u X Y H H' := by
  have hpoint : rowNormPow s N u X Y (fun _ x y => min 1 (|c * conditionalTableMean X Y H x y -
        c * conditionalTableMean X Y H' x y| / (1 + G x y))) ≤
      (2 * (3 * K₀ + 3) ^ (s - 1) * (s : ℝ) ^ s) * rootDistPow s N u X Y
        (fun _ x y => c * conditionalTableMean X Y H x y)
        (fun _ x y => c * conditionalTableMean X Y H' x y) := by
    refine rowNormPow_le_mul (by positivity) fun σ x y _ _ => ?_
    have hA : 0 ≤ c * conditionalTableMean X Y H x y :=
      mul_nonneg hc (expect_nonneg fun σ _ => hH σ x y)
    have hA' : 0 ≤ c * conditionalTableMean X Y H' x y :=
      mul_nonneg hc (expect_nonneg fun σ _ => hH' σ x y)
    have hden : 0 < 1 + G x y := by linarith [hG x y]
    rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
    have h₁ := mul_min_pow_le_homogeneousLoss hs hK₀ (hG x y) one_pos hA (hdom x y) hA'
    rw [one_mul] at h₁
    calc _ ≤ _ := h₁
      _ ≤ 2 * (3 * K₀ + 3) ^ (s - 1) * _ := mul_le_mul_of_nonneg_left
          (homogeneousLoss_le_rpow_inv_sub_pow hs hA hA') (by positivity)
      _ = _ := by ring
  calc _ ≤ _ := hpoint
    _ ≤ (2 * (3 * K₀ + 3) ^ (s - 1) * (s : ℝ) ^ s) *
        ((2 ^ (s - 1) * (s : ℝ) ^ s) * c * rootDistPow s N u X Y H H') :=
      mul_le_mul_of_nonneg_left (rootDistPow_conditionalTableMean_mul_le hs hN hu hc hH hH')
        (by positivity)
    _ = _ := by ring

/-- **A fine scale.** The tables vanish off the narrower terminal mask `Yb`, whose density is the
smaller one, and are sampled with the ratio of the densities. -/
theorem rowNormPow_relative_fine_le {Γ Υ : Type*} [Fintype Γ] [Fintype Υ] (X : Γ → V → Prop)
    (Ya Yb : Υ → V → Prop) [∀ γ x, Decidable (X γ x)] [∀ τ y, Decidable (Ya τ y)]
    [∀ τ y, Decidable (Yb τ y)] (hs : s ≠ 0) (hNu : 0 ≤ N * u) {a b πa πb Ca cb C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hπa : 0 < πa) (hπb : 0 < πb) (hCa : 0 ≤ Ca) (hcb : 0 < cb)
    (hupper : πa ≤ Ca * a) (hlower : cb * b ≤ πb)
    (hYaπ : ∀ y, (dens {τ | Ya τ y} : ℝ) = πa) (hYbπ : ∀ y, (dens {τ | Yb τ y} : ℝ) = πb)
    (hsub : ∀ τ y, Yb τ y → Ya τ y) {G : V → V → ℝ} (hG : ∀ x y, 0 ≤ G x y)
    {H H' : (Γ × Υ) → V → V → ℝ}
    (hH : ∀ σ x y, H σ x y ∈ Set.Icc 0 C) (hH' : ∀ σ x y, H' σ x y ∈ Set.Icc 0 C)
    (hH0 : ∀ σ x y, ¬Yb σ.2 y → H σ x y = 0) (hH0' : ∀ σ x y, ¬Yb σ.2 y → H' σ x y = 0) :
    rowNormPow s N u (fun (σ : Γ × Υ) x => X σ.1 x) (fun σ y => Ya σ.2 y)
        (fun _ x y => min 1 (|b / a * (πa / πb) * conditionalTableMean
          (fun (σ : Γ × Υ) x => X σ.1 x) (fun σ y => Ya σ.2 y) H x y -
          b / a * (πa / πb) * conditionalTableMean
            (fun (σ : Γ × Υ) x => X σ.1 x) (fun σ y => Ya σ.2 y) H' x y| / (1 + G x y))) ≤
      (Ca / cb * (s * C ^ (((s : ℝ) - 1) / s)) ^ s) * (b / a) ^ (s - 1) *
        rootDistPow s N u (fun (σ : Γ × Υ) x => X σ.1 x) (fun σ y => Yb σ.2 y) H H' := by
  have hmean : rowNormPow s N u (fun (σ : Γ × Υ) x => X σ.1 x) (fun σ y => Ya σ.2 y)
        (fun _ x y => min 1 (|b / a * (πa / πb) * conditionalTableMean
          (fun (σ : Γ × Υ) x => X σ.1 x) (fun σ y => Ya σ.2 y) H x y -
          b / a * (πa / πb) * conditionalTableMean
            (fun (σ : Γ × Υ) x => X σ.1 x) (fun σ y => Ya σ.2 y) H' x y| / (1 + G x y))) ≤
      1 * rowNormPow s N u (fun (σ : Γ × Υ) x => X σ.1 x) (fun σ y => Ya σ.2 y)
        (fun _ x y => conditionalTableMean (fun (σ : Γ × Υ) x => X σ.1 x) (fun σ y => Ya σ.2 y)
          (fun σ x y => b / a * (πa / πb) * (H σ x y - H' σ x y)) x y) := by
    refine rowNormPow_le_mul hNu fun σ x y _ _ => ?_
    have hden : 1 ≤ 1 + G x y := by linarith [hG x y]
    rw [one_mul, conditionalTableMean_mul_sub,
      abs_of_nonneg (le_min zero_le_one (by positivity))]
    exact pow_le_pow_left₀ (le_min zero_le_one (by positivity))
      ((min_le_right _ _).trans (div_le_self (abs_nonneg _) hden)) s
  rw [one_mul] at hmean
  have hroot := rowNormPow_sub_le_rootDistPow (X := fun (σ : Γ × Υ) x => X σ.1 x)
    (Y := fun (σ : Γ × Υ) y => Yb σ.2 y) hs hNu (H := H) (H' := H')
    (fun σ x y _ _ => hH σ x y) fun σ x y _ _ => hH' σ x y
  calc _ ≤ _ := hmean
    _ ≤ (b / a) ^ s * (πa / πb) * rowNormPow s N u (fun (σ : Γ × Υ) x => X σ.1 x)
        (fun σ y => Yb σ.2 y) (fun σ x y => H σ x y - H' σ x y) :=
      rowNormPow_fineMean_le X Ya Yb hs hNu (by positivity) hπa hπb hYaπ hYbπ hsub _
        fun σ x y h => by rw [hH0 σ x y h, hH0' σ x y h, sub_zero]
    _ ≤ (Ca / cb * (b / a) ^ (s - 1)) * _ :=
      mul_le_mul (fineScaleCost_le hs ha hb hπb hCa hcb hupper hlower) hroot
        (rowNormPow_nonneg hNu _) (by positivity)
    _ = _ := by ring

/-- **The second signal.** The mean of a scaled preparation table over a narrower terminal mask
`Yt` is compared with the true mean. The preparation is already in the units of the task, so no
rate occurs. -/
theorem rowNormPow_preparation_le (hs : s ≠ 0) (hNu : 0 ≤ N * u) {Yt : Ω → V → Prop}
    [∀ σ y, Decidable (Yt σ y)] (hsub : ∀ σ y, Yt σ y → Y σ y) (ζ : ℝ) {C : ℝ}
    {H H' : Ω → V → V → ℝ} (hH : ∀ σ x y, H σ x y ∈ Set.Icc 0 C)
    (hH' : ∀ σ x y, H' σ x y ∈ Set.Icc 0 C) :
    rowNormPow s N u X Yt (fun _ x y => min 1 |conditionalTableMean X Yt
        (fun σ x y => ζ * H' σ x y) x y - ζ * conditionalTableMean X Yt H x y|) ≤
      (|ζ| * (s * C ^ (((s : ℝ) - 1) / s))) ^ s * rootDistPow s N u X Y H H' := by
  have hmean : rowNormPow s N u X Yt (fun _ x y => min 1 |conditionalTableMean X Yt
        (fun σ x y => ζ * H' σ x y) x y - ζ * conditionalTableMean X Yt H x y|) ≤
      |ζ| ^ s * rowNormPow s N u X Yt (fun _ x y =>
        conditionalTableMean X Yt (fun σ x y => H σ x y - H' σ x y) x y) := by
    refine rowNormPow_le_mul hNu fun σ x y _ _ => ?_
    rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _)), ← mul_pow, ← abs_mul]
    refine pow_le_pow_left₀ (le_min zero_le_one (abs_nonneg _)) ((min_le_right _ _).trans ?_) s
    rw [abs_sub_comm]
    simp only [conditionalTableMean, expect_sub_distrib, ← mul_expect, mul_sub, le_refl]
  calc _ ≤ _ := hmean
    _ ≤ |ζ| ^ s * rowNormPow s N u X Yt (fun σ x y => H σ x y - H' σ x y) :=
      mul_le_mul_of_nonneg_left (rowNormPow_conditionalTableMean_le hs hNu X Yt _) (by positivity)
    _ ≤ |ζ| ^ s * rowNormPow s N u X Y (fun σ x y => H σ x y - H' σ x y) :=
      mul_le_mul_of_nonneg_left (rowNormPow_mono_terminal hNu hsub _) (by positivity)
    _ ≤ |ζ| ^ s * _ := mul_le_mul_of_nonneg_left
      (rowNormPow_sub_le_rootDistPow hs hNu (fun σ x y _ _ => hH σ x y)
        fun σ x y _ _ => hH' σ x y) (by positivity)
    _ = _ := by rw [mul_pow]; ring

namespace LogSpaceEstimation

/-- The fourth power of the cost of a scale, for the two cases of `binNormCost`. -/
theorem binNormCost_four_pow (h : ℝ) :
    binNormCost 4 h ^ 4 = if 0 ≤ h then (2 : ℝ) ^ h else ((2 : ℝ) ^ h) ^ 3 := by
  rw [binNormCost, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  split_ifs
  · congr 1; push_cast; ring
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring

/-- **The mean error of a prefix.** Each of finitely many lines has a scale `h i`, and no scale
occurs more than `R` times. If the relative error of line `i` is at most `δ * scaleMajorant (h i)`,
the relative error of the sum is at most a multiple of `δ` that depends on `R` only. -/
theorem rowNormPow_relative_sum_le {I : Type*} (hs : s ≠ 0) (hNu : 0 ≤ N * u) (S : Finset I)
    (h : I → ℤ) {R : ℕ} (hR : ∀ z, #{i ∈ S | h i = z} ≤ R) {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (f g : I → V → V → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ S, rowNormPow s N u X Y
      (fun _ x y => min 1 (|f i x y - g i x y| / (1 + d x y))) ≤ (δ * scaleMajorant (h i)) ^ s) :
    rowNormPow s N u X Y (fun _ x y =>
        min 1 (|∑ i ∈ S, f i x y - ∑ i ∈ S, g i x y| / (1 + d x y))) ≤
      (R * (∑' z, scaleMajorant z) * δ) ^ s := by
  have h₁ : rowNormPow s N u X Y (fun _ x y =>
        min 1 (|∑ i ∈ S, f i x y - ∑ i ∈ S, g i x y| / (1 + d x y))) ≤
      1 * rowNormPow s N u X Y (fun _ x y =>
        ∑ i ∈ S, 1 * min 1 (|f i x y - g i x y| / (1 + d x y))) := by
    refine rowNormPow_le_mul hNu fun σ x y _ _ => ?_
    have hden : 0 < 1 + d x y := by linarith [hd x y]
    simp only [one_mul]
    rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
    exact pow_le_pow_left₀ (le_min zero_le_one (by positivity))
      ((min_relative_sum_le S _ _ (hd x y)).trans (le_abs_self _)) s
  rw [one_mul] at h₁
  refine (h₁.trans (rowNormPow_sum_le_pow_sum hs hNu S _ (fun _ => 1)
    (fun i => δ * scaleMajorant (h i)) (fun _ _ => zero_le_one)
    (fun i _ => mul_nonneg hδ (scaleMajorant_nonneg _)) hf)).trans ?_
  refine pow_le_pow_left₀ (sum_nonneg fun i _ => by
    rw [one_mul]; exact mul_nonneg hδ (scaleMajorant_nonneg _)) ?_ s
  simp only [one_mul]
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hδ
  classical
  calc ∑ i ∈ S, scaleMajorant (h i)
      = ∑ z ∈ S.image h, ∑ i ∈ S with h i = z, scaleMajorant (h i) :=
        (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem h hi) _).symm
    _ ≤ R * ∑' z, scaleMajorant z :=
        sum_le_mul_tsum_scaleMajorant _ (Nat.cast_nonneg R) fun z _ => by
          rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR z) (scaleMajorant_nonneg z)

end LogSpaceEstimation

end Cslib
