/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.ConditionalWalk
public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.DyadicEnvelope
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.Minkowski
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The noise of a prefix of a slack schedule

A prefix averages one difference of budgets per line and slack, by a walk whose length is
proportional to the slack. The noise of a term decreases geometrically in its slack, faster than
the number of terms grows. The noise of the prefix through slack `d` is therefore at most
`(1 / 64) ^ d` times a constant, as the compression bound requires.

## Main results

* `Cslib.rowNormPow_slack_sum_le`: the sum of terms that decrease geometrically in the slack.
* `Cslib.rowNormPow_walk_noise_le`: the noise of one walked difference.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib

variable {Ω V : Type*} [Fintype Ω] [Fintype V] {s : ℕ} {N u : ℝ} {X Y : Ω → V → Prop}
  [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]

private theorem sum_mul_quarter_pow_le (S : Finset ℕ) : ∑ z ∈ S, (z : ℝ) * (1 / 4) ^ z ≤ 1 := by
  have h (z : ℕ) : (z : ℝ) * (1 / 4) ^ z ≤ 1 / 2 * (1 / 2) ^ z := by
    have hz : (2 * z : ℝ) ≤ 2 ^ z := by
      rcases z with _ | z
      · simp
      · have : z + 1 ≤ 2 ^ z := Nat.lt_two_pow_self
        rw [pow_succ]
        have : ((z + 1 : ℕ) : ℝ) ≤ 2 ^ z := by exact_mod_cast this
        linarith
    have hq : (1 / 4 : ℝ) ^ z * 2 ^ z = (1 / 2) ^ z := by rw [← mul_pow]; norm_num
    have : (0 : ℝ) ≤ (1 / 4) ^ z := by positivity
    nlinarith
  obtain ⟨n, hn⟩ := S.exists_nat_subset_range
  calc ∑ z ∈ S, (z : ℝ) * (1 / 4) ^ z ≤ ∑ z ∈ range n, (z : ℝ) * (1 / 4) ^ z :=
        sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => by positivity
    _ ≤ ∑ z ∈ range n, 1 / 2 * (1 / 2 : ℝ) ^ z := sum_le_sum fun z _ => h z
    _ ≤ 1 := by
        rw [← mul_sum, geom_sum_eq (by norm_num)]
        have : (0 : ℝ) < (1 / 2) ^ n := by positivity
        have h : 1 / 2 * (((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1)) = 1 - (1 / 2) ^ n := by ring
        linarith

/-- **The noise of a prefix.** Each of finitely many terms has a slack of at least `d`, and slack
`z` occurs at most `R * z` times. If a term of slack `z` is at most `δ * (1 / 256) ^ z` in norm, the
sum is at most `R * δ * (1 / 64) ^ d`. -/
theorem rowNormPow_slack_sum_le {I : Type*} (hs : s ≠ 0) (hNu : 0 ≤ N * u) (S : Finset I)
    (slack : I → ℕ) {R d : ℕ} (hR : ∀ z, #{i ∈ S | slack i = z} ≤ R * z)
    (hd : ∀ i ∈ S, d ≤ slack i) (Z : I → Ω → V → V → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ : ∀ i ∈ S, rowNormPow s N u X Y (Z i) ≤ (δ * (1 / 256) ^ slack i) ^ s) :
    rowNormPow s N u X Y (fun σ x y => ∑ i ∈ S, Z i σ x y) ≤ (R * δ * (1 / 64) ^ d) ^ s := by
  have h := rowNormPow_sum_le_pow_sum hs hNu S Z (fun _ => 1) (fun i => δ * (1 / 256) ^ slack i)
    (fun _ _ => zero_le_one) (fun _ _ => by positivity) hZ
  simp only [one_mul] at h
  refine h.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ?_ s)
  classical
  calc ∑ i ∈ S, δ * (1 / 256) ^ slack i
      = ∑ z ∈ S.image slack, ∑ i ∈ S with slack i = z, δ * (1 / 256) ^ slack i :=
        (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem slack hi) _).symm
    _ ≤ ∑ z ∈ S.image slack, R * δ * (1 / 64) ^ d * (z * (1 / 4) ^ z) := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
        rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
        calc _ ≤ ((R * slack i : ℕ) : ℝ) * (δ * (1 / 256) ^ slack i) := by
              gcongr
              exact hR _
          _ = R * δ * (1 / 64) ^ slack i * (slack i * (1 / 4) ^ slack i) := by
              rw [show (1 / 256 : ℝ) = 1 / 64 * (1 / 4) by norm_num, mul_pow]
              push_cast
              ring
          _ ≤ _ := by
              have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num) (hd i hi)
              gcongr
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) (sum_mul_quarter_pow_le _)

/-- **The noise of one walked difference.** If the difference of slack `z` is at most `δ * B ^ z` in
norm, and walks of `l * z` steps contract by `(B * 256)⁻¹ ^ 4` per unit of slack, then the noise is
at most `3 * δ * (1 / 256) ^ z` in norm. -/
theorem rowNormPow_walk_noise_le {D : Type*} [Fintype D] [Nonempty D] (hNu : 0 ≤ N * u)
    (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) D) {lam : ℝ}
    (hgap : ∀ x y, (G x y).spectralExpansion ≤ lam) {B : ℝ} (hB : 0 < B) {l : ℕ}
    (hl0 : 0 ≤ lam) (hl : lam ^ (2 * l) ≤ ((B * 256)⁻¹) ^ 4) (z : ℕ) (F : Ω → V → V → ℝ) {δ : ℝ}
    (hF : rowNormPow 4 N u X Y F ≤ (δ * B ^ z) ^ 4) :
    rowNormPow 4 N u X Y (fun σ x y =>
        conditionalWalk X Y G (fun _ _ => l * z) F σ x y - rowSliceMean X Y F x y) ≤
      (3 * δ * (1 / 256) ^ z) ^ 4 := by
  refine (rowNormPow_conditionalWalk_le_raw X Y hNu G hgap (l * z) F).trans ?_
  have hpow : lam ^ (2 * (l * z)) ≤ (((B * 256)⁻¹) ^ 4) ^ z := by
    rw [← mul_assoc, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hl z
  calc 32 * lam ^ (2 * (l * z)) * rowNormPow 4 N u X Y F
      ≤ 32 * (((B * 256)⁻¹) ^ 4) ^ z * (δ * B ^ z) ^ 4 := by
        gcongr
    _ = 32 * (δ * (1 / 256) ^ z) ^ 4 := by
        rw [show (B * 256)⁻¹ = B⁻¹ * (1 / 256) by rw [mul_inv]; norm_num, ← pow_mul,
          mul_comm 4 z, pow_mul, mul_pow B⁻¹]
        have : B⁻¹ ^ z * B ^ z = 1 := by rw [← mul_pow, inv_mul_cancel₀ hB.ne', one_pow]
        calc _ = 32 * (δ * (1 / 256) ^ z * (B⁻¹ ^ z * B ^ z)) ^ 4 := by ring
          _ = _ := by rw [this, mul_one]
    _ ≤ 3 ^ 4 * (δ * (1 / 256) ^ z) ^ 4 := by gcongr; norm_num
    _ = _ := by ring

end Cslib
