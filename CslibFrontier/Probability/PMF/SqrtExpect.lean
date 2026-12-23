/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Jensen's Inequality for Square Roots of PMF Expectations

Provides `tsum_mul_sqrt_le_sqrt_tsum` (`E[√f] ≤ √E[f]`) for bounded nonnegative real-valued
scores under a `PMF`, together with affine-plus-square-root expectation and `PMF.bind` averaging
corollaries, factored out of `CslibFrontier.Probability.PMF.Expect` to avoid pulling
`Mathlib.Analysis.Real.Sqrt` into its transitive importer set.

## Main results

* `Cslib.Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum`: `E[√f] ≤ √E[f]` for a nonnegative score
  bounded by `B`.
* `Cslib.Probability.PMF.tsum_toReal_mul_le_add_sqrt_of_support`: pointwise bounds
  `f a ≤ c + √(k * g a)` on `μ.support` survive averaging over `μ`.
* `Cslib.Probability.PMF.bind_apply_toReal_le_add_sqrt`: pointwise bounds
  `(p a b).toReal ≤ c + √(k * (q a b').toReal)` on `μ.support` survive `PMF.bind`.
-/

public section

namespace Cslib.Probability.PMF

/-- Jensen's inequality `E[√f] ≤ √E[f]` for a nonnegative score bounded by `B`. -/
theorem tsum_mul_sqrt_le_sqrt_tsum {α : Type*} (μ : PMF α) {f : α → ℝ} (B : ℝ)
    (h0 : ∀ a, 0 ≤ f a) (hB : ∀ a, f a ≤ B) :
    (∑' a, (μ a).toReal * Real.sqrt (f a)) ≤ Real.sqrt (∑' a, (μ a).toReal * f a) := by
  by_cases hpos : 0 < B
  · have h := sq_tsum_le_tsum_sq μ (g := fun a => Real.sqrt (f a / B))
      (fun _ => Real.sqrt_nonneg _) fun a => Real.sqrt_le_one.mpr ((div_le_one hpos).mpr (hB a))
    simp only [Real.sq_sqrt (div_nonneg (h0 _) hpos.le)] at h
    have hle := Real.le_sqrt_of_sq_le h
    have hL : (fun a => (μ a).toReal * Real.sqrt (f a / B)) =
        fun a => (Real.sqrt B)⁻¹ * ((μ a).toReal * Real.sqrt (f a)) := by
      funext a; rw [Real.sqrt_div (h0 a), div_eq_inv_mul]; ring
    have hR : (fun a => (μ a).toReal * (f a / B)) = fun a => B⁻¹ * ((μ a).toReal * f a) := by
      funext a; rw [div_eq_inv_mul]; ring
    rw [hL, hR, tsum_mul_left, tsum_mul_left, Real.sqrt_mul (inv_nonneg.mpr hpos.le),
      Real.sqrt_inv] at hle
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr (Real.sqrt_pos.mpr hpos))).mp hle
  · have hzero : ∀ a, f a = 0 := fun a => le_antisymm ((hB a).trans (not_lt.mp hpos)) (h0 a)
    simp [hzero]

/-- Pointwise affine-plus-square-root upper bounds on `μ.support` survive averaging over `μ`:
if `0 ≤ g a ≤ B` everywhere, `f` is summable against `(μ a).toReal`, `0 ≤ k`, and
`f a ≤ c + √(k * g a)` on `μ.support`, then `E_μ[f] ≤ c + √(k * E_μ[g])`. -/
theorem tsum_toReal_mul_le_add_sqrt_of_support {α : Type*} (μ : PMF α) {f g : α → ℝ}
    {B c k : ℝ} (hk : 0 ≤ k)
    (hf : Summable fun a => (μ a).toReal * f a)
    (hg0 : ∀ a, 0 ≤ g a) (hgB : ∀ a, g a ≤ B)
    (hle : ∀ a ∈ μ.support, f a ≤ c + Real.sqrt (k * g a)) :
    (∑' a, (μ a).toReal * f a) ≤ c + Real.sqrt (k * ∑' a, (μ a).toReal * g a) := by
  have hsqrt := tsum_mul_sqrt_le_sqrt_tsum μ B hg0 hgB
  have hsumg : Summable fun a => (μ a).toReal * Real.sqrt (g a) :=
    summable_toReal_mul_of_abs_le μ (fun a => Real.sqrt (g a)) (C := Real.sqrt B) fun a _ =>
      (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_sqrt (hgB a))
  have hlin := tsum_toReal_mul_le_affine_of_support μ (a := c) (b := Real.sqrt k) hf hsumg
    fun a ha => by simpa only [Real.sqrt_mul hk] using hle a ha
  rw [Real.sqrt_mul hk]
  exact hlin.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg k)))

/-- Pointwise affine-plus-square-root upper bounds on event probabilities survive `PMF.bind`:
if `0 ≤ k` and `(p a b).toReal ≤ c + √(k * (q a b').toReal)` on `μ.support`, then
`((μ.bind p) b).toReal ≤ c + √(k * ((μ.bind q) b').toReal)`. -/
theorem bind_apply_toReal_le_add_sqrt {α β γ : Type*} (μ : PMF α)
    (p : α → PMF β) (q : α → PMF γ) (b : β) (b' : γ) {c k : ℝ} (hk : 0 ≤ k)
    (hle : ∀ a ∈ μ.support, (p a b).toReal ≤ c + Real.sqrt (k * (q a b').toReal)) :
    ((μ.bind p) b).toReal ≤ c + Real.sqrt (k * ((μ.bind q) b').toReal) := by
  rw [bind_apply_toReal_tsum, bind_apply_toReal_tsum]
  exact tsum_toReal_mul_le_add_sqrt_of_support μ (B := 1) hk
    (summable_toReal_mul_of_abs_le μ _ (C := 1) fun _ _ =>
      (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (toReal_apply_le_one _ _))
    (fun _ => ENNReal.toReal_nonneg) (fun _ => toReal_apply_le_one _ _) hle

end Cslib.Probability.PMF
