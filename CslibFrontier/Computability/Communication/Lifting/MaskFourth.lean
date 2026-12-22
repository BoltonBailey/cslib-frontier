/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.MaskEnergy
public import CslibFrontier.Computability.Communication.Lifting.MaskLocal
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import Mathlib.Tactic.Positivity

/-!
# Fourth moments of masked lookups on a product of four-bit cubes

Expand one address at a time. Each partial Fourier coefficient is a function of
the remaining addresses. Cauchy–Schwarz bounds the cross terms in the square of
the local Fourier energy, so the degree discounts multiply across the blocks.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fill the address in each coordinate from two reveals and two free mask bits. -/
@[expose] def maskFill (u : ι → Reveal) (w : ι → Fin 4) (p : ι × Fin 4) : Bool :=
  maskRow (u p.1) (w p.1) p.2

/-- The conditional mean of a function of the addresses given the masked bits. -/
@[expose] noncomputable def maskMean (f : (ι × Fin 4 → Bool) → ℝ) (u : ι → Reveal) : ℝ :=
  𝔼 w, f (maskFill u w)

private theorem fourth_sum {α β : Type*} [Fintype α] [Fintype β]
    (w t : α → ℝ) (F : α → β → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    (h : ∀ i, (𝔼 u, F i u ^ 4) ≤ t i ^ 2) :
    (𝔼 u, (∑ i, w i * F i u ^ 2) ^ 2) ≤ (∑ i, w i * t i) ^ 2 := by
  simp only [sq, sum_mul]
  simp only [mul_sum, expect_sum_comm]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hpair := ForMathlib.Fintype.expect_sq_mul_sq_le (F i) (F j) (ht i) (ht j) (h i) (h j)
  simp only [sq] at hpair
  simp only [mul_mul_mul_comm (w i) _ (w j), ← mul_expect]
  exact mul_le_mul_of_nonneg_left hpair (mul_nonneg (hw i) (hw j))

private noncomputable def sliceMean (f : (ι × Fin 4 → Bool) → ℝ) (i : ι)
    (u : ι → Reveal) (t : Fin 4 → Bool) : ℝ :=
  𝔼 w, f (putBlock i t (maskFill u w))

private theorem maskMean_update (f : (ι × Fin 4 → Bool) → ℝ) (i : ι)
    (u : ι → Reveal) (r : Reveal) :
    maskMean f (Function.update u i r) = 𝔼 w, sliceMean f i u (maskRow r w) := by
  unfold maskMean sliceMean
  rw [← Fintype.expect_expect_update (fun w => f (maskFill (Function.update u i r) w)) i,
    expect_comm]
  refine expect_congr rfl fun v _ => expect_congr rfl fun w _ => congrArg f ?_
  funext p
  by_cases hi : p.1 = i <;> simp [maskFill, putBlock, hi]

private theorem sliceMean_coeff (f : (ι × Fin 4 → Bool) → ℝ) (i : ι)
    (u : ι → Reveal) (S : Finset (Fin 4)) :
    fourierCoeff (sliceMean f i u) S = maskMean (partialCoeff f i S) u := by
  simp only [fourierCoeff, sliceMean, maskMean, partialCoeff, expect_mul]
  exact expect_comm _ _ _

omit [Fintype ι] in
private theorem coeff_support {f : (ι × Fin 4 → Bool) → ℝ} {i : ι} {J : Finset ι}
    (h : ∀ x y, (∀ p : ι × Fin 4, p.1 ∈ insert i J → x p = y p) → f x = f y)
    (S : Finset (Fin 4)) (x y : ι × Fin 4 → Bool)
    (hxy : ∀ p : ι × Fin 4, p.1 ∈ J → x p = y p) :
    partialCoeff f i S x = partialCoeff f i S y := by
  refine expect_congr rfl fun t _ => congrArg (· * chi ℝ S t) (h _ _ ?_)
  intro p hp
  by_cases e : p.1 = i
  · simp [putBlock, e]
  · simp [putBlock, e, hxy p ((mem_insert.mp hp).resolve_left e)]

private theorem maskMean_fourth_aux (J : Finset ι) (f : (ι × Fin 4 → Bool) → ℝ)
    (hf : ∀ x y, (∀ p : ι × Fin 4, p.1 ∈ J → x p = y p) → f x = f y) :
    (𝔼 u, maskMean f u ^ 4) ≤ noiseStability ((99 / 100 : ℝ) ^ 2) f ^ 2 := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    let x : ι × Fin 4 → Bool := fun _ => false
    have hconst (y) : f y = f x := hf _ _ (by simp)
    have h : f x ^ 2 ≤ noiseStability ((99 / 100 : ℝ) ^ 2) f := by
      simpa only [hconst, Fintype.expect_const] using
        sq_expect_le_noiseStability (sq_nonneg (99 / 100 : ℝ)) f
    simpa only [maskMean, hconst, Fintype.expect_const, ← pow_mul] using
      pow_le_pow_left₀ (sq_nonneg _) h 2
  | @insert i J _ ih =>
    rw [← Fintype.expect_expect_update (fun u => maskMean f u ^ 4) i]
    let w (S : Finset (Fin 4)) := ((99 / 100 : ℝ) ^ 2) ^ S.card
    have hw (S) : 0 ≤ w S := by
      unfold w
      positivity
    calc
      _ ≤ 𝔼 u, (∑ S, w S * maskMean (partialCoeff f i S) u ^ 2) ^ 2 := by
        refine expect_le_expect fun u _ => ?_
        simpa only [maskMean_update, sliceMean_coeff, w] using
          mask_local (sliceMean f i u)
      _ ≤ (∑ S, w S * noiseStability ((99 / 100 : ℝ) ^ 2) (partialCoeff f i S)) ^ 2 :=
        fourth_sum w _ (fun S => maskMean (partialCoeff f i S)) hw
          (fun _ => noiseStability_nonneg (sq_nonneg _) _) fun S => ih _ (coeff_support hf S)
      _ ≤ _ := pow_le_pow_left₀
        (sum_nonneg fun S _ => mul_nonneg (hw S) (noiseStability_nonneg (sq_nonneg _) _))
        (sum_partialCoeff_le f i) _

/-- The fourth moment of the masked conditional mean is controlled by the square
of the Fourier energy, with a strict geometric discount independent of dimension. -/
theorem maskMean_fourth (f : (ι × Fin 4 → Bool) → ℝ) :
    (𝔼 u, maskMean f u ^ 4) ≤ noiseStability ((99 / 100 : ℝ) ^ 2) f ^ 2 :=
  maskMean_fourth_aux univ f fun _ _ h => congrArg f (funext fun p => h p (mem_univ _))

end Cslib.Communication.Lifting
