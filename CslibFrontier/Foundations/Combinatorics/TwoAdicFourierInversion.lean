/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cosine Fourier Inversion for Signed Integer Empirical Sums

Defines the exact collision probability `twoAdicCollisionProb` of independent signed integer draws
from `{-W, …, W}`, proves the empirical pushforward identity `twoAdicCollisionProb_emp`, and
establishes the cosine Fourier inversion formula `twoAdicCollisionProb_eq_integral` on `[-π, π]`.

## Main definitions

* `Cslib.Combinatorics.twoAdicDelta`, `Cslib.Combinatorics.twoAdicM`: heavy-mode probability
  threshold `1 / (8 * (2 * W + 1))` and sample half-count `⌈600 * W³ * log (100 * W)⌉`.
* `Cslib.Combinatorics.signedInt`: signed integer coefficient (`false ↦ a`, `true ↦ -a`).
* `Cslib.Combinatorics.twoAdicCollisionProb`: exact finite collision probability `Pr[Z = 0]`.
* `Cslib.Combinatorics.empCountWeight`: normalized empirical probability mass function of a map
  `v : α → ℤ` over a nonempty finset `A`.

## Main results

* `Cslib.Combinatorics.empCountWeight_nonneg`, `Cslib.Combinatorics.sum_empCountWeight`:
  probability-weight properties of `empCountWeight`.
* `Cslib.Combinatorics.twoAdicCollisionProb_emp`: equality between the direct product count of
  zero signed sums over `A₁ × A₂` and `twoAdicCollisionProb` under `empCountWeight`.
* `Cslib.Combinatorics.twoAdicCollisionProb_eq_integral`: exact cosine Fourier inversion formula
  on `[-π, π]`.
-/

public section

namespace Cslib.Combinatorics

open Finset Real
open scoped BigOperators

section Definitions

/-- Heavy-value probability threshold `δ = 1 / (8 * (2 * W + 1))`. -/
@[expose] noncomputable def twoAdicDelta (W : ℕ) : ℝ :=
  1 / (8 * (2 * (W : ℝ) + 1))

/-- Sample half-count `M = ⌈600 * W³ * log (100 * W)⌉`. -/
@[expose] noncomputable def twoAdicM (W : ℕ) : ℕ :=
  Nat.ceil (600 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)))

/-- Integer signed summand `a` when `b = false`, and `-a` when `b = true`. -/
@[expose] def signedInt (b : Bool) (a : ℤ) : ℤ :=
  if b then -a else a

/-- Exact collision probability `Pr[Z = 0]` for `m₁` draws from `μ₁` and `m₂` draws from `μ₂` on
`Icc (-W) W` with independent uniform signs. -/
@[expose] noncomputable def twoAdicCollisionProb (μ₁ μ₂ : ℤ → ℝ) (W m₁ m₂ : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (m₁ + m₂)) *
    ∑ x : Fin m₁ → Icc (-(W : ℤ)) W,
    ∑ y : Fin m₂ → Icc (-(W : ℤ)) W,
      (∏ i : Fin m₁, μ₁ (x i).val) * (∏ j : Fin m₂, μ₂ (y j).val) *
        ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
          if (∑ i, signedInt (σ i) (x i).val) + (∑ j, signedInt (τ j) (y j).val) = 0 then
            (1 : ℝ)
          else 0

/-- Empirical probability weight of `a : ℤ` under `v : α → ℤ` over a nonempty finset `A`. -/
@[expose] noncomputable def empCountWeight {α : Type*} (A : Finset α)
    (v : α → ℤ) (a : ℤ) : ℝ :=
  (#(A.filter fun t => v t = a) : ℝ) / (#A : ℝ)

theorem empCountWeight_nonneg {α : Type*} (A : Finset α) (v : α → ℤ) (a : ℤ) :
    0 ≤ empCountWeight A v a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sum_empCountWeight {α : Type*} {A : Finset α} (hA : A.Nonempty)
    {W : ℕ} {v : α → ℤ} (hv : ∀ t ∈ A, v t ∈ Icc (-(W : ℤ)) W) :
    ∑ a ∈ Icc (-(W : ℤ)) W, empCountWeight A v a = 1 := by
  simp only [empCountWeight, ← sum_div, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem hv]
  exact div_self (Nat.cast_ne_zero.mpr hA.card_pos.ne')

end Definitions

section EmpiricalPushforward

private theorem sum_fiber_emp_aux {α : Type*} {A : Finset α} (hA : A.Nonempty)
    {W m : ℕ} {v : α → ℤ} (hv : ∀ t ∈ A, v t ∈ Icc (-(W : ℤ)) W)
    (g : (Fin m → ℤ) → ℝ) :
    (∑ x : Fin m → A, g (fun i => v (x i).val)) =
      (#A : ℝ) ^ m * ∑ z : Fin m → Icc (-(W : ℤ)) W,
        (∏ i : Fin m, empCountWeight A v (z i).val) * g (fun i => (z i).val) := by
  classical
  let f : (Fin m → A) → (Fin m → Icc (-(W : ℤ)) W) := fun x i => ⟨v (x i).val, hv _ (x i).property⟩
  rw [← Finset.sum_fiberwise Finset.univ f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hfib : Finset.univ.filter (fun x => f x = z) =
      Fintype.piFinset fun i => Finset.univ.filter fun t : A => v t.val = (z i).val := by
    ext x
    simp [f, Fintype.mem_piFinset, funext_iff, Subtype.ext_iff]
  rw [Finset.sum_congr rfl fun x hx =>
        congrArg g (funext fun i => congrArg (fun p => (p i).val) (Finset.mem_filter.mp hx).2),
    Finset.sum_const, nsmul_eq_mul, hfib, Fintype.card_piFinset, Nat.cast_prod]
  have hcard (c : ℤ) : #(Finset.univ.filter fun t : A => v t.val = c) =
      #(A.filter fun t => v t = c) := by
    rw [Finset.card_filter, Finset.card_filter,
      Finset.sum_coe_sort A fun t => if v t = c then 1 else 0]
  simp only [hcard, empCountWeight, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  field_simp [pow_ne_zero m ((Nat.cast_ne_zero (R := ℝ)).mpr hA.card_pos.ne')]

/-- Pushing uniform product draws over finite `A₁ × A₂` forward along `(v₁, v₂)` equals
`twoAdicCollisionProb` under the empirical weights. -/
theorem twoAdicCollisionProb_emp {α₁ α₂ : Type*}
    {A₁ : Finset α₁} {A₂ : Finset α₂} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    {W m₁ m₂ : ℕ} {v₁ : α₁ → ℤ} {v₂ : α₂ → ℤ}
    (hv₁ : ∀ t ∈ A₁, v₁ t ∈ Icc (-(W : ℤ)) W) (hv₂ : ∀ t ∈ A₂, v₂ t ∈ Icc (-(W : ℤ)) W) :
    (∑ x : Fin m₁ → A₁, ∑ y : Fin m₂ → A₂, ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
        if (∑ i, signedInt (σ i) (v₁ (x i).val)) +
            (∑ j, signedInt (τ j) (v₂ (y j).val)) = 0 then (1 : ℝ) else 0) /
      ((#A₁ : ℝ) ^ m₁ * (#A₂ : ℝ) ^ m₂ * (2 : ℝ) ^ (m₁ + m₂)) =
      twoAdicCollisionProb (empCountWeight A₁ v₁) (empCountWeight A₂ v₂) W m₁ m₂ := by
  let H (u₁ : Fin m₁ → ℤ) (u₂ : Fin m₂ → ℤ) : ℝ :=
    ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
      if (∑ i, signedInt (σ i) (u₁ i)) + (∑ j, signedInt (τ j) (u₂ j)) = 0 then (1 : ℝ) else 0
  change (∑ x : Fin m₁ → A₁, ∑ y : Fin m₂ → A₂,
      H (fun i => v₁ (x i).val) (fun j => v₂ (y j).val)) / _ = _
  simp_rw [fun (x : Fin m₁ → A₁) => sum_fiber_emp_aux hA₂ hv₂ (H (fun i => v₁ (x i).val)),
    ← Finset.mul_sum]
  rw [sum_fiber_emp_aux hA₁ hv₁ (fun u₁ => ∑ z₂ : Fin m₂ → Icc (-(W : ℤ)) W,
      (∏ j, empCountWeight A₂ v₂ (z₂ j).val) * H u₁ (fun j => (z₂ j).val)),
    ← mul_assoc, mul_comm ((#A₂ : ℝ) ^ m₂), twoAdicCollisionProb]
  rw [mul_div_mul_left _ _ (mul_ne_zero
      (pow_ne_zero m₁ (Nat.cast_ne_zero.mpr hA₁.card_pos.ne'))
      (pow_ne_zero m₂ (Nat.cast_ne_zero.mpr hA₂.card_pos.ne'))),
    div_eq_mul_inv, mul_comm, one_div]
  refine congrArg _ (Finset.sum_congr rfl fun z₁ _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z₂ _ => (mul_assoc _ _ _).symm

end EmpiricalPushforward

section FourierInversion

private theorem integral_cos_int_mul (z : ℤ) :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos (θ * (z : ℝ)) =
      if z = 0 then (1 : ℝ) else 0 := by
  split_ifs with hz
  · subst hz
    simp only [Int.cast_zero, mul_zero, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    field_simp [Real.pi_ne_zero]
    ring
  · rw [intervalIntegral.integral_comp_mul_right Real.cos (Int.cast_ne_zero.mpr hz), integral_cos]
    simp [neg_mul, mul_comm Real.pi, Real.sin_int_mul_pi]

private theorem sum_cos_signedInt_add (n : ℕ) (a : Fin n → ℤ) (c θ : ℝ) :
    ∑ σ : Fin n → Bool, Real.cos (c + θ * ∑ i, (signedInt (σ i) (a i) : ℝ)) =
      (2 : ℝ) ^ n * Real.cos c * ∏ i, Real.cos (θ * (a i : ℝ)) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_add, ← add_assoc, ih]
    simp only [Fintype.sum_bool, signedInt, ↓reduceIte, Bool.false_eq_true, Int.cast_neg,
      mul_neg, Real.cos_add, Real.cos_neg, Real.sin_neg, Fin.prod_univ_succ, pow_succ']
    ring

private theorem sum_prod_weight_cos {W m : ℕ} (μ : ℤ → ℝ) (θ : ℝ) :
    ∑ x : Fin m → Icc (-(W : ℤ)) W,
      (∏ i : Fin m, μ (x i).val) * ∏ i : Fin m, Real.cos (θ * ((x i).val : ℝ)) =
      (∑ a ∈ Icc (-(W : ℤ)) W, μ a * Real.cos (θ * (a : ℝ))) ^ m := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : Icc (-(W : ℤ)) W) =>
      μ a.val * Real.cos (θ * (a.val : ℝ))),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_coe_sort (Icc (-(W : ℤ)) W) fun a => μ a * Real.cos (θ * (a : ℝ))]

/-- **Exact cosine Fourier inversion identity** on `[-π, π]` for `twoAdicCollisionProb`. -/
theorem twoAdicCollisionProb_eq_integral (μ₁ μ₂ : ℤ → ℝ) (W m₁ m₂ : ℕ) :
    twoAdicCollisionProb μ₁ μ₂ W m₁ m₂ =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
        (∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))) ^ m₁ *
        (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ m₂ := by
  have hpoint (θ : ℝ) :
      (∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))) ^ m₁ *
      (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ m₂ =
      (1 / (2 : ℝ) ^ (m₁ + m₂)) *
        ∑ x : Fin m₁ → Icc (-(W : ℤ)) W, ∑ y : Fin m₂ → Icc (-(W : ℤ)) W,
          (∏ i : Fin m₁, μ₁ (x i).val) * (∏ j : Fin m₂, μ₂ (y j).val) *
            ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
              Real.cos (θ * (((∑ i, signedInt (σ i) (x i).val) +
                (∑ j, signedInt (τ j) (y j).val) : ℤ) : ℝ)) := by
    rw [← sum_prod_weight_cos, ← sum_prod_weight_cos, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [Int.cast_add, Int.cast_sum, mul_add, sum_cos_signedInt_add m₂,
      ← Finset.sum_mul, ← Finset.mul_sum]
    have h0 := sum_cos_signedInt_add m₁ (fun i => (x i).val) 0 θ
    simp only [zero_add, Real.cos_zero, mul_one] at h0
    rw [h0, pow_add]
    field_simp [pow_ne_zero m₁ two_ne_zero, pow_ne_zero m₂ two_ne_zero]
  symm
  simp (discharger := exact fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _) only
    [hpoint, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  simp_rw [Finset.mul_sum, mul_left_comm (1 / (2 * Real.pi)), integral_cos_int_mul,
    ← Finset.mul_sum]
  rfl

end FourierInversion

end Cslib.Combinatorics
