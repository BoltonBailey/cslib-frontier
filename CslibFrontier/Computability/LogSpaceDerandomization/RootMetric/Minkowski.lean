/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Minkowski bounds for the integrated vertex norm

The existing `vertexNormPow` is a normalized finite moment on retained sources. Applying
Mathlib's finite Minkowski inequality to the joint environment/source domain gives a bound
on finite sums with arbitrary correlations. The normalization may vanish, and the environment
or retained source sets may be empty.

The weighted budget theorem turns individual moment budgets into a bound by the power of
their weighted sum. In particular, it introduces no factor counting the number of summands.

## Main results

* `Cslib.vertexNormPow_add_rpow_le`: the rooted triangle inequality.
* `Cslib.vertexNormPow_sum_rpow_le`: the rooted finite-sum inequality.
* `Cslib.vertexNormPow_sum_le_pow_sum`, `Cslib.rowNormPow_sum_le_pow_sum`: a finite weighted sum of
  individual moment budgets.
* `Cslib.vertexNormPow_add_le_pow_add`, `Cslib.vertexNormPow_sub_le_pow_add`,
  `Cslib.rowNormPow_sub_le_pow_add`: the same for two terms.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib

variable {Ω V I : Type*} [Fintype Ω] [Fintype V]
  {p : ℕ} {N u : ℝ} {X : Ω → V → Prop} [∀ σ x, Decidable (X σ x)]

private theorem vertexNormPow_eq_mul_sum (hp : p ≠ 0) (v : Ω → V → ℝ) :
    vertexNormPow p N u X v =
      ((N * u)⁻¹ * (Fintype.card Ω : ℝ)⁻¹) *
        ∑ z : Ω × V, |if X z.1 z.2 then v z.1 z.2 else 0| ^ p := by
  simp only [vertexNormPow, expect_eq_sum_div_card, card_univ, Fintype.sum_prod_type,
    sum_filter, div_eq_mul_inv]
  simp_rw [apply_ite (fun t : ℝ => |t| ^ p), abs_zero, zero_pow hp]
  ring

/-- Minkowski's inequality in the existing normalized vertex norm. The two arrays may use
the same environment and retained source set. -/
theorem vertexNormPow_add_rpow_le (hp : p ≠ 0) (hNu : 0 ≤ N * u)
    (f g : Ω → V → ℝ) :
    vertexNormPow p N u X (fun σ x => f σ x + g σ x) ^ (p⁻¹ : ℝ) ≤
      vertexNormPow p N u X f ^ (p⁻¹ : ℝ) +
        vertexNormPow p N u X g ^ (p⁻¹ : ℝ) := by
  let c : ℝ := (N * u)⁻¹ * (Fintype.card Ω : ℝ)⁻¹
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr hNu) (by positivity)
  let F : Ω × V → ℝ := fun z => if X z.1 z.2 then f z.1 z.2 else 0
  let G : Ω × V → ℝ := fun z => if X z.1 z.2 then g z.1 z.2 else 0
  have hmask (z : Ω × V) :
      (if X z.1 z.2 then f z.1 z.2 + g z.1 z.2 else 0) = F z + G z := by
    simp only [F, G]
    split_ifs <;> simp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have h := Real.Lp_add_le (univ : Finset (Ω × V)) F G hp'
  simp only [Real.rpow_natCast, one_div] at h
  rw [vertexNormPow_eq_mul_sum hp, vertexNormPow_eq_mul_sum hp,
    vertexNormPow_eq_mul_sum hp]
  simp_rw [hmask]
  change (c * ∑ z, |F z + G z| ^ p) ^ (p⁻¹ : ℝ) ≤
    (c * ∑ z, |F z| ^ p) ^ (p⁻¹ : ℝ) + (c * ∑ z, |G z| ^ p) ^ (p⁻¹ : ℝ)
  rw [Real.mul_rpow hc (by positivity), Real.mul_rpow hc (by positivity),
    Real.mul_rpow hc (by positivity), ← mul_add]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc _)

/-- Finite Minkowski inequality. No independence among the arrays is required. -/
theorem vertexNormPow_sum_rpow_le (hp : p ≠ 0) (hNu : 0 ≤ N * u)
    (s : Finset I) (f : I → Ω → V → ℝ) :
    vertexNormPow p N u X (fun σ x => ∑ i ∈ s, f i σ x) ^ (p⁻¹ : ℝ) ≤
      ∑ i ∈ s, vertexNormPow p N u X (f i) ^ (p⁻¹ : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vertexNormPow, hp]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (vertexNormPow_add_rpow_le hp hNu (f i) (fun σ x => ∑ j ∈ s, f j σ x)).trans
      (add_le_add le_rfl ih)

/-- A constant scalar factors out of the normalized moment with its absolute `p`-th power. -/
theorem vertexNormPow_const_mul (w : ℝ) (f : Ω → V → ℝ) :
    vertexNormPow p N u X (fun σ x => w * f σ x) = |w| ^ p * vertexNormPow p N u X f := by
  simp only [vertexNormPow, abs_mul, mul_pow, ← mul_sum, ← mul_expect]
  ring

/-- Individual moment budgets control a weighted finite sum by the `p`-th power of the
weighted sum of budgets, without a factor depending on the number of terms. -/
theorem vertexNormPow_sum_le_pow_sum (hp : p ≠ 0) (hNu : 0 ≤ N * u)
    (s : Finset I) (f : I → Ω → V → ℝ) (w ε : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hε : ∀ i ∈ s, 0 ≤ ε i)
    (hf : ∀ i ∈ s, vertexNormPow p N u X (f i) ≤ ε i ^ p) :
    vertexNormPow p N u X (fun σ x => ∑ i ∈ s, w i * f i σ x) ≤
      (∑ i ∈ s, w i * ε i) ^ p := by
  have h := pow_le_pow_left₀ (by positivity)
    ((vertexNormPow_sum_rpow_le (X := X) (N := N) (u := u) hp hNu s
      fun i σ x => w i * f i σ x).trans (sum_le_sum (g := fun i => w i * ε i) fun i hi => ?_)) p
  · rwa [Real.rpow_inv_natCast_pow (by positivity) hp] at h
  · rw [vertexNormPow_const_mul, abs_of_nonneg (hw i hi),
      Real.mul_rpow (pow_nonneg (hw i hi) _) (by positivity),
      Real.pow_rpow_inv_natCast (hw i hi) hp]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) (hf i hi)
      (by positivity)).trans_eq (Real.pow_rpow_inv_natCast (hε i hi) hp)) (hw i hi)

/-- Moment budgets of two arrays add up. -/
theorem vertexNormPow_add_le_pow_add (hp : p ≠ 0)
    (hNu : 0 ≤ N * u) (f g : Ω → V → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : vertexNormPow p N u X f ≤ a ^ p) (hg : vertexNormPow p N u X g ≤ b ^ p) :
    vertexNormPow p N u X (fun σ x => f σ x + g σ x) ≤ (a + b) ^ p := by
  have h := vertexNormPow_add_rpow_le (X := X) hp hNu f g
  have hf' := (Real.rpow_le_rpow (by positivity) hf (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast ha hp)
  have hg' := (Real.rpow_le_rpow (by positivity) hg (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast hb hp)
  have hpow := pow_le_pow_left₀ (by positivity) (h.trans (add_le_add hf' hg')) p
  rwa [Real.rpow_inv_natCast_pow (by positivity) hp] at hpow

/-- Moment budgets of two arrays bound their difference. -/
theorem vertexNormPow_sub_le_pow_add (hp : p ≠ 0) (hNu : 0 ≤ N * u) (f g : Ω → V → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : vertexNormPow p N u X f ≤ a ^ p)
    (hg : vertexNormPow p N u X g ≤ b ^ p) :
    vertexNormPow p N u X (fun σ x => f σ x - g σ x) ≤ (a + b) ^ p := by
  simp only [sub_eq_add_neg]
  refine vertexNormPow_add_le_pow_add hp hNu f (fun σ x => -g σ x) ha hb hf ?_
  simpa only [vertexNormPow, abs_neg] using hg

/-! ### The row norm -/

variable {Y : Ω → V → Prop} [∀ σ y, Decidable (Y σ y)]

/-- The row norm is the vertex norm over pairs of vertices. -/
theorem rowNormPow_eq_vertexNormPow (Z : Ω → V → V → ℝ) :
    rowNormPow p N u X Y Z =
      vertexNormPow p N u (fun σ (q : V × V) => X σ q.1 ∧ Y σ q.2) fun σ q => Z σ q.1 q.2 := by
  simp only [rowNormPow, vertexNormPow, ← sum_product']
  congr 2
  funext σ
  exact sum_congr (Finset.ext fun q => by simp) fun _ _ => rfl

/-- Bounds for the norms of the terms give a bound for the norm of a weighted sum, with no factor
for the number of terms. -/
theorem rowNormPow_sum_le_pow_sum (hp : p ≠ 0) (hNu : 0 ≤ N * u) (S : Finset I)
    (Z : I → Ω → V → V → ℝ) (w ε : I → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hε : ∀ i ∈ S, 0 ≤ ε i)
    (hZ : ∀ i ∈ S, rowNormPow p N u X Y (Z i) ≤ ε i ^ p) :
    rowNormPow p N u X Y (fun σ x y => ∑ i ∈ S, w i * Z i σ x y) ≤
      (∑ i ∈ S, w i * ε i) ^ p := by
  have h := vertexNormPow_sum_le_pow_sum (X := fun σ (q : V × V) => X σ q.1 ∧ Y σ q.2) hp hNu S
    (fun i σ q => Z i σ q.1 q.2) w ε hw hε fun i hi => by
      rw [← rowNormPow_eq_vertexNormPow]
      exact hZ i hi
  rwa [← rowNormPow_eq_vertexNormPow (fun σ x y => ∑ i ∈ S, w i * Z i σ x y)] at h

/-- Moment budgets of two tables bound their difference. -/
theorem rowNormPow_sub_le_pow_add (hp : p ≠ 0) (hNu : 0 ≤ N * u) (Z Z' : Ω → V → V → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hZ : rowNormPow p N u X Y Z ≤ a ^ p)
    (hZ' : rowNormPow p N u X Y Z' ≤ b ^ p) :
    rowNormPow p N u X Y (fun σ x y => Z σ x y - Z' σ x y) ≤ (a + b) ^ p := by
  rw [rowNormPow_eq_vertexNormPow] at hZ hZ' ⊢
  exact vertexNormPow_sub_le_pow_add hp hNu _ _ ha hb hZ hZ'

end Cslib
