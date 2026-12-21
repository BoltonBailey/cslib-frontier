/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Calculus.LipschitzSmoothing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CCK13 Smooth-Max, Dimension-Free Third-Derivative Tensor, and `C³` Step Smoothing

Formalizes the Chernozhukov–Chetverikov–Kato smooth-max function
`smax β u = β⁻¹ * log (∑ j, exp (β * u j))` ([ChernozhukovChetverikovKato2013, Lemma A.2]), its
exact third partial derivative tensor `d3Smax` (`hasDerivAt_smax_line_d3Smax`) with dimension-free
`ℓ¹` bound `∑ j, ∑ k, ∑ l, |d3Smax β u j k l| ≤ 6 * β ^ 2` (`sum_abs_d3Smax_le`), and its
composition with a `C³` 3-fold moving-average step smoothing `smoothStep3`
(`abs_stepSmoothing_smax_add_sub_taylor_le`).

## References

* [V. Chernozhukov, D. Chetverikov, K. Kato, *Gaussian Approximations and Multiplier Bootstrap for
  Maxima of Sums of High-Dimensional Random Vectors*][ChernozhukovChetverikovKato2013]
-/

public section

open Cslib.ForMathlib (abs_sub_sum_iteratedDeriv_le)

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Real
open scoped BigOperators

section SmoothMax

/-- The CCK13 smooth-max `smax β u = β⁻¹ * log (∑ j, exp (β * u j))` on `Fin m → ℝ`. -/
@[expose] noncomputable def smax {m : ℕ} (β : ℝ) (u : Fin m → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ j : Fin m, Real.exp (β * u j))

/-- The softmax probability distribution `p_j = exp (β * u j) / ∑ k, exp (β * u k)`. -/
@[expose] noncomputable def softmax {m : ℕ} (β : ℝ) (u : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.exp (β * u j) / ∑ k : Fin m, Real.exp (β * u k)

/-- Exact third partial derivative tensor `∂_j ∂_k ∂_l smax β u`
([ChernozhukovChetverikovKato2013, Lemma A.2]). -/
@[expose] noncomputable def d3Smax {m : ℕ} (β : ℝ) (u : Fin m → ℝ) (j k l : Fin m) : ℝ :=
  let p := softmax β u
  let δ (a b : Fin m) : ℝ := if a = b then 1 else 0
  β ^ 2 * (p j * δ j k * δ j l - p j * p l * δ j k - p j * p k * δ j l -
    p j * p k * δ k l + 2 * p j * p k * p l)

private theorem sum_exp_pos {m : ℕ} (hm : 0 < m) (β : ℝ) (u : Fin m → ℝ) :
    0 < ∑ j : Fin m, Real.exp (β * u j) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, mem_univ _⟩

/-- Continuity of `smax β` on `Fin m → ℝ` for `m > 0`. -/
theorem continuous_smax {m : ℕ} (hm : 0 < m) (β : ℝ) :
    Continuous (smax β : (Fin m → ℝ) → ℝ) :=
  continuous_const.mul (Continuous.log (by fun_prop) fun x => (sum_exp_pos hm β x).ne')

theorem softmax_pos {m : ℕ} (hm : 0 < m) (β : ℝ) (u : Fin m → ℝ) (j : Fin m) :
    0 < softmax β u j :=
  div_pos (Real.exp_pos _) (sum_exp_pos hm β u)

theorem softmax_nonneg {m : ℕ} (β : ℝ) (u : Fin m → ℝ) (j : Fin m) :
    0 ≤ softmax β u j :=
  div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem sum_softmax {m : ℕ} (hm : 0 < m) (β : ℝ) (u : Fin m → ℝ) :
    ∑ j : Fin m, softmax β u j = 1 := by
  simp only [softmax, ← sum_div, div_self (sum_exp_pos hm β u).ne']

/-- Lower sandwich of `smax`: every coordinate `u j` is at most `smax β u` when `β > 0`. -/
theorem le_smax {m : ℕ} {β : ℝ} (hβ : 0 < β) (u : Fin m → ℝ) (j : Fin m) :
    u j ≤ smax β u := by
  rw [smax, ← div_eq_inv_mul, le_div_iff₀ hβ, mul_comm, ← Real.log_exp (β * u j)]
  exact Real.log_le_log (Real.exp_pos _)
    (single_le_sum (f := fun k : Fin m => Real.exp (β * u k))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ j))

/-- Upper sandwich of `smax`: `smax β u ≤ sup' u + log m / β` when `m > 0` and `β > 0`. -/
theorem smax_le_sup'_add {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (u : Fin m → ℝ) :
    smax β u ≤ univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ u + Real.log m / β := by
  set M := univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ u
  have hsum : ∑ j : Fin m, Real.exp (β * u j) ≤ (m : ℝ) * Real.exp (β * M) :=
    (sum_le_sum (g := fun _ => Real.exp (β * M)) fun j _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_sup' u (mem_univ j)) hβ.le)).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hlog := Real.log_le_log (sum_exp_pos hm β u) hsum
  rw [Real.log_mul (Nat.cast_pos.mpr hm).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [smax, ← div_eq_inv_mul, div_le_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
  linarith

private theorem sum_d3_comb {m : ℕ} (p v : Fin m → ℝ) (s : ℝ) :
    let δ (a b : Fin m) : ℝ := if a = b then 1 else 0
    let μ₁ := ∑ k : Fin m, p k * v k
    let μ₂ := ∑ k : Fin m, p k * v k ^ 2
    let μ₃ := ∑ k : Fin m, p k * v k ^ 3
    ∑ j, ∑ k, ∑ l, (p j * δ j k * δ j l + s * (p j * p l * δ j k +
        p j * p k * δ j l + p j * p k * δ k l) + 2 * p j * p k * p l) * v j * v k * v l =
      μ₃ + 3 * s * μ₂ * μ₁ + 2 * μ₁ ^ 3 := by
  intro δ μ₁ μ₂ μ₃
  have h1 : ∑ j, ∑ k, ∑ l, p j * δ j k * δ j l * v j * v k * v l = μ₃ :=
    sum_congr rfl fun j _ => by
      rw [sum_eq_single_of_mem j (mem_univ j) fun k _ hkj => by simp [δ, hkj.symm],
        sum_eq_single_of_mem j (mem_univ j) fun l _ hlj => by simp [δ, hlj.symm]]
      simp only [δ, ↓reduceIte]
      ring
  have h3 : ∑ j, ∑ k, ∑ l, p j * p k * δ j l * v j * v k * v l = μ₂ * μ₁ := by
    rw [show μ₂ * μ₁ = ∑ j, ∑ k, p j * v j ^ 2 * (p k * v k) by
      simp only [μ₁, μ₂, sum_mul, mul_sum]; exact sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [sum_eq_single_of_mem j (mem_univ j) fun l _ hlj => by simp [δ, hlj.symm]]
    simp only [δ, ↓reduceIte]
    ring
  have hsum3 : (∑ j, ∑ k, ∑ l, p j * p l * δ j k * v j * v k * v l) +
      (∑ j, ∑ k, ∑ l, p j * p k * δ j l * v j * v k * v l) +
      (∑ j, ∑ k, ∑ l, p j * p k * δ k l * v j * v k * v l) = 3 * (μ₂ * μ₁) := by
    rw [(sum_congr rfl fun _ _ => sum_comm.trans <| sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring).trans h3, h3,
      (sum_comm.trans <| sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring).trans h3]
    ring
  have h5 : ∑ j, ∑ k, ∑ l, 2 * p j * p k * p l * v j * v k * v l = 2 * μ₁ ^ 3 := by
    rw [show 2 * μ₁ ^ 3 = 2 * (μ₁ * (μ₁ * μ₁)) by ring]
    simp only [μ₁, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [show μ₃ + 3 * s * μ₂ * μ₁ + 2 * μ₁ ^ 3 = μ₃ + s * (3 * (μ₂ * μ₁)) + 2 * μ₁ ^ 3 by ring,
    ← h1, ← hsum3, ← h5]
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem weighted_central_cube_eq {m : ℕ} (p v : Fin m → ℝ) (hp : ∑ j : Fin m, p j = 1) :
    ∑ j : Fin m, p j * (v j - ∑ k : Fin m, p k * v k) ^ 3 =
      (∑ j : Fin m, p j * v j ^ 3) - 3 * (∑ j : Fin m, p j * v j ^ 2) * (∑ k : Fin m, p k * v k) +
        2 * (∑ k : Fin m, p k * v k) ^ 3 := by
  set μ₁ := ∑ k : Fin m, p k * v k
  have h (j : Fin m) : p j * (v j - μ₁) ^ 3 =
      p j * v j ^ 3 - 3 * μ₁ * (p j * v j ^ 2) + 3 * μ₁ ^ 2 * (p j * v j) - μ₁ ^ 3 * p j := by
    ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hp]
  dsimp only [μ₁]
  ring

/-- **Dimension-free CCK13 `ℓ¹` bound on the third-derivative tensor of smooth-max**
([ChernozhukovChetverikovKato2013, Lemma A.2]): for every `m > 0`, `β : ℝ`, and `u : Fin m → ℝ`,
`∑ j, ∑ k, ∑ l, |d3Smax β u j k l| ≤ 6 * β ^ 2`, completely independent of the dimension `m`. -/
theorem sum_abs_d3Smax_le {m : ℕ} (hm : 0 < m) (β : ℝ) (u : Fin m → ℝ) :
    ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, |d3Smax β u j k l| ≤ 6 * β ^ 2 := by
  set p := softmax β u
  have hp_nn : ∀ j, 0 ≤ p j := softmax_nonneg β u
  have hp_sum : ∑ j : Fin m, p j = 1 := sum_softmax hm β u
  let δ (a b : Fin m) : ℝ := if a = b then 1 else 0
  have hδ_nn (a b : Fin m) : 0 ≤ δ a b := by dsimp only [δ]; split_ifs <;> norm_num
  have hsum := sum_d3_comb p (fun _ => 1) 1
  simp only [mul_one, one_mul, one_pow, hp_sum] at hsum
  rw [show 6 * β ^ 2 = β ^ 2 * (1 + 3 + 2) by ring, ← hsum]
  simp only [mul_sum]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  rw [d3Smax, abs_mul, abs_of_nonneg (sq_nonneg β)]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (sq_nonneg β)
  · linarith [mul_nonneg (mul_nonneg (hp_nn j) (hδ_nn j k)) (hδ_nn j l),
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hp_nn j)) (hp_nn k)) (hp_nn l)]
  · linarith [mul_nonneg (mul_nonneg (hp_nn j) (hp_nn l)) (hδ_nn j k),
      mul_nonneg (mul_nonneg (hp_nn j) (hp_nn k)) (hδ_nn j l),
      mul_nonneg (mul_nonneg (hp_nn j) (hp_nn k)) (hδ_nn k l)]

/-- Contraction identity: contracting `d3Smax β u` with `(v, v, v)` equals the third central
softmax moment `β ^ 2 * ∑ j, p j * (v j - ∑ k, p k * v k) ^ 3`. -/
theorem sum_d3Smax_mul_eq {m : ℕ} (hm : 0 < m) (β : ℝ) (u v : Fin m → ℝ) :
    ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, d3Smax β u j k l * v j * v k * v l =
      β ^ 2 * ∑ j : Fin m, softmax β u j * (v j - ∑ k : Fin m, softmax β u k * v k) ^ 3 := by
  set p := softmax β u
  rw [weighted_central_cube_eq p v (sum_softmax hm β u),
    show (∑ j, p j * v j ^ 3) - 3 * (∑ j, p j * v j ^ 2) * (∑ k, p k * v k) +
        2 * (∑ k, p k * v k) ^ 3 =
      (∑ k, p k * v k ^ 3) + 3 * (-1) * (∑ k, p k * v k ^ 2) * (∑ k, p k * v k) +
        2 * (∑ k, p k * v k) ^ 3 by ring,
    ← sum_d3_comb p v (-1)]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    unfold d3Smax
    ring

/-- Variance identity for a probability weight `p`: `∑ p_j (v_j - μ₁)² = (∑ p_j v_j²) - μ₁²`. -/
private theorem weighted_var_eq {m : ℕ} (p v : Fin m → ℝ) (hp : ∑ j : Fin m, p j = 1) :
    ∑ j : Fin m, p j * (v j - ∑ k : Fin m, p k * v k) ^ 2 =
      (∑ j : Fin m, p j * v j ^ 2) - (∑ k : Fin m, p k * v k) ^ 2 := by
  set μ₁ := ∑ k : Fin m, p k * v k
  have hrew (j : Fin m) : p j * (v j - μ₁) ^ 2 =
      p j * v j ^ 2 - 2 * μ₁ * (p j * v j) + μ₁ ^ 2 * p j := by ring
  simp only [hrew, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp]
  dsimp only [μ₁]
  ring

/-- First directional derivatives of `smax β (u + t • v)` and `softmax β (u + t • v) j`. -/
private theorem hasDerivAt_smax_and_softmax_line {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (u v : Fin m → ℝ) :
    let g (t : ℝ) : ℝ := smax β (fun j => u j + t * v j)
    let p (t : ℝ) (j : Fin m) : ℝ := softmax β (fun k => u k + t * v k) j
    let g₁ (t : ℝ) : ℝ := ∑ j : Fin m, p t j * v j
    (∀ t, HasDerivAt g (g₁ t) t) ∧
    (∀ j t, HasDerivAt (fun s => p s j) (β * p t j * (v j - g₁ t)) t) := by
  intro g p g₁
  have hS_ne (t : ℝ) : (∑ j : Fin m, Real.exp (β * (u j + t * v j))) ≠ 0 := (sum_exp_pos hm β _).ne'
  have hexp_d (j : Fin m) (t : ℝ) :
      HasDerivAt (fun s => Real.exp (β * (u j + s * v j)))
        (Real.exp (β * (u j + t * v j)) * (β * v j)) t :=
    ((((hasDerivAt_id t).mul_const (v j)).const_add (u j)).congr_deriv (by ring)).const_mul β |>.exp
  have hS_d (t : ℝ) :
      HasDerivAt (fun s => ∑ j : Fin m, Real.exp (β * (u j + s * v j)))
        (β * ∑ j : Fin m, Real.exp (β * (u j + t * v j)) * v j) t :=
    (HasDerivAt.fun_sum fun j _ => hexp_d j t).congr_deriv <| by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  have hg₁_div (t : ℝ) : g₁ t =
      (∑ k : Fin m, Real.exp (β * (u k + t * v k)) * v k) /
        ∑ k : Fin m, Real.exp (β * (u k + t * v k)) := by
    simp only [g₁, p, softmax, div_mul_eq_mul_div, ← sum_div]
  refine ⟨fun t => (((hS_d t).log (hS_ne t)).const_mul β⁻¹).congr_deriv ?_,
    fun j t => ((hexp_d j t).div (hS_d t) (hS_ne t)).congr_deriv ?_⟩
  · rw [hg₁_div t]
    field_simp [hβ.ne', hS_ne t]
  · dsimp only [p, softmax]
    rw [hg₁_div t]
    field_simp [hS_ne t]

/-- 1D directional derivatives of `g(t) = smax β (u + t • v)` up to order 3, together with
`ContDiff ℝ 3 g` and uniform bounds in terms of `M = sup_j |v j|`. -/
private theorem hasDerivAt_smax_line {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (u v : Fin m → ℝ) :
    let g (t : ℝ) : ℝ := smax β (fun j => u j + t * v j)
    let p (t : ℝ) (j : Fin m) : ℝ := softmax β (fun k => u k + t * v k) j
    let g₁ (t : ℝ) : ℝ := ∑ j : Fin m, p t j * v j
    let g₂ (t : ℝ) : ℝ := β * ∑ j : Fin m, p t j * (v j - g₁ t) ^ 2
    let g₃ (t : ℝ) : ℝ := β ^ 2 * ∑ j : Fin m, p t j * (v j - g₁ t) ^ 3
    (∀ t, HasDerivAt g (g₁ t) t) ∧
    (∀ t, HasDerivAt g₁ (g₂ t) t) ∧
    (∀ t, HasDerivAt g₂ (g₃ t) t) ∧
    ContDiff ℝ 3 g := by
  intro g p g₁ g₂ g₃
  obtain ⟨hg₁, hp_d⟩ := hasDerivAt_smax_and_softmax_line hm hβ u v
  have hg₂ (t : ℝ) : HasDerivAt g₁ (g₂ t) t := by
    refine (HasDerivAt.fun_sum fun j _ => (hp_d j t).mul_const (v j)).congr_deriv ?_
    have hrew (j : Fin m) : β * p t j * (v j - g₁ t) * v j =
        β * (p t j * v j ^ 2 - g₁ t * (p t j * v j)) := by ring
    change ∑ j : Fin m, β * p t j * (v j - g₁ t) * v j = β * _
    rw [weighted_var_eq (p t) v (sum_softmax hm β _)]
    simp only [hrew, ← mul_sum, sum_sub_distrib, g₁, sq]
  have hg₃ (t : ℝ) : HasDerivAt g₂ (g₃ t) t := by
    have hterm (j : Fin m) : HasDerivAt (fun s => p s j * (v j - g₁ s) ^ 2)
        (β * (p t j * (v j - g₁ t) ^ 3) - 2 * g₂ t * (p t j * (v j - g₁ t))) t :=
      ((hp_d j t).mul (((hg₂ t).const_sub (v j)).fun_pow 2)).congr_deriv (by ring)
    refine ((HasDerivAt.fun_sum fun j _ => hterm j).const_mul β).congr_deriv ?_
    have hp_sum : ∑ j : Fin m, p t j = 1 := sum_softmax hm β _
    have hzero : ∑ j : Fin m, p t j * (v j - g₁ t) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp_sum, one_mul, g₁, sub_self]
    simp only [sum_sub_distrib, ← mul_sum, hzero, mul_zero, sub_zero, g₃]
    ring
  exact ⟨hg₁, hg₂, hg₃,
    contDiff_const.mul
      ((ContDiff.sum fun _ _ => by fun_prop).log fun t => (sum_exp_pos hm β _).ne')⟩

/-- Directional derivatives of `g(t) = smax β (u + t • v)` up to order 3, linking the third
directional derivative directly to the contracted tensor `d3Smax`
([ChernozhukovChetverikovKato2013, Lemma A.2]). -/
theorem hasDerivAt_smax_line_d3Smax {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (u v : Fin m → ℝ) :
    let g (t : ℝ) : ℝ := smax β (fun j => u j + t * v j)
    let p (t : ℝ) (j : Fin m) : ℝ := softmax β (fun k => u k + t * v k) j
    let g₁ (t : ℝ) : ℝ := ∑ j : Fin m, p t j * v j
    let g₂ (t : ℝ) : ℝ := β * ∑ j : Fin m, p t j * (v j - g₁ t) ^ 2
    let g₃ (t : ℝ) : ℝ :=
      ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        d3Smax β (fun r => u r + t * v r) j k l * v j * v k * v l
    (∀ t, HasDerivAt g (g₁ t) t) ∧
    (∀ t, HasDerivAt g₁ (g₂ t) t) ∧
    (∀ t, HasDerivAt g₂ (g₃ t) t) ∧
    ContDiff ℝ 3 g := by
  obtain ⟨h1, h2, h3, hc3⟩ := hasDerivAt_smax_line hm hβ u v
  exact ⟨h1, h2, fun t => (h3 t).congr_deriv (sum_d3Smax_mul_eq hm β _ v).symm, hc3⟩

/-- Local `C³` 3-fold moving-average step smoothing built from `Real.movingAverage`, giving
explicit `k = 1, 2, 3` derivative bounds directly via
`LipschitzWith.abs_iteratedDeriv_iterate_movingAverage_le`. -/
@[expose] noncomputable def smoothStep3 (u₀ h : ℝ) : ℝ → ℝ :=
  (Real.movingAverage h)^[3] fun s => max 0 (min 1 ((u₀ + 4 * h - s) / h))

private theorem lipschitzWith_ramp3 (u₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    LipschitzWith h⁻¹.toNNReal fun s => max 0 (min 1 ((u₀ + 4 * h - s) / h)) :=
  ((LipschitzWith.of_dist_le_mul fun s s' => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 hh).le, div_sub_div_same,
      abs_div, abs_of_pos hh, div_eq_inv_mul,
      show u₀ + 4 * h - s - (u₀ + 4 * h - s') = -(s - s') by ring,
      abs_neg]).const_min 1).const_max 0

/-- `smoothStep3 u₀ h` takes values in `[0, 1]`. -/
theorem smoothStep3_mem_Icc (u₀ : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    smoothStep3 u₀ h s ∈ Set.Icc (0 : ℝ) 1 :=
  Real.iterate_movingAverage_mem_Icc (lipschitzWith_ramp3 u₀ hh).continuous hh 3
    fun _ _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `smoothStep3 u₀ h s = 1` for `s ≤ u₀`. -/
theorem smoothStep3_eq_one_of_le (u₀ : ℝ) {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ≤ u₀) :
    smoothStep3 u₀ h s = 1 := by
  refine le_antisymm (smoothStep3_mem_Icc u₀ hh s).2
    (Real.iterate_movingAverage_mem_Icc (a := 1) (b := 1) (lipschitzWith_ramp3 u₀ hh).continuous
      hh 3 fun t ht => ?_).1
  have h1 : 1 ≤ (u₀ + 4 * h - t) / h := (le_div_iff₀ hh).2 (by norm_num at ht; linarith)
  simp [min_eq_left h1]

/-- `smoothStep3 u₀ h s = 0` for `u₀ + 4 * h ≤ s`. -/
theorem smoothStep3_eq_zero_of_le (u₀ : ℝ) {h : ℝ} (hh : 0 < h) {s : ℝ}
    (hs : u₀ + 4 * h ≤ s) : smoothStep3 u₀ h s = 0 := by
  refine le_antisymm (Real.iterate_movingAverage_mem_Icc (a := 0) (b := 0)
    (lipschitzWith_ramp3 u₀ hh).continuous hh 3 fun t ht => ?_).2 (smoothStep3_mem_Icc u₀ hh s).1
  have h0 : (u₀ + 4 * h - t) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hh.le
  simp [min_eq_right (h0.trans zero_le_one), h0]

/-- `smoothStep3 u₀ h` is `C³`. -/
theorem contDiff_smoothStep3 (u₀ h : ℝ) : ContDiff ℝ 3 (smoothStep3 u₀ h) :=
  Real.contDiff_iterate_movingAverage (by fun_prop) 3

/-- Explicit `k = 1, 2, 3` derivative bounds for `smoothStep3 u₀ h`. -/
private theorem abs_iteratedDeriv_smoothStep3_le (u₀ : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    |iteratedDeriv 1 (smoothStep3 u₀ h) s| ≤ 1 / h ∧
    |iteratedDeriv 2 (smoothStep3 u₀ h) s| ≤ 2 / h ^ 2 ∧
    |iteratedDeriv 3 (smoothStep3 u₀ h) s| ≤ 4 / h ^ 3 := by
  have hk (k : ℕ) (hlt : k < 3) :=
    (lipschitzWith_ramp3 u₀ hh).abs_iteratedDeriv_iterate_movingAverage_le hh hlt s
  simp only [Real.coe_toNNReal _ (inv_pos.2 hh).le] at hk
  exact ⟨(hk 0 (by decide)).trans_eq (by field_simp),
    (hk 1 (by decide)).trans_eq (by field_simp),
    (hk 2 (by decide)).trans_eq (by field_simp; ring)⟩

/-- Chain-rule identities for the first three iterated derivatives of `ψ ∘ g`. -/
private theorem iteratedDeriv_comp_three {ψ g g₁ g₂ g₃ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ)
    (hg₁ : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₂ : ∀ t, HasDerivAt g₁ (g₂ t) t)
    (hg₃ : ∀ t, HasDerivAt g₂ (g₃ t) t) :
    iteratedDeriv 1 (fun t => ψ (g t)) = (fun t => iteratedDeriv 1 ψ (g t) * g₁ t) ∧
    iteratedDeriv 2 (fun t => ψ (g t)) =
      (fun t => iteratedDeriv 2 ψ (g t) * g₁ t ^ 2 + iteratedDeriv 1 ψ (g t) * g₂ t) ∧
    iteratedDeriv 3 (fun t => ψ (g t)) =
      (fun t => iteratedDeriv 3 ψ (g t) * g₁ t ^ 3 +
        3 * iteratedDeriv 2 ψ (g t) * g₁ t * g₂ t +
        iteratedDeriv 1 ψ (g t) * g₃ t) := by
  have hcomp (k : ℕ) (hk : k < 3) (t : ℝ) :
      HasDerivAt (fun s => iteratedDeriv k ψ (g s)) (iteratedDeriv (k + 1) ψ (g t) * g₁ t) t :=
    (iteratedDeriv_succ (n := k) (f := ψ) ▸
      (hψ.differentiable_iteratedDeriv k (by exact_mod_cast hk) (g t)).hasDerivAt).comp t (hg₁ t)
  have hF1 : iteratedDeriv 1 (fun t => ψ (g t)) = fun t => iteratedDeriv 1 ψ (g t) * g₁ t := by
    rw [iteratedDeriv_one]
    exact funext fun t => (iteratedDeriv_zero (f := ψ) ▸ hcomp 0 (by decide) t).deriv
  have hF2 : iteratedDeriv 2 (fun t => ψ (g t)) =
      fun t => iteratedDeriv 2 ψ (g t) * g₁ t ^ 2 + iteratedDeriv 1 ψ (g t) * g₂ t := by
    rw [iteratedDeriv_succ, hF1]
    exact funext fun t => (((hcomp 1 (by decide) t).mul (hg₂ t)).congr_deriv (by ring)).deriv
  have hF3 : iteratedDeriv 3 (fun t => ψ (g t)) =
      fun t => iteratedDeriv 3 ψ (g t) * g₁ t ^ 3 +
        3 * iteratedDeriv 2 ψ (g t) * g₁ t * g₂ t +
        iteratedDeriv 1 ψ (g t) * g₃ t := by
    rw [iteratedDeriv_succ, hF2]
    exact funext fun t => ((((hcomp 2 (by decide) t).mul ((hg₂ t).fun_pow 2)).add
      ((hcomp 1 (by decide) t).mul (hg₃ t))).congr_deriv (by ring)).deriv
  exact ⟨hF1, hF2, hF3⟩

/-- Uniform `ℓ^∞` bounds on the first three directional derivatives of `smax β (u + t • v)`. -/
private theorem abs_smax_line_derivs_le {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (u v : Fin m → ℝ) (t : ℝ) :
    let p := softmax β (fun k => u k + t * v k)
    let g₁ := ∑ j : Fin m, p j * v j
    let g₂ := β * ∑ j : Fin m, p j * (v j - g₁) ^ 2
    let g₃ := β ^ 2 * ∑ j : Fin m, p j * (v j - g₁) ^ 3
    let M := univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => |v j|
    |g₁| ≤ M ∧ |g₂| ≤ β * M ^ 2 ∧ |g₃| ≤ 6 * β ^ 2 * M ^ 3 := by
  intro p g₁ g₂ g₃ M
  have hp_nn (j : Fin m) : 0 ≤ p j := softmax_nonneg β _ j
  have hp_sum : ∑ j : Fin m, p j = 1 := sum_softmax hm β _
  have hv_le (j : Fin m) : |v j| ≤ M := le_sup' (fun k => |v k|) (mem_univ j)
  have hmom (r : ℕ) : |∑ j : Fin m, p j * v j ^ r| ≤ M ^ r :=
    (abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum (g := fun j => p j * M ^ r) fun j _ => by
        rw [abs_mul, abs_of_nonneg (hp_nn j), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv_le j) r)
          (hp_nn j)).trans_eq (by rw [← sum_mul, hp_sum, one_mul])
  have h1 : |g₁| ≤ M := by simpa only [g₁, pow_one] using hmom 1
  refine ⟨h1, ?_, ?_⟩
  · rw [abs_of_nonneg (mul_nonneg hβ.le (sum_nonneg fun j _ => mul_nonneg (hp_nn j) (sq_nonneg _))),
      weighted_var_eq p v hp_sum]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (sq_nonneg _)).trans ((le_abs_self _).trans (hmom 2))) hβ.le
  · rw [abs_mul, abs_of_nonneg (sq_nonneg β), weighted_central_cube_eq p v hp_sum,
      show 6 * β ^ 2 * M ^ 3 = β ^ 2 * (6 * M ^ 3) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    calc _ ≤ |∑ j, p j * v j ^ 3| + 3 * |∑ j, p j * v j ^ 2| * |g₁| + 2 * |g₁| ^ 3 :=
          ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq
            (by simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos (by norm_num : (0 : ℝ) < 2), g₁])
      _ ≤ M ^ 3 + 3 * M ^ 2 * M + 2 * M ^ 3 := by
          gcongr
          exacts [hmom 3, hmom 2]
      _ = 6 * M ^ 3 := by ring

/-- **CCK13 directional third-order Taylor remainder for `ψ ∘ smax β`**:
for `ψ = smoothStep3 u₀ h` (`h > 0`), `β > 0`, `m > 0`, and any `u, v : Fin m → ℝ` with
`M = univ.sup' _ (fun j => |v j|)`, the composition `F(t) = ψ (smax β (u + t • v))` satisfies
`|ψ (smax β (u + v)) - (ψ (smax β u) + L₁ u v + Q₂ u v)| ≤
  (4 / h ^ 3 + 6 * β / h ^ 2 + 6 * β ^ 2 / h) / 6 * M ^ 3`,
where `L₁ u v` is linear in `v` and `Q₂ u v` is quadratic in `v`! -/
theorem abs_stepSmoothing_smax_add_sub_taylor_le {m : ℕ} (hm : 0 < m)
    (u₀ : ℝ) {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) (u v : Fin m → ℝ) :
    let ψ := smoothStep3 u₀ h
    let p := softmax β u
    let μ₁ := ∑ j : Fin m, p j * v j
    let L₁ := iteratedDeriv 1 ψ (smax β u) * μ₁
    let Q₂ := (iteratedDeriv 2 ψ (smax β u) * μ₁ ^ 2 +
      iteratedDeriv 1 ψ (smax β u) * β * (∑ j : Fin m, p j * v j ^ 2 - μ₁ ^ 2)) / 2
    let M := univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => |v j|
    |ψ (smax β (fun j => u j + v j)) - (ψ (smax β u) + L₁ + Q₂)| ≤
      (4 / h ^ 3 + 6 * β / h ^ 2 + 6 * β ^ 2 / h) / 6 * M ^ 3 := by
  intro ψ p μ₁ L₁ Q₂ M
  have hM_nn : 0 ≤ M := (abs_nonneg (v ⟨0, hm⟩)).trans (le_sup' (fun j => |v j|) (mem_univ _))
  obtain ⟨hg₁, hg₂, hg₃, hg_c3⟩ := hasDerivAt_smax_line hm hβ u v
  set g : ℝ → ℝ := fun t => smax β (fun j => u j + t * v j)
  set g₁ : ℝ → ℝ := fun t => ∑ j : Fin m, softmax β (fun k => u k + t * v k) j * v j
  set g₂ : ℝ → ℝ :=
    fun t => β * ∑ j : Fin m, softmax β (fun k => u k + t * v k) j * (v j - g₁ t) ^ 2
  set g₃ : ℝ → ℝ :=
    fun t => β ^ 2 * ∑ j : Fin m, softmax β (fun k => u k + t * v k) j * (v j - g₁ t) ^ 3
  have hψ_c3 : ContDiff ℝ 3 ψ := contDiff_smoothStep3 u₀ h
  have hF_c3 : ContDiff ℝ 3 (fun t => ψ (g t)) := hψ_c3.comp hg_c3
  obtain ⟨hF1_eq, hF2_eq, hF3_eq⟩ := iteratedDeriv_comp_three hψ_c3 hg₁ hg₂ hg₃
  have hF3_bd (t : ℝ) :
      |iteratedDeriv 3 (fun s => ψ (g s)) t| ≤
        (4 / h ^ 3 + 6 * β / h ^ 2 + 6 * β ^ 2 / h) * M ^ 3 := by
    rw [hF3_eq]
    dsimp only
    obtain ⟨hg1_bd, hg2_bd, hg3_bd⟩ := abs_smax_line_derivs_le hm hβ u v t
    obtain ⟨hψ1, hψ2, hψ3⟩ := abs_iteratedDeriv_smoothStep3_le u₀ hh (g t)
    calc _ ≤ |iteratedDeriv 3 ψ (g t)| * |g₁ t| ^ 3 +
            3 * |iteratedDeriv 2 ψ (g t)| * |g₁ t| * |g₂ t| +
            |iteratedDeriv 1 ψ (g t)| * |g₃ t| :=
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq
            (by simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
      _ ≤ (4 / h ^ 3) * M ^ 3 + 3 * (2 / h ^ 2) * M * (β * M ^ 2) +
            (1 / h) * (6 * β ^ 2 * M ^ 3) := by gcongr
      _ = (4 / h ^ 3 + 6 * β / h ^ 2 + 6 * β ^ 2 / h) * M ^ 3 := by ring
  have htay := abs_sub_sum_iteratedDeriv_le (n := 2) hF_c3 hF3_bd 0 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
    hF1_eq, hF2_eq, g, g₁, g₂, zero_mul, one_mul, add_zero, Nat.factorial,
    Nat.cast_one, one_pow, mul_one, div_one] at htay
  rw [weighted_var_eq p v (sum_softmax hm β u)] at htay
  convert htay using 1
  · dsimp only [p, μ₁, L₁, Q₂]
    congr 1
    ring
  · ring

end SmoothMax

end Cslib.Circuits.Boolean.WeightedThreshold
