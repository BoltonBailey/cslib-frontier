/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Tensor
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Computability.Communication.Conical.Rank
import CslibFrontier.Foundations.BooleanAnalysis.Subcube

/-!
# A Sherali–Adams gap gives a lower bound on nonnegative rank

In this original application of the weighted subcube expansion, the dual functional
need only be nonnegative on narrow subcubes. Truncating its Walsh moments preserves its
value on the objective and makes its absolute value at most one on every subcube.

## Main results

* `HasSplit.sherali_adams` bounds the number of terms of any nonnegative factorization
  of the lift, retaining the gap and the mean square of the objective.
-/

public section

namespace Cslib.Communication.Conical

open Finset Cslib.BitString
open scoped BigOperators

variable {n d : ℕ} {Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ}

-- On a small set of coordinates the functional acts as an actual probability law.
private theorem abs_moment_le (hΛ : Λ 1 = 1)
    (hpos : ∀ τ, width τ < d → 0 ≤ Λ (subcube τ))
    {S : Finset (Fin n)} (hS : #S < d) : |Λ (chi ℝ S)| ≤ 1 := by
  let t (b : S → Bool) (i : Fin n) : Option Bool :=
    if h : i ∈ S then some (b ⟨i, h⟩) else none
  let c (b : S → Bool) := subcube (t b)
  have hc (b : S → Bool) : 0 ≤ Λ (c b) := by
    apply hpos
    have ht : (univ.filter fun i => (t b i).isSome) = S := by
      ext i
      by_cases h : i ∈ S <;> simp [t, h]
    rwa [width, ht]
  have he (b : S → Bool) (x : Fin n → Bool) :
      c b x = if (fun i : S => x i) = b then 1 else 0 := by
    have h : (∀ i, t b i = none ∨ t b i = some (x i)) ↔ (fun i : S => x i) = b := by
      constructor
      · intro ht
        ext ⟨i, hi⟩
        simpa [t, hi, eq_comm] using ht i
      · intro hb
        subst b
        intro i
        by_cases hi : i ∈ S <;> simp [t, hi]
    simp only [c, subcube, h]
  let a (b : S → Bool) := chi ℝ S (fun i => (t b i).getD false)
  have hx : ∑ b, a b • c b = chi ℝ S := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq]
    unfold a
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
    exact prod_congr rfl fun i hi => by simp [t, hi]
  have h1 : ∑ b, c b = 1 := by
    ext x
    simp [he]
  rw [← hx, map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [map_smul, smul_eq_mul, abs_mul, a, abs_chi, one_mul, abs_of_nonneg (hc _)]
  rw [← map_sum, h1, hΛ]

/-- A partial assignment has Fourier support on subsets of its fixed bits. -/
theorem fourierCoeff_subcube (τ : Fin n → Option Bool) (S : Finset (Fin n)) :
    fourierCoeff (subcube τ) S =
      if S ⊆ univ.filter (fun i => (τ i).isSome) then
        chi ℝ S (fun i => (τ i).getD false) / 2 ^ width τ else 0 := by
  let K := univ.filter (fun i => (τ i).isSome)
  let b := fun i => (τ i).getD false
  have he : subcube τ = fun x => if ∀ i ∈ K, x i = b i then (1 : ℝ) else 0 := by
    ext x
    have h : (∀ i, τ i = none ∨ τ i = some (x i)) ↔ ∀ i ∈ K, x i = b i := by
      apply forall_congr'
      intro i
      cases hτ : τ i with
      | none => simp [K, hτ]
      | some a => simpa [K, b, hτ] using (eq_comm (a := a) (b := x i))
    simp only [subcube, h]
  rw [he, fourierCoeff_ite_forall_mem_eq]
  rfl

-- Drop all moments at or above the cutoff before applying the dual functional.
private noncomputable def truncated (d : ℕ) (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) :
    ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ S with S.card < d, Λ (chi ℝ S) • fourierCoeffₗ S

private theorem truncated_eq {f : (Fin n → Bool) → ℝ}
    (hf : ∀ S : Finset (Fin n), d ≤ #S → fourierCoeff f S = 0) :
    truncated d Λ f = Λ f := by
  have he : ∑ S, fourierCoeff f S • chi ℝ S = f := by
    ext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sum_fourierCoeff_mul_chi f x
  calc
    _ = ∑ S, fourierCoeff f S * Λ (chi ℝ S) := by
      simp only [truncated, LinearMap.sum_apply, LinearMap.smul_apply, fourierCoeffₗ_apply,
        smul_eq_mul]
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      split
      · exact mul_comm _ _
      · rename_i h
        rw [hf S (not_lt.mp h), zero_mul]
    _ = Λ (∑ S, fourierCoeff f S • chi ℝ S) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := congrArg Λ he

private theorem abs_truncated_subcube (hΛ : Λ 1 = 1)
    (hpos : ∀ τ, width τ < d → 0 ≤ Λ (subcube τ)) (τ : Fin n → Option Bool) :
    |truncated d Λ (subcube τ)| ≤ 1 := by
  simp only [truncated, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    fourierCoeffₗ_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ S, |fourierCoeff (subcube τ) S| := by
      rw [sum_filter]
      refine sum_le_sum fun S _ => ?_
      split
      · rename_i hS
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_moment_le hΛ hpos hS)
      · exact abs_nonneg _
    _ = 1 := by
      simp only [fourierCoeff_subcube, apply_ite abs, abs_zero, abs_div, abs_chi,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ width τ by positivity)]
      rw [← sum_filter, filter_subset_univ, sum_const, card_powerset, nsmul_eq_mul]
      simp [width]

private theorem gap_le_tail {f : (Fin n → Bool) → ℝ} (hf : totalDegree f < d)
    (hΛ : Λ 1 = 1) (hpos : ∀ τ, width τ < d → 0 ≤ Λ (subcube τ))
    {δ : ℝ} (hgap : Λ f ≤ -δ) {c : (Fin n → Option Bool) → ℝ} (hc : ∀ τ, 0 ≤ c τ)
    (heq : ∀ z, f z = ∑ τ, c τ * subcube τ z) :
    δ ≤ ∑ τ with d ≤ width τ, c τ := by
  have he : f = ∑ τ, c τ • subcube τ := by
    ext z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heq z
  have ht : truncated d Λ f = Λ f := by
    exact truncated_eq fun S hS =>
      fourierCoeff_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree f) (hf.trans_le hS)
  refine (le_neg.mp hgap).trans ?_
  rw [← ht, he, map_sum, ← sum_neg_distrib, sum_filter]
  refine sum_le_sum fun τ _ => ?_
  rw [map_smul, smul_eq_mul, ← mul_neg]
  split
  · exact mul_le_of_le_one_right (hc τ)
      ((neg_le_abs _).trans (abs_truncated_subcube hΛ hpos τ))
  · rename_i hτ
    have he' : truncated d Λ (subcube τ) = Λ (subcube τ) := by
      apply truncated_eq
      intro S hS
      rw [fourierCoeff_subcube, ite_eq_right]
      exact fun hs => hτ (hS.trans (card_le_card hs))
    rw [he']
    exact mul_nonpos_of_nonneg_of_nonpos (hc τ) (neg_nonpos.mpr (hpos τ (not_le.mp hτ)))

/-- A Sherali–Adams witness with gap `δ` forces every nonnegative factorization of the
lifted matrix to satisfy `L ^ (2*d) * δ ^ 2 ≤ r * 𝔼 z, f z ^ 2`, where `r` counts its terms.
The functional is defined on the full cube, but only its values on degree below `d` matter. -/
theorem HasSplit.sherali_adams {X Y : Type} {R : Type*} [Fintype X] [Fintype Y] [Fintype R]
    {G : X → Y → Bool} {L δ : ℝ} (h : HasSplit G L) (hL : 1 ≤ L)
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    {f : (Fin n → Bool) → ℝ} (hf : totalDegree f < d)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) (hΛ : Λ 1 = 1)
    (hpos : ∀ τ, width τ < d → 0 ≤ Λ (subcube τ))
    (hδ : 0 ≤ δ) (hgap : Λ f ≤ -δ)
    {u : R → (Fin n → X) → ℝ} {v : R → (Fin n → Y) → ℝ}
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hfac : ∀ x y, f (fun i => G (x i) (y i)) = ∑ j, u j x * v j y) :
    L ^ (2 * d) * δ ^ 2 ≤ (Fintype.card R : ℝ) * (𝔼 z, f z ^ 2) := by
  have hL₀ := zero_le_one.trans hL
  obtain ⟨c, hc, heq, hcost⟩ := h.lift_expansion hL₀ hbal hu hv hfac
  have htail := gap_le_tail hf hΛ hpos hgap hc heq
  have hb := (mul_le_mul_of_nonneg_left htail (pow_nonneg hL₀ d)).trans
    ((sum_ge_width_le hL hc d).trans hcost)
  have hs := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hL₀ d) hδ) hb 2
  rw [mul_pow, ← pow_mul, Nat.mul_comm d, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)] at hs
  exact hs

end Cslib.Communication.Conical
