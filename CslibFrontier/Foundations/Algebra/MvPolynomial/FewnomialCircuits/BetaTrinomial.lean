/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.RolleBounds
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp `≤ 5` Zero Bound for Real-Exponent Beta Trinomials on `(0, 1)`

This module proves that every identically-nonzero 3-term Beta trinomial
`∑ i : Fin 3, c i * w ^ (a i) * (1 - w) ^ (b i)` with arbitrary real exponents `a i, b i ∈ ℝ`
has at most `5` zeros in `(0, 1)`.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.betaTrinomialZeros`: zero set on `(0, 1)` of a 3-term
  real-exponent Beta trinomial.

## Main results

* `Cslib.ForMathlib.MvPolynomial.ncard_zeros_betaTrinomial_le`: sharp `≤ 5` zero bound for
  identically-nonzero real-exponent Beta trinomials on `(0, 1)`.

## Implementation notes

Order-convexity of intervals is expressed via Mathlib's `Set.OrdConnected` rather than a custom
interval predicate, and cardinality hypotheses are kept unbundled as `(htf : t.Finite)` and
`(htc : t.ncard ≤ k)`.

After permuting the three terms so `a 0 + b 0 ≤ a 1 + b 1 ≤ a 2 + b 2` and normalizing by the
middle term, the derivative reduces via a logarithmic master function `ψ` whose derivative vanishes
at the roots of an explicit cubic polynomial `Q`. When the domain `U` of `ψ` splits into two
disjoint subintervals `(0, min r₁ r₂)` and `(max r₁ r₂, 1)`, `cubic_two_intervals_bound` uses sign
analysis of `Q` and `Q''` on the two intervals to bound the combined zeros of `ψ` by `1 + 3 = 4`,
yielding at most `5` zeros for the Beta trinomial by Rolle's theorem.

## References

* T.-Y. Li, J. M. Rojas, and X. Wang, *Discrete Comput. Geom.* 30 (2003), 379-414
  (arXiv:math/0212178, Theorem 1 p. 2, Lemma 2 p. 11, pp. 13-16).
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open Finset
open scoped BigOperators

/-- Zero set on `(0, 1)` of a 3-term real-exponent Beta trinomial
`∑ i : Fin 3, c i * w ^ (a i) * (1 - w) ^ (b i)`. -/
noncomputable abbrev betaTrinomialZeros (c a b : Fin 3 → ℝ) : Set ℝ :=
  {w : ℝ | 0 < w ∧ w < 1 ∧ ∑ i : Fin 3, c i * w ^ (a i) * (1 - w) ^ (b i) = 0}

/-! ### Affine and polynomial root bounds -/

section RootHelpers

private lemma finite_ncard_affine_zeros_le {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    {x : ℝ | α - β * x = 0}.Finite ∧ {x : ℝ | α - β * x = 0}.ncard ≤ 1 := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have hα : α ≠ 0 := h.resolve_right (not_not.mpr rfl)
    have hemp : {x : ℝ | α - 0 * x = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, zero_mul, sub_zero]
      exact hα
    rw [hemp]
    exact ⟨Set.finite_empty, by simp⟩
  · refine finite_ncard_subset_le (t := {α / β}) ?_ (Set.finite_singleton _) (by simp)
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    rw [Set.mem_singleton_iff]
    exact eq_div_of_mul_eq hβ (by linarith)

private lemma finite_ncard_poly_roots_le (P : Polynomial ℝ) (hP : P ≠ 0) :
    {w : ℝ | P.eval w = 0}.Finite ∧ {w : ℝ | P.eval w = 0}.ncard ≤ P.natDegree := by
  classical
  have heq : {w : ℝ | P.eval w = 0} = (P.roots.toFinset : Set ℝ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  rw [heq]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  exact Polynomial.card_roots_toFinset_le P

end RootHelpers

/-! ### Beta binomials and 3-element sorting -/

section BetaBinomial

private lemma hasDerivAt_betaTerm (p q : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt (fun t : ℝ => t ^ p * (1 - t) ^ q)
      (w ^ (p - 1) * (1 - w) ^ (q - 1) * (p - (p + q) * w)) w := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hd1 : HasDerivAt (fun t : ℝ => t ^ p) (p * w ^ (p - 1)) w :=
    Real.hasDerivAt_rpow_const (Or.inl hw0.ne')
  have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) w := by
    convert (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w) using 1
    ring
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ q) ((-1) * q * (1 - w) ^ (q - 1)) w :=
    hd_sub.rpow_const (Or.inl h1w.ne')
  convert hd1.fun_mul hd2 using 1
  have hw_eq : w ^ p = w ^ (p - 1) * w := by
    rw [← Real.rpow_add_one hw0.ne' (p - 1), sub_add_cancel]
  have h1w_eq : (1 - w) ^ q = (1 - w) ^ (q - 1) * (1 - w) := by
    rw [← Real.rpow_add_one h1w.ne' (q - 1), sub_add_cancel]
  rw [hw_eq, h1w_eq]
  ring

private lemma ncard_zeros_betaBinomial_active_le (A B p q : ℝ) (hB : B ≠ 0)
    (hpq : p ≠ 0 ∨ q ≠ 0) :
    {w ∈ Set.Ioo (0 : ℝ) 1 | A + B * w ^ p * (1 - w) ^ q = 0}.Finite ∧
      {w ∈ Set.Ioo (0 : ℝ) 1 | A + B * w ^ p * (1 - w) ^ q = 0}.ncard ≤ 2 := by
  let g := fun w : ℝ => A + B * w ^ p * (1 - w) ^ q
  let g' := fun w : ℝ => B * (w ^ (p - 1) * (1 - w) ^ (q - 1) * (p - (p + q) * w))
  have hderiv : ∀ w ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' w) w := by
    rintro w ⟨hw0, hw1⟩
    have hd := ((hasDerivAt_betaTerm p q hw0 hw1).const_mul B).const_add A
    convert hd using 1
    ext t
    dsimp only [g]
    ring
  have hp_or_s : p ≠ 0 ∨ p + q ≠ 0 := by
    by_contra! h0
    rcases hpq with hp | hq
    · exact hp h0.1
    · exact hq (by linarith [h0.1, h0.2])
  have hd_sub : {w ∈ Set.Ioo (0 : ℝ) 1 | g' w = 0} ⊆ {w : ℝ | p - (p + q) * w = 0} := by
    rintro w ⟨⟨hw0, hw1⟩, hgw⟩
    rw [Set.mem_ofPred_eq]
    dsimp only [g'] at hgw
    have hw_pos : 0 < w ^ (p - 1) := Real.rpow_pos_of_pos hw0 _
    have h1w_pos : 0 < (1 - w) ^ (q - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hw1) _
    rcases mul_eq_zero.mp hgw with hB0 | hrest
    · exact absurd hB0 hB
    rcases mul_eq_zero.mp hrest with hpow | hlin
    · exact absurd hpow (mul_pos hw_pos h1w_pos).ne'
    · exact hlin
  rcases finite_ncard_affine_zeros_le hp_or_s with ⟨haf, hac⟩
  rcases finite_ncard_subset_le hd_sub haf hac with ⟨hdf, hdc⟩
  exact rolle_zeros_le_succ Set.ordConnected_Ioo hderiv hdf hdc

private lemma ncard_zeros_betaTwoTerms_le (c₀ p₀ q₀ c₁ p₁ q₁ : ℝ)
    (hne : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧
      c₀ * w₀ ^ p₀ * (1 - w₀) ^ q₀ + c₁ * w₀ ^ p₁ * (1 - w₀) ^ q₁ ≠ 0) :
    {w : ℝ | 0 < w ∧ w < 1 ∧
      c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁ = 0}.Finite ∧
      {w : ℝ | 0 < w ∧ w < 1 ∧
        c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁ = 0}.ncard ≤ 2 := by
  let p := p₁ - p₀
  let q := q₁ - q₀
  have hiff : ∀ w : ℝ, 0 < w → w < 1 →
      (c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁ = 0 ↔
        c₀ + c₁ * w ^ p * (1 - w) ^ q = 0) := by
    intro w hw0 hw1
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hfac : c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁ =
        w ^ p₀ * (1 - w) ^ q₀ * (c₀ + c₁ * w ^ p * (1 - w) ^ q) := by
      have hp_eq : w ^ p₀ * w ^ p = w ^ p₁ := by
        rw [← Real.rpow_add hw0, add_sub_cancel]
      have hq_eq : (1 - w) ^ q₀ * (1 - w) ^ q = (1 - w) ^ q₁ := by
        rw [← Real.rpow_add h1w, add_sub_cancel]
      calc
        c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁
            = c₀ * w ^ p₀ * (1 - w) ^ q₀ +
              c₁ * (w ^ p₀ * w ^ p) * ((1 - w) ^ q₀ * (1 - w) ^ q) := by rw [hp_eq, hq_eq]
        _ = w ^ p₀ * (1 - w) ^ q₀ * (c₀ + c₁ * w ^ p * (1 - w) ^ q) := by ring
    rw [hfac, mul_eq_zero]
    have hpos : 0 < w ^ p₀ * (1 - w) ^ q₀ :=
      mul_pos (Real.rpow_pos_of_pos hw0 _) (Real.rpow_pos_of_pos h1w _)
    exact ⟨fun h => h.resolve_left hpos.ne', Or.inr⟩
  by_cases hactive : c₁ ≠ 0 ∧ (p ≠ 0 ∨ q ≠ 0)
  · rcases hactive with ⟨hc₁, hpq⟩
    rcases ncard_zeros_betaBinomial_active_le c₀ c₁ p q hc₁ hpq with ⟨hbf, hbc⟩
    refine finite_ncard_subset_le ?_ hbf hbc
    rintro w ⟨hw0, hw1, hz⟩
    exact ⟨⟨hw0, hw1⟩, (hiff w hw0 hw1).mp hz⟩
  · obtain ⟨w₀, hw₀0, hw₀1, hw₀ne⟩ := hne
    have hne' : c₀ + c₁ * w₀ ^ p * (1 - w₀) ^ q ≠ 0 :=
      mt (hiff w₀ hw₀0 hw₀1).mpr hw₀ne
    have hempty : {w : ℝ | 0 < w ∧ w < 1 ∧
        c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁ = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw0 hw1 hz
      have hz' := (hiff w hw0 hw1).mp hz
      by_cases hc₁ : c₁ = 0
      · simp only [hc₁, zero_mul, add_zero] at hz' hne'
        exact hne' hz'
      · have hpq : p = 0 ∧ q = 0 := by tauto
        rcases hpq with ⟨hp0, hq0⟩
        simp only [hp0, hq0, Real.rpow_zero, mul_one] at hz' hne'
        exact hne' hz'
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩

private lemma exists_perm_fin3_mono (d : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), d (σ 0) ≤ d (σ 1) ∧ d (σ 1) ≤ d (σ 2) := by
  have swap12 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
      (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have swap01 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 ∧ (Equiv.swap (0 : Fin 3) 1) 1 = 0 ∧
      (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have swap02 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 ∧ (Equiv.swap (0 : Fin 3) 2) 1 = 1 ∧
      (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  let cyc1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hcyc1 : cyc1 0 = 2 ∧ cyc1 1 = 0 ∧ cyc1 2 = 1 := by decide
  let cyc2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hcyc2 : cyc2 0 = 1 ∧ cyc2 1 = 2 ∧ cyc2 2 = 0 := by decide
  rcases swap12 with ⟨s12_0, s12_1, s12_2⟩
  rcases swap01 with ⟨s01_0, s01_1, s01_2⟩
  rcases swap02 with ⟨s02_0, s02_1, s02_2⟩
  rcases hcyc1 with ⟨c1_0, c1_1, c1_2⟩
  rcases hcyc2 with ⟨c2_0, c2_1, c2_2⟩
  rcases le_total (d 0) (d 1) with h01 | h10
  · rcases le_total (d 1) (d 2) with h12 | h21
    · exact ⟨1, h01, h12⟩
    · rcases le_total (d 0) (d 2) with h02 | h20
      · exact ⟨Equiv.swap 1 2, s12_0 ▸ s12_1 ▸ h02, s12_1 ▸ s12_2 ▸ h21⟩
      · exact ⟨cyc1, c1_0 ▸ c1_1 ▸ h20, c1_1 ▸ c1_2 ▸ h01⟩
  · rcases le_total (d 0) (d 2) with h02 | h20
    · exact ⟨Equiv.swap 0 1, s01_0 ▸ s01_1 ▸ h10, s01_1 ▸ s01_2 ▸ h02⟩
    · rcases le_total (d 1) (d 2) with h12 | h21
      · exact ⟨cyc2, c2_0 ▸ c2_1 ▸ h12, c2_1 ▸ c2_2 ▸ h20⟩
      · exact ⟨Equiv.swap 0 2, s02_0 ▸ s02_1 ▸ h21, s02_1 ▸ s02_2 ▸ h10⟩

end BetaBinomial

/-! ### Cubic critical-point analysis and convexity of the logarithmic domain -/

section CubicAndDomain

private lemma affine_mul_pos_of_no_root {α β u v : ℝ} (huv : u ≤ v)
    (hno : ∀ t ∈ Set.Icc u v, α - β * t ≠ 0) :
    0 < (α - β * u) * (α - β * v) := by
  by_contra! hle
  have hLu : α - β * u ≠ 0 := hno u ⟨le_rfl, huv⟩
  have hLv : α - β * v ≠ 0 := hno v ⟨huv, le_rfl⟩
  have hlt : (α - β * u) * (α - β * v) < 0 := lt_of_le_of_ne hle (mul_ne_zero hLu hLv)
  let Lu := α - β * u
  let Lv := α - β * v
  have hdiff : Lu - Lv ≠ 0 := by
    intro heq
    have heq' : Lu = Lv := sub_eq_zero.mp heq
    have hlt' : Lu * Lv < 0 := hlt
    rw [heq'] at hlt'
    nlinarith [sq_nonneg Lv]
  let c := (v * Lu - u * Lv) / (Lu - Lv)
  have hden_pos : 0 < (Lu - Lv) ^ 2 := sq_pos_of_ne_zero hdiff
  have hc_sub_u : (c - u) * (Lu - Lv) = (v - u) * Lu := by
    dsimp only [c]
    field_simp [hdiff]
    ring
  have hv_sub_c : (v - c) * (Lu - Lv) = (v - u) * (-Lv) := by
    dsimp only [c]
    field_simp [hdiff]
    ring
  have huc : u ≤ c := by
    have h1 : 0 ≤ (c - u) * (Lu - Lv) ^ 2 := by
      have h2 : (c - u) * (Lu - Lv) ^ 2 = (v - u) * (Lu ^ 2 - Lu * Lv) := by
        calc
          (c - u) * (Lu - Lv) ^ 2 = ((c - u) * (Lu - Lv)) * (Lu - Lv) := by ring
          _ = (v - u) * Lu * (Lu - Lv) := by rw [hc_sub_u]
          _ = (v - u) * (Lu ^ 2 - Lu * Lv) := by ring
      rw [h2]
      exact mul_nonneg (sub_nonneg.mpr huv) (by nlinarith [sq_nonneg Lu, hlt])
    nlinarith
  have hcv : c ≤ v := by
    have h1 : 0 ≤ (v - c) * (Lu - Lv) ^ 2 := by
      have h2 : (v - c) * (Lu - Lv) ^ 2 = (v - u) * (Lv ^ 2 - Lu * Lv) := by
        calc
          (v - c) * (Lu - Lv) ^ 2 = ((v - c) * (Lu - Lv)) * (Lu - Lv) := by ring
          _ = (v - u) * (-Lv) * (Lu - Lv) := by rw [hv_sub_c]
          _ = (v - u) * (Lv ^ 2 - Lu * Lv) := by ring
      rw [h2]
      exact mul_nonneg (sub_nonneg.mpr huv) (by nlinarith [sq_nonneg Lv, hlt])
    nlinarith
  have hroot : (α - β * c) * (Lu - Lv) = 0 := by
    dsimp only [c]
    field_simp [hdiff]
    dsimp only [Lu, Lv]
    ring
  exact hno c ⟨huc, hcv⟩ ((mul_eq_zero.mp hroot).resolve_right hdiff)

/-- The cubic numerator `Q(w)` of `ψ'(w)` for a normalized Beta trinomial. -/
private def betaCubic (p₁ q₁ p₂ q₂ w : ℝ) : ℝ :=
  ((p₂ - p₁) - (p₂ + q₂ - (p₁ + q₁)) * w) * (p₁ - (p₁ + q₁) * w) * (p₂ - (p₂ + q₂) * w) +
    (p₂ * q₁ - p₁ * q₂) * w * (1 - w)

private lemma cubic_eval_zero_classification {p₁ q₁ p₂ q₂ : ℝ}
    (hs₁ : p₁ + q₁ ≤ 0) (hs₂ : 0 ≤ p₂ + q₂)
    (hΔ : p₂ * q₁ - p₁ * q₂ ≠ 0)
    (hq0 : betaCubic p₁ q₁ p₂ q₂ 0 = 0)
    (hq1 : betaCubic p₁ q₁ p₂ q₂ 1 = 0)
    (hqm1 : betaCubic p₁ q₁ p₂ q₂ (-1) = 0)
    (hq2 : betaCubic p₁ q₁ p₂ q₂ 2 = 0) :
    (p₁ = 0 ∧ q₁ = -1 ∧ p₂ = 1 ∧ q₂ = -1) ∨
      (p₁ = -1 ∧ q₁ = 0 ∧ p₂ = -1 ∧ q₂ = 1) := by
  dsimp only [betaCubic] at hq0 hq1 hqm1 hq2
  have hp_cases : p₂ = p₁ ∨ p₁ = 0 ∨ p₂ = 0 := by
    have h0' : (p₂ - p₁) * p₁ * p₂ = 0 := by linarith
    rcases mul_eq_zero.mp h0' with h12 | hp2
    · rcases mul_eq_zero.mp h12 with hdiff | hp1
      · exact Or.inl (sub_eq_zero.mp hdiff)
      · exact Or.inr (Or.inl hp1)
    · exact Or.inr (Or.inr hp2)
  have hq_cases : q₂ = q₁ ∨ q₁ = 0 ∨ q₂ = 0 := by
    have h1' : (q₂ - q₁) * q₁ * q₂ = 0 := by linarith
    rcases mul_eq_zero.mp h1' with h12 | hq2'
    · rcases mul_eq_zero.mp h12 with hdiff | hq1'
      · exact Or.inl (sub_eq_zero.mp hdiff)
      · exact Or.inr (Or.inl hq1')
    · exact Or.inr (Or.inr hq2')
  rcases hp_cases with rfl | rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl
  · exact absurd (by ring : p₂ * q₂ - p₂ * q₂ = 0) hΔ
  · have hp : p₂ ≠ 0 := fun h => hΔ (by simp [h])
    have hq : q₂ ≠ 0 := fun h => hΔ (by simp [h])
    have eq1 : p₂ * q₂ * (q₂ - 1 + (p₂ + q₂)) = 0 := by linarith
    have eq2 : p₂ * q₂ * (q₂ - 1 - 2 * (p₂ + q₂)) = 0 := by linarith
    have hlin1 : q₂ - 1 + (p₂ + q₂) = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : q₂ - 1 - 2 * (p₂ + q₂) = 0 :=
      (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    exact Or.inr ⟨by linarith, rfl, by linarith, by linarith⟩
  · have hp : p₂ ≠ 0 := fun h => hΔ (by simp [h])
    have hq : q₁ ≠ 0 := fun h => hΔ (by simp [h])
    have eq1 : p₂ * q₁ * (1 - q₁ - (p₂ + q₁)) = 0 := by linarith
    have eq2 : p₂ * q₁ * (1 - q₁ + 2 * (p₂ + q₁)) = 0 := by linarith
    have hlin1 : 1 - q₁ - (p₂ + q₁) = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : 1 - q₁ + 2 * (p₂ + q₁) = 0 :=
      (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    linarith
  · have hp : p₂ ≠ 0 := fun h => hΔ (by simp [h])
    have hq : q₂ ≠ 0 := fun h => hΔ (by simp [h])
    have eq1 : p₂ * q₂ * (p₂ - 1 + (p₂ + q₂)) = 0 := by linarith
    have eq2 : p₂ * q₂ * (p₂ - 1 - 2 * (p₂ + q₂)) = 0 := by linarith
    have hlin1 : p₂ - 1 + (p₂ + q₂) = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : p₂ - 1 - 2 * (p₂ + q₂) = 0 :=
      (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    exact Or.inl ⟨rfl, by linarith, by linarith, by linarith⟩
  · exact absurd (by ring : p₂ * 0 - 0 * q₂ = 0) hΔ
  · have hp : p₂ ≠ 0 := fun h => hΔ (by simp [h])
    have hq : q₁ ≠ 0 := fun h => hΔ (by simp [h])
    have eq1 : p₂ * q₁ * (2 * p₂ - q₁ - 1) = 0 := by linarith
    have eq2 : p₂ * q₁ * (2 * q₁ - p₂ - 1) = 0 := by linarith
    have hlin1 : 2 * p₂ - q₁ - 1 = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : 2 * q₁ - p₂ - 1 = 0 := (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    linarith
  · have hp : p₁ ≠ 0 := fun h => hΔ (by simp [h])
    have hq : q₂ ≠ 0 := fun h => hΔ (by simp [h])
    have eq1 : p₁ * q₂ * (1 - p₁ - (p₁ + q₂)) = 0 := by linarith
    have eq2 : p₁ * q₂ * (1 - p₁ + 2 * (p₁ + q₂)) = 0 := by linarith
    have hlin1 : 1 - p₁ - (p₁ + q₂) = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : 1 - p₁ + 2 * (p₁ + q₂) = 0 :=
      (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    linarith
  · have hp : p₁ ≠ 0 := fun h => hΔ (by simp [h])
    have hq : q₂ ≠ 0 := fun h => hΔ (by simp [h])
    have eq1 : p₁ * q₂ * (p₁ - 2 * q₂ + 1) = 0 := by linarith
    have eq2 : p₁ * q₂ * (q₂ - 2 * p₁ + 1) = 0 := by linarith
    have hlin1 : p₁ - 2 * q₂ + 1 = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : q₂ - 2 * p₁ + 1 = 0 := (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    linarith
  · exact absurd (by ring : 0 * q₁ - p₁ * 0 = 0) hΔ

private lemma cubic_two_intervals_bound {s₁ s₂ r₁ r₂ : ℝ}
    (hs₁ : s₁ < 0) (hs₂ : 0 < s₂)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (hrne : r₁ ≠ r₂)
    (ψ ψ' : ℝ → ℝ)
    (hd₁ : ∀ w ∈ Set.Ioo 0 (min r₁ r₂),
      HasDerivAt ψ (ψ' w) w ∧ (ψ' w = 0 ↔ betaCubic (s₁ * r₁) (s₁ * (1 - r₁))
        (s₂ * r₂) (s₂ * (1 - r₂)) w = 0))
    (hd₂ : ∀ w ∈ Set.Ioo (max r₁ r₂) 1,
      HasDerivAt ψ (ψ' w) w ∧ (ψ' w = 0 ↔ betaCubic (s₁ * r₁) (s₁ * (1 - r₁))
        (s₂ * r₂) (s₂ * (1 - r₂)) w = 0)) :
    ({w ∈ Set.Ioo 0 (min r₁ r₂) | ψ w = 0} ∪ {w ∈ Set.Ioo (max r₁ r₂) 1 | ψ w = 0}).Finite ∧
      ({w ∈ Set.Ioo 0 (min r₁ r₂) | ψ w = 0} ∪ {w ∈ Set.Ioo (max r₁ r₂) 1 | ψ w = 0}).ncard ≤
        4 := by
  let p₁ := s₁ * r₁
  let q₁ := s₁ * (1 - r₁)
  let p₂ := s₂ * r₂
  let q₂ := s₂ * (1 - r₂)
  let Q := betaCubic p₁ q₁ p₂ q₂
  let P := -s₁ * s₂
  have hP : 0 < P := mul_pos (neg_pos.mpr hs₁) hs₂
  have hs₂₁ : 0 < s₂ - s₁ := by linarith
  let r₀ := (p₂ - p₁) / (s₂ - s₁)
  have hr₀_mul : (s₂ - s₁) * r₀ = p₂ - p₁ := mul_div_cancel₀ _ hs₂₁.ne'
  -- Express `Q`, `Q'`, and `Q''` in factored form around `(r₀, r₁, r₂)`.
  have hQ_eq : ∀ w : ℝ, Q w =
      P * (s₂ - s₁) * (w - r₀) * (w - r₁) * (w - r₂) - P * (r₂ - r₁) * (w - w ^ 2) := by
    intro w
    dsimp only [Q, betaCubic, P, p₁, q₁, p₂, q₂]
    have h0 : (s₂ * r₂ - s₁ * r₁) - (s₂ * r₂ + s₂ * (1 - r₂) - (s₁ * r₁ + s₁ * (1 - r₁))) * w =
        (s₂ - s₁) * (r₀ - w) := by
      dsimp only [p₁, p₂] at hr₀_mul
      linarith
    rw [h0]
    ring
  let Q' := fun w : ℝ =>
    P * (s₂ - s₁) * ((w - r₁) * (w - r₂) + (w - r₀) * (w - r₂) + (w - r₀) * (w - r₁)) -
      P * (r₂ - r₁) * (1 - 2 * w)
  let Q'' := fun w : ℝ =>
    2 * P * (s₂ - s₁) * ((w - r₀) + (w - r₁) + (w - r₂)) + 2 * P * (r₂ - r₁)
  have hdQ : ∀ w : ℝ, HasDerivAt Q (Q' w) w := by
    intro w
    have heq : Q = fun t =>
        P * (s₂ - s₁) * (t - r₀) * (t - r₁) * (t - r₂) - P * (r₂ - r₁) * (t - t ^ 2) :=
      funext hQ_eq
    rw [heq]
    have ht0 : HasDerivAt (fun t : ℝ => t - r₀) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₀
    have ht1 : HasDerivAt (fun t : ℝ => t - r₁) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₁
    have ht2 : HasDerivAt (fun t : ℝ => t - r₂) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₂
    have hcub := ((ht0.fun_mul ht1).fun_mul ht2).const_mul (P * (s₂ - s₁))
    have hsq : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * w) w := by
      convert (hasDerivAt_id' w).fun_sub ((hasDerivAt_id' w).fun_pow 2) using 1
      ring
    convert hcub.fun_sub (hsq.const_mul (P * (r₂ - r₁))) using 1
    · ext t
      ring
    · dsimp only [Q']
      ring
  have hdQ' : ∀ w : ℝ, HasDerivAt Q' (Q'' w) w := by
    intro w
    have ht0 : HasDerivAt (fun t : ℝ => t - r₀) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₀
    have ht1 : HasDerivAt (fun t : ℝ => t - r₁) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₁
    have ht2 : HasDerivAt (fun t : ℝ => t - r₂) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₂
    have hsum := ((ht1.fun_mul ht2).fun_add (ht0.fun_mul ht2)).fun_add (ht0.fun_mul ht1)
    have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) w := by
      convert (hasDerivAt_const w (1 : ℝ)).fun_sub ((hasDerivAt_id' w).const_mul 2) using 1
      ring
    convert (hsum.const_mul (P * (s₂ - s₁))).fun_sub (hlin.const_mul (P * (r₂ - r₁))) using 1
    dsimp only [Q'']
    ring
  rcases lt_or_gt_of_ne hrne with hlt | hgt
  · -- Case `r₁ < r₂`: `Q < 0` on `(0, r₁)` (≤ 1 zero of `ψ`) and `Q'' > 0` on `(r₂, 1)` (≤ 3).
    have hmin : min r₁ r₂ = r₁ := min_eq_left hlt.le
    have hmax : max r₁ r₂ = r₂ := max_eq_right hlt.le
    rw [hmin] at hd₁ ⊢
    rw [hmax] at hd₂ ⊢
    have hr₀_gt : r₁ < r₀ := by
      have hdiff : (s₂ - s₁) * (r₀ - r₁) = s₂ * (r₂ - r₁) := by
        dsimp only [p₁, p₂] at hr₀_mul
        linarith
      nlinarith
    have hr₀_lt : r₀ < r₂ := by
      have hdiff : (s₂ - s₁) * (r₂ - r₀) = (-s₁) * (r₂ - r₁) := by
        dsimp only [p₁, p₂] at hr₀_mul
        linarith
      nlinarith
    have hQ_neg : {w ∈ Set.Ioo 0 r₁ | ψ' w = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hw0, hwr₁⟩ hψ'
      rw [(hd₁ w ⟨hw0, hwr₁⟩).2] at hψ'
      change Q w = 0 at hψ'
      rw [hQ_eq w] at hψ'
      have hterm1 : P * (s₂ - s₁) * (w - r₀) * (w - r₁) * (w - r₂) < 0 := by
        have h1 : 0 < P * (s₂ - s₁) := mul_pos hP hs₂₁
        have h2 : 0 < (w - r₀) * (w - r₁) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have heq_t1 : P * (s₂ - s₁) * (w - r₀) * (w - r₁) * (w - r₂) =
            (P * (s₂ - s₁) * ((w - r₀) * (w - r₁))) * (w - r₂) := by ring
        rw [heq_t1]
        exact mul_neg_of_pos_of_neg (mul_pos h1 h2) (by linarith)
      have hterm2 : 0 < P * (r₂ - r₁) * (w - w ^ 2) := by
        have hw_sub : w - w ^ 2 = w * (1 - w) := by ring
        rw [hw_sub]
        exact mul_pos (mul_pos hP (by linarith)) (mul_pos hw0 (by linarith))
      linarith
    rcases rolle_zeros_le_succ (k := 0) Set.ordConnected_Ioo (fun w hw => (hd₁ w hw).1)
      (hQ_neg ▸ Set.finite_empty) (by rw [hQ_neg, Set.ncard_empty]) with ⟨hbd₁f, hbd₁c⟩
    have hQ''_pos : {w ∈ Set.Ioo r₂ 1 | Q'' w = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hwr₂, _⟩ h0
      dsimp only [Q''] at h0
      have h1 : 0 < 2 * P * (s₂ - s₁) * ((w - r₀) + (w - r₁) + (w - r₂)) :=
        mul_pos (mul_pos (by linarith) hs₂₁) (by linarith)
      have h2 : 0 < 2 * P * (r₂ - r₁) := mul_pos (by linarith) (by linarith)
      linarith
    rcases rolle_zeros_le_succ (k := 0) Set.ordConnected_Ioo (fun w _ => hdQ' w)
      (hQ''_pos ▸ Set.finite_empty) (by rw [hQ''_pos, Set.ncard_empty]) with ⟨hQ'f, hQ'c⟩
    rcases rolle_zeros_le_succ Set.ordConnected_Ioo (fun w _ => hdQ w) hQ'f hQ'c
      with ⟨hQf, hQc⟩
    have hsub_ψ'₂ : {w ∈ Set.Ioo r₂ 1 | ψ' w = 0} ⊆ {w ∈ Set.Ioo r₂ 1 | Q w = 0} :=
      fun w ⟨hw, hψ'⟩ => ⟨hw, (hd₂ w hw).2.mp hψ'⟩
    rcases finite_ncard_subset_le hsub_ψ'₂ hQf hQc with ⟨hψ'₂f, hψ'₂c⟩
    rcases rolle_zeros_le_succ Set.ordConnected_Ioo (fun w hw => (hd₂ w hw).1) hψ'₂f hψ'₂c
      with ⟨hbd₂f, hbd₂c⟩
    exact finite_ncard_union_le hbd₁f hbd₁c hbd₂f hbd₂c
  · -- Case `r₂ < r₁`: `Q > 0` on `(r₁, 1)` (≤ 1 zero of `ψ`) and `Q'' < 0` on `(0, r₂)` (≤ 3).
    have hmin : min r₁ r₂ = r₂ := min_eq_right hgt.le
    have hmax : max r₁ r₂ = r₁ := max_eq_left hgt.le
    rw [hmin] at hd₁ ⊢
    rw [hmax] at hd₂ ⊢
    have hr₀_gt : r₂ < r₀ := by
      have hdiff : (s₂ - s₁) * (r₀ - r₂) = (-s₁) * (r₁ - r₂) := by
        dsimp only [p₁, p₂] at hr₀_mul
        linarith
      nlinarith
    have hr₀_lt : r₀ < r₁ := by
      have hdiff : (s₂ - s₁) * (r₁ - r₀) = s₂ * (r₁ - r₂) := by
        dsimp only [p₁, p₂] at hr₀_mul
        linarith
      nlinarith
    have hQ_pos : {w ∈ Set.Ioo r₁ 1 | ψ' w = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hwr₁, hw1⟩ hψ'
      rw [(hd₂ w ⟨hwr₁, hw1⟩).2] at hψ'
      change Q w = 0 at hψ'
      rw [hQ_eq w] at hψ'
      have hterm1 : 0 < P * (s₂ - s₁) * (w - r₀) * (w - r₁) * (w - r₂) :=
        mul_pos (mul_pos (mul_pos (mul_pos hP hs₂₁) (by linarith)) (by linarith)) (by linarith)
      have hterm2 : P * (r₂ - r₁) * (w - w ^ 2) < 0 := by
        have hw_sub : w - w ^ 2 = w * (1 - w) := by ring
        rw [hw_sub]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hP (by linarith))
          (mul_pos (by linarith) (by linarith))
      linarith
    rcases rolle_zeros_le_succ (k := 0) Set.ordConnected_Ioo (fun w hw => (hd₂ w hw).1)
      (hQ_pos ▸ Set.finite_empty) (by rw [hQ_pos, Set.ncard_empty]) with ⟨hbd₂f, hbd₂c⟩
    have hQ''_neg : {w ∈ Set.Ioo 0 r₂ | Q'' w = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, hwr₂⟩ h0
      dsimp only [Q''] at h0
      have h1 : 2 * P * (s₂ - s₁) * ((w - r₀) + (w - r₁) + (w - r₂)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by linarith) hs₂₁) (by linarith)
      have h2 : 2 * P * (r₂ - r₁) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    rcases rolle_zeros_le_succ (k := 0) Set.ordConnected_Ioo (fun w _ => hdQ' w)
      (hQ''_neg ▸ Set.finite_empty) (by rw [hQ''_neg, Set.ncard_empty]) with ⟨hQ'f, hQ'c⟩
    rcases rolle_zeros_le_succ Set.ordConnected_Ioo (fun w _ => hdQ w) hQ'f hQ'c
      with ⟨hQf, hQc⟩
    have hsub_ψ'₁ : {w ∈ Set.Ioo 0 r₂ | ψ' w = 0} ⊆ {w ∈ Set.Ioo 0 r₂ | Q w = 0} :=
      fun w ⟨hw, hψ'⟩ => ⟨hw, (hd₁ w hw).2.mp hψ'⟩
    rcases finite_ncard_subset_le hsub_ψ'₁ hQf hQc with ⟨hψ'₁f, hψ'₁c⟩
    rcases rolle_zeros_le_succ Set.ordConnected_Ioo (fun w hw => (hd₁ w hw).1) hψ'₁f hψ'₁c
      with ⟨hbd₁f, hbd₁c⟩
    rcases finite_ncard_union_le hbd₁f hbd₁c hbd₂f hbd₂c with ⟨hf, hc⟩
    exact ⟨hf, by omega⟩

private def posProdDomain (c p₁ s₁ p₂ s₂ : ℝ) : Set ℝ :=
  {w : ℝ | 0 < w ∧ w < 1 ∧ 0 < c * (p₁ - s₁ * w) * (p₂ - s₂ * w)}

private lemma ordConnected_posProd_inter {c p₁ s₁ p₂ s₂ : ℝ} (hc : c ≠ 0) {J : Set ℝ}
    (hJioo : J ⊆ Set.Ioo (0 : ℝ) 1) (hJconv : J.OrdConnected)
    (hJno₁ : ∀ t ∈ J, p₁ - s₁ * t ≠ 0) (hJno₂ : ∀ t ∈ J, p₂ - s₂ * t ≠ 0) :
    (posProdDomain c p₁ s₁ p₂ s₂ ∩ J).OrdConnected := by
  refine Set.ordConnected_iff.mpr ?_
  intro u ⟨⟨_, _, hu_pos⟩, huJ⟩ v ⟨_, hvJ⟩ huv x ⟨hux, hxv⟩
  have hxJ : x ∈ J := hJconv.out huJ hvJ ⟨hux, hxv⟩
  rcases hJioo hxJ with ⟨hx0, hx1⟩
  refine ⟨⟨hx0, hx1, ?_⟩, hxJ⟩
  have hsub_ux : Set.Icc u x ⊆ J := fun t ⟨hut, htx⟩ =>
    hJconv.out huJ hvJ ⟨hut, htx.trans hxv⟩
  have h1 : 0 < (p₁ - s₁ * u) * (p₁ - s₁ * x) :=
    affine_mul_pos_of_no_root hux fun t ht => hJno₁ t (hsub_ux ht)
  have h2 : 0 < (p₂ - s₂ * u) * (p₂ - s₂ * x) :=
    affine_mul_pos_of_no_root hux fun t ht => hJno₂ t (hsub_ux ht)
  have hprod : 0 < (c * (p₁ - s₁ * u) * (p₂ - s₂ * u)) *
      (c * (p₁ - s₁ * x) * (p₂ - s₂ * x)) := by
    calc
      0 < c ^ 2 * ((p₁ - s₁ * u) * (p₁ - s₁ * x)) * ((p₂ - s₂ * u) * (p₂ - s₂ * x)) :=
        mul_pos (mul_pos (sq_pos_of_ne_zero hc) h1) h2
      _ = (c * (p₁ - s₁ * u) * (p₂ - s₂ * u)) * (c * (p₁ - s₁ * x) * (p₂ - s₂ * x)) := by ring
  exact pos_of_mul_pos_right hprod hu_pos.le

private lemma ordConnected_posProd_of_one_root {c p₁ s₁ p₂ s₂ r : ℝ} (hc : c ≠ 0)
    (hr0 : 0 < r) (hr1 : r < 1) (hr_eq : p₁ - s₁ * r = 0) (hp₁_or : p₁ ≠ 0 ∨ s₁ ≠ 0)
    (hno₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, p₂ - s₂ * t ≠ 0) :
    (posProdDomain c p₁ s₁ p₂ s₂).OrdConnected := by
  let U := posProdDomain c p₁ s₁ p₂ s₂
  have hs₁_ne : s₁ ≠ 0 := fun h0 => by
    have hp0 : p₁ = 0 := by
      rw [h0, zero_mul, sub_zero] at hr_eq
      exact hr_eq
    exact hp₁_or.elim (· hp0) (· h0)
  have hfac : ∀ w : ℝ, p₁ - s₁ * w = s₁ * (r - w) := fun w => by
    have hp : p₁ = s₁ * r := by linarith only [hr_eq]
    rw [hp]
    ring
  have hnot_both : ¬((∃ u ∈ U, u < r) ∧ (∃ v ∈ U, r < v)) := by
    rintro ⟨⟨u, ⟨hu0, _, hu_pos⟩, hur⟩, ⟨v, ⟨_, hv1, hv_pos⟩, hrv⟩⟩
    have h2 : 0 < (p₂ - s₂ * u) * (p₂ - s₂ * v) :=
      affine_mul_pos_of_no_root (lt_trans hur hrv).le fun t ⟨hut, htv⟩ =>
        hno₂ t ⟨lt_of_lt_of_le hu0 hut, lt_of_le_of_lt htv hv1⟩
    have h1 : (p₁ - s₁ * u) * (p₁ - s₁ * v) < 0 := by
      calc
        (p₁ - s₁ * u) * (p₁ - s₁ * v) = s₁ ^ 2 * ((r - u) * (r - v)) := by
          rw [hfac u, hfac v]
          ring
        _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs₁_ne)
          (mul_neg_of_pos_of_neg (sub_pos.mpr hur) (sub_neg.mpr hrv))
    have hprod : (c * (p₁ - s₁ * u) * (p₂ - s₂ * u)) *
        (c * (p₁ - s₁ * v) * (p₂ - s₂ * v)) < 0 := by
      calc
        (c * (p₁ - s₁ * u) * (p₂ - s₂ * u)) * (c * (p₁ - s₁ * v) * (p₂ - s₂ * v))
            = c ^ 2 * ((p₂ - s₂ * u) * (p₂ - s₂ * v)) * ((p₁ - s₁ * u) * (p₁ - s₁ * v)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero hc) h2) h1
    exact hprod.not_ge (mul_pos hu_pos hv_pos).le
  have hU_cases : U ⊆ Set.Ioo 0 r ∨ U ⊆ Set.Ioo r 1 := by
    by_cases h1 : ∃ u ∈ U, u < r
    · refine Or.inl fun w ⟨hw0, hw1, hw_pos⟩ => ⟨hw0, ?_⟩
      have hne : w ≠ r := fun heq => by
        rw [heq, hr_eq, mul_zero, zero_mul] at hw_pos
        exact lt_irrefl 0 hw_pos
      by_contra! hge
      exact hnot_both ⟨h1, ⟨w, ⟨hw0, hw1, hw_pos⟩, lt_of_le_of_ne hge hne.symm⟩⟩
    · refine Or.inr fun w ⟨hw0, hw1, hw_pos⟩ => ⟨?_, hw1⟩
      have hne : w ≠ r := fun heq => by
        rw [heq, hr_eq, mul_zero, zero_mul] at hw_pos
        exact lt_irrefl 0 hw_pos
      by_contra! hle
      exact h1 ⟨w, ⟨hw0, hw1, hw_pos⟩, lt_of_le_of_ne hle hne⟩
  rcases hU_cases with hsub | hsub
  · change U.OrdConnected
    rw [← Set.inter_eq_left.mpr hsub]
    exact ordConnected_posProd_inter hc (fun t ⟨h0, h1⟩ => ⟨h0, lt_trans h1 hr1⟩)
      Set.ordConnected_Ioo
      (fun t ⟨_, h1⟩ => by
        rw [hfac]
        exact mul_ne_zero hs₁_ne (sub_pos.mpr h1).ne')
      (fun t ⟨h0, h1⟩ => hno₂ t ⟨h0, lt_trans h1 hr1⟩)
  · change U.OrdConnected
    rw [← Set.inter_eq_left.mpr hsub]
    exact ordConnected_posProd_inter hc (fun t ⟨h0, h1⟩ => ⟨lt_trans hr0 h0, h1⟩)
      Set.ordConnected_Ioo
      (fun t ⟨h0, _⟩ => by
        rw [hfac]
        exact mul_ne_zero hs₁_ne (sub_neg.mpr h0).ne)
      (fun t ⟨h0, h1⟩ => hno₂ t ⟨lt_trans hr0 h0, h1⟩)

private lemma pos_prod_two_roots_neg {c s₁ r₁ s₂ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (hκ : c * s₁ * s₂ < 0) :
    {w : ℝ | 0 < w ∧ w < 1 ∧ 0 < c * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w))} =
      Set.Ioo (min r₁ r₂) (max r₁ r₂) := by
  have hfac : ∀ w : ℝ, c * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w)) =
      (c * s₁ * s₂) * ((r₁ - w) * (r₂ - w)) := fun w => by ring
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hfac]
  refine ⟨fun ⟨_, _, hpos⟩ => ?_, fun ⟨hmin, hmax⟩ => ?_⟩
  · have hneg : (r₁ - w) * (r₂ - w) < 0 := neg_of_mul_pos_right hpos hκ.le
    rcases le_total r₁ r₂ with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12]
      refine ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
      · exact hneg.not_ge (mul_nonneg (by linarith) (by linarith))
      · exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    · rw [min_eq_right h21, max_eq_left h21]
      refine ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
      · exact hneg.not_ge (mul_nonneg (by linarith) (by linarith))
      · exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  · refine ⟨lt_of_lt_of_le (lt_min hr₁0 hr₂0) hmin.le,
      lt_of_le_of_lt hmax.le (max_lt hr₁1 hr₂1), mul_pos_of_neg_of_neg hκ ?_⟩
    rcases le_total r₁ r₂ with h12 | h21
    · rw [min_eq_left h12] at hmin
      rw [max_eq_right h12] at hmax
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · rw [min_eq_right h21] at hmin
      rw [max_eq_left h21] at hmax
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

private lemma pos_prod_two_roots_pos {c s₁ r₁ s₂ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hκ : 0 < c * s₁ * s₂) :
    Set.Ioo 0 (min r₁ r₂) ⊆ {w : ℝ | 0 < w ∧ w < 1 ∧ 0 < c * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w))} ∧
      Set.Ioo (max r₁ r₂) 1 ⊆
        {w : ℝ | 0 < w ∧ w < 1 ∧ 0 < c * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w))} ∧
      {w : ℝ | 0 < w ∧ w < 1 ∧ 0 < c * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w))} ⊆
        Set.Ioo 0 (min r₁ r₂) ∪ Set.Ioo (max r₁ r₂) 1 := by
  have hfac : ∀ w, c * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w)) =
      (c * s₁ * s₂) * ((r₁ - w) * (r₂ - w)) := fun w => by ring
  refine ⟨?_, ?_, ?_⟩
  · rintro w ⟨hw0, hw_lt⟩
    have hlt1 : w < r₁ := lt_of_lt_of_le hw_lt (min_le_left r₁ r₂)
    have hlt2 : w < r₂ := lt_of_lt_of_le hw_lt (min_le_right r₁ r₂)
    refine ⟨hw0, lt_trans hlt1 hr₁1, ?_⟩
    rw [hfac]
    exact mul_pos hκ (mul_pos (sub_pos.mpr hlt1) (sub_pos.mpr hlt2))
  · rintro w ⟨hw_gt, hw1⟩
    have hgt1 : r₁ < w := lt_of_le_of_lt (le_max_left r₁ r₂) hw_gt
    have hgt2 : r₂ < w := lt_of_le_of_lt (le_max_right r₁ r₂) hw_gt
    refine ⟨lt_trans hr₁0 hgt1, hw1, ?_⟩
    rw [hfac]
    exact mul_pos hκ (mul_pos_of_neg_of_neg (sub_neg.mpr hgt1) (sub_neg.mpr hgt2))
  · rintro w ⟨hw0, hw1, hpos⟩
    rw [hfac] at hpos
    have hrr : 0 < (r₁ - w) * (r₂ - w) := pos_of_mul_pos_right hpos hκ.le
    rcases lt_or_ge w (min r₁ r₂) with hw_min | hw_min
    · exact Or.inl ⟨hw0, hw_min⟩
    · refine Or.inr ⟨?_, hw1⟩
      rcases le_total r₁ r₂ with h12 | h21
      · rw [min_eq_left h12] at hw_min
        rw [max_eq_right h12]
        have hr1 : r₁ - w < 0 := lt_of_le_of_ne (sub_nonpos.mpr hw_min) fun h0 => by
          rw [h0, zero_mul] at hrr
          exact lt_irrefl 0 hrr
        exact sub_neg.mp (neg_of_mul_pos_right hrr hr1.le)
      · rw [min_eq_right h21] at hw_min
        rw [max_eq_left h21]
        have hr2 : r₂ - w < 0 := lt_of_le_of_ne (sub_nonpos.mpr hw_min) fun h0 => by
          rw [h0, mul_zero] at hrr
          exact lt_irrefl 0 hrr
        exact sub_neg.mp (neg_of_mul_pos_left hrr hr2.le)

end CubicAndDomain

/-! ### Normalized Beta trinomial and general `≤ 5` theorem -/

section NormalizedBetaTrinomial

/-- Nondegeneracy and degree-ordering hypotheses for a normalized Beta trinomial
`1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂` on `(0, 1)`. -/
private structure NormalizedBetaHyp (A B p₁ q₁ p₂ q₂ : ℝ) : Prop where
  hA : A ≠ 0
  hB : B ≠ 0
  hpq₁ : p₁ ≠ 0 ∨ q₁ ≠ 0
  hpq₂ : p₂ ≠ 0 ∨ q₂ ≠ 0
  hpq₁₂ : p₂ - p₁ ≠ 0 ∨ q₂ - q₁ ≠ 0
  hs₁ : p₁ + q₁ ≤ 0
  hs₂ : 0 ≤ p₂ + q₂
  hne : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧
    1 + A * w₀ ^ p₁ * (1 - w₀) ^ q₁ + B * w₀ ^ p₂ * (1 - w₀) ^ q₂ ≠ 0

private lemma ncard_zeros_normalizedBeta_degenerate_cubic_le {A B p₁ q₁ p₂ q₂ : ℝ}
    (h : NormalizedBetaHyp A B p₁ q₁ p₂ q₂)
    (hΔ : p₂ * q₁ - p₁ * q₂ ≠ 0)
    (hq0 : betaCubic p₁ q₁ p₂ q₂ 0 = 0) (hq1 : betaCubic p₁ q₁ p₂ q₂ 1 = 0)
    (hqm1 : betaCubic p₁ q₁ p₂ q₂ (-1) = 0) (hq2 : betaCubic p₁ q₁ p₂ q₂ 2 = 0) :
    {w ∈ Set.Ioo (0 : ℝ) 1 |
      1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂ = 0}.Finite ∧
      {w ∈ Set.Ioo (0 : ℝ) 1 |
        1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂ = 0}.ncard ≤ 5 := by
  let H₁ := fun w : ℝ => 1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂
  obtain ⟨w₀, hw₀0, hw₀1, hw₀ne⟩ := h.hne
  rcases cubic_eval_zero_classification h.hs₁ h.hs₂ hΔ hq0 hq1 hqm1 hq2 with
    ⟨hp₁0, hq₁m1, hp₂1, hq₂m1⟩ | ⟨hp₁m1, hq₁0, hp₂m1, hq₂1⟩
  · -- `(p₁, q₁, p₂, q₂) = (0, -1, 1, -1)`: `(1 - w) * H₁ w = (1 + A) - (1 - B) * w`.
    have hlin_eq : ∀ w : ℝ, 0 < w → w < 1 → (1 - w) * H₁ w = (1 + A) - (1 - B) * w := by
      intro w _ hw1
      have h1w : 1 - w ≠ 0 := (sub_pos.mpr hw1).ne'
      dsimp only [H₁]
      rw [hp₁0, hq₁m1, hp₂1, hq₂m1, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
      field_simp
      ring
    have hlin_ne : (1 + A) ≠ 0 ∨ (1 - B) ≠ 0 := by
      by_contra! h0
      have hz := hlin_eq w₀ hw₀0 hw₀1
      rw [h0.1, h0.2] at hz
      have h1w₀ : 0 < 1 - w₀ := sub_pos.mpr hw₀1
      exact hw₀ne ((mul_eq_zero.mp (by linarith)).resolve_left h1w₀.ne')
    have hsub : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁ w = 0} ⊆ {w : ℝ | (1 + A) - (1 - B) * w = 0} := by
      rintro w ⟨⟨hw0, hw1⟩, hz⟩
      rw [Set.mem_ofPred_eq]
      have heq := hlin_eq w hw0 hw1
      rw [hz, mul_zero] at heq
      exact heq.symm
    rcases finite_ncard_affine_zeros_le hlin_ne with ⟨haf, hac⟩
    rcases finite_ncard_subset_le hsub haf hac with ⟨hf, hc⟩
    dsimp only [H₁] at hf hc
    exact ⟨hf, by omega⟩
  · -- `(p₁, q₁, p₂, q₂) = (-1, 0, -1, 1)`: `w * H₁ w = (A + B) - (B - 1) * w`.
    have hlin_eq : ∀ w : ℝ, 0 < w → w < 1 → w * H₁ w = (A + B) - (B - 1) * w := by
      intro w hw0 _
      have hw_ne : w ≠ 0 := hw0.ne'
      dsimp only [H₁]
      rw [hp₁m1, hq₁0, hp₂m1, hq₂1, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
      field_simp
      ring
    have hlin_ne : (A + B) ≠ 0 ∨ (B - 1) ≠ 0 := by
      by_contra! h0
      have hz := hlin_eq w₀ hw₀0 hw₀1
      rw [h0.1, h0.2] at hz
      exact hw₀ne ((mul_eq_zero.mp (by linarith)).resolve_left hw₀0.ne')
    have hsub : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁ w = 0} ⊆ {w : ℝ | (A + B) - (B - 1) * w = 0} := by
      rintro w ⟨⟨hw0, hw1⟩, hz⟩
      rw [Set.mem_ofPred_eq]
      have heq := hlin_eq w hw0 hw1
      rw [hz, mul_zero] at heq
      exact heq.symm
    rcases finite_ncard_affine_zeros_le hlin_ne with ⟨haf, hac⟩
    rcases finite_ncard_subset_le hsub haf hac with ⟨hf, hc⟩
    dsimp only [H₁] at hf hc
    exact ⟨hf, by omega⟩

private lemma hasDerivAt_betaLogMaster {A B p₁ q₁ p₂ q₂ : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    {w : ℝ} (hw : w ∈ posProdDomain (-(B / A)) p₁ (p₁ + q₁) p₂ (p₂ + q₂)) :
    HasDerivAt
      (fun t : ℝ => (p₂ - p₁) * Real.log t + (q₂ - q₁) * Real.log (1 - t) +
        Real.log (-(B / A) * (p₂ - (p₂ + q₂) * t) / (p₁ - (p₁ + q₁) * t)))
      (betaCubic p₁ q₁ p₂ q₂ w /
        (w * (1 - w) * (p₁ - (p₁ + q₁) * w) * (p₂ - (p₂ + q₂) * w))) w ∧
      (betaCubic p₁ q₁ p₂ q₂ w /
        (w * (1 - w) * (p₁ - (p₁ + q₁) * w) * (p₂ - (p₂ + q₂) * w)) = 0 ↔
        betaCubic p₁ q₁ p₂ q₂ w = 0) := by
  let L₁ := fun t : ℝ => p₁ - (p₁ + q₁) * t
  let L₂ := fun t : ℝ => p₂ - (p₂ + q₂) * t
  let ψ := fun t : ℝ =>
    (p₂ - p₁) * Real.log t + (q₂ - q₁) * Real.log (1 - t) + Real.log (-(B / A) * L₂ t / L₁ t)
  let ψ' := fun t : ℝ => betaCubic p₁ q₁ p₂ q₂ t / (t * (1 - t) * L₁ t * L₂ t)
  rcases hw with ⟨hw0, hw1, hUpos⟩
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hL₁_ne : L₁ w ≠ 0 := fun h0 => by
    dsimp only [L₁] at h0
    rw [h0] at hUpos
    linarith
  have hL₂_ne : L₂ w ≠ 0 := fun h0 => by
    dsimp only [L₂] at h0
    rw [h0] at hUpos
    linarith
  have hquot_ne : -(B / A) * L₂ w / L₁ w ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hB hA)) hL₂_ne) hL₁_ne
  have hd_w : HasDerivAt (fun t : ℝ => (p₂ - p₁) * Real.log t) ((p₂ - p₁) * w⁻¹) w :=
    (Real.hasDerivAt_log hw0.ne').const_mul (p₂ - p₁)
  have hd_1w :
      HasDerivAt (fun t : ℝ => (q₂ - q₁) * Real.log (1 - t)) ((q₂ - q₁) * ((-1) / (1 - w))) w := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) w := by
      convert (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w) using 1
      ring
    exact (hsub.log h1w.ne').const_mul (q₂ - q₁)
  have hd_L₁ : HasDerivAt L₁ (-(p₁ + q₁)) w := by
    convert (hasDerivAt_const w p₁).fun_sub ((hasDerivAt_id' w).const_mul (p₁ + q₁)) using 1
    ring
  have hd_L₂ : HasDerivAt L₂ (-(p₂ + q₂)) w := by
    convert (hasDerivAt_const w p₂).fun_sub ((hasDerivAt_id' w).const_mul (p₂ + q₂)) using 1
    ring
  have hd_quot := ((hd_L₂.const_mul (-(B / A))).fun_div hd_L₁ hL₁_ne).log hquot_ne
  have hd_sum : HasDerivAt ψ (ψ' w) w := by
    convert (hd_w.fun_add hd_1w).fun_add hd_quot using 1
    have hL₁_ne' : p₁ - (p₁ + q₁) * w ≠ 0 := hL₁_ne
    have hL₂_ne' : p₂ - (p₂ + q₂) * w ≠ 0 := hL₂_ne
    dsimp only [ψ', betaCubic, L₁, L₂]
    field_simp [hw0.ne', h1w.ne', hL₁_ne', hL₂_ne', hA, hB]
    ring
  have hden_ne : w * (1 - w) * L₁ w * L₂ w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hw0.ne' h1w.ne') hL₁_ne) hL₂_ne
  exact ⟨hd_sum, div_eq_zero_iff.trans ⟨fun h => h.resolve_right hden_ne, Or.inl⟩⟩

private lemma ncard_zeros_normalizedBetaTrinomial_le {A B p₁ q₁ p₂ q₂ : ℝ}
    (h : NormalizedBetaHyp A B p₁ q₁ p₂ q₂) :
    {w ∈ Set.Ioo (0 : ℝ) 1 |
      1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂ = 0}.Finite ∧
      {w ∈ Set.Ioo (0 : ℝ) 1 |
        1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂ = 0}.ncard ≤ 5 := by
  let s₁ := p₁ + q₁
  let s₂ := p₂ + q₂
  let L₁ := fun w : ℝ => p₁ - s₁ * w
  let L₂ := fun w : ℝ => p₂ - s₂ * w
  let H₁ := fun w : ℝ => 1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂
  let H₁' := fun w : ℝ =>
    A * (w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) * L₁ w) +
      B * (w ^ (p₂ - 1) * (1 - w) ^ (q₂ - 1) * L₂ w)
  have hdH₁ : ∀ w ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H₁ (H₁' w) w := by
    rintro w ⟨hw0, hw1⟩
    have hd1 := (hasDerivAt_betaTerm p₁ q₁ hw0 hw1).const_mul A
    have hd2 := (hasDerivAt_betaTerm p₂ q₂ hw0 hw1).const_mul B
    convert (hd1.const_add (1 : ℝ)).fun_add hd2 using 1
    ext t
    dsimp only [H₁]
    ring
  let γ := p₂ - p₁
  let δ := q₂ - q₁
  let Δ := p₂ * q₁ - p₁ * q₂
  have hH₁'_iff : ∀ w : ℝ, 0 < w → w < 1 →
      (H₁' w = 0 ↔ A * L₁ w + B * w ^ γ * (1 - w) ^ δ * L₂ w = 0) := by
    intro w hw0 hw1
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hfac : H₁' w = w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) *
        (A * L₁ w + B * w ^ γ * (1 - w) ^ δ * L₂ w) := by
      have hp_eq : w ^ (p₁ - 1) * w ^ γ = w ^ (p₂ - 1) := by
        rw [← Real.rpow_add hw0]
        congr 1
        dsimp only [γ]
        ring
      have hq_eq : (1 - w) ^ (q₁ - 1) * (1 - w) ^ δ = (1 - w) ^ (q₂ - 1) := by
        rw [← Real.rpow_add h1w]
        congr 1
        dsimp only [δ]
        ring
      dsimp only [H₁']
      calc
        A * (w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) * L₁ w) +
            B * (w ^ (p₂ - 1) * (1 - w) ^ (q₂ - 1) * L₂ w)
            = A * (w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) * L₁ w) +
              B * ((w ^ (p₁ - 1) * w ^ γ) * ((1 - w) ^ (q₁ - 1) * (1 - w) ^ δ) * L₂ w) := by
          rw [hp_eq, hq_eq]
        _ = w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) *
            (A * L₁ w + B * w ^ γ * (1 - w) ^ δ * L₂ w) := by ring
    rw [hfac, mul_eq_zero]
    have hpos : 0 < w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) :=
      mul_pos (Real.rpow_pos_of_pos hw0 _) (Real.rpow_pos_of_pos h1w _)
    exact ⟨fun h0 => h0.resolve_left hpos.ne', Or.inr⟩
  by_cases hΔ : Δ = 0
  · -- Phase 1 (`Δ = 0`): `L₂` is a nonzero scalar multiple of `L₁`, factoring `H₁'`.
    let lam : ℝ := if p₁ ≠ 0 then p₂ / p₁ else q₂ / q₁
    have hlam_pq : p₂ = lam * p₁ ∧ q₂ = lam * q₁ := by
      rcases eq_or_ne p₁ 0 with hp₁ | hp₁
      · have hq₁ : q₁ ≠ 0 := h.hpq₁.resolve_left (not_not.mpr hp₁)
        have hp₂ : p₂ = 0 := by
          have hq : p₂ * q₁ - 0 * q₂ = 0 := by simpa only [Δ, hp₁] using hΔ
          exact (mul_eq_zero.mp (by linarith)).resolve_right hq₁
        refine ⟨by simp [hp₁, hp₂], ?_⟩
        simp only [lam, hp₁, ne_eq, not_true_eq_false, ↓reduceIte]
        exact (div_mul_cancel₀ q₂ hq₁).symm
      · simp only [lam, hp₁, ne_eq, not_false_eq_true, ↓reduceIte]
        refine ⟨(div_mul_cancel₀ p₂ hp₁).symm, ?_⟩
        have hq : p₂ * q₁ = p₁ * q₂ := sub_eq_zero.mp hΔ
        calc
          q₂ = (p₁ * q₂) / p₁ := (mul_div_cancel_left₀ q₂ hp₁).symm
          _ = (p₂ * q₁) / p₁ := by rw [hq]
          _ = p₂ / p₁ * q₁ := by ring
    have hlam_ne0 : lam ≠ 0 := by
      intro h0
      simp only [h0, zero_mul] at hlam_pq
      rcases h.hpq₂ with hp₂ | hq₂
      · exact hp₂ hlam_pq.1
      · exact hq₂ hlam_pq.2
    have hL₂_eq : ∀ w : ℝ, L₂ w = lam * L₁ w := by
      intro w
      dsimp only [L₁, L₂, s₁, s₂]
      rw [hlam_pq.1, hlam_pq.2]
      ring
    have hsub_c1 : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁' w = 0} ⊆
        {w : ℝ | L₁ w = 0} ∪
          {w ∈ Set.Ioo (0 : ℝ) 1 | A + (B * lam) * w ^ γ * (1 - w) ^ δ = 0} := by
      rintro w ⟨⟨hw0, hw1⟩, hz⟩
      rw [hH₁'_iff w hw0 hw1, hL₂_eq w] at hz
      have hfac : A * L₁ w + B * w ^ γ * (1 - w) ^ δ * (lam * L₁ w) =
          L₁ w * (A + (B * lam) * w ^ γ * (1 - w) ^ δ) := by ring
      rw [hfac, mul_eq_zero] at hz
      rcases hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨⟨hw0, hw1⟩, h2⟩
    have hp_or_s₁ : p₁ ≠ 0 ∨ s₁ ≠ 0 := by
      by_contra! h0
      rcases h.hpq₁ with hp | hq
      · exact hp h0.1
      · apply hq
        dsimp only [s₁] at h0
        linarith [h0.1, h0.2]
    rcases finite_ncard_affine_zeros_le hp_or_s₁ with ⟨hL₁f, hL₁c⟩
    rcases ncard_zeros_betaBinomial_active_le A (B * lam) γ δ
      (mul_ne_zero h.hB hlam_ne0) h.hpq₁₂ with ⟨hbf, hbc⟩
    rcases finite_ncard_union_le hL₁f hL₁c hbf hbc with ⟨huf, huc⟩
    rcases finite_ncard_subset_le hsub_c1 huf huc with ⟨hf, hc⟩
    exact rolle_zeros_le_succ Set.ordConnected_Ioo hdH₁ hf (by omega)
  · -- Phase 2 (`Δ ≠ 0`): reduce to the cubic `Q = betaCubic p₁ q₁ p₂ q₂`.
    let Q := betaCubic p₁ q₁ p₂ q₂
    by_cases hQ_all : Q 0 = 0 ∧ Q 1 = 0 ∧ Q (-1) = 0 ∧ Q 2 = 0
    · rcases hQ_all with ⟨hq0, hq1, hqm1, hq2⟩
      exact ncard_zeros_normalizedBeta_degenerate_cubic_le h hΔ hq0 hq1 hqm1 hq2
    · -- Nonzero cubic `Q` of degree `≤ 3`.
      let Qpoly : Polynomial ℝ :=
        (Polynomial.C γ - Polynomial.C (s₂ - s₁) * Polynomial.X) *
          (Polynomial.C p₁ - Polynomial.C s₁ * Polynomial.X) *
          (Polynomial.C p₂ - Polynomial.C s₂ * Polynomial.X) +
          Polynomial.C Δ * Polynomial.X * (1 - Polynomial.X)
      have hQpoly_eval : ∀ w : ℝ, Qpoly.eval w = Q w := fun w => by
        simp [Qpoly, Q, betaCubic, γ, Δ, s₁, s₂]
      have hQpoly_ne : Qpoly ≠ 0 := fun h0 => hQ_all (by
        simp [← hQpoly_eval, h0])
      have hQpoly_deg : Qpoly.natDegree ≤ 3 := by
        dsimp only [Qpoly]
        compute_degree!
      have hQ_roots : {w : ℝ | Q w = 0}.Finite ∧ {w : ℝ | Q w = 0}.ncard ≤ 3 := by
        have h1 := finite_ncard_poly_roots_le Qpoly hQpoly_ne
        simp only [hQpoly_eval] at h1
        exact ⟨h1.1, h1.2.trans hQpoly_deg⟩
      -- Phase 3: pass to the logarithmic master function `ψ` on `U = posProdDomain`.
      let U := posProdDomain (-(B / A)) p₁ s₁ p₂ s₂
      let ψ := fun w : ℝ =>
        γ * Real.log w + δ * Real.log (1 - w) + Real.log (-(B / A) * L₂ w / L₁ w)
      let ψ' := fun w : ℝ => Q w / (w * (1 - w) * L₁ w * L₂ w)
      have hZ'_sub_U : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁' w = 0} ⊆ {w ∈ U | ψ w = 0} := by
        rintro w ⟨⟨hw0, hw1⟩, hz⟩
        have h1w : 0 < 1 - w := sub_pos.mpr hw1
        rw [hH₁'_iff w hw0 hw1] at hz
        have hno_common : ¬(L₁ w = 0 ∧ L₂ w = 0) := by
          rintro ⟨h1, h2⟩
          have hid : Δ * w = p₁ * L₂ w - p₂ * L₁ w := by
            dsimp only [Δ, L₁, L₂, s₁, s₂]
            ring
          rw [h1, h2, mul_zero, mul_zero, sub_zero] at hid
          exact absurd hid (mul_ne_zero hΔ hw0.ne')
        have hpow_pos : 0 < w ^ γ * (1 - w) ^ δ :=
          mul_pos (Real.rpow_pos_of_pos hw0 _) (Real.rpow_pos_of_pos h1w _)
        have hL₁_ne : L₁ w ≠ 0 := by
          intro h1
          rw [h1, mul_zero, zero_add] at hz
          have h2 : L₂ w = 0 := by
            rcases mul_eq_zero.mp hz with hBp | hL2
            · exact absurd hBp (mul_ne_zero (mul_ne_zero h.hB (Real.rpow_pos_of_pos hw0 _).ne')
                (Real.rpow_pos_of_pos h1w _).ne')
            · exact hL2
          exact hno_common ⟨h1, h2⟩
        have hquot_eq : -(B / A) * L₂ w / L₁ w = (w ^ γ * (1 - w) ^ δ)⁻¹ := by
          have hAL₁ : A * L₁ w ≠ 0 := mul_ne_zero h.hA hL₁_ne
          field_simp [h.hA, hL₁_ne, hpow_pos.ne']
          linarith
        have hquot_pos : 0 < -(B / A) * L₂ w / L₁ w := by
          rw [hquot_eq]
          exact inv_pos.mpr hpow_pos
        have hU_mem : w ∈ U := by
          refine ⟨hw0, hw1, ?_⟩
          have heq : -(B / A) * L₁ w * L₂ w = (-(B / A) * L₂ w / L₁ w) * (L₁ w) ^ 2 := by
            field_simp [hL₁_ne]
          rw [heq]
          exact mul_pos hquot_pos (sq_pos_of_ne_zero hL₁_ne)
        refine ⟨hU_mem, ?_⟩
        dsimp only [ψ]
        rw [hquot_eq, Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos hw0 _).ne'
          (Real.rpow_pos_of_pos h1w _).ne', Real.log_rpow hw0, Real.log_rpow h1w]
        ring
      have hdψ : ∀ w ∈ U, HasDerivAt ψ (ψ' w) w ∧ (ψ' w = 0 ↔ Q w = 0) :=
        fun _ hw => hasDerivAt_betaLogMaster h.hA h.hB hw
      have h_of_U_conv : U.OrdConnected →
          {w ∈ Set.Ioo (0 : ℝ) 1 | H₁ w = 0}.Finite ∧
            {w ∈ Set.Ioo (0 : ℝ) 1 | H₁ w = 0}.ncard ≤ 5 := by
        intro hUconv
        have hsub_ψ' : {w ∈ U | ψ' w = 0} ⊆ {w : ℝ | Q w = 0} :=
          fun w ⟨hwU, hψ'⟩ => (hdψ w hwU).2.mp hψ'
        rcases finite_ncard_subset_le hsub_ψ' hQ_roots.1 hQ_roots.2 with ⟨hψ'f, hψ'c⟩
        rcases rolle_zeros_le_succ hUconv (fun w hw => (hdψ w hw).1) hψ'f hψ'c with ⟨hψf, hψc⟩
        rcases finite_ncard_subset_le hZ'_sub_U hψf hψc with ⟨hH'f, hH'c⟩
        exact rolle_zeros_le_succ Set.ordConnected_Ioo hdH₁ hH'f hH'c
      have hc_ne : -(B / A) ≠ 0 := neg_ne_zero.mpr (div_ne_zero h.hB h.hA)
      -- Phase 4: classify the connected components of `U` by roots of `L₁` and `L₂` in `(0, 1)`.
      by_cases hL₁_root : ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, L₁ r₁ = 0
      · by_cases hL₂_root : ∃ r₂ ∈ Set.Ioo (0 : ℝ) 1, L₂ r₂ = 0
        · obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hr₁_eq⟩ := hL₁_root
          obtain ⟨r₂, ⟨hr₂0, hr₂1⟩, hr₂_eq⟩ := hL₂_root
          have hs₁_ne : s₁ ≠ 0 := fun h0 => by
            have hp₁0 : p₁ = 0 := by
              dsimp only [L₁] at hr₁_eq
              rw [h0] at hr₁_eq
              linarith
            have hq₁0 : q₁ = 0 := by
              dsimp only [s₁] at h0
              linarith
            exact h.hpq₁.elim (· hp₁0) (· hq₁0)
          have hs₂_ne : s₂ ≠ 0 := fun h0 => by
            have hp₂0 : p₂ = 0 := by
              dsimp only [L₂] at hr₂_eq
              rw [h0] at hr₂_eq
              linarith
            have hq₂0 : q₂ = 0 := by
              dsimp only [s₂] at h0
              linarith
            exact h.hpq₂.elim (· hp₂0) (· hq₂0)
          have hs₁_lt : s₁ < 0 := lt_of_le_of_ne h.hs₁ hs₁_ne
          have hs₂_gt : 0 < s₂ := lt_of_le_of_ne h.hs₂ hs₂_ne.symm
          have hp₁_eq : p₁ = s₁ * r₁ := by
            dsimp only [L₁] at hr₁_eq
            linarith
          have hp₂_eq : p₂ = s₂ * r₂ := by
            dsimp only [L₂] at hr₂_eq
            linarith
          have hq₁_eq : q₁ = s₁ * (1 - r₁) := by
            dsimp only [s₁] at hp₁_eq ⊢
            linarith
          have hq₂_eq : q₂ = s₂ * (1 - r₂) := by
            dsimp only [s₂] at hp₂_eq ⊢
            linarith
          have hr_ne : r₁ ≠ r₂ := fun heq => hΔ (by
            dsimp only [Δ]
            rw [hp₁_eq, hp₂_eq, hq₁_eq, hq₂_eq, heq]
            ring)
          have hL₁_fac : ∀ w : ℝ, L₁ w = s₁ * (r₁ - w) := fun w => by
            dsimp only [L₁]
            rw [hp₁_eq]
            ring
          have hL₂_fac : ∀ w : ℝ, L₂ w = s₂ * (r₂ - w) := fun w => by
            dsimp only [L₂]
            rw [hp₂_eq]
            ring
          have hU_fac : U = {w : ℝ | 0 < w ∧ w < 1 ∧
              0 < -(B / A) * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w))} := by
            ext w
            change 0 < w ∧ w < 1 ∧ 0 < -(B / A) * L₁ w * L₂ w ↔ _
            rw [hL₁_fac, hL₂_fac]
            rfl
          have hκ_ne : -(B / A) * s₁ * s₂ ≠ 0 := mul_ne_zero (mul_ne_zero hc_ne hs₁_ne) hs₂_ne
          rcases lt_or_gt_of_ne hκ_ne with hκ_neg | hκ_pos
          · have hU_eq : U = Set.Ioo (min r₁ r₂) (max r₁ r₂) :=
              hU_fac.trans (pos_prod_two_roots_neg hr₁0 hr₁1 hr₂0 hr₂1 hκ_neg)
            exact h_of_U_conv (hU_eq ▸ Set.ordConnected_Ioo)
          · obtain ⟨hI₁_sub, hI₂_sub, hU_sub⟩ := pos_prod_two_roots_pos hr₁0 hr₁1 hκ_pos
            rw [← hU_fac] at hI₁_sub hI₂_sub hU_sub
            rcases cubic_two_intervals_bound hs₁_lt hs₂_gt hr₂0 hr₂1 hr_ne ψ ψ'
              (fun w hw => by
                have hd := hdψ w (hI₁_sub hw)
                dsimp only [Q] at hd
                rw [hp₁_eq, hp₂_eq, hq₁_eq, hq₂_eq] at hd
                exact hd)
              (fun w hw => by
                have hd := hdψ w (hI₂_sub hw)
                dsimp only [Q] at hd
                rw [hp₁_eq, hp₂_eq, hq₁_eq, hq₂_eq] at hd
                exact hd) with ⟨htwof, htwoc⟩
            have hsub_tot : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁' w = 0} ⊆
                {w ∈ Set.Ioo 0 (min r₁ r₂) | ψ w = 0} ∪
                  {w ∈ Set.Ioo (max r₁ r₂) 1 | ψ w = 0} := fun w hw => by
              rcases hZ'_sub_U hw with ⟨hwU, hψ0⟩
              exact (hU_sub hwU).imp (fun h1 => ⟨h1, hψ0⟩) (fun h2 => ⟨h2, hψ0⟩)
            rcases finite_ncard_subset_le hsub_tot htwof htwoc with ⟨hH'f, hH'c⟩
            exact rolle_zeros_le_succ Set.ordConnected_Ioo hdH₁ hH'f hH'c
        · obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hr₁_eq⟩ := hL₁_root
          have hp₁_or : p₁ ≠ 0 ∨ s₁ ≠ 0 := by
            by_contra! h0
            refine h.hpq₁.elim (· h0.1) fun hq => hq ?_
            dsimp only [s₁] at h0
            linarith [h0.1, h0.2]
          exact h_of_U_conv (ordConnected_posProd_of_one_root hc_ne hr₁0 hr₁1 hr₁_eq hp₁_or
            fun t ht h0 => hL₂_root ⟨t, ht, h0⟩)
      · by_cases hL₂_root : ∃ r₂ ∈ Set.Ioo (0 : ℝ) 1, L₂ r₂ = 0
        · obtain ⟨r₂, ⟨hr₂0, hr₂1⟩, hr₂_eq⟩ := hL₂_root
          have hp₂_or : p₂ ≠ 0 ∨ s₂ ≠ 0 := by
            by_contra! h0
            refine h.hpq₂.elim (· h0.1) fun hq => hq ?_
            dsimp only [s₂] at h0
            linarith [h0.1, h0.2]
          have hU_swap : U = posProdDomain (-(B / A)) p₂ s₂ p₁ s₁ := by
            ext w
            simp only [U, posProdDomain, Set.mem_ofPred_eq, mul_right_comm]
          exact h_of_U_conv (hU_swap ▸ ordConnected_posProd_of_one_root hc_ne hr₂0 hr₂1 hr₂_eq
            hp₂_or fun t ht h0 => hL₁_root ⟨t, ht, h0⟩)
        · have hU_sub_ioo : U ⊆ Set.Ioo 0 1 := fun _ ⟨h0, h1, _⟩ => ⟨h0, h1⟩
          have hU_eq : U = U ∩ Set.Ioo 0 1 := (Set.inter_eq_left.mpr hU_sub_ioo).symm
          exact h_of_U_conv (hU_eq ▸ ordConnected_posProd_inter hc_ne subset_rfl
            Set.ordConnected_Ioo
            (fun t ht h0 => hL₁_root ⟨t, ht, h0⟩)
            (fun t ht h0 => hL₂_root ⟨t, ht, h0⟩))

/-- Sharp `≤ 5` Beta-trinomial zero bound on `(0, 1)`: every identically-nonzero 3-term linear
combination `∑ i, c i * w ^ (a i) * (1 - w) ^ (b i)` on `(0, 1)` with arbitrary real exponents
`a i, b i ∈ ℝ` has at most `5` zeros in `(0, 1)` (after Li–Rojas–Wang, *Discrete Comput. Geom.*
30 (2003), 379-414; arXiv:math/0212178, Theorem 1 p. 2, Lemma 2 p. 11, pp. 13-16). -/
theorem ncard_zeros_betaTrinomial_le (c a b : Fin 3 → ℝ)
    (hne : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧
      ∑ i : Fin 3, c i * w₀ ^ (a i) * (1 - w₀) ^ (b i) ≠ 0) :
    (betaTrinomialZeros c a b).Finite ∧ (betaTrinomialZeros c a b).ncard ≤ 5 := by
  obtain ⟨σ, hσ01, hσ12⟩ := exists_perm_fin3_mono (fun i => a i + b i)
  let c' := fun i => c (σ i)
  let a' := fun i => a (σ i)
  let b' := fun i => b (σ i)
  have hsum_eq : ∀ w : ℝ, ∑ i : Fin 3, c' i * w ^ (a' i) * (1 - w) ^ (b' i) =
      ∑ i : Fin 3, c i * w ^ (a i) * (1 - w) ^ (b i) := fun w =>
    Equiv.sum_comp σ (fun i => c i * w ^ (a i) * (1 - w) ^ (b i))
  simp_rw [betaTrinomialZeros, ← hsum_eq] at hne ⊢
  have hsum3 : ∀ w : ℝ, ∑ i : Fin 3, c' i * w ^ (a' i) * (1 - w) ^ (b' i) =
      c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
        c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) +
        c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) := fun w => by
    rw [Fin.sum_univ_three]
  simp_rw [hsum3] at hne ⊢
  -- Phase 1: handle vanishing coefficients or colliding exponents via the `≤ 2` binomial bound.
  have htwo_le : ∀ (d₀ u₀ v₀ d₁ u₁ v₁ : ℝ),
      (∀ w, c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) + c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) +
          c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) =
        d₀ * w ^ u₀ * (1 - w) ^ v₀ + d₁ * w ^ u₁ * (1 - w) ^ v₁) →
      {w : ℝ | 0 < w ∧ w < 1 ∧ c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
          c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) +
          c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) = 0}.Finite ∧
        {w : ℝ | 0 < w ∧ w < 1 ∧ c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
          c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) +
          c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) = 0}.ncard ≤ 5 :=
    fun d₀ u₀ v₀ d₁ u₁ v₁ hcomb => by
      simp_rw [hcomb] at hne ⊢
      rcases ncard_zeros_betaTwoTerms_le d₀ u₀ v₀ d₁ u₁ v₁ hne with ⟨hf, hc⟩
      exact ⟨hf, by omega⟩
  by_cases hc0 : c' 0 = 0
  · exact htwo_le (c' 1) (a' 1) (b' 1) (c' 2) (a' 2) (b' 2) fun w => by simp [hc0]
  by_cases hc1 : c' 1 = 0
  · exact htwo_le (c' 0) (a' 0) (b' 0) (c' 2) (a' 2) (b' 2) fun w => by simp [hc1]
  by_cases hc2 : c' 2 = 0
  · exact htwo_le (c' 0) (a' 0) (b' 0) (c' 1) (a' 1) (b' 1) fun w => by simp [hc2]
  by_cases heq01 : a' 0 = a' 1 ∧ b' 0 = b' 1
  · exact htwo_le (c' 0 + c' 1) (a' 1) (b' 1) (c' 2) (a' 2) (b' 2) fun w => by
      rw [heq01.1, heq01.2]
      ring
  by_cases heq12 : a' 2 = a' 1 ∧ b' 2 = b' 1
  · exact htwo_le (c' 0) (a' 0) (b' 0) (c' 1 + c' 2) (a' 1) (b' 1) fun w => by
      rw [heq12.1, heq12.2]
      ring
  by_cases heq02 : a' 2 = a' 0 ∧ b' 2 = b' 0
  · exact htwo_le (c' 0 + c' 2) (a' 0) (b' 0) (c' 1) (a' 1) (b' 1) fun w => by
      rw [heq02.1, heq02.2]
      ring
  -- Phase 2: divide by the middle-degree term and apply the normalized `≤ 5` theorem.
  let A := c' 0 / c' 1
  let B := c' 2 / c' 1
  let p₁ := a' 0 - a' 1
  let q₁ := b' 0 - b' 1
  let p₂ := a' 2 - a' 1
  let q₂ := b' 2 - b' 1
  have hfac : ∀ w : ℝ, 0 < w → w < 1 →
      c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
        c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) + c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) =
        c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) *
          (1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂) := by
    intro w hw0 hw1
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hp1 : w ^ (a' 1) * w ^ p₁ = w ^ (a' 0) := by
      rw [← Real.rpow_add hw0, add_sub_cancel]
    have hq1 : (1 - w) ^ (b' 1) * (1 - w) ^ q₁ = (1 - w) ^ (b' 0) := by
      rw [← Real.rpow_add h1w, add_sub_cancel]
    have hp2 : w ^ (a' 1) * w ^ p₂ = w ^ (a' 2) := by
      rw [← Real.rpow_add hw0, add_sub_cancel]
    have hq2 : (1 - w) ^ (b' 1) * (1 - w) ^ q₂ = (1 - w) ^ (b' 2) := by
      rw [← Real.rpow_add h1w, add_sub_cancel]
    have hcA : c' 1 * A = c' 0 := mul_div_cancel₀ _ hc1
    have hcB : c' 1 * B = c' 2 := mul_div_cancel₀ _ hc1
    calc
      c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
          c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) + c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2)
          = (c' 1 * A) * (w ^ (a' 1) * w ^ p₁) * ((1 - w) ^ (b' 1) * (1 - w) ^ q₁) +
            c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) +
            (c' 1 * B) * (w ^ (a' 1) * w ^ p₂) * ((1 - w) ^ (b' 1) * (1 - w) ^ q₂) := by
        rw [hcA, hcB, hp1, hq1, hp2, hq2]
      _ = c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) *
          (1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂) := by ring
  obtain ⟨w₀, hw₀0, hw₀1, hw₀ne⟩ := hne
  have hnorm_hyp : NormalizedBetaHyp A B p₁ q₁ p₂ q₂ :=
    { hA := div_ne_zero hc0 hc1
      hB := div_ne_zero hc2 hc1
      hpq₁ := by
        by_contra! h0
        exact heq01 ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
      hpq₂ := by
        by_contra! h0
        exact heq12 ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
      hpq₁₂ := by
        by_contra! h0
        refine heq02 ⟨?_, ?_⟩
        · dsimp only [p₁, p₂] at h0
          linarith [h0.1]
        · dsimp only [q₁, q₂] at h0
          linarith [h0.2]
      hs₁ := by
        dsimp only [p₁, q₁, a', b']
        linarith [hσ01]
      hs₂ := by
        dsimp only [p₂, q₂, a', b']
        linarith [hσ12]
      hne := ⟨w₀, hw₀0, hw₀1, fun h0 => hw₀ne (by rw [hfac w₀ hw₀0 hw₀1, h0, mul_zero])⟩ }
  rcases ncard_zeros_normalizedBetaTrinomial_le hnorm_hyp with ⟨hnf, hnc⟩
  refine finite_ncard_subset_le ?_ hnf hnc
  rintro w ⟨hw0, hw1, hz⟩
  rw [hfac w hw0 hw1, mul_eq_zero] at hz
  have hmid_ne : c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc1 (Real.rpow_pos_of_pos hw0 _).ne')
      (Real.rpow_pos_of_pos (sub_pos.mpr hw1) _).ne'
  exact ⟨⟨hw0, hw1⟩, hz.resolve_left hmid_ne⟩

end NormalizedBetaTrinomial

end Cslib.ForMathlib.MvPolynomial

end
