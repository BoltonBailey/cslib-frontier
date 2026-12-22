/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity

/-!
# Sampling one position in every pair

On a Boolean cube with two bits per index, choose one bit per pair uniformly and
independently. Fix the chosen bits to independent uniform values and average a function
over the remaining subcube. For functions valued in `[0,1]`, the second moment of this
average is at most the original mean raised to the power `4/3`.

This original sampling bound uses the Fourier formula for restrictions. Each Fourier
set survives with probability at most `2^(-|S|)`, since it must prescribe consistent
choices in all pairs it meets. This bounds the second moment by noise stability at
correlation `1/2`, so hypercontractivity applies.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The selector `s` names one bit position in each pair. -/
@[expose] def selected (s : ι → Bool) : Finset (ι × Bool) := {p | p.2 = s p.1}

variable [DecidableEq ι]

private theorem prob_subset_selected_le (S : Finset (ι × Bool)) :
    (𝔼 s : ι → Bool, if S ⊆ selected s then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ #S := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_bool]
  let T : Finset (ι → Bool) := {s : ι → Bool | S ⊆ selected s}
  by_cases h : T.Nonempty
  · let J := S.image Prod.fst
    have hs (s) (hs : s ∈ T) {x : ι × Bool} (hx : x ∈ S) : x.2 = s x.1 :=
      (mem_filter.mp ((mem_filter.mp hs).2 hx)).2
    obtain ⟨s, hs'⟩ := h
    have he : #J = #S := by
      apply card_image_of_injOn
      exact fun x hx y hy e =>
        Prod.ext e ((hs s hs' hx).trans ((congrArg s e).trans (hs s hs' hy).symm))
    have hb : #T ≤ 2 ^ (Fintype.card ι - #S) := by
      calc
        _ ≤ #{t : ι → Bool | ∀ i ∈ J, t i = s i} := by
          refine card_le_card fun t ht => mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
          exact (hs t ht hx).symm.trans (hs s hs' hx)
        _ = _ := by
          rw [Cslib.ForMathlib.Fintype.card_filter_forall_mem_eq, Fintype.card_bool, card_compl, he]
    have hle : #S ≤ Fintype.card ι := he ▸ card_le_univ J
    rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right (2 ^ #S) hb).trans_eq (by
      rw [← pow_add, Nat.sub_add_cancel hle])
  · have he : #T = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    rw [he, Nat.cast_zero, zero_div]
    positivity

/-- A random set of fixed coordinates has a hypercontractive second-moment
bound whenever the probability of containing each `S` is at most `ρ ^ #S`.
The coordinates within a sample need not be independent. -/
theorem expect_sq_subcubeAverage_le {Ω : Type*} [Fintype Ω] (fixed : Ω → Finset ι)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hfixed : ∀ S, (𝔼 s, if S ⊆ fixed s then (1 : ℝ) else 0) ≤ ρ ^ #S)
    (f : (ι → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (𝔼 s, 𝔼 x, (𝔼 z, f ((fixed s).piecewise x z)) ^ 2) ≤
      (𝔼 x, f x) ^ (2 / (1 + ρ)) := by
  calc
    _ ≤ noiseStability ρ f := by
      simp only [expect_sq_eq_sum_fourierCoeff_sq (ι := ι), fourierCoeff_expect_piecewise,
        expect_sum_comm, noiseStability_eq_sum]
      refine sum_le_sum fun S _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hfixed S) (sq_nonneg (fourierCoeff f S)))
      rw [expect_mul]
      exact expect_le_expect fun s _ => by split_ifs <;> simp
    _ ≤ lpNorm (1 + ρ) f ^ 2 := noiseStability_le_lpNorm_sq hρ hρ' _
    _ ≤ _ := by
      rw [lpNorm_of_nonneg _ fun x => (hf x).1, ← Real.rpow_mul_natCast (by
        exact expect_nonneg fun x _ => Real.rpow_nonneg (hf x).1 _),
        show ((1 + ρ)⁻¹ * ↑(2 : ℕ)) = 2 / (1 + ρ) by norm_num [div_eq_mul_inv, mul_comm]]
      exact Real.rpow_le_rpow (expect_nonneg fun x _ => Real.rpow_nonneg (hf x).1 _)
        (expect_le_expect fun x _ => Real.rpow_le_self_of_le_one (hf x).1 (hf x).2
          (le_add_of_nonneg_right hρ)) (by positivity)

/-- Sampling one bit from each pair and averaging the rest has second moment
bounded by the `4/3` power of the mean for functions valued in the unit interval. -/
theorem expect_sq_pairAverage_le (f : (ι × Bool → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (𝔼 s : ι → Bool, 𝔼 x : ι × Bool → Bool,
      (𝔼 z, f ((selected s).piecewise x z)) ^ 2) ≤ (𝔼 x, f x) ^ (4 / 3 : ℝ) := by
  rw [show (4 / 3 : ℝ) = 2 / (1 + 1 / 2) by norm_num]
  exact expect_sq_subcubeAverage_le selected (by norm_num) (by norm_num)
    prob_subset_selected_le f hf

end Cslib.Communication.Lifting
