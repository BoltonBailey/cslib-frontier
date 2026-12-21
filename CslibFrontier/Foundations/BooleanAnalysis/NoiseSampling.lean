/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.Data.Finset.ExpectPi

/-!
# Product-sampling characterization of noise stability

Suppose each coordinate `i` of two bit strings `x, y : ι → Bool` is generated independently from a
uniformly random sample `π i` in a finite nonempty type `α` via `x i = u (π i)` and
`y i = v (π i)`. If the signs `signVal (u a)` and `signVal (v a)` each have mean zero and their
product averages to `ρ`, then for every `F : (ι → Bool) → ℝ` the expectation of `F x * F y` over a
uniformly random `π : ι → α` equals the noise stability `Stab_ρ[F]`
(`BitString.expect_mul_comp_eq_noiseStability`).

The proof expands `F` in the Fourier basis and factors the expectation of `χ_S(x) χ_T(y)` across
coordinates (`Cslib.ForMathlib.Fintype.prod_expect`): coordinates outside `S ∪ T` contribute `1`,
coordinates in
the symmetric difference contribute `0`, and coordinates in `S ∩ T` contribute `ρ`, leaving
`∑_S ρ ^ |S| F̂(S) ^ 2 = Stab_ρ[F]`.

## Main results

* `Cslib.BitString.expect_mul_comp_eq_noiseStability`: product-sampling characterization of noise
  stability from independent mean-zero coordinate pairs with correlation `ρ`.
-/

public section

namespace Cslib.BitString

open Finset
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Product-sampling characterization of noise stability**: two strings whose coordinate pairs
`(u (π i), v (π i))` are independent draws, for a uniform `π i : α`, with mean-zero signs of
correlation `ρ`, correlate `F` with itself by `Stab_ρ[F]`. -/
theorem expect_mul_comp_eq_noiseStability {α : Type*} [Fintype α] [Nonempty α]
    (u v : α → Bool) {ρ : ℝ} (hu : 𝔼 a, signVal (u a) = 0) (hv : 𝔼 a, signVal (v a) = 0)
    (huv : 𝔼 a, signVal (u a) * signVal (v a) = ρ) (F : (ι → Bool) → ℝ) :
    𝔼 π : ι → α, F (fun i => u (π i)) * F (fun i => v (π i)) = noiseStability ρ F := by
  -- the characters at the two strings are orthogonal across different sets
  have hchi (S T : Finset ι) :
      𝔼 π : ι → α, chi ℝ S (fun i => u (π i)) * chi ℝ T (fun i => v (π i)) =
        if S = T then ρ ^ #S else 0 := by
    have hfac (π : ι → α) : chi ℝ S (fun i => u (π i)) * chi ℝ T (fun i => v (π i)) =
        ∏ i, ((if i ∈ S then signVal (u (π i)) else 1) *
          (if i ∈ T then signVal (v (π i)) else 1)) := by
      rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter,
        chi_eq_prod_signVal, chi_eq_prod_signVal]
    have hcoord (i : ι) : 𝔼 a, (if i ∈ S then signVal (u a) else 1) *
        (if i ∈ T then signVal (v a) else 1) =
          if i ∈ S then (if i ∈ T then ρ else 0) else (if i ∈ T then 0 else 1) := by
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, hu, hv, huv]
    rw [expect_congr rfl fun π _ => hfac π, ← prod_expect (fun i a =>
      (if i ∈ S then signVal (u a) else 1) * (if i ∈ T then signVal (v a) else 1))]
    simp only [hcoord]
    split_ifs with hST
    · subst hST
      calc ∏ i, (if i ∈ S then (if i ∈ S then ρ else 0) else (if i ∈ S then 0 else 1))
          = ∏ i, if i ∈ S then ρ else 1 := prod_congr rfl fun i _ => by split_ifs <;> rfl
        _ = ρ ^ #S := by rw [prod_ite_mem, univ_inter, prod_const]
    · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
        by_contra! h
        exact hST (ext h)
      refine prod_eq_zero (mem_univ i) ?_
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all
  calc 𝔼 π : ι → α, F (fun i => u (π i)) * F (fun i => v (π i))
      = 𝔼 π : ι → α, (∑ S, fourierCoeff F S * chi ℝ S (fun i => u (π i))) *
          ∑ T, fourierCoeff F T * chi ℝ T (fun i => v (π i)) := by
        simp only [sum_fourierCoeff_mul_chi]
    _ = ∑ S, ∑ T, fourierCoeff F S * fourierCoeff F T *
          𝔼 π : ι → α, chi ℝ S (fun i => u (π i)) * chi ℝ T (fun i => v (π i)) := by
        simp only [sum_mul_sum, expect_sum_comm, mul_expect]
        exact sum_congr rfl fun S _ => sum_congr rfl fun T _ =>
          expect_congr rfl fun π _ => by ring
    _ = noiseStability ρ F := by
        simp only [hchi, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, noiseStability_eq_sum]
        exact sum_congr rfl fun S _ => by ring

end Cslib.BitString
