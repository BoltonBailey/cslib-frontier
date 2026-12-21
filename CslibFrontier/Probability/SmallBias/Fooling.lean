/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
public import CslibFrontier.Foundations.Data.BitString.Parity.Complete
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Probability.Fooling
import CslibFrontier.Probability.SmallBias.DeterministicPRG
import CslibFrontier.Foundations.Data.BitString.Weight.ZeroExtend
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.RealLog

/-!
# Low-degree, linear-subspace, and weight-matching fooling bounds

This module proves Fourier and weight-distribution fooling bounds on the Boolean cube using
`Cslib.BitString.Fools`, `Finset.dens`, `Cslib.BitString.IsSmallBias`,
`Cslib.BitString.IsKWiseSmallBias`, `Cslib.BooleanFunction.IsSymmetric`, and
`Cslib.Crypto.PRG.Generator`:

1. **Variance-sharpened `d`-wise `ε`-bias fooling of low-degree Boolean functions:**
   Every `d`-wise `ε`-biased distribution `D` on `ι → Bool` fools any Boolean predicate `P` whose
   `{0, 1}` indicator has real Fourier degree at most `d` within
   `√(M_d · μ (1 - μ)) · ε ≤ (√M_d / 2) · ε`, where `M_d = nonemptyLowCardCount ι d` counts the
   nonempty subsets of `ι` of size at most `d` and `μ = dens {x | P x = true}`
   (`Cslib.BitString.kWiseSmallBias_fools_lowDegree`). Whenever `P` vanishes on `D.support`,
   solving `μ ≤ √(M_d · μ (1 - μ)) · ε` caps the density at
   `μ ≤ M_d ε² / (1 + M_d ε²)` (`Cslib.BitString.dens_le_of_isKWiseSmallBias_lowDegree`).
2. **Rank-free affine-subspace and linear-form small-bias fooling:**
   Because `inAffineSubspace A b` has Fourier spectral norm at most `1`
   (`Cslib.BitString.sum_abs_fourierCoeff_inAffineSubspace_le_one`), every `ε`-biased distribution
   `ε`-fools `inAffineSubspace A b` (`Cslib.BitString.smallBias_fools_inAffineSubspace`). More
   generally, any Boolean predicate factoring through `|κ|` parity forms `parityOn (A j)`—with no
   linear-independence assumption on `A`—is fooled within `(√(2 ^ |κ| - 1) / 2) · ε`
   (`Cslib.BitString.smallBias_fools_factorsThroughLinearForms`), since dependent combinations with
   empty XOR support cancel between `D` and the uniform distribution.
3. **Explicit `m`-wise independent and sparse weight-matching generators:**
   `evenParityGen m` appends the overall parity bit to an `m`-bit seed, achieving image size `2 ^ m`
   and exact `m`-wise independence (`Cslib.BitString.isKWiseIndependent_outputDist_evenParityGen`),
   while `prefixWeightGen N` maps `x` to the prefix indicator of length `weight x`, achieving image
   size `N + 1` and exact binomial weight law so that it `0`-fools every symmetric Boolean function
   (`Cslib.BitString.prefixWeightGen_fools_isSymmetric`).

## Main definitions

* `Cslib.BitString.nonemptyLowCardCount`: number of nonempty subsets of `ι` of size at most `d`.
* `Cslib.BitString.FactorsThroughLinearForms`: Boolean functions factoring through a finite family
  of parity forms `parityOn (A j)`.
* `Cslib.BitString.evenParityGen`: generator appending the parity bit to a seed in `BitString m`.
* `Cslib.BitString.prefixWeightGen`: sparse `(N + 1)`-image generator preserving Hamming weight.

## Main results

* `Cslib.BitString.advantage_pure_le_iff_fools`: deterministic PRG advantage is bounded by `ε` if
  and only if `G.outputDist` `ε`-fools `bitVal ℝ (P ·)`.
* `Cslib.BitString.fools_bitVal_not_iff`: `Fools` on `{0, 1}` indicators is invariant under Boolean
  negation.
* `Cslib.BitString.kWiseSmallBias_fools_lowDegree`: variance-sharpened and uniform `d`-wise
  `ε`-bias fooling bounds for degree-`≤ d` Boolean functions.
* `Cslib.BitString.dens_le_of_isKWiseSmallBias_lowDegree`: `M_d ε² / (1 + M_d ε²)` density bound
  for degree-`≤ d` Boolean functions avoiding the support of a `d`-wise `ε`-biased distribution.
* `Cslib.BitString.smallBias_fools_inAffineSubspace`: `ε`-biased distributions `ε`-fool affine
  subspace indicators.
* `Cslib.BitString.smallBias_fools_factorsThroughLinearForms`: rank-free `(√(2 ^ |κ| - 1) / 2) · ε`
  small-bias fooling of functions of `|κ|` parity forms.
* `Cslib.BitString.card_image_evenParityGen`,
  `Cslib.BitString.parity_evenParityGen`,
  `Cslib.BitString.isKWiseIndependent_outputDist_evenParityGen`: `evenParityGen m` has `2 ^ m`
  outputs, all of even parity, and `m`-wise independent output distribution.
* `Cslib.BitString.card_image_prefixWeightGen`,
  `Cslib.BitString.map_weight_outputDist_prefixWeightGen`,
  `Cslib.BitString.fools_isSymmetric_of_map_weight_eq`,
  `Cslib.BitString.prefixWeightGen_fools_isSymmetric`: `prefixWeightGen N` has `N + 1` outputs,
  matches the uniform weight distribution, and `0`-fools every symmetric Boolean function.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [J. Naor, M. Naor, *Small-bias probability spaces: efficient constructions and
  applications*][NaorNaor1993]
* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Cslib.Probability
open scoped BigOperators

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem dens_filter_eq_expect_bitVal (P : (ι → Bool) → Bool) :
    (dens ({x : ι → Bool | P x = true} : Finset (ι → Bool)) : ℝ) =
      𝔼 x : ι → Bool, bitVal ℝ (P x) := by
  rw [nnratCast_dens, Fintype.expect_eq_sum_div_card, card_filter, Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun x _ => by cases P x <;> simp only [bitVal_true, bitVal_false,
     ↓reduceIte, Bool.false_eq_true, Nat.cast_one, Nat.cast_zero]

private theorem dens_filter_le_one (P : (ι → Bool) → Bool) :
    (dens ({x : ι → Bool | P x = true} : Finset (ι → Bool)) : ℝ) ≤ 1 := by
  rw [nnratCast_dens, div_le_one (by positivity)]
  exact_mod_cast (card_filter_le (univ : Finset (ι → Bool)) _).trans_eq card_univ

/-- Bounding the advantage of a deterministic test `P` against `G` by `ε` is equivalent to
`G.outputDist` `ε`-fooling `x ↦ bitVal ℝ (P x)`. -/
theorem advantage_pure_le_iff_fools {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (G : Crypto.PRG.Generator Seed (ι → Bool)) (P : (ι → Bool) → Bool) (ε : ℝ) :
    G.advantage (fun x => PMF.pure (P x)) ≤ ε ↔
      Fools G.outputDist ε (fun x => bitVal ℝ (P x)) := by
  have hreal : (G.realExperiment (fun x => PMF.pure (P x)) true).toReal =
      ∑ x : ι → Bool, (G.outputDist x).toReal * bitVal ℝ (P x) := by
    rw [Crypto.PRG.Generator.toReal_realExperiment_pure, nnratCast_dens,
      Crypto.PRG.Generator.outputDist, Crypto.PRG.Generator.coe_mk,
      Cslib.Probability.PMF.sum_uniformOfFintype_map_mul, Fintype.expect_eq_sum_div_card,
      card_filter, Nat.cast_sum]
    congr 1
    exact sum_congr rfl fun s _ => by cases P (G s) <;> simp only [bitVal_true, bitVal_false,
      ↓reduceIte, Bool.false_eq_true, Nat.cast_one, Nat.cast_zero]
  rw [Crypto.PRG.Generator.advantage, hreal, Crypto.PRG.Generator.toReal_idealExperiment_pure,
    dens_filter_eq_expect_bitVal, Fools]

/-- `Fools` on `{0, 1}`-valued Boolean indicators is invariant under negating the predicate. -/
theorem fools_bitVal_not_iff {D : PMF (ι → Bool)} {ε : ℝ} (P : (ι → Bool) → Bool) :
    Fools D ε (fun x => bitVal ℝ (!P x)) ↔ Fools D ε (fun x => bitVal ℝ (P x)) := by
  have hne : (univ : Finset (ι → Bool)).Nonempty := univ_nonempty
  simp only [Fools, bitVal_not, Cslib.Probability.PMF.sum_toReal_mul_one_sub,
    expect_sub_distrib, expect_const hne]
  rw [show (1 - ∑ x, (D x).toReal * bitVal ℝ (P x)) - (1 - 𝔼 x, bitVal ℝ (P x)) =
      -(∑ x, (D x).toReal * bitVal ℝ (P x) - 𝔼 x, bitVal ℝ (P x)) by ring, abs_neg]

/-- Number of nonempty subsets of `ι` of cardinality at most `d`. -/
@[expose] def nonemptyLowCardCount (ι : Type*) [Fintype ι] (d : ℕ) : ℕ :=
  #(univ.filter fun S : Finset ι => S.Nonempty ∧ #S ≤ d)

private theorem sum_fourierCoeff_sq_erase_empty (P : (ι → Bool) → Bool) :
    ∑ S ∈ (univ : Finset (Finset ι)).erase ∅,
      fourierCoeff (fun x => bitVal ℝ (P x)) S ^ 2 =
        (dens ({x | P x = true} : Finset (ι → Bool)) : ℝ) *
          (1 - (dens ({x | P x = true} : Finset (ι → Bool)) : ℝ)) := by
  set F : (ι → Bool) → ℝ := fun x => bitVal ℝ (P x)
  set μ : ℝ := (dens ({x | P x = true} : Finset (ι → Bool)) : ℝ)
  have hμ : μ = 𝔼 x : ι → Bool, F x := dens_filter_eq_expect_bitVal P
  have hsq : ∑ S : Finset ι, fourierCoeff F S ^ 2 = μ := by
    have hmul : (𝔼 x : ι → Bool, F x * F x) = μ := by
      rw [hμ]
      refine expect_congr rfl fun x _ => ?_
      change bitVal ℝ (P x) * bitVal ℝ (P x) = bitVal ℝ (P x)
      cases P x <;> simp only [bitVal_true, bitVal_false, mul_one, mul_zero]
    simpa only [sq] using (expect_mul_eq_sum_fourierCoeff_mul F F).symm.trans hmul
  rw [← add_sum_erase _ _ (mem_univ ∅), fourierCoeff_empty, ← hμ] at hsq
  linarith

private theorem sq_sum_abs_fourierCoeff_le_card_mul_dens {α : Type*} [Fintype α] [DecidableEq α]
    (Supp : Finset (Finset α)) (hsub : Supp ⊆ (univ : Finset (Finset α)).erase ∅)
    (P : (α → Bool) → Bool) :
    (∑ S ∈ Supp, |fourierCoeff (fun x => bitVal ℝ (P x)) S|) ^ 2 ≤
      (#Supp : ℝ) * ((dens ({x | P x = true} : Finset (α → Bool)) : ℝ) *
        (1 - (dens ({x | P x = true} : Finset (α → Bool)) : ℝ))) := by
  have h1 := sum_mul_sq_le_sq_mul_sq Supp (fun _ => (1 : ℝ))
    (fun S => |fourierCoeff (fun x => bitVal ℝ (P x)) S|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← sum_fourierCoeff_sq_erase_empty P]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

private theorem fools_le_sqrt_card_support {D : PMF (ι → Bool)} {P : (ι → Bool) → Bool} {ε : ℝ}
    (hε : 0 ≤ ε) (Supp : Finset (Finset ι)) (hNE : ∀ S ∈ Supp, S.Nonempty)
    (hZero : ∀ S : Finset ι, S.Nonempty → S ∉ Supp →
      fourierCoeff (fun x => bitVal ℝ (P x)) S = 0)
    (hBias : ∀ S ∈ Supp, |bias D S| ≤ ε) :
    Fools D
      (Real.sqrt ((#Supp : ℝ) * ((dens ({x | P x = true} : Finset (ι → Bool)) : ℝ) *
        (1 - (dens ({x | P x = true} : Finset (ι → Bool)) : ℝ)))) * ε)
      (fun x => bitVal ℝ (P x)) := by
  set F : (ι → Bool) → ℝ := fun x => bitVal ℝ (P x)
  have hsub : Supp ⊆ (univ : Finset (Finset ι)).erase ∅ := fun S hS =>
    mem_erase.2 ⟨(hNE S hS).ne_empty, mem_univ S⟩
  have hdiff : (∑ x, (D x).toReal * F x) - 𝔼 x, F x =
      ∑ S ∈ Supp, fourierCoeff F S * bias D S := by
    rw [sum_mul_eq_sum_fourierCoeff_mul_bias, ← add_sum_erase _ _ (mem_univ ∅),
      bias_empty, mul_one, fourierCoeff_empty, add_sub_cancel_left]
    symm
    refine sum_subset hsub fun S hSe hSn => ?_
    rw [hZero S (ne_empty_iff_nonempty.1 (mem_erase.1 hSe).1) hSn, zero_mul]
  have habs : |(∑ x, (D x).toReal * F x) - 𝔼 x, F x| ≤
      (∑ S ∈ Supp, |fourierCoeff F S|) * ε := by
    rw [hdiff, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hBias S hS) (abs_nonneg _))
  exact habs.trans (mul_le_mul_of_nonneg_right
    (Real.le_sqrt_of_sq_le (sq_sum_abs_fourierCoeff_le_card_mul_dens Supp hsub P)) hε)

private theorem sqrt_mul_var_le_half (M : ℝ) (hM : 0 ≤ M) (P : (ι → Bool) → Bool) :
    Real.sqrt (M * ((dens ({x | P x = true} : Finset (ι → Bool)) : ℝ) *
      (1 - (dens ({x | P x = true} : Finset (ι → Bool)) : ℝ)))) ≤ Real.sqrt M / 2 := by
  set μ : ℝ := (dens ({x | P x = true} : Finset (ι → Bool)) : ℝ)
  have hvar : μ * (1 - μ) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (μ - 1 / 2)]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvar hM)).trans_eq ?_
  rcases hM.eq_or_lt with rfl | hM0
  · simp only [zero_mul, Real.sqrt_zero, zero_div]
  · real_log

/-- **Bounded-degree small-bias fooling:** any `d`-wise `ε`-biased distribution fools every
Boolean function of real Fourier degree at most `d` within variance-sharpened error
`√(M_d · μ (1 - μ)) · ε` and uniform error `(√M_d / 2) · ε`, where `M_d = nonemptyLowCardCount ι d`
and `μ = dens {x | P x = true}`. -/
theorem kWiseSmallBias_fools_lowDegree {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {D : PMF (ι → Bool)}
    {P : (ι → Bool) → Bool} (hD : IsKWiseSmallBias d ε D)
    (hdeg : (fun x => bitVal ℝ (P x)) ∈ lowDegree ℝ ι d) :
    Fools D
        (Real.sqrt ((nonemptyLowCardCount ι d : ℝ) *
          ((dens ({x | P x = true} : Finset (ι → Bool)) : ℝ) *
            (1 - (dens ({x | P x = true} : Finset (ι → Bool)) : ℝ)))) * ε)
        (fun x => bitVal ℝ (P x)) ∧
      Fools D (Real.sqrt (nonemptyLowCardCount ι d : ℝ) / 2 * ε)
        (fun x => bitVal ℝ (P x)) := by
  set Supp := (univ : Finset (Finset ι)).filter fun S => S.Nonempty ∧ #S ≤ d
  have h1 := fools_le_sqrt_card_support (P := P) hε Supp
    (fun S hS => (mem_filter.1 hS).2.1)
    (fun S hNE hSn => by
      have hgt : d < #S := by
        by_contra hle
        exact hSn (mem_filter.2 ⟨mem_univ S, hNE, not_lt.1 hle⟩)
      exact mem_lowDegree_iff_fourierCoeff_eq_zero.1 hdeg S hgt)
    (fun S hS => hD S (mem_filter.1 hS).2.1 (mem_filter.1 hS).2.2)
  exact ⟨h1, h1.mono (mul_le_mul_of_nonneg_right
    (sqrt_mul_var_le_half _ (Nat.cast_nonneg _) P) hε)⟩

/-- **Low-degree density cap under `d`-wise `ε`-bias:** any Boolean function `P` of real Fourier
degree at most `d` that vanishes on the support of a `d`-wise `ε`-biased distribution satisfies
`dens {x | P x = true} ≤ M_d ε² / (1 + M_d ε²)`. -/
theorem dens_le_of_isKWiseSmallBias_lowDegree {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {D : PMF (ι → Bool)} {P : (ι → Bool) → Bool}
    (hD : IsKWiseSmallBias d ε D)
    (havoid : ∀ x ∈ D.support, P x = false)
    (hdeg : (fun x => bitVal ℝ (P x)) ∈ lowDegree ℝ ι d) :
    (dens ({x : ι → Bool | P x = true} : Finset (ι → Bool)) : ℝ) ≤
      (nonemptyLowCardCount ι d : ℝ) * ε ^ 2 /
        (1 + (nonemptyLowCardCount ι d : ℝ) * ε ^ 2) := by
  have hsum0 : ∑ x : ι → Bool, (D x).toReal * bitVal ℝ (P x) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ D.support
    · rw [havoid x hx, bitVal_false, mul_zero]
    · rw [PMF.mem_support_iff, not_not] at hx
      rw [hx, ENNReal.toReal_zero, zero_mul]
  set M : ℝ := (nonemptyLowCardCount ι d : ℝ)
  set μ : ℝ := (dens ({x : ι → Bool | P x = true} : Finset (ι → Bool)) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 := dens_filter_le_one P
  have hfools := (kWiseSmallBias_fools_lowDegree hε hD hdeg).1
  rw [Fools, hsum0, ← dens_filter_eq_expect_bitVal, zero_sub, abs_neg, abs_of_nonneg hμ0] at hfools
  have hsq : μ ^ 2 ≤ M * (μ * (1 - μ)) * ε ^ 2 := by
    have hnn : 0 ≤ M * (μ * (1 - μ)) := mul_nonneg hM (mul_nonneg hμ0 (by linarith))
    have hpow := pow_le_pow_left₀ hμ0 hfools 2
    rwa [mul_pow, Real.sq_sqrt hnn] at hpow
  rcases hμ0.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- Every `ε`-biased distribution `ε`-fools every `𝔽₂`-affine subspace indicator, independent of
dimension `|ι|` and the number of parity constraints. -/
theorem smallBias_fools_inAffineSubspace {κ : Type*} [Fintype κ] {ε : ℝ} (hε : 0 ≤ ε)
    {D : PMF (ι → Bool)} (hD : IsSmallBias ε D) (A : κ → Finset ι) (b : κ → Bool) :
    Fools D ε (fun x => bitVal ℝ (inAffineSubspace A b x)) := by
  refine (hD.fools hε _).mono ?_
  calc (∑ S : Finset ι, |fourierCoeff (fun x => bitVal ℝ (inAffineSubspace A b x)) S|) * ε
      ≤ 1 * ε := mul_le_mul_of_nonneg_right (sum_abs_fourierCoeff_inAffineSubspace_le_one A b) hε
    _ = ε := one_mul ε

omit [Fintype ι] [DecidableEq ι] in
/-- A Boolean function `P` factors through a family `A : κ → Finset ι` of linear parity forms when
`P x` depends only on the tuple `j ↦ parityOn (A j) x`. -/
@[expose] def FactorsThroughLinearForms {κ : Type*} (A : κ → Finset ι)
    (P : (ι → Bool) → Bool) : Prop :=
  ∃ g : (κ → Bool) → Bool, ∀ x : ι → Bool, P x = g (fun j => parityOn (A j) x)

/-- Composing a character `χ_T` with a family of parity forms `A : κ → Finset ι` produces the
character on the XOR-support `{x | parityOn T (fun j => decide (x ∈ A j)) = true}`. -/
private theorem chi_comp_parityOn {κ : Type*} (A : κ → Finset ι) (T : Finset κ) (f : ι → Bool) :
    chi ℝ T (fun j => parityOn (A j) f) =
      chi ℝ (univ.filter fun x => parityOn T (fun j => decide (x ∈ A j)) = true) f := by
  rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn]
  congr 1
  rw [parityOn_eq_sum, parityOn_eq_sum]
  calc ∑ j ∈ T, parityOn (A j) f
      = ∑ j ∈ T, ∑ x ∈ A j, f x := sum_congr rfl fun j _ => parityOn_eq_sum (A j) f
    _ = ∑ j ∈ T, ∑ x : ι, (if x ∈ A j then f x else 0) :=
        sum_congr rfl fun j _ => by
          rw [← sum_filter]
          congr 1
          ext x
          simp only [mem_filter, mem_univ, true_and]
    _ = ∑ x : ι, ∑ j ∈ T, (if x ∈ A j then f x else 0) := sum_comm
    _ = ∑ x : ι, (if parityOn T (fun j => decide (x ∈ A j)) = true then f x else 0) := by
        refine sum_congr rfl fun x _ => ?_
        rw [parityOn_eq_sum]
        have hterm : ∀ j ∈ T, (if x ∈ A j then f x else (0 : Bool)) =
            decide (x ∈ A j) * f x := fun j _ => by
          by_cases hx : x ∈ A j <;> cases f x <;>
            simp only [hx, ↓reduceIte, decide_true, decide_false] <;> rfl
        rw [sum_congr rfl hterm, ← sum_mul]
        cases ∑ j ∈ T, decide (x ∈ A j) <;> cases f x <;> decide
    _ = ∑ x ∈ univ.filter fun x => parityOn T (fun j => decide (x ∈ A j)) = true, f x := by
        rw [sum_filter]

/-- **Rank-free linear-form small-bias fooling:** every `ε`-biased distribution fools any Boolean
function factoring through `|κ|` parity forms `A` within `(√(2 ^ |κ| - 1) / 2) · ε`, with no
linear-independence assumption on `A`. -/
theorem smallBias_fools_factorsThroughLinearForms {κ : Type*} [Fintype κ]
    {ε : ℝ} (hε : 0 ≤ ε) {D : PMF (ι → Bool)} (hD : IsSmallBias ε D)
    {A : κ → Finset ι} {P : (ι → Bool) → Bool} (hF : FactorsThroughLinearForms A P) :
    Fools D (Real.sqrt ((2 : ℝ) ^ Fintype.card κ - 1) / 2 * ε)
      (fun x => bitVal ℝ (P x)) := by
  classical
  obtain ⟨g, hg⟩ := hF
  let xorS : Finset κ → Finset ι := fun T =>
    univ.filter fun x => parityOn T (fun j => decide (x ∈ A j)) = true
  set G : (κ → Bool) → ℝ := fun y => bitVal ℝ (g y)
  have hPexp (f : ι → Bool) :
      bitVal ℝ (P f) = ∑ T : Finset κ, fourierCoeff G T * chi ℝ (xorS T) f := by
    have hgG : bitVal ℝ (P f) = G (fun j => parityOn (A j) f) := congrArg (bitVal ℝ) (hg f)
    rw [hgG, ← sum_fourierCoeff_mul_chi G]
    exact sum_congr rfl fun T _ => by rw [chi_comp_parityOn A T f]
  have hacc : ∑ f : ι → Bool, (D f).toReal * bitVal ℝ (P f) =
      ∑ T : Finset κ, fourierCoeff G T * bias D (xorS T) := by
    calc ∑ f : ι → Bool, (D f).toReal * bitVal ℝ (P f)
        = ∑ f : ι → Bool, ∑ T : Finset κ,
            (D f).toReal * (fourierCoeff G T * chi ℝ (xorS T) f) :=
          sum_congr rfl fun f _ => by rw [hPexp f, mul_sum]
      _ = ∑ T : Finset κ, ∑ f : ι → Bool,
            (D f).toReal * (fourierCoeff G T * chi ℝ (xorS T) f) := sum_comm
      _ = ∑ T : Finset κ, fourierCoeff G T * bias D (xorS T) :=
          sum_congr rfl fun T _ => by rw [bias, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hdens : (𝔼 f : ι → Bool, bitVal ℝ (P f)) =
      ∑ T : Finset κ, fourierCoeff G T * (if xorS T = ∅ then 1 else 0) := by
    calc (𝔼 f : ι → Bool, bitVal ℝ (P f))
        = 𝔼 f : ι → Bool, ∑ T : Finset κ, fourierCoeff G T * chi ℝ (xorS T) f :=
          expect_congr rfl fun f _ => hPexp f
      _ = ∑ T : Finset κ, 𝔼 f : ι → Bool, fourierCoeff G T * chi ℝ (xorS T) f :=
          expect_sum_comm _ _ _
      _ = ∑ T : Finset κ, fourierCoeff G T * (if xorS T = ∅ then 1 else 0) :=
          sum_congr rfl fun T _ => by rw [← mul_expect, expect_chi]
  have hxorEmpty : xorS ∅ = ∅ := by
    ext x
    simp only [xorS, mem_filter, mem_univ, true_and, parityOn, filter_empty, card_empty,
      Nat.zero_mod, zero_ne_one, decide_false, Bool.false_eq_true, notMem_empty]
  set Supp := (univ : Finset (Finset κ)).erase ∅
  have hdiff : (∑ f : ι → Bool, (D f).toReal * bitVal ℝ (P f)) - 𝔼 f : ι → Bool, bitVal ℝ (P f) =
      ∑ T ∈ Supp, fourierCoeff G T * (bias D (xorS T) - if xorS T = ∅ then 1 else 0) := by
    rw [hacc, hdens, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ ∅), hxorEmpty, bias_empty]
    simp only [↓reduceIte, sub_self, zero_add]
    exact sum_congr rfl fun T _ => by ring
  have habs : |(∑ f : ι → Bool, (D f).toReal * bitVal ℝ (P f)) - 𝔼 f, bitVal ℝ (P f)| ≤
      (∑ T ∈ Supp, |fourierCoeff G T|) * ε := by
    rw [hdiff, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hne : xorS T = ∅
    · rw [hne, bias_empty]
      simp only [↓reduceIte, sub_self, abs_zero]
      exact hε
    · simp only [hne, ↓reduceIte, sub_zero]
      exact hD (xorS T) (ne_empty_iff_nonempty.1 hne)
  have hcs := sq_sum_abs_fourierCoeff_le_card_mul_dens Supp (Subset.refl _) g
  have hcard : (#Supp : ℝ) = (2 : ℝ) ^ Fintype.card κ - 1 := by
    rw [card_erase_of_mem (mem_univ ∅), card_univ, Fintype.card_finset,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card κ - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hrt : ∑ T ∈ Supp, |fourierCoeff G T| ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card κ - 1) / 2 :=
    (Real.le_sqrt_of_sq_le (hcard ▸ hcs)).trans (sqrt_mul_var_le_half _ hnn g)
  exact habs.trans (mul_le_mul_of_nonneg_right hrt hε)

end Cube

/-! ### Explicit `m`-wise independent and sparse weight-matching generators -/

/-- Canonical `m`-wise independent generator on `BitString (m + 1)` appending the overall parity
bit to an `m`-bit seed: the completion `parityComplete false` to even parity. -/
@[expose] def evenParityGen (m : ℕ) :
    Crypto.PRG.Generator (BitString m) (BitString (m + 1)) :=
  ⟨parityComplete false⟩

/-- `evenParityGen m` has image cardinality `2 ^ m` (half of `BitString (m + 1)`). -/
theorem card_image_evenParityGen (m : ℕ) :
    #(univ.image (evenParityGen m)) = 2 ^ m := by
  have hinj : Function.Injective (evenParityGen m) := fun s₁ s₂ h => by
    funext i
    simpa only [evenParityGen, Crypto.PRG.Generator.coe_mk, parityComplete, Fin.snoc_castSucc]
      using congrFun h i.castSucc
  rw [card_image_of_injective _ hinj, card_univ, BitString.card]

/-- Every output of `evenParityGen m` has even total parity (`parity (m + 1) = false`). -/
@[simp] theorem parity_evenParityGen (m : ℕ) (s : BitString m) :
    parity (m + 1) (evenParityGen m s) = false :=
  parity_parityComplete false s

/-- The output distribution of `evenParityGen m` is `m`-wise independent on `BitString (m + 1)`. -/
theorem isKWiseIndependent_outputDist_evenParityGen (m : ℕ) :
    IsKWiseIndependent m (evenParityGen m).outputDist := by
  intro S hS hSm
  rw [Crypto.PRG.Generator.outputDist, bias_uniformOfFintype_map]
  set S' : Finset (Fin m) := univ.filter fun i => i.castSucc ∈ S
  have hcast (s : BitString m) :
      ∏ j ∈ S.erase (Fin.last m), (-1 : ℝ) ^ (evenParityGen m s j).toNat = chi ℝ S' s := by
    rw [chi]
    symm
    refine prod_nbij (fun i => i.castSucc) (fun i hi => ?_)
      (fun _ _ _ _ h => Fin.castSucc_injective _ h) (fun j hj => ?_) (fun i _ => ?_)
    · rw [mem_filter] at hi
      exact mem_erase.2 ⟨Fin.castSucc_ne_last i, hi.2⟩
    · rw [mem_coe, mem_erase] at hj
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj.1
      exact ⟨i, mem_coe.2 (mem_filter.2 ⟨mem_univ i, hj.2⟩), rfl⟩
    · simp only [evenParityGen, Crypto.PRG.Generator.coe_mk, parityComplete, Fin.snoc_castSucc]
  by_cases hlast : Fin.last m ∈ S
  · have hneC : S'ᶜ.Nonempty := by
      have hneU : S ≠ univ := fun hU => by
        rw [hU, card_univ, Fintype.card_fin] at hSm
        omega
      obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), j ∉ S := by
        by_contra hall
        push Not at hall
        exact hneU (eq_univ_iff_forall.2 hall)
      have hjne : j ≠ Fin.last m := fun heq => hj (heq ▸ hlast)
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hjne
      exact ⟨i, mem_compl.2 (by simp only [S', mem_filter, mem_univ, true_and, hj,
        not_false_eq_true])⟩
    have hchi (s : BitString m) :
        chi ℝ S (evenParityGen m s) = chi ℝ (S'ᶜ) s := by
      rw [chi, ← mul_prod_erase _ _ hlast, hcast s]
      have hlv : (-1 : ℝ) ^ (evenParityGen m s (Fin.last m)).toNat = chi ℝ univ s := by
        simp only [evenParityGen, Crypto.PRG.Generator.coe_mk, parityComplete, Fin.snoc_last,
          Bool.false_xor, parity, chi_eq_signVal_parityOn, signVal]
        cases parityOn univ s <;> norm_num
      rw [hlv, chi_mul_chi]
      congr 1
      ext i
      simp only [mem_symmDiff, mem_univ, true_and, not_true_eq_false, and_false, or_false,
        mem_compl]
    rw [expect_congr rfl fun s _ => hchi s, expect_chi, ite_eq_right hneC.ne_empty, abs_zero]
  · have hne' : S'.Nonempty := by
      obtain ⟨j, hj⟩ := hS
      have hjne : j ≠ Fin.last m := fun heq => hlast (heq ▸ hj)
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hjne
      exact ⟨i, mem_filter.2 ⟨mem_univ i, hj⟩⟩
    have hchi (s : BitString m) : chi ℝ S (evenParityGen m s) = chi ℝ S' s := by
      rw [chi, ← erase_eq_of_notMem hlast, hcast s]
    rw [expect_congr rfl fun s _ => hchi s, expect_chi, ite_eq_right hne'.ne_empty, abs_zero]

/-- Sparse `(N + 1)`-image generator mapping a seed `x : BitString N` to the prefix indicator of
length `weight x`. -/
@[expose] def prefixWeightGen (N : ℕ) :
    Crypto.PRG.Generator (BitString N) (BitString N) :=
  ⟨fun x i => decide (i.val < weight x)⟩

/-- `prefixWeightGen N` has exact image cardinality `N + 1`. -/
theorem card_image_prefixWeightGen (N : ℕ) :
    #(univ.image (prefixWeightGen N)) = N + 1 := by
  have himg : univ.image (prefixWeightGen N) =
      (range (N + 1)).image (fun w (i : Fin N) => decide (i.val < w)) := by
    ext g
    simp only [mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨weight x, Nat.lt_succ_of_le (weight_le_length x), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun i : Fin N => decide (i.val < w), ?_⟩
      funext i
      simp only [prefixWeightGen, Crypto.PRG.Generator.coe_mk,
        weight_decide_lt (Nat.lt_succ_iff.1 hw)]
  rw [himg, card_image_of_injOn, card_range]
  intro w₁ hw₁ w₂ hw₂ heq
  dsimp only at heq
  have h1 := weight_decide_lt (n := N) (Nat.lt_succ_iff.1 (mem_range.1 (mem_coe.1 hw₁)))
  have h2 := weight_decide_lt (n := N) (Nat.lt_succ_iff.1 (mem_range.1 (mem_coe.1 hw₂)))
  rw [← h1, heq, h2]

/-- Pushing `(prefixWeightGen N).outputDist` forward along `weight` gives the exact uniform
binomial Hamming-weight law. -/
theorem map_weight_outputDist_prefixWeightGen (N : ℕ) :
    (prefixWeightGen N).outputDist.map weight =
      (PMF.uniformOfFintype (BitString N)).map weight := by
  rw [Crypto.PRG.Generator.outputDist, PMF.map_comp]
  congr 1
  funext x
  exact weight_decide_lt (weight_le_length x)

/-- Any distribution matching the uniform Hamming-weight law `0`-fools every symmetric Boolean
function. -/
theorem fools_isSymmetric_of_map_weight_eq {N : ℕ} {D : PMF (BitString N)}
    {P : BooleanFunction N}
    (hW : D.map weight = (PMF.uniformOfFintype (BitString N)).map weight)
    (hSym : P.IsSymmetric) :
    Fools D 0 (fun x => bitVal ℝ (P x)) := by
  obtain ⟨a, ha⟩ := hSym.exists_eq_comp_weight
  let φ : Fin (N + 1) → ℝ := fun w => bitVal ℝ (a w.val)
  let wFin : BitString N → Fin (N + 1) :=
    fun x => ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩
  have hWFin : D.map wFin = (PMF.uniformOfFintype (BitString N)).map wFin := by
    ext k
    have hk := congrArg (fun M : PMF ℕ => M k.val) hW
    simp only [PMF.map_apply] at hk ⊢
    refine Eq.trans ?_ (hk.trans ?_)
    · refine tsum_congr fun x => ?_
      simp only [wFin, Fin.ext_iff]
      split_ifs <;> rfl
    · refine tsum_congr fun x => ?_
      simp only [wFin, Fin.ext_iff]
      split_ifs <;> rfl
  have hPt (x : BitString N) : bitVal ℝ (P x) = φ (wFin x) := by
    dsimp only [φ, wFin]
    rw [ha x]
  have hD : ∑ x : BitString N, (D x).toReal * bitVal ℝ (P x) =
      ∑ k : Fin (N + 1), ((D.map wFin) k).toReal * φ k := by
    rw [Cslib.Probability.PMF.sum_map_mul]
    exact sum_congr rfl fun x _ => congrArg ((D x).toReal * ·) (hPt x)
  have hU : (𝔼 x : BitString N, bitVal ℝ (P x)) =
      ∑ k : Fin (N + 1), (((PMF.uniformOfFintype (BitString N)).map wFin) k).toReal * φ k := by
    rw [← sum_uniformOfFintype_mul, Cslib.Probability.PMF.sum_map_mul]
    exact sum_congr rfl fun x _ => congrArg (_ * ·) (hPt x)
  rw [Fools, hD, hU, hWFin, sub_self, abs_zero]

/-- `prefixWeightGen N` `0`-fools every symmetric Boolean function on `N` bits despite having range
size `N + 1`. -/
theorem prefixWeightGen_fools_isSymmetric {N : ℕ} {P : BooleanFunction N}
    (hSym : P.IsSymmetric) :
    Fools (prefixWeightGen N).outputDist 0 (fun x => bitVal ℝ (P x)) :=
  fools_isSymmetric_of_map_weight_eq (map_weight_outputDist_prefixWeightGen N) hSym

end Cslib.BitString
