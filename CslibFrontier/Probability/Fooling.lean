/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect

/-!
# Fooling functions on the cube, and `k`-wise independence

A distribution `X` on the cube `ι → Bool` *`ε`-fools* a real function `F` on the cube
(`Cslib.BitString.Fools`) if the expectation of `F` under `X` is within `ε` of its expectation
under the uniform distribution. A distribution is *`k`-wise independent*
(`Cslib.BitString.IsKWiseIndependent`) if every `k` of its coordinates are uniformly distributed;
in terms of biases, its bias at every nonempty set of at most `k` coordinates vanishes, and this is
how the abbreviation is defined, as `IsKWiseSmallBias k 0`. A uniformly seeded `k`-wise
independent family of bit strings, such as one built from `Cslib.Probability.polynomialHash`,
induces a `k`-wise independent distribution
(`Cslib.Probability.IsKWiseIndependentHash.isKWiseIndependent_map`).

The expectation of `F` under `X` is the sum of the Fourier coefficients of `F` weighted by the
biases of `X` (`Cslib.BitString.sum_mul_eq_sum_fourierCoeff_mul_bias`). A function of degree at
most `k` has no Fourier weight above level `k`, so a `k`-wise independent distribution fools it
exactly [Braverman, Proposition 6][Braverman2010]
(`Cslib.BitString.IsKWiseIndependent.fools_of_mem_lowDegree`). An `ε`-biased distribution fools
every function `f` up to `‖f̂‖₁ ε` (`Cslib.BitString.IsSmallBias.fools`)
[O'Donnell, Lemma 6.38][ODonnell2014]. Since `‖(f²)^‖₁ ≤ ‖f̂‖₁²`, it also fools `f²` up to
`‖f̂‖₁² ε` (`Cslib.BitString.IsSmallBias.fools_sq`) [O'Donnell, Corollary 6.39][ODonnell2014].

A Boolean function is fooled once both it and its negation have one-sided lower bounds
(`Cslib.BitString.fools_bitVal_of_le`), which is how [Braverman][Braverman2010] obtains the
two-sided bound of his Main Theorem from the one-sided Lemma 12.

## Main definitions

* `Cslib.BitString.Fools`: `X` `ε`-fools `F`.
* `Cslib.BitString.IsKWiseIndependent`: `k`-wise independent distributions on the cube.

## Main results

* `Cslib.BitString.sum_mul_eq_sum_fourierCoeff_mul_bias`: expectations through Fourier
  coefficients and biases.
* `Cslib.BitString.IsSmallBias.fools`: small-bias distributions fool functions of small spectral
  norm.
* `Cslib.BitString.IsSmallBias.fools_sq`: small-bias distributions fool squares of functions of
  small spectral norm.
* `Cslib.BitString.IsKWiseIndependent.fools_of_mem_lowDegree`: `k`-wise independence fools
  degree-`k` functions exactly.
* `Cslib.Probability.IsKWiseIndependentHash.isKWiseIndependent_map`: seeded `k`-wise independent
  families induce `k`-wise independent distributions.
* `Cslib.Probability.IsKWiseIndependentHash.fools_zero_of_eq_restrict`,
  `Cslib.Probability.IsKWiseIndependentHash.fools_of_eq_zero_of_restrict_ne`,
  `Cslib.Probability.IsKWiseIndependentHash.fools_bitVal_forall_eq`: `k`-wise independent families
  `0`-fool functions depending on at most `k` coordinates, `1 / 2 ^ #T`-fool `[0, 1]`-valued
  functions supported on a single restriction to `#T ≤ k` coordinates, and `1 / 2 ^ r`-fool
  arbitrary-arity conjunctions for `r ≤ k`.
* `Cslib.BitString.isKWiseIndependent_uniformOfFintype`: the uniform distribution is `k`-wise
  independent for every `k`.
* `Cslib.BitString.fools_bitVal_of_le`: two one-sided bounds fool a Boolean function.

## Usage

For small-bias fooling, open `Cslib.BitString` and `Cslib.Probability`. A distribution is
`X : PMF (ι → Bool)`; `IsSmallBias ε X` bounds `|bias X S| ≤ ε` for every nonempty `S`
(`CslibFrontier.Probability.SmallBias`), and `Fools X ε F` says
`|∑ x, (X x).toReal * F x - 𝔼 x, F x| ≤ ε`. For `hε : 0 ≤ ε` and `hX : IsSmallBias ε X`,
`hX.fools hε f` fools `f` up to `(∑ S, |fourierCoeff f S|) * ε` and `hX.fools_sq hε f` fools
`fun x => f x ^ 2` up to `(∑ S, |fourierCoeff f S|) ^ 2 * ε`; the spectral-norm bounds behind the
second, and the norms of characters, products and restrictions, are in
`CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm`. Every `0 ≤ ε` hypothesis is needed: with
no coordinates the bias condition is vacuous. The uniform distribution is `0`-biased
(`isSmallBias_uniformOfFintype`), every distribution is `1`-biased (`isSmallBias_one`), and short
seeds give small bias by the powering construction (`exists_isSmallBias_uniformOfFintype_map` in
`CslibFrontier.Probability.SmallBias.Powering`). For a sample space `g : σ → ι → Bool` with
uniform seeds, `Cslib.Probability.PMF.sum_uniformOfFintype_map_mul` turns the expectation under
`(PMF.uniformOfFintype σ).map g` into the average `𝔼 s, F (g s)`. The sharper bounds of
[O'Donnell, Exercise 6.32][ODonnell2014] are not formalized.

## References

* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A distribution `X` on the cube *`ε`-fools* a real function `F` if the expectation of `F` under
`X` is within `ε` of its expectation under the uniform distribution. -/
@[expose] def Fools (X : PMF (ι → Bool)) (ε : ℝ) (F : (ι → Bool) → ℝ) : Prop :=
  |∑ x, (X x).toReal * F x - 𝔼 x, F x| ≤ ε

/-- The expectation under the uniform distribution is the average. -/
theorem sum_uniformOfFintype_mul (F : (ι → Bool) → ℝ) :
    ∑ x, ((PMF.uniformOfFintype (ι → Bool)) x).toReal * F x = 𝔼 x, F x := by
  rw [← PMF.map_id (PMF.uniformOfFintype (ι → Bool))]
  exact Probability.PMF.sum_uniformOfFintype_map_mul id F

/-- The uniform distribution fools every function exactly. -/
theorem fools_uniformOfFintype (F : (ι → Bool) → ℝ) :
    Fools (PMF.uniformOfFintype (ι → Bool)) 0 F := by
  rw [Fools, sum_uniformOfFintype_mul, sub_self, abs_zero]

/-- Fooling with error `ε` implies fooling with any larger error. -/
theorem Fools.mono {X : PMF (ι → Bool)} {ε δ : ℝ} {F : (ι → Bool) → ℝ} (h : Fools X ε F)
    (hεδ : ε ≤ δ) : Fools X δ F :=
  h.trans hεδ

/-- **Two one-sided bounds fool a Boolean function**: if the expectations under `X` of a Boolean
function `F` and of its negation are each at least their uniform expectation minus `ε`, then `X`
`ε`-fools `F` [Braverman, after Lemma 12][Braverman2010]. -/
theorem fools_bitVal_of_le {X : PMF (ι → Bool)} {ε : ℝ} {F : (ι → Bool) → Bool}
    (h : 𝔼 x, bitVal ℝ (F x) - ε ≤ ∑ x, (X x).toReal * bitVal ℝ (F x))
    (hn : 𝔼 x, bitVal ℝ (!F x) - ε ≤ ∑ x, (X x).toReal * bitVal ℝ (!F x)) :
    Fools X ε fun x => bitVal ℝ (F x) := by
  have hne : (univ : Finset (ι → Bool)).Nonempty := univ_nonempty
  simp only [bitVal_not, mul_sub, mul_one, sum_sub_distrib, Probability.PMF.sum_toReal,
    expect_sub_distrib, expect_const hne] at hn
  rw [Fools, abs_le]
  constructor <;> linarith

/-- A distribution on the cube is *`k`-wise independent* if every `k` of its coordinates are
independent and uniform; equivalently, its bias at every nonempty set of at most `k` coordinates
vanishes (`IsKWiseSmallBias.dist_map_restrict_le`), which is the definition used here. -/
abbrev IsKWiseIndependent (k : ℕ) (X : PMF (ι → Bool)) : Prop :=
  IsKWiseSmallBias k 0 X

/-- The expectation of `f` under `X` is the sum over sets `S` of the Fourier coefficient of `f` at
`S` times the bias of `X` at `S`. -/
theorem sum_mul_eq_sum_fourierCoeff_mul_bias (X : PMF (ι → Bool)) (f : (ι → Bool) → ℝ) :
    ∑ x, (X x).toReal * f x = ∑ S, fourierCoeff f S * bias X S := by
  calc ∑ x, (X x).toReal * f x
      = ∑ x, (X x).toReal * ∑ S, fourierCoeff f S * chi ℝ S x := by
        simp only [sum_fourierCoeff_mul_chi]
    _ = ∑ S, fourierCoeff f S * bias X S := by
        simp only [bias, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun S _ => sum_congr rfl fun x _ => by ring

/-- **Small-bias distributions fool functions of small spectral norm**
[O'Donnell, Lemma 6.38][ODonnell2014]: for `ε ≥ 0`, an `ε`-biased distribution `X` fools `f` up to
`‖f̂‖₁ ε`. The expectation of `f` under `X` is `∑_S f̂(S)` times the bias at `S`, and the bias at
`∅` is `1`. -/
theorem IsSmallBias.fools {ε : ℝ} (hε : 0 ≤ ε) {X : PMF (ι → Bool)} (hX : IsSmallBias ε X)
    (f : (ι → Bool) → ℝ) : Fools X ((∑ S, |fourierCoeff f S|) * ε) f := by
  rw [Fools, sum_mul_eq_sum_fourierCoeff_mul_bias, ← add_sum_erase _ _ (mem_univ ∅), bias_empty,
    mul_one, fourierCoeff_empty, add_sub_cancel_left]
  calc |∑ S ∈ univ.erase ∅, fourierCoeff f S * bias X S|
      ≤ ∑ S ∈ univ.erase ∅, |fourierCoeff f S| * ε :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hX S (ne_empty_iff_nonempty.1 (ne_of_mem_erase hS))) (abs_nonneg _))
    _ ≤ ∑ S, |fourierCoeff f S| * ε :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = (∑ S, |fourierCoeff f S|) * ε := (sum_mul _ _ _).symm

/-- **Small-bias distributions fool squares** [O'Donnell, Corollary 6.39][ODonnell2014]: for
`ε ≥ 0`, an `ε`-biased distribution `X` fools `f²` up to `‖f̂‖₁² ε`, by Lemma 6.38 for `f²` and
`‖(f²)^‖₁ ≤ ‖f̂‖₁²` (`sum_abs_fourierCoeff_sq_le_sq`). -/
theorem IsSmallBias.fools_sq {ε : ℝ} (hε : 0 ≤ ε) {X : PMF (ι → Bool)} (hX : IsSmallBias ε X)
    (f : (ι → Bool) → ℝ) : Fools X ((∑ S, |fourierCoeff f S|) ^ 2 * ε) fun x => f x ^ 2 :=
  (hX.fools hε _).mono (mul_le_mul_of_nonneg_right (sum_abs_fourierCoeff_sq_le_sq f) hε)

/-- The uniform distribution is `k`-wise independent for every `k`. -/
theorem isKWiseIndependent_uniformOfFintype (k : ℕ) :
    IsKWiseIndependent k (PMF.uniformOfFintype (ι → Bool)) := fun S hS _ => by
  rw [bias_uniformOfFintype, ite_eq_right hS.ne_empty, abs_zero]

namespace IsKWiseIndependent

variable {k : ℕ} {X : PMF (ι → Bool)} {P : (ι → Bool) → ℝ}

/-- A `k`-wise independent distribution gives a function of degree at most `k` its uniform
expectation [Braverman, Proposition 6][Braverman2010]. -/
theorem sum_mul_eq_expect_of_mem_lowDegree (hX : IsKWiseIndependent k X)
    (hP : P ∈ lowDegree ℝ ι k) : ∑ x, (X x).toReal * P x = 𝔼 x, P x := by
  rw [sum_mul_eq_sum_fourierCoeff_mul_bias, ← fourierCoeff_empty, sum_eq_single ∅]
  · rw [bias_empty, mul_one]
  · intro S _ hS
    by_cases hk : #S ≤ k
    · rw [abs_nonpos_iff.1 (hX S (ne_empty_iff_nonempty.1 hS) hk), mul_zero]
    · rw [fourierCoeff_eq_zero_of_mem_lowDegree hP (not_le.1 hk), zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- **`k`-wise independence fools degree-`k` functions exactly**
[Braverman, Proposition 6][Braverman2010]. -/
theorem fools_of_mem_lowDegree (hX : IsKWiseIndependent k X) (hP : P ∈ lowDegree ℝ ι k) :
    Fools X 0 P := by
  rw [Fools, hX.sum_mul_eq_expect_of_mem_lowDegree hP, sub_self, abs_zero]

end IsKWiseIndependent

end Cslib.BitString

namespace Cslib.Probability

open Finset Cslib.BitString
open scoped BigOperators

/-- **Seeded `k`-wise independent families are `k`-wise independent distributions**: a uniformly
random member of a `k`-wise independent family of bit strings is a `k`-wise independent
distribution on the cube. -/
theorem IsKWiseIndependentHash.isKWiseIndependent_map {ι Seed : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype Seed] [Nonempty Seed] {k : ℕ} {h : Seed → ι → Bool}
    (hh : IsKWiseIndependentHash k h) :
    IsKWiseIndependent k ((PMF.uniformOfFintype Seed).map h) := by
  intro S hS hSk
  obtain ⟨i, hi⟩ := hS
  have hzero : 𝔼 b : Bool, signVal b = 0 := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, signVal_true, signVal_false]
    norm_num
  rw [bias_uniformOfFintype_map]
  simp only [chi_eq_prod_signVal]
  rw [hh.expect_prod hSk fun _ b => signVal b, prod_eq_zero hi hzero, abs_zero]

/-- A `k`-wise independent family on the Boolean cube `0`-fools every real function depending only
on a set `T` of at most `k` coordinates. -/
theorem IsKWiseIndependentHash.fools_zero_of_eq_restrict {ι Seed : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype Seed] [Nonempty Seed] {k : ℕ} {h : Seed → ι → Bool}
    (hh : IsKWiseIndependentHash k h) {T : Finset ι} (hT : #T ≤ k) {f : (ι → Bool) → ℝ}
    {F : (T → Bool) → ℝ} (hf : ∀ x, f x = F (T.restrict x)) :
    Fools ((PMF.uniformOfFintype Seed).map h) 0 f := by
  rw [Fools, Probability.PMF.sum_uniformOfFintype_map_mul]
  have hL := hh.expect_restrict (𝕜 := ℝ) hT F
  have hR := (isKWiseIndependentHash_id (X := ι) (Y := Bool) k).expect_restrict (𝕜 := ℝ) hT F
  simp only [id_eq] at hR
  simp only [hf]
  rw [hL, ← hR, sub_self, abs_zero]

/-- If `f : (ι → Bool) → ℝ` takes values in `[0, 1]` and vanishes whenever `T.restrict x ≠ y` for
a set `T` of at most `k` coordinates, then any `k`-wise independent family `1 / 2 ^ #T`-fools
`f`. -/
theorem IsKWiseIndependentHash.fools_of_eq_zero_of_restrict_ne {ι Seed : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype Seed] [Nonempty Seed] {k : ℕ} {h : Seed → ι → Bool}
    (hh : IsKWiseIndependentHash k h) {T : Finset ι} (hT : #T ≤ k) {y : T → Bool}
    {f : (ι → Bool) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hsupp : ∀ x, T.restrict x ≠ y → f x = 0) :
    Fools ((PMF.uniformOfFintype Seed).map h) (1 / (2 : ℝ) ^ #T) f := by
  have h1 : 𝔼 z : T → Bool, (if z = y then (1 : ℝ) else 0) = 1 / (2 : ℝ) ^ #T := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [Fintype.card_bool]
  have hle (x : ι → Bool) : f x ≤ if T.restrict x = y then (1 : ℝ) else 0 := by
    split_ifs with hEq
    · exact hf1 x
    · exact (hsupp x hEq).le
  have hL : 𝔼 a, f (h a) ≤ 1 / (2 : ℝ) ^ #T :=
    (expect_le_expect fun a _ => hle (h a)).trans_eq
      ((hh.expect_restrict (𝕜 := ℝ) hT _).trans h1)
  have hR : 𝔼 x, f x ≤ 1 / (2 : ℝ) ^ #T :=
    (expect_le_expect fun x _ => hle x).trans_eq
      (((isKWiseIndependentHash_id (X := ι) (Y := Bool) k).expect_restrict (𝕜 := ℝ) hT _).trans
        h1)
  rw [Fools, Probability.PMF.sum_uniformOfFintype_map_mul, abs_le]
  constructor <;> linarith [expect_nonneg (s := univ) fun a _ => hf0 (h a),
    expect_nonneg (s := univ) fun x _ => hf0 x]

/-- Any `k`-wise independent family on the Boolean cube (`r ≤ k`) `1 / 2 ^ r`-fools every
conjunction `x ↦ ∀ j, x (w j) = b` over an arbitrary finite family of coordinates `w : κ → ι`. -/
theorem IsKWiseIndependentHash.fools_bitVal_forall_eq {ι κ Seed : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [Fintype Seed] [Nonempty Seed] {k r : ℕ} {h : Seed → ι → Bool}
    (hh : IsKWiseIndependentHash k h) (hr : r ≤ k) (w : κ → ι) (b : Bool) :
    Fools ((PMF.uniformOfFintype Seed).map h) (1 / (2 : ℝ) ^ r)
      fun x => bitVal ℝ (decide (∀ j : κ, x (w j) = b)) := by
  by_cases hS : #(univ.image w) ≤ r
  · exact (hh.fools_zero_of_eq_restrict (T := univ.image w) (hS.trans hr)
      (F := fun y => bitVal ℝ (decide
        (∀ j : κ, y ⟨w j, mem_image_of_mem w (mem_univ j)⟩ = b)))
      fun _ => rfl).mono (by positivity)
  · obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq (Nat.le_of_lt (not_le.1 hS))
    refine hTcard ▸ hh.fools_of_eq_zero_of_restrict_ne (hTcard.le.trans hr) (y := fun _ => b)
      (fun x => by cases decide (∀ j : κ, x (w j) = b) <;> norm_num [bitVal])
      (fun x => by cases decide (∀ j : κ, x (w j) = b) <;> norm_num [bitVal]) fun x hne => ?_
    rw [show decide (∀ j : κ, x (w j) = b) = false from
      decide_eq_false fun hall => hne (funext fun i => by
        obtain ⟨j, _, hj⟩ := mem_image.1 (hTS i.property)
        exact show x i.val = b from hj ▸ hall j)]
    simp [bitVal]

end Cslib.Probability
