/-
Copyright (c) 2026 Vincent Liew, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Tactic.Linarith

/-!
# Kushilevitz's hemi-icosahedron Boolean function

Defines the canonical 6-variable hemi-icosahedron Boolean function `Cslib.BitString.hemiIcosahedron`
induced by the 6-vertex, 15-edge, 10-triangle triangulation of the real projective plane `ℝℙ²`,
using the 0-indexed vertex labeling of [O'Donnell, Figure 1.2][ODonnell2014] (`Exercise 1.1(n)`).

This low-fan-out Foundations module provides:
* the facet set `hemiIcosahedronFacets`, degree-3 multilinear polynomial `hemiIcosahedronPoly`,
  and mod-3 Boolean definition `hemiIcosahedron`;
* the exact `{0, 1}` multilinear representation `bitVal_hemiIcosahedron`, full sensitivity at
  `0⁶`, and `x₀ ∨ x₁ ∨ x₂` restriction (consumed by
  `CslibFrontier.Computability.QueryComplexity.DegreeSeparation` via coordinate reindexing
  `Equiv.swap 3 5`);
* the exact `±1` Fourier expansion `signVal_hemiIcosahedron_eq_sum`, Fourier coefficients
  `fourierCoeff_signVal_hemiIcosahedron`, and exact real Fourier degree `3 < 6`
  (`totalDegree_signVal_hemiIcosahedron`, [O'Donnell, Exercise 1.10(c)][ODonnell2014]).

## Main definitions

* `Cslib.BitString.hemiIcosahedronFacets`: the `10` triangular facets of the hemi-icosahedron.
* `Cslib.BitString.hemiIcosahedronPoly`: the degree-`3` polynomial `p₆(b) = ∑ bᵢ - ∑_{i<j} bᵢ bⱼ +
  ∑_{T ∈ F} ∏_{i ∈ T} bᵢ` over any commutative ring.
* `Cslib.BitString.hemiIcosahedron`: Kushilevitz's 6-variable Boolean function `HI`.

## Main results

* `Cslib.BitString.hemiIcosahedron_mod_three_ne_zero`: well-definedness mod `3`.
* `Cslib.BitString.bitVal_hemiIcosahedron`: exact `{0, 1}` multilinear polynomial formula.
* `Cslib.BitString.hemiIcosahedron_false`, `Cslib.BitString.hemiIcosahedron_update_true`,
  `Cslib.BitString.hemiIcosahedron_restrict_three`: sensitivity at `0⁶` and `OR₃` restriction.
* `Cslib.BitString.signVal_hemiIcosahedron_eq_sum`,
  `Cslib.BitString.fourierCoeff_signVal_hemiIcosahedron`: exact `±1` Fourier expansion (`16`
  nonzero coefficients of magnitude `1 / 4`).
* `Cslib.BitString.totalDegree_signVal_hemiIcosahedron`: exact Fourier degree `3 < 6`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §1.7, Exercises 1.1(n) and
  1.10(c), Figure 1.2
* [N. Nisan, A. Wigderson, *On rank vs. communication complexity*][NisanWigderson1995]
* [E. Kushilevitz, N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity:
  a survey*][BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-- The `10` triangular facets of the hemi-icosahedron on `6` vertices (0-indexed from
[O'Donnell, Figure 1.2][ODonnell2014]). -/
def hemiIcosahedronFacets : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 3, 4}, {0, 4, 5}, {0, 2, 5},
   {1, 3, 5}, {1, 4, 5}, {1, 2, 4}, {2, 3, 5}, {2, 3, 4}}

/-- Defining equation for `hemiIcosahedronFacets`. -/
theorem hemiIcosahedronFacets_def :
    hemiIcosahedronFacets =
      {{0, 1, 2}, {0, 1, 3}, {0, 3, 4}, {0, 4, 5}, {0, 2, 5},
       {1, 3, 5}, {1, 4, 5}, {1, 2, 4}, {2, 3, 5}, {2, 3, 4}} := by
  rfl

/-- The degree-`3` multilinear polynomial `p₆(b) = ∑ᵢ bᵢ - ∑ᵢ<ⱼ bᵢ bⱼ + ∑_{T ∈ F} ∏_{i ∈ T} bᵢ`
of the 6-vertex, 15-edge, 10-triangle triangulation of `ℝℙ²` (`hemiIcosahedronFacets`), over any
commutative ring `R`. -/
def hemiIcosahedronPoly {R : Type*} [CommRing R] (b : Fin 6 → R) : R :=
  (∑ i : Fin 6, b i)
    - (∑ i : Fin 6, ∑ j ∈ Ioi i, b i * b j)
    + (∑ T ∈ hemiIcosahedronFacets, ∏ i ∈ T, b i)

/-- Defining equation for `hemiIcosahedronPoly`. -/
theorem hemiIcosahedronPoly_def {R : Type*} [CommRing R] (b : Fin 6 → R) :
    hemiIcosahedronPoly b =
      (∑ i : Fin 6, b i)
        - (∑ i : Fin 6, ∑ j ∈ Ioi i, b i * b j)
        + (∑ T ∈ hemiIcosahedronFacets, ∏ i ∈ T, b i) := by
  rfl

/-- **Kushilevitz's hemi-icosahedron function** `HI : (Fin 6 → Bool) → Bool`
[O'Donnell, Exercise 1.1(n)][ODonnell2014]: `false` (`+1`) when the number of `(+1, +1, +1)`
facets minus the number of `(-1, -1, -1)` facets is `1 (mod 3)`, and `true` (`-1`) when it is
`-1 ≡ 2 (mod 3)`. -/
def hemiIcosahedron (x : Fin 6 → Bool) : Bool :=
  let pos : ℤ := #{T ∈ hemiIcosahedronFacets | ∀ i ∈ T, x i = false}
  let neg : ℤ := #{T ∈ hemiIcosahedronFacets | ∀ i ∈ T, x i = true}
  decide ((pos - neg) % 3 = 2)

/-- Evaluation formula for `hemiIcosahedron`. -/
theorem hemiIcosahedron_apply (x : Fin 6 → Bool) :
    hemiIcosahedron x =
      decide ((((#{T ∈ hemiIcosahedronFacets | ∀ i ∈ T, x i = false} : ℤ) -
        #{T ∈ hemiIcosahedronFacets | ∀ i ∈ T, x i = true}) % 3) = 2) := by
  rfl

/-- Well-definedness of `HI` modulo `3`: for every `6`-bit input, the difference between all-`+1`
and all-`-1` facets is never `0 (mod 3)`, so its remainder mod `3` is always `1` (`+1`) or
`2` (`-1`) [O'Donnell, Exercise 1.1(n)][ODonnell2014]. -/
theorem hemiIcosahedron_mod_three_ne_zero (x : Fin 6 → Bool) :
    (((#{T ∈ hemiIcosahedronFacets | ∀ i ∈ T, x i = false} : ℤ) -
      #{T ∈ hemiIcosahedronFacets | ∀ i ∈ T, x i = true}) % 3) ≠ 0 := by
  revert x
  decide

private theorem hemiIcosahedronPoly_int_eq_toNat (x : Fin 6 → Bool) :
    hemiIcosahedronPoly (R := ℤ) (fun j => ((x j).toNat : ℤ)) =
      ((hemiIcosahedron x).toNat : ℤ) := by
  revert x
  decide

/-- Exact `{0, 1}` degree-`3` real multilinear polynomial formula for `hemiIcosahedron`. -/
theorem bitVal_hemiIcosahedron (x : Fin 6 → Bool) :
    bitVal ℝ (hemiIcosahedron x) = hemiIcosahedronPoly (fun j => bitVal ℝ (x j)) := by
  have hcast := congrArg (Int.cast (R := ℝ)) (hemiIcosahedronPoly_int_eq_toNat x)
  have hbit (b : Bool) : ((b.toNat : ℕ) : ℝ) = bitVal ℝ b := by
    cases b <;> simp
  simpa [hemiIcosahedronPoly, hbit] using hcast.symm

/-- `hemiIcosahedron` evaluates to `false` on the all-`false` string. -/
@[simp] theorem hemiIcosahedron_false : hemiIcosahedron (fun _ => false) = false := by
  decide

/-- Flipping any single bit of `0⁶` turns `hemiIcosahedron` to `true`. -/
theorem hemiIcosahedron_update_true (j : Fin 6) :
    hemiIcosahedron (Function.update (fun _ => false) j true) = true := by
  revert j
  decide

/-- Fixing `x₃ = x₄ = x₅ = false` restricts `hemiIcosahedron` to `x₀ ∨ x₁ ∨ x₂`. -/
theorem hemiIcosahedron_restrict_three {x : Fin 6 → Bool}
    (h3 : x 3 = false) (h4 : x 4 = false) (h5 : x 5 = false) :
    hemiIcosahedron x = (x 0 || x 1 || x 2) := by
  have h : ∀ y : Fin 6 → Bool,
      y 3 = false → y 4 = false → y 5 = false → hemiIcosahedron y = (y 0 || y 1 || y 2) := by
    decide
  exact h x h3 h4 h5

/-- Fourier expansion of Kushilevitz's hemi-icosahedron function `HI`:
`HI(x) = -(1/4) ∑_i x_i + (1/4) ∑_{T ∈ hemiIcosahedronFacets} χ_T(x)`
[O'Donnell, Exercise 1.1(n)][ODonnell2014]. -/
theorem signVal_hemiIcosahedron_eq_sum (x : Fin 6 → Bool) :
    signVal (hemiIcosahedron x) =
      -(1 / 4 : ℝ) * (∑ i : Fin 6, chi ℝ {i} x) +
        (1 / 4 : ℝ) * (∑ T ∈ hemiIcosahedronFacets, chi ℝ T x) := by
  have hint : ∀ y : Fin 6 → Bool,
      4 * (-1 : ℤ) ^ (hemiIcosahedron y).toNat =
        -(∑ i : Fin 6, (-1 : ℤ) ^ (y i).toNat) +
          ∑ T ∈ hemiIcosahedronFacets, ∏ i ∈ T, (-1 : ℤ) ^ (y i).toNat := by
    decide
  have hcast : (4 : ℝ) * signVal (hemiIcosahedron x) =
      -(∑ i : Fin 6, signVal (x i)) +
        ∑ T ∈ hemiIcosahedronFacets, ∏ i ∈ T, signVal (x i) := by
    have h := congrArg (Int.cast (R := ℝ)) (hint x)
    simpa [signVal_eq_neg_one_pow] using h
  have h1 : ∑ i : Fin 6, chi ℝ {i} x = ∑ i : Fin 6, signVal (x i) :=
    sum_congr rfl fun i _ => by simp [chi_eq_prod_signVal]
  have h3 : ∑ T ∈ hemiIcosahedronFacets, chi ℝ T x =
      ∑ T ∈ hemiIcosahedronFacets, ∏ i ∈ T, signVal (x i) :=
    sum_congr rfl fun T _ => chi_eq_prod_signVal T x
  rw [h1, h3]
  linarith

/-- Fourier coefficients of Kushilevitz's hemi-icosahedron function `HI`
[O'Donnell, Exercise 1.1(n)][ODonnell2014]: `-(1/4)` on the `6` singletons, `+(1/4)` on the `10`
hemi-icosahedron facets, and `0` elsewhere. -/
theorem fourierCoeff_signVal_hemiIcosahedron (S : Finset (Fin 6)) :
    fourierCoeff (fun x => signVal (hemiIcosahedron x)) S =
      if #S = 1 then -(1 / 4 : ℝ)
      else if S ∈ hemiIcosahedronFacets then (1 / 4 : ℝ) else 0 := by
  let c : Finset (Fin 6) → ℝ := fun T =>
    if #T = 1 then -(1 / 4 : ℝ)
    else if T ∈ hemiIcosahedronFacets then (1 / 4 : ℝ) else 0
  have hdisj : Disjoint (univ.image fun i : Fin 6 => ({i} : Finset (Fin 6)))
      hemiIcosahedronFacets := by
    decide
  have hcard3 : ∀ T ∈ hemiIcosahedronFacets, #T = 3 := by decide
  have hexp : (fun x => signVal (hemiIcosahedron x)) =
      fun x => ∑ T : Finset (Fin 6), c T * chi ℝ T x := by
    funext x
    rw [signVal_hemiIcosahedron_eq_sum]
    have hsub :
        (∑ T : Finset (Fin 6), c T * chi ℝ T x) =
          ∑ T ∈ (univ.image fun i : Fin 6 => ({i} : Finset (Fin 6))) ∪ hemiIcosahedronFacets,
            c T * chi ℝ T x := by
      symm
      refine sum_subset (subset_univ _) fun T _ hT => ?_
      simp only [mem_union, mem_image, mem_univ, true_and, not_or] at hT
      have hc1 : #T ≠ 1 := fun h => by
        obtain ⟨i, rfl⟩ := card_eq_one.mp h
        exact hT.1 ⟨i, rfl⟩
      simp [c, hc1, hT.2]
    rw [hsub, sum_union hdisj]
    have hsum1 :
        (∑ T ∈ univ.image (fun i : Fin 6 => ({i} : Finset (Fin 6))), c T * chi ℝ T x) =
          -(1 / 4 : ℝ) * ∑ i : Fin 6, chi ℝ {i} x := by
      rw [sum_image (fun _ _ _ _ h => singleton_injective h), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [c]
    have hsum3 :
        (∑ T ∈ hemiIcosahedronFacets, c T * chi ℝ T x) =
          (1 / 4 : ℝ) * ∑ T ∈ hemiIcosahedronFacets, chi ℝ T x := by
      rw [mul_sum]
      refine sum_congr rfl fun T hT => ?_
      have hc3 := hcard3 T hT
      have hc1 : #T ≠ 1 := by omega
      simp [c, hc1, hT]
    rw [hsum1, hsum3]
  rw [hexp, fourierCoeff_sum_mul_chi]

/-- Kushilevitz's hemi-icosahedron function `HI` on `6` variables has nontrivial Fourier degree
`3 < 6` [O'Donnell, Exercise 1.10(c)][ODonnell2014]. -/
theorem totalDegree_signVal_hemiIcosahedron :
    totalDegree (fun x => signVal (hemiIcosahedron x)) = 3 := by
  have hcard3 : ∀ T ∈ hemiIcosahedronFacets, #T = 3 := by decide
  refine le_antisymm ?_ ?_
  · rw [totalDegree_le_iff_fourierCoeff_eq_zero]
    intro S hS
    rw [fourierCoeff_signVal_hemiIcosahedron]
    have hc1 : #S ≠ 1 := by omega
    have hnot : S ∉ hemiIcosahedronFacets := fun h => by
      have := hcard3 S h
      omega
    simp [hc1, hnot]
  · have hmem : ({0, 1, 2} : Finset (Fin 6)) ∈ hemiIcosahedronFacets := by decide
    have hne : fourierCoeff (fun x => signVal (hemiIcosahedron x)) {0, 1, 2} ≠ 0 := by
      rw [fourierCoeff_signVal_hemiIcosahedron]
      simp [hmem]
    simpa using card_le_totalDegree_of_fourierCoeff_ne_zero hne

end Cslib.BitString
