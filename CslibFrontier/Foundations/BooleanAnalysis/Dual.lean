/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boolean dual, odd part, and even part

For a real function `f` on the cube `ι → Bool`, its *Boolean dual* is
`dual f x = -f (fun i => !x i)` (corresponding to `f†(x) = -f(-x)` in `{-1, 1}` notation), its
*odd part* is `oddPart f x = (f x - f (fun i => !x i)) / 2`, and its *even part* is
`evenPart f x = (f x + f (fun i => !x i)) / 2` [O'Donnell, Exercise 1.8][ODonnell2014].

The Fourier coefficients of the dual satisfy `(f†)^(S) = -(-1)^|S| f̂(S)`
(`BitString.fourierCoeff_dual`). Every function decomposes as `oddPart f + evenPart f = f`
(`BitString.oddPart_add_evenPart`), is odd (equals its dual) iff it equals its odd part
(`BitString.dual_eq_self_iff_eq_oddPart`), and is even iff it equals its even part
(`BitString.comp_not_eq_self_iff_eq_evenPart`). The odd and even parts restrict the Fourier
expansion to the odd- and even-cardinality sets respectively
(`BitString.oddPart_eq_sum_fourierCoeff`, `BitString.evenPart_eq_sum_fourierCoeff`).

## Main definitions

* `Cslib.BitString.dual`: the Boolean dual `f†(x) = -f(-x)`.
* `Cslib.BitString.oddPart`: the odd part `(f(x) - f(-x)) / 2`.
* `Cslib.BitString.evenPart`: the even part `(f(x) + f(-x)) / 2`.

## Main results

* `Cslib.BitString.fourierCoeff_dual`: Fourier coefficients of the Boolean dual.
* `Cslib.BitString.oddPart_add_evenPart`, `Cslib.BitString.dual_eq_self_iff_eq_oddPart`,
  `Cslib.BitString.comp_not_eq_self_iff_eq_evenPart`: odd/even decomposition and characterizations.
* `Cslib.BitString.fourierCoeff_oddPart`, `Cslib.BitString.fourierCoeff_evenPart`,
  `Cslib.BitString.oddPart_eq_sum_fourierCoeff`, `Cslib.BitString.evenPart_eq_sum_fourierCoeff`:
  Fourier expansions of the odd and even parts.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*}

/-- The Boolean dual of `f`: `f†(x) = -f(-x)` [O'Donnell, Exercise 1.8][ODonnell2014]. -/
def dual (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  -f fun i => !x i

/-- Evaluation formula for `dual`. -/
theorem dual_apply (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    dual f x = -f fun i => !x i := by
  rfl

/-- The odd part of `f`: `f^odd(x) = (f(x) - f(-x)) / 2`
[O'Donnell, Exercise 1.8][ODonnell2014]. -/
noncomputable def oddPart (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f x - f fun i => !x i) / 2

/-- Evaluation formula for `oddPart`. -/
theorem oddPart_apply (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    oddPart f x = (f x - f fun i => !x i) / 2 := by
  rfl

/-- The even part of `f`: `f^even(x) = (f(x) + f(-x)) / 2`
[O'Donnell, Exercise 1.8][ODonnell2014]. -/
noncomputable def evenPart (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f x + f fun i => !x i) / 2

/-- Evaluation formula for `evenPart`. -/
theorem evenPart_apply (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    evenPart f x = (f x + f fun i => !x i) / 2 := by
  rfl

/-- Every function is the sum of its odd and even parts
[O'Donnell, Exercise 1.8(b)][ODonnell2014]. -/
theorem oddPart_add_evenPart (f : (ι → Bool) → ℝ) : oddPart f + evenPart f = f := by
  funext x
  simp only [Pi.add_apply, oddPart_apply, evenPart_apply]
  ring

/-- A function equals its dual (is odd) if and only if it equals its odd part
[O'Donnell, Exercise 1.8(b)][ODonnell2014]. -/
theorem dual_eq_self_iff_eq_oddPart (f : (ι → Bool) → ℝ) : dual f = f ↔ f = oddPart f := by
  constructor <;> intro h <;> funext x <;> have hx := congrFun h x <;>
    simp only [dual_apply, oddPart_apply] at hx ⊢ <;> linarith

/-- A function is even (`f(-x) = f(x)`) if and only if it equals its even part
[O'Donnell, Exercise 1.8(b)][ODonnell2014]. -/
theorem comp_not_eq_self_iff_eq_evenPart (f : (ι → Bool) → ℝ) :
    (fun x => f fun i => !x i) = f ↔ f = evenPart f := by
  constructor <;> intro h <;> funext x <;> have hx := congrFun h x <;>
    simp only [evenPart_apply] at hx ⊢ <;> linarith

variable [Fintype ι] [DecidableEq ι]

/-- **Fourier coefficients of the Boolean dual** [O'Donnell, Exercise 1.8(a)][ODonnell2014]:
`(f†)^(S) = -(-1)^|S| f̂(S)`. -/
theorem fourierCoeff_dual (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (dual f) S = -((-1 : ℝ) ^ #S * fourierCoeff f S) := by
  have h : dual f = fun x => (-1 : ℝ) * f fun i => !x i :=
    funext fun x => by rw [dual_apply]; ring
  rw [h, fourierCoeff_const_mul, fourierCoeff_comp_not]
  ring

/-- Fourier coefficients of the odd part vanish on even-cardinality sets and agree with `f̂` on
odd-cardinality sets. -/
theorem fourierCoeff_oddPart (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (oddPart f) S = if Odd #S then fourierCoeff f S else 0 := by
  have h : oddPart f = fun x => (1 / 2 : ℝ) * (f x - f fun i => !x i) :=
    funext fun x => by rw [oddPart_apply]; ring
  rw [h, fourierCoeff_const_mul, fourierCoeff_sub, fourierCoeff_comp_not]
  split_ifs with hodd
  · rw [hodd.neg_one_pow]; ring
  · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow]; ring

/-- Fourier coefficients of the even part vanish on odd-cardinality sets and agree with `f̂` on
even-cardinality sets. -/
theorem fourierCoeff_evenPart (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (evenPart f) S = if Even #S then fourierCoeff f S else 0 := by
  have h : evenPart f = fun x => (1 / 2 : ℝ) * (f x + f fun i => !x i) :=
    funext fun x => by rw [evenPart_apply]; ring
  rw [h, fourierCoeff_const_mul, fourierCoeff_add, fourierCoeff_comp_not]
  split_ifs with heven
  · rw [heven.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp heven).neg_one_pow]; ring

/-- **Fourier expansion of the odd part** [O'Donnell, Exercise 1.8(c)][ODonnell2014]:
`f^odd(x) = ∑_{|S| odd} f̂(S) χ_S(x)`. -/
theorem oddPart_eq_sum_fourierCoeff (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    oddPart f x = ∑ S with Odd #S, fourierCoeff f S * chi ℝ S x := by
  rw [← sum_fourierCoeff_mul_chi (oddPart f) x, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_oddPart]
  split_ifs <;> simp

/-- **Fourier expansion of the even part** [O'Donnell, Exercise 1.8(c)][ODonnell2014]:
`f^even(x) = ∑_{|S| even} f̂(S) χ_S(x)`. -/
theorem evenPart_eq_sum_fourierCoeff (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    evenPart f x = ∑ S with Even #S, fourierCoeff f S * chi ℝ S x := by
  rw [← sum_fourierCoeff_mul_chi (evenPart f) x, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_evenPart]
  split_ifs <;> simp

end Cslib.BitString
