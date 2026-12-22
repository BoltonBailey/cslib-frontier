/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
import Mathlib.Tactic.LinearCombination

/-!
# Noise stability at negative correlation for odd and even functions

A real function `f` on the cube is *odd* if `f(-x) = -f(x)` and *even* if `f(-x) = f(x)`, where
`-x` complements every bit. Negating the correlation multiplies the weight of `f̂(S) ^ 2` in
`Stab_ρ[f] = ∑_S ρ ^ |S| f̂(S) ^ 2` by `(-1) ^ |S|`. An odd function has no weight on sets of even
size and an even function none on sets of odd size, so
`Stab_{-ρ}[f] = -Stab_ρ[f]` for odd `f` (`BitString.noiseStability_neg_of_odd`) and
`Stab_{-ρ}[f] = Stab_ρ[f]` for even `f` (`BitString.noiseStability_neg_of_even`)
[O'Donnell, Exercise 2.36][ODonnell2014]. Both rest on `BitString.fourierCoeff_comp_not`: the
coefficients of `x ↦ f(-x)` are `(-1) ^ |S| f̂(S)`.

## Main results

* `Cslib.BitString.noiseStability_neg_of_odd`: `Stab_{-ρ}[f] = -Stab_ρ[f]` for odd `f`.
* `Cslib.BitString.noiseStability_neg_of_even`: `Stab_{-ρ}[f] = Stab_ρ[f]` for even `f`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exercise 2.36, odd case**: if `f(-x) = -f(x)` for every `x`, then `Stab_{-ρ}[f] = -Stab_ρ[f]`
[O'Donnell, Exercise 2.36][ODonnell2014]. -/
theorem noiseStability_neg_of_odd {f : (ι → Bool) → ℝ} (hf : ∀ x, f (fun i => !x i) = -f x)
    (ρ : ℝ) : noiseStability (-ρ) f = -noiseStability ρ f := by
  rw [noiseStability_eq_sum, noiseStability_eq_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun S _ => ?_
  have h := fourierCoeff_comp_not f S
  rw [show (fun x => f fun i => !x i) = fun x => (-1) * f x from
    funext fun x => by rw [hf, neg_one_mul], fourierCoeff_const_mul] at h
  rw [neg_pow]
  linear_combination (-(ρ ^ #S * fourierCoeff f S)) * h

/-- **Exercise 2.36, even case**: if `f(-x) = f(x)` for every `x`, then `Stab_{-ρ}[f] = Stab_ρ[f]`
[O'Donnell, Exercise 2.36][ODonnell2014]. -/
theorem noiseStability_neg_of_even {f : (ι → Bool) → ℝ} (hf : ∀ x, f (fun i => !x i) = f x)
    (ρ : ℝ) : noiseStability (-ρ) f = noiseStability ρ f := by
  rw [noiseStability_eq_sum, noiseStability_eq_sum]
  refine sum_congr rfl fun S _ => ?_
  have h := fourierCoeff_comp_not f S
  rw [funext hf] at h
  rw [neg_pow]
  linear_combination (-(ρ ^ #S * fourierCoeff f S)) * h

end Cslib.BitString
