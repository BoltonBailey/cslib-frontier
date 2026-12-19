/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Tactic.NormNum

/-!
# Exponential lower and inverse bounds for infinite products

This module converts pointwise exponential lower bounds on the factors of an unconditional
infinite product `HasProd fac F` (with uniformly bounded finite partial sums) into a lower bound
on `‖F‖` and, when every factor is nonzero, an upper bound on `‖F⁻¹‖`.

These are elementary product-limit helpers used alongside `CartanBound` and
`CartanInverseFactorBound` in Hadamard factorization; they do not formalize Cartan's planar
exclusion-disk theorem ([Cartan1928], Chapitre II, §I, no 15, Théorème III, p. 273).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanProductBound`), dropping the redundant
wrappers already in Mathlib (`HasProd.inv₀`, `HasProd.norm`, `hasProd_le_of_prod_le`),
generalizing to arbitrary universes and normed rings/fields, adding the division-free form
`exp_le_norm_of_hasProd`, and requiring `∀ x, fac x ≠ 0` in the inverse form to avoid relying on
Lean's `0⁻¹ = 0` convention (so `F ≠ 0` is also implied).

## Main results

* `Cslib.ForMathlib.Complex.exp_le_norm_of_hasProd`: division-free lower bound `Real.exp C ≤ ‖F‖`
  for `HasProd fac F` whenever `Real.exp (c x) ≤ ‖fac x‖` and `C ≤ ∑ x ∈ s, c x` for all `s`.
* `Cslib.ForMathlib.Complex.hasProd_norm_inv_le_exp_of_pointwise_le_exp`: upper bound
  `‖F⁻¹‖ ≤ Real.exp B` for `HasProd fac F` with nonzero factors whenever
  `‖(fac x)⁻¹‖ ≤ Real.exp (b x)` and `∑ x ∈ s, b x ≤ B` for all `s`.

## References

* [H. Cartan, *Sur les systèmes de fonctions holomorphes à variétés linéaires lacunaires et
  leurs applications*, Ann. Sci. Éc. Norm. Supér. (3) 45 (1928), 255–346][Cartan1928]
-/

public section

namespace Cslib.ForMathlib.Complex

open scoped BigOperators

/-- Division-free exponential lower bound on the norm of an unconditional infinite product. -/
theorem exp_le_norm_of_hasProd {α E : Type*} [SeminormedCommRing E] [NormMulClass E]
    [NormOneClass E] {fac : α → E} {F : E} (hfac : HasProd fac F) {c : α → ℝ} {C : ℝ}
    (hterm : ∀ x, Real.exp (c x) ≤ ‖fac x‖) (hsum : ∀ s : Finset α, C ≤ ∑ x ∈ s, c x) :
    Real.exp C ≤ ‖F‖ := by
  refine le_hasProd_of_le_prod hfac.norm fun s => ?_
  calc Real.exp C
      ≤ Real.exp (∑ x ∈ s, c x) := Real.exp_le_exp.mpr (hsum s)
    _ = ∏ x ∈ s, Real.exp (c x) := Real.exp_sum s c
    _ ≤ ∏ x ∈ s, ‖fac x‖ :=
      Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun x _ => hterm x

/-- Exponential upper bound on `‖F⁻¹‖` for an unconditional infinite product of nonzero factors
whose inverses satisfy `‖(fac x)⁻¹‖ ≤ Real.exp (b x)` with `∑ x ∈ s, b x ≤ B` for all finite `s`.
Requiring `fac x ≠ 0` prevents vacuous satisfaction via `0⁻¹ = 0` and guarantees `F ≠ 0` via
`exp_le_norm_of_hasProd`. -/
theorem hasProd_norm_inv_le_exp_of_pointwise_le_exp {α E : Type*} [NormedField E]
    {fac : α → E} {F : E} (hfac : HasProd fac F) (hfac_ne : ∀ x, fac x ≠ 0)
    {b : α → ℝ} {B : ℝ} (hterm : ∀ x, ‖(fac x)⁻¹‖ ≤ Real.exp (b x))
    (hsum : ∀ s : Finset α, ∑ x ∈ s, b x ≤ B) :
    ‖F⁻¹‖ ≤ Real.exp B := by
  have hlow : Real.exp (-B) ≤ ‖F‖ := by
    refine exp_le_norm_of_hasProd hfac (c := fun x => -b x) (C := -B) (fun x => ?_) fun s => ?_
    · rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (norm_pos_iff.mpr (hfac_ne x))]
      simpa only [norm_inv] using hterm x
    · rw [Finset.sum_neg_distrib]
      exact neg_le_neg (hsum s)
  rw [norm_inv, inv_le_comm₀ ((Real.exp_pos _).trans_le hlow) (Real.exp_pos _), ← Real.exp_neg]
  exact hlow

private example : Real.exp 0 ≤ ‖(1 : ℂ)‖ :=
  exp_le_norm_of_hasProd (α := Empty) (hasProd_empty (f := fun _ => (1 : ℂ)))
    (c := fun _ => 0) (fun e => e.elim) (fun s => by simp [Finset.eq_empty_of_isEmpty s])

private example : ‖((2 : ℂ)⁻¹)‖ ≤ Real.exp 0 :=
  hasProd_norm_inv_le_exp_of_pointwise_le_exp (hasProd_unique (fun _ : Unit => (2 : ℂ)))
    (fun _ => by norm_num) (b := fun _ => 0) (B := 0) (fun _ => by norm_num) (fun _ => by simp)

end Cslib.ForMathlib.Complex
