/-
Copyright (c) 2026 Samuel Schlesinger, Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CuttingPlanes

/-!
# Partitioning integer linear inequalities across two variable sets

For any variable partition map `e : V → X ⊕ Y`, the finite-support linear form of an integer
inequality `I : Ineq V` splits cleanly into a left partial sum depending only on `x : X → Bool`
and a right partial sum depending only on `y : Y → Bool`. Checking whether `I` is violated on
`Sum.elim x y ∘ e` reduces to a single integer comparison between those two local quantities,
with no finiteness assumption on `X` or `Y`.

## Main definitions

* `Cslib.Logic.PL.Ineq.leftSumOn`: left-side partial sum of a finitely supported linear form
  under `e : V → X ⊕ Y`.
* `Cslib.Logic.PL.Ineq.rightSumOn`: right-side partial sum of a finitely supported linear form
  under `e : V → X ⊕ Y`.

## Main results

* `Cslib.Logic.PL.Ineq.lhs_comp_eq_leftSumOn_add_rightSumOn`: additive decomposition of
  `I.lhs (Sum.elim x y ∘ e)`.
* `Cslib.Logic.PL.Ineq.leftSumOn_lt_sub_rightSumOn_iff`: violation of `I` under
  `Sum.elim x y ∘ e` as a local comparison `leftSumOn < bound - rightSumOn`.
* `Cslib.Logic.PL.Ineq.leftSum_lt_sub_rightSum_iff`: specialization to `I : Ineq (X ⊕ Y)`.
-/

public section

namespace Cslib.Logic.PL.Ineq

noncomputable section

/-- Left-side partial sum of the finitely supported integer linear form `a` under a partition map
`e : V → X ⊕ Y`. -/
@[expose] def leftSumOn {V X Y : Type*} (e : V → X ⊕ Y) (a : V →₀ ℤ) (x : X → Bool) : ℤ :=
  a.sum fun v c => match e v with | .inl u => c * (x u).toInt | .inr _ => 0

/-- Right-side partial sum of the finitely supported integer linear form `a` under a partition map
`e : V → X ⊕ Y`. -/
@[expose] def rightSumOn {V X Y : Type*} (e : V → X ⊕ Y) (a : V →₀ ℤ) (y : Y → Bool) : ℤ :=
  a.sum fun v c => match e v with | .inl _ => 0 | .inr w => c * (y w).toInt

/-- Decomposition of `I.lhs (Sum.elim x y ∘ e)` into left and right local partial sums. -/
theorem lhs_comp_eq_leftSumOn_add_rightSumOn {V X Y : Type*} (e : V → X ⊕ Y) (I : Ineq V)
    (x : X → Bool) (y : Y → Bool) :
    I.lhs (Sum.elim x y ∘ e) = leftSumOn e I.coeff x + rightSumOn e I.coeff y := by
  rw [Ineq.lhs_eq_finsuppSum, leftSumOn, rightSumOn, Finsupp.sum, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases h : e v <;> simp [Function.comp_apply, h]

/-- Violation of `I` under `Sum.elim x y ∘ e` is equivalent to comparing the left partial sum
against `I.bound - rightSumOn e I.coeff y`. -/
theorem leftSumOn_lt_sub_rightSumOn_iff {V X Y : Type*} (e : V → X ⊕ Y) (I : Ineq V)
    (x : X → Bool) (y : Y → Bool) :
    leftSumOn e I.coeff x < I.bound - rightSumOn e I.coeff y ↔ ¬ I.Holds (Sum.elim x y ∘ e) := by
  rw [Ineq.Holds, lhs_comp_eq_leftSumOn_add_rightSumOn]
  omega

/-- Violation of `I : Ineq (X ⊕ Y)` under `Sum.elim x y` is equivalent to comparing the left
partial sum against `I.bound - rightSumOn id I.coeff y`. -/
theorem leftSum_lt_sub_rightSum_iff {X Y : Type*} (I : Ineq (X ⊕ Y))
    (x : X → Bool) (y : Y → Bool) :
    leftSumOn id I.coeff x < I.bound - rightSumOn id I.coeff y ↔ ¬ I.Holds (Sum.elim x y) :=
  leftSumOn_lt_sub_rightSumOn_iff id I x y

end

end Cslib.Logic.PL.Ineq
