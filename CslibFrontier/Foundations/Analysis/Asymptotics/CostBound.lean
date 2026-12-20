/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Real
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Tactic.LinarithCast

/-!
# Asymptotic cost bounds

`Cslib.CostIsBigO l g size cost` says that the cost of every input is bounded by one cost
function of its size, chosen before the input: some monotone, nonnegative `f` with `f =O[l] g`
satisfies `cost a ≤ f (size a)` for all `a`. This is the form of asymptotic cost specification
used by Guéneau, Charguéraud and Pottier [GueneauChargueraudPottier2018]. Because `f` is chosen
once, the statement is `∃ f, ∀ a`. Inductive reasoning with "`O(1) + O(1) = O(1)`" proves
`∀ a, ∃ c` instead, which is unsound as a cost claim. The filter makes multivariate bounds
explicit: for example, `atTop` on `ℕ × ℕ` for a bound in two size parameters.

Exact constants are proved internally and exported in this form: `CostIsBigO.of_le_nat` turns an
exact natural-number bound into an asymptotic one.

## Main definitions

* `Cslib.CostIsBigO`: a cost bounded by a monotone, nonnegative function that is `O(g)` along a
  filter.

## Main results

* `Cslib.CostIsBigO.of_le_nat`: export an exact monotone natural-number bound.
* `Cslib.CostIsBigO.id`: the size function itself is `O(size)`.
* `Cslib.CostIsBigO.of_le_add_mul_of_mono`: an affine bound `a + b * F (size x)` for an eventually
  positive monotone `F = O(g)` is `O(g)`.
* `Cslib.CostIsBigO.of_le_add_mul`: an affine bound `a + b * size` is `O(size)`.
* `Cslib.CostIsBigO.mono`: a smaller cost has the same bound.
* `Cslib.CostIsBigO.trans_isBigO`: weaken the comparison function.

## References

* [A. Guéneau, A. Charguéraud and F. Pottier, *A Fistful of Dollars: Formalizing Asymptotic
  Complexity Claims via Deductive Program Verification*][GueneauChargueraudPottier2018]
-/

@[expose] public section

open Asymptotics Cslib.ForMathlib.Asymptotics

namespace Cslib

variable {α ι : Type*} [Preorder ι]

/-- The cost of every input `a` is at most `f (size a)` for one monotone, nonnegative cost
function `f` with `f =O[l] g`. -/
def CostIsBigO (l : Filter ι) (g : ι → ℝ) (size : α → ι) (cost : α → ℕ) : Prop :=
  ∃ f : ι → ℝ, Monotone f ∧ 0 ≤ f ∧ f =O[l] g ∧ ∀ a, (cost a : ℝ) ≤ f (size a)

namespace CostIsBigO

variable {l : Filter ι} {g : ι → ℝ} {size : α → ι} {cost : α → ℕ}

/-- An exact monotone natural-number bound that is `O(g)` gives an asymptotic cost bound. -/
theorem of_le_nat {F : ι → ℕ} (hF : Monotone F) (hO : (fun n => (F n : ℝ)) =O[l] g)
    (h : ∀ a, cost a ≤ F (size a)) : CostIsBigO l g size cost :=
  ⟨fun n => F n, fun _ _ hab => Nat.cast_le.mpr (hF hab), fun _ => Nat.cast_nonneg _, hO,
    fun a => Nat.cast_le.mpr (h a)⟩

/-- The size function itself is `O(size)` along any filter. -/
theorem id {l : Filter ℕ} {size : α → ℕ} :
    CostIsBigO l (fun n : ℕ => (n : ℝ)) size size :=
  of_le_nat monotone_id (isBigO_refl _ _) fun _ => le_rfl

/-- A cost below a bounded cost has the same bound. -/
theorem mono {cost' : α → ℕ} (h : CostIsBigO l g size cost) (hle : ∀ a, cost' a ≤ cost a) :
    CostIsBigO l g size cost' := by
  obtain ⟨f, hf, hf0, hO, hb⟩ := h
  exact ⟨f, hf, hf0, hO, fun a => (Nat.cast_le.mpr (hle a)).trans (hb a)⟩

/-- A cost that is `O(g)` is `O(g')` whenever `g =O[l] g'`. -/
theorem trans_isBigO {g' : ι → ℝ} (h : CostIsBigO l g size cost) (hg : g =O[l] g') :
    CostIsBigO l g' size cost := by
  obtain ⟨f, hf, hf0, hO, hb⟩ := h
  exact ⟨f, hf, hf0, hO.trans hg, hb⟩

/-- A cost at most `a + b * F (size x)` for an eventually positive monotone `F = O(g)` satisfies
`CostIsBigO l g size cost`. -/
theorem of_le_add_mul_of_mono {F : ι → ℕ}
    (hF : Monotone F) (hF1 : ∀ᶠ n in l, 1 ≤ F n)
    (hO : (fun n => (F n : ℝ)) =O[l] g)
    (a b : ℕ) (h : ∀ x, cost x ≤ a + b * F (size x)) :
    CostIsBigO l g size cost := by
  refine of_le_nat (F := fun n => a + b * F n)
    (fun _ _ hmn => Nat.add_le_add_left (Nat.mul_le_mul_left b (hF hmn)) a)
    ((IsBigO.of_eventually_le_mul ((a + b : ℕ) : ℝ)
      (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_).trans hO) h
  filter_upwards [hF1] with n hn
  cast_nlinarith [hn]

/-- A cost at most `a + b * size` is `O(size)` along `atTop`. -/
theorem of_le_add_mul {size : α → ℕ} (a b : ℕ) (h : ∀ x, cost x ≤ a + b * size x) :
    CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ)) size cost :=
  of_le_add_mul_of_mono monotone_id (Filter.eventually_ge_atTop 1) (isBigO_refl _ _) a b h

end CostIsBigO

end Cslib
