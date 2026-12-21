/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import CslibFrontier.Foundations.Data.Polynomial.TaperedHermite
import Mathlib.Algebra.Field.ZMod -- shake: keep (provides `Field (ZMod 7)` instance)
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

/-!
# The value of a polynomial at any point from its values at the nodes: checked instances

An ordinary `module` client of `CslibFrontier.Foundations.Data.Polynomial.LagrangeEval`
([BonehShoup2023], Lemma 22.1 and Corollary 22.2).

* Over `ℚ`, the weights of the nodes `1, 2, 3` at the point `4` are `1, -3, 3`, and every
  polynomial of degree at most two satisfies `f(4) = f(1) - 3 f(2) + 3 f(3)`.
* Both hypotheses of `Lagrange.eval_eq_sum_eval_basis_mul_eval` are needed: the identity fails for
  `X ^ 3` on three nodes, and repeated nodes admit no recovery weights for polynomials of degree
  below `2`.
* Over `ZMod 7`, the weights of the nodes `1, 2` at `5` are `4` and `4`, and the module form holds
  in `ZMod 7 × ZMod 7`.
-/

namespace CslibFrontierTests.LagrangeEval

open Polynomial Finset

/-- Nodes `1, 2, 3` over `ℚ`. -/
def nodes : Fin 3 → ℚ := fun i => ((i : ℕ) : ℚ) + 1

theorem nodes_injective : Function.Injective nodes := by
  intro i j h
  have : ((i : ℕ) : ℚ) = (j : ℕ) := by simpa [nodes] using h
  exact Fin.ext (by exact_mod_cast this)

theorem erase_zero : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
theorem erase_one : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
theorem erase_two : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide

/-! ### The weights of the nodes `1, 2, 3` at the point `4` are `1, -3, 3` -/

example : (Lagrange.basis univ nodes 0).eval 4 = 1 := by
  rw [Lagrange.eval_basis, erase_zero]; norm_num [nodes]

example : (Lagrange.basis univ nodes 1).eval 4 = -3 := by
  rw [Lagrange.eval_basis, erase_one]; norm_num [nodes]

example : (Lagrange.basis univ nodes 2).eval 4 = 3 := by
  rw [Lagrange.eval_basis, erase_two]; norm_num [nodes]

/-- Lemma 22.1 on a quadratic: `f(4) = f(1) - 3 f(2) + 3 f(3)` for every `f` of degree at most
two. -/
example {f : ℚ[X]} (hf : f.natDegree ≤ 2) :
    f.eval 4 = f.eval 1 - 3 * f.eval 2 + 3 * f.eval 3 := by
  have hdeg : f.degree < #(univ : Finset (Fin 3)) := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf)
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval nodes_injective.injOn hdeg 4]
  simp only [Lagrange.eval_basis, Fin.sum_univ_three, erase_zero, erase_one, erase_two]
  norm_num [nodes]
  ring

/-! ### Both hypotheses are needed -/

/-- The degree bound is needed: `X ^ 3` has degree `3 = #s`, and the combination of its values at
`1, 2, 3` with the weights at `0` is `6`, not `0`. -/
example : ¬ ((X ^ 3 : ℚ[X]).eval 0 = ∑ i : Fin 3,
    (Lagrange.basis univ nodes i).eval 0 * (X ^ 3 : ℚ[X]).eval (nodes i)) := by
  simp only [Lagrange.eval_basis, Fin.sum_univ_three, erase_zero, erase_one, erase_two]
  norm_num [nodes]

/-- Injectivity of the nodes is needed, independent of Lean's `div_zero` convention: with both
nodes equal to `1`, the polynomials `1` and `X` both have degree below `2` and agree at both nodes
(`1`), yet differ at `5` (`1 ≠ 5`), so no weights `w : Fin 2 → ℚ` can recover `f.eval 5` from
`(f.eval (v i))_{i : Fin 2}` for all `f` of degree below `2`. -/
example : ¬ ∃ w : Fin 2 → ℚ, ∀ f : ℚ[X], f.degree < #(univ : Finset (Fin 2)) →
    f.eval 5 = ∑ i : Fin 2, w i * f.eval ((fun _ : Fin 2 => (1 : ℚ)) i) := by
  rintro ⟨w, hw⟩
  have h1 : (1 : ℚ[X]).degree < #(univ : Finset (Fin 2)) := by
    rw [card_univ, Fintype.card_fin, degree_one]
    decide
  have hX : (X : ℚ[X]).degree < #(univ : Finset (Fin 2)) := by
    rw [card_univ, Fintype.card_fin, degree_X]
    decide
  have h1_eq := hw 1 h1
  have hX_eq := hw X hX
  simp only [eval_one, eval_X] at h1_eq hX_eq
  have hne : (1 : ℚ) = 5 := h1_eq.trans hX_eq.symm
  norm_num at hne

/-- In particular, `Lagrange.basis` on the repeated nodes `fun _ : Fin 2 => (1 : ℚ)` evaluates to
`0` purely via Lean's `div_zero` totalization (`(5 - 1) / (1 - 1) = 4 / 0 = 0`), so the formula
does not recover the constant polynomial `1` at `5`. -/
example : ¬ ((1 : ℚ[X]).eval 5 = ∑ i : Fin 2,
    (Lagrange.basis univ (fun _ : Fin 2 => (1 : ℚ)) i).eval 5 * (1 : ℚ[X]).eval 1) := by
  simp [Lagrange.eval_basis]

/-! ### Over `ZMod 7`, and in a module -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over `ZMod 7`, the weight of the node `1` among the nodes `1, 2` at the point `5` is `4`. -/
example : (Lagrange.basis ({0, 1} : Finset (Fin 2)) (fun i => ((i : ℕ) : ZMod 7) + 1) 0).eval 5
    = 4 := by
  have h : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [Lagrange.eval_basis, h, prod_singleton, div_eq_iff (by decide)]; decide

/-- The weight of the node `2` among the nodes `1, 2` at the point `5` is also `4`. -/
example : (Lagrange.basis ({0, 1} : Finset (Fin 2)) (fun i => ((i : ℕ) : ZMod 7) + 1) 1).eval 5
    = 4 := by
  have h : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Lagrange.eval_basis, h, prod_singleton, div_eq_iff (by decide)]; decide

/-- The identity behind Corollary 22.2 in the module `ZMod 7 × ZMod 7`, for the polynomial
`3 X + 2`, the nodes `1, 2`, the point `5` and `h = (1, 3)`. -/
example : (C 3 * X + C 2 : (ZMod 7)[X]).eval 5 • ((1, 3) : ZMod 7 × ZMod 7) =
    ∑ i : Fin 2, (Lagrange.basis univ (fun i : Fin 2 => ((i : ℕ) : ZMod 7) + 1) i).eval 5 •
      (C 3 * X + C 2 : (ZMod 7)[X]).eval (((i : ℕ) : ZMod 7) + 1) • ((1, 3) : ZMod 7 × ZMod 7) :=
  Lagrange.eval_smul_eq_sum_eval_basis_smul (v := fun i : Fin 2 => ((i : ℕ) : ZMod 7) + 1)
    (by decide : Function.Injective fun i : Fin 2 => ((i : ℕ) : ZMod 7) + 1).injOn
    (by rw [card_univ, Fintype.card_fin]
        exact degree_linear_le.trans_lt (by exact_mod_cast (by decide : 1 < 2))) 5 _

/-- Both sides of the previous example are `(3, 2)`: `f(5) = 3`, and `f(1) = 5`, `f(2) = 1` with
the weights `4, 4` give `4 • 5 • h + 4 • 1 • h = 3 • h`. -/
example : (C 3 * X + C 2 : (ZMod 7)[X]).eval 5 • ((1, 3) : ZMod 7 × ZMod 7) = (3, 2) := by
  simp only [eval_add, eval_C, eval_mul, eval_X]
  decide

end CslibFrontierTests.LagrangeEval

/-! ## Consolidated tests from `Data/Polynomial/RingLagrange.lean` -/

/-! Tests for Lagrange interpolation over a commutative ring. -/

namespace CslibFrontierTests.RingLagrange

open Polynomial Lagrange

/-! ### Interpolation over `ZMod 8`, which is not a domain -/

/-- The nodes `0` and `1` of `ZMod 8` differ by a unit. -/
theorem pairwise_isUnit :
    ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise
      fun i j => IsUnit ((![0, 1] : Fin 2 → ZMod 8) i - ![0, 1] j) := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp
  · simp
  · exact absurd rfl hij

/-- The interpolant of the values `3, 5` at `0, 1` takes those values. -/
example : (ringInterpolate Finset.univ (![0, 1] : Fin 2 → ZMod 8) ![3, 5]).eval 0 = 3 ∧
    (ringInterpolate Finset.univ (![0, 1] : Fin 2 → ZMod 8) ![3, 5]).eval 1 = 5 :=
  ⟨eval_ringInterpolate_at_node (i := 0) pairwise_isUnit _ (Finset.mem_univ (0 : Fin 2)),
    eval_ringInterpolate_at_node (i := 1) pairwise_isUnit _ (Finset.mem_univ (1 : Fin 2))⟩

/-- A linear polynomial over `ZMod 8` is the interpolant of its values at `0` and `1`. -/
example : (C 3 + C 2 * X : (ZMod 8)[X]) =
    ringInterpolate Finset.univ (![0, 1] : Fin 2 → ZMod 8)
      (fun i => (C 3 + C 2 * X : (ZMod 8)[X]).eval (![0, 1] i)) :=
  eq_ringInterpolate pairwise_isUnit ((degree_add_le _ _).trans_lt (max_lt
    (degree_C_le.trans_lt (by decide)) ((degree_C_mul_X_le _).trans_lt (by decide))))

/-! ### Unit differences are needed -/

/-- Over `ZMod 4`, the nodes `0` and `2` differ by the non-unit `2`, and the nonzero polynomial
`2 X` of degree below two vanishes at both: uniqueness fails without unit differences. -/
example : (C 2 * X : (ZMod 4)[X]).eval 0 = 0 ∧ (C 2 * X : (ZMod 4)[X]).eval 2 = 0 ∧
    (C 2 * X : (ZMod 4)[X]) ≠ 0 := by
  refine ⟨by simp, by simp only [eval_mul, eval_C, eval_X]; decide, fun h => ?_⟩
  have := congrArg (·.coeff 1) h
  simp only [coeff_C_mul, coeff_X_one, mul_one, coeff_zero] at this
  exact absurd this (by decide)

end CslibFrontierTests.RingLagrange

/-! ## Consolidated tests from `Data/Polynomial/TaperedHermite.lean` -/

-- Regression tests intentionally export no declarations.

/-! Tests for the two-adic size of tapered Hermite basis values on the dyadic grid. -/

namespace CslibFrontierTests.TaperedHermite

open Finset Polynomial
open Cslib.ForMathlib (sum_Ico_erase_zero_padicValInt_two)
open Cslib.ForMathlib.Polynomial (hermiteBasis padicValRat_eval_zero_hermiteBasis_dyadic
  neg_le_padicValRat_eval_zero_hermiteBasis_taper)

/-! ### Valuations on the grid `[-4, 4)`

The nonzero points `-4, -3, -2, -1, 1, 2, 3` have 2-adic valuations `2, 0, 1, 0, 0, 1, 0`: the
valuation `j ≤ 2` occurs `2 ^ (2 - j)` times. -/

example : ∑ q ∈ (Ico (-(2 : ℤ) ^ 2) (2 ^ 2)).erase 0, (padicValInt 2 q : ℤ) = 4 := by
  rw [sum_Ico_erase_zero_padicValInt_two 2 fun j => (j : ℤ)]
  decide

example : ∑ q ∈ (Ico (-(2 : ℤ) ^ 2) (2 ^ 2)).erase 0, ((padicValInt 2 q : ℤ) - 1) ^ 2 = 5 := by
  rw [sum_Ico_erase_zero_padicValInt_two 2 fun j => ((j : ℤ) - 1) ^ 2]
  decide

/-! ### A tapered basis value

On `[-4, 4)`, give a node of valuation `j` the multiplicity `2 - j` (the taper `h = 1`, `u = 2`).
For the node `t = 1`,
`E_1(0) = (3/4) ^ 2 (2/3) (1/2) ^ 2 (2) (3/2) ^ 2 = 27 / 64`, from the factors
`-q / (1 - q)` at `q = -3, -2, -1, 2, 3` (the node `-4` has multiplicity `0`). So
`v₂ (E_1(0)) = -6`, which the closed form gives as `2 ^ 1 * 1 * (1 - 2) + 2 ^ 0 * 2 * (0 - 2)`. -/

private theorem padicValInt_two_neg_four : padicValInt 2 (-4) = 2 := by
  rw [padicValInt, Int.natAbs_neg, show Int.natAbs 4 = 2 ^ 2 from rfl, Nat.multiplicity_prime_pow]

private theorem padicValInt_two_two : padicValInt 2 2 = 1 :=
  padicValInt.self (by norm_num)

private theorem padicValInt_two_neg_two : padicValInt 2 (-2) = 1 := by
  rw [padicValInt, Int.natAbs_neg]
  exact padicValInt_two_two

private theorem padicValInt_two_odd {z : ℤ} (hz : ¬(2 : ℤ) ∣ z) : padicValInt 2 z = 0 :=
  padicValInt.eq_zero_of_not_dvd (p := 2) (by exact_mod_cast hz)

/-- The basis value, computed directly from the product. -/
example : (hermiteBasis ((Ico (-(2 : ℤ) ^ 2) (2 ^ 2)).erase 0) (fun q : ℤ => (q : ℚ))
    (fun q => 2 - padicValInt 2 q) 1).eval 0 = 27 / 64 := by
  rw [eval_hermiteBasis, show ((Ico (-(2 : ℤ) ^ 2) (2 ^ 2)).erase 0).erase 1 =
    {-4, -3, -2, -1, 2, 3} by decide]
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_insert (by decide), prod_singleton, padicValInt_two_neg_four,
    padicValInt_two_neg_two, padicValInt_two_two, padicValInt_two_odd (z := -3) (by decide),
    padicValInt_two_odd (z := -1) (by decide), padicValInt_two_odd (z := 3) (by decide)]
  norm_num [Ring.inverse_eq_inv]

example : padicValRat 2 (27 / 64) = -6 := by
  rw [padicValRat.div (by norm_num) (by norm_num), show (27 : ℚ) = ((27 : ℕ) : ℚ) by norm_num,
    show (64 : ℚ) = ((2 ^ 6 : ℕ) : ℚ) by norm_num, padicValRat.of_nat, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by decide), Nat.multiplicity_prime_pow]
  norm_num

/-- The closed form of (D.10) gives the same valuation. -/
example : padicValRat 2 ((hermiteBasis ((Ico (-(2 : ℤ) ^ 2) (2 ^ 2)).erase 0)
    (fun q : ℤ => (q : ℚ)) (fun q => 2 - padicValInt 2 q) 1).eval 0) = -6 := by
  rw [padicValRat_eval_zero_hermiteBasis_dyadic (fun j => 2 - j) (by decide) one_ne_zero,
    padicValInt.one]
  decide

/-- The bound (D.10) for the taper `h = 1`, `u = 2`: `-6 * 1 * 2 ^ 2 ≤ v₂ (E_1(0)) = -6`. -/
example : -(6 * (1 : ℤ) * 2 ^ 2) ≤
    padicValRat 2 ((hermiteBasis ((Ico (-(2 : ℤ) ^ 2) (2 ^ 2)).erase 0)
      (fun q : ℤ => (q : ℚ)) (fun q => 1 * (2 - padicValInt 2 q)) 1).eval 0) := by
  have := neg_le_padicValRat_eval_zero_hermiteBasis_taper (a := 2) 2 1 (by decide) one_ne_zero
  rwa [padicValInt.one] at this

end CslibFrontierTests.TaperedHermite
