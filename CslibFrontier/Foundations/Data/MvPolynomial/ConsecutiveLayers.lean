/-
Copyright (c) 2026 Samuel Schlesinger, Shengye Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Shengye Tao
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Tactic.TotalDegree

/-!
# Interpolation on consecutive Hamming layers

The elementary symmetric polynomials form an integral interpolation basis on every
consecutive band of the Boolean cube. The coefficients are integral because a discrete
primitive shifts the binomial basis by one via Pascal’s recurrence.

## Main results

* `Cslib.ForMathlib.MvPolynomial.totalDegree_esymm_le`: the `j`-th elementary symmetric polynomial
  has total degree
  at most `j`.
* `Cslib.ForMathlib.MvPolynomial.eval_esymm_indicator`: at the indicator of `x`, it evaluates to
  `x.card.choose j`.
* `Cslib.exists_multilinear_of_consecutive_weights` prescribes an integer at each weight in a
  band of width `t` with a multilinear polynomial of total degree at most `t - 1`.

## References

* [Alman and Williams, *Probabilistic Rank and Matrix Rigidity*, Lemma 3.2][AlmanWilliams2017]
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open Finset _root_.MvPolynomial

/-- The `j`-th elementary symmetric polynomial has total degree at most `j`. -/
theorem totalDegree_esymm_le (σ R : Type*) [Fintype σ] [CommSemiring R] (j : ℕ) :
    (esymm σ R j).totalDegree ≤ j := by
  rw [esymm]
  refine totalDegree_finsetSum_le fun T hT => ?_
  have := (mem_powersetCard.mp hT).2
  total_degree

/-- A squarefree monomial survives at a Boolean point precisely when its variables
belong to the support of the point. -/
theorem eval_prod_X_indicator {σ R : Type*} [DecidableEq σ] [CommSemiring R] (x T : Finset σ) :
    eval (fun i => if i ∈ x then (1 : R) else 0) (∏ i ∈ T, X i) = if T ⊆ x then 1 else 0 := by
  simp only [map_prod, eval_X, prod_boole, ← subset_iff]

/-- At a Boolean point, the `j`-th elementary symmetric value counts the `j`-subsets of the
support. -/
theorem eval_esymm_indicator {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    (x : Finset σ) (j : ℕ) :
    eval (fun i => if i ∈ x then (1 : R) else 0) (esymm σ R j) = x.card.choose j := by
  have filter_eq : ((univ : Finset σ).powersetCard j).filter (· ⊆ x) = x.powersetCard j := by
    ext s
    simp [and_comm]
  simp only [esymm, map_sum, eval_prod_X_indicator, ← sum_filter, filter_eq, sum_const,
    card_powersetCard, nsmul_eq_mul, mul_one]

end Cslib.ForMathlib.MvPolynomial

namespace Cslib

open Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial (totalDegree_esymm_le eval_esymm_indicator)

/-- Pascal's recurrence makes a discrete primitive of the binomial basis integral. -/
theorem exists_choose_interpolant (k t : ℕ) (value : ℕ → ℤ) :
    ∃ a : Fin t → ℤ, ∀ w, k ≤ w → w < k + t →
      ∑ j : Fin t, a j * (w.choose j : ℤ) = value w := by
  induction t generalizing value with
  | zero => exact ⟨Fin.elim0, fun _ _ _ => by omega⟩
  | succ t ih =>
    obtain ⟨a, ha⟩ := ih (fun w => value (w + 1) - value w)
    let prim (w : ℕ) : ℤ := ∑ j : Fin t, a j * (w.choose (j + 1) : ℤ)
    have hstep (w : ℕ) : prim (w + 1) = prim w + ∑ j : Fin t, a j * (w.choose j : ℤ) := by
      simp only [prim, Nat.choose_succ_succ, Nat.cast_add, mul_add, sum_add_distrib]
      exact add_comm _ _
    refine ⟨Fin.cons (value k - prim k) a, fun w hw upper => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Fin.cons_succ, Fin.val_succ]
    change value k - prim k + prim w = value w
    induction w, hw using Nat.le_induction with
    | base => omega
    | succ w hw prev =>
      rw [hstep, ha w hw (by omega)]
      have := prev (by omega)
      omega

/-- Integer multilinear interpolation on consecutive layers of a Boolean cube.
The value function prescribes one integer per weight in the half-open band.
See [Alman and Williams, Lemma 3.2][AlmanWilliams2017]. -/
theorem exists_multilinear_of_consecutive_weights (n k t : ℕ) (value : ℕ → ℤ) :
    ∃ p : MvPolynomial (Fin n) ℤ, p.totalDegree ≤ t - 1 ∧ (∀ i, p.degreeOf i ≤ 1) ∧
      ∀ x : Finset (Fin n), k ≤ x.card → x.card < k + t →
        eval (fun i => if i ∈ x then (1 : ℤ) else 0) p = value x.card := by
  classical
  obtain ⟨a, ha⟩ := exists_choose_interpolant k t value
  refine ⟨∑ j : Fin t, C (a j) * esymm (Fin n) ℤ j, (by
      refine totalDegree_finsetSum_le fun j _ => ?_
      have := totalDegree_esymm_le (Fin n) ℤ j
      have := j.isLt
      total_degree),
    fun i => (degreeOf_sum_le ..).trans <| Finset.sup_le fun _ _ =>
      (degreeOf_C_mul_le ..).trans <| by
        unfold esymm
        refine (degreeOf_sum_le ..).trans <| Finset.sup_le fun s _ => (degreeOf_prod_le ..).trans ?_
        by_cases hi : i ∈ s <;> simp [degreeOf_X, hi],
    fun x hx hxt => by
      simpa only [map_sum, map_mul, eval_C, eval_esymm_indicator] using ha x.card hx hxt⟩

end Cslib
