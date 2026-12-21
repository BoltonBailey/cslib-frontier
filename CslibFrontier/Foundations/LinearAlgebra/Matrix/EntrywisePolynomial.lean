/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.AlonPerturbedIdentityAndXorSplitting
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import Mathlib.Tactic.Ring

/-!
# Rank after applying a polynomial to each entry

The space of monomials in `r` variables of degree **at most** `d` has size
`(r + d).choose d`. For a rank-`r` matrix, sum the homogeneous Hadamard-power bounds
to get the same bound on the rank after polynomial evaluation. Coefficients can vary by
row because scaling the rows of each Hadamard power acts linearly on its column space.

## Main results

* `Cslib.ForMathlib.Matrix.rank_row_eval_le_choose`: row-dependent polynomial evaluation of degree
  at most `d` produces a matrix of rank at most `(M.rank + d).choose d`.
* `Cslib.ForMathlib.Matrix.rank_row_col_sign_le`: a product of row and column polynomials with a
  common constant term on either side evaluates a sign test on an entrywise product. The cost
  for degrees `s,t` is the product of the two homogeneous monomial counts at degree `s + t`.
-/

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

/-- Applying a polynomial of degree at most `d` to each row of a rank-`r` matrix gives rank
at most `(r + d).choose d`. The polynomial may depend arbitrarily on the row, including
when the row index type is infinite. -/
public theorem rank_row_eval_le_choose {K α β : Type*} [Field K] [Finite β]
    (M : Matrix α β K) (p : α → Polynomial K) {d : ℕ} (hp : ∀ i, (p i).natDegree ≤ d) :
    (Matrix.of fun i j => (p i).eval (M i j)).rank ≤ (M.rank + d).choose d := by
  let T (k : ℕ) : (α → K) →ₗ[K] (α → K) :=
    LinearMap.pi fun i => (p i).coeff k • LinearMap.proj i
  let A (k : ℕ) := M.map fun x => x ^ k
  let B (k : ℕ) := Matrix.of fun i j => T k ((A k).col j) i
  have h : (Matrix.of fun i j => (p i).eval (M i j)) =
      ∑ k ∈ Finset.range (d + 1), B k := by
    ext i j
    rw [Matrix.sum_apply]
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp i)) _
  rw [h]
  refine (rank_finset_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (d + 1), M.rank.multichoose k := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : (B k).rank ≤ (A k).rank := by
        have := Module.Finite.span_of_finite K (Set.finite_range (A k).col)
        have hm := Submodule.finrank_map_le (T k) (Submodule.span K (Set.range (A k).col))
        rw [Submodule.map_span, ← Set.range_comp] at hm
        exact hm
      rw [Nat.multichoose_eq]
      exact hk.trans (rank_hadamardPow_le_choose M)
    _ = (M.rank + d).choose d := by
      rw [Nat.sum_range_multichoose, Nat.add_comm d M.rank]
      exact Nat.choose_symm_of_eq_add rfl

/-- Rank bound for twice a product of row and column evaluations minus one.
When either side has a common constant term, the degree-zero coefficient matrix
remains an outer product after subtracting one. Each other degree pair scales
the product of two Hadamard powers by an outer product. We count homogeneous
monomials separately in each factor of the entrywise product. -/
public theorem rank_row_col_sign_le {K α β : Type*} [Field K] [Finite β]
    (M G : Matrix α β K) (p : α → Polynomial K) (q : β → Polynomial K) {a b : ℕ}
    (hp : ∀ i, (p i).natDegree ≤ a) (hq : ∀ j, (q j).natDegree ≤ b)
    (h0 : (∃ c, ∀ i, (p i).coeff 0 = c) ∨ (∃ c, ∀ j, (q j).coeff 0 = c)) :
    let N := Matrix.of fun i j => M i j * G i j
    (Matrix.of fun i j => 2 * ((p i).eval (N i j) * (q j).eval (N i j)) - 1).rank ≤
      ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1),
        M.rank.multichoose (k + l) * G.rank.multichoose (k + l) := by
  intro N
  let C (k l : ℕ) := Matrix.of fun i j =>
    2 * (p i).coeff k * (q j).coeff l - (if k = 0 ∧ l = 0 then 1 else 0)
  let A (k l : ℕ) := N.map fun x => x ^ (k + l)
  let B (k l : ℕ) := Matrix.of fun i j => C k l i j * A k l i j
  have hentry (i : α) (j : β) (k l : ℕ) :
      B k l i j = 2 * ((p i).coeff k * N i j ^ k * ((q j).coeff l * N i j ^ l)) -
        (if k = 0 then if l = 0 then 1 else 0 else 0) := by
    simp only [A, B, C, Matrix.of_apply, Matrix.map_apply, pow_add]
    by_cases hk : k = 0
    · by_cases hl : l = 0
      · simp [hk, hl, mul_assoc]
      · simp [hk, hl]
        ring
    simp [hk]
    ring
  have he : (Matrix.of fun i j => 2 * ((p i).eval (N i j) * (q j).eval (N i j)) - 1) =
      ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1), B k l := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp i)),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq j)), Finset.sum_mul]
    simp only [hentry, Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
      Finset.mem_range, Nat.succ_pos, ↓reduceIte, Finset.sum_const_zero, Finset.mul_sum]
  rw [he]
  refine (rank_finset_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (rank_finset_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have hC : (C k l).rank ≤ 1 := by
    by_cases h : k = 0 ∧ l = 0
    · obtain ⟨rfl, rfl⟩ := h
      rcases h0 with ⟨c, hc⟩ | ⟨c, hc⟩
      · simpa [C, hc] using
          rank_outer_le_one (fun _ : α => (1 : K)) (fun j => 2 * c * (q j).coeff 0 - 1)
      · simpa [C, hc] using
          rank_outer_le_one (fun i => 2 * (p i).coeff 0 * c - 1) (fun _ : β => (1 : K))
    simpa [C, h] using rank_outer_le_one (fun i => 2 * (p i).coeff k) (fun j => (q j).coeff l)
  refine (rank_hadamard_le (C k l) (A k l)).trans ?_
  refine (Nat.mul_le_mul_right _ hC).trans ?_
  have hA : A k l = Matrix.of fun i j =>
      (M.map fun x => x ^ (k + l)) i j * (G.map fun x => x ^ (k + l)) i j := by
    ext i j
    exact mul_pow (M i j) (G i j) (k + l)
  rw [one_mul, hA, Nat.multichoose_eq, Nat.multichoose_eq]
  exact (rank_hadamard_le _ _).trans
    (Nat.mul_le_mul (rank_hadamardPow_le_choose M) (rank_hadamardPow_le_choose G))

end Cslib.ForMathlib.Matrix
