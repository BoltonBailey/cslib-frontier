/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonDual
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval

/-!
# Reed–Solomon codes on roots of unity

For positive `n`, let the evaluation points be the `n` distinct roots of `X ^ n - 1`.
The dual weights are the points divided by `n`. Thus the Reed–Solomon code of dimension
`n - r` is cut out by the checks with exponents `1, …, r` over any field containing these roots.

Beyond the first period the checks repeat. With at least `n` checks the dimension
is zero, including when the set of points is empty.

## Main results

* `Cslib.Code.mem_reedSolomon_iff_syndromes_of_pow_eq_one` specializes
  `Cslib.Code.LinearCodeIOPP.mem_reedSolomon_iff_orthog` to the roots of unity.
  The proof is an original derivation using the derivative of the nodal polynomial.
-/

public section

namespace Cslib.Code

open Finset Polynomial Lagrange

variable {F : Type*} [Field F] {n r : ℕ} {x : Fin n → F}

private theorem prod_sub_mul_eq_of_pow_eq_one (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ n = 1) (i : Fin n) :
    (∏ j ∈ univ.erase i, (x i - x j)) * x i = (n : F) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have nodal_eq : nodal univ x = X ^ n - 1 := by
    refine (ForMathlib.Lagrange.eq_nodal_of_monic hinj.injOn
      (monic_X_pow_sub_one hn.ne') ?_ (fun j _ => ?_)).symm
    · rw [← C_1 (R := F), natDegree_X_pow_sub_C, card_univ, Fintype.card_fin]
    · rw [eval_sub, eval_pow, eval_X, hx, eval_one, sub_self]
  rw [← eval_nodal, ← eval_nodal_derivative_eval_node_eq (mem_univ i), nodal_eq,
    derivative_sub, derivative_one, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow,
    eval_X, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn, hx, mul_one]

/-- On the full set of roots of unity, dimension `n - r` is characterized by the first `r`
positive power checks. For positive length, distinctness makes the common factor `n` nonzero. -/
theorem mem_reedSolomon_iff_syndromes_of_pow_eq_one (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ n = 1) (c : Fin n → F) :
    c ∈ reedSolomon x (n - r) ↔ ∀ j < r, ∑ i, c i * x i ^ (1 + j) = 0 := by
  refine (LinearCodeIOPP.mem_reedSolomon_iff_orthog (Nat.sub_le n r) hinj c).trans ?_
  simp only [Fin.forall_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hprod (i : Fin n) : (∏ j ∈ univ.erase i, (x i - x j)) ≠ 0 := by
    simpa only [nodalWeight_eq_eval_nodal_erase_inv, eval_nodal, ne_eq, inv_eq_zero] using
      nodalWeight_ne_zero hinj.injOn (mem_univ i)
  have hw (i : Fin n) : (n : F) * (∏ j ∈ univ.erase i, (x i - x j))⁻¹ = x i := by
    rw [← prod_sub_mul_eq_of_pow_eq_one hinj hx i, mul_comm _ (x i),
      mul_inv_cancel_right₀ (hprod i)]
  have hcast : (n : F) ≠ 0 := by
    let i : Fin n := ⟨0, hn⟩
    rw [← prod_sub_mul_eq_of_pow_eq_one hinj hx i]
    exact mul_ne_zero (hprod i) (ne_zero_pow hn.ne' ((hx i).trans_ne one_ne_zero))
  have check (j : ℕ) :
      (∑ i, c i * (∏ l ∈ univ.erase i, (x i - x l))⁻¹ * x i ^ j) = 0 ↔
        (∑ i, c i * x i ^ (1 + j)) = 0 := by
    rw [← mul_eq_zero_iff_left hcast, Finset.mul_sum]
    apply iff_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_left_comm (n : F), hw, mul_assoc, pow_add, pow_one]
  simp only [check]
  constructor
  · intro h j hj
    have hj' := Nat.mod_lt j hn
    have hle := Nat.mod_le j n
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h (j % n) (by omega))
    rw [pow_add, pow_add, pow_eq_pow_mod j (hx i)]
  · exact fun h j hj => h j (by omega)

end Cslib.Code
