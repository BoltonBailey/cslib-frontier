/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.NatDegree
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Polynomial Identities, Power-Sum Recurrences, and Coefficient Bounds

Algebraic and combinatorial foundations for Turán's power-sum method
([Turan1984]; [Montgomery1994]).

## Main definitions

* `Cslib.NumberTheory.TuranPowerSum.truncInvProd`: the truncated power-series inverse of
  `∏ j ∈ range k, (1 - w j * X)` up to degree `m`, built from Mathlib's `MvPolynomial.hsymm`.
* `Cslib.NumberTheory.TuranPowerSum.truncInvProd_def`,
  `Cslib.NumberTheory.TuranPowerSum.coeff_truncInvProd`,
  `Cslib.NumberTheory.TuranPowerSum.truncInvProd_zero`: defining equation, coefficient
  specification, and `k = 0` specialization for `truncInvProd`.

## Main results

* `Cslib.NumberTheory.TuranPowerSum.norm_sum_eval_le_sum_norm_mul_sup`: polynomial coefficient
  `ℓ¹` bound for `‖∑ j, b j * p.eval (z j)‖` when `p` is supported on `[m + 1, m + n]`.
* `Cslib.NumberTheory.TuranPowerSum.norm_aeval_hsymm_fin_le`: binomial bound for evaluated
  complete homogeneous symmetric polynomials on bounded inputs.
* `Cslib.NumberTheory.TuranPowerSum.prod_one_sub_mul_truncInvProd`: Turán's exact telescoping
  remainder identity for `(∏ j ∈ range n, (1 - C (w j) * X)) * truncInvProd w n m`.
* `Cslib.NumberTheory.TuranPowerSum.prod_X_sub_annihilates_powerSum`: Cayley–Hamilton
  annihilation identity for generalized power sums `∑ j, b j * z j ^ ν`.
* `Cslib.NumberTheory.TuranPowerSum.turan_firstMain_const_le`: the analytical constant bound
  `∑ j ∈ range n, (m + j).choose j * 2 ^ j ≤ (2 * Real.exp 1 * (m + n) / n) ^ n`.
* `Cslib.NumberTheory.TuranPowerSum.support_X_pow_mul_subset_Icc`: support localization for
  `X ^ (m + 1) * Q` with `Q.natDegree ≤ n - 1`.

## References

* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
-/

public section

namespace Cslib.NumberTheory.TuranPowerSum

open scoped BigOperators Polynomial
open Finset Polynomial

/-! ### Weighted coefficient-sum evaluation bound -/

/-- If a polynomial `p` over a seminormed commutative ring `R` is supported on `[m + 1, m + n]`,
then `‖∑ j, b j * p.eval (z j)‖` is bounded by `(p.sum fun _ a => ‖a‖)` times the maximum of
`‖∑ j, b j * z j ^ ν‖` over `ν ∈ [m + 1, m + n]`. -/
theorem norm_sum_eval_le_sum_norm_mul_sup {R : Type*} [SeminormedCommRing R]
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → R) (p : R[X])
    (hsupp : ∀ ν ∈ p.support, ν ∈ Finset.Icc (m + 1) (m + n)) :
    ‖∑ j, b j * p.eval (z j)‖ ≤
      (p.sum fun _ a => ‖a‖) *
        (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  have hne : (Finset.Icc (m + 1) (m + n)).Nonempty :=
    ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hid : ∑ j, b j * p.eval (z j) =
      ∑ ν ∈ p.support, p.coeff ν * ∑ j, b j * z j ^ ν := by
    simp_rw [Polynomial.eval_eq_sum, Finset.mul_sum, Polynomial.sum_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hid]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ν ∈ p.support, ‖p.coeff ν * ∑ j, b j * z j ^ ν‖
      ≤ ∑ ν ∈ p.support, ‖p.coeff ν‖ * ‖∑ j, b j * z j ^ ν‖ :=
        Finset.sum_le_sum fun ν _ => norm_mul_le _ _
    _ ≤ ∑ ν ∈ p.support, ‖p.coeff ν‖ *
          (Finset.Icc (m + 1) (m + n)).sup' hne (fun ν => ‖∑ j, b j * z j ^ ν‖) :=
        Finset.sum_le_sum fun ν hν => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖) (hsupp ν hν)) (norm_nonneg _)
    _ = (p.sum fun _ a => ‖a‖) *
          (Finset.Icc (m + 1) (m + n)).sup' hne (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
        rw [← Finset.sum_mul, Polynomial.sum_def]

/-! ### Complete homogeneous symmetric polynomials and Turán's truncation identity -/

private lemma aeval_hsymm_fin_succ {R : Type*} [CommRing R] (w : ℕ → R) (k r : ℕ) :
    MvPolynomial.aeval (fun i : Fin (k + 1) => w i) (MvPolynomial.hsymm (Fin (k + 1)) R (r + 1)) =
      MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R (r + 1)) +
        w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
          (MvPolynomial.hsymm (Fin (k + 1)) R r) := by
  have heq : ∀ {n m : ℕ},
      MvPolynomial.aeval (fun i : Fin n => w i) (MvPolynomial.hsymm (Fin n) R m) =
        ∑ s : Sym (Fin n) m, (s.val.map (fun i : Fin n => w i.val)).prod := fun {n m} => by
    simp only [MvPolynomial.hsymm, map_sum, ← Multiset.prod_hom', MvPolynomial.aeval_X]
  rw [heq, heq, heq]
  let eInv : Sym (Option (Fin k)) r ⊕ Sym (Fin k) (r + 1) ≃ Sym (Fin (k + 1)) (r + 1) :=
    (symOptionSuccEquiv (α := Fin k) (n := r)).symm.trans
      (Sym.equivCongr finSuccEquivLast.symm)
  let f : Sym (Option (Fin k)) r ⊕ Sym (Fin k) (r + 1) → R := fun x => match x with
    | Sum.inl s =>
        w k * ((s.map finSuccEquivLast.symm).val.map (fun i => w i.val)).prod
    | Sum.inr s => (s.val.map (fun i : Fin k => w i.val)).prod
  have hmatch : ∀ x, f x = ((eInv x).val.map (fun i : Fin (k + 1) => w i.val)).prod := by
    intro x
    cases x with
    | inl s =>
        change f (Sum.inl s) =
          (((none ::ₛ s).map finSuccEquivLast.symm).val.map (fun i => w i.val)).prod
        dsimp only [f]
        simp [Sym.coe_map, Sym.coe_cons]
    | inr s =>
        change f (Sum.inr s) =
          (((s.map Function.Embedding.some).map finSuccEquivLast.symm).val.map
            (fun i => w i.val)).prod
        dsimp only [f]
        simp [Sym.coe_map]
  rw [← Fintype.sum_equiv eInv f _ hmatch, Fintype.sum_sum_type, add_comm]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Sym.equivCongr finSuccEquivLast.symm) _ _ fun _ => rfl

private lemma norm_multiset_prod_le_one {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (m : Multiset R) (hm : ∀ x ∈ m, ‖x‖ ≤ 1) :
    ‖m.prod‖ ≤ 1 := by
  induction m using Quotient.inductionOn with | _ l =>
  exact_mod_cast (List.nnNorm_prod_le l).trans
    ((List.prod_le_pow_length (l.map nnNorm) 1 fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hm x hx).trans_eq (one_pow _))

/-- Upper bound `‖h_r(w_0, …, w_{k-1})‖ ≤ (k + r - 1).choose r` whenever `‖w_i‖ ≤ 1`. -/
theorem norm_aeval_hsymm_fin_le {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (w : ℕ → R) (k r : ℕ) (hw : ∀ i < k, ‖w i‖ ≤ 1) :
    ‖MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R r)‖ ≤
      ((k + r - 1).choose r : ℝ) := by
  simp only [MvPolynomial.hsymm, map_sum, ← Multiset.prod_hom', MvPolynomial.aeval_X]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ s ∈ (Finset.univ : Finset (Sym (Fin k) r)),
      ‖(s.val.map (fun i : Fin k => w i)).prod‖ ≤ (1 : ℝ) := fun s _ =>
    norm_multiset_prod_le_one _ fun x hx => by
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact hw i i.isLt
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Sym.card_sym_eq_choose,
    Fintype.card_fin]

/-- Truncated power-series inverse of `∏ j ∈ range k, (1 - w j * X)` up to degree `m`. -/
noncomputable def truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (k m : ℕ) : R[X] :=
  ∑ r ∈ range (m + 1),
    C (MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R r)) * X ^ r

/-- Defining formula for `truncInvProd`. -/
theorem truncInvProd_def {R : Type*} [CommRing R] (w : ℕ → R) (k m : ℕ) :
    truncInvProd w k m = ∑ r ∈ range (m + 1),
      C (MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R r)) * X ^ r := by
  unfold truncInvProd
  rfl

/-- Coefficient specification for `truncInvProd`. -/
theorem coeff_truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (k m r : ℕ) :
    (truncInvProd w k m).coeff r =
      if r ≤ m then
        MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R r)
      else 0 := by
  unfold truncInvProd
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hr : r ≤ m <;> simp [hr]

/-- Empty-product specialization of `truncInvProd`. -/
@[simp]
theorem truncInvProd_zero {R : Type*} [CommRing R] (w : ℕ → R) (m : ℕ) :
    truncInvProd w 0 m = 1 := by
  unfold truncInvProd
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun r _ => by simp [MvPolynomial.hsymm]]
  simp

private lemma one_sub_C_mul_X_mul_truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (k m : ℕ) :
    (1 - C (w k) * X) * truncInvProd w (k + 1) m =
      truncInvProd w k m -
        C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
          (MvPolynomial.hsymm (Fin (k + 1)) R m)) * X ^ (m + 1) := by
  let h : ℕ → ℕ → R := fun j r =>
    MvPolynomial.aeval (fun i : Fin j => w i) (MvPolynomial.hsymm (Fin j) R r)
  have h0 : ∀ j, h j 0 = 1 := fun j => by simp [h]
  unfold truncInvProd
  change (1 - C (w k) * X) * ∑ r ∈ range (m + 1), C (h (k + 1) r) * X ^ r =
    (∑ r ∈ range (m + 1), C (h k r) * X ^ r) - C (w k * h (k + 1) m) * X ^ (m + 1)
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hshift : ∑ r ∈ range (m + 1), C (w k) * X * (C (h (k + 1) r) * X ^ r) =
      ∑ r ∈ range (m + 1), C (w k * h (k + 1) r) * X ^ (r + 1) :=
    Finset.sum_congr rfl fun r _ => by rw [map_mul]; ring
  rw [hshift, Finset.sum_range_succ (fun r => C (w k * h (k + 1) r) * X ^ (r + 1)) m,
    Finset.sum_range_succ' (fun r => C (h (k + 1) r) * X ^ r) m]
  have hsplit : ∑ r ∈ range m, C (h (k + 1) (r + 1)) * X ^ (r + 1) -
      ∑ r ∈ range m, C (w k * h (k + 1) r) * X ^ (r + 1) =
      ∑ r ∈ range m, C (h k (r + 1)) * X ^ (r + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [h]
    rw [aeval_hsymm_fin_succ w k r, map_add]
    ring
  rw [Finset.sum_range_succ' (fun r => C (h k r) * X ^ r) m, h0 (k + 1), h0 k]
  linear_combination hsplit

/-- Turán's exact telescoping polynomial identity:
`(∏ j ∈ range n, (1 - C (w j) * X)) * truncInvProd w n m` equals `1` minus an `X ^ (m + 1)`
multiple with explicit homogeneous symmetric coefficients. -/
theorem prod_one_sub_mul_truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (n m : ℕ) :
    (∏ j ∈ range n, (1 - C (w j) * X)) * truncInvProd w n m =
      1 - X ^ (m + 1) * ∑ k ∈ range n,
        C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
          (MvPolynomial.hsymm (Fin (k + 1)) R m)) *
          ∏ j ∈ range k, (1 - C (w j) * X) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc, one_sub_C_mul_X_mul_truncInvProd, mul_sub, ih,
        Finset.sum_range_succ, mul_add]
      ring

private example :
    (truncInvProd (fun _ : ℕ => (2 : ℚ)) 1 1).coeff 0 = 1 ∧
      (truncInvProd (fun _ : ℕ => (2 : ℚ)) 1 1).coeff 1 = 2 ∧
      (truncInvProd (fun _ : ℕ => (2 : ℚ)) 1 1).coeff 2 = 0 := by
  simp [coeff_truncInvProd, MvPolynomial.hsymm_one]

/-! ### Cayley–Hamilton annihilation for generalized power sums -/

/-- Cayley–Hamilton / Newton annihilation for generalized power sums:
the monic polynomial `P(X) = ∏ j : Fin n, (X - C (z j))` annihilates `ν ↦ ∑ j, b j * z j ^ ν`. -/
theorem prod_X_sub_annihilates_powerSum {R : Type*} [CommRing R] (n : ℕ)
    (b z : Fin n → R) (ν : ℕ) :
    ∑ k ∈ range (n + 1),
        (∏ j : Fin n, (X - C (z j))).coeff k * (∑ j : Fin n, b j * z j ^ (ν + k)) = 0 := by
  let P : R[X] := ∏ j : Fin n, (X - C (z j))
  have hdeg : P.natDegree ≤ n := by
    dsimp only [P]
    nat_degree
  have hstep : ∀ j : Fin n,
      ∑ k ∈ range (n + 1), P.coeff k * z j ^ k = P.eval (z j) := fun j =>
    (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (z j)).symm
  have hzero : ∀ j : Fin n, P.eval (z j) = 0 := fun j => by
    simp [P, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)]
  have hswap : ∑ k ∈ range (n + 1), P.coeff k * ∑ j : Fin n, b j * z j ^ (ν + k) =
      ∑ j : Fin n, b j * z j ^ ν * ∑ k ∈ range (n + 1), P.coeff k * z j ^ k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]
    ring
  rw [hswap]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hstep j, hzero j, mul_zero]

/-! ### Elementary combinatorial and analytic constant bounds -/

/-- Turán's First Main Theorem constant bound:
`∑ j ∈ range n, (m + j).choose j * 2 ^ j ≤ (2 * Real.exp 1 * (m + n) / n) ^ n`. -/
theorem turan_firstMain_const_le (m n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ range n, ((m + j).choose j : ℝ) * (2 : ℝ) ^ j) ≤
      (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n := by
  have _ := hn
  calc (∑ j ∈ range n, ((m + j).choose j : ℝ) * (2 : ℝ) ^ j)
      ≤ ∑ j ∈ range n, ((m + n).choose j : ℝ) * (2 : ℝ) ^ n := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjn : j ≤ n := (Finset.mem_range.mp hj).le
        exact mul_le_mul (by exact_mod_cast Nat.choose_le_choose j (by omega))
          (pow_le_pow_right₀ (by norm_num) hjn) (by positivity) (by positivity)
    _ = (∑ j ∈ range n, ((m + n).choose j : ℝ)) * (2 : ℝ) ^ n := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j ∈ range (n + 1), ((m + n).choose j : ℝ)) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
            fun _ _ _ => Nat.cast_nonneg _)
          (by positivity)
    _ ≤ (Real.exp 1 * ↑(m + n) / n) ^ n * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right
          (Cslib.sum_choose_le_exp_one_mul_div_pow (by omega : n ≤ m + n)) (by positivity)
    _ = (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n := by
        rw [← mul_pow]
        congr 1
        push_cast
        ring

/-- Any nonzero coefficient of `X ^ (m + 1) * Q` with `Q.natDegree ≤ n - 1` (`1 ≤ n`) lies in
`Finset.Icc (m + 1) (m + n)`. -/
theorem support_X_pow_mul_subset_Icc {R : Type*} [Semiring R] {n m : ℕ} (hn : 1 ≤ n) (Q : R[X])
    (hQdeg : Q.natDegree ≤ n - 1) :
    ∀ ν ∈ (X ^ (m + 1) * Q).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  intro ν hν
  have hne : (X ^ (m + 1) * Q).coeff ν ≠ 0 := Polynomial.mem_support_iff.mp hν
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    exact hne (by rw [Polynomial.coeff_X_pow_mul']; simp [show ¬ m + 1 ≤ ν by omega])
  · have hle := Polynomial.le_natDegree_of_ne_zero hne
    have hdeg : (X ^ (m + 1) * Q).natDegree ≤ m + n := by nat_degree
    omega

end Cslib.NumberTheory.TuranPowerSum
