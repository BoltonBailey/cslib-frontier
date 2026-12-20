/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Chebyshev Grids and Discrete Rodrigues Polynomials

Develops discrete uniform grids on `[-1, 1]`, finite differences, iterated summation by parts,
and the discrete Rodrigues orthogonal polynomials on `{0, ..., n - 1}`.

## Main definitions

* `Cslib.DiscreteChebyshev.doutPoint`, `doutSet`:
  the `(n + 1)`-point grid `{-1, -1 + 2/n, ..., 1}`.
* `Cslib.DiscreteChebyshev.dinPoint`, `dinSet`:
  the `n`-point interior grid `{-1 + 1/n, -1 + 3/n, ..., 1 - 1/n}`.
* `Cslib.DiscreteChebyshev.fwdDiff`, `bwdDiff`:
  forward and backward polynomial difference operators.
* `Cslib.DiscreteChebyshev.rodriguesJ`:
  the discrete Rodrigues polynomial of degree `d` on `{0, ..., n - 1}`.

## Main results

* `doutSet_eq_stretch`, `dinSet_subset_shift`: scaling and shift relations between grids.
* `sum_range_mul_fwdDiff_iterate`: iterated summation by parts under boundary vanishing.
* `sum_eval_mul_rodriguesJ_eq_zero`: orthogonality of `rodriguesJ n d` to lower-degree
  polynomials.
* `sum_rodriguesJ_sq`: closed-form discrete `L^2` norm of `rodriguesJ n d`.
-/

public section

namespace Cslib.DiscreteChebyshev

open Polynomial Finset
open scoped BigOperators

/-! ### Discrete Grids on `[-1, 1]` -/

/-- The `i`-th grid point `-1 + 2 i / n` of the `(n + 1)`-point uniform grid on `[-1, 1]`. -/
@[expose] noncomputable def doutPoint (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  -1 + 2 * (i : ℝ) / (n : ℝ)

theorem doutPoint_def (n : ℕ) (i : Fin (n + 1)) :
    doutPoint n i = -1 + 2 * (i : ℝ) / (n : ℝ) := rfl

/-- The `i`-th grid point `-1 + (2 i + 1) / n` of the `n`-point interior grid on `[-1, 1]`. -/
@[expose] noncomputable def dinPoint (n : ℕ) (i : Fin n) : ℝ :=
  -1 + (2 * (i : ℝ) + 1) / (n : ℝ)

theorem dinPoint_def (n : ℕ) (i : Fin n) :
    dinPoint n i = -1 + (2 * (i : ℝ) + 1) / (n : ℝ) := rfl

/-- The finite `(n + 1)`-point uniform grid `{-1, -1 + 2/n, ..., 1}`. -/
noncomputable def doutSet (n : ℕ) : Finset ℝ :=
  Finset.univ.image (doutPoint n)

theorem mem_doutSet_iff {n : ℕ} {x : ℝ} :
    x ∈ doutSet n ↔ ∃ i : Fin (n + 1), doutPoint n i = x := by
  simp [doutSet]

theorem doutPoint_mem_doutSet (n : ℕ) (i : Fin (n + 1)) : doutPoint n i ∈ doutSet n :=
  mem_doutSet_iff.2 ⟨i, rfl⟩

/-- The finite `n`-point interior grid `{-1 + 1/n, -1 + 3/n, ..., 1 - 1/n}`. -/
noncomputable def dinSet (n : ℕ) : Finset ℝ :=
  Finset.univ.image (dinPoint n)

theorem mem_dinSet_iff {n : ℕ} {x : ℝ} :
    x ∈ dinSet n ↔ ∃ i : Fin n, dinPoint n i = x := by
  simp [dinSet]

theorem dinPoint_mem_dinSet (n : ℕ) (i : Fin n) : dinPoint n i ∈ dinSet n :=
  mem_dinSet_iff.2 ⟨i, rfl⟩

/-- `doutPoint n` is injective for `1 ≤ n`. -/
theorem doutPoint_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (doutPoint n) := by
  intro i j hij
  simp only [doutPoint, add_right_inj,
    div_left_inj₀ (Nat.cast_ne_zero.2 (by omega) : (n : ℝ) ≠ 0),
    mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false, Nat.cast_inj] at hij
  exact Fin.ext hij

/-- `dinPoint n` is injective for `1 ≤ n`. -/
theorem dinPoint_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (dinPoint n) := by
  intro i j hij
  simp only [dinPoint, add_right_inj,
    div_left_inj₀ (Nat.cast_ne_zero.2 (by omega) : (n : ℝ) ≠ 0),
    add_left_inj, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false, Nat.cast_inj] at hij
  exact Fin.ext hij

/-- The outer grid has cardinality `n + 1` for `1 ≤ n`. -/
theorem card_doutSet {n : ℕ} (hn : 1 ≤ n) : (doutSet n).card = n + 1 := by
  rw [doutSet, Finset.card_image_of_injective _ (doutPoint_injective hn), Finset.card_fin]

/-- The interior grid has cardinality `n` for `1 ≤ n`. -/
theorem card_dinSet {n : ℕ} (hn : 1 ≤ n) : (dinSet n).card = n := by
  rw [dinSet, Finset.card_image_of_injective _ (dinPoint_injective hn), Finset.card_fin]

/-- Pointwise scaling identity relating `doutPoint n` and `dinPoint (n + 1)`. -/
theorem doutPoint_eq_stretch {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    doutPoint n i = ((n + 1 : ℝ) / (n : ℝ)) * dinPoint (n + 1) i := by
  simp only [doutPoint, dinPoint, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
  ring

/-- Set-level scaling relation between `doutSet n` and `dinSet (n + 1)`. -/
theorem doutSet_eq_stretch {n : ℕ} (hn : 1 ≤ n) :
    doutSet n = (dinSet (n + 1)).image (fun x ↦ ((n + 1 : ℝ) / (n : ℝ)) * x) := by
  simp only [doutSet, dinSet, Finset.image_image]
  exact Finset.image_congr fun i _ ↦ doutPoint_eq_stretch hn i

/-- Pointwise shift identity `dinPoint n i = doutPoint n i.succ - 1 / n`. -/
theorem dinPoint_eq_doutPoint_sub {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    dinPoint n i = doutPoint n i.succ - 1 / (n : ℝ) := by
  simp only [dinPoint, doutPoint, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
  ring

/-- Set-level shift inclusion relating `dinSet n` and `doutSet n`. -/
theorem dinSet_subset_shift {n : ℕ} (hn : 1 ≤ n) :
    dinSet n ⊆ (doutSet n).image (fun x ↦ x - 1 / (n : ℝ)) := by
  intro y hy
  obtain ⟨i, rfl⟩ := mem_dinSet_iff.1 hy
  exact Finset.mem_image.2 ⟨doutPoint n i.succ, doutPoint_mem_doutSet n i.succ,
    (dinPoint_eq_doutPoint_sub hn i).symm⟩

/-- For every `t ∈ dinSet n`, we have `t + 1 / n ∈ doutSet n`. -/
theorem add_inv_mem_doutSet_of_mem_dinSet {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ dinSet n) :
    t + 1 / (n : ℝ) ∈ doutSet n := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (dinSet_subset_shift hn ht)
  simpa using hx

/-! ### Finite Differences and Summation by Parts -/

/-- Forward difference operator `Δ p (x) = p(x + 1) - p(x)` on `ℝ[X]`. -/
noncomputable def fwdDiff (p : ℝ[X]) : ℝ[X] :=
  p.comp (X + 1) - p

/-- Backward difference operator `∇ p (x) = p(x) - p(x - 1)` on `ℝ[X]`. -/
noncomputable def bwdDiff (p : ℝ[X]) : ℝ[X] :=
  p - p.comp (X - 1)

@[simp]
theorem eval_fwdDiff (p : ℝ[X]) (x : ℝ) :
    (fwdDiff p).eval x = p.eval (x + 1) - p.eval x := by
  simp [fwdDiff]

@[simp]
theorem eval_bwdDiff (p : ℝ[X]) (x : ℝ) :
    (bwdDiff p).eval x = p.eval x - p.eval (x - 1) := by
  simp [bwdDiff]

/-- Evaluation bridge from polynomial `fwdDiff` to Mathlib's step-`1` function operator
`_root_.fwdDiff`. -/
theorem eval_fwdDiff_eq_root_fwdDiff (p : ℝ[X]) (x : ℝ) :
    (fwdDiff p).eval x = _root_.fwdDiff (1 : ℝ) p.eval x := by
  simp [fwdDiff, _root_.fwdDiff]

/-- Iterated evaluation bridge from polynomial `fwdDiff` to Mathlib's step-`1`
`_root_.fwdDiff`. -/
theorem eval_fwdDiff_iterate (d : ℕ) (p : ℝ[X]) :
    (fwdDiff^[d] p).eval = (_root_.fwdDiff (1 : ℝ))^[d] p.eval :=
  Function.Semiconj.iterate_right (f := fun (q : ℝ[X]) ↦ q.eval)
    (fun q ↦ _root_.funext (eval_fwdDiff_eq_root_fwdDiff q)) d p

/-- Evaluation bridge from polynomial `bwdDiff` to Mathlib's step-`(-1)` `_root_.fwdDiff`. -/
theorem eval_bwdDiff_eq_neg_root_fwdDiff (p : ℝ[X]) (x : ℝ) :
    (bwdDiff p).eval x = -_root_.fwdDiff (-1 : ℝ) p.eval x := by
  simp [bwdDiff, _root_.fwdDiff, sub_eq_add_neg]

/-- Iterated evaluation bridge from polynomial `bwdDiff` to Mathlib's step-`(-1)`
`_root_.fwdDiff`. -/
theorem eval_bwdDiff_iterate (d : ℕ) (p : ℝ[X]) (x : ℝ) :
    (bwdDiff^[d] p).eval x = (-1 : ℝ) ^ d * (_root_.fwdDiff (-1 : ℝ))^[d] p.eval x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      eval_bwdDiff_eq_neg_root_fwdDiff,
      show (bwdDiff^[d] p).eval = fun y ↦ (-1 : ℝ) ^ d * (_root_.fwdDiff (-1 : ℝ))^[d] p.eval y
        from _root_.funext ih]
    simp only [_root_.fwdDiff, pow_succ']
    ring

theorem fwdDiff_add (p q : ℝ[X]) : fwdDiff (p + q) = fwdDiff p + fwdDiff q := by
  simp only [fwdDiff, add_comp]
  ring

theorem fwdDiff_C_mul (c : ℝ) (p : ℝ[X]) : fwdDiff (C c * p) = C c * fwdDiff p := by
  simp only [fwdDiff, mul_comp, C_comp]
  ring

theorem fwdDiff_iterate_C_mul (d : ℕ) (c : ℝ) (p : ℝ[X]) :
    fwdDiff^[d] (C c * p) = C c * fwdDiff^[d] p :=
  (Function.Semiconj.iterate_right (fun q ↦ (fwdDiff_C_mul c q).symm) d p).symm

/-- Shift-difference degree and leading coefficient lemma for `p.comp (X + C c) - p`. -/
private theorem shiftDiff_natDegree_and_leadingCoeff (p : ℝ[X]) {c : ℝ} (hc : c ≠ 0)
    (hp : 1 ≤ p.natDegree) :
    (p.comp (X + C c) - p).natDegree = p.natDegree - 1 ∧
      (p.comp (X + C c) - p).leadingCoeff = (p.natDegree : ℝ) * c * p.leadingCoeff := by
  rcases hm : p.natDegree with _ | m
  · omega
  have hbin (k : ℕ) : (X + C c) ^ (k + 1) - X ^ (k + 1) =
      ∑ j ∈ range (k + 1), C (((k + 1).choose j : ℝ) * c ^ (k + 1 - j)) * X ^ j := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  have hsub_deg (k : ℕ) : ((X + C c) ^ (k + 1) - X ^ (k + 1)).natDegree ≤ k := by
    rw [hbin]
    nat_degree
  have hdecomp : p.comp (X + C c) - p =
      ∑ i ∈ range (m + 2), C (p.coeff i) * ((X + C c) ^ i - X ^ i) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hm]
    simp only [Polynomial.sum_comp, mul_comp, C_comp, X_pow_comp, ← Finset.sum_sub_distrib,
      ← mul_sub]
  have hdeg_le : (p.comp (X + C c) - p).natDegree ≤ m := by
    rw [hdecomp]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    rcases i with _ | i
    · simp
    · exact (natDegree_C_mul_le _ _).trans ((hsub_deg i).trans (by grind))
  have hcoeff_m : (p.comp (X + C c) - p).coeff m = ((m + 1 : ℕ) : ℝ) * c * p.leadingCoeff := by
    rw [hdecomp, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
      coeff_C_mul, hbin m, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
      coeff_C_mul_X_pow, ite_eq_left rfl, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
      pow_one, ← hm, coeff_natDegree]
    · ring
    · intro j hj
      rw [coeff_C_mul_X_pow, ite_eq_right (Finset.mem_range.1 hj).ne']
    · intro i hi
      rcases i with _ | i
      · simp
      · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hsub_deg i).trans_lt (by grind)), mul_zero]
  have hdeg : (p.comp (X + C c) - p).natDegree = m :=
    natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (by
      rw [hcoeff_m]
      exact mul_ne_zero (mul_ne_zero (by positivity) hc)
        (leadingCoeff_ne_zero.2 fun h0 ↦ by simp [h0] at hm))
  exact ⟨by omega, by rw [leadingCoeff, hdeg, hcoeff_m]⟩

theorem natDegree_fwdDiff_le (p : ℝ[X]) : (fwdDiff p).natDegree ≤ p.natDegree - 1 := by
  by_cases hp : p.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 hp
    simp [fwdDiff]
  · simpa [fwdDiff] using (shiftDiff_natDegree_and_leadingCoeff p one_ne_zero (by omega)).1.le

theorem natDegree_fwdDiff_eq {p : ℝ[X]} (hp : 1 ≤ p.natDegree) :
    (fwdDiff p).natDegree = p.natDegree - 1 ∧
      (fwdDiff p).leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
  simpa [fwdDiff] using shiftDiff_natDegree_and_leadingCoeff p one_ne_zero hp

theorem natDegree_bwdDiff_le (p : ℝ[X]) : (bwdDiff p).natDegree ≤ p.natDegree - 1 := by
  by_cases hp : p.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 hp
    simp [bwdDiff]
  · rw [show bwdDiff p = -(p.comp (X + C (-1)) - p) by simp [bwdDiff, sub_eq_add_neg],
      natDegree_neg]
    exact (shiftDiff_natDegree_and_leadingCoeff p (by norm_num : (-1 : ℝ) ≠ 0) (by omega)).1.le

theorem natDegree_bwdDiff_eq {p : ℝ[X]} (hp : 1 ≤ p.natDegree) :
    (bwdDiff p).natDegree = p.natDegree - 1 ∧
      (bwdDiff p).leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
  obtain ⟨h1, h2⟩ := shiftDiff_natDegree_and_leadingCoeff p (by norm_num : (-1 : ℝ) ≠ 0) hp
  rw [show bwdDiff p = -(p.comp (X + C (-1)) - p) by simp [bwdDiff, sub_eq_add_neg],
    natDegree_neg, leadingCoeff_neg, h2]
  exact ⟨h1, by ring⟩

private theorem eval_bwdDiff_iterate_eq_fwdDiff_comp_neg (d : ℕ) (p : ℝ[X]) (x : ℝ) :
    (bwdDiff^[d] p).eval x =
      (-1 : ℝ) ^ d * (_root_.fwdDiff (1 : ℝ))^[d] (p.comp (-X)).eval (-x) := by
  have hsemi : Function.Semiconj (fun (f : ℝ → ℝ) y ↦ f (-y))
      (_root_.fwdDiff (-1 : ℝ)) (_root_.fwdDiff (1 : ℝ)) :=
    fun f ↦ _root_.funext fun y ↦ by simp [_root_.fwdDiff, sub_eq_add_neg, add_comm]
  have hflip := congrFun (hsemi.iterate_right d p.eval) (-x)
  rw [eval_bwdDiff_iterate, show (_root_.fwdDiff (-1 : ℝ))^[d] p.eval x =
      (_root_.fwdDiff (1 : ℝ))^[d] (p.comp (-X)).eval (-x) by
    simpa [show (fun y ↦ p.eval (-y)) = (p.comp (-X)).eval from _root_.funext fun y ↦ by simp]
      using hflip]

/-- Iterated backward differences vanish above the degree, derived from Mathlib's
`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` at step `-1` via `eval_bwdDiff_iterate`. -/
theorem bwdDiff_iterate_eq_zero_of_natDegree_lt {p : ℝ[X]} {d : ℕ} (hp : p.natDegree < d) :
    bwdDiff^[d] p = 0 :=
  Polynomial.funext fun x ↦ by
    rw [eval_bwdDiff_iterate_eq_fwdDiff_comp_neg,
      congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
        (by nat_degree : (p.comp (-X)).natDegree < d)) (-x)]
    simp

theorem bwdDiff_iterate_of_natDegree_eq (p : ℝ[X]) :
    bwdDiff^[p.natDegree] p = C ((p.natDegree.factorial : ℝ) * p.leadingCoeff) :=
  Polynomial.funext fun x ↦ by
    have hdeg : (p.comp (-X)).natDegree = p.natDegree := by
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    rw [eval_bwdDiff_iterate_eq_fwdDiff_comp_neg, ← hdeg,
      congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial (p.comp (-X))) (-x), hdeg]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.natCast_apply, comp_neg_X_leadingCoeff_eq, eval_C]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
    ring

theorem fwdDiff_iterate_natDegree_and_leadingCoeff :
    ∀ d (p : ℝ[X]), d ≤ p.natDegree →
      (fwdDiff^[d] p).natDegree = p.natDegree - d ∧
        (fwdDiff^[d] p).leadingCoeff =
          ((p.natDegree.descFactorial d : ℕ) : ℝ) * p.leadingCoeff
  | 0, p, _ => by simp
  | d + 1, p, hdp => by
    obtain ⟨hdeg, hlead⟩ := fwdDiff_iterate_natDegree_and_leadingCoeff d p (by omega)
    obtain ⟨hdeg1, hlead1⟩ := natDegree_fwdDiff_eq (by omega : 1 ≤ (fwdDiff^[d] p).natDegree)
    rw [Function.iterate_succ_apply', hlead1, hdeg, hlead, Nat.descFactorial_succ, Nat.cast_mul]
    exact ⟨by omega, by ring⟩

/-- Summation by parts on `{0, ..., n}` (`n + 1` points). -/
theorem sum_range_succ_mul_sub (H F : ℝ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), H j * (F (j + 1) - F j) =
      H n * F (n + 1) - H (-1) * F 0 - ∑ j ∈ range (n + 1), (H j - H (j - 1)) * F j := by
  induction n with
  | zero =>
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, zero_sub]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n + 1), ih]
    push_cast
    simp only [add_sub_cancel_right]
    ring

/-- Iterated summation by parts for polynomials vanishing at the boundary `0` and `n + 1`. -/
theorem sum_range_mul_fwdDiff_iterate (n d : ℕ) (Q P : ℝ[X])
    (h0 : ∀ m < d, (fwdDiff^[m] P).eval 0 = 0)
    (hN : ∀ m < d, (fwdDiff^[m] P).eval (n + 1 : ℝ) = 0) :
    ∑ j ∈ range (n + 1), Q.eval (j : ℝ) * (fwdDiff^[d] P).eval (j : ℝ) =
      (-1 : ℝ) ^ d * ∑ j ∈ range (n + 1), (bwdDiff^[d] Q).eval (j : ℝ) * P.eval (j : ℝ) := by
  induction d generalizing Q with
  | zero => simp
  | succ d ih =>
    have hstep := sum_range_succ_mul_sub Q.eval (fwdDiff^[d] P).eval n
    simp only [h0 d (Nat.lt_succ_self d), hN d (Nat.lt_succ_self d), mul_zero, sub_zero, zero_sub,
      ← eval_fwdDiff, ← eval_bwdDiff, ← Function.iterate_succ_apply' fwdDiff] at hstep
    rw [hstep, ih (bwdDiff Q) (fun m hm ↦ h0 m (by omega)) (fun m hm ↦ hN m (by omega)),
      Function.iterate_succ_apply]
    ring

/-! ### Binomial Convolution Identity -/

/-- Binomial convolution identity `∑_{j=0}^m C(j, a) C(m - j, b) = C(m + 1, a + b + 1)`. -/
theorem sum_choose_mul_choose (m a b : ℕ) :
    ∑ j ∈ range (m + 1), j.choose a * (m - j).choose b = (m + 1).choose (a + b + 1) := by
  induction m generalizing a b with
  | zero =>
    rw [Finset.sum_range_one]
    rcases a with _ | a <;> rcases b with _ | b <;> simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    rcases b with _ | b
    · rw [Finset.sum_range_succ, Nat.choose_succ_succ' (m + 1) a, add_comm ((m + 1).choose a)]
      simpa only [Nat.choose_zero_right, mul_one, add_zero] using
        congrArg (· + (m + 1).choose a) (ih a 0)
    · rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have h : ∑ j ∈ range (m + 1), j.choose a * (m + 1 - j).choose (b + 1) =
          ∑ j ∈ range (m + 1),
            (j.choose a * (m - j).choose b + j.choose a * (m - j).choose (b + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), Nat.choose_succ_succ',
            mul_add]
      rw [h, Finset.sum_add_distrib, ih a b, ih a (b + 1),
        show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, ← Nat.choose_succ_succ']

/-! ### Discrete Rodrigues Polynomials -/

/-- Base polynomial `x(x-1)...(x-d+1) (x-n)(x-n-1)...(x-n-d+1)` for Rodrigues' formula. -/
noncomputable def rodBase (n d : ℕ) : ℝ[X] :=
  descPochhammer ℝ d * (descPochhammer ℝ d).comp (X - C (n : ℝ))

theorem rodBase_monic (n d : ℕ) : (rodBase n d).Monic :=
  (monic_descPochhammer ℝ d).mul
    ((monic_descPochhammer ℝ d).comp (monic_X_sub_C _) (natDegree_X_sub_C (n : ℝ) ▸ one_ne_zero))

theorem rodBase_natDegree (n d : ℕ) : (rodBase n d).natDegree = 2 * d := by
  rw [rodBase, (monic_descPochhammer ℝ d).natDegree_mul
    ((monic_descPochhammer ℝ d).comp (monic_X_sub_C _) (natDegree_X_sub_C (n : ℝ) ▸ one_ne_zero)),
    natDegree_comp, descPochhammer_natDegree, natDegree_X_sub_C, mul_one, two_mul]

private theorem fwdDiff_iterate_vanish_of_shift (a : ℝ) {P : ℝ[X]} {d : ℕ}
    (h : ∀ s < d, P.eval (a + s) = 0) :
    ∀ m < d, (fwdDiff^[m] P).eval a = 0 := fun m hm ↦ by
  rw [congrFun (eval_fwdDiff_iterate m P) a, fwdDiff_iter_eq_sum_shift]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp only [nsmul_eq_mul, mul_one, h k (Nat.lt_of_lt_of_le (Finset.mem_range.1 hk) hm),
      smul_zero]

theorem rodBase_vanish_left (n d : ℕ) : ∀ s < d, (rodBase n d).eval (s : ℝ) = 0 := fun s hs ↦ by
  simp only [rodBase, eval_mul, descPochhammer_eval_natCast_of_lt hs, zero_mul]

theorem rodBase_vanish_right (n d : ℕ) : ∀ s < d, (rodBase n d).eval ((n : ℝ) + s) = 0 :=
  fun s hs ↦ by
    simp only [rodBase, eval_mul, eval_comp, eval_sub, eval_X, eval_C, add_sub_cancel_left,
      descPochhammer_eval_natCast_of_lt hs, mul_zero]

/-- Discrete Rodrigues polynomial
`R_d(j) = (d!)^{-2} Δ^d [ j^{\underline{d}} (j - n)^{\underline{d}} ]`. -/
noncomputable def rodriguesJ (n d : ℕ) : ℝ[X] :=
  C ((d.factorial : ℝ) ^ 2)⁻¹ * fwdDiff^[d] (rodBase n d)

theorem rodriguesJ_zero (n : ℕ) : rodriguesJ n 0 = 1 := by
  simp [rodriguesJ, rodBase]

theorem rodriguesJ_natDegree_and_leadingCoeff (n d : ℕ) :
    (rodriguesJ n d).natDegree = d ∧
      (rodriguesJ n d).leadingCoeff = ((2 * d).factorial : ℝ) / ((d.factorial : ℝ) ^ 3) := by
  obtain ⟨hdeg, hlead⟩ := fwdDiff_iterate_natDegree_and_leadingCoeff d (rodBase n d)
    (by rw [rodBase_natDegree]; omega)
  rw [rodBase_natDegree] at hdeg hlead
  rw [(rodBase_monic n d).leadingCoeff, mul_one] at hlead
  have hdesc : ((2 * d).descFactorial d : ℝ) * (d.factorial : ℝ) = ((2 * d).factorial : ℝ) := by
    exact_mod_cast (by
      have h := Nat.factorial_mul_descFactorial (show d ≤ 2 * d by omega)
      rwa [show 2 * d - d = d by omega, mul_comm] at h)
  refine ⟨?_, ?_⟩
  · rw [rodriguesJ, natDegree_C_mul (by positivity), hdeg]
    omega
  · rw [rodriguesJ, leadingCoeff_mul, leadingCoeff_C, hlead, ← hdesc]
    field_simp

private theorem sum_eval_mul_rodriguesJ {n d : ℕ} (hn : 1 ≤ n) (Q : ℝ[X]) :
    ∑ j ∈ range n, Q.eval (j : ℝ) * (rodriguesJ n d).eval (j : ℝ) =
      ((d.factorial : ℝ) ^ 2)⁻¹ * (-1 : ℝ) ^ d *
        ∑ j ∈ range n, (bwdDiff^[d] Q).eval (j : ℝ) * (rodBase n d).eval (j : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum := sum_range_mul_fwdDiff_iterate m d Q (rodBase (m + 1) d)
    (fwdDiff_iterate_vanish_of_shift 0 (by simpa using rodBase_vanish_left (m + 1) d))
    (fwdDiff_iterate_vanish_of_shift (m + 1 : ℝ) (by simpa using rodBase_vanish_right (m + 1) d))
  calc ∑ j ∈ range (m + 1), Q.eval (j : ℝ) * (rodriguesJ (m + 1) d).eval (j : ℝ)
      = ((d.factorial : ℝ) ^ 2)⁻¹ *
          ∑ j ∈ range (m + 1), Q.eval (j : ℝ) * (fwdDiff^[d] (rodBase (m + 1) d)).eval (j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [rodriguesJ, eval_mul, eval_C]
        ring
    _ = _ := by
        rw [hsum]
        ring

/-- Orthogonality of `rodriguesJ n d` to every polynomial of degree `< d` on `{0, ..., n - 1}`. -/
theorem sum_eval_mul_rodriguesJ_eq_zero {n d : ℕ} (hn : 1 ≤ n) {Q : ℝ[X]} (hQ : Q.natDegree < d) :
    ∑ j ∈ range n, Q.eval (j : ℝ) * (rodriguesJ n d).eval (j : ℝ) = 0 := by
  rw [sum_eval_mul_rodriguesJ hn, bwdDiff_iterate_eq_zero_of_natDegree_lt hQ]
  simp

/-- Closed-form squared discrete `L^2` norm of `rodriguesJ n d` on `{0, ..., n - 1}`. -/
theorem sum_rodriguesJ_sq {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    ∑ j ∈ range n, ((rodriguesJ n d).eval (j : ℝ)) ^ 2 =
      ((n + d).factorial : ℝ) /
        ((2 * d + 1 : ℝ) * ((n - d - 1).factorial : ℝ) * (d.factorial : ℝ) ^ 2) := by
  have hbwd : bwdDiff^[d] (rodriguesJ n d) =
      C (((2 * d).factorial : ℝ) / (d.factorial : ℝ) ^ 2) := by
    obtain ⟨hdegR, hleadR⟩ := rodriguesJ_natDegree_and_leadingCoeff n d
    have h1 := bwdDiff_iterate_of_natDegree_eq (rodriguesJ n d)
    rw [hdegR, hleadR] at h1
    rw [h1]
    congr 1
    field_simp
  have hrod (j : ℕ) (hj : j < n) :
      (-1 : ℝ) ^ d * (rodBase n d).eval (j : ℝ) / (d.factorial : ℝ) ^ 2 =
        (j.choose d : ℝ) * ((n - 1 + d - j).choose d : ℝ) := by
    have h2 : (-1 : ℝ) ^ d * (descPochhammer ℝ d).eval ((j : ℝ) - n) =
        (descPochhammer ℝ d).eval ((n - 1 + d - j : ℕ) : ℝ) := by
      rw [descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_prod_range,
        ← Finset.prod_range_reflect _ d, show (-1 : ℝ) ^ d = ∏ _i ∈ range d, (-1 : ℝ) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hid : i < d := Finset.mem_range.1 hi
      rw [Nat.cast_sub (by omega : j ≤ n - 1 + d), Nat.cast_add, Nat.cast_sub hn,
        Nat.cast_sub (by omega : i ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast
      ring
    simp only [rodBase, eval_mul, eval_comp, eval_sub, eval_X, eval_C]
    rw [Nat.cast_choose_eq_descPochhammer_div ℝ j d,
      Nat.cast_choose_eq_descPochhammer_div ℝ (n - 1 + d - j) d, ← h2]
    ring
  have hnat : ∑ j ∈ range n, j.choose d * (n - 1 + d - j).choose d =
      (n + d).choose (2 * d + 1) := by
    rw [← show (n - 1 + d + 1).choose (d + d + 1) = (n + d).choose (2 * d + 1) by
        congr 1 <;> omega,
      ← sum_choose_mul_choose (n - 1 + d) d d]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj_in hj ↦ ?_
    simp only [Finset.mem_range] at hj_in hj
    rw [Nat.choose_eq_zero_of_lt (show n - 1 + d - j < d by omega), mul_zero]
  have hch : ((n + d).choose (2 * d + 1) : ℝ) * ((2 * d + 1 : ℝ) * ((2 * d).factorial : ℝ)) *
      ((n - d - 1).factorial : ℝ) = ((n + d).factorial : ℝ) := by
    exact_mod_cast (by
      have h := Nat.choose_mul_factorial_mul_factorial (show 2 * d + 1 ≤ n + d by omega)
      rwa [show n + d - (2 * d + 1) = n - d - 1 by omega, Nat.factorial_succ] at h)
  have hstep : ∑ j ∈ range n, ((rodriguesJ n d).eval (j : ℝ)) ^ 2 =
      (((2 * d).factorial : ℝ) / (d.factorial : ℝ) ^ 2) *
        ∑ j ∈ range n, ((-1 : ℝ) ^ d * (rodBase n d).eval (j : ℝ) / (d.factorial : ℝ) ^ 2) := by
    simp_rw [sq]
    rw [sum_eval_mul_rodriguesJ hn, hbwd, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [eval_C]
    ring
  rw [hstep, Finset.sum_congr rfl fun j hj ↦ hrod j (Finset.mem_range.1 hj),
    show ∑ j ∈ range n, (j.choose d : ℝ) * ((n - 1 + d - j).choose d : ℝ) =
      ((n + d).choose (2 * d + 1) : ℝ) by exact_mod_cast hnat, ← hch]
  field_simp

end Cslib.DiscreteChebyshev
