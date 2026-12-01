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
import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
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
    doutPoint n i = -1 + 2 * (i : ℝ) / (n : ℝ) := by
  simp [doutPoint]

/-- The `i`-th grid point `-1 + (2 i + 1) / n` of the `n`-point interior grid on `[-1, 1]`. -/
@[expose] noncomputable def dinPoint (n : ℕ) (i : Fin n) : ℝ :=
  -1 + (2 * (i : ℝ) + 1) / (n : ℝ)

theorem dinPoint_def (n : ℕ) (i : Fin n) :
    dinPoint n i = -1 + (2 * (i : ℝ) + 1) / (n : ℝ) := by
  simp [dinPoint]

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
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [doutPoint, add_right_inj] at hij
  have : (i : ℝ) = (j : ℝ) := by
    field_simp at hij
    linarith
  exact Fin.ext (Nat.cast_injective this)

/-- `dinPoint n` is injective for `1 ≤ n`. -/
theorem dinPoint_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (dinPoint n) := by
  intro i j hij
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [dinPoint, add_right_inj] at hij
  have : (i : ℝ) = (j : ℝ) := by
    field_simp at hij
    linarith
  exact Fin.ext (Nat.cast_injective this)

/-- The outer grid has cardinality `n + 1` for `1 ≤ n`. -/
theorem card_doutSet {n : ℕ} (hn : 1 ≤ n) : (doutSet n).card = n + 1 := by
  rw [doutSet, Finset.card_image_of_injective _ (doutPoint_injective hn), Finset.card_fin]

/-- The interior grid has cardinality `n` for `1 ≤ n`. -/
theorem card_dinSet {n : ℕ} (hn : 1 ≤ n) : (dinSet n).card = n := by
  rw [dinSet, Finset.card_image_of_injective _ (dinPoint_injective hn), Finset.card_fin]

/-- Pointwise scaling identity relating `doutPoint n` and `dinPoint (n + 1)`. -/
theorem doutPoint_eq_stretch {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    doutPoint n i = ((n + 1 : ℝ) / (n : ℝ)) * dinPoint (n + 1) i := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [doutPoint, dinPoint, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Set-level scaling relation between `doutSet n` and `dinSet (n + 1)`. -/
theorem doutSet_eq_stretch {n : ℕ} (hn : 1 ≤ n) :
    doutSet n = (dinSet (n + 1)).image (fun x ↦ ((n + 1 : ℝ) / (n : ℝ)) * x) := by
  ext y
  simp only [doutSet, dinSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨dinPoint (n + 1) i, ⟨i, rfl⟩, (doutPoint_eq_stretch hn i).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, doutPoint_eq_stretch hn i⟩

/-- Pointwise shift identity `dinPoint n i = doutPoint n i.succ - 1 / n`. -/
theorem dinPoint_eq_doutPoint_sub {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    dinPoint n i = doutPoint n i.succ - 1 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [dinPoint, doutPoint, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Set-level shift inclusion relating `dinSet n` and `doutSet n`. -/
theorem dinSet_subset_shift {n : ℕ} (hn : 1 ≤ n) :
    dinSet n ⊆ (doutSet n).image (fun x ↦ x - 1 / (n : ℝ)) := by
  intro y hy
  simp only [dinSet, doutSet, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨i, rfl⟩ := hy
  exact ⟨doutPoint n i.succ, ⟨i.succ, rfl⟩, (dinPoint_eq_doutPoint_sub hn i).symm⟩

/-- For every `t ∈ dinSet n`, we have `t + 1 / n ∈ doutSet n`. -/
theorem add_inv_mem_doutSet_of_mem_dinSet {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ dinSet n) :
    t + 1 / (n : ℝ) ∈ doutSet n := by
  have hmem := dinSet_subset_shift hn ht
  simp only [Finset.mem_image] at hmem
  obtain ⟨x, hx, rfl⟩ := hmem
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
    (fwdDiff^[d] p).eval = (_root_.fwdDiff (1 : ℝ))^[d] p.eval := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    funext x
    exact eval_fwdDiff_eq_root_fwdDiff p x

/-- Evaluation bridge from polynomial `bwdDiff` to Mathlib's step-`(-1)` `_root_.fwdDiff`. -/
theorem eval_bwdDiff_eq_neg_root_fwdDiff (p : ℝ[X]) (x : ℝ) :
    (bwdDiff p).eval x = -_root_.fwdDiff (-1 : ℝ) p.eval x := by
  simp [bwdDiff, _root_.fwdDiff, sub_eq_add_neg]

/-- Iterated evaluation bridge from polynomial `bwdDiff` to Mathlib's step-`(-1)`
`_root_.fwdDiff`. -/
theorem eval_bwdDiff_iterate (d : ℕ) (p : ℝ[X]) (x : ℝ) :
    (bwdDiff^[d] p).eval x = (-1 : ℝ) ^ d * (_root_.fwdDiff (-1 : ℝ))^[d] p.eval x := by
  induction d generalizing p x with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    have hfun : (bwdDiff p).eval = fun y ↦ -_root_.fwdDiff (-1 : ℝ) p.eval y := by
      funext y
      exact eval_bwdDiff_eq_neg_root_fwdDiff p y
    rw [hfun]
    have hneg : (_root_.fwdDiff (-1 : ℝ))^[d] (fun z ↦ -_root_.fwdDiff (-1 : ℝ) p.eval z) x =
        -((_root_.fwdDiff (-1 : ℝ))^[d] (_root_.fwdDiff (-1 : ℝ) p.eval) x) := by
      change ((_root_.fwdDiff (-1 : ℝ))^[d] (-(_root_.fwdDiff (-1 : ℝ) p.eval))) x = _
      have hm := congrFun
        (map_neg (fwdDiff_aux.fwdDiffₗ ℝ ℝ (-1 : ℝ) ^ d) (_root_.fwdDiff (-1 : ℝ) p.eval)) x
      simpa only [fwdDiff_aux.coe_fwdDiffₗ_pow, Pi.neg_apply] using hm
    rw [hneg, pow_succ]
    ring

theorem fwdDiff_add (p q : ℝ[X]) : fwdDiff (p + q) = fwdDiff p + fwdDiff q := by
  simp only [fwdDiff, add_comp]
  ring

theorem fwdDiff_C_mul (c : ℝ) (p : ℝ[X]) : fwdDiff (C c * p) = C c * fwdDiff p := by
  simp only [fwdDiff, mul_comp, C_comp]
  ring

theorem fwdDiff_iterate_C_mul (d : ℕ) (c : ℝ) (p : ℝ[X]) :
    fwdDiff^[d] (C c * p) = C c * fwdDiff^[d] p := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply', ih, fwdDiff_C_mul]

/-- Shift-difference degree and leading coefficient lemma for `p.comp (X + C c) - p`. -/
private theorem shiftDiff_natDegree_and_leadingCoeff (p : ℝ[X]) {c : ℝ} (hc : c ≠ 0)
    (hp : 1 ≤ p.natDegree) :
    (p.comp (X + C c) - p).natDegree = p.natDegree - 1 ∧
      (p.comp (X + C c) - p).leadingCoeff = (p.natDegree : ℝ) * c * p.leadingCoeff := by
  obtain ⟨m, hm_succ⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hp)
  have hm : p.natDegree = m + 1 := by simpa [Nat.succ_eq_add_one] using hm_succ
  have hbin_sub (k : ℕ) : (X + C c) ^ (k + 1) - X ^ (k + 1) =
      ∑ j ∈ range (k + 1), C (((k + 1).choose j : ℝ) * c ^ (k + 1 - j)) * X ^ j := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, map_natCast]
    ring
  have hdeg_le (i : ℕ) (hi : i ≤ m) :
      ((C (p.coeff i) * ((X + C c) ^ i - X ^ i))).natDegree < m ∨
        C (p.coeff i) * ((X + C c) ^ i - X ^ i) = 0 := by
    by_cases hci : p.coeff i = 0
    · right; simp [hci]
    · rcases i with _ | i
      · right; simp
      · have hd : ((X + C c) ^ (i + 1) - X ^ (i + 1)).natDegree ≤ i := by
          rw [hbin_sub i]
          refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
          have hj_le : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le j).trans hj_le)
        left
        refine (natDegree_C_mul_le _ _).trans_lt (hd.trans_lt (by omega))
  have hterm_top :
      let q := C p.leadingCoeff * ((X + C c) ^ (m + 1) - X ^ (m + 1))
      q.natDegree = m ∧ q.leadingCoeff = ((m + 1 : ℕ) : ℝ) * c * p.leadingCoeff := by
    intro q
    have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by
      intro h0; simp [h0] at hm)
    have hq_eq : q = ∑ j ∈ range (m + 1),
        C (p.leadingCoeff * ((m + 1).choose j : ℝ) * c ^ (m + 1 - j)) * X ^ j := by
      dsimp [q]
      rw [hbin_sub m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← C_mul, mul_assoc]
    have hcoeff_m : q.coeff m = ((m + 1 : ℕ) : ℝ) * c * p.leadingCoeff := by
      rw [hq_eq, finsetSum_coeff, Finset.sum_eq_single m]
      · rw [coeff_C_mul_X_pow]
        simp [Nat.choose_succ_self_right, show m + 1 - m = 1 by omega]
        ring
      · intro j _ hne
        rw [coeff_C_mul_X_pow]
        simp [hne.symm]
      · intro hm_nmem
        simp at hm_nmem
    have hdeg_le' : q.natDegree ≤ m := by
      rw [hq_eq]
      refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
      exact (natDegree_C_mul_le _ _).trans
        ((natDegree_X_pow_le j).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    have hcoeff_ne : q.coeff m ≠ 0 := by
      rw [hcoeff_m]
      refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)) hc) hlead
    have hdeg_ge : m ≤ q.natDegree := le_natDegree_of_ne_zero hcoeff_ne
    have hdeg : q.natDegree = m := le_antisymm hdeg_le' hdeg_ge
    refine ⟨hdeg, ?_⟩
    rw [leadingCoeff, hdeg, hcoeff_m]
  have hdecomp : p.comp (X + C c) - p =
      (∑ i ∈ range (m + 1), C (p.coeff i) * ((X + C c) ^ i - X ^ i)) +
        C p.leadingCoeff * ((X + C c) ^ (m + 1) - X ^ (m + 1)) := by
    have hp_sum : p = ∑ i ∈ range (m + 2), C (p.coeff i) * X ^ i := by
      rw [show m + 2 = p.natDegree + 1 by omega]
      exact p.as_sum_range_C_mul_X_pow
    conv_lhs => rw [hp_sum]
    rw [Polynomial.sum_comp, Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)]
    simp only [C_comp, mul_comp, X_pow_comp, hm, leadingCoeff]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
    ring
  set rest := ∑ i ∈ range (m + 1), C (p.coeff i) * ((X + C c) ^ i - X ^ i)
  set top := C p.leadingCoeff * ((X + C c) ^ (m + 1) - X ^ (m + 1))
  have hrest_deg : rest.natDegree < m ∨ rest = 0 := by
    by_cases hm0 : m = 0
    · right
      simp [rest, hm0]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      by_cases hzero : rest = 0
      · exact Or.inr hzero
      · left
        have hle : rest.natDegree ≤ m - 1 := by
          refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
          rcases hdeg_le i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) with hlt | hz
          · omega
          · simp [hz]
        omega
  rw [hdecomp, hm, Nat.add_sub_cancel]
  rcases hrest_deg with hlt | hzero
  · have htop_ne : top ≠ 0 := by
      intro h0
      have hlc : top.leadingCoeff = 0 := by rw [h0, leadingCoeff_zero]
      rw [hterm_top.2] at hlc
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)) hc)
        (leadingCoeff_ne_zero.2 (by intro hp0; simp [hp0] at hm)) hlc
    have hdeg_lt : rest.degree < top.degree :=
      degree_le_natDegree.trans_lt (by
        rw [degree_eq_natDegree htop_ne, hterm_top.1]
        exact WithBot.coe_lt_coe.2 hlt)
    exact ⟨(natDegree_add_eq_right_of_degree_lt hdeg_lt).trans hterm_top.1,
      (leadingCoeff_add_of_degree_lt hdeg_lt).trans hterm_top.2⟩
  · rw [hzero, zero_add]
    exact hterm_top

theorem natDegree_fwdDiff_le (p : ℝ[X]) : (fwdDiff p).natDegree ≤ p.natDegree - 1 := by
  by_cases hp : p.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 hp
    simp [fwdDiff]
  · have h := (shiftDiff_natDegree_and_leadingCoeff p one_ne_zero (Nat.pos_of_ne_zero hp)).1
    simpa [fwdDiff] using h.le

theorem natDegree_fwdDiff_eq {p : ℝ[X]} (hp : 1 ≤ p.natDegree) :
    (fwdDiff p).natDegree = p.natDegree - 1 ∧
      (fwdDiff p).leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
  simpa [fwdDiff] using shiftDiff_natDegree_and_leadingCoeff p one_ne_zero hp

theorem natDegree_bwdDiff_le (p : ℝ[X]) : (bwdDiff p).natDegree ≤ p.natDegree - 1 := by
  by_cases hp : p.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 hp
    simp [bwdDiff]
  · have h := (shiftDiff_natDegree_and_leadingCoeff p (by norm_num : (-1 : ℝ) ≠ 0)
      (Nat.pos_of_ne_zero hp)).1
    have hb : bwdDiff p = -(p.comp (X + C (-1)) - p) := by
      simp [bwdDiff, sub_eq_add_neg]
    rw [hb, natDegree_neg]
    exact h.le

theorem natDegree_bwdDiff_eq {p : ℝ[X]} (hp : 1 ≤ p.natDegree) :
    (bwdDiff p).natDegree = p.natDegree - 1 ∧
      (bwdDiff p).leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
  have h := shiftDiff_natDegree_and_leadingCoeff p (by norm_num : (-1 : ℝ) ≠ 0) hp
  have hb : bwdDiff p = -(p.comp (X + C (-1)) - p) := by
    simp [bwdDiff, sub_eq_add_neg]
  rw [hb, natDegree_neg, leadingCoeff_neg]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  ring

/-- Iterated backward differences vanish above the degree, derived from Mathlib's
`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` at step `-1` via `eval_bwdDiff_iterate`. -/
theorem bwdDiff_iterate_eq_zero_of_natDegree_lt {p : ℝ[X]} {d : ℕ} (hp : p.natDegree < d) :
    bwdDiff^[d] p = 0 := by
  have hsemi : Function.Semiconj (fun (f : ℝ → ℝ) y ↦ f (-y))
      (_root_.fwdDiff (-1 : ℝ)) (_root_.fwdDiff (1 : ℝ)) := by
    intro f
    funext y
    simp [_root_.fwdDiff, sub_eq_add_neg, add_comm]
  have hdeg : (p.comp (-X)).natDegree < d := by
    rwa [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  apply Polynomial.funext
  intro x
  have hflip := congrFun (hsemi.iterate_right d p.eval) (-x)
  simp only [neg_neg] at hflip
  rw [eval_bwdDiff_iterate, hflip]
  have hev : (fun y ↦ p.eval (-y)) = (p.comp (-X)).eval := by
    funext y; simp [eval_comp]
  rw [hev, congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) (-x)]
  simp

theorem bwdDiff_iterate_of_natDegree_eq (p : ℝ[X]) :
    bwdDiff^[p.natDegree] p = C ((p.natDegree.factorial : ℝ) * p.leadingCoeff) := by
  have hgen : ∀ d (q : ℝ[X]), q.natDegree = d →
      bwdDiff^[d] q = C ((d.factorial : ℝ) * q.leadingCoeff) := by
    intro d
    induction d with
    | zero =>
      intro q hq
      obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 hq
      simp
    | succ d ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      have h1 : 1 ≤ q.natDegree := by omega
      obtain ⟨hdeg, hlead⟩ := natDegree_bwdDiff_eq h1
      rw [ih (bwdDiff q) (by omega), hlead, hq, Nat.factorial_succ, Nat.cast_mul]
      ring_nf
  exact hgen p.natDegree p rfl

theorem fwdDiff_iterate_natDegree_and_leadingCoeff :
    ∀ d (p : ℝ[X]), d ≤ p.natDegree →
      (fwdDiff^[d] p).natDegree = p.natDegree - d ∧
        (fwdDiff^[d] p).leadingCoeff =
          ((p.natDegree.descFactorial d : ℕ) : ℝ) * p.leadingCoeff
  | 0, p, _ => by simp
  | d + 1, p, hdp => by
    have hd : d ≤ p.natDegree := Nat.le_of_succ_le hdp
    obtain ⟨hdeg, hlead⟩ := fwdDiff_iterate_natDegree_and_leadingCoeff d p hd
    have h1 : 1 ≤ (fwdDiff^[d] p).natDegree := by omega
    obtain ⟨hdeg1, hlead1⟩ := natDegree_fwdDiff_eq h1
    rw [Function.iterate_succ_apply']
    refine ⟨by omega, ?_⟩
    rw [hlead1, hdeg, hlead, Nat.descFactorial_succ, Nat.cast_mul]
    ring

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
    ring_nf

/-- Iterated summation by parts for polynomials vanishing at the boundary `0` and `n + 1`. -/
theorem sum_range_mul_fwdDiff_iterate (n d : ℕ) (Q P : ℝ[X])
    (h0 : ∀ m < d, (fwdDiff^[m] P).eval 0 = 0)
    (hN : ∀ m < d, (fwdDiff^[m] P).eval (n + 1 : ℝ) = 0) :
    ∑ j ∈ range (n + 1), Q.eval (j : ℝ) * (fwdDiff^[d] P).eval (j : ℝ) =
      (-1 : ℝ) ^ d * ∑ j ∈ range (n + 1), (bwdDiff^[d] Q).eval (j : ℝ) * P.eval (j : ℝ) := by
  induction d generalizing Q with
  | zero => simp
  | succ d ih =>
    have hstep := sum_range_succ_mul_sub (fun x ↦ Q.eval x) (fun x ↦ (fwdDiff^[d] P).eval x) n
    have hP0 : (fwdDiff^[d] P).eval 0 = 0 := h0 d (Nat.lt_succ_self d)
    have hPN : (fwdDiff^[d] P).eval (n + 1 : ℝ) = 0 := hN d (Nat.lt_succ_self d)
    rw [hP0, hPN] at hstep
    have hstep' :
        ∑ j ∈ range (n + 1), Q.eval (j : ℝ) * (fwdDiff^[d + 1] P).eval (j : ℝ) =
          -∑ j ∈ range (n + 1), (bwdDiff Q).eval (j : ℝ) * (fwdDiff^[d] P).eval (j : ℝ) := by
      calc ∑ j ∈ range (n + 1), Q.eval (j : ℝ) * (fwdDiff^[d + 1] P).eval (j : ℝ)
          = ∑ j ∈ range (n + 1),
              Q.eval (j : ℝ) *
                ((fwdDiff^[d] P).eval ((j : ℝ) + 1) - (fwdDiff^[d] P).eval (j : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Function.iterate_succ_apply', eval_fwdDiff]
        _ = -(∑ j ∈ range (n + 1), (Q.eval (j : ℝ) - Q.eval ((j : ℝ) - 1)) *
              (fwdDiff^[d] P).eval (j : ℝ)) := by
            linarith [hstep]
        _ = -∑ j ∈ range (n + 1), (bwdDiff Q).eval (j : ℝ) * (fwdDiff^[d] P).eval (j : ℝ) := by
            simp only [eval_bwdDiff]
    rw [hstep', ih (bwdDiff Q) (fun m hm ↦ h0 m (Nat.lt_succ_of_lt hm))
      (fun m hm ↦ hN m (Nat.lt_succ_of_lt hm)), Function.iterate_succ_apply]
    ring

/-! ### Binomial Convolution Identity -/

/-- Binomial convolution identity `∑_{j=0}^m C(j, a) C(m - j, b) = C(m + 1, a + b + 1)`. -/
theorem sum_choose_mul_choose (m a b : ℕ) :
    ∑ j ∈ range (m + 1), j.choose a * (m - j).choose b = (m + 1).choose (a + b + 1) := by
  induction m generalizing a b with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero]
    rcases a with _ | a <;> rcases b with _ | b <;> simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    rcases b with _ | b
    · simp only [Nat.choose_zero_right, mul_one]
      rw [Finset.sum_range_succ]
      have hih := ih a 0
      simp only [Nat.choose_zero_right, mul_one, add_zero] at hih
      rw [hih, add_comm ((m + 1).choose (a + 1)), ← Nat.choose_succ_succ' (m + 1) a]
    · rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hsplit : ∑ j ∈ range (m + 1), j.choose a * (m + 1 - j).choose (b + 1) =
          (∑ j ∈ range (m + 1), j.choose a * (m - j).choose b) +
            ∑ j ∈ range (m + 1), j.choose a * (m - j).choose (b + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [show m + 1 - j = (m - j) + 1 by omega, Nat.choose_succ_succ']
        ring
      rw [hsplit, ih a b, ih a (b + 1), show a + (b + 1) + 1 = (a + b + 1) + 1 by omega,
        ← Nat.choose_succ_succ' (m + 1) (a + b + 1)]

/-! ### Discrete Rodrigues Polynomials -/

/-- Base polynomial `x(x-1)...(x-d+1) (x-n)(x-n-1)...(x-n-d+1)` for Rodrigues' formula. -/
noncomputable def rodBase (n d : ℕ) : ℝ[X] :=
  descPochhammer ℝ d * (descPochhammer ℝ d).comp (X - C (n : ℝ))

theorem rodBase_natDegree (n d : ℕ) : (rodBase n d).natDegree = 2 * d := by
  have h1 : (descPochhammer ℝ d).Monic := monic_descPochhammer ℝ d
  have hdeg_xsub : (X - C (n : ℝ)).natDegree ≠ 0 := by rw [natDegree_X_sub_C]; exact one_ne_zero
  have h2 : ((descPochhammer ℝ d).comp (X - C (n : ℝ))).Monic :=
    h1.comp (monic_X_sub_C _) hdeg_xsub
  rw [rodBase, natDegree_mul' (by
    rw [h1.leadingCoeff, h2.leadingCoeff, mul_one]
    exact one_ne_zero), descPochhammer_natDegree, natDegree_comp,
    descPochhammer_natDegree, natDegree_X_sub_C, mul_one]
  ring

theorem rodBase_monic (n d : ℕ) : (rodBase n d).Monic :=
  (monic_descPochhammer ℝ d).mul
    ((monic_descPochhammer ℝ d).comp (monic_X_sub_C _)
      (by rw [natDegree_X_sub_C]; exact one_ne_zero))

private theorem fwdDiff_iterate_vanish_zero {P : ℝ[X]} {d : ℕ}
    (h : ∀ s < d, P.eval (s : ℝ) = 0) :
    ∀ m < d, (fwdDiff^[m] P).eval 0 = 0 := by
  have hgen : ∀ m, ∀ P : ℝ[X], m ≤ d → (∀ s < d, P.eval (s : ℝ) = 0) →
      ∀ s, s + m < d → (fwdDiff^[m] P).eval (s : ℝ) = 0 := by
    intro m
    induction m with
    | zero =>
      intro P _ hP s hs
      simpa using hP s hs
    | succ m ih =>
      intro P hm hP s hs
      rw [Function.iterate_succ_apply', eval_fwdDiff]
      have h1 := ih P (Nat.le_of_succ_le hm) hP (s + 1) (by omega)
      have h2 := ih P (Nat.le_of_succ_le hm) hP s (by omega)
      push_cast at h1 ⊢
      rw [h1, h2, sub_zero]
  intro m hm
  simpa using hgen m P hm.le h 0 (by omega)

private theorem fwdDiff_iterate_vanish_shift {P : ℝ[X]} {n d : ℕ}
    (h : ∀ s < d, P.eval ((n : ℝ) + s) = 0) :
    ∀ m < d, (fwdDiff^[m] P).eval (n : ℝ) = 0 := by
  have hgen : ∀ m, ∀ P : ℝ[X], m ≤ d → (∀ s < d, P.eval ((n : ℝ) + s) = 0) →
      ∀ s, s + m < d → (fwdDiff^[m] P).eval ((n : ℝ) + s) = 0 := by
    intro m
    induction m with
    | zero =>
      intro P _ hP s hs
      simpa using hP s hs
    | succ m ih =>
      intro P hm hP s hs
      rw [Function.iterate_succ_apply', eval_fwdDiff]
      have h1 := ih P (Nat.le_of_succ_le hm) hP (s + 1) (by omega)
      have h2 := ih P (Nat.le_of_succ_le hm) hP s (by omega)
      have hadd : (n : ℝ) + (s : ℝ) + 1 = (n : ℝ) + ((s + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hadd, h1, h2, sub_zero]
  intro m hm
  simpa using hgen m P hm.le h 0 (by omega)

theorem rodBase_vanish_left (n d : ℕ) : ∀ s < d, (rodBase n d).eval (s : ℝ) = 0 := by
  intro s hs
  simp only [rodBase, eval_mul]
  rw [descPochhammer_eval_natCast_of_lt hs, zero_mul]

theorem rodBase_vanish_right (n d : ℕ) : ∀ s < d, (rodBase n d).eval ((n : ℝ) + s) = 0 := by
  intro s hs
  simp only [rodBase, eval_mul, eval_comp, eval_sub, eval_X, eval_C]
  have heq : (n : ℝ) + (s : ℝ) - (n : ℝ) = (s : ℝ) := by ring
  rw [heq, descPochhammer_eval_natCast_of_lt hs, mul_zero]

/-- Discrete Rodrigues polynomial
`R_d(j) = (d!)^{-2} Δ^d [ j^{\underline{d}} (j - n)^{\underline{d}} ]`. -/
noncomputable def rodriguesJ (n d : ℕ) : ℝ[X] :=
  C ((d.factorial : ℝ) ^ 2)⁻¹ * fwdDiff^[d] (rodBase n d)

theorem rodriguesJ_zero (n : ℕ) : rodriguesJ n 0 = 1 := by
  simp [rodriguesJ, rodBase]

theorem rodriguesJ_natDegree_and_leadingCoeff (n d : ℕ) :
    (rodriguesJ n d).natDegree = d ∧
      (rodriguesJ n d).leadingCoeff = ((2 * d).factorial : ℝ) / ((d.factorial : ℝ) ^ 3) := by
  have hfac : (d.factorial : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
  have hinv : ((d.factorial : ℝ) ^ 2)⁻¹ ≠ 0 := inv_ne_zero hfac
  obtain ⟨hdeg, hlead⟩ := fwdDiff_iterate_natDegree_and_leadingCoeff d (rodBase n d)
    (by rw [rodBase_natDegree]; omega)
  rw [rodBase_natDegree] at hdeg hlead
  rw [(rodBase_monic n d).leadingCoeff, mul_one] at hlead
  refine ⟨?_, ?_⟩
  · rw [rodriguesJ, natDegree_C_mul hinv, hdeg]
    omega
  · rw [rodriguesJ, leadingCoeff_mul, leadingCoeff_C, hlead,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hd_choose : ((2 * d).choose d : ℝ) * d.factorial * d.factorial =
        ((2 * d).factorial : ℝ) := by
      exact_mod_cast (by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ 2 * d)
        rwa [show 2 * d - d = d by omega] at h)
    have hfac1 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
    push_cast
    field_simp
    rw [← hd_choose]
    ring

/-- Orthogonality of `rodriguesJ n d` to every polynomial of degree `< d` on `{0, ..., n - 1}`. -/
theorem sum_eval_mul_rodriguesJ_eq_zero {n d : ℕ} (hn : 1 ≤ n) {Q : ℝ[X]} (hQ : Q.natDegree < d) :
    ∑ j ∈ range n, Q.eval (j : ℝ) * (rodriguesJ n d).eval (j : ℝ) = 0 := by
  obtain ⟨m, hm_succ⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
  have hm : n = m + 1 := by simpa [Nat.succ_eq_add_one] using hm_succ
  have hsum := sum_range_mul_fwdDiff_iterate m d Q (rodBase n d)
    (fwdDiff_iterate_vanish_zero (rodBase_vanish_left n d))
    (by
      have hv := fwdDiff_iterate_vanish_shift (P := rodBase n d) (n := m + 1) (d := d)
        (by simpa [hm] using rodBase_vanish_right n d)
      simpa [hm] using hv)
  simp only [rodriguesJ, eval_mul, eval_C]
  calc ∑ j ∈ range n,
        Q.eval (j : ℝ) * (((d.factorial : ℝ) ^ 2)⁻¹ * (fwdDiff^[d] (rodBase n d)).eval (j : ℝ))
      = ((d.factorial : ℝ) ^ 2)⁻¹ *
          ∑ j ∈ range (m + 1), Q.eval (j : ℝ) * (fwdDiff^[d] (rodBase n d)).eval (j : ℝ) := by
        rw [hm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ((d.factorial : ℝ) ^ 2)⁻¹ *
          ((-1 : ℝ) ^ d * ∑ j ∈ range (m + 1),
            (bwdDiff^[d] Q).eval (j : ℝ) * (rodBase n d).eval (j : ℝ)) := by
        rw [hsum]
    _ = 0 := by
        rw [bwdDiff_iterate_eq_zero_of_natDegree_lt hQ]
        simp

/-- Closed-form squared discrete `L^2` norm of `rodriguesJ n d` on `{0, ..., n - 1}`. -/
theorem sum_rodriguesJ_sq {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    ∑ j ∈ range n, ((rodriguesJ n d).eval (j : ℝ)) ^ 2 =
      ((n + d).factorial : ℝ) /
        ((2 * d + 1 : ℝ) * ((n - d - 1).factorial : ℝ) * (d.factorial : ℝ) ^ 2) := by
  obtain ⟨m, hm_succ⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
  have hm : n = m + 1 := by simpa [Nat.succ_eq_add_one] using hm_succ
  have hsum := sum_range_mul_fwdDiff_iterate m d (rodriguesJ n d) (rodBase n d)
    (fwdDiff_iterate_vanish_zero (rodBase_vanish_left n d))
    (by
      have hv := fwdDiff_iterate_vanish_shift (P := rodBase n d) (n := m + 1) (d := d)
        (by simpa [hm] using rodBase_vanish_right n d)
      simpa [hm] using hv)
  obtain ⟨hdegR, hleadR⟩ := rodriguesJ_natDegree_and_leadingCoeff n d
  have hbwd : bwdDiff^[d] (rodriguesJ n d) =
      C (((2 * d).factorial : ℝ) / (d.factorial : ℝ) ^ 2) := by
    have h1 := bwdDiff_iterate_of_natDegree_eq (rodriguesJ n d)
    rw [hdegR, hleadR] at h1
    have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
    rw [h1]
    congr 1
    field_simp
  have hrod_eval (j : ℕ) (hj : j < m + 1) :
      (-1 : ℝ) ^ d * (rodBase n d).eval (j : ℝ) / (d.factorial : ℝ) ^ 2 =
        (j.choose d : ℝ) * ((m + d - j).choose d : ℝ) := by
    have h1 : (descPochhammer ℝ d).eval (j : ℝ) / (d.factorial : ℝ) = (j.choose d : ℝ) := by
      rw [Nat.cast_choose_eq_descPochhammer_div ℝ j d]
    have hsub : (j : ℝ) - (n : ℝ) = -((n - j : ℕ) : ℝ) := by
      have hjn : j ≤ n := by omega
      rw [Nat.cast_sub hjn]
      ring
    have h2 : (-1 : ℝ) ^ d * (descPochhammer ℝ d).eval ((j : ℝ) - (n : ℝ)) / (d.factorial : ℝ) =
        ((m + d - j).choose d : ℝ) := by
      rw [hsub]
      have hprod : (descPochhammer ℝ d).eval (-((n - j : ℕ) : ℝ)) =
          (-1 : ℝ) ^ d * ∏ i ∈ range d, (((n - j : ℕ) : ℝ) + (i : ℝ)) := by
        rw [descPochhammer_eval_eq_prod_range]
        calc ∏ i ∈ range d, (-((n - j : ℕ) : ℝ) - (i : ℝ))
            = ∏ i ∈ range d, ((-1 : ℝ) * (((n - j : ℕ) : ℝ) + (i : ℝ))) := by
              refine Finset.prod_congr rfl fun i _ ↦ by ring
          _ = (-1 : ℝ) ^ d * ∏ i ∈ range d, (((n - j : ℕ) : ℝ) + (i : ℝ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hasc : ∏ i ∈ range d, (((n - j : ℕ) : ℝ) + (i : ℝ)) =
          (descPochhammer ℝ d).eval ((m + d - j : ℕ) : ℝ) := by
        rw [descPochhammer_eval_eq_prod_range]
        have heq_prod : ∏ i ∈ range d, (((m + d - j : ℕ) : ℝ) - (i : ℝ)) =
            ∏ i ∈ range d, (((n - j : ℕ) : ℝ) + (i : ℝ)) := by
          rw [← Finset.prod_range_reflect (fun i ↦ (((m + d - j : ℕ) : ℝ) - (i : ℝ))) d]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hid : i < d := Finset.mem_range.1 hi
          have hsub1 : (m + d - j) - (d - 1 - i) = (n - j) + i := by omega
          calc (((m + d - j : ℕ) : ℝ) - ((d - 1 - i : ℕ) : ℝ))
              = (((m + d - j - (d - 1 - i) : ℕ) : ℝ)) :=
                (Nat.cast_sub (by omega : d - 1 - i ≤ m + d - j)).symm
            _ = (((n - j + i : ℕ) : ℝ)) := by rw [hsub1]
            _ = ((n - j : ℕ) : ℝ) + (i : ℝ) := by push_cast; rfl
        exact heq_prod.symm
      rw [hprod, hasc]
      have hsign : (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d * (descPochhammer ℝ d).eval ↑(m + d - j)) =
          (descPochhammer ℝ d).eval ↑(m + d - j) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul d), one_mul]
      rw [hsign, Nat.cast_choose_eq_descPochhammer_div ℝ (m + d - j) d]
    simp only [rodBase, eval_mul, eval_comp, eval_sub, eval_X, eval_C]
    rw [← h1, ← h2]
    ring
  have hsum_choose :
      ∑ j ∈ range (m + 1), (j.choose d : ℝ) * ((m + d - j).choose d : ℝ) =
        ((n + d).choose (2 * d + 1) : ℝ) := by
    have hnat : ∑ j ∈ range (m + 1), j.choose d * (m + d - j).choose d =
        (m + d + 1).choose (2 * d + 1) := by
      have htot := sum_choose_mul_choose (m + d) d d
      have hsplit : ∑ j ∈ range (m + d + 1), j.choose d * (m + d - j).choose d =
          (∑ j ∈ range (m + 1), j.choose d * (m + d - j).choose d) +
            ∑ j ∈ Ico (m + 1) (m + d + 1), j.choose d * (m + d - j).choose d := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ m + d + 1)]
      have hzero : ∑ j ∈ Ico (m + 1) (m + d + 1), j.choose d * (m + d - j).choose d = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
        have hlt : m + d - j < d := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
      rw [hsplit, hzero, add_zero] at htot
      simpa [show d + d + 1 = 2 * d + 1 by omega] using htot
    rw [show n + d = m + d + 1 by omega]
    exact_mod_cast hnat
  have hfac_d : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  calc ∑ j ∈ range n, ((rodriguesJ n d).eval (j : ℝ)) ^ 2
      = ∑ j ∈ range (m + 1), (rodriguesJ n d).eval (j : ℝ) * (rodriguesJ n d).eval (j : ℝ) := by
        rw [hm]
        refine Finset.sum_congr rfl fun j _ ↦ sq _
    _ = ((d.factorial : ℝ) ^ 2)⁻¹ *
          ∑ j ∈ range (m + 1),
            (rodriguesJ n d).eval (j : ℝ) * (fwdDiff^[d] (rodBase n d)).eval (j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [rodriguesJ, eval_mul, eval_C]
        ring
    _ = ((d.factorial : ℝ) ^ 2)⁻¹ *
          ((-1 : ℝ) ^ d * ∑ j ∈ range (m + 1),
            (bwdDiff^[d] (rodriguesJ n d)).eval (j : ℝ) * (rodBase n d).eval (j : ℝ)) := by
        rw [hsum]
    _ = (((2 * d).factorial : ℝ) / (d.factorial : ℝ) ^ 2) *
          ∑ j ∈ range (m + 1),
            ((-1 : ℝ) ^ d * (rodBase n d).eval (j : ℝ) / (d.factorial : ℝ) ^ 2) := by
        rw [hbwd]
        simp only [eval_C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (((2 * d).factorial : ℝ) / (d.factorial : ℝ) ^ 2) *
          ∑ j ∈ range (m + 1), (j.choose d : ℝ) * ((m + d - j).choose d : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ hrod_eval j (Finset.mem_range.1 hj)
    _ = (((2 * d).factorial : ℝ) / (d.factorial : ℝ) ^ 2) * ((n + d).choose (2 * d + 1) : ℝ) := by
        rw [hsum_choose]
    _ = ((n + d).factorial : ℝ) /
          ((2 * d + 1 : ℝ) * ((n - d - 1).factorial : ℝ) * (d.factorial : ℝ) ^ 2) := by
        have hch : ((n + d).choose (2 * d + 1) : ℝ) * ((2 * d + 1).factorial : ℝ) *
            ((n - d - 1).factorial : ℝ) = ((n + d).factorial : ℝ) := by
          exact_mod_cast (by
            have hle : 2 * d + 1 ≤ n + d := by omega
            have heq : n + d - (2 * d + 1) = n - d - 1 := by omega
            rw [← heq]
            exact Nat.choose_mul_factorial_mul_factorial hle)
        have h2d1 : ((2 * d + 1).factorial : ℝ) =
            (2 * d + 1 : ℝ) * ((2 * d).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          push_cast
          ring
        have h2d_ne : ((2 * d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hnd_ne : ((n - d - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have h2d1_ne : (2 * d + 1 : ℝ) ≠ 0 := by positivity
        rw [h2d1] at hch
        field_simp
        linarith

end Cslib.DiscreteChebyshev
