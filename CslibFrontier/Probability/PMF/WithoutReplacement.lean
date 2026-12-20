/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Powerset

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding's Convex Comparison and Concentration for Sampling Without Replacement

This module formalizes Hoeffding's convex comparison theorem for sampling without replacement from
a finite population ([Hoeffding1963], Theorem 4) and derives the resulting expectation identity
and multiplicative Chernoff concentration bounds for `[0, 1]`-valued functions on finite `PMF`
spaces:

* **Hoeffding's convex comparison** (`hoeffding_without_replacement_convex`): for any convex
  function `φ : ℝ → ℝ`, any `F : V → ℝ` on a finite population `V`, and any `t ≤ Fintype.card V`,
  the average of `φ (∑ x ∈ R, F x)` over uniformly random `t`-element subsets `R ⊆ V` is at most
  the average of `φ (∑ i : Fin t, F (w i))` over independent uniform tuples `w : Fin t → V`.
  The proof constructs Hoeffding's permutation-invariant coupling kernel between `t`-subsets and
  `t`-tuples and applies Jensen's inequality.
* **Exact mean** (`hoeffding_without_replacement_expect`): the average of `∑ x ∈ R, F x` over
  `t`-element subsets equals `(𝔼 x : V, F x) * t`.
* **Multiplicative Chernoff concentration without replacement**
  (`hoeffding_without_replacement_ge`, `hoeffding_without_replacement_le`,
  `hoeffding_without_replacement_abs_sub_ge`): standard exponential MGF consequences of
  Theorem 4 of [Hoeffding1963] (with the classical multiplicative Chernoff MGF step as in
  [MitzenmacherUpfal2017], Section 4.2, and [BoucheronLugosiMassart2013]), stated directly on
  `PMF.uniformOfFinset (Finset.univ.powersetCard t) _`.

## Main results

* `Cslib.Probability.PMF.hoeffding_without_replacement_convex`
* `Cslib.Probability.PMF.hoeffding_without_replacement_expect`
* `Cslib.Probability.PMF.hoeffding_without_replacement_ge`
* `Cslib.Probability.PMF.hoeffding_without_replacement_le`
* `Cslib.Probability.PMF.hoeffding_without_replacement_abs_sub_ge`

## References

* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963],
  Section 6, Theorem 4
* [M. Mitzenmacher, E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017], Section 4.2
* [S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*][BoucheronLugosiMassart2013]
-/

public section

namespace Cslib.Probability.PMF

open Finset Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- Hoeffding's coupling kernel between `t`-element subsets `R` and ordered `t`-tuples `w`:
weight `(N choose t) / (N^t * (N - |img w| choose t - |img w|))` when `img w ⊆ R`, else `0`. -/
private noncomputable def withoutReplKernel {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (R : Finset V) (w : Fin t → V) : ℝ :=
  if univ.image w ⊆ R then
    ((Fintype.card V).choose t : ℝ) /
      ((Fintype.card V : ℝ) ^ t *
        ((Fintype.card V - (univ.image w).card).choose (t - (univ.image w).card) : ℝ))
  else 0

private theorem withoutReplKernel_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (R : Finset V) (w : Fin t → V) : 0 ≤ withoutReplKernel t R w := by
  unfold withoutReplKernel; split_ifs <;> positivity

private theorem withoutReplKernel_perm {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (π : Equiv.Perm V) {R₁ R₂ : Finset V} (hπ : R₁.map π.toEmbedding = R₂)
    (w : Fin t → V) :
    withoutReplKernel t R₂ (π ∘ w) = withoutReplKernel t R₁ w := by
  have himg : (univ : Finset (Fin t)).image (π ∘ w) = (univ.image w).map π.toEmbedding := by
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  unfold withoutReplKernel
  simp only [himg, ← hπ, Finset.map_subset_map, Finset.card_map]

private theorem withoutReplKernel_col_sum {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht0 : 0 < t) (ht : t ≤ Fintype.card V) (w : Fin t → V) :
    ∑ R ∈ (univ : Finset V).powersetCard t, withoutReplKernel t R w =
      ((Fintype.card V).choose t : ℝ) / (Fintype.card V : ℝ) ^ t := by
  have hN_pos : 0 < Fintype.card V := lt_of_lt_of_le ht0 ht
  have hk_le : (univ.image w).card ≤ t := by
    simpa using Finset.card_image_le (s := (univ : Finset (Fin t))) (f := w)
  have hdenom_pos : 0 < ((Fintype.card V - (univ.image w).card).choose
      (t - (univ.image w).card) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right ht _))
  unfold withoutReplKernel
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard_filter_subset (Finset.subset_univ (univ.image w)) hk_le,
    Finset.card_univ]
  field_simp [hdenom_pos.ne', show ((Fintype.card V : ℝ) ^ t) ≠ 0 by positivity]

private theorem withoutReplKernel_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht0 : 0 < t) (ht : t ≤ Fintype.card V) {R : Finset V}
    (hR : R ∈ (univ : Finset V).powersetCard t) :
    ∑ w : Fin t → V, withoutReplKernel t R w = 1 := by
  have hN_pos : 0 < Fintype.card V := lt_of_lt_of_le ht0 ht
  have hchoose_pos : 0 < ((Fintype.card V).choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hrow_eq (R' : Finset V) (hR' : R' ∈ (univ : Finset V).powersetCard t) :
      ∑ w : Fin t → V, withoutReplKernel t R' w = ∑ w : Fin t → V, withoutReplKernel t R w := by
    obtain ⟨π, hπ, -⟩ := Equiv.Perm.exists_map_disjoint_eq (s₁ := R') (t₁ := ∅) (s₂ := R) (t₂ := ∅)
      ((Finset.mem_powersetCard.mp hR').2.trans (Finset.mem_powersetCard.mp hR).2.symm) rfl
      (Finset.disjoint_empty_right R') (Finset.disjoint_empty_right R)
    exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin t)) π) _ _
      fun w => (withoutReplKernel_perm t π hπ w).symm
  have htot :
      ∑ R' ∈ (univ : Finset V).powersetCard t, ∑ w : Fin t → V, withoutReplKernel t R' w =
        ((Fintype.card V).choose t : ℝ) := by
    rw [Finset.sum_comm]
    simp only [withoutReplKernel_col_sum ht0 ht, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    field_simp [show ((Fintype.card V : ℝ) ^ t) ≠ 0 by positivity]
  rw [Finset.sum_congr rfl hrow_eq, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul] at htot
  nlinarith

private theorem withoutReplKernel_mean {V : Type*} [Fintype V] [DecidableEq V]
    (F : V → ℝ) {t : ℕ} (ht0 : 0 < t) (ht : t ≤ Fintype.card V) {R : Finset V}
    (hR : R ∈ (univ : Finset V).powersetCard t) :
    ∑ w : Fin t → V, withoutReplKernel t R w * ∑ i : Fin t, F (w i) = ∑ x ∈ R, F x := by
  have hzero (w : Fin t → V) (i : Fin t) (hwi : w i ∉ R) : withoutReplKernel t R w = 0 :=
    ite_eq_right fun hsub => hwi (hsub (Finset.mem_image.mpr ⟨i, mem_univ i, rfl⟩))
  have hmarg (i : Fin t) (x y : V) (hx : x ∈ R) (hy : y ∈ R) :
      ∑ w : Fin t → V, (if w i = x then withoutReplKernel t R w else 0) =
        ∑ w : Fin t → V, (if w i = y then withoutReplKernel t R w else 0) := by
    let π : Equiv.Perm V := Equiv.swap x y
    have hR_inv : R.map π.toEmbedding = R := by
      ext z
      simp only [Finset.mem_map_equiv, π, Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin t)) π) _ _ fun w => ?_
    change (if w i = x then withoutReplKernel t R w else 0) =
      (if π (w i) = y then withoutReplKernel t R (π ∘ w) else 0)
    simp only [withoutReplKernel_perm t π hR_inv w, show π (w i) = y ↔ w i = x from
      by rw [← Equiv.swap_apply_left x y]; exact π.injective.eq_iff]
  have hmarg_val (i : Fin t) (x : V) (hx : x ∈ R) :
      ∑ w : Fin t → V, (if w i = x then withoutReplKernel t R w else 0) = (t : ℝ)⁻¹ := by
    have hsum_R : ∑ y ∈ R, ∑ w : Fin t → V,
        (if w i = y then withoutReplKernel t R w else 0) = 1 := by
      rw [Finset.sum_comm, ← withoutReplKernel_row_sum ht0 ht hR]
      exact Finset.sum_congr rfl fun w _ => by by_cases hwi : w i ∈ R <;> simp [hwi, hzero w i]
    rw [Finset.sum_congr rfl fun y hy => hmarg i y x hy hx, Finset.sum_const,
      (Finset.mem_powersetCard.mp hR).2, nsmul_eq_mul] at hsum_R
    exact eq_inv_of_mul_eq_one_right hsum_R
  calc ∑ w : Fin t → V, withoutReplKernel t R w * ∑ i : Fin t, F (w i)
      = ∑ i : Fin t, ∑ w : Fin t → V, withoutReplKernel t R w * F (w i) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ _i : Fin t, ∑ x ∈ R, (t : ℝ)⁻¹ * F x :=
        Finset.sum_congr rfl fun i _ => by
          trans ∑ x ∈ R, (∑ w : Fin t → V, if w i = x then withoutReplKernel t R w else 0) * F x
          · simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ => by
              by_cases hwi : w i ∈ R <;> simp [hwi, hzero w i]
          · exact Finset.sum_congr rfl fun x hx => by rw [hmarg_val i x hx]
    _ = ∑ x ∈ R, F x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ht0.ne'), one_mul]

/-- **Hoeffding's convex comparison theorem** ([Hoeffding1963], Theorem 4): for any convex function
`φ : ℝ → ℝ`, any real-valued function `F` on a finite population `V`, and any `t ≤ card V`, the
average of `φ (∑ x ∈ R, F x)` over `t`-element subsets `R ⊆ V` is at most the average of
`φ (∑ i : Fin t, F (w i))` over independent uniform tuples `w : Fin t → V`. -/
theorem hoeffding_without_replacement_convex {V : Type*} [Fintype V]
    (F : V → ℝ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {t : ℕ}
    (ht : t ≤ Fintype.card V) :
    (∑ R ∈ (univ : Finset V).powersetCard t, φ (∑ x ∈ R, F x)) /
        ((Fintype.card V).choose t : ℝ) ≤
      (∑ w : Fin t → V, φ (∑ i : Fin t, F (w i))) / ((Fintype.card V : ℝ) ^ t) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos ht))]
  calc ∑ R ∈ (univ : Finset V).powersetCard t, φ (∑ x ∈ R, F x)
      ≤ ∑ R ∈ (univ : Finset V).powersetCard t,
          ∑ w : Fin t → V, withoutReplKernel t R w * φ (∑ i : Fin t, F (w i)) :=
        Finset.sum_le_sum fun R hR => by
          rw [← withoutReplKernel_mean F ht0 ht hR]
          simpa only [smul_eq_mul] using hφ.map_sum_le (fun w _ => withoutReplKernel_nonneg t R w)
            (withoutReplKernel_row_sum ht0 ht hR) (fun _ _ => Set.mem_univ _)
    _ = ∑ w : Fin t → V,
          (∑ R ∈ (univ : Finset V).powersetCard t, withoutReplKernel t R w) *
            φ (∑ i : Fin t, F (w i)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
    _ = (∑ w : Fin t → V, φ (∑ i : Fin t, F (w i))) / (Fintype.card V : ℝ) ^ t *
          ((Fintype.card V).choose t : ℝ) := by
        simp_rw [withoutReplKernel_col_sum ht0 ht, ← Finset.mul_sum]
        ring

/-- Expected sum of `F` over a uniformly random `t`-element subset of `V` equals
`t * 𝔼_{x ∼ V}[F x]`. -/
theorem hoeffding_without_replacement_expect {V : Type*} [Fintype V] [Nonempty V]
    (F : V → ℝ) {t : ℕ} (ht : t ≤ Fintype.card V) :
    (∑ R ∈ (univ : Finset V).powersetCard t, ∑ x ∈ R, F x) / ((Fintype.card V).choose t : ℝ) =
      (𝔼 x : V, F x) * t := by
  classical
  have h1 := hoeffding_without_replacement_convex F (convexOn_id convex_univ) ht
  have h2 := hoeffding_without_replacement_convex (fun x => -F x) (convexOn_id convex_univ) ht
  have havg := sum_pi_mul_sum (fun _ : Fin t => uniformOfFintype V) (fun _ => F)
  simp_rw [pi_uniformOfFintype, sum_uniformOfFintype_toReal_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.expect_eq_sum_div_card,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at havg
  simp only [id_eq, Finset.sum_neg_distrib, neg_div] at h1 h2
  rw [Fintype.expect_eq_sum_div_card]
  linarith

private theorem mgf_without_replacement_le {V : Type*} [Fintype V] [Nonempty V]
    (F : V → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {t : ℕ}
    (ht : t ≤ Fintype.card V) (s : ℝ) :
    (∑ R ∈ (univ : Finset V).powersetCard t, Real.exp (s * ∑ x ∈ R, F x)) /
        ((Fintype.card V).choose t : ℝ) ≤
      Real.exp (((𝔼 x : V, F x) * t) * (Real.exp s - 1)) := by
  have hconv : ConvexOn ℝ Set.univ (fun z : ℝ => Real.exp (s * z)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab => by
      simpa [smul_eq_mul, mul_add, mul_left_comm] using
        convexOn_exp.2 (Set.mem_univ (s * x)) (Set.mem_univ (s * y)) ha hb hab⟩
  refine (hoeffding_without_replacement_convex F hconv ht).trans ?_
  have hfactor :
      (∑ w : Fin t → V, Real.exp (s * ∑ i : Fin t, F (w i))) / (Fintype.card V : ℝ) ^ t =
        ((∑ x : V, Real.exp (s * F x)) / Fintype.card V) ^ t := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin t) (x : V) => Real.exp (s * F x)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1coord : (∑ x : V, Real.exp (s * F x)) / Fintype.card V ≤
      1 + (𝔼 x : V, F x) * (Real.exp s - 1) := by
    have hchord (x : V) : Real.exp (s * F x) ≤ 1 + F x * (Real.exp s - 1) := by
      have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ s)
        (sub_nonneg.mpr (hF x).2) (hF x).1 (sub_add_cancel 1 (F x))
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm (F x) s] at h
      linarith
    refine (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _ => hchord x) hcard_pos.le).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, add_div, div_self hcard_pos.ne', mul_div_right_comm,
      Fintype.expect_eq_sum_div_card]
  rw [hfactor]
  refine (pow_le_pow_left₀ (by positivity) h1coord t).trans
    ((Real.one_add_pow_le_exp (le_trans (by positivity) h1coord) t).trans_eq ?_)
  congr 1; ring

private theorem powersetCard_exp_markov {V : Type*} [Fintype V] [Nonempty V]
    (F : V → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t ≤ Fintype.card V)
    (P : Finset V → Prop) (s c : ℝ) (hP : ∀ R, P R → c ≤ s * ∑ x ∈ R, F x) :
    ((uniformOfFinset ((univ : Finset V).powersetCard t)
        (Finset.powersetCard_nonempty.mpr (ht.trans_eq Finset.card_univ.symm))).toOuterMeasure
      {R | P R}).toReal ≤
      Real.exp (-c + ((𝔼 x : V, F x) * t) * (Real.exp s - 1)) := by
  classical
  rw [toOuterMeasure_uniformOfFinset_toReal, Finset.card_powersetCard, Finset.card_univ,
    Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mgf_without_replacement_le F hF ht s) (Real.exp_pos _).le)
  rw [Finset.card_filter, Nat.cast_sum, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun R _ => ?_)
    (Nat.cast_nonneg _)
  split_ifs with hR
  · rw [Nat.cast_one, ← Real.exp_add]; exact Real.one_le_exp (by linarith [hP R hR])
  · rw [Nat.cast_zero]; positivity

/-- Multiplicative Chernoff upper tail for sampling without replacement from a finite set `V`
([Hoeffding1963], Theorem 4; [MitzenmacherUpfal2017], Section 4.2):
`Pr[∑ x ∈ R, F x ≥ (1 + γ) μ] ≤ exp(-γ^2 * μ / (2 + γ))` for all `γ ≥ 0`. -/
theorem hoeffding_without_replacement_ge {V : Type*} [Fintype V] [Nonempty V]
    (F : V → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t ≤ Fintype.card V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let μ := (𝔼 x : V, F x) * t
    ((uniformOfFinset ((univ : Finset V).powersetCard t)
        (Finset.powersetCard_nonempty.mpr (ht.trans_eq Finset.card_univ.symm))).toOuterMeasure
      {R | (1 + γ) * μ ≤ ∑ x ∈ R, F x}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / (2 + γ))) := by
  intro μ
  have hμ0 : 0 ≤ μ := mul_nonneg (Finset.expect_nonneg fun x _ => (hF x).1) (Nat.cast_nonneg t)
  refine (powersetCard_exp_markov F hF ht (fun R => (1 + γ) * μ ≤ ∑ x ∈ R, F x)
    (Real.log (1 + γ)) (Real.log (1 + γ) * ((1 + γ) * μ))
    fun R hR => mul_le_mul_of_nonneg_left hR (Real.log_nonneg (by linarith))).trans ?_
  rw [Real.exp_log (by linarith)]
  apply Real.exp_le_exp.mpr
  have hlog := Real.le_log_one_add_of_nonneg hγ
  have h2γ : (0 : ℝ) < 2 + γ := by linarith
  have hmul : (1 + γ) * (2 * γ / (γ + 2)) ≤ (1 + γ) * Real.log (1 + γ) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have halg : -(γ ^ 2 / (2 + γ)) = γ - (1 + γ) * (2 * γ / (γ + 2)) := by
    field_simp [h2γ.ne', show γ + 2 ≠ 0 by linarith]; ring
  nlinarith [mul_le_mul_of_nonneg_left hmul hμ0, show -(γ ^ 2 * μ / (2 + γ)) =
    μ * -(γ ^ 2 / (2 + γ)) by ring]

/-- Multiplicative Chernoff lower tail for sampling without replacement from a finite set `V`
([Hoeffding1963], Theorem 4; [MitzenmacherUpfal2017], Section 4.2):
`Pr[∑ x ∈ R, F x ≤ (1 - γ) μ] ≤ exp(-γ^2 * μ / 2)` for all `γ ≥ 0`. -/
theorem hoeffding_without_replacement_le {V : Type*} [Fintype V] [Nonempty V]
    (F : V → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t ≤ Fintype.card V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let μ := (𝔼 x : V, F x) * t
    ((uniformOfFinset ((univ : Finset V).powersetCard t)
        (Finset.powersetCard_nonempty.mpr (ht.trans_eq Finset.card_univ.symm))).toOuterMeasure
      {R | ∑ x ∈ R, F x ≤ (1 - γ) * μ}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / 2)) := by
  intro μ
  have hμ0 : 0 ≤ μ := mul_nonneg (Finset.expect_nonneg fun x _ => (hF x).1) (Nat.cast_nonneg t)
  refine (powersetCard_exp_markov F hF ht (fun R => ∑ x ∈ R, F x ≤ (1 - γ) * μ) (-γ)
    ((-γ) * ((1 - γ) * μ)) fun R hR => mul_le_mul_of_nonpos_left hR (neg_nonpos.mpr hγ)).trans ?_
  exact Real.exp_le_exp.mpr (by nlinarith [Real.exp_neg_le_one_sub_add_sq_div_two hγ])

/-- Two-sided multiplicative concentration bound for sampling without replacement from a finite set
`V` ([Hoeffding1963], Theorem 4; [MitzenmacherUpfal2017], Section 4.2): for `F : V → [0, 1]`,
`μ = (𝔼_{x ∼ V}[F x]) * t`, and `0 ≤ γ ≤ 1`,
`Pr[|∑ x ∈ R, F x - μ| ≥ γ * μ] ≤ 2 * exp(-γ^2 * μ / 3)`. -/
theorem hoeffding_without_replacement_abs_sub_ge {V : Type*} [Fintype V]
    [Nonempty V] (F : V → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {t : ℕ}
    (ht : t ≤ Fintype.card V) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let μ := (𝔼 x : V, F x) * t
    ((uniformOfFinset ((univ : Finset V).powersetCard t)
        (Finset.powersetCard_nonempty.mpr (ht.trans_eq Finset.card_univ.symm))).toOuterMeasure
      {R | γ * μ ≤ |∑ x ∈ R, F x - μ|}).toReal ≤
      2 * Real.exp (-(γ ^ 2 * μ / 3)) := by
  intro μ
  have hμ0 : 0 ≤ μ := mul_nonneg (Finset.expect_nonneg fun x _ => (hF x).1) (Nat.cast_nonneg t)
  set P := uniformOfFinset ((univ : Finset V).powersetCard t)
    (Finset.powersetCard_nonempty.mpr (ht.trans_eq Finset.card_univ.symm))
  have hunion := toOuterMeasure_abs_sub_ge_toReal_le P (fun R => ∑ x ∈ R, F x) μ (γ * μ)
  simp only [show μ + γ * μ = (1 + γ) * μ by ring, show μ - γ * μ = (1 - γ) * μ by ring] at hunion
  have hup : (P.toOuterMeasure {R | (1 + γ) * μ ≤ ∑ x ∈ R, F x}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / 3)) :=
    (hoeffding_without_replacement_ge F hF ht hγ0).trans
      (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity)
        (by linarith) (by linarith))))
  have hlo : (P.toOuterMeasure {R | ∑ x ∈ R, F x ≤ (1 - γ) * μ}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / 3)) :=
    (hoeffding_without_replacement_le F hF ht hγ0).trans
      (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity)
        (by norm_num) (by norm_num))))
  linarith

private example :
    let F : Fin 4 → ℝ := fun x => if x.val < 2 then 1 else 0
    ((uniformOfFinset ((univ : Finset (Fin 4)).powersetCard 2)
        (Finset.powersetCard_nonempty.mpr (by decide))).toOuterMeasure
      {R | 2 ≤ ∑ x ∈ R, F x}).toReal ≤ Real.exp (-(1 / 3 : ℝ)) ∧
      Real.exp (-(1 / 3 : ℝ)) < 1 := by
  intro F
  have hmean : (𝔼 x : Fin 4, F x) * (2 : ℕ) = 1 := by
    rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_four]; simp [F]; norm_num
  have h := hoeffding_without_replacement_ge F (fun x => by dsimp [F]; split_ifs <;> norm_num)
    (t := 2) (by decide) (γ := 1) zero_le_one
  dsimp only at h
  rw [hmean] at h
  exact ⟨by convert h using 2 <;> norm_num, Real.exp_lt_one_iff.mpr (by norm_num)⟩

end Cslib.Probability.PMF
