/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.Finset.Expect
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.Thinning
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Density
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hypothesis-Tightness Counterexamples: Concentration, Minwise, Thinning, and Bennett

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of the
flagship probability theorems across `k`-wise independent variance-sensitive concentration,
5-wise minwise rank bounds, independent thinning domination / couplings, and measure-theoretic
one-step Bennett bounds (while keeping all remaining hypotheses intact) falsifies the conclusion.

## Mapping from flagship theorems to counterexamples

* `Cslib.Probability.dens_abs_sum_sub_expect_le`:
  * Drop `ha : 0 < a`: `kwise_conc_drop_a_pos` (`m = 1`, `a = -10`, `μ = 1`).
  * Drop `g z y ≤ 1`: `kwise_conc_drop_g_le_one` (`m = 1`, `g () true = 100`, `μ = 50`, `a = 50`).
  * Drop `0 ≤ g z y`: `kwise_conc_drop_g_nonneg` (`m = 1`, `g () false = -100`, `μ = 1`, `a = 50`).
  * Drop `hh : IsKWiseIndependentHash (2 * m) h`: `kwise_conc_drop_kwise` (`1`-wise constant family
    on `Fin 20`, `m = 1`, `μ = 10`, `a = 10`).
  * Drop `hmean : ∑ z ∈ R, 𝔼 y, g z y ≤ μ`: `kwise_conc_drop_mean_le` (`2`-wise affine family over
    `ZMod 19`, `m = 1`, `μ = 2 / 3`, `a = 9`).
  * Drop `hmμ : 2 * m ≤ 3 * μ`: `kwise_conc_drop_m_le_mu` (`m = 2`, `Y = Fin 100`, `μ = 1 / 100`,
    `a = 99 / 100`).
* `Cslib.Probability.IsKWiseIndependentHash.dens_le_all`:
  * Drop `hh : IsKWiseIndependentHash 5 h`: `minwise_drop_five_wise` (`1`-wise constant family on
    `Fin 301`, `q = 300`, `#S = 300`).
  * Drop `hSq : #S ≤ q`: `minwise_drop_card_le_q` (`5`-wise trivial family into `Fin 1`, `#S = 300`,
    `q = 1`).
* `Cslib.Probability.Thinning.exists_thinning_coupling_explicit_density` & `thinning_le_bernoulli`:
  * Drop `hq : 0 < q` (explicit density): `thinning_explicit_density_drop_q_nonneg` (`ι = Empty`,
    `t = 1 / 2`, `q = -1 / 2`, `μ = PMF.pure ∅`, giving `t q / (1 - t + t q) = -1 < 0`).
  * Drop `hspread : IsSpreadLaw q μ` (explicit density):
    `thinning_explicit_density_drop_isSpreadLaw` (`ι = Unit`, `t = 1 / 2`, `q = 1 / 2`,
    `μ = PMF.pure univ`, density `1 / 3 < 1 / 2`).
  * Drop `ht : 0 ≤ t`: `thinning_le_bernoulli_drop_t_nonneg` (`ι = Fin 2`, `t = -1`, `p = 1 / 2`,
    `q = 1`, `U = {univ}`).
  * Drop `hp' : p < 1`: `thinning_le_bernoulli_drop_p_lt_one` (`ι = Fin 2`, `t = 1 / 2`, `p = 2`,
    `q = 1`, `U = {s | s.Nonempty}`).
  * Drop `hU : IsUpperSet U`: `thinning_le_bernoulli_drop_isUpperSet` (`ι = Unit`, `t = 1 / 2`,
    `p = 1 / 2`, `q = 1`, `U = {∅}`).
  * Drop `hcond : t * q * (1 - p) ≤ p * (1 - t)`: `thinning_le_bernoulli_drop_cond` (`ι = Unit`,
    `t = 1 / 2`, `p = 1 / 4`, `q = 1`, `U = {univ}`).
  * Drop `hμ : ∀ j, 0 ≤ μ j`: `thinning_le_bernoulli_drop_mu_nonneg` (`ι = Unit`, `t = 1 / 4`,
    `p = 1 / 2`, `q = 3`, signed mass `μ univ = 3`, `μ ∅ = -3`).
* `ProbabilityTheory.measure_ge_le_bennett_of_mgf_le` & `mgf_le_exp_bennett_of_le`:
  * Drop `hB : ∀ᵐ ω ∂μ, X ω ≤ B`: `bennett_tail_drop_upper_bound` (telescoping `PMF ℕ`,
    `X n = n + 1`, non-integrable `exp (t * X)` gives Bochner `mgf = 0` for `t > 0` while
    `μ.real {1 ≤ X} = 1`).
  * Drop `hX : AEMeasurable X μ`: `bennett_tail_drop_aemeasurable` (`Bool` with indiscrete `⊥`
    σ-algebra and `Measure.dirac true`, `X = 1_{true}`, non-measurable `exp (t * X)` gives
    `mgf = 0` for `t > 0`).
  * Drop `hε : 0 ≤ ε`: `bennett_tail_drop_eps_nonneg` (`Unit`, `X = 0`, `b = 1`, `v = 2`, `ε = -1`).
  * Drop `hmgf`: `bennett_tail_drop_mgf` (`Unit`, `X = 1`, `b = 1`, `v = 1`, `ε = 1`).
  * Drop `hmean : ∫ X ∂μ ≤ 0`: `bennett_mgf_drop_mean_nonpos` (`Unit`, `X = 1`, `b = 1`, `v = 1`,
    `t = 1`).
  * Drop `hupper : ∀ᵐ ω ∂μ, X ω ≤ b`: `bennett_mgf_drop_upper_bound` (`Bool` coin `1 / 21` on
    `20`, `20 / 21` on `-1`, `b = 1`, `v = 20`, `t = 1`).
  * Drop `hvar : ∫ X² ∂μ ≤ v`: `bennett_mgf_drop_var_bound` (Rademacher `±1`, `b = 1`, `v = 0`,
    `t = 1`).
  * Drop `ht : 0 ≤ t`: `bennett_mgf_drop_t_nonneg` (`Unit`, `X = -2`, `b = 1`, `v = 4`, `t = -1`).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

/-! ### 1. `k`-Wise Independent Variance-Sensitive Concentration -/

section KWiseConcentration

open Finset Fintype Cslib.Probability
open scoped BigOperators

private lemma isKWise_one_const {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    IsKWiseIndependentHash 1 (fun (i : Y) (_ : X) => i) where
  dens_filter_restrict_eq {T} hT y := by
    classical
    interval_cases hc : #T
    · obtain rfl := card_eq_zero.mp hc
      have hf : ({i : Y | (∅ : Finset X).restrict (fun _ => i) = y} : Finset Y) = univ :=
        filter_true_of_mem fun _ _ => funext fun x => (notMem_empty _ x.property).elim
      rw [hf, dens_univ, pow_zero, inv_one]
    · obtain ⟨x, rfl⟩ := card_eq_one.mp hc
      have hf : ({i : Y | ({x} : Finset X).restrict (fun _ => i) = y} : Finset Y) =
          {y ⟨x, mem_singleton_self x⟩} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton, funext_iff, Subtype.forall,
          restrict]
        exact ⟨fun hi => hi x rfl, by rintro hi a rfl; exact hi⟩
      rw [hf, dens_eq_card_div_card, card_singleton, Nat.cast_one, pow_one, one_div]

/-- Necessity of `ha : 0 < a` in `dens_abs_sum_sub_expect_le`: with `m = 1`, `μ = 1`, `R = ∅`,
and `a = -10`, every seed satisfies `-10 ≤ |0|` (`dens = 1`), exceeding `2 * (3 / 100) = 3 / 50`. -/
theorem kwise_conc_drop_a_pos :
    ∃ (h : Bool → Unit → Bool) (R : Finset Unit) (g : Unit → Bool → ℝ) (μ a : ℝ),
      1 ≤ (1 : ℕ) ∧ IsKWiseIndependentHash (2 * 1) h ∧
      (∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) ∧
      ∑ z ∈ R, (𝔼 y, g z y) ≤ μ ∧ 2 * ((1 : ℕ) : ℝ) ≤ 3 * μ ∧ ¬ (0 < a) ∧
      ¬ ((dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤
          2 * (3 * ((1 : ℕ) : ℝ) * μ / a ^ 2) ^ 1) := by
  let h : Bool → Unit → Bool := fun i _ => i
  have hh : IsKWiseIndependentHash (2 * 1) h :=
    (isKWiseIndependentHash_id (X := Unit) (Y := Bool) 2).comp_seedEquiv
      (Equiv.funUnique Unit Bool).symm
  refine ⟨h, ∅, fun _ _ => 0, 1, -10, le_rfl, hh,
    fun _ hz => False.elim (notMem_empty _ hz), by norm_num, by norm_num, by norm_num, ?_⟩
  have hf : ({i : Bool | (-10 : ℝ) ≤ |∑ z ∈ (∅ : Finset Unit), (0 - 𝔼 y : Bool, (0 : ℝ))|} :
      Finset Bool) = univ :=
    filter_true_of_mem fun _ _ => by norm_num
  rw [hf, dens_univ, NNRat.cast_one]
  norm_num

/-- Necessity of `g z y ≤ 1` in `dens_abs_sum_sub_expect_le`: with `m = 1`, `g () true = 100`,
`g () false = 0`, `μ = 50`, `a = 50`, every seed deviates by `50` (`dens = 1 > 3 / 25`). -/
theorem kwise_conc_drop_g_le_one :
    ∃ (h : Bool → Unit → Bool) (R : Finset Unit) (g : Unit → Bool → ℝ) (μ a : ℝ),
      1 ≤ (1 : ℕ) ∧ IsKWiseIndependentHash (2 * 1) h ∧
      (∀ z ∈ R, ∀ y, 0 ≤ g z y) ∧ ¬ (∀ z ∈ R, ∀ y, g z y ≤ 1) ∧
      ∑ z ∈ R, (𝔼 y, g z y) ≤ μ ∧ 2 * ((1 : ℕ) : ℝ) ≤ 3 * μ ∧ 0 < a ∧
      ¬ ((dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤
          2 * (3 * ((1 : ℕ) : ℝ) * μ / a ^ 2) ^ 1) := by
  let h : Bool → Unit → Bool := fun i _ => i
  let g : Unit → Bool → ℝ := fun _ b => if b then 100 else 0
  have hh : IsKWiseIndependentHash (2 * 1) h :=
    (isKWiseIndependentHash_id (X := Unit) (Y := Bool) 2).comp_seedEquiv
      (Equiv.funUnique Unit Bool).symm
  have hexp : (𝔼 y : Bool, g () y) = 50 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    norm_num [g]
  refine ⟨h, {()}, g, 50, 50, le_rfl, hh,
    fun _ _ y => by cases y <;> norm_num [g],
    fun hle => by have h1 := hle () (mem_singleton_self ()) true; norm_num [g] at h1,
    by simp only [sum_singleton, hexp, le_rfl], by norm_num, by norm_num, ?_⟩
  have hf : ({i : Bool | (50 : ℝ) ≤ |∑ z ∈ ({()} : Finset Unit), (g z (h i z) - 𝔼 y, g z y)|} :
      Finset Bool) = univ :=
    filter_true_of_mem fun i _ => by
      simp only [sum_singleton, hexp, h]
      cases i <;> norm_num [g]
  rw [hf, dens_univ, NNRat.cast_one]
  norm_num

/-- Necessity of `0 ≤ g z y` in `dens_abs_sum_sub_expect_le`: with `m = 1`, `g () true = 0`,
`g () false = -100`, `μ = 1`, `a = 50`, every seed deviates by `50` (`dens = 1 > 3 / 1250`). -/
theorem kwise_conc_drop_g_nonneg :
    ∃ (h : Bool → Unit → Bool) (R : Finset Unit) (g : Unit → Bool → ℝ) (μ a : ℝ),
      1 ≤ (1 : ℕ) ∧ IsKWiseIndependentHash (2 * 1) h ∧
      (∀ z ∈ R, ∀ y, g z y ≤ 1) ∧ ¬ (∀ z ∈ R, ∀ y, 0 ≤ g z y) ∧
      ∑ z ∈ R, (𝔼 y, g z y) ≤ μ ∧ 2 * ((1 : ℕ) : ℝ) ≤ 3 * μ ∧ 0 < a ∧
      ¬ ((dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤
          2 * (3 * ((1 : ℕ) : ℝ) * μ / a ^ 2) ^ 1) := by
  let h : Bool → Unit → Bool := fun i _ => i
  let g : Unit → Bool → ℝ := fun _ b => if b then 0 else -100
  have hh : IsKWiseIndependentHash (2 * 1) h :=
    (isKWiseIndependentHash_id (X := Unit) (Y := Bool) 2).comp_seedEquiv
      (Equiv.funUnique Unit Bool).symm
  have hexp : (𝔼 y : Bool, g () y) = -50 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    norm_num [g]
  refine ⟨h, {()}, g, 1, 50, le_rfl, hh,
    fun _ _ y => by cases y <;> norm_num [g],
    fun hnn => by have h0 := hnn () (mem_singleton_self ()) false; norm_num [g] at h0,
    by simp only [sum_singleton, hexp]; norm_num, by norm_num, by norm_num, ?_⟩
  have hf : ({i : Bool | (50 : ℝ) ≤ |∑ z ∈ ({()} : Finset Unit), (g z (h i z) - 𝔼 y, g z y)|} :
      Finset Bool) = univ :=
    filter_true_of_mem fun i _ => by
      simp only [sum_singleton, hexp, h]
      cases i <;> norm_num [g]
  rw [hf, dens_univ, NNRat.cast_one]
  norm_num

/-- Necessity of `hh : IsKWiseIndependentHash (2 * m) h` in `dens_abs_sum_sub_expect_le`: the
constant family `h i _ = i` on `Fin 20` is `1`-wise (but not `2`-wise) independent, satisfies all
other hypotheses at `m = 1`, `μ = 10`, `a = 10`, and deviates by `10` with density `1 > 3 / 5`. -/
theorem kwise_conc_drop_kwise :
    ∃ (h : Bool → Fin 20 → Bool) (R : Finset (Fin 20)) (g : Fin 20 → Bool → ℝ) (μ a : ℝ),
      1 ≤ (1 : ℕ) ∧ IsKWiseIndependentHash 1 h ∧ ¬ IsKWiseIndependentHash (2 * 1) h ∧
      (∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) ∧
      ∑ z ∈ R, (𝔼 y, g z y) ≤ μ ∧ 2 * ((1 : ℕ) : ℝ) ≤ 3 * μ ∧ 0 < a ∧
      ¬ ((dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤
          2 * (3 * ((1 : ℕ) : ℝ) * μ / a ^ 2) ^ 1) := by
  let h : Bool → Fin 20 → Bool := fun i _ => i
  let g : Fin 20 → Bool → ℝ := fun _ b => if b then 1 else 0
  have hnot2 : ¬ IsKWiseIndependentHash (2 * 1) h := fun hh => by
    let T : Finset (Fin 20) := {0, 1}
    have hd := hh.dens_filter_restrict_eq (T := T) (by decide) (fun z => decide (z.val = 0))
    have hemp :
        ({i : Bool | T.restrict (h i) = fun z => decide (z.val = 0)} : Finset Bool) = ∅ := by
      refine eq_empty_of_forall_notMem fun i hi => ?_
      have hfun := (mem_filter.mp hi).2
      have h0 : i = true := congrFun hfun ⟨0, by decide⟩
      have h1 : i = false := congrFun hfun ⟨1, by decide⟩
      exact Bool.false_ne_true (h1.symm.trans h0)
    rw [hemp, dens_empty] at hd
    norm_num [T] at hd
  have hexp : ∀ z : Fin 20, (𝔼 y : Bool, g z y) = 1 / 2 := fun z => by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    norm_num [g]
  refine ⟨h, univ, g, 10, 10, le_rfl, isKWise_one_const, hnot2,
    fun _ _ y => by cases y <;> norm_num [g],
    by simp only [hexp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num,
    by norm_num, by norm_num, ?_⟩
  have hf : ({i : Bool | (10 : ℝ) ≤ |∑ z ∈ (univ : Finset (Fin 20)), (g z (h i z) - 𝔼 y, g z y)|} :
      Finset Bool) = univ :=
    filter_true_of_mem fun i _ => by
      simp only [hexp, h]
      cases i <;>
        simp only [g, ↓reduceIte, Bool.false_eq_true, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul] <;> norm_num
  rw [hf, dens_univ, NNRat.cast_one]
  norm_num

/-- Necessity of `hmean : ∑ z ∈ R, 𝔼 y, g z y ≤ μ` in `dens_abs_sum_sub_expect_le`: for the
`2`-wise affine hash family `h (a, b) x = a * x + b` on `ZMod 19` with `g _ y = 1_{y.val < 9}`,
`m = 1`, `μ = 2 / 3`, and `a = 9`, all 19 constant seeds `(0, b)` deviate by at least `9`, giving
density at least `1 / 19 > 4 / 81`. -/
theorem kwise_conc_drop_mean_le :
    ∃ (h : (ZMod 19 × ZMod 19) → ZMod 19 → ZMod 19) (R : Finset (ZMod 19))
      (g : ZMod 19 → ZMod 19 → ℝ) (μ a : ℝ),
      1 ≤ (1 : ℕ) ∧ IsKWiseIndependentHash (2 * 1) h ∧
      (∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) ∧
      ¬ (∑ z ∈ R, (𝔼 y, g z y) ≤ μ) ∧ 2 * ((1 : ℕ) : ℝ) ≤ 3 * μ ∧ 0 < a ∧
      ¬ ((dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤
          2 * (3 * ((1 : ℕ) : ℝ) * μ / a ^ 2) ^ 1) := by
  let h : (ZMod 19 × ZMod 19) → ZMod 19 → ZMod 19 := fun p x => p.1 * x + p.2
  let g : ZMod 19 → ZMod 19 → ℝ := fun _ y => if y.val < 9 then 1 else 0
  have hcard19 : Fintype.card (ZMod 19) = 19 := ZMod.card 19
  have hlt9 : ({y : ZMod 19 | y.val < 9} : Finset (ZMod 19)).card = 9 := by decide
  have hexp : ∀ z : ZMod 19, (𝔼 y : ZMod 19, g z y) = 9 / 19 := fun z => by
    rw [Fintype.expect_eq_sum_div_card, hcard19]
    simp only [g, sum_boole, hlt9]
    norm_num
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hh : IsKWiseIndependentHash (2 * 1) h :=
    isKWiseIndependentHash_two_iff.mpr ⟨isPairwiseIndependentHash_mul_add, inferInstance⟩
  refine ⟨h, univ, g, 2 / 3, 9, le_rfl, hh,
    fun _ _ y => by dsimp only [g]; split_ifs <;> norm_num,
    by simp only [hexp, sum_const, card_univ, hcard19, nsmul_eq_mul]; norm_num,
    by norm_num, by norm_num, ?_⟩
  let S : Finset (ZMod 19 × ZMod 19) := univ.image fun b : ZMod 19 => (0, b)
  let B : Finset (ZMod 19 × ZMod 19) :=
    {i | (9 : ℝ) ≤ |∑ z ∈ (univ : Finset (ZMod 19)), (g z (h i z) - 𝔼 y, g z y)|}
  have hsub : S ⊆ B := by
    intro i hi
    obtain ⟨b, -, rfl⟩ := mem_image.mp hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hconst : ∀ z : ZMod 19, h (0, b) z = b := fun z => by simp only [h, zero_mul, zero_add]
    simp only [hconst, hexp]
    simp only [sum_const, card_univ, hcard19, nsmul_eq_mul, g]
    split_ifs <;> norm_num
  have hS_dens : (dens S : ℝ) = 1 / 19 := by
    have hcardS : S.card = 19 := by
      rw [card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).2), card_univ, hcard19]
    rw [nnratCast_dens, hcardS, Fintype.card_prod, hcard19]
    norm_num
  have hle : (1 : ℝ) / 19 ≤ (dens B : ℝ) := hS_dens ▸ (NNRat.cast_le.mpr (dens_le_dens hsub))
  intro hbound
  linarith [hle.trans hbound]

/-- Necessity of `hmμ : 2 * m ≤ 3 * μ` in `dens_abs_sum_sub_expect_le`: at `m = 2`, `Y = Fin 100`,
`g () y = 1_{y = 0}`, `μ = 1 / 100`, and `a = 99 / 100`, seed `0` deviates by `99 / 100`, giving
density `1 / 100 > 2 * (6 / 100 / (99 / 100) ^ 2) ^ 2 = 720000 / 96059601`. -/
theorem kwise_conc_drop_m_le_mu :
    ∃ (h : Fin 100 → Unit → Fin 100) (R : Finset Unit) (g : Unit → Fin 100 → ℝ) (μ a : ℝ),
      1 ≤ (2 : ℕ) ∧ IsKWiseIndependentHash (2 * 2) h ∧
      (∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) ∧
      ∑ z ∈ R, (𝔼 y, g z y) ≤ μ ∧ ¬ (2 * ((2 : ℕ) : ℝ) ≤ 3 * μ) ∧ 0 < a ∧
      ¬ ((dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤
          2 * (3 * ((2 : ℕ) : ℝ) * μ / a ^ 2) ^ 2) := by
  let h : Fin 100 → Unit → Fin 100 := fun i _ => i
  let g : Unit → Fin 100 → ℝ := fun _ y => if y = 0 then 1 else 0
  have hh : IsKWiseIndependentHash (2 * 2) h :=
    (isKWiseIndependentHash_id (X := Unit) (Y := Fin 100) 4).comp_seedEquiv
      (Equiv.funUnique Unit (Fin 100)).symm
  have hexp : (𝔼 y : Fin 100, g () y) = 1 / 100 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [g, Fintype.sum_ite_eq']
    norm_num
  refine ⟨h, {()}, g, 1 / 100, 99 / 100, by decide, hh,
    fun _ _ y => by dsimp only [g]; split_ifs <;> norm_num,
    by simp only [sum_singleton, hexp, le_rfl], by norm_num, by norm_num, ?_⟩
  let B : Finset (Fin 100) :=
    {i | (99 / 100 : ℝ) ≤ |∑ z ∈ ({()} : Finset Unit), (g z (h i z) - 𝔼 y, g z y)|}
  have hsub : ({(0 : Fin 100)} : Finset (Fin 100)) ⊆ B := by
    intro i hi
    obtain rfl := mem_singleton.mp hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [sum_singleton, hexp, h, g, ↓reduceIte]
    norm_num
  have hle : (1 : ℝ) / 100 ≤ (dens B : ℝ) := by
    have h0 : (dens ({(0 : Fin 100)} : Finset (Fin 100)) : ℝ) = 1 / 100 := by
      rw [nnratCast_dens, card_singleton, Fintype.card_fin]
      norm_num
    exact h0 ▸ (NNRat.cast_le.mpr (dens_le_dens hsub))
  intro hbound
  linarith [hle.trans hbound]

end KWiseConcentration

/-! ### 2. Five-Wise Independent Minwise Hashing -/

section Minwise

open Finset Cslib.Probability

/-- Necessity of `hh : IsKWiseIndependentHash 5 h` in `IsKWiseIndependentHash.dens_le_all`:
the constant family `h s _ = s` into `Fin 300` is `1`-wise (not `5`-wise) independent, satisfies
`0 ∉ univ.erase 0`, `0 < 300`, and `300 ≤ 300`, yet `0` ties every competitor (`1 > 256 / 300`). -/
theorem minwise_drop_five_wise :
    ∃ (h : Fin 300 → Fin 301 → Fin 300) (S : Finset (Fin 301)) (x : Fin 301),
      IsKWiseIndependentHash 1 h ∧ ¬ IsKWiseIndependentHash 5 h ∧
      x ∉ S ∧ 0 < #S ∧ #S ≤ 300 ∧
      ¬ ((dens {s | ∀ y ∈ S, h s x ≤ h s y} : ℝ) ≤ 256 / (#S : ℝ)) := by
  let h : Fin 300 → Fin 301 → Fin 300 := fun s _ => s
  let S : Finset (Fin 301) := univ.erase 0
  have hcard : #S = 300 := by
    rw [card_erase_of_mem (mem_univ (0 : Fin 301)), card_univ, Fintype.card_fin]
  have hnot5 : ¬ IsKWiseIndependentHash 5 h := fun hh => by
    let T : Finset (Fin 301) := {0, 1}
    have hd := hh.dens_filter_restrict_eq (T := T) (by decide)
      (fun z => if z.val = 0 then (0 : Fin 300) else 1)
    have hemp : ({s : Fin 300 | T.restrict (h s) =
        fun z => if z.val = 0 then (0 : Fin 300) else 1} : Finset (Fin 300)) = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      have hfun := (mem_filter.mp hs).2
      have h0 : s = 0 := congrFun hfun ⟨0, by decide⟩
      have h1 : s = 1 := congrFun hfun ⟨1, by decide⟩
      exact absurd (h0.symm.trans h1) (by decide)
    rw [hemp, dens_empty] at hd
    norm_num [T] at hd
  refine ⟨h, S, 0, isKWise_one_const, hnot5, notMem_erase 0 univ, by omega, by omega, ?_⟩
  have hf : ({s : Fin 300 | ∀ y ∈ S, h s 0 ≤ h s y} : Finset (Fin 300)) = univ :=
    filter_true_of_mem fun _ _ _ _ => le_rfl
  rw [hf, dens_univ, NNRat.cast_one, hcard]
  norm_num

/-- Necessity of `hSq : #S ≤ q` in `IsKWiseIndependentHash.dens_le_all`: the trivial family into
`Fin 1` is `5`-wise independent, with `0 ∉ univ.erase 0` and `#S = 300 > 1`, yet every seed ties
all competitors (`dens = 1 > 256 / 300`). -/
theorem minwise_drop_card_le_q :
    ∃ (h : Unit → Fin 301 → Fin 1) (S : Finset (Fin 301)) (x : Fin 301),
      IsKWiseIndependentHash 5 h ∧ x ∉ S ∧ 0 < #S ∧ ¬ (#S ≤ 1) ∧
      ¬ ((dens {s | ∀ y ∈ S, h s x ≤ h s y} : ℝ) ≤ 256 / (#S : ℝ)) := by
  let h : Unit → Fin 301 → Fin 1 := fun _ _ => 0
  let S : Finset (Fin 301) := univ.erase 0
  have hcard : #S = 300 := by
    rw [card_erase_of_mem (mem_univ (0 : Fin 301)), card_univ, Fintype.card_fin]
  have hh : IsKWiseIndependentHash 5 h :=
    ⟨fun {T} _ y => by
      have hf : ({s : Unit | T.restrict (h s) = y} : Finset Unit) = univ :=
        filter_true_of_mem fun _ _ => funext fun z => Subsingleton.elim _ _
      rw [hf, dens_univ, Fintype.card_fin, Nat.cast_one, one_pow, inv_one]⟩
  refine ⟨h, S, 0, hh, notMem_erase 0 univ, by omega, by omega, ?_⟩
  have hf : ({s : Unit | ∀ y ∈ S, h s 0 ≤ h s y} : Finset Unit) = univ :=
    filter_true_of_mem fun _ _ _ _ => le_rfl
  rw [hf, dens_univ, NNRat.cast_one, hcard]
  norm_num

end Minwise

/-! ### 3. Independent Thinning Domination and Containing Couplings -/

section Thinning

open Finset Cslib Cslib.Probability Cslib.Probability.Thinning Cslib.Probability.Spread
open scoped BigOperators

/-- Necessity of `hq : 0 < q` in `exists_thinning_coupling_explicit_density`: on `Empty` with
`t = 1 / 2`, `q = -1 / 2`, and `μ = PMF.pure ∅`, `μ` is `(-1 / 2)`-spread, yet the explicit target
density `t * q / (1 - t + t * q) = -1` lies outside `[0, 1]`. -/
theorem thinning_explicit_density_drop_q_nonneg :
    ∃ (t q : ℝ) (ht : 0 < t) (ht' : t < 1) (μ : PMF (Finset Empty)),
      ¬ (0 < q) ∧ IsSpreadLaw q μ ∧
      ¬ ∃ (hp : 0 ≤ t * q / (1 - t + t * q)) (hp' : t * q / (1 - t + t * q) ≤ 1)
          (γ : PMF (Finset Empty × Finset Empty)),
          PMF.IsCoupling γ (thin μ t ht.le ht'.le)
            (bernoulliSubsetPMF ⟨t * q / (1 - t + t * q), hp, hp'⟩) ∧
          ∀ z ∈ γ.support, z.1 ⊆ z.2 := by
  refine ⟨1 / 2, -1 / 2, by norm_num, by norm_num, PMF.pure ∅, by norm_num, ?_, ?_⟩
  · intro I
    have hI : I = ∅ := eq_empty_of_forall_notMem fun x => x.elim
    subst hI
    have huniv : (univ : Finset (Finset Empty)) = {∅} := by
      ext J
      simp only [mem_univ, mem_singleton, true_iff]
      exact eq_empty_of_forall_notMem fun x => x.elim
    rw [huniv, sum_singleton]
    simp only [↓reduceIte, PMF.pure_apply_self, ENNReal.toReal_one, card_empty, pow_zero, le_rfl]
  · rintro ⟨hp, -⟩
    norm_num at hp

/-- Necessity of `hspread : IsSpreadLaw q μ` in `exists_thinning_coupling_explicit_density`:
on `Unit` with `t = 1 / 2`, `q = 1 / 2`, and `μ = PMF.pure univ`, the thinned law assigns mass
`1 / 2` to `univ` while `bernoulliSubsetPMF (1 / 3)` assigns mass `1 / 3`, precluding any
containing coupling. -/
theorem thinning_explicit_density_drop_isSpreadLaw :
    ∃ (t q : ℝ) (ht : 0 < t) (ht' : t < 1) (μ : PMF (Finset Unit)),
      0 < q ∧ ¬ IsSpreadLaw q μ ∧
      ¬ ∃ (hp : 0 ≤ t * q / (1 - t + t * q)) (hp' : t * q / (1 - t + t * q) ≤ 1)
          (γ : PMF (Finset Unit × Finset Unit)),
          PMF.IsCoupling γ (thin μ t ht.le ht'.le)
            (bernoulliSubsetPMF ⟨t * q / (1 - t + t * q), hp, hp'⟩) ∧
          ∀ z ∈ γ.support, z.1 ⊆ z.2 := by
  let μ : PMF (Finset Unit) := PMF.pure univ
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, μ, by norm_num, ?_, ?_⟩
  · intro hsp
    have h1 := hsp (univ : Finset Unit)
    have hsum : (∑ J : Finset Unit, if (univ : Finset Unit) ⊆ J then (μ J).toReal else 0) = 1 := by
      rw [sum_eq_single (univ : Finset Unit)]
      · simp only [subset_refl, ↓reduceIte, μ, PMF.pure_apply_self, ENNReal.toReal_one]
      · intro J _ hJ
        rw [ite_eq_right (fun hsub => hJ (eq_univ_of_forall fun u => hsub (mem_univ u)))]
      · exact fun h => False.elim (h (mem_univ _))
    rw [hsum, card_univ, Fintype.card_unit, pow_one] at h1
    norm_num at h1
  · rintro ⟨hp, hp', γ, hγ, hsub⟩
    let pIcc : Set.Icc (0 : ℝ) 1 :=
      ⟨(1 / 2) * (1 / 2) / (1 - 1 / 2 + (1 / 2) * (1 / 2)), hp, hp'⟩
    have hle : thin μ (1 / 2) (by norm_num) (by norm_num) univ ≤
        bernoulliSubsetPMF (α := Unit) pIcc univ := by
      rw [← hγ.1, ← hγ.2, PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun z => ?_
      by_cases hz1 : (univ : Finset Unit) = z.1
      · by_cases hsupp : z ∈ γ.support
        · have hz2 : (univ : Finset Unit) = z.2 :=
            (eq_univ_of_forall fun u => hsub z hsupp (hz1 ▸ mem_univ u)).symm
          simp only [← hz1, ← hz2, ↓reduceIte, le_rfl]
        · rw [(γ.apply_eq_zero_iff z).mpr hsupp]
          simp only [ite_self, le_rfl]
      · simp only [hz1, ↓reduceIte, zero_le]
    have hreal : (thin μ (1 / 2) (by norm_num) (by norm_num) univ).toReal ≤
        (bernoulliSubsetPMF (α := Unit) pIcc univ).toReal :=
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
    have hlhs : (thin μ (1 / 2) (by norm_num) (by norm_num) univ).toReal = 1 / 2 := by
      have hsum := sum_thin_mul μ (1 / 2) (by norm_num) (by norm_num)
        (fun j : Finset Unit => if j = univ then (1 : ℝ) else 0)
      have hleft : (∑ j : Finset Unit, (thin μ (1 / 2) (by norm_num) (by norm_num) j).toReal *
          if j = univ then (1 : ℝ) else 0) =
          (thin μ (1 / 2) (by norm_num) (by norm_num) univ).toReal := by
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [hleft] at hsum
      rw [hsum, sum_eq_single (univ : Finset Unit)]
      · simp only [μ, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, BitString.bernoulliAverage,
          BitString.bernoulliWeight, retain]
        rw [Fintype.sum_equiv (Equiv.funUnique Unit Bool) _
          (fun b => (if b then (1 / 2 : ℝ) else 1 - 1 / 2) *
            if (univ.filter fun _ : Unit => b) = univ then 1 else 0) (fun x => by
              simp only [Fintype.prod_unique, Equiv.funUnique_apply]; rfl)]
        rw [Fintype.sum_bool]
        norm_num
      · intro J _ hJ
        simp only [μ, PMF.pure_apply_of_ne univ J hJ, ENNReal.toReal_zero, zero_mul]
      · exact fun h => False.elim (h (mem_univ _))
    have hrhs : (bernoulliSubsetPMF (α := Unit) pIcc univ).toReal = 1 / 3 := by
      rw [bernoulliSubsetPMF_apply, card_univ, Fintype.card_unit]
      norm_num [pIcc]
    linarith

private lemma isSpread_one_indicator_univ {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsSpread (1 : ℝ) (fun j : Finset ι => if j = univ then (1 : ℝ) else 0) := fun I => by
  rw [one_pow, sum_eq_single (univ : Finset ι)]
  · simp only [subset_univ, ↓reduceIte, le_rfl]
  · intro J _ hJ
    simp only [ite_eq_right hJ, ite_self]
  · intro h
    exact False.elim (h (mem_univ _))

private lemma upperSet_singleton_univ {ι : Type*} [Fintype ι] :
    IsUpperSet ({univ} : Set (Finset ι)) := fun _ _ hAB hA => by
  rw [Set.mem_singleton_iff] at hA ⊢
  exact eq_univ_of_forall fun i => hAB (hA ▸ mem_univ i)

private lemma bernoulliAverage_indicator_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    BitString.bernoulliAverage r (fun w : ι → Bool =>
      ({univ} : Set (Finset ι)).indicator (1 : Finset ι → ℝ) (univ.filter fun i => w i)) =
      r ^ Fintype.card ι := by
  rw [BitString.bernoulliAverage, sum_eq_single (fun _ : ι => true)]
  · simp only [BitString.bernoulliWeight, ↓reduceIte, prod_const, card_univ, filter_true,
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  · intro w _ hw
    have hne : (univ.filter fun i : ι => w i = true) ≠ univ := fun heq =>
      hw <| funext fun i =>
        (mem_filter.mp (show i ∈ univ.filter (fun j : ι => w j = true) from
          heq.symm ▸ mem_univ i)).2
    simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  · intro h
    exact False.elim (h (mem_univ _))

/-- Necessity of `ht : 0 ≤ t` in `thinning_le_bernoulli`: on `Fin 2` with `t = -1`, `p = 1 / 2`,
`q = 1`, `μ = 1_{univ}`, and `U = {univ}`, the thinned weight `(-1)² = 1` exceeds `1 / 4`. -/
theorem thinning_le_bernoulli_drop_t_nonneg :
    ∃ (t p q : ℝ) (μ : Finset (Fin 2) → ℝ) (U : Set (Finset (Fin 2))),
      ¬ (0 ≤ t) ∧ t < 1 ∧ 0 < p ∧ p < 1 ∧ 0 ≤ q ∧
      t * q * (1 - p) ≤ p * (1 - t) ∧ (∀ j, 0 ≤ μ j) ∧ IsSpread q μ ∧ IsUpperSet U ∧
      ¬ ((∑ j : Finset (Fin 2), μ j * BitString.bernoulliAverage t
          (fun x => U.indicator (1 : Finset (Fin 2) → ℝ) (retain j x))) ≤
        BitString.bernoulliAverage p (fun w =>
          U.indicator (1 : Finset (Fin 2) → ℝ) (univ.filter fun i => w i))) := by
  let μ : Finset (Fin 2) → ℝ := fun j => if j = univ then 1 else 0
  let U : Set (Finset (Fin 2)) := {univ}
  refine ⟨-1, 1 / 2, 1, μ, U, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun j => by dsimp only [μ]; split_ifs <;> norm_num,
    isSpread_one_indicator_univ, upperSet_singleton_univ, ?_⟩
  rw [sum_eq_single (univ : Finset (Fin 2))]
  · simp only [μ, ↓reduceIte, one_mul, retain, U, bernoulliAverage_indicator_univ, Fintype.card_fin]
    norm_num
  · intro j _ hj
    simp only [μ, ite_eq_right hj, zero_mul]
  · intro h
    exact False.elim (h (mem_univ _))

/-- Necessity of `hp' : p < 1` in `thinning_le_bernoulli`: on `Fin 2` with `t = 1 / 2`, `p = 2`,
`q = 1`, `μ = 1_{univ}`, and `U = {s | s.Nonempty}`, the thinned probability `3 / 4` exceeds the
polynomial evaluation `1 - (1 - 2)² = 0`. -/
theorem thinning_le_bernoulli_drop_p_lt_one :
    ∃ (t p q : ℝ) (μ : Finset (Fin 2) → ℝ) (U : Set (Finset (Fin 2))),
      0 ≤ t ∧ t < 1 ∧ 0 < p ∧ ¬ (p < 1) ∧ 0 ≤ q ∧
      t * q * (1 - p) ≤ p * (1 - t) ∧ (∀ j, 0 ≤ μ j) ∧ IsSpread q μ ∧ IsUpperSet U ∧
      ¬ ((∑ j : Finset (Fin 2), μ j * BitString.bernoulliAverage t
          (fun x => U.indicator (1 : Finset (Fin 2) → ℝ) (retain j x))) ≤
        BitString.bernoulliAverage p (fun w =>
          U.indicator (1 : Finset (Fin 2) → ℝ) (univ.filter fun i => w i))) := by
  let μ : Finset (Fin 2) → ℝ := fun j => if j = univ then 1 else 0
  let U : Set (Finset (Fin 2)) := {s | s.Nonempty}
  have havg : ∀ r : ℝ,
      BitString.bernoulliAverage r (fun w : Fin 2 → Bool =>
        U.indicator (1 : Finset (Fin 2) → ℝ) (univ.filter fun i => w i)) = 1 - (1 - r) ^ 2 :=
    fun r => by
      have hcomp : ∀ w : Fin 2 → Bool,
          U.indicator (1 : Finset (Fin 2) → ℝ) (univ.filter fun i => w i) =
            1 - if w = fun _ => false then 1 else 0 := fun w => by
        by_cases hw : w = fun _ => false
        · subst hw
          have hemp : (univ.filter fun _ : Fin 2 => false = true) ∉ U := by
            change ¬ (univ.filter fun _ : Fin 2 => false = true).Nonempty
            decide
          simp only [Set.indicator_of_notMem hemp, ↓reduceIte, sub_self]
        · have hne : (univ.filter fun i : Fin 2 => w i = true) ∈ U := by
            obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
            exact ⟨i, mem_filter.mpr ⟨mem_univ i, Bool.eq_true_of_not_eq_false hi⟩⟩
          simp only [Set.indicator_of_mem hne, Pi.one_apply, ite_eq_right hw, sub_zero]
      simp_rw [hcomp]
      rw [BitString.bernoulliAverage_sub, BitString.bernoulliAverage_const,
        BitString.bernoulliAverage, sum_eq_single (fun _ : Fin 2 => false)]
      · simp only [BitString.bernoulliWeight, Bool.false_eq_true, ↓reduceIte, prod_const, card_univ,
          Fintype.card_fin, mul_one]
      · intro w _ hw
        simp only [ite_eq_right hw, mul_zero]
      · intro h
        exact False.elim (h (mem_univ _))
  refine ⟨1 / 2, 2, 1, μ, U, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun j => by dsimp only [μ]; split_ifs <;> norm_num,
    isSpread_one_indicator_univ, fun _ _ hAB hA => hA.mono hAB, ?_⟩
  rw [sum_eq_single (univ : Finset (Fin 2))]
  · simp only [μ, ↓reduceIte, one_mul, retain, havg]
    norm_num
  · intro j _ hj
    simp only [μ, ite_eq_right hj, zero_mul]
  · intro h
    exact False.elim (h (mem_univ _))

/-- Necessity of `hU : IsUpperSet U` in `thinning_le_bernoulli`: on `Unit` with `t = p = 1 / 2`,
`q = 1`, `μ = 1_{∅}`, and the non-upper event `U = {∅}`, thinning yields `1 > 1 / 2`. -/
theorem thinning_le_bernoulli_drop_isUpperSet :
    ∃ (t p q : ℝ) (μ : Finset Unit → ℝ) (U : Set (Finset Unit)),
      0 ≤ t ∧ t < 1 ∧ 0 < p ∧ p < 1 ∧ 0 ≤ q ∧
      t * q * (1 - p) ≤ p * (1 - t) ∧ (∀ j, 0 ≤ μ j) ∧ IsSpread q μ ∧ ¬ IsUpperSet U ∧
      ¬ ((∑ j : Finset Unit, μ j * BitString.bernoulliAverage t
          (fun x => U.indicator (1 : Finset Unit → ℝ) (retain j x))) ≤
        BitString.bernoulliAverage p (fun w =>
          U.indicator (1 : Finset Unit → ℝ) (univ.filter fun i => w i))) := by
  let μ : Finset Unit → ℝ := fun j => if j = ∅ then 1 else 0
  let U : Set (Finset Unit) := {∅}
  have hsp : IsSpread (1 : ℝ) μ := fun I => by
    rw [one_pow, sum_eq_single (∅ : Finset Unit)]
    · by_cases hI : I ⊆ ∅ <;> simp [μ, hI]
    · intro J _ hJ
      simp only [μ, ite_eq_right hJ, ite_self]
    · intro h
      exact False.elim (h (mem_univ _))
  have hnotU : ¬ IsUpperSet U := fun hU => by
    have hmem : (univ : Finset Unit) ∈ U := hU (empty_subset univ) (Set.mem_singleton ∅)
    exact absurd (Set.mem_singleton_iff.mp hmem) (by decide)
  refine ⟨1 / 2, 1 / 2, 1, μ, U, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun j => by dsimp only [μ]; split_ifs <;> norm_num, hsp, hnotU, ?_⟩
  have hlhs : (∑ j : Finset Unit, μ j * BitString.bernoulliAverage (1 / 2)
      (fun x => U.indicator (1 : Finset Unit → ℝ) (retain j x))) = 1 := by
    rw [sum_eq_single (∅ : Finset Unit)]
    · simp only [μ, ↓reduceIte, one_mul, retain, filter_empty, U,
        Set.indicator_of_mem (Set.mem_singleton ∅), Pi.one_apply, BitString.bernoulliAverage_const]
    · intro j _ hj
      simp only [μ, ite_eq_right hj, zero_mul]
    · intro h
      exact False.elim (h (mem_univ _))
  have hrhs : BitString.bernoulliAverage (1 / 2) (fun w : Unit → Bool =>
      U.indicator (1 : Finset Unit → ℝ) (univ.filter fun i => w i)) = 1 / 2 := by
    rw [BitString.bernoulliAverage, sum_eq_single (fun _ : Unit => false)]
    · simp only [BitString.bernoulliWeight, Bool.false_eq_true, ↓reduceIte, prod_const, card_univ,
        Fintype.card_unit, pow_one, filter_false, U, Set.indicator_of_mem (Set.mem_singleton ∅),
        Pi.one_apply, mul_one]
      norm_num
    · intro w _ hw
      have hne : (univ.filter fun i : Unit => w i = true) ≠ ∅ := by
        obtain ⟨u, hu⟩ := Function.ne_iff.mp hw
        exact ne_empty_iff_nonempty.mpr
          ⟨u, mem_filter.mpr ⟨mem_univ u, Bool.eq_true_of_not_eq_false hu⟩⟩
      simp only [U, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
    · intro h
      exact False.elim (h (mem_univ _))
  rw [hlhs, hrhs]
  norm_num

/-- Necessity of `hcond : t * q * (1 - p) ≤ p * (1 - t)` in `thinning_le_bernoulli`: on `Unit`
with `t = 1 / 2`, `p = 1 / 4`, `q = 1`, `μ = 1_{univ}`, and `U = {univ}`, `1 / 2 > 1 / 4`. -/
theorem thinning_le_bernoulli_drop_cond :
    ∃ (t p q : ℝ) (μ : Finset Unit → ℝ) (U : Set (Finset Unit)),
      0 ≤ t ∧ t < 1 ∧ 0 < p ∧ p < 1 ∧ 0 ≤ q ∧
      ¬ (t * q * (1 - p) ≤ p * (1 - t)) ∧ (∀ j, 0 ≤ μ j) ∧ IsSpread q μ ∧ IsUpperSet U ∧
      ¬ ((∑ j : Finset Unit, μ j * BitString.bernoulliAverage t
          (fun x => U.indicator (1 : Finset Unit → ℝ) (retain j x))) ≤
        BitString.bernoulliAverage p (fun w =>
          U.indicator (1 : Finset Unit → ℝ) (univ.filter fun i => w i))) := by
  let μ : Finset Unit → ℝ := fun j => if j = univ then 1 else 0
  let U : Set (Finset Unit) := {univ}
  refine ⟨1 / 2, 1 / 4, 1, μ, U, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun j => by dsimp only [μ]; split_ifs <;> norm_num,
    isSpread_one_indicator_univ, upperSet_singleton_univ, ?_⟩
  rw [sum_eq_single (univ : Finset Unit)]
  · simp only [μ, ↓reduceIte, one_mul, retain, U, bernoulliAverage_indicator_univ,
      Fintype.card_unit, pow_one]
    norm_num
  · intro j _ hj
    simp only [μ, ite_eq_right hj, zero_mul]
  · intro h
    exact False.elim (h (mem_univ _))

/-- Necessity of `hμ : ∀ j, 0 ≤ μ j` in `thinning_le_bernoulli`: on `Unit` with `t = 1 / 4`,
`p = 1 / 2`, `q = 3`, and signed weights `μ univ = 3`, `μ ∅ = -3`, `IsSpread 3 μ` holds
(`3 + (-3) = 0 ≤ 1` and `3 ≤ 3`), yet `3 * (1 / 4) = 3 / 4 > 1 / 2`. -/
theorem thinning_le_bernoulli_drop_mu_nonneg :
    ∃ (t p q : ℝ) (μ : Finset Unit → ℝ) (U : Set (Finset Unit)),
      0 ≤ t ∧ t < 1 ∧ 0 < p ∧ p < 1 ∧ 0 ≤ q ∧
      t * q * (1 - p) ≤ p * (1 - t) ∧ ¬ (∀ j, 0 ≤ μ j) ∧ IsSpread q μ ∧ IsUpperSet U ∧
      ¬ ((∑ j : Finset Unit, μ j * BitString.bernoulliAverage t
          (fun x => U.indicator (1 : Finset Unit → ℝ) (retain j x))) ≤
        BitString.bernoulliAverage p (fun w =>
          U.indicator (1 : Finset Unit → ℝ) (univ.filter fun i => w i))) := by
  let μ : Finset Unit → ℝ := fun j => if j = univ then 3 else -3
  let U : Set (Finset Unit) := {univ}
  have hfin : (univ : Finset (Finset Unit)) = {∅, univ} := by decide
  have hsp : IsSpread (3 : ℝ) μ := fun I => by
    rw [hfin, sum_pair (by decide : (∅ : Finset Unit) ≠ univ)]
    by_cases hI : I = ∅
    · subst hI
      simp only [empty_subset, ↓reduceIte, μ, show (∅ : Finset Unit) ≠ univ by decide, card_empty,
        pow_zero]
      norm_num
    · have hIu : I = univ := eq_univ_of_forall fun u => by
        obtain ⟨v, hv⟩ := ne_empty_iff_nonempty.mp hI
        exact Subsingleton.elim u v ▸ hv
      subst hIu
      simp only [subset_refl, ↓reduceIte, show ¬ ((univ : Finset Unit) ⊆ ∅) by decide, μ, card_univ,
        Fintype.card_unit, pow_one]
      norm_num
  refine ⟨1 / 4, 1 / 2, 3, μ, U, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun hnn => by
      have h0 := hnn ∅
      dsimp only [μ] at h0
      rw [ite_eq_right (by decide : (∅ : Finset Unit) ≠ univ)] at h0
      norm_num at h0, hsp, upperSet_singleton_univ, ?_⟩
  rw [hfin, sum_pair (by decide : (∅ : Finset Unit) ≠ univ)]
  have hret0 : BitString.bernoulliAverage (1 / 4)
      (fun x : Unit → Bool => U.indicator (1 : Finset Unit → ℝ) (retain ∅ x)) = 0 := by
    simp only [retain, filter_empty, U,
      Set.indicator_of_notMem (show (∅ : Finset Unit) ∉ ({univ} : Set (Finset Unit)) by decide),
      BitString.bernoulliAverage, mul_zero, sum_const_zero]
  rw [hret0, mul_zero, zero_add]
  simp only [μ, ↓reduceIte, retain, U, bernoulliAverage_indicator_univ, Fintype.card_unit, pow_one]
  norm_num

end Thinning

/-! ### 4. Measure-Theoretic One-Step Bennett MGF and Tail Bounds -/

section BennettStep

open MeasureTheory ProbabilityTheory InformationTheory Set Cslib.Probability
open scoped ENNReal NNReal BigOperators

private noncomputable def telescopingPMF : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))), by
    have hsum : HasSum (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
      have hpart : ∀ N : ℕ,
          (∑ n ∈ Finset.range N, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
            1 - 1 / ((N : ℝ) + 1) := fun N => by
        induction N with
        | zero => norm_num
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          field_simp
          ring
      simp_rw [hpart]
      have htend := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [sub_zero] using tendsto_const_nhds.sub htend
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]⟩

private lemma telescopingPMF_not_integrable_exp {t : ℝ} (ht_pos : 0 < t) :
    ¬ Integrable (fun n : ℕ => Real.exp (t * ((n : ℝ) + 1))) telescopingPMF.toMeasure := by
  intro hint
  have hterm : ∀ n : ℕ, t ^ 2 / 4 ≤
      (telescopingPMF n).toReal * Real.exp (t * ((n : ℝ) + 1)) := fun n => by
    rw [show (telescopingPMF n).toReal = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) from
      ENNReal.toReal_ofReal (by positivity)]
    have hexp : (t * ((n : ℝ) + 1)) ^ 2 / 2 ≤ Real.exp (t * ((n : ℝ) + 1)) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ t * ((n : ℝ) + 1) by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      linarith [show 0 ≤ t * ((n : ℝ) + 1) by positivity]
    have hmul : t ^ 2 / 4 ≤
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ((t * ((n : ℝ) + 1)) ^ 2 / 2) := by
      have hfrac : (1 : ℝ) / 2 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have heq : (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ((t * ((n : ℝ) + 1)) ^ 2 / 2) =
          (t ^ 2 / 2) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by field_simp
      rw [heq]
      nlinarith [sq_pos_of_pos ht_pos]
    exact hmul.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hbound : ∀ N : ℕ, (N : ℝ) * (t ^ 2 / 4) ≤
      ∫ n : ℕ, Real.exp (t * ((n : ℝ) + 1)) ∂telescopingPMF.toMeasure := fun N => by
    have hset : (Finset.range N : Set ℕ) = ⋃ n ∈ Finset.range N, ({n} : Set ℕ) := by
      ext k; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_coe, exists_prop,
        exists_eq_right']
    calc (N : ℝ) * (t ^ 2 / 4)
        = ∑ _n ∈ Finset.range N, (t ^ 2 / 4) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range N,
            ∫ k in ({n} : Set ℕ), Real.exp (t * ((k : ℝ) + 1)) ∂telescopingPMF.toMeasure :=
          Finset.sum_le_sum fun n _ => by
            rw [MeasureTheory.integral_singleton, Measure.real,
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul]
            exact hterm n
      _ = ∫ k in (Finset.range N : Set ℕ),
            Real.exp (t * ((k : ℝ) + 1)) ∂telescopingPMF.toMeasure := by
          rw [hset, integral_biUnion_finset (Finset.range N) (fun _ _ => measurableSet_singleton _)
            (fun _ _ _ _ h => Set.disjoint_singleton.mpr h) (fun _ _ => hint.integrableOn)]
      _ ≤ ∫ n : ℕ, Real.exp (t * ((n : ℝ) + 1)) ∂telescopingPMF.toMeasure :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((∫ n : ℕ, Real.exp (t * ((n : ℝ) + 1)) ∂telescopingPMF.toMeasure) / (t ^ 2 / 4))
  linarith [(div_lt_iff₀ (show 0 < t ^ 2 / 4 by positivity)).mp hN, hbound N]

private lemma not_one_le_exp_bennett_unit :
    ¬ ((1 : ℝ) ≤ Real.exp (-(1 / 1 ^ 2) * klFun (1 + 1 * 1 / 1))) := by
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
    linarith
  have hkl : 0 < klFun (2 : ℝ) := by
    rw [klFun_apply]
    linarith
  rw [show -(1 / (1 : ℝ) ^ 2) * klFun (1 + 1 * 1 / 1) = -klFun 2 by norm_num, not_le]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hkl)

private lemma integral_coin_toMeasure (q : Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    ∫ ω, f ω ∂(PMF.coin q).toMeasure = (q : ℝ) * f true + (1 - (q : ℝ)) * f false := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp only [PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]

private lemma klFun_half_pos : 0 < klFun (1 / 2 : ℝ) := by
  rw [klFun_apply]
  have hlog : Real.log (1 / 2 : ℝ) > -1 := by
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    linarith
  linarith

/-- Necessity of `hB : ∀ᵐ ω ∂μ, X ω ≤ B` in `measure_ge_le_bennett_of_mgf_le`: for `X n = n + 1`
under the telescoping `PMF ℕ`, `exp (t * X)` is non-integrable for every `t > 0` so the Bochner
integral `mgf X μ t` vanishes (satisfying `hmgf`), while `μ.real {1 ≤ X} = 1 > exp (-klFun 2)`. -/
theorem bennett_tail_drop_upper_bound :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (X : ℕ → ℝ) (b v ε : ℝ),
      AEMeasurable X μ ∧ (¬ ∃ B : ℝ, ∀ᵐ n ∂μ, X n ≤ B) ∧
      0 < b ∧ 0 < v ∧ 0 ≤ ε ∧
      (∀ t : ℝ, 0 ≤ t → mgf X μ t ≤ Real.exp ((v / b ^ 2) * (Real.exp (t * b) - 1 - t * b))) ∧
      ¬ (μ.real {n | ε ≤ X n} ≤ Real.exp (-(v / b ^ 2) * klFun (1 + b * ε / v))) := by
  let μ : Measure ℕ := telescopingPMF.toMeasure
  let X : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hpos : ∀ n : ℕ, 0 < telescopingPMF n := fun n => ENNReal.ofReal_pos.mpr (by positivity)
  have hnoB : ¬ ∃ B : ℝ, ∀ᵐ n ∂μ, X n ≤ B := by
    rintro ⟨B, hB⟩
    let n₀ : ℕ := Nat.floor (max B 0) + 1
    have hgt : B < X n₀ := by
      have h1 : max B 0 < (Nat.floor (max B 0) : ℝ) + 1 := Nat.lt_floor_add_one (max B 0)
      have h2 : B ≤ max B 0 := le_max_left B 0
      dsimp only [X, n₀]
      push_cast
      linarith
    have hmem : μ {n₀} ≤ μ {n | ¬ X n ≤ B} :=
      measure_mono (Set.singleton_subset_iff.mpr (not_le.mpr hgt))
    have hzero : μ {n₀} = 0 := le_antisymm (hmem.trans_eq (ae_iff.mp hB)) bot_le
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hzero
    exact (hpos n₀).ne' hzero
  have hmgf : ∀ t : ℝ, 0 ≤ t →
      mgf X μ t ≤ Real.exp ((1 / 1 ^ 2) * (Real.exp (t * 1) - 1 - t * 1)) := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [mgf_zero, mul_zero, zero_mul, Real.exp_zero, sub_self, le_rfl]
    · rw [mgf, integral_undef (telescopingPMF_not_integrable_exp ht_pos)]
      exact (Real.exp_pos _).le
  refine ⟨μ, inferInstance, X, 1, 1, 1, (measurable_of_countable X).aemeasurable, hnoB,
    by norm_num, by norm_num, by norm_num, hmgf, ?_⟩
  have huniv : {n : ℕ | (1 : ℝ) ≤ X n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, X]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [huniv, probReal_univ]
  exact not_one_le_exp_bennett_unit

/-- Necessity of `hX : AEMeasurable X μ` in `measure_ge_le_bennett_of_mgf_le`: on `Bool` with the
indiscrete σ-algebra `⊥`, `μ = Measure.dirac true`, and `X b = if b then 1 else 0`, `exp (t * X)`
is not `AEMeasurable` for any `t > 0` (`mgf = 0`), while `μ.real {true} = 1 > exp (-klFun 2)`. -/
theorem bennett_tail_drop_aemeasurable :
    ∃ (m : MeasurableSpace Bool) (μ : @Measure Bool m) (_ : @IsProbabilityMeasure Bool m μ)
      (X : Bool → ℝ) (B b v ε : ℝ),
      ¬ @AEMeasurable Bool ℝ _ m X μ ∧ (∀ᵐ ω ∂μ, X ω ≤ B) ∧
      0 < b ∧ 0 < v ∧ 0 ≤ ε ∧
      (∀ t : ℝ, 0 ≤ t → @mgf Bool m X μ t ≤
        Real.exp ((v / b ^ 2) * (Real.exp (t * b) - 1 - t * b))) ∧
      ¬ (μ.real {ω | ε ≤ X ω} ≤ Real.exp (-(v / b ^ 2) * klFun (1 + b * ε / v))) := by
  let _ : MeasurableSpace Bool := ⊥
  let μ : Measure Bool := Measure.dirac true
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hnot_aem : ∀ f : Bool → ℝ, f true ≠ f false → ¬ AEMeasurable f μ := fun f hne hae => by
    obtain ⟨g, hg_meas, hg_ae⟩ := hae
    have hg_const : g true = g false := by
      have hm : MeasurableSet (g ⁻¹' {g true}) := hg_meas (measurableSet_singleton _)
      rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hemp | huniv
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hemp true rfl)
      · exact (Set.eq_univ_iff_forall.mp huniv false).symm
    have hne_set : {b : Bool | f b ≠ g b}.Nonempty := by
      by_cases h : f true = g true
      · exact ⟨false, fun h' => hne (h.trans (hg_const.trans h'.symm))⟩
      · exact ⟨true, h⟩
    obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp hg_ae)
    rcases MeasurableSpace.measurableSet_bot_iff.mp ht_meas with rfl | rfl
    · obtain ⟨b, hb⟩ := hne_set
      exact hst hb
    · rw [measure_univ] at ht0
      exact one_ne_zero ht0
  refine ⟨⊥, μ, inferInstance, X, 1, 1, 1, 1,
    hnot_aem X (by norm_num [X]), Filter.Eventually.of_forall fun b => by cases b <;> norm_num [X],
    by norm_num, by norm_num, by norm_num, fun t ht => ?_, ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [mgf_zero, mul_zero, zero_mul, Real.exp_zero, sub_self, le_rfl]
    · have hnotint : ¬ Integrable (fun b : Bool => Real.exp (t * X b)) μ := fun hint =>
        hnot_aem (fun b => Real.exp (t * X b))
          (by simp only [X, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, Real.exp_zero]
              exact (Real.one_lt_exp_iff.mpr ht_pos).ne') hint.aemeasurable
      rw [mgf, integral_undef hnotint]
      exact (Real.exp_pos _).le
  · have hset : {b : Bool | (1 : ℝ) ≤ X b} = {true} := by
      ext b; cases b <;> simp [X]
    rw [hset, Measure.real, Measure.dirac_apply_of_mem (Set.mem_singleton true), ENNReal.toReal_one]
    exact not_one_le_exp_bennett_unit

/-- Necessity of `hε : 0 ≤ ε` in `measure_ge_le_bennett_of_mgf_le`: for `X = 0` under `dirac ()`,
`b = 1`, `v = 2`, and `ε = -1`, `1 + b * ε / v = 1 / 2 > 0` and
`μ.real {-1 ≤ 0} = 1 > exp (-2 * klFun (1 / 2))`. -/
theorem bennett_tail_drop_eps_nonneg :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (X : Unit → ℝ) (B b v ε : ℝ),
      AEMeasurable X μ ∧ (∀ᵐ ω ∂μ, X ω ≤ B) ∧ 0 < b ∧ 0 < v ∧ ¬ (0 ≤ ε) ∧
      (∀ t : ℝ, 0 ≤ t → mgf X μ t ≤ Real.exp ((v / b ^ 2) * (Real.exp (t * b) - 1 - t * b))) ∧
      ¬ (μ.real {ω | ε ≤ X ω} ≤ Real.exp (-(v / b ^ 2) * klFun (1 + b * ε / v))) := by
  let μ : Measure Unit := Measure.dirac ()
  refine ⟨μ, inferInstance, fun _ => 0, 0, 1, 2, -1,
    aemeasurable_const, Filter.Eventually.of_forall fun _ => le_rfl,
    by norm_num, by norm_num, by norm_num, fun t _ => ?_, ?_⟩
  · simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Real.one_le_exp_iff]
    nlinarith [Real.add_one_le_exp t]
  · have huniv : {ω : Unit | (-1 : ℝ) ≤ 0} = Set.univ := by ext; norm_num
    rw [huniv, probReal_univ]
    have hlt : Real.exp (-(2 / 1 ^ 2) * klFun (1 + 1 * (-1) / 2)) < 1 := by
      rw [show -(2 / (1 : ℝ) ^ 2) * klFun (1 + 1 * (-1) / 2) = -2 * klFun (1 / 2) by norm_num]
      exact Real.exp_lt_one_iff.mpr (by linarith [klFun_half_pos])
    linarith

/-- Necessity of `hmgf` in `measure_ge_le_bennett_of_mgf_le`: for `X = 1` under `dirac ()`,
`b = v = ε = 1`, all measurability and parameter hypotheses hold, `hmgf` fails at `t = 1`, and
`μ.real {1 ≤ 1} = 1 > exp (-klFun 2)`. -/
theorem bennett_tail_drop_mgf :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (X : Unit → ℝ) (B b v ε : ℝ),
      AEMeasurable X μ ∧ (∀ᵐ ω ∂μ, X ω ≤ B) ∧ 0 < b ∧ 0 < v ∧ 0 ≤ ε ∧
      ¬ (∀ t : ℝ, 0 ≤ t → mgf X μ t ≤ Real.exp ((v / b ^ 2) * (Real.exp (t * b) - 1 - t * b))) ∧
      ¬ (μ.real {ω | ε ≤ X ω} ≤ Real.exp (-(v / b ^ 2) * klFun (1 + b * ε / v))) := by
  let μ : Measure Unit := Measure.dirac ()
  refine ⟨μ, inferInstance, fun _ => 1, 1, 1, 1, 1,
    aemeasurable_const, Filter.Eventually.of_forall fun _ => le_rfl,
    by norm_num, by norm_num, by norm_num, fun hmgf => ?_, ?_⟩
  · have h1 := hmgf 1 zero_le_one
    simp only [mgf, mul_one, one_pow, div_one, integral_const, probReal_univ, smul_eq_mul,
      one_mul, Real.exp_le_exp] at h1
    linarith [Real.exp_one_lt_d9]
  · have huniv : {ω : Unit | (1 : ℝ) ≤ 1} = Set.univ := by ext; norm_num
    rw [huniv, probReal_univ]
    exact not_one_le_exp_bennett_unit

/-- Necessity of `hmean : ∫ X ∂μ ≤ 0` in `mgf_le_exp_bennett_of_le`: for `X = 1` under `dirac ()`,
`b = v = t = 1`, `mgf X μ 1 = exp 1 > exp (exp 1 - 2)`. -/
theorem bennett_mgf_drop_mean_nonpos :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (X : Unit → ℝ) (b v t : ℝ),
      Integrable X μ ∧ Integrable (fun ω => X ω ^ 2) μ ∧ ¬ (∫ ω, X ω ∂μ ≤ 0) ∧
      0 < b ∧ (∀ᵐ ω ∂μ, X ω ≤ b) ∧ ∫ ω, X ω ^ 2 ∂μ ≤ v ∧ 0 ≤ t ∧
      ¬ (mgf X μ t ≤ Real.exp ((v / b ^ 2) * (Real.exp (t * b) - 1 - t * b))) := by
  let μ : Measure Unit := Measure.dirac ()
  refine ⟨μ, inferInstance, fun _ => 1, 1, 1, 1, integrable_const 1, integrable_const _,
    by simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]; norm_num,
    by norm_num, Filter.Eventually.of_forall fun _ => le_rfl,
    by simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one, le_rfl],
    zero_le_one, ?_⟩
  simp only [mgf, mul_one, one_pow, div_one, integral_const, probReal_univ, smul_eq_mul, one_mul,
    Real.exp_le_exp]
  linarith [Real.exp_one_lt_d9]

/-- Necessity of `hupper : ∀ᵐ ω ∂μ, X ω ≤ b` in `mgf_le_exp_bennett_of_le`: on `Bool` with weights
`1 / 21`, `20 / 21` and values `20`, `-1`, `∫ X = 0` and `∫ X² = 20`, yet at `b = 1`, `v = 20`,
`t = 1`, `mgf X μ 1 > exp 20 / 21 > exp (20 * (exp 1 - 2))`. -/
theorem bennett_mgf_drop_upper_bound :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Bool → ℝ) (b v t : ℝ),
      Integrable X μ ∧ Integrable (fun ω => X ω ^ 2) μ ∧ ∫ ω, X ω ∂μ ≤ 0 ∧
      0 < b ∧ ¬ (∀ᵐ ω ∂μ, X ω ≤ b) ∧ ∫ ω, X ω ^ 2 ∂μ ≤ v ∧ 0 ≤ t ∧
      ¬ (mgf X μ t ≤ Real.exp ((v / b ^ 2) * (Real.exp (t * b) - 1 - t * b))) := by
  let q : Set.Icc (0 : ℝ) 1 := ⟨1 / 21, by norm_num, by norm_num⟩
  let p : PMF Bool := PMF.coin q
  let μ : Measure Bool := p.toMeasure
  let X : Bool → ℝ := fun b => if b then 20 else -1
  refine ⟨μ, inferInstance, X, 1, 20, 1, Integrable.of_finite, Integrable.of_finite,
    by rw [integral_coin_toMeasure]; norm_num [q, X], by norm_num, fun hle => ?_,
    by rw [integral_coin_toMeasure]; norm_num [q, X], zero_le_one, ?_⟩
  · have hmem : μ {true} ≤ μ {b | ¬ X b ≤ 1} :=
      measure_mono (Set.singleton_subset_iff.mpr (by norm_num [X]))
    have hzero : μ {true} = 0 := le_antisymm (hmem.trans_eq (ae_iff.mp hle)) bot_le
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hzero
    have hpos : (0 : ℝ) < (p true).toReal := by
      simp only [p, q, PMF.coin_apply_toReal, ↓reduceIte]
      norm_num
    rw [hzero, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [mgf, integral_coin_toMeasure]
    simp only [q, X, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one, one_pow, div_one]
    have h21 : (21 : ℝ) < Real.exp 5 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (21 : ℝ) < 2 ^ 5 := by norm_num
        _ < (Real.exp 1) ^ 5 := by gcongr
        _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
    have h15 : Real.exp (20 * (Real.exp 1 - 1 - 1)) < Real.exp 15 :=
      Real.exp_lt_exp.mpr (by linarith [Real.exp_one_lt_d9])
    have hlb : Real.exp 15 < (1 / 21 : ℝ) * Real.exp 20 := by
      rw [show (20 : ℝ) = 15 + 5 by norm_num, Real.exp_add]
      have hpos15 : 0 < Real.exp 15 := Real.exp_pos 15
      nlinarith
    linarith [mul_pos (show (0 : ℝ) < 1 - 1 / 21 by norm_num) (Real.exp_pos (-1))]

/-- Necessity of `hvar : ∫ X² ∂μ ≤ v` in `mgf_le_exp_bennett_of_le`: for a Rademacher `±1`
variable with `b = 1`, `v = 0`, `t = 1`, `mgf X μ 1 = (exp 1 + exp (-1)) / 2 > 1 = exp 0`. -/
theorem bennett_mgf_drop_var_bound :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Bool → ℝ) (b v t : ℝ),
      Integrable X μ ∧ Integrable (fun ω => X ω ^ 2) μ ∧ ∫ ω, X ω ∂μ ≤ 0 ∧
      0 < b ∧ (∀ᵐ ω ∂μ, X ω ≤ b) ∧ ¬ (∫ ω, X ω ^ 2 ∂μ ≤ v) ∧ 0 ≤ t ∧
      ¬ (mgf X μ t ≤ Real.exp ((v / b ^ 2) * (Real.exp (t * b) - 1 - t * b))) := by
  let q : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure Bool := (PMF.coin q).toMeasure
  let X : Bool → ℝ := fun b => if b then 1 else -1
  refine ⟨μ, inferInstance, X, 1, 0, 1, Integrable.of_finite, Integrable.of_finite,
    by rw [integral_coin_toMeasure]; norm_num [q, X], by norm_num,
    Filter.Eventually.of_forall fun b => by cases b <;> norm_num [X],
    by rw [integral_coin_toMeasure]; norm_num [q, X], zero_le_one, ?_⟩
  rw [mgf, integral_coin_toMeasure]
  simp only [q, X, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one, zero_div, zero_mul,
    Real.exp_zero]
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  linarith [Real.exp_pos (-1)]

/-- Necessity of `ht : 0 ≤ t` in `mgf_le_exp_bennett_of_le`: for `X = -2` under `dirac ()`,
`b = 1`, `v = 4`, and `t = -1`, `mgf X μ (-1) = exp 2 > exp (4 * exp (-1))`. -/
theorem bennett_mgf_drop_t_nonneg :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (X : Unit → ℝ) (b v t : ℝ),
      Integrable X μ ∧ Integrable (fun ω => X ω ^ 2) μ ∧ ∫ ω, X ω ∂μ ≤ 0 ∧
      0 < b ∧ (∀ᵐ ω ∂μ, X ω ≤ b) ∧ ∫ ω, X ω ^ 2 ∂μ ≤ v ∧ ¬ (0 ≤ t) ∧
      ¬ (mgf X μ t ≤ Real.exp ((v / b ^ 2) * (Real.exp (t * b) - 1 - t * b))) := by
  let μ : Measure Unit := Measure.dirac ()
  refine ⟨μ, inferInstance, fun _ => -2, 1, 4, -1, integrable_const _, integrable_const _,
    by simp only [integral_const, probReal_univ, smul_eq_mul]; norm_num,
    by norm_num, Filter.Eventually.of_forall fun _ => by norm_num,
    by simp only [integral_const, probReal_univ, smul_eq_mul]; norm_num,
    by norm_num, ?_⟩
  simp only [mgf, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one, one_pow, div_one,
    Real.exp_le_exp]
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  linarith

end BennettStep

end CslibFrontierTests.HypothesisTightness
