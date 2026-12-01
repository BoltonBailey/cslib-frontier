/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.ProphetIID
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.OptimalStopping.ProphetSample
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.TailQuantile
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# The prophet secretary inequality

In the **prophet secretary** problem ([EsfandiariHajiaghayiLiaghatMonemizadeh2017]), `n`
independent (not necessarily identically distributed) nonnegative values `X₀, …, Xₙ₋₁` with laws
`μ : Fin n → PMF ℝ≥0` arrive in a uniformly random order `σ : Equiv.Perm (Fin n)`. Unlike the
adversarial-order prophet inequality, whose tight competitive ratio is `1/2`, random arrival order
breaks the `1/2` barrier and permits a `1 - 1/e` approximation (`1/2 < 1 - Real.exp (-1)`).

Following the single-threshold randomized tie-breaking approach of
[EhsaniHajiaghayiKesselheimSingla2018], a single threshold `τ : ℝ≥0` and independent tie-breaking
coin `coin : PMF Bool` (reusing `Prophet.withCoin`, `Prophet.tieRule`, and
`Prophet.tieExpectedReward`) suffice to achieve `1 - 1/e` for arbitrary discrete nonnegative laws
`μ` (with atoms, countable support, and no integrability hypothesis):

1. Let `rᵢ = P(¬ acceptᵢ)` be the rejection probability of item `i` under `(τ, coin)`. Choose
   `(τ, coin)` so that the overall rejection probability satisfies `∏ᵢ rᵢ = e⁻¹`
   (`exists_prod_rejectProb_eq_exp_neg_one`), by taking an upper `(1 - e⁻¹)`-quantile of `maxᵢ Xᵢ`
   and solving for the tie-breaking bias via the intermediate value theorem.
2. For each permutation `σ`, the threshold part of `tieExpectedReward` equals `τ (1 - ∏ᵢ rᵢ)`
   `= τ (1 - e⁻¹)`, independent of `σ`.
3. Averaging over `σ ~ uniformOfFintype (Equiv.Perm (Fin n))`, the probability that no item
   arriving before `i` is accepted equals the Beta-integral polynomial
   `∫₀¹ ∏_{j ≠ i} (1 - t (1 - rⱼ)) dt`. By weighted AM–GM, `1 - t (1 - rⱼ) ≥ rⱼ^t`, so the
   integrand is pointwise at least `(∏ⱼ rⱼ)^t = e⁻ᵗ`, whose integral over `[0, 1]` is `1 - e⁻¹`.
4. Combining both parts with `Prophet.expectedMax_le_add_sum` gives
   `ENNReal.ofReal (1 - Real.exp (-1)) * expectedMax (List.ofFn μ) ≤`
   `secretaryTieExpectedReward τ coin μ` (`exists_prophetSecretary_bound`).

Because the independent tie-breaking coins are sampled by arrival position independently of the
realized arrival permutation `σ`, expressing `secretaryTieExpectedReward τ coin μ` as the finite
average over deterministic coin assignments `b : Fin n → Bool` and picking a maximizing `b`
produces a single `σ`-independent deterministic online stopping rule `stop : List ℝ≥0 → Bool`
achieving at least `(1 - 1/e) · E[max]` (`exists_prophetSecretary_deterministic_bound`).

## Main definitions

* `Cslib.Probability.OptimalStopping.ProphetSecretary.secretaryTieExpectedReward`: expected reward
  of `Prophet.tieRule τ` with tie-breaking coin `coin` under a uniformly random arrival order `σ`.
* `Cslib.Probability.OptimalStopping.ProphetSecretary.secretaryExpectedReward`: expected reward of
  a deterministic online stopping rule `stop` (independent of `σ`) under a uniformly random arrival
  order `σ`.

## Main results

* `Cslib.Probability.OptimalStopping.ProphetSecretary.prophetSecretary_bound_of_prod_reject`:
  any single threshold `(τ, coin)` whose overall rejection probability equals `e⁻¹` achieves at
  least `(1 - 1/e) · E[max]` under uniform random arrival order.
* `Cslib.Probability.OptimalStopping.ProphetSecretary.exists_prophetSecretary_bound`:
  **the `1 - 1/e` prophet secretary inequality** with a single randomized threshold for all
  independent nonnegative laws `μ : Fin n → PMF ℝ≥0`.
* `Cslib.Probability.OptimalStopping.ProphetSecretary.exists_prophetSecretary_deterministic_bound`:
  existence of a single `σ`-independent deterministic online stopping rule achieving `(1 - 1/e)`.

## References

* [H. Esfandiari, M. Hajiaghayi, V. Liaghat, M. Monemizadeh, *Prophet
  Secretary*][EsfandiariHajiaghayiLiaghatMonemizadeh2017]
* [S. Ehsani, M. Hajiaghayi, T. Kesselheim, S. Singla, *Prophet Secretary for Combinatorial
  Auctions and Matroids*][EhsaniHajiaghayiKesselheimSingla2018]
-/

public section

namespace Cslib.Probability.OptimalStopping.ProphetSecretary

open Cslib.Probability.PMF
open Cslib.Probability.OptimalStopping
open Cslib.Probability.OptimalStopping.Prophet
open scoped ENNReal NNReal

/-- Expected reward of the single-threshold rule `(τ, coin)` when items with laws `μ` arrive in a
uniformly random order `σ : Equiv.Perm (Fin n)`. -/
noncomputable def secretaryTieExpectedReward {n : ℕ} (τ : ℝ≥0) (coin : PMF Bool)
    (μ : Fin n → PMF ℝ≥0) : ℝ≥0∞ :=
  ∑ σ : Equiv.Perm (Fin n),
    uniformOfFintype (Equiv.Perm (Fin n)) σ * tieExpectedReward τ coin (List.ofFn (μ ∘ σ))

/-- Expected reward of a deterministic online stopping rule `stop` (independent of the realized
arrival permutation `σ`) when items with laws `μ` arrive in a uniformly random order
`σ : Equiv.Perm (Fin n)`. -/
noncomputable def secretaryExpectedReward {n : ℕ} (stop : List ℝ≥0 → Bool)
    (μ : Fin n → PMF ℝ≥0) : ℝ≥0∞ :=
  ∑ σ : Equiv.Perm (Fin n),
    uniformOfFintype (Equiv.Perm (Fin n)) σ * expectedReward stop (List.ofFn (μ ∘ σ))

/-! ### Beta integral and permutation-averaged survival probability -/

private theorem continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_cont {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hc1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hc2 : Continuous (fun t => ∑ j ∈ s, f j t) :=
      continuous_finset_sum' s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem prod_rpow_eq_finset_prod {ι : Type*} (U : Finset ι) (r : ι → ℝ)
    (hr : ∀ j ∈ U, 0 ≤ r j) (t : ℝ) :
    (∏ j ∈ U, r j) ^ t = ∏ j ∈ U, (r j) ^ t := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hr a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun j hj => hr j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hr j (Finset.mem_insert_of_mem hj)]

private theorem hasDerivAt_one_sub_pow (l : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ (l + 1)) (((l + 1 : ℕ) : ℝ) * (1 - t) ^ l * (-1)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  exact (h1.pow (l + 1)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

/-- Exact value of the Beta integral `∫₀¹ t^k (1 - t)^l dt = k! l! / (k + l + 1)!`. -/
private theorem integral_pow_mul_one_sub_pow : ∀ (k l : ℕ),
    ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ l =
      ((Nat.factorial k * Nat.factorial l : ℕ) : ℝ) / ((Nat.factorial (k + l + 1) : ℕ) : ℝ)
  | 0, l => by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -((1 - x) ^ (l + 1) / ((l + 1 : ℕ) : ℝ)))
          (t ^ 0 * (1 - t) ^ l) t := by
      intro t _
      have h3 := ((hasDerivAt_one_sub_pow l t).div_const ((l + 1 : ℕ) : ℝ)).neg
      convert h3 using 1
      have hne : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero l), zero_div, neg_zero, sub_zero, one_pow,
      sub_neg_eq_add, zero_add, Nat.factorial_zero, one_mul, Nat.factorial_succ]
    push_cast
    have hfl : (Nat.factorial l : ℝ) ≠ 0 := by positivity
    field_simp [hfl]
  | k + 1, l => by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ (k + 1) * (1 - x) ^ (l + 1))
          (((k + 1 : ℕ) : ℝ) * (t ^ k * (1 - t) ^ (l + 1)) -
            ((l + 1 : ℕ) : ℝ) * (t ^ (k + 1) * (1 - t) ^ l)) t := by
      intro t _
      have ha : HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
        simpa using hasDerivAt_pow (k + 1) t
      convert ha.mul (hasDerivAt_one_sub_pow l t) using 1
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero l), mul_zero, zero_pow (Nat.succ_ne_zero k),
      zero_mul, sub_zero] at hint
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    have heq : ((l + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (k + 1) * (1 - t) ^ l =
        ((k + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ (l + 1) := by linarith
    rw [integral_pow_mul_one_sub_pow k (l + 1)] at heq
    have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep : ∫ t in (0 : ℝ)..1, t ^ (k + 1) * (1 - t) ^ l =
        ((k + 1 : ℕ) : ℝ) *
          (((Nat.factorial k * Nat.factorial (l + 1) : ℕ) : ℝ) /
            ((Nat.factorial (k + (l + 1) + 1) : ℕ) : ℝ)) / ((l + 1 : ℕ) : ℝ) :=
      eq_div_of_mul_eq hl1 (by rw [mul_comm]; exact heq)
    rw [hstep, show k + (l + 1) + 1 = k + 1 + l + 1 by omega]
    rw [Nat.factorial_succ k, Nat.factorial_succ l]
    push_cast
    field_simp [hl1]

/-- For `r ∈ [0, 1]` and `t ∈ [0, 1]`, `(1 - t) + t * r ≥ r ^ t` (weighted AM–GM). -/
private theorem rpow_le_one_sub_mul_one_sub {r t : ℝ} (hr0 : 0 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    r ^ t ≤ 1 - t * (1 - r) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - t by linarith) ht0
    (show (0 : ℝ) ≤ 1 by norm_num) hr0 (by linarith)
  simp only [Real.one_rpow, one_mul, mul_one] at h
  linarith

private theorem prod_le_prod_nonneg {ι : Type*} (U : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ U, 0 ≤ f j) (hfg : ∀ j ∈ U, f j ≤ g j) :
    ∏ j ∈ U, f j ≤ ∏ j ∈ U, g j := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Lower bound on `∫₀¹ ∏_{j ∈ U} (1 - t (1 - rⱼ)) dt` when `∏_{j ∈ U} rⱼ ≥ e⁻¹`. -/
private theorem one_sub_exp_neg_one_le_integral_prod {ι : Type*} (U : Finset ι) (r : ι → ℝ)
    (hr0 : ∀ j ∈ U, 0 < r j) (hprod : Real.exp (-1) ≤ ∏ j ∈ U, r j) :
    1 - Real.exp (-1) ≤ ∫ t in (0 : ℝ)..1, ∏ j ∈ U, (1 - t * (1 - r j)) := by
  have hint_exp : ∫ t in (0 : ℝ)..1, Real.exp (-t) = 1 - Real.exp (-1) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id' t).neg
      convert (h1.exp).neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp; ring
  rw [← hint_exp]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht => ?_
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1 : Real.exp (-t) ≤ (∏ j ∈ U, r j) ^ t := by
    calc Real.exp (-t) = (Real.exp (-1)) ^ t := by
          rw [← Real.exp_mul]; ring_nf
      _ ≤ (∏ j ∈ U, r j) ^ t := Real.rpow_le_rpow (Real.exp_pos _).le hprod ht0
  have h2 : (∏ j ∈ U, r j) ^ t = ∏ j ∈ U, (r j) ^ t :=
    prod_rpow_eq_finset_prod U r (fun j hj => (hr0 j hj).le) t
  have h3 : ∏ j ∈ U, (r j) ^ t ≤ ∏ j ∈ U, (1 - t * (1 - r j)) :=
    prod_le_prod_nonneg U _ _ (fun j hj => Real.rpow_nonneg (hr0 j hj).le t)
      fun j hj => rpow_le_one_sub_mul_one_sub (hr0 j hj).le ht0 ht1
  exact h1.trans (h2.le.trans h3)

/-- Counting permutations `σ` that place exactly the subset `S ⊆ univ.erase i` before `i`. -/
private theorem card_perm_before_eq {n : ℕ} (i : Fin n) {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      Finset.univ.filter (fun j => σ.symm j < σ.symm i) = S).card =
      Nat.factorial S.card * Nat.factorial (n - 1 - S.card) := by
  classical
  set k := S.card
  set T := (Finset.univ.erase i) \ S
  have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  have hklt : k < n := by
    have hle := Finset.card_le_card hS
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
    have := i.isLt
    omega
  have hTcard : T.card = n - 1 - k := by
    rw [Finset.card_sdiff_of_subset hS, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hcard_pos (σ : Equiv.Perm (Fin n))
      (hσ : Finset.univ.filter (fun j => σ.symm j < σ.symm i) = S) :
      (σ.symm i).val = k := by
    have hbij : (Finset.univ.filter fun j : Fin n => σ.symm j < σ.symm i).card =
        (Finset.univ.filter fun t : Fin n => t < σ.symm i).card := by
      refine Finset.card_bij (fun j _ => σ.symm j)
        (fun j hj => by simpa using hj) (fun _ _ _ _ h => σ.symm.injective h)
        (fun t ht => ⟨σ t, by simpa using ht, by simp⟩)
    rw [hσ] at hbij
    have hfin : (Finset.univ.filter fun t : Fin n => t < σ.symm i).card = (σ.symm i).val := by
      have heq : (Finset.univ.filter fun t : Fin n => t < σ.symm i) =
          (Finset.univ : Finset (Fin (σ.symm i).val)).map
            ⟨fun t => ⟨t.val, t.isLt.trans (σ.symm i).isLt⟩,
              fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun ht => ⟨⟨t.val, ht⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact (hbij.trans hfin).symm
  let F := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    Finset.univ.filter (fun j => σ.symm j < σ.symm i) = S
  let toPair : F → (Fin k ≃ S) × (Fin (n - 1 - k) ≃ T) := fun ⟨σ, hσ⟩ =>
    have hσ' : Finset.univ.filter (fun j => σ.symm j < σ.symm i) = S :=
      (Finset.mem_filter.mp hσ).2
    have hpos : (σ.symm i).val = k := hcard_pos σ hσ'
    let f₁ : Fin k → S := fun t =>
      ⟨σ ⟨t.val, t.isLt.trans hklt⟩, by
        have hm : σ ⟨t.val, t.isLt.trans hklt⟩ ∈
            Finset.univ.filter (fun j => σ.symm j < σ.symm i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact Fin.lt_def.mpr (by simp [hpos, t.isLt])
        exact hσ' ▸ hm⟩
    have hf₁_bij : Function.Bijective f₁ := by
      refine (Fintype.bijective_iff_injective_and_card f₁).mpr ⟨fun a b h => ?_, by simp [k]⟩
      have := σ.injective (congrArg Subtype.val h)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    let f₂ : Fin (n - 1 - k) → T := fun t =>
      have htlt : k + 1 + t.val < n := by have := t.isLt; omega
      ⟨σ ⟨k + 1 + t.val, htlt⟩, by
        have hgt : σ.symm i < ⟨k + 1 + t.val, htlt⟩ :=
          Fin.lt_def.mpr (by simp [hpos]; omega)
        have hne : σ ⟨k + 1 + t.val, htlt⟩ ≠ i := fun h => by
          have heq : (⟨k + 1 + t.val, htlt⟩ : Fin n) = σ.symm i :=
            σ.injective (by simp [h])
          exact hgt.ne' heq
        have hnotS : σ ⟨k + 1 + t.val, htlt⟩ ∉ S := fun hm => by
          have hm' : σ ⟨k + 1 + t.val, htlt⟩ ∈
              Finset.univ.filter (fun j => σ.symm j < σ.symm i) := hσ'.symm ▸ hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hm'
          exact not_lt.mpr hgt.le hm'
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hnotS⟩⟩
    have hf₂_bij : Function.Bijective f₂ := by
      refine (Fintype.bijective_iff_injective_and_card f₂).mpr ⟨fun a b h => ?_, by simp [hTcard]⟩
      have h1 := σ.injective (congrArg Subtype.val h)
      have h2 : k + 1 + a.val = k + 1 + b.val := congrArg Fin.val h1
      exact Fin.ext (by omega)
    (Equiv.ofBijective f₁ hf₁_bij, Equiv.ofBijective f₂ hf₂_bij)
  let ofPair : (Fin k ≃ S) × (Fin (n - 1 - k) ≃ T) → F := fun ⟨e₁, e₂⟩ =>
    let g : Fin n → Fin n := fun t =>
      if h1 : t.val < k then (e₁ ⟨t.val, h1⟩).val
      else if h2 : t.val = k then i
      else (e₂ ⟨t.val - k - 1, by have := t.isLt; omega⟩).val
    have hg_inj : Function.Injective g := by
      intro a b hab
      dsimp only [g] at hab
      by_cases ha1 : a.val < k <;> by_cases hb1 : b.val < k
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        have := e₁.injective (Subtype.ext hab)
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        by_cases hb2 : b.val = k
        · simp only [hb2, ↓reduceDIte] at hab
          exact absurd (hab ▸ (e₁ ⟨a.val, ha1⟩).property) hiS
        · simp only [hb2, ↓reduceDIte] at hab
          exact absurd (hab ▸ (e₁ ⟨a.val, ha1⟩).property)
            (Finset.mem_sdiff.mp (e₂ ⟨b.val - k - 1, by have := b.isLt; omega⟩).property).2
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        by_cases ha2 : a.val = k
        · simp only [ha2, ↓reduceDIte] at hab
          exact absurd (hab.symm ▸ (e₁ ⟨b.val, hb1⟩).property) hiS
        · simp only [ha2, ↓reduceDIte] at hab
          exact absurd (hab.symm ▸ (e₁ ⟨b.val, hb1⟩).property)
            (Finset.mem_sdiff.mp (e₂ ⟨a.val - k - 1, by have := a.isLt; omega⟩).property).2
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        by_cases ha2 : a.val = k <;> by_cases hb2 : b.val = k
        · exact Fin.ext (by omega)
        · simp only [ha2, hb2, ↓reduceDIte] at hab
          exact absurd hab.symm
            (Finset.mem_erase.mp (Finset.mem_sdiff.mp
              (e₂ ⟨b.val - k - 1, by have := b.isLt; omega⟩).property).1).1
        · simp only [ha2, hb2, ↓reduceDIte] at hab
          exact absurd hab
            (Finset.mem_erase.mp (Finset.mem_sdiff.mp
              (e₂ ⟨a.val - k - 1, by have := a.isLt; omega⟩).property).1).1
        · simp only [ha2, hb2, ↓reduceDIte] at hab
          have := e₂.injective (Subtype.ext hab)
          have hval : a.val - k - 1 = b.val - k - 1 := congrArg Fin.val this
          exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hσk : σ ⟨k, hklt⟩ = i := by
      change g ⟨k, hklt⟩ = i
      simp [g]
    have hsymmi : σ.symm i = ⟨k, hklt⟩ := by
      apply σ.injective
      simp [hσk]
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsymmi]
      constructor
      · intro hj
        have hval : (σ.symm j).val < k := hj
        have : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
        rw [this]
        change g (σ.symm j) ∈ S
        simp only [g, hval, ↓reduceDIte]
        exact (e₁ ⟨(σ.symm j).val, hval⟩).property
      · intro hjS
        set t : Fin k := e₁.symm ⟨j, hjS⟩
        have hσt : σ ⟨t.val, t.isLt.trans hklt⟩ = j := by
          change g ⟨t.val, t.isLt.trans hklt⟩ = j
          simp [g, t.isLt, t]
        have : σ.symm j = ⟨t.val, t.isLt.trans hklt⟩ := by
          apply σ.injective; simp [hσt]
        rw [this]
        exact t.isLt⟩⟩
  have hbij : F ≃ (Fin k ≃ S) × (Fin (n - 1 - k) ≃ T) :=
    { toFun := toPair
      invFun := ofPair
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext t
        have hσ' : Finset.univ.filter (fun j => σ.symm j < σ.symm i) = S :=
          (Finset.mem_filter.mp hσ).2
        have hpos : (σ.symm i).val = k := hcard_pos σ hσ'
        simp only [toPair, ofPair, Equiv.ofBijective_apply]
        split_ifs with h1 h2
        · rfl
        · have ht : t = σ.symm i := Fin.ext (by omega)
          rw [ht, Equiv.apply_symm_apply]
        · have hidx : (⟨k + 1 + (t.val - k - 1), by have := t.isLt; omega⟩ : Fin n) = t :=
            Fin.ext (by change k + 1 + (t.val - k - 1) = t.val; omega)
          exact congrArg (fun x => (σ x).val) hidx
      right_inv := fun ⟨e₁, e₂⟩ => by
        ext t
        · simp [toPair, ofPair]
        · simp only [toPair, ofPair, Equiv.ofBijective_apply]
          have h1 : ¬ (k + 1 + t.val < k) := by omega
          have h2 : ¬ (k + 1 + t.val = k) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hidx : (⟨k + 1 + t.val - k - 1, by have := t.isLt; omega⟩ : Fin (n - 1 - k)) = t :=
            Fin.ext (by change k + 1 + t.val - k - 1 = t.val; omega)
          exact congrArg (fun x => (e₂ x).val.val) hidx }
  have hcardF : F.card = Fintype.card F := (Fintype.card_coe F).symm
  rw [hcardF, Fintype.card_congr hbij, Fintype.card_prod]
  have h1 : Fintype.card (Fin k ≃ S) = Nat.factorial k := by
    have eS : S ≃ Fin k := Fintype.equivFinOfCardEq (by simp [k])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eS), Fintype.card_perm,
      Fintype.card_fin]
  have h2 : Fintype.card (Fin (n - 1 - k) ≃ T) = Nat.factorial (n - 1 - k) := by
    have eT : T ≃ Fin (n - 1 - k) := Fintype.equivFinOfCardEq (by simp [hTcard])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eT), Fintype.card_perm,
      Fintype.card_fin]
  rw [h1, h2]

/-- The permutation-averaged probability that no item arriving before `i` is accepted is at least
`1 - e⁻¹` whenever `∏ⱼ rⱼ ≥ e⁻¹` (with `rⱼ ∈ (0, 1]`). -/
private theorem one_sub_exp_neg_one_le_avg_before_prod {n : ℕ} (i : Fin n) (r : Fin n → ℝ)
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j ≤ 1) (hprod : Real.exp (-1) ≤ ∏ j, r j) :
    1 - Real.exp (-1) ≤
      (∑ σ : Equiv.Perm (Fin n),
        ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j) /
          (Nat.factorial n : ℝ) := by
  classical
  set U := Finset.univ.erase i
  have hUcard : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hprodU : Real.exp (-1) ≤ ∏ j ∈ U, r j := by
    refine hprod.trans ?_
    rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => (hr0 j).le) (hr1 i)
  have hint_ge := one_sub_exp_neg_one_le_integral_prod U r (fun j _ => hr0 j) hprodU
  have hexpand : ∫ t in (0 : ℝ)..1, ∏ j ∈ U, (1 - t * (1 - r j)) =
      ∑ S ∈ U.powerset,
        (((Nat.factorial S.card * Nat.factorial (n - 1 - S.card) : ℕ) : ℝ) /
          (Nat.factorial n : ℝ)) * ∏ j ∈ S, r j := by
    have hpoly (t : ℝ) : ∏ j ∈ U, (1 - t * (1 - r j)) =
        ∑ S ∈ U.powerset, (∏ j ∈ S, r j) * (t ^ S.card * (1 - t) ^ (n - 1 - S.card)) := by
      have hrew : ∏ j ∈ U, (1 - t * (1 - r j)) = ∏ j ∈ U, (t * r j + (1 - t)) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [hrew, Finset.prod_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), hUcard]
      ring
    simp_rw [hpoly]
    rw [integral_finset_sum_cont U.powerset _ fun S _ => by fun_prop]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
    have hSle : S.card ≤ n - 1 := by
      rw [← hUcard]
      exact Finset.card_le_card (Finset.mem_powerset.mp hS)
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos i).ne'
    have hsum_eq : S.card + (n - 1 - S.card) + 1 = n := by omega
    rw [hsum_eq]
    ring
  have hfiber : (∑ σ : Equiv.Perm (Fin n),
      ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j) =
      ∑ S ∈ U.powerset,
        ((Nat.factorial S.card * Nat.factorial (n - 1 - S.card) : ℕ) : ℝ) * ∏ j ∈ S, r j := by
    let f : Equiv.Perm (Fin n) → Finset (Fin n) :=
      fun σ => Finset.univ.filter fun j => σ.symm j < σ.symm i
    have hf : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), f σ ∈ U.powerset := by
      intro σ _
      rw [Finset.mem_powerset]
      intro j hj
      have hj' : σ.symm j < σ.symm i := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ hj'), Finset.mem_univ _⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (f := fun σ => ∏ j ∈ f σ, r j) hf]
    refine Finset.sum_congr rfl fun S hS => ?_
    calc ∑ σ ∈ Finset.univ.filter (fun σ => f σ = S), ∏ j ∈ f σ, r j
        = ∑ _σ ∈ Finset.univ.filter (fun σ => f σ = S), ∏ j ∈ S, r j :=
            Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      _ = ((Finset.univ.filter (fun σ => f σ = S)).card : ℝ) * ∏ j ∈ S, r j := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [card_perm_before_eq i (Finset.mem_powerset.mp hS)]
  rw [hfiber, Finset.sum_div]
  refine hint_ge.trans_eq ?_
  rw [hexpand]
  refine Finset.sum_congr rfl fun S _ => by ring

/-! ### Existence of a single threshold with overall rejection probability `e⁻¹` -/

private theorem toOuterMeasure_piFin_forall {n : ℕ} (μ : Fin n → PMF ℝ≥0) (P : ℝ≥0 → Prop) :
    (piFin μ).toOuterMeasure {x | ∀ i, P (x i)} =
      ∏ i : Fin n, (μ i).toOuterMeasure {v | P v} := by
  classical
  induction n with
  | zero =>
    rw [piFin, PMF.toOuterMeasure_pure_apply]
    simp
  | succ m ih =>
    have hset : {x : Fin (m + 1) → ℝ≥0 | ∀ i, P (x i)} =
        {x | P (x 0) ∧ ∀ j : Fin m, P (x j.succ)} := by
      ext x; exact Fin.forall_fin_succ
    rw [hset, Fin.prod_univ_succ, ← ih (fun j => μ j.succ), PMF.toOuterMeasure_apply]
    have hrew : (∑' x : Fin (m + 1) → ℝ≥0,
        ({x | P (x 0) ∧ ∀ j : Fin m, P (x j.succ)} : Set _).indicator (piFin μ) x) =
        ∑' x : Fin (m + 1) → ℝ≥0,
          piFin μ x * ((if P (x 0) then (1 : ℝ≥0∞) else 0) *
            (if ∀ j : Fin m, P (x j.succ) then 1 else 0)) := by
      refine tsum_congr fun x => ?_
      by_cases h0 : P (x 0) <;> by_cases h1 : ∀ j : Fin m, P (x j.succ) <;>
        simp [Set.indicator, h0, h1]
    rw [hrew, piFin, tsum_bind_mul]
    have hinner (a : ℝ≥0) :
        ∑' b : Fin (m + 1) → ℝ≥0, ((piFin fun j => μ j.succ).map (Fin.cons a)) b *
          ((if P (b 0) then (1 : ℝ≥0∞) else 0) *
            (if ∀ j : Fin m, P (b j.succ) then 1 else 0)) =
          (if P a then (1 : ℝ≥0∞) else 0) *
            ∑' v, piFin (fun j => μ j.succ) v *
              (if ∀ j : Fin m, P (v j) then (1 : ℝ≥0∞) else 0) := by
      rw [tsum_map_mul, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun v => ?_
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    simp_rw [hinner, ← mul_assoc, ENNReal.tsum_mul_right]
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    congr 1
    · refine tsum_congr fun a => ?_
      by_cases ha : P a <;> simp [Set.indicator, ha]
    · refine tsum_congr fun v => ?_
      by_cases hv : ∀ j : Fin m, P (v j) <;> simp [Set.indicator, hv]

private theorem toOuterMeasure_tieReject (τ : ℝ≥0) (coin : PMF Bool) (μ : PMF ℝ≥0) :
    (withCoin coin μ).toOuterMeasure {o | tieAccept τ o = false} =
      1 - (withCoin coin μ).toOuterMeasure {o | tieAccept τ o = true} := by
  have hadd : (withCoin coin μ).toOuterMeasure {o | tieAccept τ o = true} +
      (withCoin coin μ).toOuterMeasure {o | tieAccept τ o = false} = 1 := by
    simp only [PMF.toOuterMeasure_apply, ← tsum_add, ← (withCoin coin μ).tsum_coe]
    refine tsum_congr fun o => ?_
    cases h : tieAccept τ o <;> simp [Set.indicator, h]
  refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
    (toOuterMeasure_le_one _ _)) (by rw [add_comm]; exact hadd)

private theorem toReal_tieReject (τ : ℝ≥0) (coin : PMF Bool) (μ : PMF ℝ≥0) :
    ((withCoin coin μ).toOuterMeasure {o | tieAccept τ o = false}).toReal =
      1 - ((μ.toOuterMeasure (Set.Ioi τ)).toReal + (coin true).toReal * (μ τ).toReal) := by
  rw [toOuterMeasure_tieReject, ENNReal.toReal_sub_of_le (toOuterMeasure_le_one _ _)
    ENNReal.one_ne_top, ENNReal.toReal_one, toOuterMeasure_tieAccept,
    ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul]

/-- For every `n ≥ 1` and laws `μ : Fin n → PMF ℝ≥0`, there exists a single threshold `τ` and
tie-breaking coin `coin` whose overall rejection probability across all `n` items is `e⁻¹`. -/
private theorem exists_prod_rejectProb_eq_exp_neg_one {n : ℕ} (hn : 0 < n) (μ : Fin n → PMF ℝ≥0) :
    ∃ (τ : ℝ≥0) (coin : PMF Bool),
      ∏ i : Fin n, (withCoin coin (μ i)).toOuterMeasure {o | tieAccept τ o = false} =
        ENNReal.ofReal (Real.exp (-1)) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let finMax : (Fin n → ℝ≥0) → ℝ≥0 := fun x => Finset.univ.sup' Finset.univ_nonempty x
  let ν : PMF ℝ≥0 := (piFin μ).map finMax
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  have hq_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - Real.exp (-1)) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  have hq_le1 : ENNReal.ofReal (1 - Real.exp (-1)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨τ, hgt, hge⟩ := PMF.exists_tail_quantile ν hq_pos hq_le1
  have h1 : ENNReal.ofReal (1 - Real.exp (-1)) + ENNReal.ofReal (Real.exp (-1)) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hexp_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hIic_ge : ENNReal.ofReal (Real.exp (-1)) ≤ ν.toOuterMeasure (Set.Iic τ) := by
    have hc := toOuterMeasure_add_compl_ennreal ν (Set.Ioi τ)
    rw [Set.compl_Ioi] at hc
    refine ENNReal.le_of_add_le_add_left (a := ENNReal.ofReal (1 - Real.exp (-1)))
      ENNReal.ofReal_ne_top ?_
    rw [h1, ← hc]
    gcongr
  have hIio_le : ν.toOuterMeasure (Set.Iio τ) ≤ ENNReal.ofReal (Real.exp (-1)) := by
    have hc := toOuterMeasure_add_compl_ennreal ν (Set.Ici τ)
    rw [Set.compl_Ici] at hc
    refine ENNReal.le_of_add_le_add_left (a := ν.toOuterMeasure (Set.Ici τ))
      (toOuterMeasure_ne_top _ _) ?_
    rw [hc, ← h1]
    gcongr
  let g : ℝ → ℝ := fun p =>
    ∏ i : Fin n, (1 - (((μ i).toOuterMeasure (Set.Ioi τ)).toReal + p * (μ i τ).toReal))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    fun_prop
  have hIic_eq (i : Fin n) :
      1 - ((μ i).toOuterMeasure (Set.Ioi τ)).toReal =
        ((μ i).toOuterMeasure (Set.Iic τ)).toReal := by
    have hadd := toOuterMeasure_add_compl_ennreal (μ i) (Set.Ioi τ)
    rw [Set.compl_Ioi] at hadd
    have := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _),
      ENNReal.toReal_one] at this
    linarith
  have hIio_eq (i : Fin n) :
      1 - (((μ i).toOuterMeasure (Set.Ioi τ)).toReal + (μ i τ).toReal) =
        ((μ i).toOuterMeasure (Set.Iio τ)).toReal := by
    have hadd : (μ i).toOuterMeasure (Set.Ioi τ) + μ i τ +
        (μ i).toOuterMeasure (Set.Iio τ) = 1 := by
      have hτ : μ i τ = ∑' x, (if x = τ then μ i x else 0) := by
        rw [tsum_eq_single τ fun x hx => by simp [hx]]; simp
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, hτ, ← tsum_add,
        ← tsum_add, ← (μ i).tsum_coe]
      refine tsum_congr fun x => ?_
      rcases lt_trichotomy x τ with h | rfl | h
      · simp [Set.indicator, h, h.ne, not_lt.mpr h.le]
      · simp [Set.indicator]
      · simp [Set.indicator, h, h.ne', not_lt.mpr h.le]
    have := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top
        (toOuterMeasure_le_one _ _), PMF.apply_ne_top _ _⟩)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _)),
      ENNReal.toReal_add
        (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _))
        (PMF.apply_ne_top _ _),
      ENNReal.toReal_one] at this
    linarith
  have hg0 : Real.exp (-1) ≤ g 0 := by
    have h0 : g 0 = (ν.toOuterMeasure (Set.Iic τ)).toReal := by
      simp only [g, zero_mul, add_zero, hIic_eq, ← ENNReal.toReal_prod]
      congr 1
      change ∏ i : Fin n, (μ i).toOuterMeasure {v | v ≤ τ} = _
      rw [← toOuterMeasure_piFin_forall μ (· ≤ τ)]
      rw [show ν = (piFin μ).map finMax from rfl, PMF.toOuterMeasure_map_apply]
      congr 1; ext x
      simp [finMax, Finset.sup'_le_iff]
    rw [h0, ← ENNReal.toReal_ofReal hexp_pos.le]
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _)) hIic_ge
  have hg1 : g 1 ≤ Real.exp (-1) := by
    have h1 : g 1 = (ν.toOuterMeasure (Set.Iio τ)).toReal := by
      simp only [g, one_mul, hIio_eq, ← ENNReal.toReal_prod]
      congr 1
      change ∏ i : Fin n, (μ i).toOuterMeasure {v | v < τ} = _
      rw [← toOuterMeasure_piFin_forall μ (· < τ)]
      rw [show ν = (piFin μ).map finMax from rfl, PMF.toOuterMeasure_map_apply]
      congr 1; ext x
      simp [finMax, Finset.sup'_lt_iff]
    rw [h1, ← ENNReal.toReal_ofReal hexp_pos.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hIio_le
  obtain ⟨p, ⟨hp0, hp1⟩, hgp⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont
    ⟨hg1, hg0⟩
  let coin : PMF Bool := PMF.ofFintype
    (fun b => cond b (ENNReal.ofReal p) (ENNReal.ofReal (1 - p))) (by
      rw [Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false]
      rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])
  refine ⟨τ, coin, ?_⟩
  have hct : (coin true).toReal = p := by
    simp [coin, ENNReal.toReal_ofReal hp0]
  have hprod_toReal :
      (∏ i : Fin n, (withCoin coin (μ i)).toOuterMeasure {o | tieAccept τ o = false}).toReal =
        Real.exp (-1) := by
    rw [ENNReal.toReal_prod]
    simpa [g, toReal_tieReject, hct] using hgp
  have hne_top :
      (∏ i : Fin n, (withCoin coin (μ i)).toOuterMeasure {o | tieAccept τ o = false}) ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _)
  rw [← hprod_toReal, ENNReal.ofReal_toReal hne_top]

/-! ### Exact decomposition of `tieExpectedReward` for non-identical laws -/

private theorem prod_filter_lt_succ {m : ℕ} (g : Fin (m + 1) → ℝ≥0∞) (k : Fin m) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < k.succ), g j =
      g 0 * ∏ j ∈ Finset.univ.filter (fun j : Fin m => j < k), g j.succ := by
  have hfilt : (Finset.univ.filter fun j : Fin (m + 1) => j < k.succ) =
      insert 0 ((Finset.univ.filter fun j : Fin m => j < k).map
        ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Fin.succ_pos]
    · simp [Fin.succ_lt_succ_iff]
  rw [hfilt, Finset.prod_insert (by simp), Finset.prod_map]
  rfl

private theorem tsum_tiePayoff_list (τ : ℝ≥0) (coin : PMF Bool) :
    ∀ L : List (PMF ℝ≥0),
      tieExpectedReward τ coin L =
        ∑ k : Fin L.length,
          (∏ m ∈ Finset.univ.filter (fun m : Fin L.length => m < k),
            (withCoin coin L[m.val]).toOuterMeasure {o | tieAccept τ o = false}) *
          (∑' o, withCoin coin L[k.val] o * (if tieAccept τ o then (o.1 : ℝ≥0∞) else 0))
  | [] => by rw [tieExpectedReward_eq]; simp [payoff_nil]
  | μ :: rest => by
    have hrec : tieExpectedReward τ coin (μ :: rest) =
        (∑' o, withCoin coin μ o * (if tieAccept τ o then (o.1 : ℝ≥0∞) else 0)) +
          (withCoin coin μ).toOuterMeasure {o | tieAccept τ o = false} *
            tieExpectedReward τ coin rest := by
      have hpay : ∀ (M : List (PMF ℝ≥0)),
          tieExpectedReward τ coin M =
            ∑' os, jointLaw (M.map (withCoin coin)) os *
              payoff (tieRule τ) coinReward [] os := fun M => tieExpectedReward_eq τ coin M
      rw [hpay (μ :: rest), List.map_cons, tsum_jointLaw_cons_mul]
      have hconst (o : ℝ≥0 × Bool) :
          ∑' os, jointLaw (rest.map (withCoin coin)) os *
              payoff (tieRule τ) coinReward [] (o :: os) =
            (if tieAccept τ o then (o.1 : ℝ≥0∞) else 0) +
              (if tieAccept τ o = false then (1 : ℝ≥0∞) else 0) *
                tieExpectedReward τ coin rest := by
        rw [hpay rest]
        have hdrop : ∀ past os, payoff (tieRule τ) coinReward past os =
            payoff (tieRule τ) coinReward [] os := by
          intro past os
          induction os generalizing past with
          | nil => rfl
          | cons a as ih =>
            simp only [payoff_cons, tieRule, coinReward]
            by_cases h : tieAccept τ a = true <;> simp [h, ih]
        cases h : tieAccept τ o
        · simp only [payoff_cons, tieRule, h, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul]
          exact tsum_congr fun os => by rw [hdrop [o] os]
        · simp only [payoff_cons, tieRule, h, ↓reduceIte, coinReward, Bool.true_eq_false,
            zero_mul, add_zero, tsum_mul_const]
      simp_rw [hconst, mul_add, tsum_add, ← mul_assoc, ENNReal.tsum_mul_right]
      congr 2
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun o => ?_
      cases h : tieAccept τ o <;> simp [Set.indicator, h]
    rw [hrec, tsum_tiePayoff_list τ coin rest]
    change _ = ∑ k : Fin (rest.length + 1),
      (∏ m ∈ Finset.univ.filter (fun m : Fin (rest.length + 1) => m < k),
        (withCoin coin (μ :: rest)[m.val]).toOuterMeasure {o | tieAccept τ o = false}) *
      (∑' o, withCoin coin (μ :: rest)[k.val] o * (if tieAccept τ o then (o.1 : ℝ≥0∞) else 0))
    rw [Fin.sum_univ_succ]
    congr 1
    · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc]
      congr 1
      simpa using (prod_filter_lt_succ
        (fun m : Fin (rest.length + 1) =>
          (withCoin coin (μ :: rest)[m.val]).toOuterMeasure {o | tieAccept τ o = false}) k).symm

private theorem sum_before_prod_mul_accept {n : ℕ} (q r : Fin n → ℝ≥0∞)
    (hqr : ∀ i, q i + r i = 1) (σ : Equiv.Perm (Fin n)) :
    (∑ k : Fin n, (∏ m ∈ Finset.univ.filter (fun m : Fin n => m < k), r (σ m)) * q (σ k)) +
      ∏ i : Fin n, r i = 1 := by
  have hmain : ∀ (m : ℕ) (f g : Fin m → ℝ≥0∞), (∀ j, f j + g j = 1) →
      (∑ k : Fin m, (∏ j ∈ Finset.univ.filter (fun j : Fin m => j < k), g j) * f k) +
        ∏ j : Fin m, g j = 1 := by
    intro m
    induction m with
    | zero => intro _ _ _; simp
    | succ m ih =>
      intro f g hfg
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      have h0 : (Finset.univ.filter fun j : Fin (m + 1) => j < 0) = ∅ := by
        ext j; simp
      rw [h0, Finset.prod_empty, one_mul]
      have hrest :
          ∑ k : Fin m, (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < k.succ), g j) *
              f k.succ =
          g 0 * ∑ k : Fin m, (∏ j ∈ Finset.univ.filter (fun j : Fin m => j < k), g j.succ) *
              f k.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [prod_filter_lt_succ g k, mul_assoc]
      rw [hrest, add_assoc, ← mul_add, ih (fun j => f j.succ) (fun j => g j.succ)
        (fun j => hfg j.succ), mul_one, hfg 0]
  have hprod : ∏ j : Fin n, r (σ j) = ∏ i : Fin n, r i :=
    Fintype.prod_equiv σ (fun j => r (σ j)) r fun _ => rfl
  rw [← hprod]
  exact hmain n (fun j => q (σ j)) (fun j => r (σ j)) fun j => hqr (σ j)

private theorem accept_expect_eq (τ : ℝ≥0) (coin : PMF Bool) (μ : PMF ℝ≥0) :
    ∑' o, withCoin coin μ o * (if tieAccept τ o then (o.1 : ℝ≥0∞) else 0) =
      (τ : ℝ≥0∞) * (withCoin coin μ).toOuterMeasure {o | tieAccept τ o = true} +
        ∑' x, μ x * ((x - τ : ℝ≥0) : ℝ≥0∞) := by
  have hpt (o : ℝ≥0 × Bool) :
      (if tieAccept τ o then (o.1 : ℝ≥0∞) else 0) =
        (τ : ℝ≥0∞) * (if tieAccept τ o then 1 else 0) + ((o.1 - τ : ℝ≥0) : ℝ≥0∞) := by
    by_cases h : tieAccept τ o = true
    · have hle : τ ≤ o.1 := by
        simp only [tieAccept, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
        rcases h with h | ⟨h, -⟩
        · exact h.le
        · exact h.ge
      simp only [h, ↓reduceIte, mul_one]
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le hle]
    · have hle : o.1 ≤ τ := by
        simp only [tieAccept, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or,
          not_and] at h
        exact not_lt.mp h.1
      have h' : tieAccept τ o = false := by simpa using h
      simp [h', tsub_eq_zero_of_le hle]
  have hfst : ∑' o, withCoin coin μ o * ((o.1 - τ : ℝ≥0) : ℝ≥0∞) =
      ∑' x, μ x * ((x - τ : ℝ≥0) : ℝ≥0∞) := by
    rw [tsum_withCoin_mul]
    refine tsum_congr fun x => ?_
    rw [← add_mul, Cslib.Probability.PMF.apply_true_add_apply_false, one_mul]
  have hprob : (withCoin coin μ).toOuterMeasure {o | tieAccept τ o = true} =
      ∑' o, withCoin coin μ o * (if tieAccept τ o then (1 : ℝ≥0∞) else 0) := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun o => ?_
    cases h : tieAccept τ o <;> simp [Set.indicator, h]
  rw [hprob, ← hfst, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun o => ?_
  rw [hpt o, mul_add]
  ring

/-! ### The `1 - 1/e` prophet secretary inequality -/

/-- **Prophet secretary bound for a calibrated threshold**: if `(τ, coin)` has overall rejection
probability `∏ᵢ P(¬ acceptᵢ) = e⁻¹`, then `tieRule τ` under uniform random arrival order achieves
at least `(1 - 1/e) · E[max]`. -/
theorem prophetSecretary_bound_of_prod_reject {n : ℕ} (μ : Fin n → PMF ℝ≥0)
    (τ : ℝ≥0) (coin : PMF Bool)
    (hprod : ∏ i : Fin n, (withCoin coin (μ i)).toOuterMeasure {o | tieAccept τ o = false} =
      ENNReal.ofReal (Real.exp (-1))) :
    ENNReal.ofReal (1 - Real.exp (-1)) * expectedMax (List.ofFn μ) ≤
      secretaryTieExpectedReward τ coin μ := by
  classical
  set q : Fin n → ℝ≥0∞ := fun i => (withCoin coin (μ i)).toOuterMeasure {o | tieAccept τ o = true}
  set r : Fin n → ℝ≥0∞ := fun i => (withCoin coin (μ i)).toOuterMeasure {o | tieAccept τ o = false}
  set B : Fin n → ℝ≥0∞ := fun i => ∑' x, μ i x * ((x - τ : ℝ≥0) : ℝ≥0∞)
  have hqr (i : Fin n) : q i + r i = 1 := by
    have hcompl : {o | tieAccept τ o = false} = {o | tieAccept τ o = true}ᶜ := by
      ext o; simp
    simpa only [q, r, hcompl] using
      toOuterMeasure_add_compl_ennreal (withCoin coin (μ i)) {o | tieAccept τ o = true}
  have hr_le1 (i : Fin n) : r i ≤ 1 := toOuterMeasure_le_one _ _
  have hr_ne_top (i : Fin n) : r i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hr_le1 i)
  have hr_pos (i : Fin n) : 0 < (r i).toReal := by
    have hne0 : r i ≠ 0 := by
      intro h0
      have hp0 : ∏ j : Fin n, r j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      rw [hprod] at hp0
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hp0
    exact ENNReal.toReal_pos hne0 (hr_ne_top i)
  have hr_real_le1 (i : Fin n) : (r i).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (hr_le1 i)
  have hprod_real : Real.exp (-1) ≤ ∏ i : Fin n, (r i).toReal := by
    rw [← ENNReal.toReal_prod, hprod, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hsplit (σ : Equiv.Perm (Fin n)) :
      tieExpectedReward τ coin (List.ofFn (μ ∘ σ)) =
        (τ : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-1)) +
          ∑ i : Fin n,
            (∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j) * B i := by
    rw [tsum_tiePayoff_list]
    have hlen : (List.ofFn (μ ∘ σ)).length = n := List.length_ofFn
    let eFin : Fin (List.ofFn (μ ∘ σ)).length ≃ Fin n := finCongr hlen
    rw [Fintype.sum_equiv eFin _ (fun k : Fin n =>
      (∏ m ∈ Finset.univ.filter (fun m : Fin n => m < k), r (σ m)) *
        ((τ : ℝ≥0∞) * q (σ k) + B (σ k))) (fun k => by
          have hget : (List.ofFn (μ ∘ σ))[k.val] = μ (σ (eFin k)) := by
            rw [List.getElem_ofFn]; rfl
          rw [hget, accept_expect_eq]
          congr 1
          refine Finset.prod_bij (fun m _ => eFin m)
            (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
            (fun _ _ _ _ h => eFin.injective h)
            (fun m hm => ⟨eFin.symm m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hm).2⟩, eFin.apply_symm_apply m⟩)
            fun m _ => by rw [List.getElem_ofFn]; rfl)]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · have hτ : ∑ k : Fin n,
          (∏ m ∈ Finset.univ.filter (fun m : Fin n => m < k), r (σ m)) * ((τ : ℝ≥0∞) * q (σ k)) =
          (τ : ℝ≥0∞) * ∑ k : Fin n,
            (∏ m ∈ Finset.univ.filter (fun m : Fin n => m < k), r (σ m)) * q (σ k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hτ]
      congr 1
      have h1 := sum_before_prod_mul_accept q r hqr σ
      rw [hprod] at h1
      have hsub : 1 - ENNReal.ofReal (Real.exp (-1)) = ENNReal.ofReal (1 - Real.exp (-1)) := by
        rw [ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
      rw [← hsub]
      exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1
    · refine Fintype.sum_equiv σ _ _ fun k => ?_
      congr 1
      refine Finset.prod_bij (fun m _ => σ m)
        (fun m hm => by simpa using hm)
        (fun _ _ _ _ h => σ.injective h)
        (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)
        fun _ _ => rfl
  have hsec : secretaryTieExpectedReward τ coin μ =
      (τ : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-1)) +
        ∑ i : Fin n,
          (∑ σ : Equiv.Perm (Fin n),
            uniformOfFintype (Equiv.Perm (Fin n)) σ *
              ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j) * B i := by
    rw [secretaryTieExpectedReward]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_mul]
      have hsum1 : ∑ σ : Equiv.Perm (Fin n), uniformOfFintype (Equiv.Perm (Fin n)) σ = 1 := by
        rw [← tsum_fintype (L := SummationFilter.unconditional _)]
        exact (uniformOfFintype (Equiv.Perm (Fin n))).tsum_coe
      rw [hsum1, one_mul]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by ring
  have hsurv (i : Fin n) :
      ENNReal.ofReal (1 - Real.exp (-1)) ≤
        ∑ σ : Equiv.Perm (Fin n),
          uniformOfFintype (Equiv.Perm (Fin n)) σ *
            ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j := by
    have hcard : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
      rw [Fintype.card_perm, Fintype.card_fin]
    have hne : (∑ σ : Equiv.Perm (Fin n),
        uniformOfFintype (Equiv.Perm (Fin n)) σ *
          ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun σ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ENNReal.prod_ne_top fun j _ => hr_ne_top j)
    rw [← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_sum fun σ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.prod_ne_top fun j _ => hr_ne_top j)]
    simp_rw [ENNReal.toReal_mul, uniformOfFintype_apply, hcard, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_prod, ← Finset.mul_sum, ← div_eq_inv_mul]
    exact one_sub_exp_neg_one_le_avg_before_prod i (fun j => (r j).toReal)
      hr_pos hr_real_le1 hprod_real
  have hmax : expectedMax (List.ofFn μ) ≤ (τ : ℝ≥0∞) + ∑ i : Fin n, B i := by
    have h := expectedMax_le_add_sum τ (List.ofFn μ)
    have hsum : ((List.ofFn μ).map fun ν => ∑' x, ν x * ((x - τ : ℝ≥0) : ℝ≥0∞)).sum =
        ∑ i : Fin n, B i := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    rwa [hsum] at h
  calc ENNReal.ofReal (1 - Real.exp (-1)) * expectedMax (List.ofFn μ)
      ≤ ENNReal.ofReal (1 - Real.exp (-1)) * ((τ : ℝ≥0∞) + ∑ i : Fin n, B i) := by gcongr
    _ = (τ : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-1)) +
          ∑ i : Fin n, ENNReal.ofReal (1 - Real.exp (-1)) * B i := by
          rw [mul_add, mul_comm _ (τ : ℝ≥0∞), Finset.mul_sum]
    _ ≤ (τ : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-1)) +
          ∑ i : Fin n,
            (∑ σ : Equiv.Perm (Fin n),
              uniformOfFintype (Equiv.Perm (Fin n)) σ *
                ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j) * B i := by
          gcongr with i _
          exact hsurv i
    _ = secretaryTieExpectedReward τ coin μ := hsec.symm

/-- **The prophet secretary inequality** ([EsfandiariHajiaghayiLiaghatMonemizadeh2017];
single-threshold proof after [EhsaniHajiaghayiKesselheimSingla2018]):
for any `n : ℕ` and independent nonnegative distributions `μ : Fin n → PMF ℝ≥0`, there exists a
single threshold `τ` and tie-breaking coin `coin` such that under uniformly random arrival order,
the online threshold algorithm collects at least `(1 - 1/e) · E[max]`. -/
theorem exists_prophetSecretary_bound {n : ℕ} (μ : Fin n → PMF ℝ≥0) :
    ∃ (τ : ℝ≥0) (coin : PMF Bool),
      ENNReal.ofReal (1 - Real.exp (-1)) * expectedMax (List.ofFn μ) ≤
        secretaryTieExpectedReward τ coin μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, PMF.pure false, by simp [expectedMax, listMax]⟩
  obtain ⟨τ, coin, hprod⟩ := exists_prod_rejectProb_eq_exp_neg_one hn μ
  exact ⟨τ, coin, prophetSecretary_bound_of_prod_reject μ τ coin hprod⟩

/-- Deterministic stopping rule obtained from threshold `τ` by fixing the tie-breaking coin
outcome at each arrival position `past.length` according to `bs`. -/
private noncomputable def stopOfCoins (τ : ℝ≥0) (bs : List Bool) : List ℝ≥0 → Bool
  | [] => false
  | x :: past => tieAccept τ (x, bs.getD past.length false)

private theorem payoff_stopOfCoins_ofFn (τ : ℝ≥0) :
    ∀ {m : ℕ} (prefixBs : List Bool) (past : List ℝ≥0) (obsPast : List (ℝ≥0 × Bool)),
      past.length = prefixBs.length →
      ∀ (v : Fin m → ℝ≥0) (b : Fin m → Bool),
        payoff (stopOfCoins τ (prefixBs ++ List.ofFn b)) reward past (List.ofFn v) =
          payoff (tieRule τ) coinReward obsPast (List.ofFn fun i => (v i, b i))
  | 0, _, _, _, _, _, _ => by simp [payoff_nil]
  | m + 1, prefixBs, past, obsPast, hlen, v, b => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, payoff_cons, payoff_cons]
    have hbit : (prefixBs ++ b 0 :: List.ofFn fun i => b i.succ).getD past.length false = b 0 := by
      simp [List.getD_eq_getElem?_getD, hlen]
    have hstop : stopOfCoins τ (prefixBs ++ b 0 :: List.ofFn fun i => b i.succ) (v 0 :: past) =
        tieAccept τ (v 0, b 0) := by
      rw [stopOfCoins, hbit]
    have htie : tieRule τ ((v 0, b 0) :: obsPast) = tieAccept τ (v 0, b 0) := rfl
    rw [hstop, htie]
    by_cases hacc : tieAccept τ (v 0, b 0) = true
    · simp [hacc, reward, coinReward]
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
      have happ : prefixBs ++ b 0 :: List.ofFn (fun i => b i.succ) =
          (prefixBs ++ [b 0]) ++ List.ofFn (fun i => b i.succ) := by simp
      rw [happ]
      exact payoff_stopOfCoins_ofFn τ (prefixBs ++ [b 0]) (v 0 :: past)
        ((v 0, b 0) :: obsPast) (by simp [hlen]) (fun i => v i.succ) (fun i => b i.succ)

private theorem withCoin_apply (coin : PMF Bool) (μ : PMF ℝ≥0) (x : ℝ≥0) (b : Bool) :
    withCoin coin μ (x, b) = μ x * coin b := by
  have h := tsum_withCoin_mul coin μ (fun o => if o = (x, b) then (1 : ℝ≥0∞) else 0)
  rw [tsum_eq_single (x, b) (fun o ho => by simp [ho])] at h
  rw [tsum_eq_single x (fun x' hx' => by simp [hx'])] at h
  cases b <;> simpa using h

private theorem tieExpectedReward_ofFn_eq_sum_coins {n : ℕ} (τ : ℝ≥0) (coin : PMF Bool)
    (ν : Fin n → PMF ℝ≥0) :
    tieExpectedReward τ coin (List.ofFn ν) =
      ∑ b : Fin n → Bool, piFin (fun _ : Fin n => coin) b *
        expectedReward (stopOfCoins τ (List.ofFn b)) (List.ofFn ν) := by
  rw [tieExpectedReward_eq, List.map_ofFn, Prophet.tsum_jointLaw_ofFn_mul]
  let e : (Fin n → Bool) × (Fin n → ℝ≥0) ≃ (Fin n → ℝ≥0 × Bool) :=
    { toFun := fun p i => (p.2 i, p.1 i)
      invFun := fun o => (fun i => (o i).2, fun i => (o i).1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.tsum_eq e, tsum_prod']
  rw [tsum_fintype (L := SummationFilter.unconditional _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [expectedReward, Prophet.tsum_jointLaw_ofFn_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  have hpi : piFin (withCoin coin ∘ ν) (e (b, v)) =
      piFin (fun _ : Fin n => coin) b * piFin ν v := by
    simp only [piFin_apply, Function.comp_apply, e, Equiv.coe_fn_mk, withCoin_apply,
      Finset.prod_mul_distrib, mul_comm]
  rw [hpi, mul_assoc]
  congr 2
  exact (payoff_stopOfCoins_ofFn τ [] [] [] rfl v b).symm

/-- **Deterministic prophet secretary inequality**: for any `n : ℕ` and independent nonnegative
distributions `μ : Fin n → PMF ℝ≥0`, there exists a single deterministic online stopping rule
`stop : List ℝ≥0 → Bool` (independent of the realized arrival order `σ`) whose expected reward
under uniformly random arrival order is at least `(1 - 1/e) · E[max]`. -/
theorem exists_prophetSecretary_deterministic_bound {n : ℕ} (μ : Fin n → PMF ℝ≥0) :
    ∃ stop : List ℝ≥0 → Bool,
      ENNReal.ofReal (1 - Real.exp (-1)) * expectedMax (List.ofFn μ) ≤
        secretaryExpectedReward stop μ := by
  obtain ⟨τ, coin, h⟩ := exists_prophetSecretary_bound μ
  have havg : secretaryTieExpectedReward τ coin μ =
      ∑ b : Fin n → Bool, piFin (fun _ : Fin n => coin) b *
        secretaryExpectedReward (stopOfCoins τ (List.ofFn b)) μ := by
    rw [secretaryTieExpectedReward]
    simp_rw [tieExpectedReward_ofFn_eq_sum_coins, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [secretaryExpectedReward, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  obtain ⟨b, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → Bool))
    (fun b => secretaryExpectedReward (stopOfCoins τ (List.ofFn b)) μ) Finset.univ_nonempty
  refine ⟨stopOfCoins τ (List.ofFn b), h.trans ?_⟩
  rw [havg]
  calc ∑ a : Fin n → Bool, piFin (fun _ : Fin n => coin) a *
          secretaryExpectedReward (stopOfCoins τ (List.ofFn a)) μ
      ≤ ∑ a : Fin n → Bool, piFin (fun _ : Fin n => coin) a *
          secretaryExpectedReward (stopOfCoins τ (List.ofFn b)) μ :=
        Finset.sum_le_sum fun a _ => by gcongr; exact hmax a (Finset.mem_univ a)
    _ = (∑ a : Fin n → Bool, piFin (fun _ : Fin n => coin) a) *
          secretaryExpectedReward (stopOfCoins τ (List.ofFn b)) μ := by
        rw [Finset.sum_mul]
    _ = secretaryExpectedReward (stopOfCoins τ (List.ofFn b)) μ := by
        have hsum1 : ∑ a : Fin n → Bool, piFin (fun _ : Fin n => coin) a = 1 := by
          rw [← tsum_fintype (L := SummationFilter.unconditional _)]
          exact (piFin (fun _ : Fin n => coin)).tsum_coe
        rw [hsum1, one_mul]

end Cslib.Probability.OptimalStopping.ProphetSecretary
