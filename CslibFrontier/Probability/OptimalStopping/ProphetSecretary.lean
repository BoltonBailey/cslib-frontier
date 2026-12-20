/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.ProphetIID
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Foundations.MeasureTheory.Integral.UnitInterval
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.OptimalStopping.ProphetSample
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.TailQuantile
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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
open Cslib.ForMathlib.MeasureTheory (integral_pow_mul_one_sub_pow)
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

/-! ### Permutation-averaged survival probability -/

/-- For `r ∈ [0, 1]` and `t ∈ [0, 1]`, `(1 - t) + t * r ≥ r ^ t` (weighted AM–GM). -/
private theorem rpow_le_one_sub_mul_one_sub {r t : ℝ} (hr0 : 0 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    r ^ t ≤ 1 - t * (1 - r) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - t by linarith) ht0
    (show (0 : ℝ) ≤ 1 by norm_num) hr0 (by linarith)
  simp only [Real.one_rpow, one_mul, mul_one] at h
  linarith

/-- Lower bound on `∫₀¹ ∏_{j ∈ U} (1 - t (1 - rⱼ)) dt` when `∏_{j ∈ U} rⱼ ≥ e⁻¹`. -/
private theorem one_sub_exp_neg_one_le_integral_prod {ι : Type*} (U : Finset ι) (r : ι → ℝ)
    (hr0 : ∀ j ∈ U, 0 < r j) (hprod : Real.exp (-1) ≤ ∏ j ∈ U, r j) :
    1 - Real.exp (-1) ≤ ∫ t in (0 : ℝ)..1, ∏ j ∈ U, (1 - t * (1 - r j)) := by
  have hint_exp : ∫ t in (0 : ℝ)..1, Real.exp (-t) = 1 - Real.exp (-1) := by
    rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp, neg_zero, Real.exp_zero]
  rw [← hint_exp]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht => ?_
  calc Real.exp (-t) = (Real.exp (-1)) ^ t := by
        rw [← Real.exp_mul]
        ring_nf
    _ ≤ (∏ j ∈ U, r j) ^ t := Real.rpow_le_rpow (Real.exp_pos _).le hprod ht.1
    _ = ∏ j ∈ U, (r j) ^ t := (Real.finsetProd_rpow U r (fun j hj => (hr0 j hj).le) t).symm
    _ ≤ ∏ j ∈ U, (1 - t * (1 - r j)) :=
        Finset.prod_le_prod₀ (fun j hj => Real.rpow_nonneg (hr0 j hj).le t)
          fun j hj => rpow_le_one_sub_mul_one_sub (hr0 j hj).le ht.1 ht.2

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
  have hUcard : U.card = n - 1 := by simp [U]
  have hprodU : Real.exp (-1) ≤ ∏ j ∈ U, r j := by
    refine hprod.trans ?_
    rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => (hr0 j).le) (hr1 i)
  have hpoly (t : ℝ) : ∏ j ∈ U, (1 - t * (1 - r j)) =
      ∑ S ∈ U.powerset, (∏ j ∈ S, r j) * (t ^ S.card * (1 - t) ^ (n - 1 - S.card)) := by
    rw [Finset.prod_congr rfl (fun j _ => show 1 - t * (1 - r j) = t * r j + (1 - t) by ring),
      Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), hUcard]
    ring
  have hexpand : ∫ t in (0 : ℝ)..1, ∏ j ∈ U, (1 - t * (1 - r j)) =
      ∑ S ∈ U.powerset,
        (((Nat.factorial S.card * Nat.factorial (n - 1 - S.card) : ℕ) : ℝ) /
          (Nat.factorial n : ℝ)) * ∏ j ∈ S, r j := by
    simp_rw [hpoly]
    rw [intervalIntegral.integral_finsetSum fun S _ =>
      Continuous.intervalIntegrable (by fun_prop) 0 1]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSle : S.card ≤ n - 1 := hUcard ▸ Finset.card_le_card (Finset.mem_powerset.mp hS)
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos i).ne'
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
      show S.card + (n - 1 - S.card) + 1 = n by omega, Nat.cast_mul]
    ring
  have hfiber : (∑ σ : Equiv.Perm (Fin n),
      ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j) =
      ∑ S ∈ U.powerset,
        ((Nat.factorial S.card * Nat.factorial (n - 1 - S.card) : ℕ) : ℝ) * ∏ j ∈ S, r j := by
    let f : Equiv.Perm (Fin n) → Finset (Fin n) :=
      fun σ => Finset.univ.filter fun j => σ.symm j < σ.symm i
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (f := fun σ => ∏ j ∈ f σ, r j) fun σ _ =>
      Finset.mem_powerset.mpr fun j hj => Finset.mem_erase.mpr
        ⟨fun h => lt_irrefl _ (h ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ _⟩]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hi)).1 rfl
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]),
      Finset.sum_const, nsmul_eq_mul, Equiv.Perm.card_filter_symm_lt_symm_eq hiS]
  refine (one_sub_exp_neg_one_le_integral_prod U r (fun j _ => hr0 j) hprodU).trans_eq ?_
  sum_ring [hfiber, hexpand]

/-! ### Existence of a single threshold with overall rejection probability `e⁻¹` -/

private theorem toReal_tieReject (τ : ℝ≥0) (coin : PMF Bool) (μ : PMF ℝ≥0) :
    ((withCoin coin μ).toOuterMeasure {o | tieAccept τ o = false}).toReal =
      1 - ((μ.toOuterMeasure (Set.Ioi τ)).toReal + (coin true).toReal * (μ τ).toReal) := by
  have hle := toOuterMeasure_le_one (withCoin coin μ) {o | tieAccept τ o = true}
  rw [toOuterMeasure_tieReject]
  rw [toOuterMeasure_tieAccept] at hle ⊢
  ennreal_to_real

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
  have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨τ, hgt, hge⟩ := PMF.exists_tail_quantile ν (q := ENNReal.ofReal (1 - Real.exp (-1)))
    (ENNReal.ofReal_pos.mpr (by linarith))
    (ENNReal.ofReal_le_one.mpr (by linarith [Real.exp_pos (-1)]))
  let g : ℝ → ℝ := fun p =>
    ∏ i : Fin n, (1 - (((μ i).toOuterMeasure (Set.Ioi τ)).toReal + p * (μ i τ).toReal))
  have hIio_eq (i : Fin n) :
      1 - (((μ i).toOuterMeasure (Set.Ioi τ)).toReal + (μ i τ).toReal) =
        ((μ i).toOuterMeasure (Set.Iio τ)).toReal := by
    have hIci := toOuterMeasure_Ici_eq_Ioi_add (μ i) τ
    ennreal_to_real at hIci
    rw [← Set.compl_Ici, Probability.PMF.toOuterMeasure_toReal_compl, hIci]
  have hν_prod (S : Set ℝ≥0) (hS : ∀ x : Fin n → ℝ≥0, finMax x ∈ S ↔ ∀ i, x i ∈ S) :
      (∏ i : Fin n, ((μ i).toOuterMeasure S).toReal) = (ν.toOuterMeasure S).toReal := by
    rw [← ENNReal.toReal_prod,
      ← Cslib.Probability.PMF.toOuterMeasure_piFin_forall μ (fun _ => S),
      show ν = (piFin μ).map finMax from rfl, PMF.toOuterMeasure_map_apply]
    congr 2
    ext x
    exact (hS x).symm
  have hg0 : Real.exp (-1) ≤ g 0 := by
    have h0 : g 0 = (ν.toOuterMeasure (Set.Iic τ)).toReal := by
      simpa only [g, zero_mul, add_zero, ← Set.compl_Ioi,
        Probability.PMF.toOuterMeasure_toReal_compl] using
        hν_prod (Set.Iic τ) fun x => by simp [finMax, Finset.sup'_le_iff]
    rw [h0, ← Set.compl_Ioi, Probability.PMF.toOuterMeasure_toReal_compl]
    ennreal_to_real at hgt
    linarith
  have hg1 : g 1 ≤ Real.exp (-1) := by
    have h1 : g 1 = (ν.toOuterMeasure (Set.Iio τ)).toReal := by
      simpa only [g, one_mul, hIio_eq] using
        hν_prod (Set.Iio τ) fun x => by simp [finMax, Finset.sup'_lt_iff]
    rw [h1, ← Set.compl_Ici, Probability.PMF.toOuterMeasure_toReal_compl]
    ennreal_to_real at hge
    linarith
  obtain ⟨p, ⟨hp0, hp1⟩, hgp⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    (Continuous.continuousOn (by fun_prop)) ⟨hg1, hg0⟩
  refine ⟨τ, coin ⟨p, hp0, hp1⟩, ?_⟩
  ennreal_to_real
  simpa [g, toReal_tieReject, coin_apply_toReal] using hgp

/-! ### Exact decomposition of `tieExpectedReward` for non-identical laws -/

private theorem prod_filter_lt_succ {m : ℕ} (g : Fin (m + 1) → ℝ≥0∞) (k : Fin m) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < k.succ), g j =
      g 0 * ∏ j ∈ Finset.univ.filter (fun j : Fin m => j < k), g j.succ := by
  have hfilt : (Finset.univ.filter fun j : Fin (m + 1) => j < k.succ) =
      insert 0 ((Finset.univ.filter fun j : Fin m => j < k).map
        ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext j
    refine Fin.cases (by simp [Fin.succ_pos]) (fun j' => by simp [Fin.succ_lt_succ_iff]) j
  rw [hfilt, Finset.prod_insert (by simp), Finset.prod_map]
  rfl

private theorem tieExpectedReward_ofFn (τ : ℝ≥0) (coin : PMF Bool) :
    ∀ {n : ℕ} (ν : Fin n → PMF ℝ≥0),
      tieExpectedReward τ coin (List.ofFn ν) =
        ∑ k : Fin n,
          (∏ m ∈ Finset.univ.filter (fun m : Fin n => m < k),
            (withCoin coin (ν m)).toOuterMeasure {o | tieAccept τ o = false}) *
          ((τ : ℝ≥0∞) * (withCoin coin (ν k)).toOuterMeasure {o | tieAccept τ o = true} +
            ∑' x, ν k x * ((x - τ : ℝ≥0) : ℝ≥0∞))
  | 0, _ => by simp [tieExpectedReward_eq, payoff_nil]
  | n + 1, ν => by
      rw [List.ofFn_succ, tieExpectedReward_cons, tieExpectedReward_ofFn τ coin (fun i => ν i.succ),
        Fin.sum_univ_succ, tsum_withCoin_mul_ite_tieAccept]
      congr 1
      · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← prod_filter_lt_succ
          (fun m : Fin (n + 1) =>
            (withCoin coin (ν m)).toOuterMeasure {o | tieAccept τ o = false}) k]

private theorem sum_before_prod_mul_accept_id :
    ∀ {m : ℕ} (f g : Fin m → ℝ≥0∞), (∀ j, f j + g j = 1) →
      (∑ k : Fin m, (∏ j ∈ Finset.univ.filter (fun j : Fin m => j < k), g j) * f k) +
        ∏ j : Fin m, g j = 1
  | 0, _, _, _ => by simp
  | m + 1, f, g, hfg => by
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.not_lt_zero, Finset.filter_false, Finset.prod_empty, one_mul]
      have hrest :
          ∑ k : Fin m, (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < k.succ), g j) *
              f k.succ =
          g 0 * ∑ k : Fin m, (∏ j ∈ Finset.univ.filter (fun j : Fin m => j < k), g j.succ) *
              f k.succ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [prod_filter_lt_succ g k, mul_assoc]
      rw [hrest, add_assoc, ← mul_add,
        sum_before_prod_mul_accept_id (fun j => f j.succ) (fun j => g j.succ)
          (fun j => hfg j.succ), mul_one, hfg 0]

private theorem sum_before_prod_mul_accept {n : ℕ} (q r : Fin n → ℝ≥0∞)
    (hqr : ∀ i, q i + r i = 1) (σ : Equiv.Perm (Fin n)) :
    (∑ k : Fin n, (∏ m ∈ Finset.univ.filter (fun m : Fin n => m < k), r (σ m)) * q (σ k)) +
      ∏ i : Fin n, r i = 1 := by
  rw [← Fintype.prod_equiv σ (fun j => r (σ j)) r fun _ => rfl]
  exact sum_before_prod_mul_accept_id (q ∘ σ) (r ∘ σ) fun j => hqr (σ j)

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
  have hr_pos (i : Fin n) : 0 < (r i).toReal := by
    refine ENNReal.toReal_pos (fun h0 => ?_) (toOuterMeasure_ne_top _ _)
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' <|
      hprod ▸ Finset.prod_eq_zero (Finset.mem_univ i) h0
  have hsplit (σ : Equiv.Perm (Fin n)) :
      tieExpectedReward τ coin (List.ofFn (μ ∘ σ)) =
        (τ : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-1)) +
          ∑ i : Fin n,
            (∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j) * B i := by
    rw [tieExpectedReward_ofFn]
    simp_rw [Function.comp_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [show ∑ k : Fin n,
          (∏ m ∈ Finset.univ.filter (fun m : Fin n => m < k), r (σ m)) * ((τ : ℝ≥0∞) * q (σ k)) =
          (τ : ℝ≥0∞) * ∑ k : Fin n,
            (∏ m ∈ Finset.univ.filter (fun m : Fin n => m < k), r (σ m)) * q (σ k) by sum_ring,
        ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
      congr 1
      exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top <| hprod ▸
        sum_before_prod_mul_accept q r
          (fun i => toOuterMeasure_tieAccept_add_reject τ coin (μ i)) σ
    · refine Fintype.sum_equiv σ _ _ fun k => congrArg (· * B (σ k)) <|
        Finset.prod_bij (fun m _ => σ m) (fun _ hm => by simpa using hm)
          (fun _ _ _ _ h => σ.injective h)
          (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩) (fun _ _ => rfl)
  have hsec : secretaryTieExpectedReward τ coin μ =
      (τ : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-1)) +
        ∑ i : Fin n,
          (∑ σ : Equiv.Perm (Fin n),
            uniformOfFintype (Equiv.Perm (Fin n)) σ *
              ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j) * B i := by
    rw [secretaryTieExpectedReward]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_mul, ← tsum_fintype (L := SummationFilter.unconditional _),
        (uniformOfFintype (Equiv.Perm (Fin n))).tsum_coe, one_mul]
    · sum_ring
  have hsurv (i : Fin n) :
      ENNReal.ofReal (1 - Real.exp (-1)) ≤
        ∑ σ : Equiv.Perm (Fin n),
          uniformOfFintype (Equiv.Perm (Fin n)) σ *
            ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm i), r j := by
    simp_rw [uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]
    ennreal_to_real
    simp_rw [← Finset.mul_sum, ← div_eq_inv_mul]
    exact one_sub_exp_neg_one_le_avg_before_prod i (fun j => (r j).toReal) hr_pos
      (fun j => by ennreal_to_real using show r j ≤ 1 from toOuterMeasure_le_one _ _)
      (by ennreal_to_real using hprod.ge)
  have hmax : expectedMax (List.ofFn μ) ≤ (τ : ℝ≥0∞) + ∑ i : Fin n, B i := by
    simpa [B, List.map_ofFn, List.sum_ofFn] using expectedMax_le_add_sum τ (List.ofFn μ)
  calc ENNReal.ofReal (1 - Real.exp (-1)) * expectedMax (List.ofFn μ)
      ≤ ENNReal.ofReal (1 - Real.exp (-1)) * ((τ : ℝ≥0∞) + ∑ i : Fin n, B i) := by gcongr
    _ = (τ : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-1)) +
          ∑ i : Fin n, ENNReal.ofReal (1 - Real.exp (-1)) * B i := by
          rw [mul_add, mul_comm _ (τ : ℝ≥0∞), Finset.mul_sum]
    _ ≤ secretaryTieExpectedReward τ coin μ := by
          rw [hsec]
          gcongr with i _
          exact hsurv i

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
  rw [← Equiv.tsum_eq e, tsum_prod', tsum_fintype (L := SummationFilter.unconditional _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [expectedReward, Prophet.tsum_jointLaw_ofFn_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  have hpi : piFin (withCoin coin ∘ ν) (e (b, v)) =
      piFin (fun _ : Fin n => coin) b * piFin ν v := by
    simp [e, Finset.prod_mul_distrib, mul_comm]
  rw [hpi, mul_assoc]
  exact congrArg _ (congrArg _ (payoff_stopOfCoins_ofFn τ [] [] [] rfl v b).symm)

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
    sum_ring [secretaryTieExpectedReward, tieExpectedReward_ofFn_eq_sum_coins,
      secretaryExpectedReward]
  obtain ⟨b, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → Bool))
    (fun b => secretaryExpectedReward (stopOfCoins τ (List.ofFn b)) μ) Finset.univ_nonempty
  refine ⟨stopOfCoins τ (List.ofFn b), h.trans ?_⟩
  rw [havg, ← tsum_fintype (L := SummationFilter.unconditional _)]
  exact tsum_mul_le_of_forall_le _ fun a => hmax a (Finset.mem_univ a)

end Cslib.Probability.OptimalStopping.ProphetSecretary
