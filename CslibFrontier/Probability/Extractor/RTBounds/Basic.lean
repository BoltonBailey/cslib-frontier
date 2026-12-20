/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Density
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Foundations.Data.Finset.PaleyZygmund
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Discrete Bernoulli, KL, and binomial bounds for Radhakrishnan–Ta-Shma

Supporting discrete probability and binomial estimates for Radhakrishnan–Ta-Shma
lower bounds [RadhakrishnanTaShma2000]:

* Expectation and variance of weighted `bitVal` sums under independent biased coins
  (`sum_pi_coin_bitVal_mean`, `sum_pi_coin_bitVal_var`), via
  `Cslib.Probability.PMF.sum_pi_mul_sum` and `Cslib.Probability.PMF.sum_pi_mul_sum_sq_of_mean_zero`.
* KL upper bound for coordinate-tilted fair coins (`kl_pi_coin_uniform`), via
  `Cslib.Probability.PMF.sum_mul_log_div_pi`.
* Symmetrized Bernoulli Khintchine lower bound (`symmetrize_bernoulli_khintchine`), via
  `Cslib.BitString.sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq`, and heavy/light square-root
  lower bound (`heavy_light_sqrt_lower`).
* Exponential and power upper bounds on the hypergeometric binomial ratio `C(M, t) / C(M - D, t)`
  (`choose_div_choose_le_exp`, `choose_div_choose_odd_le_exp`, `choose_div_choose_le_pow_of_sub`).
* Biased-coin under-half-mean Chernoff tail (`bernoulli_card_lt_half_mean_prob`), Rademacher
  fourth-moment Paley–Zygmund lower tail (`rademacher_one_sided_tail_ge`), and subset-bounded
  sign-split `ℓ₁` bound (`sum_abs_le_three_mul_of_subset_sum_le`).

## Main definitions

* `Cslib.Probability.RTBounds.halfMeanCoin`: Bernoulli parameter `2 * K / |Input|`.

## Main results

* `Cslib.Probability.RTBounds.sum_pi_coin_bitVal_mean`,
  `Cslib.Probability.RTBounds.sum_pi_coin_bitVal_var`,
  `Cslib.Probability.RTBounds.halfMeanCoin_mul_card`,
  `Cslib.Probability.RTBounds.bernoulli_card_lt_half_mean_prob`: biased-coin expectation,
  variance, and under-half-mean subset tail.
* `Cslib.Probability.RTBounds.kl_pi_coin_uniform`: tilted-coin KL divergence upper bound.
* `Cslib.Probability.RTBounds.rademacher_one_sided_tail_ge`: Rademacher fourth-moment
  Paley–Zygmund one-sided tail bound.
* `Cslib.Probability.RTBounds.sum_abs_le_three_mul_of_subset_sum_le`: `ℓ₁` bound from
  bounded large-subset sums.
* `Cslib.Probability.RTBounds.symmetrize_bernoulli_khintchine`,
  `Cslib.Probability.RTBounds.heavy_light_sqrt_lower`: Bernoulli deviation lower bounds.
* `Cslib.Probability.RTBounds.choose_div_choose_le_exp`,
  `Cslib.Probability.RTBounds.choose_div_choose_odd_le_exp`,
  `Cslib.Probability.RTBounds.choose_div_choose_le_pow_of_sub`: exponential and power bounds on
  `C(M, t) / C(M - D, t)`.

## References

* [J. Radhakrishnan, A. Ta-Shma, *Bounds for Dispersers, Extractors, and Depth-Two
  Superconcentrators*, SIAM J. Discrete Math. 13(1), 2–24, 2000][RadhakrishnanTaShma2000]
-/

public section

namespace Cslib.Probability.RTBounds

open Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators

section ProductBernoulli

/-- Mean of a weighted sum of `bitVal` indicators under `PMF.pi fun _ => PMF.coin q`. -/
lemma sum_pi_coin_bitVal_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * bitVal ℝ (x i)) =
      (q : ℝ) * ∑ i, w i := by
  rw [sum_pi_mul_sum (fun _ => PMF.coin q) (fun i b => w i * bitVal ℝ b), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [PMF.coin_apply_toReal]

/-- Variance of a weighted sum of `bitVal` indicators under `PMF.pi fun _ => PMF.coin q`. -/
lemma sum_pi_coin_bitVal_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * (bitVal ℝ (x i) - (q : ℝ))) ^ 2 =
      (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
  rw [sum_pi_mul_sum_sq_of_mean_zero (fun _ => PMF.coin q)
      (fun i b => w i * (bitVal ℝ b - (q : ℝ))) fun i => by
        simp only [Fintype.sum_bool, PMF.coin_apply_toReal, bitVal_true, bitVal_false,
          Bool.false_eq_true, ↓reduceIte]
        ring,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, PMF.coin_apply_toReal, bitVal_true, bitVal_false,
    Bool.false_eq_true, ↓reduceIte]
  ring

private lemma sum_pi_coin_unique_hit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (H : Finset ι) {i : ι} (hiH : i ∈ H) :
    ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) =
      (q : ℝ) * (1 - (q : ℝ)) ^ (H.card - 1) := by
  let g : ι → Bool → ℝ := fun j b =>
    if j = i then bitVal ℝ b else if j ∈ H then bitVal ℝ (!b) else 1
  have hind (z : ι → Bool) :
      (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) = ∏ j, g j (z j) := by
    rw [← Finset.prod_subset (Finset.subset_univ H) fun j _ hj => by
          simp [g, hj, show j ≠ i from fun h => hj (h ▸ hiH)],
      ← Finset.mul_prod_erase H _ hiH, Finset.prod_congr rfl fun j hj => show
        g j (z j) = if z j = false then (1 : ℝ) else 0 from by
          cases z j <;> simp [g, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hj).2],
      Finset.prod_boole]
    cases z i <;> simp [g]
  simp_rw [hind, sum_pi_mul_prod]
  rw [← Finset.prod_subset (Finset.subset_univ H) fun j _ hj => by
        simp [g, hj, show j ≠ i from fun h => hj (h ▸ hiH), PMF.coin_apply_toReal],
    ← Finset.mul_prod_erase H _ hiH, Finset.prod_congr rfl fun j hj => show
      ∑ b : Bool, (PMF.coin q b).toReal * g j b = 1 - (q : ℝ) from by
        simp [g, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hj).2, PMF.coin_apply_toReal],
    Finset.prod_const, Finset.card_erase_of_mem hiH]
  simp [g, PMF.coin_apply_toReal]

end ProductBernoulli

section CoinKL

/-- KL divergence of a product of `S`-tilted `Bern(1/2 - δ)` coins against uniform is at most
`4 * |S| * δ ^ 2`. -/
lemma kl_pi_coin_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    let q : ι → unitInterval := fun i =>
      ⟨if i ∈ S then 1 / 2 - δ else 1 / 2, by
        have ⟨_, _⟩ := abs_le.mp hδ
        split_ifs <;> constructor <;> linarith⟩
    ∑ r : ι → Bool, ((PMF.pi fun i => PMF.coin (q i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (q i)) r).toReal /
          ((PMF.uniformOfFintype (ι → Bool)) r).toReal) ≤
      4 * S.card * δ ^ 2 := by
  intro q
  rw [← pi_uniformOfFintype, sum_mul_log_div_pi fun _ b _ => by simp [PMF.uniformOfFintype]]
  have ⟨hδ_lo, hδ_hi⟩ := abs_le.mp hδ
  have hlog {t : ℝ} (ht : 0 ≤ t) : t * Real.log (2 * t) ≤ t * (2 * t - 1) := by
    rcases ht.eq_or_lt with rfl | hpos
    · simp
    · gcongr
      exact Real.log_le_sub_one_of_pos (by positivity)
  refine (Finset.sum_le_sum (g := fun i => if i ∈ S then 4 * δ ^ 2 else 0)
      fun i _ => ?_).trans_eq ?_
  · by_cases hi : i ∈ S
    · simp only [Fintype.sum_bool, hi, ↓reduceIte, PMF.coin_apply_toReal,
        PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, Bool.false_eq_true, div_inv_eq_mul, mul_comm _ (2 : ℝ), q]
      linarith [hlog (show 0 ≤ 1 / 2 - δ by linarith), hlog (show 0 ≤ 1 - (1 / 2 - δ) by linarith)]
    · simp only [Fintype.sum_bool, hi, ↓reduceIte, PMF.coin_apply_toReal,
        PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, Bool.false_eq_true, q]
      norm_num
  · simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring

end CoinKL

section SymmetrizationAndKhintchine

private lemma coin_bind_xor (q : unitInterval) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    ((PMF.coin q).bind fun a => (PMF.coin q).map fun b => xor a b) = PMF.coin q2 := by
  intro q2
  ext c
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ c) (PMF.apply_ne_top _ c),
    bind_apply_toReal]
  simp_rw [map_apply_toReal, Fintype.sum_bool]
  cases c <;> simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, PMF.coin_apply_toReal, q2] <;> ring

private lemma sum_pi_xor_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (F : (ι → Bool) → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal * F (fun i => xor (x i) (y i)) =
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal * F z := by
  intro q2
  have hpi : (PMF.pi fun _ : ι => PMF.coin q2) =
      (PMF.pi fun _ : ι => PMF.coin q).bind fun x =>
        (PMF.pi fun _ : ι => PMF.coin q).map fun y i => xor (x i) (y i) := by
    have hcb : PMF.coin q2 = (PMF.coin q).bind fun a => (PMF.coin q).map (xor a) :=
      (coin_bind_xor q).symm
    simp_rw [hcb, pi_bind, pi_map]
  rw [hpi, sum_bind_mul]
  simp_rw [sum_map_mul, Finset.mul_sum, mul_assoc]

private lemma paired_bernoulli_sign_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) (r : ι → Bool) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| =
      ∑ x : ι → Bool, ∑ y : ι → Bool, (π x).toReal * (π y).toReal *
        |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)| := by
  intro π
  let sw : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) := fun p =>
    (fun i => if r i then p.2 i else p.1 i, fun i => if r i then p.1 i else p.2 i)
  have hinv : Function.Involutive sw := fun ⟨x, y⟩ => by
    ext i <;> cases hr : r i <;> simp [sw, hr]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  change (π (sw (x, y)).1).toReal * (π (sw (x, y)).2).toReal *
      |∑ i, c i * (bitVal ℝ ((sw (x, y)).1 i) - bitVal ℝ ((sw (x, y)).2 i))| = _
  congr 1
  · simp only [π, PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by cases hr : r i <;> simp [sw, hr, mul_comm]
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by
      cases hr : r i <;>
        simp only [sw, hr, Bool.false_eq_true, ↓reduceIte, signVal_true, signVal_false] <;>
        ring

private lemma paired_bernoulli_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| ≤
      2 * ∑ x : ι → Bool, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := by
  intro π
  calc ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))|
      ≤ ∑ x, ∑ y, (π x).toReal * (π y).toReal *
          (|∑ i, c i * bitVal ℝ (x i)| + |∑ i, c i * bitVal ℝ (y i)|) := by
        gcongr with x _ y _
        simpa only [mul_sub, Finset.sum_sub_distrib] using
          abs_sub (∑ i, c i * bitVal ℝ (x i)) (∑ i, c i * bitVal ℝ (y i))
    _ = 2 * ∑ x, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_toReal, one_mul, two_mul]

private lemma paired_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    (1 / Real.sqrt 2) *
        ∑ x : ι → Bool, ∑ y : ι → Bool, (π x).toReal * (π y).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))) ≤
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| := by
  intro π
  have havg : ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| =
      ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        𝔼 r : ι → Bool, |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)| := by
    rw [← Fintype.expect_const (ι := ι → Bool) (∑ x, ∑ y, _),
      Finset.expect_congr rfl fun r _ => paired_bernoulli_sign_inv q c r]
    simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
    rfl
  rw [havg]
  simp_rw [Finset.mul_sum, mul_left_comm (1 / Real.sqrt 2)]
  gcongr with x _ y _
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm _ (Real.sqrt 2)]
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ => abs_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq_eq : ∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)) =
      ∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by cases x i <;> cases y i <;> simp
  rw [hsq_eq]
  exact sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq
    (fun i => c i * (bitVal ℝ (x i) - bitVal ℝ (y i)))

/-- **Symmetrization + Khintchine** for i.i.d. Bernoulli sums:
`E[|∑ c_i I_i|] ≥ (1 / (2 √2)) E_{B ~ Bern(2q(1-q))}[√(∑ c_i^2 B_i)]`. -/
lemma symmetrize_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    (1 / (2 * Real.sqrt 2)) *
        ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (z i)) ≤
      ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        |∑ i, c i * bitVal ℝ (x i)| := by
  intro q2
  rw [← sum_pi_xor_pushforward q,
    show (1 / (2 * Real.sqrt 2)) = (1 / Real.sqrt 2) / 2 by ring, div_mul_eq_mul_div]
  linarith [paired_bernoulli_triangle q c, paired_bernoulli_khintchine q c]

end SymmetrizationAndKhintchine

section HeavyLightSqrt

private lemma bitVal_nonneg (b : Bool) : (0 : ℝ) ≤ bitVal ℝ b := by
  cases b <;> simp

private lemma sum_sq_cube_le_sum_sq_mul_fourth {α : Type*} [Fintype α] (p : PMF α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, (p a).toReal * f a ^ 2) ^ 3 ≤
      (∑ a, (p a).toReal * f a) ^ 2 * (∑ a, (p a).toReal * f a ^ 4) := by
  have h1 : (∑ a, (p a).toReal * f a ^ 2) ^ 2 ≤
      (∑ a, (p a).toReal * f a) * (∑ a, (p a).toReal * f a ^ 3) := by
    have hsq (a : α) : Real.sqrt (f a) * Real.sqrt (f a) = f a := Real.mul_self_sqrt (hf a)
    have h := PMF.inner_sq_le p (fun a => Real.sqrt (f a)) (fun a => f a * Real.sqrt (f a))
    simp only [PMF.inner] at h
    have he1 (a : α) : Real.sqrt (f a) * (f a * Real.sqrt (f a)) = f a ^ 2 := by
      linear_combination f a * hsq a
    have he3 (a : α) : f a * Real.sqrt (f a) * (f a * Real.sqrt (f a)) = f a ^ 3 := by
      linear_combination f a ^ 2 * hsq a
    simpa only [he1, he3, hsq] using h
  set m2 := ∑ a, (p a).toReal * f a ^ 2
  rcases (by positivity : 0 ≤ m2).eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]
    positivity
  · have h2 : (∑ a, (p a).toReal * f a ^ 3) ^ 2 ≤ m2 * ∑ a, (p a).toReal * f a ^ 4 := by
      have h := PMF.inner_sq_le p f (fun a => f a ^ 2)
      simp only [PMF.inner, show ∀ x : ℝ, x * x ^ 2 = x ^ 3 from fun _ => by ring,
        show ∀ x : ℝ, x * x = x ^ 2 from fun _ => by ring, ← pow_mul] at h
      exact h
    refine le_of_mul_le_mul_right (a := m2) ?_ hpos
    calc m2 ^ 3 * m2 = (m2 ^ 2) ^ 2 := by ring
      _ ≤ ((∑ a, (p a).toReal * f a) * (∑ a, (p a).toReal * f a ^ 3)) ^ 2 := by gcongr
      _ = (∑ a, (p a).toReal * f a) ^ 2 * (∑ a, (p a).toReal * f a ^ 3) ^ 2 := by ring
      _ ≤ (∑ a, (p a).toReal * f a) ^ 2 * (m2 * ∑ a, (p a).toReal * f a ^ 4) := by gcongr
      _ = (∑ a, (p a).toReal * f a) ^ 2 * (∑ a, (p a).toReal * f a ^ 4) * m2 := by ring

private lemma heavy_sparse_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (H : Finset ι) (z : ι → Bool) :
    ∑ i ∈ H, (d i : ℝ) * (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) ≤
      Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) := by
  by_cases hex : ∃ i ∈ H, z i = true ∧ ∀ j ∈ H.erase i, z j = false
  · obtain ⟨i₀, hi₀H, hzi₀, hrest⟩ := hex
    rw [Finset.sum_eq_single i₀ (fun j hjH hji₀ => by
          simp [hrest j (Finset.mem_erase.mpr ⟨hji₀, hjH⟩)])
        (fun hni => absurd hi₀H hni),
      ite_eq_left ⟨hzi₀, hrest⟩, mul_one]
    refine Real.le_sqrt_of_sq_le ?_
    simpa only [bitVal_true, hzi₀, mul_one] using
      Finset.single_le_sum (f := fun j => (d j : ℝ) ^ 2 * bitVal ℝ (z j))
        (fun j _ => mul_nonneg (sq_nonneg _) (bitVal_nonneg _)) (Finset.mem_univ i₀)
  · rw [Finset.sum_eq_zero fun i hiH => by
      rw [ite_eq_right fun h => hex ⟨i, hiH, h⟩, mul_zero]]
    positivity

private lemma heavy_sqrt_lower_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hH_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ)),
        (q : ℝ) * (d i : ℝ))
    (hqH : (q : ℝ) *
      (Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))).card <
      1 / 2) :
    (1 / 4 : ℝ) * (∑ i, (q : ℝ) * (d i : ℝ)) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set H := Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))
  have hber : (1 / 2 : ℝ) ≤ (1 - (q : ℝ)) ^ (H.card - 1) := by
    have h1 := one_add_mul_le_pow (a := -(q : ℝ)) (by linarith [q.property.2]) (H.card - 1)
    rw [← sub_eq_add_neg] at h1
    cast_nlinarith [q.property.1, Nat.sub_le H.card 1]
  have hq0 : (0 : ℝ) ≤ q := q.property.1
  calc (1 / 4 : ℝ) * (∑ i, (q : ℝ) * (d i : ℝ))
      ≤ (1 / 2 : ℝ) * ∑ i ∈ H, (q : ℝ) * (d i : ℝ) := by linarith
    _ ≤ (1 - (q : ℝ)) ^ (H.card - 1) * ∑ i ∈ H, (q : ℝ) * (d i : ℝ) := by gcongr
    _ = ∑ i ∈ H, (d i : ℝ) * ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
          (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [sum_pi_coin_unique_hit q H hi]
        ring
    _ = ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
          ∑ i ∈ H, (d i : ℝ) *
            (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) := by sum_ring
    _ ≤ _ := by
        gcongr with z _
        exact heavy_sparse_pointwise d H z

private lemma min_weight_second_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) {s : ℝ} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ s) :
    let μ := PMF.pi fun _ : ι => PMF.coin q
    let W : (ι → Bool) → ℝ := fun z => ∑ i, w i * bitVal ℝ (z i)
    let E := ∑ z, (μ z).toReal * W z
    ∑ z, (μ z).toReal * (W z) ^ 2 ≤ E ^ 2 + s * E := by
  intro μ W E
  have hE_eq : E = (q : ℝ) * ∑ i, w i := sum_pi_coin_bitVal_mean q w
  have hVar : ∑ z, (μ z).toReal * (W z - E) ^ 2 = (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
    simp_rw [show ∀ z, W z - E = ∑ i, w i * (bitVal ℝ (z i) - (q : ℝ)) from fun z => by
      sum_ring [W, hE_eq]]
    exact sum_pi_coin_bitVal_var q w
  have hq0 : (0 : ℝ) ≤ q := q.property.1
  have hw2 : (q : ℝ) * ∑ i, (w i) ^ 2 ≤ s * E := by
    rw [hE_eq, mul_left_comm]
    gcongr
    rw [Finset.mul_sum]
    gcongr with i _
    nlinarith [hw i]
  have h1 : (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 ≤ (q : ℝ) * ∑ i, (w i) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (q : ℝ)) (show 0 ≤ ∑ i, (w i) ^ 2 by positivity)]
  have hexp := PMF.variance_eq_expect_sq_sub_sq μ W
  dsimp only [PMF.variance, PMF.expect] at hexp
  linarith

private lemma min_weight_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) (hs_pos : 0 < ∑ i, (q : ℝ) * (d i : ℝ))
    (hE_ge : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      (q : ℝ) * ∑ i, min ((d i : ℝ) ^ 2) (∑ j, (q : ℝ) * (d j : ℝ))) :
    (1 / 4 : ℝ) * Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ)) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set μ := PMF.pi fun _ : ι => PMF.coin q
  let w : ι → ℝ := fun i => min ((d i : ℝ) ^ 2) s
  let W : (ι → Bool) → ℝ := fun z => ∑ i, w i * bitVal ℝ (z i)
  have hw (i : ι) : 0 ≤ w i ∧ w i ≤ s := ⟨le_min (sq_nonneg _) hs_pos.le, min_le_right _ _⟩
  have hW_nn (z : ι → Bool) : 0 ≤ W z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).1 (bitVal_nonneg _)
  set E := ∑ z, (μ z).toReal * W z
  have hE_eq : E = (q : ℝ) * ∑ i, w i := sum_pi_coin_bitVal_mean q w
  have hE2_le : ∑ z, (μ z).toReal * (W z) ^ 2 ≤ 3 * E ^ 2 := by
    have := min_weight_second_moment_le q w hw
    nlinarith [hE_ge, hE_eq]
  have hcs := sum_sq_cube_le_sum_sq_mul_fourth μ (fun z => Real.sqrt (W z)) fun _ =>
    Real.sqrt_nonneg _
  simp_rw [Real.sq_sqrt (hW_nn _), show ∀ z, Real.sqrt (W z) ^ 4 = (W z) ^ 2 from fun z => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hW_nn z)]] at hcs
  set A := ∑ z, (μ z).toReal * Real.sqrt (W z)
  have hA_ge : (1 / 4 : ℝ) * Real.sqrt s ≤ A := by
    have hA2 : E ≤ 3 * A ^ 2 :=
      le_of_mul_le_mul_right (by nlinarith [hcs, hE2_le] : E * E ^ 2 ≤ 3 * A ^ 2 * E ^ 2)
        (sq_pos_of_pos (by linarith : 0 < E))
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt hs_pos.le]
    linarith [hE_eq]
  refine hA_ge.trans ?_
  dsimp only [A, W, w]
  gcongr with z _ i _
  · exact bitVal_nonneg _
  · exact min_le_left _ _

/-- **Heavy/light square-root lower bound** for integer-weighted i.i.d. Bernoulli sums:
`E[√(∑ d_i^2 B_i)] ≥ (1 / 4) * min s (√s)` where `s = ∑ q * d_i`. -/
lemma heavy_light_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  have hq0 : (0 : ℝ) ≤ q := q.property.1
  rcases (by positivity : 0 ≤ s).eq_or_lt with h0 | hs_pos
  · rw [← h0, Real.sqrt_zero, min_self, mul_zero]
    positivity
  · set H := Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))
    set L := Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s)
    have hsplit : (∑ i ∈ H, (q : ℝ) * (d i : ℝ)) + (∑ i ∈ L, (q : ℝ) * (d i : ℝ)) = s := by
      simpa only [not_lt] using Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => Real.sqrt s < (d i : ℝ)) (fun i => (q : ℝ) * (d i : ℝ))
    by_cases hsparse : s / 2 ≤ ∑ i ∈ H, (q : ℝ) * (d i : ℝ) ∧ (q : ℝ) * H.card < 1 / 2
    · grw [min_le_left]
      exact heavy_sqrt_lower_sparse q d hsparse.1 hsparse.2
    · grw [min_le_right]
      refine min_weight_sqrt_lower q d hs_pos ?_
      have hmin_nn (i : ι) : 0 ≤ (q : ℝ) * min ((d i : ℝ) ^ 2) s :=
        mul_nonneg hq0 (le_min (sq_nonneg _) hs_pos.le)
      rw [Finset.mul_sum]
      by_cases hqH : (1 / 2 : ℝ) ≤ (q : ℝ) * H.card
      · refine (?_ : s / 2 ≤ ∑ i ∈ H, (q : ℝ) * min ((d i : ℝ) ^ 2) s).trans
          (Finset.sum_le_univ_sum_of_nonneg hmin_nn)
        calc s / 2 ≤ ∑ _i ∈ H, (q : ℝ) * s := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              nlinarith
          _ ≤ ∑ i ∈ H, (q : ℝ) * min ((d i : ℝ) ^ 2) s := by
              gcongr with i hi
              exact le_min (by nlinarith [Real.sqrt_nonneg s, Real.sq_sqrt hs_pos.le,
                (Finset.mem_filter.mp hi).2]) le_rfl
      · refine (?_ : s / 2 ≤ ∑ i ∈ L, (q : ℝ) * min ((d i : ℝ) ^ 2) s).trans
          (Finset.sum_le_univ_sum_of_nonneg hmin_nn)
        calc s / 2 ≤ ∑ i ∈ L, (q : ℝ) * (d i : ℝ) := by
              have : ¬ s / 2 ≤ ∑ i ∈ H, (q : ℝ) * (d i : ℝ) := fun h => hsparse ⟨h, not_le.mp hqH⟩
              linarith
          _ ≤ ∑ i ∈ L, (q : ℝ) * min ((d i : ℝ) ^ 2) s := by
              gcongr with i hi
              have hd2 : (d i : ℝ) ≤ (d i : ℝ) ^ 2 := by
                simpa only [sq, Nat.cast_mul] using
                  (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self (d i))
              exact le_min hd2 (by nlinarith [Real.sq_sqrt hs_pos.le,
                (Finset.mem_filter.mp hi).2, Nat.cast_nonneg (α := ℝ) (d i)])

end HeavyLightSqrt

section BinomialRatio

/-- Ratio of binomial coefficients bounded exponentially under `2 * D ≤ M` and `2 * t ≤ M`. -/
lemma choose_div_choose_le_exp {M D t : ℕ} (hDM : 2 * D ≤ M) (htM : 2 * t ≤ M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤
      Real.exp (16 * (D : ℝ) * t / M) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hMposR : (0 : ℝ) < M := by cast_linarith
  by_cases hsmall : 4 * (D + t) ≤ 3 * M
  · have hden_pos : (0 : ℝ) < ((M - D + 1 - t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < M - D + 1 - t)
    have hden_ch : (0 : ℝ) < (M - D).choose t := by exact_mod_cast Nat.choose_pos (by omega)
    calc (M.choose t : ℝ) / ((M - D).choose t : ℝ)
        ≤ (((M + 1 - t : ℕ) : ℝ) / ((M - D + 1 - t : ℕ) : ℝ)) ^ t := by
          rw [div_pow, div_le_div_iff₀ hden_ch (by positivity)]
          exact_mod_cast (by simpa only [mul_comm] using
            Nat.pow_mul_choose_le_choose_mul_pow (Nat.sub_le M D) (s := t) :
              M.choose t * (M - D + 1 - t) ^ t ≤ (M + 1 - t) ^ t * (M - D).choose t)
      _ ≤ Real.exp (4 * (D : ℝ) / M) ^ t := by
          gcongr
          refine le_trans ?_ (Real.add_one_le_exp (4 * (D : ℝ) / M))
          rw [div_add_one hMposR.ne', div_le_div_iff₀ hden_pos hMposR]
          cast_nlinarith [show (M - D + 1 - t) + D = M + 1 - t by omega,
            show M ≤ 4 * (M - D + 1 - t) by omega]
      _ = Real.exp (4 * (D : ℝ) * t / M) := by real_log
      _ ≤ Real.exp (16 * (D : ℝ) * t / M) := by
          gcongr
          norm_num
  · calc (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ)
        ≤ (Nat.choose M t : ℝ) / 1 := by
          gcongr
          exact_mod_cast Nat.choose_pos (by omega : t ≤ M - D)
      _ ≤ (2 : ℝ) ^ M := (div_one _).trans_le (by exact_mod_cast Nat.choose_le_two_pow M t)
      _ ≤ (Real.exp 1) ^ M := by
          gcongr
          linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp M := by real_log
      _ ≤ Real.exp (16 * (D : ℝ) * t / M) := by
          gcongr
          rw [le_div_iff₀ hMposR]
          cast_nlinarith

/-- Step from `t - 1` to `t` for the hypergeometric ratio `C(M, t) / C(M - D, t)` in the odd
half-range `2 * (t - 1) < M < 2 * t`, yielding `C(M, t) / C(M - D, t) ≤ exp (9 * D)`. -/
lemma choose_div_choose_odd_le_exp {M D t : ℕ} (hDM : 2 * D ≤ M)
    (ht_gt : M < 2 * t) (ht0_lt : 2 * (t - 1) < M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤ Real.exp (9 * (D : ℝ)) := by
  set d := t - 1
  have ht_eq : t = d + 1 := by omega
  have hsymM : Nat.choose M (d + 1) = Nat.choose M d := by
    rw [← Nat.choose_symm (by omega), show M - (d + 1) = d by omega]
  have hden0 : (0 : ℝ) < Nat.choose (M - D) d := by exact_mod_cast Nat.choose_pos (by omega)
  have hden1 : (0 : ℝ) < Nat.choose (M - D) (d + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hrem1 : (1 : ℝ) ≤ ((d + 1 - D : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1 - D)
  have hpas : ((M - D).choose d : ℝ) * ((d + 1 - D : ℕ) : ℝ) =
      ((M - D).choose (d + 1) : ℝ) * (d + 1) := by
    have h := Nat.choose_succ_right_eq (M - D) d
    rw [show M - D - d = d + 1 - D by omega] at h
    exact_mod_cast h.symm
  calc (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ)
      = ((d + 1 : ℝ) / ((d + 1 - D : ℕ) : ℝ)) *
          ((Nat.choose M d : ℝ) / (Nat.choose (M - D) d : ℝ)) := by
        rw [ht_eq, hsymM]
        have hrem0 : ((d + 1 - D : ℕ) : ℝ) ≠ 0 := by linarith
        field_simp
        linear_combination (Nat.choose M d : ℝ) * hpas
    _ ≤ Real.exp D * Real.exp (8 * D) := by
        gcongr
        · refine le_trans (b := (D : ℝ) + 1) ?_ (Real.add_one_le_exp (D : ℝ))
          rw [div_le_iff₀ (by linarith)]
          cast_nlinarith [show (d + 1 - D) + D = d + 1 by omega]
        · refine (choose_div_choose_le_exp hDM (by omega)).trans ?_
          gcongr
          rw [div_le_iff₀ (by cast_linarith)]
          cast_nlinarith [show 2 * d ≤ M by omega]
    _ = Real.exp (9 * (D : ℝ)) := by real_log

/-- Power upper bound on the hypergeometric ratio `C(M, t) / C(M - D, t)` via binomial symmetry
`C(M - D, t) * C(M, D) = C(M - t, D) * C(M, t)` and `Nat.pow_mul_choose_le_choose_mul_pow`
([RadhakrishnanTaShma2000, App. A, pp. 15–16]): for `D + t ≤ M`,
`C(M, t) / C(M - D, t) ≤ (M / (M - t + 1 - D)) ^ D`. -/
lemma choose_div_choose_le_pow_of_sub {M D t : ℕ} (hDtM : D + t ≤ M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤
      ((M : ℝ) / ((M - t + 1 - D : ℕ) : ℝ)) ^ D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp only [Nat.sub_zero, pow_zero]
    exact div_self_le_one _
  · have h1 := Nat.choose_mul (n := M) (k := t + D) (s := t) (Nat.le_add_right t D)
    have h2 := Nat.choose_mul (n := M) (k := t + D) (s := D) (Nat.le_add_left D t)
    rw [Nat.add_sub_cancel_left] at h1
    rw [Nat.add_sub_cancel, ← Nat.choose_symm_add] at h2
    have hpow : (M - t + 1 - D) ^ D * M.choose D ≤ (M - t).choose D * M ^ D :=
      (Nat.pow_mul_choose_le_choose_mul_pow (Nat.sub_le M t)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) D))
    have hnat : (M - t + 1 - D) ^ D * M.choose t ≤ (M - D).choose t * M ^ D := by
      refine Nat.le_of_mul_le_mul_right (c := (M - t).choose D) ?_ (Nat.choose_pos (by omega))
      have hmul := Nat.mul_le_mul_right ((M - D).choose t) hpow
      rw [mul_assoc, h1.symm.trans h2]
      linarith
    have hden_ch : (0 : ℝ) < (M - D).choose t := by exact_mod_cast Nat.choose_pos (by omega)
    have hden_sub : (0 : ℝ) < ((M - t + 1 - D : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < M - t + 1 - D)
    rw [div_pow, div_le_div_iff₀ hden_ch (by positivity)]
    exact_mod_cast (by simpa only [mul_comm] using hnat :
      M.choose t * (M - t + 1 - D) ^ D ≤ M ^ D * (M - D).choose t)

end BinomialRatio

section DiscreteTailAndSubset

/-- Bernoulli probability `2 * K / |Input|` yielding expected subset size `2 * K` and
`p ≤ 1 / 2` when `4 * K ≤ |Input|`. -/
@[expose] noncomputable def halfMeanCoin (Input : Type*) [Fintype Input] {K : ℕ}
    (hK : 1 ≤ K) (hKN : 4 * K ≤ Fintype.card Input) : unitInterval :=
  ⟨(2 * (K : ℝ)) / Fintype.card Input,
    ⟨by positivity, (div_le_one (by cast_linarith)).mpr (by cast_linarith)⟩⟩

/-- Scaling identity `((halfMeanCoin Input hK hKN : ℝ) * |Input|) = 2 * K`. -/
lemma halfMeanCoin_mul_card {Input : Type*} [Fintype Input] {K : ℕ}
    (hK : 1 ≤ K) (hKN : 4 * K ≤ Fintype.card Input) :
    ((halfMeanCoin Input hK hKN : unitInterval) : ℝ) * Fintype.card Input = 2 * K :=
  div_mul_cancel₀ _ (by cast_linarith : (0 : ℝ) < Fintype.card Input).ne'

/-- Under `Bernoulli(2 * K / |Input|)^|Input|`, an exponential Chernoff (MGF at `t = log 2`)
bound controls the under-half-mean probability:
`Pr[#{x | f x = true} < K] ≤ (2 / Real.exp 1) ^ K`. -/
lemma bernoulli_card_lt_half_mean_prob (Input : Type*) [Fintype Input] [DecidableEq Input]
    {K : ℕ} (hK : 1 ≤ K) (hKN : 4 * K ≤ Fintype.card Input) :
    let p := halfMeanCoin Input hK hKN
    ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0) ≤
      (2 / Real.exp 1) ^ K := by
  intro p
  set π := PMF.pi fun _ : Input => PMF.coin p
  have hpN := halfMeanCoin_mul_card hK hKN
  let g : Input → Bool → ℝ := fun _ b => if b = true then 1 / 2 else 1
  calc ∑ f : Input → Bool, (π f).toReal *
          (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0)
      ≤ ∑ f : Input → Bool, (π f).toReal * ((2 : ℝ) ^ K * ∏ x : Input, g x (f x)) := by
        gcongr with f _
        rw [show ∏ x : Input, g x (f x) =
            (1 / 2 : ℝ) ^ (Finset.univ.filter fun x => f x = true).card by
          simp only [g, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]]
        split_ifs with hlt
        · rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) hlt.le
        · positivity
    _ = (2 : ℝ) ^ K * ∑ f : Input → Bool, (π f).toReal * ∏ x : Input, g x (f x) := by sum_ring
    _ ≤ (2 : ℝ) ^ K * Real.exp (-(K : ℝ)) := by
        gcongr
        rw [sum_pi_mul_prod, Finset.prod_congr rfl fun x _ => show
          ∑ b : Bool, (PMF.coin p b).toReal * g x b = 1 - (p : ℝ) / 2 by
            simp only [g, Fintype.sum_bool, PMF.coin_apply_toReal, Bool.false_eq_true, ↓reduceIte]
            ring,
          Finset.prod_const, Finset.card_univ]
        calc (1 - (p : ℝ) / 2) ^ Fintype.card Input
            ≤ Real.exp (-(p : ℝ) / 2) ^ Fintype.card Input := by
              gcongr
              · linarith [p.property.2]
              · linarith [Real.add_one_le_exp (-(p : ℝ) / 2)]
          _ = Real.exp (-(K : ℝ)) := by real_log
    _ = (2 / Real.exp 1) ^ K := by real_log

/-- For any real vector `w : α → ℝ` with `8 * ε ^ 2 ≤ ∑ y, w y ^ 2` (`0 < ε`), a uniformly random
sign vector `r : α → Bool` satisfies `2 * ε < ∑ y, w y * signVal (r y)` with probability at
least `1 / 24`. -/
lemma rademacher_one_sided_tail_ge {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hV : 8 * ε ^ 2 ≤ ∑ y : α, w y ^ 2) :
    (1 / 24 : ℝ) ≤
      (Finset.univ.filter fun r : α → Bool => 2 * ε < ∑ y : α, w y * signVal (r y)).dens := by
  let Y : (α → Bool) → ℝ := fun r => ∑ y, w y * signVal (r y)
  have hm2 : 𝔼 r : α → Bool, Y r ^ 2 = ∑ y, w y ^ 2 := expect_sq_sum_mul_signVal w
  have hpz := Fintype.sq_one_sub_sq_le_mul_dens_of_expect_pow_four_le
    (hm2.symm ▸ expect_sum_mul_signVal_pow_four_le w)
    (hm2 ▸ lt_of_lt_of_le (by positivity) hV) (t := 1 / Real.sqrt 2) (by positivity)
    (div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (by positivity))
  rw [hm2, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hpz
  set Gpos := Finset.univ.filter fun r : α → Bool => 2 * ε < Y r
  set Gneg := Finset.univ.filter fun r : α → Bool => Y r < -(2 * ε)
  have h2ε_le : 2 * ε ≤ 1 / Real.sqrt 2 * Real.sqrt (∑ y, w y ^ 2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hsub : Finset.univ.filter (fun r : α → Bool =>
      1 / Real.sqrt 2 * Real.sqrt (∑ y, w y ^ 2) < |Y r|) ⊆ Gpos ∪ Gneg := by
    intro r hr
    rcases lt_abs.mp (h2ε_le.trans_lt (Finset.mem_filter.mp hr).2) with hpos | hneg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hsym : (Gneg.dens : ℝ) = (Gpos.dens : ℝ) := by
    have hneg_eq (r : α → Bool) : Y (fun y => !(r y)) = -Y r := by
      simp only [Y, signVal_not, mul_neg, Finset.sum_neg_distrib]
    simpa only [Gpos, Gneg, hneg_eq, lt_neg, Fintype.expect_boole] using
      Fintype.expect_comp_not (M := ℝ) fun r : α → Bool => if 2 * ε < Y r then (1 : ℝ) else 0
  have hle : ((Finset.univ.filter fun r : α → Bool =>
      1 / Real.sqrt 2 * Real.sqrt (∑ y, w y ^ 2) < |Y r|).dens : ℝ) ≤
      (Gpos.dens : ℝ) + (Gneg.dens : ℝ) := by
    exact_mod_cast (Finset.dens_le_dens hsub).trans (Finset.dens_union_le Gpos Gneg)
  linarith

/-- If every subset `A` of size at least `K` (`2 * K ≤ |α|`) satisfies
`|∑ x ∈ A, u x| ≤ B * A.card`, then `∑ x : α, |u x| ≤ 3 * B * |α|`. -/
lemma sum_abs_le_three_mul_of_subset_sum_le {α : Type*} [Fintype α] {u : α → ℝ} {K : ℕ}
    {B : ℝ} (hKN : 2 * K ≤ Fintype.card α)
    (hsum : ∀ A : Finset α, K ≤ A.card → |∑ x ∈ A, u x| ≤ B * A.card) :
    ∑ x : α, |u x| ≤ 3 * B * Fintype.card α := by
  classical
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  have hall : |∑ x : α, u x| ≤ B * Fintype.card α := by
    simpa only [Finset.card_univ] using
      hsum Finset.univ ((Finset.card_univ (α := α)).symm ▸ by omega)
  have hB : 0 ≤ B := by
    cast_nlinarith [Fintype.card_pos (α := α), abs_nonneg (∑ x : α, u x)]
  set P := Finset.univ.filter fun x : α => 0 ≤ u x
  set Q := Finset.univ.filter fun x : α => ¬0 ≤ u x
  have hPQ : P.card + Q.card = Fintype.card α :=
    (Finset.card_filter_add_card_filter_not _).trans Finset.card_univ
  have hsplit_u : (∑ x ∈ P, u x) + ∑ x ∈ Q, u x = ∑ x : α, u x :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α => 0 ≤ u x) u
  have hsplit_abs : ∑ x : α, |u x| = (∑ x ∈ P, u x) - ∑ x ∈ Q, u x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α => 0 ≤ u x) (|u ·|),
      Finset.sum_congr rfl fun x hx => abs_of_nonneg (Finset.mem_filter.mp hx).2,
      Finset.sum_congr rfl fun x hx => abs_of_neg (not_le.mp (Finset.mem_filter.mp hx).2),
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hall_b := abs_le.mp hall
  by_cases hP : K ≤ P.card
  · have := (abs_le.mp (hsum P hP)).2
    cast_nlinarith [Finset.card_le_univ P]
  · have := (abs_le.mp (hsum Q (by omega))).1
    cast_nlinarith [Finset.card_le_univ Q]

end DiscreteTailAndSubset

end Cslib.Probability.RTBounds
