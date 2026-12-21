/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Probability.CoordinateExpectation
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# `ℓ_p`-Influence Obstructions (`p < 1`) on Low-Degree Bounded Functions

This file formalizes the `ℓ_p`-influence obstruction for every `p ∈ (0, 1)`, demonstrating that no
`poly(d)` upper bound on `∑_i Inf_i[f]^p` can hold for bounded degree-`≤ d` functions
`f : (ι → Bool) → [-1, 1]`:

1. **Exact addressing function (`addrFunc`)**: on `Fin k ⊕ (Fin k → Bool)` (`k = d - 1`),
   `addrFunc (d - 1)` has degree `≤ d`, values in `{-1, 1}`, and
   `∑_i Inf_i[addrFunc (d - 1)]^p ≥ 2^{(d - 1)(1 - p)}`.
2. **Low-influence Chebyshev-Tribes addressing family (`chebTribesAddr`)**: for every `k ≥ 4`,
   `w ≥ 1`, and `m = ⌊(ln 2) 2^w⌋ ≥ 8 k`, composing `k` independent Chebyshev-smoothed `Tribes`
   blocks of degree `≤ ⌈3 √m ln(4 k)⌉ · w` with `2^k` leaf bits yields `H_{k, m, w}` with
   values in `[-1, 1]`, degree `≤ k ⌈3 √m ln(4 k)⌉ w + 1`, `Var[H_{k, m, w}] > 1 / 10`,
   `max_i Inf_i[H_{k, m, w}] ≤ max(ln 2 / m, e · 2^{-k})`, and
   `∑_i Inf_i[H_{k, m, w}]^p > 10^{-p} 2^{k (1 - p)}` for every `p > 0`.

## Main definitions

* `Cslib.BitString.addrFunc`: the `(k + 1)`-degree Boolean addressing function on `k` address bits
  and `2^k` leaf bits.
* `Cslib.BitString.chebTribesDeg`: the Chebyshev smoothing degree `⌈3 √m ln(4 k)⌉`.
* `Cslib.BitString.tribesCount`: the number of all-`true` rows in an `m × w` Tribes grid.
* `Cslib.BitString.chebTribesBlock`: the Chebyshev-smoothed `[-1, 1]`-valued Tribes block.
* `Cslib.BitString.chebTribesWeight`: the multilinear addressing weight of leaf `ℓ` on `k` blocks.
* `Cslib.BitString.chebTribesAddr`: the low-influence Chebyshev-Tribes addressing function
  `H_{k, m, w}`.

## Main results

* `Cslib.BitString.addrFunc_mem_lowDegree`: `addrFunc k` has degree at most `k + 1`.
* `Cslib.BitString.abs_addrFunc_le_one`: `|addrFunc k z| ≤ 1` everywhere.
* `Cslib.BitString.addr_lp_influence_ge`: `addrFunc (d - 1)` has degree `≤ d` and satisfies
  `2^{(d - 1)(1 - p)} ≤ ∑_i Inf_i[addrFunc (d - 1)]^p` for all `d ≥ 1` and `p : ℝ`.
* `Cslib.BitString.chebTribesAddr_properties`: full degree, range, variance, max-influence, and
  `ℓ_p`-influence lower-bound package for `chebTribesAddr k m w`.
* `Cslib.BitString.chebTribesAddr_regime_exists`: explicit `w ≥ ⌈log_2(8 k / ln 2)⌉ + 1`
  witness ensuring `m = ⌊(ln 2) 2^w⌋ ≥ 8 k`.
-/

public section

namespace Cslib.BitString

open Finset Function Polynomial
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

/-! ### Elementary degree-closure, expectation, and product helpers -/

private theorem signVal_mem_lowDegree {ι : Type*} (i : ι) :
    (fun x : ι → Bool => signVal (x i)) ∈ lowDegree ℝ ι 1 :=
  (funext fun x : ι → Bool => signVal_eq_one_sub_two_mul_bitVal (x i)).symm ▸
    Submodule.sub_mem _ (const_mem_lowDegree 1 1)
      (Submodule.smul_mem _ 2 (bitVal_mem_lowDegree i))

private theorem eval_poly_mem_lowDegree {ι : Type*} {a : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι a) (p : ℝ[X]) :
    (fun x => p.eval (f x)) ∈ lowDegree ℝ ι (p.natDegree * a) := by
  rw [show (fun x => p.eval (f x)) = ∑ k ∈ range (p.natDegree + 1), p.coeff k • (f ^ k) from
    funext fun x => by simp [eval_eq_sum_range, Finset.sum_apply]]
  exact sum_mem_lowDegree _ fun k hk => Submodule.smul_mem _ _ <|
    lowDegree_mono (Nat.mul_le_mul_right a (Nat.lt_succ_iff.1 (mem_range.1 hk)))
      (pow_mem_lowDegree hf k)

private theorem addr_sum_mem_lowDegree {α : Type*} {k a : ℕ}
    {f : Fin k → (α → Bool) → ℝ} (hf : ∀ s, f s ∈ lowDegree ℝ α a) :
    (fun z : (α ⊕ (Fin k → Bool)) → Bool =>
      ∑ ℓ : Fin k → Bool,
        signVal (z (Sum.inr ℓ)) * ∏ s : Fin k, (1 + signVal (ℓ s) * f s (z ∘ Sum.inl)) / 2) ∈
      lowDegree ℝ (α ⊕ (Fin k → Bool)) (k * a + 1) := by
  have heq : (fun z : (α ⊕ (Fin k → Bool)) → Bool =>
      ∑ ℓ : Fin k → Bool,
        signVal (z (Sum.inr ℓ)) * ∏ s : Fin k, (1 + signVal (ℓ s) * f s (z ∘ Sum.inl)) / 2) =
      ∑ ℓ : Fin k → Bool, (fun z => signVal (z (Sum.inr ℓ))) *
        ∏ s : Fin k, (1 / 2 : ℝ) •
          ((fun _ => (1 : ℝ)) + signVal (ℓ s) • fun z => f s (z ∘ Sum.inl)) :=
    funext fun z => by
      simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]
      exact sum_congr rfl fun ℓ _ => congrArg _ (prod_congr rfl fun s _ => by ring)
  rw [heq]
  refine sum_mem_lowDegree _ fun ℓ _ => ?_
  have hprod := prod_mem_lowDegree (R := ℝ) (a := a) (univ : Finset (Fin k))
    (f := fun s => (1 / 2 : ℝ) • ((fun _ : (α ⊕ (Fin k → Bool)) → Bool => (1 : ℝ)) +
      signVal (ℓ s) • fun z => f s (z ∘ Sum.inl))) fun s _ =>
    Submodule.smul_mem _ _ (Submodule.add_mem _ (const_mem_lowDegree a 1)
      (Submodule.smul_mem _ _
        (comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (Sum.inl i)) (hf s))))
  simpa [card_univ, Nat.add_comm] using mul_mem_lowDegree (signVal_mem_lowDegree (Sum.inr ℓ)) hprod

private theorem expect_sq_sum_signVal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    (𝔼 y : ι → Bool, (∑ i : ι, signVal (y i) * c i) ^ 2) = ∑ i : ι, c i ^ 2 := by
  simp_rw [sq, sum_mul, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => (sum_eq_single i (fun j _ hne => ?_) (by simp)).trans ?_
  · rw [Fintype.expect_apply_pair (fun a b => signVal a * c i * (signVal b * c j)) hne.symm]
    simp_rw [Fintype.expect_bool, signVal_false, signVal_true]
    ring
  · simp only [show ∀ y : ι → Bool, signVal (y i) * c i * (signVal (y i) * c i) = c i * c i from
      fun y => by linear_combination c i ^ 2 * signVal_mul_self (y i), Fintype.expect_const]

/-! ### Exact `Addr_{d - 1}` `ℓ_p`-influence obstruction -/

/-- The `(k + 1)`-degree Boolean addressing function on `k` address bits (`Sum.inl`) and `2^k`
leaf bits (`Sum.inr`). -/
@[expose] noncomputable def addrFunc (k : ℕ) (z : (Fin k ⊕ (Fin k → Bool)) → Bool) : ℝ :=
  signVal (z (Sum.inr fun s => z (Sum.inl s)))

private theorem addrFunc_eq_sum (k : ℕ) (z : (Fin k ⊕ (Fin k → Bool)) → Bool) :
    addrFunc k z = ∑ ℓ : Fin k → Bool,
      signVal (z (Sum.inr ℓ)) * ∏ s : Fin k, (1 + signVal (ℓ s) * signVal (z (Sum.inl s))) / 2 := by
  rw [sum_eq_single (fun s => z (Sum.inl s)) (fun ℓ _ hne => by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hne
    exact mul_eq_zero_of_right _ <| prod_eq_zero (mem_univ s) <| by
      cases h1 : ℓ s <;> cases h2 : z (Sum.inl s) <;> simp_all) (by simp),
    prod_eq_one fun s _ => by cases h : z (Sum.inl s) <;> simp [h], mul_one, addrFunc]

/-- `addrFunc k` has multilinear degree at most `k + 1`. -/
theorem addrFunc_mem_lowDegree (k : ℕ) :
    addrFunc k ∈ lowDegree ℝ (Fin k ⊕ (Fin k → Bool)) (k + 1) := by
  rw [show addrFunc k = _ from funext (addrFunc_eq_sum k)]
  simpa using addr_sum_mem_lowDegree (f := fun (s : Fin k) (x : Fin k → Bool) => signVal (x s))
    signVal_mem_lowDegree

/-- `addrFunc k` is bounded in `[-1, 1]` everywhere. -/
theorem abs_addrFunc_le_one (k : ℕ) (z : (Fin k ⊕ (Fin k → Bool)) → Bool) :
    |addrFunc k z| ≤ 1 := by
  simp [addrFunc]

private theorem influence_addrFunc_leaf (k : ℕ) (ℓ : Fin k → Bool) :
    influence (Sum.inr ℓ) (addrFunc k) = (2 : ℝ)⁻¹ ^ k := by
  have hderiv (z : (Fin k ⊕ (Fin k → Bool)) → Bool) :
      derivative (Sum.inr ℓ) (addrFunc k) z = if (fun s => z (Sum.inl s)) = ℓ then 1 else 0 := by
    simp only [derivative, addrFunc, update_of_ne Sum.inl_ne_inr]
    split_ifs with h
    · rw [h, update_self, update_self, signVal_false, signVal_true]
      norm_num
    · simp [update_of_ne fun heq => h (Sum.inr.inj heq)]
  simp only [influence, hderiv]
  rw [Fintype.expect_sumElim]
  change (𝔼 x : Fin k → Bool, 𝔼 _y : (Fin k → Bool) → Bool, (if x = ℓ then (1 : ℝ) else 0) ^ 2) = _
  simp only [Fintype.expect_const, ite_pow, one_pow, zero_pow two_ne_zero]
  simp [expect_eq_sum_div_card, inv_pow]

/-- **Exact `Addr_{d - 1}` `ℓ_p`-Influence Obstruction.**
For every `d ≥ 1` and `p : ℝ`, `addrFunc (d - 1)` has degree `≤ d` and satisfies
`2^{(d - 1)(1 - p)} ≤ ∑_i Inf_i[addrFunc (d - 1)]^p`. -/
theorem addr_lp_influence_ge {d : ℕ} (hd : 1 ≤ d) (p : ℝ) :
    addrFunc (d - 1) ∈ lowDegree ℝ _ d ∧
    (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - p)) ≤ ∑ i, influence i (addrFunc (d - 1)) ^ p := by
  refine ⟨by simpa [Nat.sub_add_cancel hd] using addrFunc_mem_lowDegree (d - 1), ?_⟩
  rw [Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_left
    (sum_nonneg fun _ _ => Real.rpow_nonneg (influence_nonneg _ _) p))
  simp only [influence_addrFunc_leaf, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  real_log

/-! ### Low-influence Chebyshev-Tribes addressing obstruction (`H_{k, m, w}`) -/

/-- The Chebyshev smoothing degree `r_k = ⌈3 √m ln(4 k)⌉`. -/
@[expose] noncomputable def chebTribesDeg (k m : ℕ) : ℕ :=
  Nat.ceil (3 * Real.sqrt (m : ℝ) * Real.log (4 * (k : ℝ)))

/-- Number of all-`true` rows in an `m × w` Tribes grid. -/
@[expose] noncomputable def tribesCount (m w : ℕ) (u : (Fin m × Fin w) → Bool) : ℝ :=
  ∑ t : Fin m, ∏ c : Fin w, bitVal ℝ (u (t, c))

/-- Chebyshev-smoothed `[-1, 1]`-valued Tribes block `q_k`. -/
@[expose] noncomputable def chebTribesBlock (k m w : ℕ) (u : (Fin m × Fin w) → Bool) : ℝ :=
  let r := chebTribesDeg k m
  let T0 := (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval (1 + 2 / ((m : ℝ) - 1))
  let x := 1 - 2 * (tribesCount m w u - 1) / ((m : ℝ) - 1)
  2 * ((4 * (k : ℝ) / (4 * (k : ℝ) + 1)) *
    (1 - (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval x / T0)) - 1

/-- Multilinear addressing weight `w_ℓ(x)` of leaf `ℓ : Fin k → Bool` on `k` blocks. -/
@[expose] noncomputable def chebTribesWeight (k m w : ℕ) (ℓ : Fin k → Bool)
    (x : Fin k → (Fin m × Fin w) → Bool) : ℝ :=
  ∏ s : Fin k, (1 + signVal (ℓ s) * chebTribesBlock k m w (x s)) / 2

/-- Low-influence Chebyshev-Tribes addressing function `H_{k, m, w}`. -/
@[expose] noncomputable def chebTribesAddr (k m w : ℕ)
    (z : ((Fin k × (Fin m × Fin w)) ⊕ (Fin k → Bool)) → Bool) : ℝ :=
  ∑ ℓ : Fin k → Bool,
    signVal (z (Sum.inr ℓ)) * chebTribesWeight k m w ℓ (fun s p => z (Sum.inl (s, p)))

private theorem tribesCount_eq_zero_or_ge_one {m w : ℕ} (u : (Fin m × Fin w) → Bool) :
    tribesCount m w u = 0 ∨ 1 ≤ tribesCount m w u := by
  by_cases hs : ∃ t : Fin m, ∀ c : Fin w, u (t, c) = true
  · obtain ⟨t₀, ht₀⟩ := hs
    refine Or.inr ((show ∏ c : Fin w, bitVal ℝ (u (t₀, c)) = 1 from
      prod_eq_one fun c _ => by simp [ht₀ c]).symm.trans_le ?_)
    rw [tribesCount]
    exact single_le_sum (f := fun t : Fin m => ∏ c : Fin w, bitVal ℝ (u (t, c)))
      (fun t _ => prod_nonneg fun c _ => by cases u (t, c) <;> simp) (mem_univ t₀)
  · push Not at hs
    exact Or.inl <| sum_eq_zero fun t _ =>
      let ⟨c, hc⟩ := hs t
      prod_eq_zero (mem_univ c) (by simp [Bool.eq_false_iff.2 hc])

private theorem cheb_T_one_add_ge (r : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (1 / 2 : ℝ) * (1 + Real.sqrt (2 * a)) ^ r ≤
      (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval (1 + a) := by
  set α : ℝ := 1 + a + Real.sqrt (2 * a + a ^ 2)
  set β : ℝ := 1 + a - Real.sqrt (2 * a + a ^ 2)
  have hsq : Real.sqrt (2 * a + a ^ 2) ^ 2 = 2 * a + a ^ 2 := Real.sq_sqrt (by positivity)
  have hform : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (1 + a) = (α ^ n + β ^ n) / 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 =>
        simp only [Nat.cast_one, Chebyshev.T_one, eval_X, pow_one, α, β]
        ring
      | n + 2 =>
        rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega, Polynomial.Chebyshev.T_add_two]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X,
          show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, ih (n + 1) (by omega), ih n (by omega)]
        linear_combination -((α ^ n + β ^ n) / 2) * hsq
  rw [hform r]
  have hβ_nn : 0 ≤ β := by nlinarith [Real.sqrt_nonneg (2 * a + a ^ 2)]
  have hα_ge : 1 + Real.sqrt (2 * a) ≤ α := by
    linarith [Real.sqrt_le_sqrt (show 2 * a ≤ 2 * a + a ^ 2 by nlinarith)]
  linarith [pow_le_pow_left₀ (by positivity) hα_ge r, pow_nonneg hβ_nn r]

private theorem chebTribesBlock_T0_gt {k m : ℕ} (hk : 4 ≤ k) (hm : 8 * k ≤ m) :
    8 * (k : ℝ) < (Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval
      (1 + 2 / ((m : ℝ) - 1)) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm32 : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 32 ≤ m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set a := 2 / ((m : ℝ) - 1)
  set t := 2 / Real.sqrt (m : ℝ)
  have ht_pos : 0 < t := by positivity
  have hsqrtm_ge : (4 : ℝ) ≤ Real.sqrt (m : ℝ) :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have ht_le : t ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hsq2a : t ≤ Real.sqrt (2 * a) := by
    rw [Real.le_sqrt ht_pos.le (by positivity), div_pow, Real.sq_sqrt (by linarith),
      show 2 * a = 4 / ((m : ℝ) - 1) by ring, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog_ge : (2 / 3 : ℝ) * t ≤ Real.log (1 + t) := by
    refine (?_ : (2 / 3 : ℝ) * t ≤ 1 - (1 + t)⁻¹).trans
      (Real.one_sub_inv_le_log_of_pos (by linarith))
    rw [← one_div, one_sub_div (by linarith), le_div_iff₀ (by linarith)]
    nlinarith
  have hpow_ge : (4 * (k : ℝ)) ^ 4 ≤ (1 + t) ^ chebTribesDeg k m := by
    have h4 : (3 * Real.sqrt (m : ℝ) * Real.log (4 * (k : ℝ))) * ((2 / 3 : ℝ) * t) =
        4 * Real.log (4 * (k : ℝ)) := by
      dsimp only [t]
      field_simp [(by positivity : Real.sqrt (m : ℝ) ≠ 0)]
      ring
    have hmul : 4 * Real.log (4 * (k : ℝ)) ≤ (chebTribesDeg k m : ℝ) * Real.log (1 + t) :=
      h4 ▸ mul_le_mul (Nat.le_ceil _) hlog_ge (by positivity) (Nat.cast_nonneg _)
    real_log [hmul]
  have hT := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith : 1 + t ≤ 1 + Real.sqrt (2 * a)) _)
    (by norm_num)).trans (cheb_T_one_add_ge (chebTribesDeg k m) (by positivity : 0 ≤ a))
  have : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith [show (4 * (k : ℝ)) ^ 4 = 256 * ((k : ℝ) ^ 2) ^ 2 by ring]

private theorem chebTribesBlock_range {k m w : ℕ} (hk : 4 ≤ k) (hm : 8 * k ≤ m)
    (u : (Fin m × Fin w) → Bool) :
    (tribesCount m w u = 0 → chebTribesBlock k m w u = -1) ∧
    (1 ≤ tribesCount m w u →
      1 - 3 / (4 * (k : ℝ)) ≤ chebTribesBlock k m w u ∧ chebTribesBlock k m w u ≤ 1) ∧
    |chebTribesBlock k m w u| ≤ 1 := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  set T0 := (Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval (1 + 2 / ((m : ℝ) - 1))
  have hT0_gt : 8 * (k : ℝ) < T0 := chebTribesBlock_T0_gt hk hm
  have hT0_pos : 0 < T0 := lt_trans (by positivity) hT0_gt
  have hs_le_m : tribesCount m w u ≤ (m : ℝ) :=
    (sum_le_sum fun t _ => Finset.prod_le_one₀ (fun c _ => by cases u (t, c) <;> simp)
      (fun c _ => by cases u (t, c) <;> simp)).trans_eq (by simp)
  have hzero : tribesCount m w u = 0 → chebTribesBlock k m w u = -1 := fun hs0 => by
    dsimp only [chebTribesBlock]
    rw [hs0, show 1 - 2 * ((0 : ℝ) - 1) / ((m : ℝ) - 1) = 1 + 2 / ((m : ℝ) - 1) by ring,
      div_self hT0_pos.ne']
    ring
  have hpos : 1 ≤ tribesCount m w u →
      1 - 3 / (4 * (k : ℝ)) ≤ chebTribesBlock k m w u ∧ chebTribesBlock k m w u ≤ 1 := fun hs1 => by
    set x := 1 - 2 * (tribesCount m w u - 1) / ((m : ℝ) - 1)
    have hx_le : x ≤ 1 := sub_le_self _ (div_nonneg (by linarith) (by linarith))
    have hx_ge : -1 ≤ x := by
      have := (div_le_iff₀ (show (0 : ℝ) < (m : ℝ) - 1 by linarith)).2
        (show 2 * (tribesCount m w u - 1) ≤ 2 * ((m : ℝ) - 1) by linarith)
      linarith
    have hTx_abs : |(Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval x| ≤ 1 := by
      rw [← Real.cos_arccos hx_ge hx_le, Polynomial.Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    set r := (Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval x / T0
    obtain ⟨hr_lo, hr_hi⟩ := abs_le.1 <| show |8 * (k : ℝ) * r| ≤ 1 by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * k), abs_div, abs_of_pos hT0_pos,
        ← mul_div_assoc, div_le_one hT0_pos]
      nlinarith
    refine ⟨?_, ?_⟩
    · change 1 - 3 / (4 * (k : ℝ)) ≤ 2 * ((4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * (1 - r)) - 1
      field_simp
      nlinarith
    · change 2 * ((4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * (1 - r)) - 1 ≤ 1
      field_simp
      nlinarith
  refine ⟨hzero, hpos, ?_⟩
  rcases tribesCount_eq_zero_or_ge_one u with hs0 | hs1
  · simp [hzero hs0]
  · obtain ⟨hlo, hhi⟩ := hpos hs1
    have : 3 / (4 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact abs_le.2 ⟨by linarith, hhi⟩

private theorem chebTribesBlock_deg (k m w : ℕ) :
    chebTribesBlock k m w ∈ lowDegree ℝ (Fin m × Fin w) (chebTribesDeg k m * w) := by
  have hs_deg : tribesCount m w ∈ lowDegree ℝ (Fin m × Fin w) w := by
    rw [show tribesCount m w =
        ∑ t : Fin m, ∏ c : Fin w, fun u : (Fin m × Fin w) → Bool => bitVal ℝ (u (t, c)) from
      funext fun u => by simp [tribesCount, Finset.sum_apply, Finset.prod_apply]]
    exact sum_mem_lowDegree _ fun t _ => by
      simpa [card_univ] using prod_mem_lowDegree (R := ℝ) (a := 1) (univ : Finset (Fin w))
        (f := fun c u => bitVal ℝ (u (t, c))) fun c _ => bitVal_mem_lowDegree (t, c)
  let r := chebTribesDeg k m
  let xfn : ((Fin m × Fin w) → Bool) → ℝ := fun u => 1 - 2 * (tribesCount m w u - 1) / ((m : ℝ) - 1)
  have hx_deg : xfn ∈ lowDegree ℝ (Fin m × Fin w) w := by
    rw [show xfn = (fun _ => 1 + 2 / ((m : ℝ) - 1)) - (2 / ((m : ℝ) - 1)) • tribesCount m w from
      funext fun u => by
        simp only [xfn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring]
    exact Submodule.sub_mem _ (const_mem_lowDegree w _) (Submodule.smul_mem _ _ hs_deg)
  rw [show chebTribesBlock k m w = (fun _ => 2 * (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) - 1) -
      (2 * (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) /
        (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval (1 + 2 / ((m : ℝ) - 1))) •
        fun u => (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval (xfn u) from
    funext fun u => by
      simp only [chebTribesBlock, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r, xfn]
      ring]
  exact Submodule.sub_mem _ (const_mem_lowDegree _ _) (Submodule.smul_mem _ _
    (lowDegree_mono (Nat.mul_le_mul_right w (by simp [r, Polynomial.Chebyshev.natDegree_T]))
      (eval_poly_mem_lowDegree hx_deg _)))

private theorem tribes_zero_prob_eq (m w : ℕ) :
    (𝔼 u : (Fin m × Fin w) → Bool, if tribesCount m w u = 0 then (1 : ℝ) else 0) =
      (1 - (2 : ℝ)⁻¹ ^ w) ^ m := by
  have hrow (r : Fin w → Bool) :
      ∏ c : Fin w, bitVal ℝ (r c) = if ∀ c, r c = true then 1 else 0 := by
    simp [bitVal, prod_boole]
  have hcur : (𝔼 u : (Fin m × Fin w) → Bool, if tribesCount m w u = 0 then (1 : ℝ) else 0) =
      𝔼 v : Fin m → Fin w → Bool, ∏ t : Fin m, (1 - ∏ c : Fin w, bitVal ℝ (v t c)) := by
    refine Fintype.expect_equiv (Equiv.curry (Fin m) (Fin w) Bool) _ _ fun u => ?_
    have h0 : tribesCount m w u = 0 ↔ ∀ t : Fin m, ¬ ∀ c : Fin w, u (t, c) = true := by
      rw [tribesCount, sum_eq_zero_iff_of_nonneg fun t _ =>
        prod_nonneg fun c _ => by cases u (t, c) <;> simp]
      simp [hrow (fun c => u (_, c))]
    have hsub (t : Fin m) : 1 - ∏ c : Fin w, bitVal ℝ (u (t, c)) =
        if ¬ ∀ c : Fin w, u (t, c) = true then 1 else 0 := by
      rw [hrow (fun c => u (t, c))]
      split_ifs <;> norm_num
    simp only [Equiv.curry_apply, Function.curry_apply, h0, hsub, prod_boole, mem_univ,
      forall_true_left]
  rw [hcur, ← prod_expect (fun (_ : Fin m) (r : Fin w → Bool) =>
      1 - ∏ c : Fin w, bitVal ℝ (r c))]
  have h1 : (𝔼 b : Bool, bitVal ℝ b) = (2 : ℝ)⁻¹ := by
    rw [Fintype.expect_bool]
    simp
  simp_rw [expect_sub_distrib, Fintype.expect_const,
    ← prod_expect (fun (_ : Fin w) (b : Bool) => bitVal ℝ b), h1]
  simp

private theorem tribes_p0_close {k m w : ℕ} (hk : 4 ≤ k)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m) :
    |2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ m - 1| ≤ 1 / (4 * (k : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).2 (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hm_le : (m : ℝ) ≤ Real.log 2 * (2 : ℝ) ^ w := hm_eq ▸ Nat.floor_le (by positivity)
  have hm_gt : Real.log 2 * (2 : ℝ) ^ w - 1 < (m : ℝ) :=
    hm_eq ▸ by linarith [Nat.lt_floor_add_one (Real.log 2 * (2 : ℝ) ^ w)]
  set t := (2 : ℝ)⁻¹ ^ w
  have ht_pos : 0 < t := by positivity
  have h2t1 : (2 : ℝ) ^ w * t = 1 := by simp [t]
  have hm_ge32 : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 32 ≤ m)
  have hmt_le : (m : ℝ) * t ≤ Real.log 2 := by nlinarith
  have hmt_gt : Real.log 2 - t < (m : ℝ) * t := by nlinarith
  have ht_le_half : t ≤ 1 / 2 := by nlinarith
  have hpos1 : 0 < 1 - t := by linarith
  have hp_hi : (1 - t) ^ m ≤ 1 / 2 + t := by
    have h1 : (1 - t) ^ m ≤ (1 / 2 : ℝ) * Real.exp t :=
      (Real.one_sub_pow_le_exp (c := (m : ℝ) * t) (by linarith) le_rfl).trans <|
        (Real.exp_le_exp.2 (by linarith : -((m : ℝ) * t) ≤ -Real.log 2 + t)).trans_eq <| by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    nlinarith
  have hp_lo : 1 / 2 - t ≤ (1 - t) ^ m := by
    have hlog : -(t + 2 * t ^ 2) ≤ Real.log (1 - t) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos1)
      rw [← one_div, one_sub_div hpos1.ne', le_div_iff₀ hpos1]
      nlinarith
    have hexp := Real.exp_le_exp.2 (show -(Real.log 2 + 2 * Real.log 2 * t) ≤
      (m : ℝ) * Real.log (1 - t) by nlinarith)
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two, ← one_div,
      Real.exp_natCast_mul, Real.exp_log hpos1] at hexp
    nlinarith [Real.add_one_le_exp (-(2 * Real.log 2 * t))]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm8' : 8 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
  have h2t : 2 * t ≤ 1 / (4 * (k : ℝ)) := (le_div_iff₀ (by positivity)).2 (by nlinarith)
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem chebTribesBlock_moments {k m w : ℕ} (hk : 4 ≤ k)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m) :
    |𝔼 u, chebTribesBlock k m w u| ≤ 1 / (k : ℝ) ∧
    1 - 3 / (2 * (k : ℝ)) ≤ 𝔼 u, chebTribesBlock k m w u ^ 2 := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp0_close := tribes_p0_close hk hm_eq hm8
  let ind0 (u : (Fin m × Fin w) → Bool) : ℝ := if tribesCount m w u = 0 then 1 else 0
  refine ⟨?_, ?_⟩
  · have h1 : |𝔼 u, (chebTribesBlock k m w u - (1 - 2 * ind0 u))| ≤ 3 / (4 * (k : ℝ)) :=
      (abs_expect_le univ _).trans <| expect_le univ_nonempty fun u _ => by
        obtain ⟨hz, hpos, _⟩ := chebTribesBlock_range hk hm8 u
        rcases tribesCount_eq_zero_or_ge_one u with hs0 | hs1
        · simp only [ind0, hs0, ↓reduceIte, hz hs0]
          norm_num
          positivity
        · obtain ⟨hlo, hhi⟩ := hpos hs1
          simp only [ind0, show tribesCount m w u ≠ 0 by linarith, ↓reduceIte, mul_zero, sub_zero]
          exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [show 𝔼 u, (chebTribesBlock k m w u - (1 - 2 * ind0 u)) =
        (𝔼 u, chebTribesBlock k m w u) + (2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ m - 1) by
      rw [expect_sub_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect,
        tribes_zero_prob_eq]
      ring] at h1
    have : 1 / (4 * (k : ℝ)) + 3 / (4 * (k : ℝ)) = 1 / (k : ℝ) := by ring
    linarith [abs_sub_abs_le_abs_add (𝔼 u, chebTribesBlock k m w u)
      (2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ m - 1)]
  · have h34 : 3 / (4 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have havg : (1 - 3 / (4 * (k : ℝ))) ^ 2 ≤ 𝔼 u, chebTribesBlock k m w u ^ 2 := by
      refine expect_le_expect (s := univ) (f := fun _ => (1 - 3 / (4 * (k : ℝ))) ^ 2)
        (fun u _ => ?_) |>.trans_eq' (Fintype.expect_const _)
      obtain ⟨hz, hpos, _⟩ := chebTribesBlock_range hk hm8 u
      rcases tribesCount_eq_zero_or_ge_one u with hs0 | hs1
      · rw [hz hs0]
        nlinarith [show (0 : ℝ) ≤ 3 / (4 * (k : ℝ)) by positivity]
      · exact pow_le_pow_left₀ (by linarith) (hpos hs1).1 2
    have : (1 - 3 / (4 * (k : ℝ))) ^ 2 = 1 - 3 / (2 * (k : ℝ)) + (3 / (4 * (k : ℝ))) ^ 2 := by ring
    nlinarith [sq_nonneg (3 / (4 * (k : ℝ)))]

private theorem chebTribesBlock_inf_le {k m w : ℕ} (hk : 4 ≤ k) (hm8 : 8 * k ≤ m)
    (p : Fin m × Fin w) :
    influence p (chebTribesBlock k m w) ≤ (2 : ℝ)⁻¹ ^ (w - 1) := by
  rcases p with ⟨t₀, c₀⟩
  have hpt (u : (Fin m × Fin w) → Bool) :
      derivative (t₀, c₀) (chebTribesBlock k m w) u ^ 2 ≤
        ∏ c ∈ univ.erase c₀, bitVal ℝ (u (t₀, c)) := by
    by_cases hall : ∀ c ∈ univ.erase c₀, u (t₀, c) = true
    · rw [prod_eq_one fun c hc => by simp [hall c hc]]
      have hd_abs : |derivative (t₀, c₀) (chebTribesBlock k m w) u| ≤ 1 := by
        rw [derivative, abs_div, abs_two]
        linarith [abs_sub (chebTribesBlock k m w (update u (t₀, c₀) false))
          (chebTribesBlock k m w (update u (t₀, c₀) true)),
          (chebTribesBlock_range hk hm8 (update u (t₀, c₀) false)).2.2,
          (chebTribesBlock_range hk hm8 (update u (t₀, c₀) true)).2.2]
      nlinarith [abs_le.1 hd_abs]
    · push Not at hall
      obtain ⟨c₁, hc₁, hne⟩ := hall
      have hsame : tribesCount m w (update u (t₀, c₀) false) =
          tribesCount m w (update u (t₀, c₀) true) := by
        refine sum_congr rfl fun t _ => ?_
        by_cases ht : t = t₀
        · subst ht
          have hp0 (b : Bool) : ∏ c : Fin w, bitVal ℝ (update u (t, c₀) b (t, c)) = 0 :=
            prod_eq_zero (mem_univ c₁) (by
              rw [update_of_ne (by simp [(mem_erase.1 hc₁).1])]
              simp [Bool.eq_false_iff.2 hne])
          rw [hp0 false, hp0 true]
        · exact prod_congr rfl fun c _ => by
            rw [update_of_ne (by simp [ht]), update_of_ne (by simp [ht])]
      rw [show derivative (t₀, c₀) (chebTribesBlock k m w) u = 0 by
            simp only [derivative, chebTribesBlock, hsame, sub_self, zero_div],
          prod_eq_zero hc₁ (by simp [Bool.eq_false_iff.2 hne])]
      norm_num
  refine (Finset.expect_le_expect fun u _ => hpt u).trans_eq ?_
  have hcur : (𝔼 u : (Fin m × Fin w) → Bool, ∏ c ∈ univ.erase c₀, bitVal ℝ (u (t₀, c))) =
      𝔼 v : Fin m → Fin w → Bool, ∏ c ∈ univ.erase c₀, bitVal ℝ (v t₀ c) :=
    Fintype.expect_equiv (Equiv.curry (Fin m) (Fin w) Bool) _ _ fun _ => rfl
  rw [hcur, Finset.expect_pi_eval t₀ (fun r : Fin w → Bool => ∏ c ∈ univ.erase c₀, bitVal ℝ (r c))]
  simp_rw [fun r : Fin w → Bool =>
    Finset.prod_subtype (univ.erase c₀) (p := (· ≠ c₀)) (by simp) fun c => bitVal ℝ (r c)]
  rw [Fintype.expect_restrict_coordinates (fun r => ∏ c : {c : Fin w // c ≠ c₀}, bitVal ℝ (r c)),
    ← prod_expect (fun (_ : {c : Fin w // c ≠ c₀}) (b : Bool) => bitVal ℝ b),
    show (𝔼 b : Bool, bitVal ℝ b) = (2 : ℝ)⁻¹ by
      rw [Fintype.expect_bool]
      simp]
  simp [Fintype.card_subtype_compl]

private theorem derivative_chebTribesAddr_leaf (k m w : ℕ) (ℓ : Fin k → Bool)
    (z : ((Fin k × (Fin m × Fin w)) ⊕ (Fin k → Bool)) → Bool) :
    derivative (Sum.inr ℓ) (chebTribesAddr k m w) z =
      chebTribesWeight k m w ℓ (fun s p => z (Sum.inl (s, p))) := by
  simp only [derivative, chebTribesAddr, update_of_ne Sum.inl_ne_inr, ← sum_sub_distrib, sum_div]
  rw [sum_eq_single ℓ]
  · rw [update_self, update_self, signVal_false, signVal_true]
    ring
  · intro ℓ' _ hne
    rw [update_of_ne (fun h => hne (Sum.inr.inj h)), update_of_ne (fun h => hne (Sum.inr.inj h))]
    ring
  · exact fun h => absurd (mem_univ ℓ) h

private theorem influence_chebTribesAddr_leaf_eq (k m w : ℕ) (ℓ : Fin k → Bool) :
    influence (Sum.inr ℓ) (chebTribesAddr k m w) =
      ∏ s : Fin k, (1 + 2 * signVal (ℓ s) * (𝔼 u, chebTribesBlock k m w u) +
        (𝔼 u, chebTribesBlock k m w u ^ 2)) / 4 := by
  simp only [influence, derivative_chebTribesAddr_leaf, Fintype.expect_sumElim, Sum.elim_inl,
    Fintype.expect_const]
  have hcur : (𝔼 x : (Fin k × (Fin m × Fin w)) → Bool,
      chebTribesWeight k m w ℓ (fun s p => x (s, p)) ^ 2) =
      𝔼 x : Fin k → (Fin m × Fin w) → Bool,
        ∏ s : Fin k, ((1 + signVal (ℓ s) * chebTribesBlock k m w (x s)) / 2) ^ 2 :=
    Fintype.expect_equiv (Equiv.curry (Fin k) (Fin m × Fin w) Bool) _ _ fun x => by
      simp only [chebTribesWeight, Equiv.curry_apply, prod_pow]
      rfl
  rw [hcur, ← prod_expect (fun s u =>
    ((1 + signVal (ℓ s) * chebTribesBlock k m w u) / 2) ^ 2)]
  refine prod_congr rfl fun s _ => ?_
  have hexp (u : (Fin m × Fin w) → Bool) :
      ((1 + signVal (ℓ s) * chebTribesBlock k m w u) / 2) ^ 2 =
        1 / 4 + (2 * signVal (ℓ s) / 4) * chebTribesBlock k m w u +
          (1 / 4 : ℝ) * chebTribesBlock k m w u ^ 2 := by
    linear_combination (chebTribesBlock k m w u ^ 2 / 4) * signVal_mul_self (ℓ s)
  simp_rw [hexp, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  ring

private theorem one_sub_seven_div_four_pow_ge {n : ℕ} (hn : 4 ≤ n) :
    (9 / 16 : ℝ) ^ 4 ≤ (1 - 7 / (4 * (n : ℝ))) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set a := 1 - 7 / (4 * (n : ℝ))
    set b := 1 - 7 / (4 * ((n + 1 : ℕ) : ℝ))
    set d := 7 / ((4 * (n : ℝ) - 7) * ((n : ℝ) + 1))
    have ha_pos : 0 < a := sub_pos.2 ((div_lt_one (by positivity)).2 (by linarith))
    have h4n7 : (0 : ℝ) < 4 * (n : ℝ) - 7 := by linarith
    have hba : 1 + d = b / a := by
      dsimp only [a, b, d]
      push_cast
      field_simp
      ring
    have h1a : 1 + ((n + 1 : ℕ) : ℝ) * d = 1 / a := by
      dsimp only [a, d]
      push_cast
      rw [← mul_div_assoc, mul_comm ((n : ℝ) + 1) 7,
        mul_div_mul_right _ _ (by positivity : (n : ℝ) + 1 ≠ 0),
        one_add_div h4n7.ne', sub_add_cancel,
        one_sub_div (by positivity : (4 : ℝ) * (n : ℝ) ≠ 0), one_div_div]
    have hbern := one_add_mul_le_pow (by linarith [show 0 ≤ d by positivity] : (-2 : ℝ) ≤ d) (n + 1)
    rw [hba, h1a, div_pow, le_div_iff₀ (pow_pos ha_pos _), pow_succ', one_div,
      inv_mul_cancel_left₀ ha_pos.ne'] at hbern
    exact ih.trans hbern

private theorem chebTribesAddr_leaf_inf_bounds {k m w : ℕ} (hk : 4 ≤ k)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m) (ℓ : Fin k → Bool) :
    (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ k < influence (Sum.inr ℓ) (chebTribesAddr k m w) ∧
    influence (Sum.inr ℓ) (chebTribesAddr k m w) ≤ Real.exp 1 * (2 : ℝ)⁻¹ ^ k := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  obtain ⟨hmean, hsq⟩ := chebTribesBlock_moments hk hm_eq hm8
  have hsq1 : 𝔼 u, chebTribesBlock k m w u ^ 2 ≤ 1 :=
    expect_le univ_nonempty fun u _ => by nlinarith [abs_le.1 (chebTribesBlock_range hk hm8 u).2.2]
  have habs_s (s : Fin k) : |signVal (ℓ s) * (𝔼 u, chebTribesBlock k m w u)| ≤ 1 / (k : ℝ) := by
    simpa [abs_mul] using hmean
  have hnn : 0 ≤ (1 - 7 / (4 * (k : ℝ))) * (2 : ℝ)⁻¹ :=
    mul_nonneg (sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))) (by norm_num)
  have hfac_lo (s : Fin k) : (1 - 7 / (4 * (k : ℝ))) * (2 : ℝ)⁻¹ ≤
      (1 + 2 * signVal (ℓ s) * (𝔼 u, chebTribesBlock k m w u) +
        (𝔼 u, chebTribesBlock k m w u ^ 2)) / 4 := by
    have := (abs_le.1 (habs_s s)).1
    have : (1 - 7 / (4 * (k : ℝ))) * (2 : ℝ)⁻¹ =
        (1 - 2 * (1 / (k : ℝ)) + (1 - 3 / (2 * (k : ℝ)))) / 4 := by ring
    linarith
  rw [influence_chebTribesAddr_leaf_eq]
  constructor
  · have hlo : ((1 - 7 / (4 * (k : ℝ))) * (2 : ℝ)⁻¹) ^ k ≤
        ∏ s : Fin k, (1 + 2 * signVal (ℓ s) * (𝔼 u, chebTribesBlock k m w u) +
          (𝔼 u, chebTribesBlock k m w u ^ 2)) / 4 := by
      simpa using Finset.prod_le_prod₀ (s := (univ : Finset (Fin k))) (fun _ _ => hnn)
        fun s _ => hfac_lo s
    rw [mul_pow] at hlo
    exact (mul_lt_mul_of_pos_right (by norm_num : (1 / 10 : ℝ) < (9 / 16) ^ 4)
      (by positivity)).trans_le
        ((mul_le_mul_of_nonneg_right (one_sub_seven_div_four_pow_ge hk) (by positivity)).trans hlo)
  · have hhi : (∏ s : Fin k, (1 + 2 * signVal (ℓ s) * (𝔼 u, chebTribesBlock k m w u) +
        (𝔼 u, chebTribesBlock k m w u ^ 2)) / 4) ≤ ((1 + 1 / (k : ℝ)) * (2 : ℝ)⁻¹) ^ k := by
      refine (Finset.prod_le_prod₀ (g := fun _ => (1 + 1 / (k : ℝ)) * (2 : ℝ)⁻¹)
        (fun s _ => hnn.trans (hfac_lo s)) fun s _ => ?_).trans_eq (by simp)
      have := (abs_le.1 (habs_s s)).2
      have : (1 + 1 / (k : ℝ)) * (2 : ℝ)⁻¹ = (1 + 2 * (1 / (k : ℝ)) + 1) / 4 := by ring
      linarith
    rw [mul_pow] at hhi
    exact hhi.trans (mul_le_mul_of_nonneg_right
      ((Real.one_add_pow_le_exp (by positivity) k).trans_eq (by rw [mul_one_div_cancel hk_pos.ne']))
      (by positivity))

private theorem chebTribesAddr_addr_inf_le {k m w : ℕ} (hk : 4 ≤ k) (hw : 1 ≤ w)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m)
    (s₀ : Fin k) (p₀ : Fin m × Fin w) :
    influence (Sum.inl (s₀, p₀)) (chebTribesAddr k m w) ≤ Real.log 2 / (m : ℝ) := by
  have hsum_other (x : Fin k → (Fin m × Fin w) → Bool) :
      ∑ ℓ : Fin k → Bool,
        ∏ s ∈ univ.erase s₀, ((1 + signVal (ℓ s) * chebTribesBlock k m w (x s)) / 2) ^ 2 ≤ 2 := by
    rw [Fintype.sum_equiv (Equiv.piSplitAt s₀ fun _ => Bool) _
        (fun p => ∏ s : {s : Fin k // s ≠ s₀},
          ((1 + signVal (p.2 s) * chebTribesBlock k m w (x s.val)) / 2) ^ 2)
        (fun ℓ => Finset.prod_subtype (univ.erase s₀) (p := (· ≠ s₀)) (by simp) _),
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← two_mul]
    rw [← Fintype.prod_sum (fun (s : {s : Fin k // s ≠ s₀}) (b : Bool) =>
      ((1 + signVal b * chebTribesBlock k m w (x s.val)) / 2) ^ 2)]
    refine mul_le_of_le_one_right zero_le_two <| Finset.prod_le_one₀
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) fun s _ => by
        rw [Fintype.sum_bool]
        simp only [signVal_false, signVal_true]
        nlinarith [abs_le.1 (chebTribesBlock_range hk hm8 (x s.val)).2.2]
  have hinf_le_half : influence (Sum.inl (s₀, p₀)) (chebTribesAddr k m w) ≤
      (1 / 2 : ℝ) * influence p₀ (chebTribesBlock k m w) := by
    rw [influence, Fintype.expect_sumElim]
    have hinner (x : (Fin k × (Fin m × Fin w)) → Bool) :
        (𝔼 y : (Fin k → Bool) → Bool,
          derivative (Sum.inl (s₀, p₀)) (chebTribesAddr k m w) (Sum.elim x y) ^ 2) ≤
          (1 / 2 : ℝ) * derivative p₀ (chebTribesBlock k m w) (fun p => x (s₀, p)) ^ 2 := by
      let c (ℓ : Fin k → Bool) : ℝ :=
        (signVal (ℓ s₀) / 2) * derivative p₀ (chebTribesBlock k m w) (fun p => x (s₀, p)) *
          ∏ s ∈ univ.erase s₀, (1 + signVal (ℓ s) * chebTribesBlock k m w (fun p => x (s, p))) / 2
      have hd_eq (y : (Fin k → Bool) → Bool) :
          derivative (Sum.inl (s₀, p₀)) (chebTribesAddr k m w) (Sum.elim x y) =
            ∑ ℓ : Fin k → Bool, signVal (y ℓ) * c ℓ := by
        simp only [derivative, chebTribesAddr, update_of_ne Sum.inr_ne_inl, ← sum_sub_distrib,
          sum_div]
        refine sum_congr rfl fun ℓ _ => ?_
        have hwt (b : Bool) : chebTribesWeight k m w ℓ
            (fun s p => update (Sum.elim x y) (Sum.inl (s₀, p₀)) b (Sum.inl (s, p))) =
            ((1 + signVal (ℓ s₀) * chebTribesBlock k m w (update (fun p => x (s₀, p)) p₀ b)) / 2) *
              ∏ s ∈ univ.erase s₀,
                (1 + signVal (ℓ s) * chebTribesBlock k m w (fun p => x (s, p))) / 2 := by
          rw [chebTribesWeight, ← mul_prod_erase univ _ (mem_univ s₀)]
          refine congrArg₂ (· * ·)
            (congrArg (fun u => (1 + signVal (ℓ s₀) * chebTribesBlock k m w u) / 2)
              (funext fun p => by by_cases hp : p = p₀ <;> simp [hp, Function.update]))
            (prod_congr rfl fun s hs =>
              congrArg (fun u => (1 + signVal (ℓ s) * chebTribesBlock k m w u) / 2)
                (funext fun p => by simp [update_of_ne, (mem_erase.1 hs).1]))
        rw [hwt false, hwt true]
        simp only [c, derivative, Sum.elim_inr]
        ring
      simp_rw [hd_eq]
      rw [expect_sq_sum_signVal c]
      have hc_sq (ℓ : Fin k → Bool) : c ℓ ^ 2 =
          (1 / 4 : ℝ) * derivative p₀ (chebTribesBlock k m w) (fun p => x (s₀, p)) ^ 2 *
            ∏ s ∈ univ.erase s₀,
              ((1 + signVal (ℓ s) * chebTribesBlock k m w (fun p => x (s, p))) / 2) ^ 2 := by
        simp only [c, mul_pow, div_pow, show signVal (ℓ s₀) ^ 2 = 1 by rw [sq, signVal_mul_self],
          ← prod_pow]
        ring
      simp_rw [hc_sq, ← mul_sum]
      nlinarith [hsum_other (fun s p => x (s, p)),
        sq_nonneg (derivative p₀ (chebTribesBlock k m w) (fun p => x (s₀, p)))]
    refine (Finset.expect_le_expect fun x _ => hinner x).trans_eq ?_
    rw [← mul_expect]
    congr 1
    exact (Fintype.expect_equiv (Equiv.curry (Fin k) (Fin m × Fin w) Bool) _
      (fun v => derivative p₀ (chebTribesBlock k m w) (v s₀) ^ 2) fun _ => rfl).trans
      (Finset.expect_pi_eval s₀ fun v => derivative p₀ (chebTribesBlock k m w) v ^ 2)
  have hm_le : (m : ℝ) ≤ Real.log 2 * (2 : ℝ) ^ w := hm_eq ▸ Nat.floor_le (by positivity)
  refine hinf_le_half.trans <| (mul_le_mul_of_nonneg_left (chebTribesBlock_inf_le hk hm8 p₀)
    (by norm_num)).trans ?_
  rw [one_div, ← pow_succ', Nat.sub_add_cancel hw, inv_pow,
    le_div_iff₀ (by exact_mod_cast (by omega : 0 < m)), inv_mul_le_iff₀ (by positivity)]
  linarith

private theorem chebTribesAddr_deg_and_range {k m w : ℕ} (hk : 4 ≤ k) (hm8 : 8 * k ≤ m) :
    chebTribesAddr k m w ∈ lowDegree ℝ _ (k * (chebTribesDeg k m * w) + 1) ∧
    ∀ z, |chebTribesAddr k m w z| ≤ 1 := by
  constructor
  · exact addr_sum_mem_lowDegree
      (f := fun (s : Fin k) (x : (Fin k × (Fin m × Fin w)) → Bool) =>
        chebTribesBlock k m w (fun q => x (s, q)))
      fun s => comp_mem_lowDegree (fun q => bitVal_mem_lowDegree (s, q)) (chebTribesBlock_deg k m w)
  · intro z
    have hw_nn (ℓ : Fin k → Bool) :
        0 ≤ chebTribesWeight k m w ℓ (fun s q => z (Sum.inl (s, q))) :=
      prod_nonneg fun s _ => by
        have hq := abs_le.1 (chebTribesBlock_range hk hm8 (fun q => z (Sum.inl (s, q)))).2.2
        cases ℓ s <;> simp only [signVal_false, signVal_true] <;> linarith
    have hw_sum : ∑ ℓ : Fin k → Bool,
        chebTribesWeight k m w ℓ (fun s q => z (Sum.inl (s, q))) = 1 := by
      rw [show (∑ ℓ : Fin k → Bool, chebTribesWeight k m w ℓ (fun s q => z (Sum.inl (s, q)))) =
          ∏ s : Fin k, ∑ b : Bool,
            (1 + signVal b * chebTribesBlock k m w (fun q => z (Sum.inl (s, q)))) / 2 from
        (Fintype.prod_sum fun s b =>
          (1 + signVal b * chebTribesBlock k m w (fun q => z (Sum.inl (s, q)))) / 2).symm]
      refine prod_eq_one fun s _ => ?_
      rw [Fintype.sum_bool]
      simp only [signVal_false, signVal_true]
      ring
    exact (abs_sum_le_sum_abs _ _).trans_eq <| (sum_congr rfl fun ℓ _ => by
      rw [abs_mul, abs_signVal, one_mul, abs_of_nonneg (hw_nn ℓ)]).trans hw_sum

private theorem chebTribesAddr_var_eq (k m w : ℕ) :
    𝔼 z, (chebTribesAddr k m w z - 𝔼 z', chebTribesAddr k m w z') ^ 2 =
      ∑ ℓ : Fin k → Bool, influence (Sum.inr ℓ) (chebTribesAddr k m w) := by
  have hmean0 : 𝔼 z, chebTribesAddr k m w z = 0 := by
    rw [Fintype.expect_sumElim]
    refine expect_eq_zero fun x _ => ?_
    simp only [chebTribesAddr, Sum.elim_inl, Sum.elim_inr, expect_sum_comm, ← expect_mul]
    refine sum_eq_zero fun ℓ _ => mul_eq_zero_of_left ?_ _
    rw [← Fintype.expect_expect_update (fun y => signVal (y ℓ)) ℓ]
    exact expect_eq_zero fun y _ => (Fintype.expect_bool _).trans (by norm_num)
  rw [hmean0]
  simp only [sub_zero, Fintype.expect_sumElim, chebTribesAddr, Sum.elim_inl, Sum.elim_inr,
    expect_sq_sum_signVal, expect_sum_comm]
  refine sum_congr rfl fun ℓ _ => ?_
  simp [influence, derivative_chebTribesAddr_leaf, Fintype.expect_sumElim]

/-- **Low-Influence `ℓ_p`-Influence Obstruction.**
For every `k ≥ 4`, `w ≥ 1`, `m = ⌊(ln 2) 2^w⌋ ≥ 8 k`, and `p > 0`, `H := chebTribesAddr k m w`
satisfies:
1. `H` has multilinear degree at most `k * (chebTribesDeg k m * w) + 1`,
2. `|H z| ≤ 1` for all `z`,
3. `1 / 10 < Var[H]`,
4. `∀ i, Inf_i[H] ≤ max (ln 2 / m) (e · 2^{-k})`,
5. `10^{-p} 2^{k (1 - p)} < ∑_i Inf_i[H]^p`. -/
theorem chebTribesAddr_properties {k m w : ℕ} (hk : 4 ≤ k) (hw : 1 ≤ w)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m)
    {p : ℝ} (hp0 : 0 < p) :
    chebTribesAddr k m w ∈ lowDegree ℝ _ (k * (chebTribesDeg k m * w) + 1) ∧
    (∀ z, |chebTribesAddr k m w z| ≤ 1) ∧
    (1 / 10 : ℝ) < 𝔼 z, (chebTribesAddr k m w z - 𝔼 z', chebTribesAddr k m w z') ^ 2 ∧
    (∀ i, influence i (chebTribesAddr k m w) ≤
      max (Real.log 2 / (m : ℝ)) (Real.exp 1 * (2 : ℝ)⁻¹ ^ k)) ∧
    (10 : ℝ) ^ (-p) * (2 : ℝ) ^ ((k : ℝ) * (1 - p)) <
      ∑ i, influence i (chebTribesAddr k m w) ^ p := by
  obtain ⟨hdeg, hbnd⟩ := chebTribesAddr_deg_and_range (w := w) hk hm8
  refine ⟨hdeg, hbnd, ?_, ?_, ?_⟩
  · rw [chebTribesAddr_var_eq]
    refine lt_of_eq_of_lt ?_ (sum_lt_sum_of_nonempty univ_nonempty fun ℓ _ =>
      (chebTribesAddr_leaf_inf_bounds hk hm_eq hm8 ℓ).1)
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
    field_simp
  · rintro (⟨s, q⟩ | ℓ)
    · exact (chebTribesAddr_addr_inf_le hk hw hm_eq hm8 s q).trans (le_max_left _ _)
    · exact (chebTribesAddr_leaf_inf_bounds hk hm_eq hm8 ℓ).2.trans (le_max_right _ _)
  · rw [Fintype.sum_sum_type]
    refine lt_of_le_of_lt ?_ ((sum_lt_sum_of_nonempty univ_nonempty fun ℓ _ =>
      Real.rpow_lt_rpow (by positivity)
        (chebTribesAddr_leaf_inf_bounds hk hm_eq hm8 ℓ).1 hp0).trans_le
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => Real.rpow_nonneg (influence_nonneg _ _) p)))
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    real_log

/-- Explicit parameter regime witness: for `k ≥ 4` and
`w ≥ ⌈log(8 k / ln 2) / ln 2⌉ + 1`, `m := ⌊(ln 2) 2^w⌋` satisfies `8 k ≤ m` and `1 ≤ w`. -/
theorem chebTribesAddr_regime_exists {k w : ℕ} (hk : 4 ≤ k)
    (hw : Nat.ceil (Real.log (8 * (k : ℝ) / Real.log 2) / Real.log 2) + 1 ≤ w) :
    1 ≤ w ∧ 8 * k ≤ Nat.floor (Real.log 2 * (2 : ℝ) ^ w) := by
  refine ⟨by omega, Nat.le_floor ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hw' : ((Nat.ceil (Real.log (8 * (k : ℝ) / Real.log 2) / Real.log 2) : ℕ) : ℝ) ≤
      (w : ℝ) := by exact_mod_cast Nat.le_of_succ_le hw
  have hmul : Real.log (8 * (k : ℝ) / Real.log 2) ≤ Real.log 2 * (w : ℝ) := by
    rw [mul_comm (Real.log 2)]
    exact (div_le_iff₀ hlog2).1 ((Nat.le_ceil _).trans hw')
  have hexp : 8 * (k : ℝ) / Real.log 2 ≤ (2 : ℝ) ^ w := by
    simpa [Real.exp_log (by positivity : 0 < 8 * (k : ℝ) / Real.log 2),
      Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast] using Real.exp_le_exp.2 hmul
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (Real.log 2)]
  exact (div_le_iff₀ hlog2).1 hexp

end Cslib.BitString
