/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone-linear decoupling, finite Hoeffding bounds, and modular uniform sampling

Provides the quantitative combinatorial and probabilistic toolkit for the private-coin interactive
protocol collapse:

1. **Exact `2`-Lipschitz monotone-linear decoupling**:
   `monotoneLinear q F a := (F a).toNat + ∑ i : Fin q, (a i).toNat` is monotone in `a`,
   `2`-Lipschitz with respect to Hamming distance `hammingDist`, and satisfies the exact expectation
   recovery identity `expect_eq_decoupled`: `𝔼_r[F] = μ_A + q · μ_B - q`.
2. **Finite-uniform Hoeffding/McDiarmid tails** via `HasBoundedDifferences`.
3. **Modular uniform sampling** `modIdx v hM` mapping `v : BitString K` to `(binaryValue v) % M`
   with two-sided point mass bounds `(1 ± M / 2^K) / M`.

All definitions and theorems in this module are original formalizations.

## Main definitions

* `Cslib.Complexity.PrivateCoinCollapse.monotoneLinear`, `modIdx`.

## Main results

* `Cslib.Complexity.PrivateCoinCollapse.monotoneLinear_mono`,
  `monotoneLinear_lipschitz`, `monotoneLinear_sub_le_of_le`, `expect_eq_decoupled`.
* `Cslib.Complexity.PrivateCoinCollapse.hoeffding_pi_uniform_le`,
  `hoeffding_pi_uniform_ge`.
* `Cslib.Complexity.PrivateCoinCollapse.card_filter_binaryValue_mod_eq_ge`,
  `card_filter_binaryValue_mod_eq_le`, `modIdx_expect_le`, `modIdx_expect_ge`.
* `Cslib.Complexity.PrivateCoinCollapse.exp_neg_le_two_pow_inv`,
  `exp_neg_four_log_le`.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Exact `2`-Lipschitz monotone-linear decomposition -/

/-- The `2`-Lipschitz monotone-linear potential `M(F, a) := F(a) + ∑ i, a_i`. -/
@[expose] def monotoneLinear (q : ℕ) (F : (Fin q → Bool) → Bool) (a : Fin q → Bool) : ℕ :=
  (F a).toNat + ∑ i : Fin q, (a i).toNat

theorem monotoneLinear_le_add_one (q : ℕ) (F : (Fin q → Bool) → Bool) (a : Fin q → Bool) :
    monotoneLinear q F a ≤ q + 1 := by
  have h1 : (F a).toNat ≤ 1 := by cases F a <;> simp
  have h2 : ∑ i : Fin q, (a i).toNat ≤ q := by
    calc ∑ i : Fin q, (a i).toNat ≤ ∑ _i : Fin q, 1 :=
          Finset.sum_le_sum fun i _ => by cases a i <;> simp
      _ = q := by simp
  dsimp only [monotoneLinear]
  omega

private theorem sum_toNat_sub_ge_one_of_le_ne {q : ℕ} {a b : Fin q → Bool}
    (hle : ∀ i, a i = true → b i = true) (hne : a ≠ b) :
    ∑ i : Fin q, (a i).toNat + 1 ≤ ∑ i : Fin q, (b i).toNat := by
  have hlt : ∃ j : Fin q, a j = false ∧ b j = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    cases ha : a i <;> cases hb : b i
    · rfl
    · exact absurd hb (hall i ha)
    · exact absurd (hle i ha) (by rw [hb]; decide)
    · rfl
  obtain ⟨j, haj, hbj⟩ := hlt
  have hrest : ∑ i ∈ Finset.univ.erase j, (a i).toNat ≤
      ∑ i ∈ Finset.univ.erase j, (b i).toNat := by
    refine Finset.sum_le_sum fun i _ => ?_
    cases ha : a i
    · simp
    · simp [hle i ha]
  rw [← Finset.add_sum_erase _ _ (mem_univ j),
    ← Finset.add_sum_erase _ _ (mem_univ j), haj, hbj]
  simp only [Bool.toNat_false, Bool.toNat_true]
  omega

/-- Coordinatewise monotonicity of `monotoneLinear`. -/
theorem monotoneLinear_mono {q : ℕ} (F : (Fin q → Bool) → Bool) {a b : Fin q → Bool}
    (hle : ∀ i, a i = true → b i = true) :
    monotoneLinear q F a ≤ monotoneLinear q F b := by
  by_cases hab : a = b
  · subst hab; exact le_rfl
  · have hsum := sum_toNat_sub_ge_one_of_le_ne hle hab
    have hFa : (F a).toNat ≤ 1 := by cases F a <;> simp
    dsimp only [monotoneLinear]
    omega

private theorem sum_abs_toNat_le_hammingDist {q : ℕ} (a b : Fin q → Bool) :
    |((∑ i : Fin q, (a i).toNat : ℕ) : ℝ) - (∑ i : Fin q, (b i).toNat : ℕ)| ≤
      (hammingDist a b : ℝ) := by
  have hdiff : ((∑ i : Fin q, (a i).toNat : ℕ) : ℝ) - (∑ i : Fin q, (b i).toNat : ℕ) =
      ∑ i : Fin q, (((a i).toNat : ℝ) - ((b i).toNat : ℝ)) := by
    push_cast; simp only [Finset.sum_sub_distrib]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (i : Fin q) : |((a i).toNat : ℝ) - ((b i).toNat : ℝ)| =
      if a i ≠ b i then (1 : ℝ) else 0 := by
    cases a i <;> cases b i <;> norm_num
  simp_rw [hterm, Finset.sum_boole]
  rfl

/-- **`2`-Lipschitzness of `monotoneLinear` in Hamming distance.** -/
theorem monotoneLinear_lipschitz {q : ℕ} (F : (Fin q → Bool) → Bool) (a b : Fin q → Bool) :
    |(monotoneLinear q F a : ℝ) - (monotoneLinear q F b : ℝ)| ≤ 2 * (hammingDist a b : ℝ) := by
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨j, hj⟩ : ∃ j : Fin q, a j ≠ b j := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    have hpos : (1 : ℝ) ≤ (hammingDist a b : ℝ) := by
      have : 1 ≤ hammingDist a b := Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
      exact_mod_cast this
    have hF : |((F a).toNat : ℝ) - ((F b).toNat : ℝ)| ≤ 1 := by
      cases F a <;> cases F b <;> norm_num
    have hsum := sum_abs_toNat_le_hammingDist a b
    have hrew : (monotoneLinear q F a : ℝ) - (monotoneLinear q F b : ℝ) =
        (((F a).toNat : ℝ) - ((F b).toNat : ℝ)) +
          (((∑ i : Fin q, (a i).toNat : ℕ) : ℝ) - (∑ i : Fin q, (b i).toNat : ℕ)) := by
      dsimp only [monotoneLinear]; push_cast; ring
    rw [hrew]
    exact (abs_add_le _ _).trans (by linarith)

/-- Monotone `2`-Lipschitz difference bound in `ℕ`. -/
theorem monotoneLinear_sub_le_of_le {q : ℕ} (F : (Fin q → Bool) → Bool) {a b : Fin q → Bool}
    (hle : ∀ i, a i = true → b i = true) :
    monotoneLinear q F b - monotoneLinear q F a ≤ 2 * hammingDist a b := by
  have hmono := monotoneLinear_mono F hle
  have hreal : (monotoneLinear q F b : ℝ) - (monotoneLinear q F a : ℝ) ≤
      2 * (hammingDist a b : ℝ) :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact monotoneLinear_lipschitz F a b)
  have hcast : ((monotoneLinear q F b - monotoneLinear q F a : ℕ) : ℝ) ≤
      ((2 * hammingDist a b : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmono, Nat.cast_mul, Nat.cast_ofNat]
    exact hreal
  exact_mod_cast hcast

/-- **Exact decoupling identity:** `𝔼_r[F(r, ans · r)] = μ_A + q · μ_B - q`. -/
theorem expect_eq_decoupled {q : ℕ} (hq : 0 < q) {R : Type*} [Fintype R] [Nonempty R]
    (F : R → (Fin q → Bool) → Bool) (ans : Fin q → R → Bool) :
    ((∑ r : R, (F r (fun i => ans i r)).toNat : ℕ) : ℝ) / (Fintype.card R : ℝ) =
      ((∑ r : R, (monotoneLinear q (F r) (fun i => ans i r) : ℝ)) / (Fintype.card R : ℝ)) +
        (q : ℝ) * ((∑ p : Fin q × R, if ans p.1 p.2 = false then (1 : ℝ) else 0) /
          ((q : ℝ) * (Fintype.card R : ℝ))) - (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hR0 : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_nat : (∑ r : R, (F r (fun i => ans i r)).toNat) + q * Fintype.card R =
      (∑ r : R, monotoneLinear q (F r) (fun i => ans i r)) +
        ∑ p : Fin q × R, if ans p.1 p.2 = false then 1 else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only [monotoneLinear]
    simp only [Finset.sum_add_distrib]
    have h1 (r : R) : ∑ i : Fin q, ((ans i r).toNat + if ans i r = false then 1 else 0) = q := by
      have hpt (i : Fin q) : (ans i r).toNat + (if ans i r = false then 1 else 0) = 1 := by
        cases ans i r <;> rfl
      simp [hpt]
    have hpair : (∑ r : R, ∑ i : Fin q, (ans i r).toNat) +
        (∑ r : R, ∑ i : Fin q, if ans i r = false then 1 else 0) = q * Fintype.card R := by
      simp_rw [← Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_comm]
    omega
  have hnum : ((∑ r : R, (F r (fun i => ans i r)).toNat : ℕ) : ℝ) =
      (∑ r : R, (monotoneLinear q (F r) (fun i => ans i r) : ℝ)) +
        (∑ p : Fin q × R, if ans p.1 p.2 = false then (1 : ℝ) else 0) -
        (q : ℝ) * (Fintype.card R : ℝ) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hsum_nat
    push_cast at hcast
    have hite : (∑ p : Fin q × R, ((if ans p.1 p.2 = false then 1 else 0 : ℕ) : ℝ)) =
        ∑ p : Fin q × R, if ans p.1 p.2 = false then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [Nat.cast_sum]
    linarith
  rw [hnum]
  field_simp

/-! ### Finite-uniform Hoeffding/McDiarmid concentration -/

private lemma sum_pi_uniform_div_mean {N : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Fin N → Ω → ℝ) :
    ∑ y : Fin N → Ω, ((PMF.pi (fun _ => PMF.uniformOfFintype Ω)) y).toReal *
        ((∑ k : Fin N, g k (y k)) / (N : ℝ)) =
      (∑ k : Fin N, (∑ ω : Ω, g k ω) / (Fintype.card Ω : ℝ)) / (N : ℝ) := by
  have hsum_div (y : Fin N → Ω) :
      ((PMF.pi (fun _ => PMF.uniformOfFintype Ω)) y).toReal *
          ((∑ k : Fin N, g k (y k)) / (N : ℝ)) =
        ((PMF.pi (fun _ => PMF.uniformOfFintype Ω)) y).toReal *
          (∑ k : Fin N, g k (y k) / (N : ℝ)) := by
    rw [Finset.sum_div]
  simp_rw [hsum_div]
  rw [sum_pi_mul_sum (fun _ : Fin N => PMF.uniformOfFintype Ω) (fun k ω => g k ω / (N : ℝ))]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma hasBoundedDifferences_sum_div {N : ℕ} (hN : 0 < N) {Ω : Type*}
    (g : Fin N → Ω → ℝ) {C : ℝ} (hg0 : ∀ k ω, 0 ≤ g k ω)
    (hgC : ∀ k ω, g k ω ≤ C) :
    HasBoundedDifferences (fun y : Fin N → Ω => (∑ k : Fin N, g k (y k)) / (N : ℝ))
      (fun _ => C / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : HasBoundedDifferences (fun y : Fin N → Ω => ∑ k : Fin N, g k (y k))
      (fun _ => C) := by
    refine hasBoundedDifferences_sum fun k a b => ?_
    rw [abs_sub_le_iff]
    constructor <;> linarith [hg0 k a, hg0 k b, hgC k a, hgC k b]
  intro y k a
  have h := hdiff y k a
  rw [show (∑ i, g i (Function.update y k a i)) / (N : ℝ) - (∑ i, g i (y i)) / (N : ℝ) =
      ((∑ i, g i (Function.update y k a i)) - (∑ i, g i (y i))) / (N : ℝ) from by ring,
    abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right h hNpos.le

/-- **Lower-tail Hoeffding inequality** for an empirical average of `N` independent uniform samples
with coordinate values in `[0, C]`. -/
theorem hoeffding_pi_uniform_le {N : ℕ} (hN : 0 < N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Fin N → Ω → ℝ) {C : ℝ} (hC : 0 < C) (hg0 : ∀ k ω, 0 ≤ g k ω) (hgC : ∀ k ω, g k ω ≤ C)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let p := fun _ : Fin N => PMF.uniformOfFintype Ω
    let μ := (∑ k : Fin N, (∑ ω : Ω, g k ω) / (Fintype.card Ω : ℝ)) / (N : ℝ)
    ((PMF.pi p).toOuterMeasure {y | (∑ k : Fin N, g k (y k)) / (N : ℝ) ≤ μ - ε}).toReal ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2 / C ^ 2) := by
  dsimp only
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbd := hasBoundedDifferences_sum_div hN g hg0 hgC
  have hden : ∑ _k : Fin N, (C / (N : ℝ)) ^ 2 = C ^ 2 / (N : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have htail := hbd.pi_le_mean_sub (fun _ : Fin N => PMF.uniformOfFintype Ω)
    (hden ▸ div_pos (sq_pos_of_pos hC) hNpos) hε
  rw [sum_pi_uniform_div_mean g, hden] at htail
  refine htail.trans_eq (congrArg Real.exp ?_)
  field_simp

/-- **Upper-tail Hoeffding inequality** for an empirical average of `N` independent uniform samples
with coordinate values in `[0, C]`. -/
theorem hoeffding_pi_uniform_ge {N : ℕ} (hN : 0 < N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Fin N → Ω → ℝ) {C : ℝ} (hC : 0 < C) (hg0 : ∀ k ω, 0 ≤ g k ω) (hgC : ∀ k ω, g k ω ≤ C)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let p := fun _ : Fin N => PMF.uniformOfFintype Ω
    let μ := (∑ k : Fin N, (∑ ω : Ω, g k ω) / (Fintype.card Ω : ℝ)) / (N : ℝ)
    ((PMF.pi p).toOuterMeasure {y | μ + ε ≤ (∑ k : Fin N, g k (y k)) / (N : ℝ)}).toReal ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2 / C ^ 2) := by
  have hle := hoeffding_pi_uniform_le hN (fun k ω => C - g k ω) hC
    (fun k ω => sub_nonneg.mpr (hgC k ω)) (fun k ω => sub_le_self _ (hg0 k ω)) hε
  dsimp only at hle ⊢
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hc0 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmu : (∑ k : Fin N, (∑ ω : Ω, (C - g k ω)) / (Fintype.card Ω : ℝ)) / (N : ℝ) =
      C - (∑ k : Fin N, (∑ ω : Ω, g k ω) / (Fintype.card Ω : ℝ)) / (N : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hc0, mul_div_cancel_left₀ _ hN0]
  have hset : {y : Fin N → Ω |
      (∑ k : Fin N, (∑ ω : Ω, g k ω) / (Fintype.card Ω : ℝ)) / (N : ℝ) + ε ≤
        (∑ k : Fin N, g k (y k)) / (N : ℝ)} =
      {y : Fin N → Ω | (∑ k : Fin N, (C - g k (y k))) / (N : ℝ) ≤
        (∑ k : Fin N, (∑ ω : Ω, (C - g k ω)) / (Fintype.card Ω : ℝ)) / (N : ℝ) - ε} := by
    ext y
    have hy : (∑ k : Fin N, (C - g k (y k))) / (N : ℝ) =
        C - (∑ k : Fin N, g k (y k)) / (N : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hN0]
    simp only [Set.mem_ofPred_eq, hmu, hy]
    constructor <;> intro <;> linarith
  rwa [hset]

/-! ### Exponential arithmetic estimates -/

/-- `exp (-k) ≤ (2 : ℝ)⁻¹ ^ k` for `k : ℕ`, using `2 ≤ exp 1`. -/
theorem exp_neg_le_two_pow_inv (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (2 : ℝ)⁻¹ ^ k := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2e k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  rw [Real.exp_neg, inv_pow]
  exact inv_anti₀ (by positivity) hpow

/-- If `X ≥ 1` and `k ≥ Nat.clog 2 X` and `2 * N * ε² ≥ 4 * k`, then `exp (-2 * N * ε²) ≤ X⁻¹ ^ 4`.
-/
theorem exp_neg_four_log_le {X : ℕ} (hX : 1 ≤ X) {t : ℝ}
    (ht : 4 * (Nat.clog 2 X : ℝ) ≤ t) :
    Real.exp (-t) ≤ (X : ℝ)⁻¹ ^ 4 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXle : (X : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 X) := by
    exact_mod_cast Nat.le_pow_clog Nat.one_lt_two X
  have hlogX : Real.log (X : ℝ) ≤ (Nat.clog 2 X : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hXle
    rw [Real.log_pow] at h1
    exact h1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2)
  have h4 : 4 * Real.log (X : ℝ) ≤ t := by linarith
  calc Real.exp (-t) ≤ Real.exp (-(4 * Real.log (X : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-((4 : ℕ) * Real.log (X : ℝ))) := by norm_num
    _ = (Real.exp (Real.log (X : ℝ)))⁻¹ ^ 4 := by
        rw [Real.exp_neg, Real.exp_natCast_mul, inv_pow]
    _ = (X : ℝ)⁻¹ ^ 4 := by rw [Real.exp_log (by positivity)]

/-! ### Modular almost-uniform sampling `binaryValue v % M` -/

/-- Index `binaryValue (List.ofFn v) % M` in `Fin M` for `0 < M`. -/
@[expose] def modIdx {K M : ℕ} (hM : 0 < M) (v : BitString K) : Fin M :=
  ⟨binaryValue (List.ofFn v) % M, Nat.mod_lt _ hM⟩

private def finBinaryEquiv (K : ℕ) : BitString K ≃ Fin (2 ^ K) where
  toFun v := ⟨binaryValue (List.ofFn v), by simpa using binaryValue_lt_two_pow (List.ofFn v)⟩
  invFun n := BitString.ofList K (binaryWord K n.val)
  left_inv v := by
    funext i
    have hlen : (binaryWord K (binaryValue (List.ofFn v))).length = K :=
      length_binaryWord (by simpa using binaryValue_lt_two_pow (List.ofFn v))
    have hval := binaryValue_binaryWord K (binaryValue (List.ofFn v))
    have heq : binaryWord K (binaryValue (List.ofFn v)) = List.ofFn v :=
      binaryValue_injective_of_length_eq (hlen.trans (List.length_ofFn (f := v)).symm) hval
    simp [BitString.ofList, heq]
  right_inv n := by
    apply Fin.ext
    have hlen : (binaryWord K n.val).length = K := length_binaryWord n.isLt
    simp only [BitString.ofFn_ofList hlen]
    exact binaryValue_binaryWord K n.val

/-- At least `2^K / M` strings in `BitString K` map to each `a : Fin M` under `modIdx`. -/
theorem card_filter_binaryValue_mod_eq_ge {K M : ℕ} (hM : 0 < M) (a : Fin M) :
    2 ^ K / M ≤ #{v : BitString K | modIdx hM v = a} := by
  have h1 : #{v : BitString K | modIdx hM v = a} =
      #{n : Fin (2 ^ K) | n.val % M = a.val} := by
    refine Finset.card_equiv (finBinaryEquiv K) fun v => ?_
    simp [modIdx, finBinaryEquiv, Fin.ext_iff]
  rw [h1]
  have hf : ∀ k ∈ Finset.univ (α := Fin (2 ^ K / M)),
      (⟨k.val * M + a.val, by
        have hk : k.val + 1 ≤ 2 ^ K / M := k.isLt
        have hmul := Nat.mul_le_mul_right M hk
        have hle := Nat.div_mul_le_self (2 ^ K) M
        nlinarith [a.isLt]⟩ : Fin (2 ^ K)) ∈
      (Finset.univ.filter fun n : Fin (2 ^ K) => n.val % M = a.val) := by
    intro k _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  have hinj : ∀ k₁ ∈ Finset.univ (α := Fin (2 ^ K / M)),
      ∀ k₂ ∈ Finset.univ (α := Fin (2 ^ K / M)),
      (⟨k₁.val * M + a.val, by
        have hk : k₁.val + 1 ≤ 2 ^ K / M := k₁.isLt
        have hmul := Nat.mul_le_mul_right M hk
        have hle := Nat.div_mul_le_self (2 ^ K) M
        nlinarith [a.isLt]⟩ : Fin (2 ^ K)) =
      (⟨k₂.val * M + a.val, by
        have hk : k₂.val + 1 ≤ 2 ^ K / M := k₂.isLt
        have hmul := Nat.mul_le_mul_right M hk
        have hle := Nat.div_mul_le_self (2 ^ K) M
        nlinarith [a.isLt]⟩ : Fin (2 ^ K)) → k₁ = k₂ := by
    intro k₁ _ k₂ _ heq
    have hval := congrArg Fin.val heq
    have hmul : k₁.val = k₂.val :=
      Nat.eq_of_mul_eq_mul_right hM (Nat.add_right_cancel hval)
    exact Fin.ext hmul
  simpa using Finset.card_le_card_of_injOn _ hf hinj

/-- At most `2^K / M + 1` strings in `BitString K` map to each `a : Fin M` under `modIdx`. -/
theorem card_filter_binaryValue_mod_eq_le {K M : ℕ} (hM : 0 < M) (a : Fin M) :
    #{v : BitString K | modIdx hM v = a} ≤ 2 ^ K / M + 1 := by
  have h1 : #{v : BitString K | modIdx hM v = a} =
      #{n : Fin (2 ^ K) | n.val % M = a.val} := by
    refine Finset.card_equiv (finBinaryEquiv K) fun v => ?_
    simp [modIdx, finBinaryEquiv, Fin.ext_iff]
  rw [h1]
  have hlt (n : Fin (2 ^ K)) : n.val / M < 2 ^ K / M + 1 :=
    Nat.div_lt_of_lt_mul ((n.isLt).trans (Nat.lt_mul_div_succ (2 ^ K) hM))
  have hf : ∀ n ∈ Finset.univ.filter (fun n : Fin (2 ^ K) => n.val % M = a.val),
      (⟨n.val / M, hlt n⟩ : Fin (2 ^ K / M + 1)) ∈ Finset.univ := fun _ _ => mem_univ _
  have hinj : ∀ n₁ ∈ Finset.univ.filter (fun n : Fin (2 ^ K) => n.val % M = a.val),
      ∀ n₂ ∈ Finset.univ.filter (fun n : Fin (2 ^ K) => n.val % M = a.val),
      (⟨n₁.val / M, hlt n₁⟩ : Fin (2 ^ K / M + 1)) = ⟨n₂.val / M, hlt n₂⟩ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [mem_filter] at hn₁ hn₂
    have hd : n₁.val / M = n₂.val / M := congrArg Fin.val heq
    apply Fin.ext
    rw [← Nat.div_add_mod n₁.val M, ← Nat.div_add_mod n₂.val M, hd, hn₁.2, hn₂.2]
  simpa using Finset.card_le_card_of_injOn _ hf hinj

private lemma sum_modIdx_eq_sum_card_mul {K M : ℕ} (hM : 0 < M) (g : Fin M → ℝ) :
    ∑ v : BitString K, g (modIdx hM v) =
      ∑ a : Fin M, (#{v : BitString K | modIdx hM v = a} : ℝ) * g a := by
  calc ∑ v : BitString K, g (modIdx hM v)
      = ∑ v : BitString K, ∑ a : Fin M, if modIdx hM v = a then g a else 0 :=
        Finset.sum_congr rfl fun v _ => by simp
    _ = ∑ a : Fin M, ∑ v : BitString K, if modIdx hM v = a then g a else 0 := Finset.sum_comm
    _ = ∑ a : Fin M, (#{v : BitString K | modIdx hM v = a} : ℝ) * g a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Upper expectation bound under modular uniform sampling. -/
theorem modIdx_expect_le {K M : ℕ} (hM : 0 < M) (g : Fin M → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (∑ v : BitString K, g (modIdx hM v)) / (2 : ℝ) ^ K ≤
      (1 + (M : ℝ) / (2 : ℝ) ^ K) * ((∑ a : Fin M, g a) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hpt (a : Fin M) : (#{v : BitString K | modIdx hM v = a} : ℝ) ≤
      ((2 : ℝ) ^ K / (M : ℝ) + 1) := by
    have hnat := Nat.cast_le (α := ℝ).mpr (card_filter_binaryValue_mod_eq_le (K := K) hM a)
    have hdiv : ((2 ^ K / M : ℕ) : ℝ) ≤ (2 : ℝ) ^ K / (M : ℝ) := by
      rw [le_div_iff₀ hMpos]
      exact_mod_cast Nat.div_mul_le_self (2 ^ K) M
    push_cast at hnat
    linarith
  rw [sum_modIdx_eq_sum_card_mul hM g, div_le_iff₀ h2pos]
  calc ∑ a : Fin M, (#{v : BitString K | modIdx hM v = a} : ℝ) * g a
      ≤ ∑ a : Fin M, ((2 : ℝ) ^ K / (M : ℝ) + 1) * g a :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hpt a) (hg a)
    _ = ((2 : ℝ) ^ K / (M : ℝ) + 1) * ∑ a : Fin M, g a := by rw [← Finset.mul_sum]
    _ = (1 + (M : ℝ) / (2 : ℝ) ^ K) * ((∑ a : Fin M, g a) / (M : ℝ)) * (2 : ℝ) ^ K := by
        field_simp

/-- Lower expectation bound under modular uniform sampling. -/
theorem modIdx_expect_ge {K M : ℕ} (hM : 0 < M) (g : Fin M → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (1 - (M : ℝ) / (2 : ℝ) ^ K) * ((∑ a : Fin M, g a) / (M : ℝ)) ≤
      (∑ v : BitString K, g (modIdx hM v)) / (2 : ℝ) ^ K := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hpt (a : Fin M) : (2 : ℝ) ^ K / (M : ℝ) - 1 ≤
      (#{v : BitString K | modIdx hM v = a} : ℝ) := by
    have hnat := Nat.cast_le (α := ℝ).mpr (card_filter_binaryValue_mod_eq_ge (K := K) hM a)
    have hlt : 2 ^ K < (2 ^ K / M + 1) * M :=
      (Nat.lt_mul_div_succ (2 ^ K) hM).trans_eq (Nat.mul_comm _ _)
    have hlt' : (2 : ℝ) ^ K < ((2 ^ K / M : ℕ) + 1 : ℝ) * (M : ℝ) := by exact_mod_cast hlt
    have hdiv : (2 : ℝ) ^ K / (M : ℝ) - 1 < ((2 ^ K / M : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hMpos]
      exact hlt'
    linarith
  rw [sum_modIdx_eq_sum_card_mul hM g, le_div_iff₀ h2pos]
  calc (1 - (M : ℝ) / (2 : ℝ) ^ K) * ((∑ a : Fin M, g a) / (M : ℝ)) * (2 : ℝ) ^ K
      = ((2 : ℝ) ^ K / (M : ℝ) - 1) * ∑ a : Fin M, g a := by field_simp
    _ = ∑ a : Fin M, ((2 : ℝ) ^ K / (M : ℝ) - 1) * g a := by rw [Finset.mul_sum]
    _ ≤ ∑ a : Fin M, (#{v : BitString K | modIdx hM v = a} : ℝ) * g a :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hpt a) (hg a)

end Cslib.Complexity.PrivateCoinCollapse
