/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0FourierL1
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.BooleanAnalysis.MeanWeight
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.BoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Raz–Tal Distribution and `AC⁰` Indistinguishability

This module develops a self-contained, purely finite-sum formalization of the discrete Raz–Tal
distribution `discreteRTProb n` (without measure theory) and its unconditional `AC⁰`
indistinguishability bound after [RazTal2022]:

1. The discrete Raz–Tal distribution `discreteRTProb n` on `BitString (2 * 2 ^ n)` with
   `t = N ^ 11` independent uniform Rademacher steps and `ε = 1 / (112 * Real.log N)`, rounded
   via `Cslib.BitString.meanWeight`, together with its exact finite Hoeffding tail
   ([RazTal2022], [Hoeffding1963]).
2. Unconditional `AC⁰` indistinguishability (`discreteRT_ac0_indistinguishable`) via stopped-walk
   telescoping, the level-2 shifted Hessian bound from `AC0FourierL1`, and cubic-and-higher tail
   truncation ([RazTal2022], [Tal2017], [Hastad1986]).

**Scope note:** This module proves the discrete `AC⁰` indistinguishability step of [RazTal2022];
it does not formalize the quantum Forrelation algorithm or the full `BQP^O ⊄ PH^O` oracle
separation (tracked in [#12064](https://github.com/cslib-community/cslib-frontier/issues/12064)).

## Main definitions

* `Cslib.Circuits.Boolean.Forrelation.rtSteps`, `Cslib.Circuits.Boolean.Forrelation.rtEps`: walk
  length `N ^ 11` and variance parameter `1 / (112 * log N)`.
* `Cslib.Circuits.Boolean.Forrelation.discreteRTProb`: finite probability mass of the discrete
  Raz–Tal distribution on `BitString (2 * 2 ^ n)`.
* `Cslib.Circuits.Boolean.Forrelation.rtAC0Bound`: explicit `AC⁰` indistinguishability upper bound.

## Main results

* `Cslib.Circuits.Boolean.Forrelation.discreteRTProb_nonneg`,
  `Cslib.Circuits.Boolean.Forrelation.sum_discreteRTProb`: `discreteRTProb n` is a probability
  distribution on `BitString (2 * 2 ^ n)`.
* `Cslib.Circuits.Boolean.Forrelation.discreteRT_ac0_indistinguishable`: unconditional `AC⁰`
  indistinguishability bound after [RazTal2022].

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [R. Raz and A. Tal, *Oracle separation of BQP and PH*][RazTal2022]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.Circuits.Boolean.Forrelation

open Cslib.BitString Cslib.Circuits.Boolean Finset
open scoped BigOperators

/-! ### Section 1: Discrete Raz–Tal distribution and exact Hoeffding tail -/

/-- Character orthogonality for the binary dot product in `ℝ` using `signVal`. -/
private theorem sum_signVal_dotProduct {n : ℕ} (w : BitString n) :
    ∑ y : BitString n, signVal (w ⬝ᵥ y) = if w = 0 then (2 : ℝ) ^ n else 0 := by
  have h := BitString.sum_ite_dotProduct (R := ℝ) w
  simpa only [signVal, Fintype.card_fin] using h

/-- Expectation of `signVal (g y₁) * signVal (g y₂)` over uniform `g : ι → Bool`. -/
private theorem expect_signVal_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (y₁ y₂ : ι) :
    𝔼 g : ι → Bool, signVal (g y₁) * signVal (g y₂) = if y₁ = y₂ then 1 else 0 := by
  have h : (fun g : ι → Bool => signVal (g y₁) * signVal (g y₂)) =
      fun g => chi ℝ {y₁} g * chi ℝ {y₂} g := funext fun g => by rw [chi_singleton, chi_singleton]
  rw [h, expect_chi_mul_chi]; simp only [singleton_inj]

/-- Number of discrete Raz–Tal walk steps: `t = N ^ 11` where `N = 2 ^ n`. -/
@[expose] def rtSteps (n : ℕ) : ℕ := (2 ^ n) ^ 11

/-- Variance parameter `ε = 1 / (112 * Real.log (2 ^ n))` of the discrete Raz–Tal walk. -/
@[expose] noncomputable def rtEps (n : ℕ) : ℝ := (112 * Real.log ((2 : ℝ) ^ n))⁻¹

/-- Coordinatewise clamping to `[-1, 1]`. -/
private noncomputable def trunc1 (u : ℝ) : ℝ := max (-1) (min 1 u)

private theorem abs_trunc1_le_one (u : ℝ) : |trunc1 u| ≤ 1 :=
  abs_le.2 ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 u)⟩

private theorem trunc1_eq_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) : trunc1 u = u := by
  simp only [trunc1, min_eq_right (le_of_abs_le hu), max_eq_right (neg_le_of_abs_le hu)]

/-- Canonical bijection between `BitString n ⊕ BitString n` and `Fin (2 * 2 ^ n)`. -/
private def idxEquiv (n : ℕ) : (BitString n ⊕ BitString n) ≃ Fin (2 * 2 ^ n) where
  toFun
    | .inl a => ⟨(BitString.equivFin n a).val, by have := (BitString.equivFin n a).isLt; omega⟩
    | .inr b => ⟨2 ^ n + (BitString.equivFin n b).val, by
        have := (BitString.equivFin n b).isLt; omega⟩
  invFun idx :=
    if h : idx.val < 2 ^ n then .inl ((BitString.equivFin n).symm ⟨idx.val, h⟩)
    else .inr ((BitString.equivFin n).symm ⟨idx.val - 2 ^ n, by omega⟩)
  left_inv
    | .inl a => by simp only [(BitString.equivFin n a).isLt, ↓reduceDIte, Fin.eta,
        Equiv.symm_apply_apply]
    | .inr b => by simp only [show ¬ (2 ^ n + (BitString.equivFin n b).val < 2 ^ n) by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
  right_inv idx := by
    by_cases h : idx.val < 2 ^ n
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]; ext; dsimp only; omega

/-- Single-step `U`-coordinate increment `√(ε / t) * signVal (s a)`. -/
private noncomputable def stepU (n : ℕ) (s : BitString n → Bool) (a : BitString n) : ℝ :=
  Real.sqrt (rtEps n / (rtSteps n : ℝ)) * signVal (s a)

/-- Single-step `V`-coordinate increment
`√(ε / (t * N)) * ∑ a, signVal (a ⬝ᵥ b) * signVal (s a)`. -/
private noncomputable def stepV (n : ℕ) (s : BitString n → Bool) (b : BitString n) : ℝ :=
  Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) *
    ∑ a : BitString n, signVal (a ⬝ᵥ b) * signVal (s a)

/-- Combined single-step vector `W(s) ∈ ℝ^(2 N)`. -/
private noncomputable def stepW (n : ℕ) (s : BitString n → Bool) : Fin (2 * 2 ^ n) → ℝ :=
  fun idx => Sum.elim (stepU n s) (stepV n s) ((idxEquiv n).symm idx)

/-- Partial walk position after `j` steps: `Z_j(S) = ∑_{r < j} W(S r)`. -/
private noncomputable def walkPos (n j : ℕ)
    (S : Fin (rtSteps n) → (BitString n → Bool)) : Fin (2 * 2 ^ n) → ℝ :=
  fun idx => ∑ r : Fin (rtSteps n) with r.val < j, stepW n (S r) idx

/-- Final walk position after all `t = rtSteps n` steps. -/
private noncomputable def finalPos (n : ℕ)
    (S : Fin (rtSteps n) → (BitString n → Bool)) : Fin (2 * 2 ^ n) → ℝ :=
  walkPos n (rtSteps n) S

/-- Clamped vector `truncVec z i = trunc1 (z i)`. -/
private noncomputable def truncVec {M : ℕ} (z : Fin M → ℝ) : Fin M → ℝ :=
  fun i => trunc1 (z i)

/-- Exact finite probability mass of `x : BitString (2 * 2 ^ n)` under the discrete Raz–Tal
distribution, obtained by running `rtSteps n` independent uniform Rademacher steps, clamping
coordinates to `[-1, 1]`, and rounding independently via `Cslib.BitString.meanWeight`. -/
noncomputable def discreteRTProb (n : ℕ) (x : BitString (2 * 2 ^ n)) : ℝ :=
  𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
    meanWeight (truncVec (finalPos n S)) x

/-- The discrete Raz–Tal probability masses are nonnegative. -/
theorem discreteRTProb_nonneg (n : ℕ) (x : BitString (2 * 2 ^ n)) : 0 ≤ discreteRTProb n x :=
  expect_nonneg fun _ _ => meanWeight_nonneg (fun _ => abs_trunc1_le_one _) x

/-- The discrete Raz–Tal probability masses sum to `1`. -/
theorem sum_discreteRTProb (n : ℕ) : ∑ x : BitString (2 * 2 ^ n), discreteRTProb n x = 1 := by
  simp only [discreteRTProb]
  rw [← expect_sum_comm]
  simp_rw [sum_meanWeight]
  exact expect_const univ_nonempty 1

/-- Expectation of any real functional `h : BitString (2 * 2 ^ n) → ℝ` under `discreteRTProb n`
equals the expectation over walk trajectories of `multilinearExt h (truncVec (finalPos n S))`. -/
private theorem sum_discreteRTProb_mul (n : ℕ) (h : BitString (2 * 2 ^ n) → ℝ) :
    ∑ x : BitString (2 * 2 ^ n), discreteRTProb n x * h x =
      𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
        multilinearExt h (truncVec (finalPos n S)) := by
  simp only [discreteRTProb, expect_mul]
  rw [← expect_sum_comm]
  exact expect_congr rfl fun S _ => sum_meanWeight_mul_eq_sum_fourierCoeff _ h

/-! #### Elementary analytic bounds for `rtEps` and Hoeffding's lemma -/

private theorem rtEps_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rtEps n := by
  have hlog : 0 < Real.log ((2 : ℝ) ^ n) := by
    rw [Real.log_pow]; exact mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))
  rw [rtEps]; positivity

private theorem rtEps_lt_one_div_56 {n : ℕ} (hn : 1 ≤ n) : rtEps n < 1 / 56 := by
  have hlog : (1 / 2 : ℝ) < Real.log ((2 : ℝ) ^ n) := by
    rw [Real.log_pow]
    nlinarith [Real.log_two_gt_d9, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  rw [rtEps, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith

private theorem exp_neg_inv_eight_rtEps {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(1 / (8 * rtEps n))) = (((2 : ℝ) ^ n) ^ 14)⁻¹ := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlog : Real.log ((2 : ℝ) ^ n) ≠ 0 := by
    rw [Real.log_pow]; exact (mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))).ne'
  have harg : -(1 / (8 * rtEps n)) = (-14 : ℝ) * Real.log ((2 : ℝ) ^ n) := by
    rw [rtEps]; field_simp; ring
  rw [harg, mul_comm, ← Real.rpow_def_of_pos hN, show (-14 : ℝ) = ((-14 : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast, zpow_neg, show (14 : ℤ) = (14 : ℕ) by rfl, zpow_natCast]

/-- Single-step MGF bound: for every coordinate `idx : Fin (2 * 2 ^ n)` and every `lam : ℝ`,
`𝔼 s, exp (lam * stepW n s idx) ≤ exp (lam ^ 2 * rtEps n / (2 * rtSteps n))`. -/
private theorem expect_exp_stepW_le {n : ℕ} (hn : 1 ≤ n) (idx : Fin (2 * 2 ^ n)) (lam : ℝ) :
    𝔼 s : BitString n → Bool, Real.exp (lam * stepW n s idx) ≤
      Real.exp (lam ^ 2 * rtEps n / (2 * (rtSteps n : ℝ))) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have ht : (0 : ℝ) < (rtSteps n : ℝ) := by
    rw [rtSteps]
    positivity
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp only [stepW]
  cases (idxEquiv n).symm idx with
  | inl a =>
    simp only [Sum.elim_inl, stepU]
    set c := Real.sqrt (rtEps n / (rtSteps n : ℝ))
    have hrew : ∀ s : BitString n → Bool,
        c * signVal (s a) = ∑ a' : BitString n, (if a' = a then c else 0) * signVal (s a') :=
      fun s => by simp
    simp_rw [hrew]
    refine (expect_exp_mul_sum_mul_signVal_le (fun a' => if a' = a then c else 0) lam).trans_eq ?_
    congr 1
    simp only [ite_pow, zero_pow two_ne_zero, sum_ite_eq', mem_univ, ↓reduceIte, c,
      Real.sq_sqrt (by positivity : 0 ≤ rtEps n / (rtSteps n : ℝ))]
    ring
  | inr b =>
    simp only [Sum.elim_inr, stepV]
    set c := Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n))
    have hrew : ∀ s : BitString n → Bool,
        c * ∑ a : BitString n, signVal (a ⬝ᵥ b) * signVal (s a) =
          ∑ a : BitString n, (c * signVal (a ⬝ᵥ b)) * signVal (s a) := fun s => by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [hrew]
    refine (expect_exp_mul_sum_mul_signVal_le (fun a => c * signVal (a ⬝ᵥ b)) lam).trans_eq ?_
    congr 1
    have hsq : ∑ a : BitString n, (c * signVal (a ⬝ᵥ b)) ^ 2 = rtEps n / (rtSteps n : ℝ) := by
      simp only [mul_pow, signVal_sq, mul_one, sum_const, card_univ, BitString.card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, c,
        Real.sq_sqrt (by positivity : 0 ≤ rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n))]
      field_simp
    rw [hsq]
    ring

/-- Prefix walk MGF bound: `𝔼 S, exp (lam * walkPos n j S idx) ≤ exp (lam ^ 2 * rtEps n / 2)`. -/
private theorem expect_exp_walkPos_le {n j : ℕ} (hn : 1 ≤ n)
    (idx : Fin (2 * 2 ^ n)) (lam : ℝ) :
    𝔼 S : Fin (rtSteps n) → (BitString n → Bool), Real.exp (lam * walkPos n j S idx) ≤
      Real.exp (lam ^ 2 * rtEps n / 2) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have ht : (0 : ℝ) < (rtSteps n : ℝ) := by rw [rtSteps]; positivity
  refine (Cslib.Probability.expect_exp_mul_sum_pi_le
    (univ.filter fun r : Fin (rtSteps n) => r.val < j)
    (fun _ s => stepW n s idx) (fun _ => rtEps n / (rtSteps n : ℝ)) lam fun _ _ =>
      (expect_exp_stepW_le hn idx lam).trans_eq (congrArg Real.exp (by ring))).trans
    (Real.exp_le_exp.2 ?_)
  have hle : (#(univ.filter fun r : Fin (rtSteps n) => r.val < j) : ℝ) ≤ (rtSteps n : ℝ) := by
    exact_mod_cast (card_le_univ _).trans_eq (by simp)
  rw [sum_const, nsmul_eq_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hle (by positivity)) (sq_nonneg lam)) (by norm_num)).trans_eq
    (by field_simp)

/-- **Pure-finite Hoeffding tail bound**: for every `n ≥ 1`, every prefix length `j`,
and every coordinate `idx : Fin (2 * 2 ^ n)`,
`𝔼 S, (if |walkPos n j S idx| > 1/2 then 1 else 0) ≤ 2 * Real.exp (- 1 / (8 * rtEps n))`. -/
private theorem hoeffding_walk_tail {n j : ℕ} (hn : 1 ≤ n)
    (idx : Fin (2 * 2 ^ n)) :
    (𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
        if (1 / 2 : ℝ) < |walkPos n j S idx| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(1 / (8 * rtEps n))) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  refine (Cslib.Probability.expect_ite_abs_gt_le_of_expect_exp_le heps (by norm_num)
    (expect_exp_walkPos_le hn idx _)
    ((expect_exp_walkPos_le hn idx _).trans_eq (by rw [neg_sq]))).trans_eq ?_
  congr 2
  field_simp
  ring

/-! ### Section 2: Single-step moments and unconditional `AC⁰` indistinguishability -/

/-- Pointwise deterministic bound on every single-step increment:
`|stepW n s idx| ≤ √(rtEps n * (2 ^ n) / rtSteps n)`. -/
private theorem abs_stepW_le {n : ℕ} (hn : 1 ≤ n) (s : BitString n → Bool) (idx : Fin (2 * 2 ^ n)) :
    |stepW n s idx| ≤ Real.sqrt (rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ)) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have ht : (0 : ℝ) < (rtSteps n : ℝ) := by rw [rtSteps]; positivity
  have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn]
  simp only [stepW]
  cases (idxEquiv n).symm idx with
  | inl a =>
    simp only [Sum.elim_inl, stepU, abs_mul, abs_signVal, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((div_le_div_iff_of_pos_right ht).2 (by nlinarith))
  | inr b =>
    simp only [Sum.elim_inr, stepV, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsum : |∑ a : BitString n, signVal (a ⬝ᵥ b) * signVal (s a)| ≤ (2 : ℝ) ^ n :=
      (abs_sum_le_sum_abs _ _).trans_eq <|
        (sum_congr rfl fun _ _ => by rw [abs_mul, abs_signVal, abs_signVal, mul_one]).trans (by
          rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat])
    have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc _ ≤ Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      _ = Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) *
            Real.sqrt (((2 : ℝ) ^ n) ^ 2) := by rw [Real.sqrt_sq hNpos.le]
      _ = Real.sqrt (rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp

/-- Every single-step coordinate has mean zero: `𝔼 s, stepW n s idx = 0`. -/
private theorem expect_stepW (n : ℕ) (idx : Fin (2 * 2 ^ n)) :
    𝔼 s : BitString n → Bool, stepW n s idx = 0 := by
  have hmean : ∀ a : BitString n, 𝔼 s : BitString n → Bool, signVal (s a) = 0 := fun a => by
    have h : (fun s : BitString n → Bool => signVal (s a)) = fun s => chi ℝ {a} s :=
      funext fun s => (chi_singleton a s).symm
    rw [h, expect_chi]
    simp only [(singleton_nonempty a).ne_empty, ↓reduceIte]
  simp only [stepW]
  cases (idxEquiv n).symm idx with
  | inl a => simp only [Sum.elim_inl, stepU, ← mul_expect, hmean, mul_zero]
  | inr b =>
    simp only [Sum.elim_inr, stepV, ← mul_expect, expect_sum_comm, hmean, mul_zero, sum_const_zero]

private theorem rtStepCov_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n)) := by
  have := rtEps_pos hn
  positivity

/-- Cross-block single-step covariance `𝔼 s, stepU n s a * stepV n s b`. -/
private theorem expect_stepU_mul_stepV {n : ℕ} (hn : 1 ≤ n) (a b : BitString n) :
    𝔼 s : BitString n → Bool, stepU n s a * stepV n s b =
      (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) * signVal (a ⬝ᵥ b) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp only [stepU, stepV]
  set c₁ := Real.sqrt (rtEps n / (rtSteps n : ℝ))
  set c₂ := Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n))
  have hprod_c : c₁ * c₂ = rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n)) := by
    rw [← Real.sqrt_mul (by positivity),
      show rtEps n / (rtSteps n : ℝ) * (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) =
        (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt hN.le]
        ring,
      Real.sqrt_sq (rtStepCov_nonneg hn)]
  have hrew : ∀ s : BitString n → Bool,
      c₁ * signVal (s a) * (c₂ * ∑ a', signVal (a' ⬝ᵥ b) * signVal (s a')) =
      (c₁ * c₂) * ∑ a', signVal (a' ⬝ᵥ b) * (signVal (s a) * signVal (s a')) := fun s => by
    calc _ = (c₁ * c₂) * (signVal (s a) * ∑ a', signVal (a' ⬝ᵥ b) * signVal (s a')) := by ring
      _ = (c₁ * c₂) * ∑ a', signVal (a' ⬝ᵥ b) * (signVal (s a) * signVal (s a')) := by
          rw [mul_sum]
          congr 1
          exact sum_congr rfl fun _ _ => by ring
  simp_rw [hrew]
  rw [← mul_expect, expect_sum_comm, hprod_c]
  congr 1
  have ht' : ∀ a', (𝔼 s : BitString n → Bool,
      signVal (a' ⬝ᵥ b) * (signVal (s a) * signVal (s a'))) =
      if a' = a then signVal (a ⬝ᵥ b) else 0 := fun a' => by
    rw [← mul_expect, expect_signVal_mul_apply]
    by_cases ha : a' = a
    · subst ha
      simp only [↓reduceIte, mul_one]
    · simp only [ha, Ne.symm ha, ↓reduceIte, mul_zero]
  simp_rw [ht']
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]

/-- Off-diagonal `V`-block covariance vanishes for `b₁ ≠ b₂`. -/
private theorem expect_stepV_mul_stepV_of_ne {n : ℕ} {b₁ b₂ : BitString n} (hb : b₁ ≠ b₂) :
    𝔼 s : BitString n → Bool, stepV n s b₁ * stepV n s b₂ = 0 := by
  simp only [stepV]
  set c₂ := Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n))
  have hrew : ∀ s : BitString n → Bool,
      c₂ * (∑ a₁, signVal (a₁ ⬝ᵥ b₁) * signVal (s a₁)) *
        (c₂ * ∑ a₂, signVal (a₂ ⬝ᵥ b₂) * signVal (s a₂)) =
      c₂ ^ 2 * ∑ a₁, ∑ a₂,
        (signVal (a₁ ⬝ᵥ b₁) * signVal (a₂ ⬝ᵥ b₂)) * (signVal (s a₁) * signVal (s a₂)) :=
    fun s => by
      rw [show c₂ * (∑ a₁, signVal (a₁ ⬝ᵥ b₁) * signVal (s a₁)) *
            (c₂ * ∑ a₂, signVal (a₂ ⬝ᵥ b₂) * signVal (s a₂)) =
          c₂ ^ 2 * ((∑ a₁, signVal (a₁ ⬝ᵥ b₁) * signVal (s a₁)) *
            ∑ a₂, signVal (a₂ ⬝ᵥ b₂) * signVal (s a₂)) by ring, sum_mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [hrew]
  rw [← mul_expect, expect_sum_comm]
  have hinner : ∀ a₁ : BitString n, (𝔼 s : BitString n → Bool, ∑ a₂,
      (signVal (a₁ ⬝ᵥ b₁) * signVal (a₂ ⬝ᵥ b₂)) * (signVal (s a₁) * signVal (s a₂))) =
      signVal ((b₁ + b₂) ⬝ᵥ a₁) := fun a₁ => by
    rw [expect_sum_comm]
    have ht' : ∀ a₂, (𝔼 s : BitString n → Bool,
        (signVal (a₁ ⬝ᵥ b₁) * signVal (a₂ ⬝ᵥ b₂)) * (signVal (s a₁) * signVal (s a₂))) =
        if a₂ = a₁ then signVal ((b₁ + b₂) ⬝ᵥ a₁) else 0 := fun a₂ => by
      rw [← mul_expect, expect_signVal_mul_apply]
      by_cases ha : a₂ = a₁
      · subst ha
        simp only [↓reduceIte, mul_one, add_dotProduct, Bool.add_eq_xor, signVal_xor,
          dotProduct_comm b₁ a₂, dotProduct_comm b₂ a₂]
      · simp only [ha, Ne.symm ha, ↓reduceIte, mul_zero]
    simp_rw [ht']
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [sum_signVal_dotProduct]
  have hne : b₁ + b₂ ≠ 0 := fun h =>
    hb (by simpa only [BitString.add_cancel_right, zero_add] using congrArg (· + b₂) h)
  simp only [hne, ↓reduceIte, mul_zero]

/-- Off-diagonal covariance bound: for distinct `i₁ ≠ i₂ : Fin (2 * 2 ^ n)`,
`|𝔼 s, stepW n s i₁ * stepW n s i₂| ≤ rtEps n / (rtSteps n * √(2 ^ n))`. -/
private theorem abs_expect_stepW_mul_le {n : ℕ} (hn : 1 ≤ n)
    {i₁ i₂ : Fin (2 * 2 ^ n)} (hne : i₁ ≠ i₂) :
    |𝔼 s : BitString n → Bool, stepW n s i₁ * stepW n s i₂| ≤
      rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n)) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have hrhs := rtStepCov_nonneg hn
  simp only [stepW]
  have hne' : (idxEquiv n).symm i₁ ≠ (idxEquiv n).symm i₂ := fun h =>
    hne ((idxEquiv n).symm.injective h)
  cases h1 : (idxEquiv n).symm i₁ with
  | inl a₁ =>
    cases h2 : (idxEquiv n).symm i₂ with
    | inl a₂ =>
      have ha : a₁ ≠ a₂ := fun h => hne' (by rw [h1, h2, h])
      simp only [Sum.elim_inl, stepU]
      have hmul : ∀ s : BitString n → Bool, Real.sqrt (rtEps n / (rtSteps n : ℝ)) * signVal (s a₁) *
          (Real.sqrt (rtEps n / (rtSteps n : ℝ)) * signVal (s a₂)) =
          (rtEps n / (rtSteps n : ℝ)) * (signVal (s a₁) * signVal (s a₂)) := fun s => by
        linear_combination (signVal (s a₁) * signVal (s a₂)) *
          Real.mul_self_sqrt (show 0 ≤ rtEps n / (rtSteps n : ℝ) by positivity)
      simp_rw [hmul]
      rw [← mul_expect, expect_signVal_mul_apply]
      simp only [ha, ↓reduceIte, mul_zero, abs_zero]
      exact hrhs
    | inr b =>
      simp only [Sum.elim_inl, Sum.elim_inr, expect_stepU_mul_stepV hn, abs_mul, abs_signVal,
        mul_one, abs_of_nonneg hrhs, le_rfl]
  | inr b₁ =>
    cases h2 : (idxEquiv n).symm i₂ with
    | inl a =>
      simp only [Sum.elim_inr, Sum.elim_inl]
      simp_rw [mul_comm (stepV n _ b₁)]
      simp only [expect_stepU_mul_stepV hn, abs_mul, abs_signVal, mul_one, abs_of_nonneg hrhs,
        le_rfl]
    | inr b₂ =>
      have hb : b₁ ≠ b₂ := fun h => hne' (by rw [h1, h2, h])
      simp only [Sum.elim_inr, expect_stepV_mul_stepV_of_ne hb, abs_zero]
      exact hrhs

/-- Stopped walk: freezes once any coordinate leaves `[-1/2, 1/2]`. -/
private noncomputable def stoppedWalk (n : ℕ) :
    ℕ → (Fin (rtSteps n) → (BitString n → Bool)) → (Fin (2 * 2 ^ n) → ℝ)
  | 0, _ => 0
  | j + 1, S =>
    let prev := stoppedWalk n j S
    if hj : j < rtSteps n then if ∀ i, |prev i| ≤ 1 / 2 then prev + stepW n (S ⟨j, hj⟩) else prev
    else prev

private theorem stoppedWalk_eq_of_eq_lt {n j : ℕ}
    {S₁ S₂ : Fin (rtSteps n) → (BitString n → Bool)}
    (h : ∀ r : Fin (rtSteps n), r.val < j → S₁ r = S₂ r) :
    stoppedWalk n j S₁ = stoppedWalk n j S₂ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [stoppedWalk, ih fun r hr => h r (Nat.lt_succ_of_lt hr)]
    split_ifs with hj _
    · rw [h ⟨j, hj⟩ (Nat.lt_succ_self j)]
    all_goals rfl

private theorem stoppedWalk_eq_walkPos_of_inBox {n j : ℕ}
    (S : Fin (rtSteps n) → (BitString n → Bool)) (hj : j ≤ rtSteps n)
    (hbox : ∀ r ≤ j, ∀ i, |walkPos n r S i| ≤ 1 / 2) : stoppedWalk n j S = walkPos n j S := by
  induction j with
  | zero => funext i; simp only [stoppedWalk, walkPos, Pi.zero_apply, Nat.not_lt_zero,
      filter_false, sum_empty]
  | succ j ih =>
    have hprev := ih (Nat.le_of_succ_le hj) (fun r hr => hbox r (Nat.le_succ_of_le hr))
    have hlt : j < rtSteps n := hj
    have hbox_j : ∀ i, |stoppedWalk n j S i| ≤ 1 / 2 := by rw [hprev]; exact hbox j (Nat.le_succ j)
    have hstep : stoppedWalk n (j + 1) S = stoppedWalk n j S + stepW n (S ⟨j, hlt⟩) := by
      simp only [stoppedWalk, hlt, ↓reduceDIte]; exact ite_eq_left_iff.2 fun h => absurd hbox_j h
    rw [hstep, hprev]; funext i; simp only [Pi.add_apply, walkPos]
    have hfilt : (univ.filter fun r : Fin (rtSteps n) => r.val < j + 1) =
        insert ⟨j, hlt⟩ (univ.filter fun r : Fin (rtSteps n) => r.val < j) := by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hfilt, sum_insert (by simp only [mem_filter, mem_univ, true_and, lt_self_iff_false,
      not_false_eq_true]), add_comm]

private theorem abs_stoppedWalk_le_one {n : ℕ} (hn : 1 ≤ n) :
    ∀ (j : ℕ) (S : Fin (rtSteps n) → (BitString n → Bool)) (i : Fin (2 * 2 ^ n)),
      |stoppedWalk n j S i| ≤ 1 := by
  have hstep_le : ∀ s i, |stepW n s i| ≤ 1 / 2 := fun s i => by
    have hN : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    have hsq : rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ) ≤ (1 / 2) ^ 2 := by
      rw [show (rtSteps n : ℝ) = ((2 : ℝ) ^ n) ^ 11 by simp only [rtSteps, Nat.cast_pow,
        Nat.cast_ofNat], div_le_iff₀ (by positivity)]
      nlinarith [rtEps_lt_one_div_56 hn, le_self_pow₀ (by linarith : (1 : ℝ) ≤ (2 : ℝ) ^ n)
        (by norm_num : 11 ≠ 0)]
    exact (abs_stepW_le hn s i).trans
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num)))
  intro j; induction j with
  | zero => intro S i; simp only [stoppedWalk, Pi.zero_apply, abs_zero, zero_le_one]
  | succ j ih =>
    intro S i; simp only [stoppedWalk]
    split_ifs with hj hbox
    · simp only [Pi.add_apply]; linarith [abs_add_le (stoppedWalk n j S i) (stepW n (S ⟨j, hj⟩) i),
        hbox i, hstep_le (S ⟨j, hj⟩) i]
    all_goals exact ih S i

/-- Cubic-and-higher tail bound for a single step `w` with `|w i| ≤ δ` inside `[-1/2, 1/2]^M`. -/
private theorem sum_ge_three_shiftedCoeff_le {M : ℕ} {f : BitString M → ℝ}
    (hf : ∀ x, |f x| ≤ 1) {z w : Fin M → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hw : ∀ i, |w i| ≤ δ) (hsmall : 2 * (M : ℝ) * δ ≤ 1 / 2) :
    |∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff f z T * ∏ i ∈ T, w i| ≤
      2 * (2 * (M : ℝ) * δ) ^ 3 := by
  have hstep1 : |∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff f z T * ∏ i ∈ T, w i| ≤
      ∑ k ∈ Ico 3 (M + 1), (2 * (M : ℝ) * δ) ^ k := by
    calc |∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff f z T * ∏ i ∈ T, w i|
        ≤ ∑ T : Finset (Fin M) with 3 ≤ #T, |shiftedCoeff f z T * ∏ i ∈ T, w i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ T : Finset (Fin M) with 3 ≤ #T, (2 * δ) ^ #T := sum_le_sum fun T _ => by
          rw [abs_mul, abs_prod, mul_pow]
          have hprod : ∏ i ∈ T, |w i| ≤ δ ^ #T :=
            (show ∏ i ∈ T, |w i| ≤ ∏ _i ∈ T, δ by gcongr with i; exact hw i).trans_eq (prod_const δ)
          exact mul_le_mul (abs_shiftedCoeff_le_two_pow hf hz T) hprod
            (by positivity) (by positivity)
      _ = ∑ k ∈ Ico 3 (M + 1), ∑ _T ∈ (univ.filter fun T : Finset (Fin M) => #T = k),
            (2 * δ) ^ k := by
          rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Ico 3 (M + 1)) (fun T hT =>
            mem_Ico.2 ⟨(mem_filter.1 hT).2, Nat.lt_succ_of_le (by
              simpa only [card_univ, Fintype.card_fin] using card_le_univ T)⟩)]
          refine sum_congr rfl fun k hk => ?_
          have hf' : (univ.filter fun T : Finset (Fin M) => 3 ≤ #T).filter (fun T => #T = k) =
              univ.filter fun T : Finset (Fin M) => #T = k := by
            ext T; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_Ico.1 hk).1, h⟩⟩
          rw [hf']; exact sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2]
      _ ≤ ∑ k ∈ Ico 3 (M + 1), (2 * (M : ℝ) * δ) ^ k := sum_le_sum fun k _ => by
          rw [sum_const, nsmul_eq_mul]
          have hc : #(univ.filter fun T : Finset (Fin M) => #T = k) = M.choose k := by
            rw [show (univ.filter fun T : Finset (Fin M) => #T = k) =
                (univ : Finset (Fin M)).powersetCard k by
              ext T; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ],
              card_powersetCard, card_univ, Fintype.card_fin]
          have hch : (M.choose k : ℝ) ≤ (M : ℝ) ^ k :=
            (Nat.choose_le_pow_div (α := ℝ) k M).trans
              (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k))
          rw [hc]
          calc (M.choose k : ℝ) * (2 * δ) ^ k ≤ (M : ℝ) ^ k * (2 * δ) ^ k :=
                mul_le_mul_of_nonneg_right hch (by positivity)
            _ = (2 * (M : ℝ) * δ) ^ k := by rw [← mul_pow]; ring_nf
  set r := 2 * (M : ℝ) * δ
  have hr0 : 0 ≤ r := by positivity
  have hsum_nn : 0 ≤ ∑ k ∈ Ico 3 (M + 1), r ^ k := sum_nonneg fun _ _ => pow_nonneg hr0 _
  have hmul : (1 - r) * ∑ k ∈ Ico 3 (M + 1), r ^ k ≤ r ^ 3 := by
    by_cases hM3 : 3 ≤ M + 1
    · linarith [geom_sum_Ico_mul (x := r) hM3, pow_nonneg hr0 (M + 1)]
    · rw [Ico_eq_empty_of_le (by omega), sum_empty, mul_zero]; exact pow_nonneg hr0 3
  nlinarith

/-- Split a sum over all subsets of `Fin M` into cardinality `0`, `1`, `2`, and `≥ 3`. -/
private theorem sum_card_split_three {M : ℕ} (φ : Finset (Fin M) → ℝ) :
    ∑ T : Finset (Fin M), φ T =
      φ ∅ + (∑ T with #T = 1, φ T) + (∑ T with #T = 2, φ T) + (∑ T with 3 ≤ #T, φ T) := by
  have h1 := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin M)))
    (fun T => #T = 0) φ
  have h2 := sum_filter_add_sum_filter_not (univ.filter fun T : Finset (Fin M) => ¬ #T = 0)
    (fun T => #T = 1) φ
  have h3 := sum_filter_add_sum_filter_not ((univ.filter fun T : Finset (Fin M) =>
    ¬ #T = 0).filter fun T => ¬ #T = 1) (fun T => #T = 2) φ
  rw [show (univ.filter fun T : Finset (Fin M) => #T = 0) = {∅} by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero], sum_singleton] at h1
  have hf : ∀ (P : Finset (Fin M) → Prop) [DecidablePred P] (Q : Finset (Fin M) → Prop)
      [DecidablePred Q], (∀ T, P T ↔ Q T) → univ.filter P = univ.filter Q :=
    fun _ _ _ _ h => by
      ext T
      simp only [mem_filter, mem_univ, true_and, h]
  simp only [filter_filter] at h2 h3
  rw [hf (fun T => (¬ #T = 0 ∧ ¬ #T = 1) ∧ #T = 2) (fun T => #T = 2) (fun T => by omega),
    hf (fun T => (¬ #T = 0 ∧ ¬ #T = 1) ∧ ¬ #T = 2) (fun T => 3 ≤ #T) (fun T => by omega)] at h3
  rw [hf (fun T => ¬ #T = 0 ∧ #T = 1) (fun T => #T = 1) (fun T => by omega)] at h2
  linarith

/-- Truncation vs stopped-walk coupling bound for any bounded `g : BitString (2 * 2 ^ n) → ℝ`. -/
private theorem discreteRT_trunc_sub_stopped_le {n : ℕ} (hn : 1 ≤ n)
    {g : BitString (2 * 2 ^ n) → ℝ} (hg_le : ∀ x, |g x| ≤ 1) :
    |𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
      (multilinearExt g (truncVec (finalPos n traj)) -
        multilinearExt g (stoppedWalk n (rtSteps n) traj))| ≤
      8 * ((rtSteps n : ℝ) + 1) * (2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 14 := by
  let M := 2 * 2 ^ n
  have hpt : ∀ traj : Fin (rtSteps n) → (BitString n → Bool),
      |multilinearExt g (truncVec (finalPos n traj)) -
        multilinearExt g (stoppedWalk n (rtSteps n) traj)| ≤
        2 * ∑ r ∈ range (rtSteps n + 1), ∑ i : Fin M,
          if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0 := fun traj => by
    by_cases hall : ∀ r ≤ rtSteps n, ∀ i : Fin M, |walkPos n r traj i| ≤ 1 / 2
    · rw [stoppedWalk_eq_walkPos_of_inBox traj le_rfl hall,
        show truncVec (finalPos n traj) = walkPos n (rtSteps n) traj from
          funext fun i => trunc1_eq_of_abs_le_one ((hall _ le_rfl i).trans (by norm_num)),
        sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split_ifs <;> norm_num)
    · push Not at hall
      obtain ⟨r₀, hr₀, i₀, hi₀⟩ := hall
      have h1 : |multilinearExt g (truncVec (finalPos n traj))| ≤ 1 :=
        abs_multilinearExt_le hg_le (fun i => abs_trunc1_le_one (finalPos n traj i))
      have h2 : |multilinearExt g (stoppedWalk n (rtSteps n) traj)| ≤ 1 :=
        abs_multilinearExt_le hg_le (abs_stoppedWalk_le_one hn (rtSteps n) traj)
      have hge_in : (1 : ℝ) ≤ ∑ i : Fin M,
          if (1 / 2 : ℝ) < |walkPos n r₀ traj i| then (1 : ℝ) else 0 := by
        simpa only [hi₀, ↓reduceIte] using single_le_sum
          (f := fun i : Fin M => if (1 / 2 : ℝ) < |walkPos n r₀ traj i| then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (mem_univ i₀)
      have hge : (1 : ℝ) ≤ ∑ r ∈ range (rtSteps n + 1), ∑ i : Fin M,
          if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0 :=
        hge_in.trans (single_le_sum
          (f := fun r => ∑ i : Fin M, if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0)
          (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          (mem_range.2 (Nat.lt_succ_of_le hr₀)))
      linarith [abs_sub (multilinearExt g (truncVec (finalPos n traj)))
        (multilinearExt g (stoppedWalk n (rtSteps n) traj))]
  calc _ ≤ 𝔼 traj, |multilinearExt g (truncVec (finalPos n traj)) -
          multilinearExt g (stoppedWalk n (rtSteps n) traj)| := abs_expect_le _ _
    _ ≤ 𝔼 traj, 2 * ∑ r ∈ range (rtSteps n + 1), ∑ i : Fin M,
          if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0 :=
        expect_le_expect fun traj _ => hpt traj
    _ = 2 * ∑ r ∈ range (rtSteps n + 1), ∑ i : Fin M,
          𝔼 traj, (if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0) := by
        rw [← mul_expect, expect_sum_comm]
        congr 1
        exact sum_congr rfl fun r _ => expect_sum_comm _ _ _
    _ ≤ 2 * ∑ _r ∈ range (rtSteps n + 1), ∑ _i : Fin M, 2 * Real.exp (-(1 / (8 * rtEps n))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => sum_le_sum fun i _ =>
          hoeffding_walk_tail hn i) (by norm_num)
    _ = 8 * ((rtSteps n : ℝ) + 1) * (2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 14 := by
        rw [exp_neg_inv_eight_rtEps hn]
        simp only [sum_const, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul, M,
          Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- Single-step expected cubic-and-higher Taylor tail bound for `stepW n` inside `[-1/2, 1/2]^M`. -/
private theorem expect_stepW_cubic_tail_le {n : ℕ} (hn : 1 ≤ n)
    {g : BitString (2 * 2 ^ n) → ℝ} (hg_le : ∀ x, |g x| ≤ 1)
    {z : Fin (2 * 2 ^ n) → ℝ} (hbox : ∀ i, |z i| ≤ 1 / 2) :
    |𝔼 a : BitString n → Bool,
      ∑ T : Finset (Fin (2 * 2 ^ n)) with 3 ≤ #T,
        shiftedCoeff g z T * ∏ i ∈ T, stepW n a i| ≤
      128 / ((rtSteps n : ℝ) * (2 : ℝ) ^ n) := by
  let M := 2 * 2 ^ n
  set δ := Real.sqrt (rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ))
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have ht_eq : (rtSteps n : ℝ) = ((2 : ℝ) ^ n) ^ 11 := by
    simp only [rtSteps, Nat.cast_pow, Nat.cast_ofNat]
  have hδ_le : δ ≤ 1 / ((2 : ℝ) ^ n) ^ 5 := by
    have heps_le1 : rtEps n ≤ 1 := by linarith [rtEps_lt_one_div_56 hn]
    have hsq : rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ) ≤ (1 / ((2 : ℝ) ^ n) ^ 5) ^ 2 := by
      rw [ht_eq, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 11 by positivity]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have h2Mδ : 2 * (M : ℝ) * δ ≤ 4 / ((2 : ℝ) ^ n) ^ 4 := by
    rw [show (M : ℝ) = 2 * (2 : ℝ) ^ n by
      simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]]
    refine (mul_le_mul_of_nonneg_left hδ_le (by positivity)).trans_eq ?_
    field_simp
    ring
  have hsmall : 2 * (M : ℝ) * δ ≤ 1 / 2 :=
    h2Mδ.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      ((show (16 : ℝ) = 2 ^ 4 by norm_num).trans_le
        (pow_le_pow_left₀ (by norm_num) hN2 4))).trans (by norm_num))
  calc _ ≤ 𝔼 a : BitString n → Bool,
          |∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i| :=
        abs_expect_le _ _
    _ ≤ 𝔼 _a : BitString n → Bool, 2 * (2 * (M : ℝ) * δ) ^ 3 := expect_le_expect fun a _ =>
        sum_ge_three_shiftedCoeff_le hg_le hbox (Real.sqrt_nonneg _)
          (abs_stepW_le hn a) hsmall
    _ = 2 * (2 * (M : ℝ) * δ) ^ 3 := expect_const univ_nonempty _
    _ ≤ 2 * (4 / ((2 : ℝ) ^ n) ^ 4) ^ 3 := by gcongr
    _ = 128 / ((rtSteps n : ℝ) * (2 : ℝ) ^ n) := by
        rw [ht_eq]
        field_simp
        ring

/-- Single hybrid-step bound for `stoppedWalk` against an unbounded fan-in circuit `C`. -/
private theorem stoppedWalk_step_ac0_le {n d S s : ℕ} (hn : 1 ≤ n)
    (C : Circuit Unbounded.signature (2 * 2 ^ n) 1)
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ (2 * 2 ^ n) / (16 * s + 1) ^ (d + 1)) (j : Fin (rtSteps n)) :
    let f : BooleanFunction (2 * 2 ^ n) := fun x => C.eval Unbounded.interpretation x 0
    let g : BitString (2 * 2 ^ n) → ℝ := fun x => signVal (f x)
    |𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
      (multilinearExt g (stoppedWalk n (j.val + 1) traj) -
        multilinearExt g (stoppedWalk n j.val traj))| ≤
      (4 * rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
        Unbounded.ac0L1TwoBound (2 * 2 ^ n) (d + 1) (S + 2) s +
        128 / ((rtSteps n : ℝ) * (2 : ℝ) ^ n) := by
  intro f g
  let M := 2 * 2 ^ n
  have hC : C.Computes Unbounded.interpretation (single f) := fun x => funext fun k => by
    rw [Subsingleton.elim k 0]
    rfl
  have hg_le : ∀ x, |g x| ≤ 1 := fun x => (abs_signVal (f x)).le
  rw [← Fintype.expect_expect_update _ j]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun traj _ => ?_)
  set z := stoppedWalk n j.val traj
  have hign : ∀ a, stoppedWalk n j.val (Function.update traj j a) = z := fun a =>
    stoppedWalk_eq_of_eq_lt fun r hr =>
      Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ hr) a traj
  have hnext : ∀ a, stoppedWalk n (j.val + 1) (Function.update traj j a) =
      if ∀ i, |z i| ≤ 1 / 2 then z + stepW n a else z := fun a => by
    simp only [stoppedWalk, j.isLt, ↓reduceDIte, hign a]
    split_ifs
    · rw [show (⟨j.val, j.isLt⟩ : Fin (rtSteps n)) = j from Fin.eta j j.isLt, Function.update_self]
    · rfl
  by_cases hbox : ∀ i, |z i| ≤ 1 / 2
  · have hinc : ∀ a, multilinearExt g (stoppedWalk n (j.val + 1) (Function.update traj j a)) -
        multilinearExt g (stoppedWalk n j.val (Function.update traj j a)) =
      (∑ T : Finset (Fin M) with #T = 1, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i) +
      (∑ T : Finset (Fin M) with #T = 2, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i) +
      (∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i) := fun a => by
      rw [hnext a, hign a, ite_eq_left_iff.2 (fun h => absurd hbox h), multilinearExt_add,
        sum_card_split_three]
      rw [prod_empty, mul_one, shiftedCoeff_empty]
      ring
    simp_rw [hinc]
    rw [expect_add_distrib, expect_add_distrib]
    have hdeg1 : (𝔼 a : BitString n → Bool,
        ∑ T : Finset (Fin M) with #T = 1, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i) = 0 := by
      rw [expect_sum_comm]
      exact sum_eq_zero fun T hT => by
        obtain ⟨i, rfl⟩ := card_eq_one.1 (mem_filter.1 hT).2
        simp only [prod_singleton, ← mul_expect, expect_stepW, mul_zero]
    have hdeg2 : |𝔼 a : BitString n → Bool,
        ∑ T : Finset (Fin M) with #T = 2, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i| ≤
        (4 * rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
          Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s := by
      rw [expect_sum_comm]
      calc _ ≤ ∑ T : Finset (Fin M) with #T = 2,
              |𝔼 a : BitString n → Bool, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ T : Finset (Fin M) with #T = 2,
              (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) * |shiftedCoeff g z T| :=
            sum_le_sum fun T hT => by
              obtain ⟨i₁, i₂, hne, rfl⟩ := card_eq_two.1 (mem_filter.1 hT).2
              rw [← mul_expect, abs_mul, mul_comm |shiftedCoeff g z {i₁, i₂}|]
              simp_rw [prod_pair hne]
              exact mul_le_mul_of_nonneg_right (abs_expect_stepW_mul_le hn hne) (abs_nonneg _)
        _ = (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
              ∑ T : Finset (Fin M) with #T = 2, |shiftedCoeff g z T| := (mul_sum _ _ _).symm
        _ ≤ (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
              (4 * Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s) := mul_le_mul_of_nonneg_left
              (Unbounded.sum_abs_shiftedCoeff_two_le_of_computes hC hd hS hs hℓ2 hbox)
              (rtStepCov_nonneg hn)
        _ = (4 * rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
              Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s := by ring
    rw [hdeg1, zero_add]
    exact (abs_add_le _ _).trans (add_le_add hdeg2 (expect_stepW_cubic_tail_le hn hg_le hbox))
  · have hzero : ∀ a, multilinearExt g (stoppedWalk n (j.val + 1) (Function.update traj j a)) -
        multilinearExt g (stoppedWalk n j.val (Function.update traj j a)) = 0 := fun a => by
      rw [hnext a, hign a]
      simp only [hbox, ↓reduceIte, sub_self]
    simp_rw [hzero]
    rw [expect_const univ_nonempty, abs_zero]
    have hbn : 0 ≤ Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s := by
      rw [Unbounded.ac0L1TwoBound]
      positivity
    have := rtEps_pos hn
    positivity

/-- Explicit `AC⁰` indistinguishability upper bound for `discreteRTProb n` vs uniform on
`2 * 2 ^ n` bits at depth `d`, size `S`, and switching parameter `s`. -/
@[expose] noncomputable def rtAC0Bound (n d S s : ℕ) : ℝ :=
  (4 * rtEps n / Real.sqrt ((2 : ℝ) ^ n)) *
      Unbounded.ac0L1TwoBound (2 * 2 ^ n) (d + 1) (S + 2) s +
    128 / (2 : ℝ) ^ n +
    8 * ((rtSteps n : ℝ) + 1) * (2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 14

/-- **Unconditional `AC⁰` indistinguishability theorem for the discrete Raz–Tal distribution**
(step after [RazTal2022]; the full `BQP^O ⊄ PH^O` oracle separation is tracked in
[#12064](https://github.com/cslib-community/cslib-frontier/issues/12064)): for every unbounded
fan-in circuit `C : Circuit Unbounded.signature (2 * 2 ^ n) 1` of depth `≤ d` and size `≤ S`, and
every switching parameter `s ≥ 2` with `2 ≤ (2 * 2 ^ n) / (16 * s + 1) ^ (d + 1)`, the acceptance
probability difference between `discreteRTProb n` and the uniform distribution is at most
`rtAC0Bound n d S s / 2`. -/
theorem discreteRT_ac0_indistinguishable {n d S s : ℕ}
    (C : Circuit Unbounded.signature (2 * 2 ^ n) 1)
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ (2 * 2 ^ n) / (16 * s + 1) ^ (d + 1)) :
    |(∑ x : BitString (2 * 2 ^ n),
        discreteRTProb n x * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
      (𝔼 x : BitString (2 * 2 ^ n), bitVal ℝ (C.eval Unbounded.interpretation x 0))| ≤
      rtAC0Bound n d S s / 2 := by
  have hn : 1 ≤ n := by
    have hbase : 33 ≤ (16 * s + 1) ^ (d + 1) :=
      le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero d) _)
    have hmul : 2 * (16 * s + 1) ^ (d + 1) ≤ 2 * 2 ^ n :=
      (Nat.le_div_iff_mul_le (by omega)).1 hℓ2
    by_contra h
    have hpow : 2 ^ n = 1 := by rw [show n = 0 by omega, pow_zero]
    omega
  let M := 2 * 2 ^ n
  let f : BooleanFunction M := fun x => C.eval Unbounded.interpretation x 0
  let g : BitString M → ℝ := fun x => signVal (f x)
  have hg_le : ∀ x, |g x| ≤ 1 := fun x => (abs_signVal (f x)).le
  have hbit_diff :
      (∑ x : BitString M, discreteRTProb n x * bitVal ℝ (f x)) -
        (𝔼 x : BitString M, bitVal ℝ (f x)) =
        -((∑ x : BitString M, discreteRTProb n x * g x) - (𝔼 x : BitString M, g x)) / 2 := by
    have hbv : ∀ b : Bool, bitVal ℝ b = (1 - signVal b) / 2 := fun b => by
      linarith [signVal_eq_one_sub_two_mul_bitVal b]
    have h1 : ∑ x : BitString M, discreteRTProb n x * bitVal ℝ (f x) =
        (1 - ∑ x : BitString M, discreteRTProb n x * g x) / 2 := by
      have ht : ∀ x : BitString M, discreteRTProb n x * bitVal ℝ (f x) =
          (discreteRTProb n x - discreteRTProb n x * g x) / 2 := fun x => by
        rw [hbv (f x)]
        ring
      simp_rw [ht]
      rw [← sum_div, sum_sub_distrib, sum_discreteRTProb]
    have h2 : 𝔼 x : BitString M, bitVal ℝ (f x) = (1 - 𝔼 x : BitString M, g x) / 2 := by
      have ht : ∀ x : BitString M, bitVal ℝ (f x) = (1 - g x) / 2 := fun x => hbv (f x)
      simp_rw [ht]
      rw [← expect_div, expect_sub_distrib, expect_const univ_nonempty]
    rw [h1, h2]
    ring
  change |(∑ x : BitString M, discreteRTProb n x * bitVal ℝ (f x)) -
    (𝔼 x : BitString M, bitVal ℝ (f x))| ≤ rtAC0Bound n d S s / 2
  rw [hbit_diff, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [sum_discreteRTProb_mul, ← multilinearExt_zero g]
  have htri : |(𝔼 traj, multilinearExt g (truncVec (finalPos n traj))) - multilinearExt g 0| ≤
      |𝔼 traj, (multilinearExt g (truncVec (finalPos n traj)) -
          multilinearExt g (stoppedWalk n (rtSteps n) traj))| +
        |(𝔼 traj, multilinearExt g (stoppedWalk n (rtSteps n) traj)) - multilinearExt g 0| := by
    rw [show (𝔼 traj, multilinearExt g (truncVec (finalPos n traj))) - multilinearExt g 0 =
        (𝔼 traj, (multilinearExt g (truncVec (finalPos n traj)) -
            multilinearExt g (stoppedWalk n (rtSteps n) traj))) +
          ((𝔼 traj, multilinearExt g (stoppedWalk n (rtSteps n) traj)) - multilinearExt g 0) by
      rw [expect_sub_distrib]
      ring]
    exact abs_add_le _ _
  have hpartA := discreteRT_trunc_sub_stopped_le hn hg_le
  have hpartB : |(𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
      multilinearExt g (stoppedWalk n (rtSteps n) traj)) - multilinearExt g 0| ≤
      (4 * rtEps n / Real.sqrt ((2 : ℝ) ^ n)) *
        Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s + 128 / (2 : ℝ) ^ n := by
    have hdiff_eq : (𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
          multilinearExt g (stoppedWalk n (rtSteps n) traj)) - multilinearExt g 0 =
        ∑ j : Fin (rtSteps n), 𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
          (multilinearExt g (stoppedWalk n (j.val + 1) traj) -
            multilinearExt g (stoppedWalk n j.val traj)) := by
      rw [← expect_sum_comm, ← expect_const
        (s := (univ : Finset (Fin (rtSteps n) → BitString n → Bool)))
        univ_nonempty (multilinearExt g 0), ← expect_sub_distrib]
      refine expect_congr rfl fun traj _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        multilinearExt g (stoppedWalk n (j + 1) traj) - multilinearExt g (stoppedWalk n j traj)),
        sum_range_sub (fun j => multilinearExt g (stoppedWalk n j traj))]
      rfl
    rw [hdiff_eq]
    calc _ ≤ ∑ j : Fin (rtSteps n),
            |𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
              (multilinearExt g (stoppedWalk n (j.val + 1) traj) -
                multilinearExt g (stoppedWalk n j.val traj))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (rtSteps n), ((4 * rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
            Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s +
            128 / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) :=
          sum_le_sum fun j _ => stoppedWalk_step_ac0_le hn C hd hS hs hℓ2 j
      _ = (4 * rtEps n / Real.sqrt ((2 : ℝ) ^ n)) *
            Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s + 128 / (2 : ℝ) ^ n := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : (0 : ℝ) < (rtSteps n : ℝ) := by
            rw [rtSteps]
            positivity
          field_simp
  rw [rtAC0Bound]
  linarith [htri, hpartA, hpartB]


end Cslib.Circuits.Boolean.Forrelation
