/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.PeresBlockMoments
public import CslibFrontier.Foundations.BooleanAnalysis.PeresSharpGlobal
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Defs.Filter
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.BooleanAnalysis.MajorityStability
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Combinatorics.LittlewoodOfford
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exact asymptotic constant `2 / π` in Peres's theorem for linear threshold functions

This module combines the block-partition moment estimates (`PeresBlockMoments`), the 1D
Berry–Esseen theorem for finite Rademacher sums (`RademacherBerryEsseen`), and the sharp global
Peres bound (`PeresSharpGlobal`) to establish the exact asymptotic constant `2 / π` for the noise
sensitivity of linear threshold functions [Peres2004], [ODonnell2014], [Servedio2007],
[Hoeffding1963], [Erdos1945].

## Main results

* `Cslib.BitString.noiseSensitivity_inv_le_of_regular`: multiplicative-error regularity bound for
  tie-free `η`-regular linear threshold functions at `δ = 1 / m`.
* `Cslib.BitString.noiseSensitivity_le_criticalIndex_dichotomy`: Servedio critical-index dichotomy
  splitting a general linear threshold function into an `η`-regular tail and a head analyzed by
  Hoeffding's inequality and Erdős–Littlewood–Offord anti-concentration.
* `Cslib.BitString.IsPTF.noiseSensitivity_le_two_div_pi_mul_sqrt_add`: explicit quantitative bound
  `NS_δ[f] ≤ (2 / π) √δ + 4000 δ ^ (2 / 3) (log (e / δ)) ^ (1 / 3)` for all `0 < δ ≤ 1 / 2`.
* `Cslib.BitString.IsPTF.eventually_noiseSensitivity_le_two_div_pi_add`: uniform `ε`–`δ` upper
  bound `NS_δ[f] ≤ (2 / π + ε) √δ` for small `δ > 0`.
* `Cslib.BitString.two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt`: matching lower bound
  `2 / π ≤ sup_f NS_δ[f] / √δ` from odd majority functions.
* `Cslib.BitString.tendsto_sSup_isPTF_one_noiseSensitivity_div_sqrt`: exact asymptotic limit
  `lim_{δ → 0⁺} sup_{f ∈ LTF} NS_δ[f] / √δ = 2 / π`.

## References

* [P. Erdős, *On a lemma of Littlewood and Offord*][Erdos1945]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [Y. Peres, *Noise stability of weighted majority*][Peres2004]
* [R. A. Servedio, *Every linear threshold function has a low-weight approximator*][Servedio2007]
-/

public section

namespace Cslib.BitString

open Finset Function Filter MeasureTheory Topology
open scoped BigOperators

/-! ### Part A: Multiplicative-error regularity bound (Theorem 4.6) -/

private theorem binomWeight_nonneg (m k : ℕ) : 0 ≤ binomWeight m k := by
  simp only [binomWeight]
  positivity

/-- Discrete summation by parts for `binomWeight m`. -/
private theorem abel_sum_binomWeight (m L : ℕ) (a : ℕ → ℝ) :
    binomWeight m 1 * a 0 +
        ∑ ℓ ∈ Finset.Icc 1 L, (binomWeight m (ℓ + 1) - binomWeight m ℓ) * a ℓ =
      binomWeight m (L + 1) * a L +
        ∑ ℓ ∈ Finset.Icc 1 L, binomWeight m ℓ * (a (ℓ - 1) - a ℓ) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    linarith

/-- Telescoping sum of differences of `binomWeight m` over `Icc p q`. -/
private theorem sum_sub_binomWeight (m : ℕ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ ℓ ∈ Finset.Icc p q, (binomWeight m (ℓ + 1) - binomWeight m ℓ) =
      binomWeight m (q + 1) - binomWeight m p := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- Step-width-2 Riemann sum bound: for `β > 0`, `c ≥ 0`, and `K : ℕ`,
`∑_{j=0}^{K-1} exp (-β (c + 2 j + 2) ^ 2) ≤ (1 / 2) * ∫_{Ioi 0} exp (-β x ^ 2) = √(π / β) / 4`. -/
private theorem sum_exp_neg_mul_sq_step_two_le {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (K : ℕ) :
    ∑ j ∈ Finset.range K, Real.exp (-(β * (c + 2 * (j : ℝ) + 2) ^ 2)) ≤ √(Real.pi / β) / 4 := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-(β * x ^ 2))) := by fun_prop
  have hsum : ∑ j ∈ Finset.range K, Real.exp (-(β * (c + 2 * (j : ℝ) + 2) ^ 2)) ≤
      ∑ j ∈ Finset.range K, (1 / 2) *
        ∫ x in (c + 2 * (j : ℝ))..(c + 2 * (j : ℝ) + 2), Real.exp (-(β * x ^ 2)) :=
    sum_le_sum fun j _ => by
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (by linarith : c + 2 * (j : ℝ) ≤ c + 2 * (j : ℝ) + 2)
        (intervalIntegrable_const (c := Real.exp (-(β * (c + 2 * (j : ℝ) + 2) ^ 2))))
        (hcont.intervalIntegrable _ _) fun x hx => by
          gcongr
          · cast_linarith [hx.1]
          · exact hx.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
  refine hsum.trans ?_
  have htelesc : ∑ j ∈ Finset.range K,
      ∫ x in (c + 2 * (j : ℝ))..(c + 2 * (j : ℝ) + 2), Real.exp (-(β * x ^ 2)) =
      ∫ x in c..(c + 2 * (K : ℝ)), Real.exp (-(β * x ^ 2)) := by
    simpa [mul_add, add_assoc] using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => c + 2 * (j : ℝ)) (fun j _ => hcont.intervalIntegrable _ _)
  rw [← mul_sum, htelesc, intervalIntegral.integral_of_le (by cast_linarith)]
  have hint : ∫ x in Set.Ioc c (c + 2 * (K : ℝ)), Real.exp (-(β * x ^ 2)) ≤ √(Real.pi / β) / 2 := by
    rw [← show ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(β * x ^ 2)) = √(Real.pi / β) / 2 by
      simpa only [neg_mul] using integral_gaussian_Ioi β]
    exact setIntegral_mono_set
      (by simpa only [neg_mul] using (integrable_exp_neg_mul_sq hβ).integrableOn)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hc)))
  linarith

/-- Reindexing step-2 Gaussian tail sum over `Icc 1 N` to `range N`. -/
private theorem sum_exp_neg_mul_sq_rev_Icc_le {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (N : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 N, Real.exp (-(β * (c + 2 * ((N - ℓ : ℕ) : ℝ) + 2) ^ 2)) ≤
      √(Real.pi / β) / 4 := by
  have hbij : ∑ ℓ ∈ Finset.Icc 1 N, Real.exp (-(β * (c + 2 * ((N - ℓ : ℕ) : ℝ) + 2) ^ 2)) =
      ∑ j ∈ Finset.range N, Real.exp (-(β * (c + 2 * (j : ℝ) + 2) ^ 2)) :=
    Finset.sum_nbij' (fun ℓ => N - ℓ) (fun j => N - j)
      (fun _ h => by grind) (fun _ h => by grind)
      (fun _ h => by grind) (fun _ h => by grind) (fun _ _ => rfl)
  exact hbij ▸ sum_exp_neg_mul_sq_step_two_le hβ hc N

/-- Main Abel-sum bound for `gaussianErf (gam * (m - 2 ℓ))` weighted by increments of
`binomWeight m`. -/
private theorem abel_sum_gaussianErf_le {m : ℕ} (hm : 2 ≤ m) {gam : ℝ} (hgam : 0 < gam) :
    let L := (m - 1) / 2
    let β := 1 / (2 * (m : ℝ)) + gam ^ 2
    binomWeight m 1 * gaussianErf (gam * m) +
        ∑ ℓ ∈ Finset.Icc 1 L, (binomWeight m (ℓ + 1) - binomWeight m ℓ) *
          gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) ≤
      binomWeight m (L + 1) * (gam / √β + 6 * gam / √Real.pi) := by
  intro L β
  have hmpos : (0 : ℝ) < m := by cast_linarith
  have hβ_pos : 0 < β := by positivity
  let a : ℕ → ℝ := fun ℓ => gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ))
  rw [← show a 0 = gaussianErf (gam * m) by simp only [a, mul_zero, Nat.sub_zero],
    abel_sum_binomWeight m L a]
  have hdiff (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 L) :
      binomWeight m ℓ * (a (ℓ - 1) - a ℓ) ≤
        binomWeight m (L + 1) * (4 * gam / √Real.pi) * Real.exp (-(β * ((m : ℝ) - 2 * ℓ) ^ 2)) := by
    obtain ⟨hℓ1, hℓL⟩ := mem_Icc.1 hℓ
    have hcast : ((m - 2 * ℓ : ℕ) : ℝ) = (m : ℝ) - 2 * ℓ := by
      simp [Nat.cast_sub (show 2 * ℓ ≤ m by omega)]
    have hstep : ((m - 2 * (ℓ - 1) : ℕ) : ℝ) = (m : ℝ) - 2 * ℓ + 2 := by
      rw [show m - 2 * (ℓ - 1) = m - 2 * ℓ + 2 by omega, Nat.cast_add, Nat.cast_ofNat, hcast]
    have ha_sub : a (ℓ - 1) - a ℓ ≤
        4 * gam / √Real.pi * Real.exp (-(gam ^ 2 * ((m : ℝ) - 2 * ℓ) ^ 2)) := by
      have h := gaussianErf_sub_le (a := gam * ((m - 2 * ℓ : ℕ) : ℝ))
        (b := gam * ((m - 2 * (ℓ - 1) : ℕ) : ℝ)) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) hgam.le)
      simp only [a, hstep, hcast] at h ⊢
      exact h.trans_eq (by rw [mul_pow]; ring)
    refine (mul_le_mul (binomWeight_le_mid_mul_exp hm hℓ1 hℓL) ha_sub
      (sub_nonneg.2 (gaussianErf_mono
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) hgam.le)))
      (mul_nonneg (binomWeight_nonneg m (L + 1)) (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    dsimp only [β]
    ring
  have htail : ∑ ℓ ∈ Finset.Icc 1 L, Real.exp (-(β * ((m : ℝ) - 2 * ℓ) ^ 2)) ≤
      ((m % 2 : ℕ) : ℝ) + √(Real.pi / β) / 4 := by
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [show (2 * r) % 2 = 0 by omega, Nat.cast_zero, zero_add]
      refine (sum_congr rfl fun ℓ hℓ => ?_).trans_le
        (sum_exp_neg_mul_sq_rev_Icc_le hβ_pos le_rfl L)
      congr 2
      rw [Nat.cast_sub (mem_Icc.1 hℓ).2]
      push_cast [show L = r - 1 by omega, Nat.cast_sub (show 1 ≤ r by omega)]
      ring
    · have hL1 : 1 ≤ L := by omega
      rw [show (2 * r + 1) % 2 = 1 by omega, Nat.cast_one]
      conv_lhs => rw [show L = L - 1 + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
      rw [add_comm]
      refine add_le_add (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) ?_
      refine (sum_congr rfl fun ℓ hℓ => ?_).trans_le
        (sum_exp_neg_mul_sq_rev_Icc_le hβ_pos zero_le_one (L - 1))
      congr 2
      rw [Nat.cast_sub (mem_Icc.1 hℓ).2, Nat.cast_sub hL1]
      push_cast [show L = r by omega]
      ring
  have hsum_le : ∑ ℓ ∈ Finset.Icc 1 L, binomWeight m ℓ * (a (ℓ - 1) - a ℓ) ≤
      binomWeight m (L + 1) * ((4 * gam / √Real.pi) *
        (((m % 2 : ℕ) : ℝ) + √(Real.pi / β) / 4)) := by
    rw [← mul_assoc]
    refine (sum_le_sum hdiff).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left htail (mul_nonneg (binomWeight_nonneg m _) (by positivity))
  have hcomb : a L + (4 * gam / √Real.pi) * (((m % 2 : ℕ) : ℝ) + √(Real.pi / β) / 4) ≤
      gam / √β + 6 * gam / √Real.pi := by
    have haL : a L ≤ ((m - 2 * L : ℕ) : ℝ) * (2 * (gam / √Real.pi)) :=
      (gaussianErf_le_two_div_sqrt_pi_mul (by positivity)).trans_eq (by ring)
    have hpar : ((m - 2 * L : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ) = 2 := by
      exact_mod_cast (by omega : m - 2 * L + m % 2 = 2)
    have hmod : ((m % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : m % 2 ≤ 1)
    rw [mul_add, show (4 * gam / √Real.pi) * (√(Real.pi / β) / 4) = gam / √β by real_log]
    simp only [mul_div_assoc]
    nlinarith only [haL, hpar, hmod, show (0 : ℝ) ≤ gam / √Real.pi by positivity]
  have hfin := mul_le_mul_of_nonneg_left hcomb (binomWeight_nonneg m (L + 1))
  rw [mul_add] at hfin
  linarith

private theorem one_third_le_one_sub_two_div_pi : (1 / 3 : ℝ) ≤ 1 - 2 / Real.pi := by
  have : 2 / Real.pi ≤ 2 / 3 :=
    div_le_div_of_nonneg_left zero_le_two three_pos Real.pi_gt_three.le
  linarith

/-- Uniform Berry–Esseen / Chebyshev / Jensen bound on `chainCrossingProb` for normalized weights
(`∑ a' i ^ 2 = m`, `∑ a' i ^ 4 ≤ η ^ 2 * m ^ 2`) in the central range `ℓ ∈ Icc ℓmin L`. -/
private theorem chainCrossingProb_le_of_normalized
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a' : ι → ℝ} {θ' η lam : ℝ} {m bmax ℓ : ℕ}
    (hm : 16 ≤ m) (hb2 : bmax ≤ m / 2)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (ha'_sq : ∑ i, a' i ^ 2 = m) (ha'_four : ∑ i, a' i ^ 4 ≤ η ^ 2 * (m : ℝ) ^ 2)
    (hℓ_lo : (m - bmax + 1) / 2 ≤ ℓ) (hℓ_hi : ℓ ≤ (m - 1) / 2) :
    let v0 : ℝ := (1 - lam) * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    let gam : ℝ := 1 / √(Real.pi * v0)
    chainCrossingProb a' θ' m ℓ ≤
      gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) +
        (48 * m + 2 * η ^ 2 * bmax * m) /
          (lam ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
        60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ) := by
  intro v0 gam
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by cast_linarith
  have hpi_sub : 0 < 1 - 2 / Real.pi := by linarith [one_third_le_one_sub_two_div_pi]
  have hmb : (0 : ℝ) < (m : ℝ) - bmax := by cast_linarith [show bmax < m by omega]
  have hv0_pos : 0 < v0 := mul_pos (mul_pos (sub_pos.2 hlam1) hpi_sub) hmb
  have h2ℓ : 2 * ℓ ≤ m := by omega
  rw [chainCrossingProb_eq_expect_rademacher a' θ' h2ℓ]
  let Ω := (ι → Bool) × (ι → Fin m)
  let V : Ω → ℝ := fun p => blockPairDiffSqSum a' p.1 p.2 ℓ h2ℓ
  let B : Ω → ℝ := fun p => blockMidSum a' p.1 p.2 ℓ
  let D : Ω → Fin ℓ → ℝ := fun p r => blockPairDiff a' p.1 p.2 ℓ h2ℓ r
  let inner : Ω → ℝ := fun p =>
    𝔼 ε : Fin ℓ → Bool, if |∑ r : Fin ℓ, signVal (ε r) * D p r - θ'| < B p then (1 : ℝ) else 0
  have hB_nn (p : Ω) : 0 ≤ B p := sum_nonneg fun _ _ => abs_nonneg _
  have hD_nn (p : Ω) (r : Fin ℓ) : 0 ≤ D p r := abs_nonneg _
  have hpt (p : Ω) : inner p ≤ (if V p < v0 then (1 : ℝ) else 0) +
      gaussianErf (B p / √(2 * v0)) + 60 * (∑ r : Fin ℓ, D p r ^ 3) / v0 ^ (3 / 2 : ℝ) := by
    have hD3_nn : 0 ≤ ∑ r : Fin ℓ, D p r ^ 3 := sum_nonneg fun r _ => pow_nonneg (hD_nn p r) 3
    split_ifs with hVp
    · have h1 : inner p ≤ 1 := expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
      linarith [gaussianErf_nonneg (div_nonneg (hB_nn p) (Real.sqrt_nonneg (2 * v0))),
        show (0 : ℝ) ≤ 60 * (∑ r : Fin ℓ, D p r ^ 3) / v0 ^ (3 / 2 : ℝ) by positivity]
    · have hv_le : v0 ≤ ∑ r : Fin ℓ, D p r ^ 2 := not_lt.1 hVp
      rw [zero_add]
      refine (rademacher_abs_sub_lt_le_gaussianErf (D := D p) (hD_nn p)
        (hv0_pos.trans_le hv_le) θ' (hB_nn p)).trans (add_le_add (gaussianErf_mono ?_) (by gcongr))
      gcongr
      exact hB_nn p
  have hcheb : (𝔼 p : Ω, if V p < v0 then (1 : ℝ) else 0) ≤
      (48 * m + 2 * η ^ 2 * bmax * m) /
        (lam ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) := by
    set μ : ℝ := 𝔼 q : Ω, V q
    set Δ : ℝ := lam * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    have hΔ_pos : 0 < Δ := by positivity
    have hμ_ge : (1 - 2 / Real.pi) * ((m : ℝ) - bmax) ≤ μ := by
      rw [show μ = 𝔼 x, 𝔼 y, V (x, y) from Fintype.expect_prod_type _]
      exact (mul_le_mul_of_nonneg_left (by cast_linarith [show m ≤ 2 * ℓ + bmax by omega])
        hpi_sub.le).trans (le_expect_blockPairDiffSqSum (by omega) h2ℓ ha'_sq)
    have hvar_le : 𝔼 p : Ω, (V p - μ) ^ 2 ≤ 48 * m + 2 * η ^ 2 * bmax * m := by
      refine (variance_blockPairDiffSqSum_le (by omega) h2ℓ ha'_sq).trans ?_
      have h1 : 2 * ((m - 2 * ℓ : ℕ) : ℝ) / m ≤ 2 * (bmax : ℝ) / m := by
        gcongr
        omega
      have h2 := (mul_le_mul h1 ha'_four (sum_nonneg fun _ _ => by positivity)
        (by positivity)).trans_eq
        (by field_simp : 2 * (bmax : ℝ) / m * (η ^ 2 * (m : ℝ) ^ 2) = 2 * η ^ 2 * bmax * m)
      linarith
    have hv0_add : v0 + Δ = (1 - 2 / Real.pi) * ((m : ℝ) - bmax) := by
      dsimp only [v0, Δ]
      ring
    refine (expect_le_expect (g := fun p => (V p - μ) ^ 2 / Δ ^ 2) fun p _ => ?_).trans ?_
    · split_ifs with hp
      · rw [one_le_div (sq_pos_of_pos hΔ_pos)]
        nlinarith only [hp, hμ_ge, hΔ_pos, hv0_add]
      · positivity
    · rw [← Finset.expect_div]
      refine (div_le_div_of_nonneg_right hvar_le (sq_nonneg Δ)).trans_eq ?_
      dsimp only [Δ]
      ring
  have hjensen : (𝔼 p : Ω, gaussianErf (B p / √(2 * v0))) ≤
      gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) := by
    have h1 := expect_gaussianErf_le (fun p : Ω => B p / √(2 * v0))
      fun p => div_nonneg (hB_nn p) (Real.sqrt_nonneg _)
    rw [← Finset.expect_div, Fintype.expect_prod_type (fun p : Ω => B p)] at h1
    refine h1.trans (gaussianErf_mono ((div_le_div_of_nonneg_right
      (expect_blockMidSum_le (by omega) h2ℓ ha'_sq) (Real.sqrt_nonneg _)).trans_eq ?_))
    rw [mul_div_assoc, mul_comm, show √(2 / Real.pi) / √(2 * v0) = gam by real_log [gam]]
  have hthird : (𝔼 p : Ω, 60 * (∑ r : Fin ℓ, D p r ^ 3) / v0 ^ (3 / 2 : ℝ)) ≤
      60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ) := by
    rw [← Finset.expect_div, ← mul_expect, mul_assoc 60, Fintype.expect_prod_type]
    have h4 : (∑ i, a' i ^ 4) / m ≤ η ^ 2 * m := (div_le_iff₀ hmpos).2 (by linarith)
    gcongr
    exact (expect_sum_blockPairDiff_pow_three_le (by omega) h2ℓ ha'_sq).trans (by gcongr)
  rw [← Fintype.expect_prod_type inner]
  refine (expect_le_expect fun p _ => hpt p).trans ?_
  rw [expect_add_distrib, expect_add_distrib]
  linarith

/-- Rescaling an `η`-regular LTF to `∑ a' i ^ 2 = m` yields `∑ a' i ^ 4 ≤ η ^ 2 * m ^ 2`. -/
private theorem regular_weights_normalize
    {ι : Type*} [Fintype ι] {g : (ι → Bool) → Bool} {a : ι → ℝ} {θ η : ℝ} {m : ℕ}
    (hg : ∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ))
    (ha_pos : 0 < ∑ i, a i ^ 2)
    (hreg : ∀ i, |a i| ≤ η * √(∑ j, a j ^ 2)) (hm : 1 ≤ m) :
    ∃ (a' : ι → ℝ) (θ' : ℝ),
      (∀ x, 0 < signVal (g x) * (∑ i, a' i * signVal (x i) - θ')) ∧
      ∑ i, a' i ^ 2 = m ∧ ∑ i, a' i ^ 4 ≤ η ^ 2 * (m : ℝ) ^ 2 := by
  have hmpos : (0 : ℝ) < m := by cast_linarith
  let s : ℝ := √(m : ℝ) / √(∑ j, a j ^ 2)
  have hs_pos : 0 < s := by positivity
  have hsq_sum : ∑ i, (s * a i) ^ 2 = m := by
    simp only [mul_pow, ← mul_sum, s, div_pow, Real.sq_sqrt hmpos.le, Real.sq_sqrt ha_pos.le]
    exact div_mul_cancel₀ (m : ℝ) ha_pos.ne'
  refine ⟨fun i => s * a i, s * θ, fun x => ?_, hsq_sum, ?_⟩
  · simpa only [mul_assoc, ← mul_sum, ← mul_sub, mul_left_comm (signVal (g x))] using
      mul_pos hs_pos (hg x)
  · refine (sum_le_sum (g := fun i => (η ^ 2 * m) * (s * a i) ^ 2) fun i _ => ?_).trans_eq
      (by rw [← mul_sum, hsq_sum]; ring)
    have hsq : (s * a i) ^ 2 ≤ η ^ 2 * m := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hreg i) 2) (sq_nonneg s)
      rw [sq_abs, mul_pow, Real.sq_sqrt ha_pos.le, ← mul_pow] at h
      exact h.trans_eq (by
        simp only [s, div_pow, Real.sq_sqrt hmpos.le, Real.sq_sqrt ha_pos.le]
        field_simp)
    nlinarith [sq_nonneg (s * a i)]

/-- **Theorem 4.6 (Multiplicative-Error Regularity Bound for `η`-Regular LTFs)**:
for any tie-free `η`-regular linear threshold function `g(x) = sgn(a · x - θ)`, integer `m ≥ 16`,
`2 ≤ bmax ≤ m / 2`, and `0 < lam < 1`, `NS_{1/m}[g]` is bounded by `p_{m, L+1}` times the main
Gaussian factor `(1 + π v₀ / (2 m)) ^ (-1/2)` plus explicit boundary, tail, Chebyshev, and
Berry–Esseen error terms [Peres2004], [ODonnell2014]. -/
theorem noiseSensitivity_inv_le_of_regular
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} {a : ι → ℝ} {θ η : ℝ}
    (hg : ∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ))
    (ha_pos : 0 < ∑ i, a i ^ 2)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hreg : ∀ i, |a i| ≤ η * √(∑ j, a j ^ 2))
    {m bmax : ℕ} (hm : 16 ≤ m) (hb1 : 2 ≤ bmax) (hb2 : bmax ≤ m / 2)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let v0 : ℝ := (1 - lam) * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    let gam : ℝ := 1 / √(Real.pi * v0)
    noiseSensitivity (m : ℝ)⁻¹ g ≤
      binomWeight m ((m - 1) / 2 + 1) *
        (1 / √(1 + Real.pi * v0 / (2 * m)) +
          6 * gam / √Real.pi +
          Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) +
          (48 * m + 2 * η ^ 2 * bmax * m) /
            (lam ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
          60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ)) := by
  intro v0 gam
  have _ := hη1
  have : NeZero m := ⟨by omega⟩
  have hpi_sub : 0 < 1 - 2 / Real.pi := by linarith [one_third_le_one_sub_two_div_pi]
  have hv0_pos : 0 < v0 := mul_pos (mul_pos (sub_pos.2 hlam1) hpi_sub)
    (by cast_linarith [show bmax < m by omega])
  have hgam_pos : 0 < gam := by positivity
  obtain ⟨a', θ', hg', ha'_sq, ha'_four⟩ :=
    regular_weights_normalize (m := m) hg ha_pos hreg (by omega)
  let L : ℕ := (m - 1) / 2
  let ℓmin : ℕ := (m - bmax + 1) / 2
  let E_Cheb : ℝ := (48 * m + 2 * η ^ 2 * bmax * m) /
    (lam ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2)
  let E_BE : ℝ := 60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ)
  let Δp : ℕ → ℝ := fun ℓ => binomWeight m (ℓ + 1) - binomWeight m ℓ
  have hq_le1 (ℓ : ℕ) : chainCrossingProb a' θ' m ℓ ≤ 1 :=
    expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
  have hp_mono (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 L) : 0 ≤ Δp ℓ :=
    sub_nonneg.2 (binomWeight_le_succ (mem_Icc.1 hℓ).1 (mem_Icc.1 hℓ).2)
  have hsplit (f : ℕ → ℝ) : ∑ ℓ ∈ Finset.Icc 1 L, f ℓ =
      ∑ ℓ ∈ Finset.Icc 1 (ℓmin - 1), f ℓ + ∑ ℓ ∈ Finset.Icc ℓmin L, f ℓ := by
    rw [← sum_union (Finset.disjoint_left.2 fun ℓ h1 h2 => by grind)]
    congr 1
    ext ℓ
    simp only [mem_Icc, mem_union]
    omega
  have hlow_sum : binomWeight m 1 * chainCrossingProb a' θ' m 0 +
      ∑ ℓ ∈ Finset.Icc 1 (ℓmin - 1), Δp ℓ * chainCrossingProb a' θ' m ℓ ≤
        binomWeight m (L + 1) * Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) := by
    have h2 : ∑ ℓ ∈ Finset.Icc 1 (ℓmin - 1), Δp ℓ * chainCrossingProb a' θ' m ℓ ≤
        binomWeight m ℓmin - binomWeight m 1 :=
      (sum_le_sum fun ℓ hℓ => mul_le_of_le_one_right
        (hp_mono ℓ (Finset.Icc_subset_Icc_right (by omega) hℓ)) (hq_le1 ℓ)).trans_eq
        (by rw [sum_sub_binomWeight m (by omega), show ℓmin - 1 + 1 = ℓmin by omega])
    refine le_trans (by linarith [mul_le_of_le_one_right (binomWeight_nonneg m 1) (hq_le1 0)])
      ((binomWeight_le_mid_mul_exp (m := m) (ℓ := ℓmin) (by omega) (by omega) (by omega)).trans ?_)
    have hsq : ((bmax : ℝ) - 1) ^ 2 ≤ ((m : ℝ) - 2 * ℓmin) ^ 2 :=
      pow_le_pow_left₀ (by cast_linarith)
        (by cast_linarith [show bmax + 2 * ℓmin ≤ m + 1 by omega]) 2
    gcongr
    exact binomWeight_nonneg m _
  have h1 : ∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ * chainCrossingProb a' θ' m ℓ ≤
      ∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ * gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) +
        (∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ) * (E_Cheb + E_BE) := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun ℓ hℓ => ?_
    have h := chainCrossingProb_le_of_normalized (θ' := θ') hm hb2 hlam0 hlam1 ha'_sq ha'_four
      (mem_Icc.1 hℓ).1 (mem_Icc.1 hℓ).2
    have hnn := hp_mono ℓ (Finset.Icc_subset_Icc_left (by omega) hℓ)
    dsimp only [v0, gam, E_Cheb, E_BE] at h ⊢
    nlinarith only [h, hnn]
  have h2 := sum_le_sum_of_subset_of_nonneg (s := Finset.Icc ℓmin L) (t := Finset.Icc 1 L)
    (f := fun ℓ => Δp ℓ * gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)))
    (Finset.Icc_subset_Icc_left (by omega))
    fun ℓ hℓ _ => mul_nonneg (hp_mono ℓ hℓ) (gaussianErf_nonneg (by positivity))
  have h3 : (∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ) * (E_Cheb + E_BE) ≤
      binomWeight m (L + 1) * (E_Cheb + E_BE) := by
    rw [sum_sub_binomWeight m (by omega)]
    nlinarith only [binomWeight_nonneg m ℓmin, show 0 ≤ E_Cheb + E_BE by positivity]
  have hmain := abel_sum_gaussianErf_le (by omega : 2 ≤ m) hgam_pos
  have hratio_main : gam / √(1 / (2 * (m : ℝ)) + gam ^ 2) = 1 / √(1 + Real.pi * v0 / (2 * m)) := by
    have hden : 1 / (2 * (m : ℝ)) + gam ^ 2 = (1 + Real.pi * v0 / (2 * m)) * gam ^ 2 := by
      rw [show gam ^ 2 = 1 / (Real.pi * v0) by real_log [gam]]
      field_simp
      ring
    real_log [hden]
  rw [noiseSensitivity_inv_eq_abel_sum hg' (by omega : 1 ≤ m), hsplit]
  dsimp only [L, Δp] at hmain hlow_sum h1 h2 h3
  rw [hratio_main] at hmain
  linarith [mul_nonneg (binomWeight_nonneg m 1) (gaussianErf_nonneg (by positivity : 0 ≤ gam * m))]

/-! ### Part B: Critical-index dichotomy (Lemma 4.7) -/

private theorem isPTF_one_of_linear {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {a : κ → ℝ} {θ : ℝ}
    (hg : ∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ)) :
    IsPTF 1 g := by
  rw [isPTF_iff]
  refine ⟨fun x => ∑ i, a i * signVal (x i) - θ, fun S hS => ?_, hg⟩
  have h1 : (fun x : κ → Bool => ∑ i, a i * signVal (x i) - θ) =
      fun x => (∑ i, a i * chi ℝ {i} x) - θ := funext fun x => by simp only [chi_singleton]
  rw [h1, fourierCoeff_sub, fourierCoeff_sum_mul, fourierCoeff_const,
    ite_eq_right (card_pos.1 (by omega : 0 < #S)).ne_empty, sub_zero]
  refine sum_eq_zero fun i _ => ?_
  rw [fourierCoeff_chi,
    ite_eq_right (ne_of_apply_ne Finset.card ((card_singleton i).symm ▸ ne_of_lt hS)), mul_zero]

private theorem noiseSensitivity_comp_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (f : (ι → Bool) → Bool) (z : ι → Bool) :
    noiseSensitivity δ (fun x => f (x + z)) = noiseSensitivity δ f := by
  rw [noiseSensitivity_eq_sum, noiseSensitivity_eq_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_comp_add (fun x => signVal (f x)) z S, mul_pow, sq, chi_mul_self, one_mul]

private theorem noiseSensitivity_comp_arrowCongr {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) (δ : ℝ) (f : (ι → Bool) → Bool) :
    noiseSensitivity δ (fun y : κ → Bool => f fun i => y (e.symm i)) = noiseSensitivity δ f := by
  simp only [noiseSensitivity]
  refine (expect_congr rfl fun y _ => bernoulliAverage_reindex e δ fun Q =>
    if f (fun i => y (e.symm i)) ≠ f ((fun i => y (e.symm i)) + Q) then (1 : ℝ) else 0).trans ?_
  exact Fintype.expect_comp_arrowCongr e fun x =>
    bernoulliAverage δ fun Q => if f x ≠ f (x + Q) then (1 : ℝ) else 0

private theorem noiseSensitivity_comp_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Bool) (δ : ℝ) (g : ({i // s i = true} → Bool) → Bool) :
    noiseSensitivity δ (fun x : ι → Bool => g fun i => x i.val) = noiseSensitivity δ g := by
  simp only [noiseSensitivity]
  refine (expect_congr rfl fun x _ => bernoulliAverage_restrict δ s fun Q =>
    if g (fun i => x i.val) ≠ g ((fun i : {i // s i = true} => x i.val) + Q) then (1 : ℝ)
    else 0).trans ?_
  exact Fintype.expect_restrict_coordinates fun y =>
    bernoulliAverage δ fun Q => if g y ≠ g (y + Q) then (1 : ℝ) else 0

/-- Extract a canonical tie-free LTF representation with strictly positive, nonincreasing weights
on `Fin n` and the exact same noise sensitivity. -/
private theorem exists_ordered_ptf_rep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) (δ : ℝ) :
    ∃ (n : ℕ) (g : BooleanFunction n) (a : Fin n → ℝ) (θ : ℝ),
      noiseSensitivity δ f = noiseSensitivity δ g ∧
      (∀ y, 0 < signVal (g y) * (∑ j, a j * signVal (y j) - θ)) ∧
      (∀ j, 0 < a j) ∧ Antitone a := by
  obtain ⟨p, hp0, hp⟩ := isPTF_iff.1 hf
  let a0 : ι → ℝ := fun i => fourierCoeff p {i}
  let θ0 : ℝ := -fourierCoeff p ∅
  have hp_eq (x : ι → Bool) : p x = ∑ i, a0 i * signVal (x i) - θ0 := by
    have hsplit : ({S : Finset ι | #S ≤ 1} : Finset (Finset ι)) =
        insert ∅ (univ.image fun i : ι => ({i} : Finset ι)) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image,
        Nat.le_one_iff_eq_zero_or_eq_one, card_eq_zero, card_eq_one, eq_comm]
    rw [← sum_fourierCoeff_mul_chi p x, ← sum_subset (subset_univ ({S : Finset ι | #S ≤ 1}))
      fun S _ hS => by
        simp only [mem_filter, mem_univ, true_and, not_le] at hS
        rw [hp0 S hS, zero_mul],
      hsplit, sum_insert (by simp), sum_image (fun _ _ _ _ h => singleton_injective h),
      chi_empty, mul_one]
    simp only [a0, θ0, chi_singleton]
    ring
  let z : ι → Bool := fun i => decide (a0 i < 0)
  let f1 : (ι → Bool) → Bool := fun x => f (x + z)
  let a1 : ι → ℝ := fun i => |a0 i|
  have hf1 : ∀ x, 0 < signVal (f1 x) * (∑ i, a1 i * signVal (x i) - θ0) := fun x => by
    have hsum : ∑ i, a0 i * signVal ((x + z) i) = ∑ i, a1 i * signVal (x i) :=
      sum_congr rfl fun i _ => by
        rw [Pi.add_apply, Bool.add_eq_xor, signVal_xor, ← mul_assoc, mul_right_comm]
        congr 1
        by_cases h : a0 i < 0
        · simp [z, a1, h, abs_of_neg h]
        · simp [z, a1, h, abs_of_nonneg (not_lt.1 h)]
    simpa only [f1, hp_eq, hsum] using hp (x + z)
  let s : ι → Bool := fun i => decide (0 < a1 i)
  let f2 : ({i // s i = true} → Bool) → Bool :=
    fun y => f1 fun i => if h : s i = true then y ⟨i, h⟩ else false
  have hsum_sub (x : ι → Bool) :
      ∑ i : ι, a1 i * signVal (x i) = ∑ i : {i // s i = true}, a1 i.val * signVal (x i.val) := by
    rw [← Finset.sum_subtype (p := fun i => s i = true) (univ.filter fun i => s i = true)
      (by simp) (fun i => a1 i * signVal (x i))]
    exact (sum_subset (subset_univ _) fun i _ hi => by
      simp only [mem_filter, mem_univ, true_and, s, decide_eq_true_eq, not_lt] at hi
      rw [le_antisymm hi (abs_nonneg _), zero_mul]).symm
  have hf2 : ∀ y, 0 < signVal (f2 y) * (∑ i : {i // s i = true}, a1 i.val * signVal (y i) - θ0) :=
    fun y => by
      have h := hf1 fun i => if h : s i = true then y ⟨i, h⟩ else false
      rw [hsum_sub, sum_congr rfl (g := fun i => a1 i.val * signVal (y i)) fun i _ => by
        simp only [i.property, dite_true, Subtype.coe_eta]] at h
      exact h
  have hf1_eq (x : ι → Bool) : f1 x = f2 (fun i => x i.val) := by
    have h1 := hf1 x
    have h2 := hf2 (fun i => x i.val)
    rw [hsum_sub] at h1
    cases hb1 : f1 x <;> cases hb2 : f2 (fun i => x i.val) <;>
      simp only [hb1, hb2, signVal_true, signVal_false] at h1 h2 <;> try rfl
    all_goals linarith
  let e0 := Fintype.equivFin {i // s i = true}
  let σ := Tuple.sort fun k => -a1 (e0.symm k).val
  let e := σ.trans e0.symm
  refine ⟨_, fun y => f2 fun i => y (e.symm i), fun j => a1 (e j).val, θ0, ?_, fun y => ?_,
    fun j => of_decide_eq_true (e j).property,
    fun j₁ j₂ hle => neg_le_neg_iff.1 (Tuple.monotone_sort (fun k => -a1 (e0.symm k).val) hle)⟩
  · rw [← noiseSensitivity_comp_add δ f z,
      show (fun x => f (x + z)) = fun x : ι → Bool => f2 fun i => x i.val from funext hf1_eq,
      noiseSensitivity_comp_restrict s δ f2, ← noiseSensitivity_comp_arrowCongr e δ f2]
  · have h := hf2 fun i => y (e.symm i)
    rw [← Equiv.sum_comp e] at h
    simpa only [Equiv.symm_apply_apply] using h

private theorem noiseSensitivity_le_card_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (g : (κ → Bool) → Bool) :
    noiseSensitivity δ g ≤ (Fintype.card κ : ℝ) * δ := by
  have hinf : totalInfluence (fun x => signVal (g x)) ≤ Fintype.card κ := by
    simpa [totalInfluence] using sum_le_sum fun i (_ : i ∈ univ) => influence_signVal_le_one g i
  exact (noiseSensitivity_le_mul_totalInfluence hδ1 g).trans (by nlinarith)

private def splitEquiv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))

private theorem splitEquiv_inl_val {n r : ℕ} (hr : r ≤ n) (j : Fin r) :
    (splitEquiv hr (Sum.inl j)).val = j.val := by
  simp only [splitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
    Fin.val_cast, Fin.val_castAdd]

private theorem splitEquiv_inr_val {n r : ℕ} (hr : r ≤ n) (j : Fin (n - r)) :
    (splitEquiv hr (Sum.inr j)).val = r + j.val := by
  simp only [splitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
    Fin.val_cast, Fin.val_natAdd]

private theorem sum_sq_splitEquiv_inr {n r : ℕ} (hr : r ≤ n) (a : Fin n → ℝ) :
    ∑ j : Fin (n - r), a (splitEquiv hr (Sum.inr j)) ^ 2 =
      ∑ i : Fin n with r ≤ i.val, a i ^ 2 :=
  Finset.sum_nbij (fun j : Fin (n - r) => splitEquiv hr (Sum.inr j))
    (fun j _ => mem_filter.2 ⟨mem_univ _, by rw [splitEquiv_inr_val]; omega⟩)
    (fun _ _ _ _ h => Sum.inr.inj ((splitEquiv hr).injective h))
    (fun i hi => ⟨⟨i.val - r, by have := (mem_filter.1 (mem_coe.1 hi)).2; omega⟩,
      mem_coe.2 (mem_univ _), Fin.ext (by
        rw [splitEquiv_inr_val]; have := (mem_filter.1 (mem_coe.1 hi)).2; dsimp only; omega)⟩)
    (fun _ _ => rfl)

/-- Splitting `Fin n` into `r` head coordinates and `n - r` tail coordinates bounds `NS_δ[g]` by
`r * δ` plus the average noise sensitivity of the head-restricted tail functions. -/
private theorem noiseSensitivity_split_le {n r : ℕ} (hr : r ≤ n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (g : BooleanFunction n) :
    noiseSensitivity δ g ≤
      (r : ℝ) * δ +
        𝔼 u : Fin r → Bool,
          noiseSensitivity δ fun v : Fin (n - r) → Bool =>
            g fun i => Sum.elim u v ((splitEquiv hr).symm i) := by
  let h : (Fin r ⊕ Fin (n - r) → Bool) → Bool := fun z => g fun i => z ((splitEquiv hr).symm i)
  rw [← noiseSensitivity_comp_arrowCongr (splitEquiv hr) δ g, noiseSensitivity,
    Fintype.expect_sumElim]
  refine (expect_le_expect (g := fun u => 𝔼 v : Fin (n - r) → Bool,
      ((1 - (1 - δ) ^ r) + bernoulliAverage δ fun P₂ =>
        if h (Sum.elim u v) ≠ h (Sum.elim u (v + P₂)) then (1 : ℝ) else 0))
      fun u _ => expect_le_expect fun v _ => ?_).trans ?_
  · rw [bernoulliAverage_sumElim]
    refine (bernoulliAverage_mono hδ0 hδ1 fun P₁ =>
      bernoulliAverage_mono hδ0 hδ1
        (g := fun P₂ => (if ∃ i : Fin r, P₁ i = true then (1 : ℝ) else 0) +
          if h (Sum.elim u v) ≠ h (Sum.elim u (v + P₂)) then (1 : ℝ) else 0)
        fun P₂ => ?_).trans_eq ?_
    · rw [show Sum.elim u v + Sum.elim P₁ P₂ = Sum.elim (u + P₁) (v + P₂) from
        funext fun q => by cases q <;> rfl]
      by_cases hP₁ : ∃ i : Fin r, P₁ i = true
      · simp only [hP₁, ite_true]
        split_ifs <;> norm_num
      · have hzero : P₁ = 0 := funext fun i => Bool.eq_false_iff.2 fun hi => hP₁ ⟨i, hi⟩
        simp only [hP₁, ite_false, zero_add]
        rw [hzero, add_zero]
    · simp only [bernoulliAverage_add, bernoulliAverage_const]
      congr 1
      convert (bernoulliAverage_nonempty (ι := Fin r) δ).trans (by rw [Fintype.card_fin])
  · simp only [expect_add_distrib, Fintype.expect_const, noiseSensitivity]
    linarith [one_add_mul_sub_le_pow (show -1 ≤ 1 - δ by linarith) r]

/-- Restricting a tie-free linear threshold function along `splitEquiv hk` yields a tie-free
linear threshold function on the tail coordinates with shifted threshold. -/
private theorem splitEquiv_tail_linear_pos {n k : ℕ} (hk : k ≤ n) {g : BooleanFunction n}
    {a : Fin n → ℝ} {θ : ℝ}
    (hg : ∀ y, 0 < signVal (g y) * (∑ j, a j * signVal (y j) - θ))
    (u : Fin k → Bool) (v : Fin (n - k) → Bool) :
    0 < signVal (g fun i => Sum.elim u v ((splitEquiv hk).symm i)) *
      (∑ j : Fin (n - k), a (splitEquiv hk (Sum.inr j)) * signVal (v j) -
        (θ - ∑ j : Fin k, a (splitEquiv hk (Sum.inl j)) * signVal (u j))) := by
  have h0 := hg fun i => Sum.elim u v ((splitEquiv hk).symm i)
  rw [← Equiv.sum_comp (splitEquiv hk), Fintype.sum_sum_type] at h0
  simpa only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    sub_sub_eq_add_sub, add_comm] using h0

/-- Pointwise tail noise-sensitivity bound: when the head bias `|L|` exceeds `t * σ`, Hoeffding
shows the tail is `2 exp(-t²/2)`-close to a constant; otherwise Peres's central-binomial bound
applies. -/
private theorem noiseSensitivity_tail_le_of_margin {m : ℕ} {f : BooleanFunction m}
    {aTail : Fin m → ℝ} {L δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ht : 0 < t)
    (hT : 0 < ∑ j, aTail j ^ 2)
    (hf : ∀ v, 0 < signVal (f v) * (∑ j, aTail j * signVal (v j) + L)) :
    noiseSensitivity δ f ≤
      4 * Real.exp (-(t ^ 2 / 2)) +
        (if |L| ≤ t * √(∑ j, aTail j ^ 2) then (1 : ℝ) else 0) *
          (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) := by
  set σ : ℝ := √(∑ j, aTail j ^ 2)
  by_cases hL : |L| ≤ t * σ
  · have hptf : IsPTF 1 f := isPTF_one_of_linear (a := aTail) (θ := -L)
      fun v => by simpa only [sub_neg_eq_add] using hf v
    simp only [hL, ite_true, one_mul]
    linarith [hptf.noiseSensitivity_le_centralBinom_floor hδ0 hδ1, Real.exp_pos (-(t ^ 2 / 2))]
  · have hgt : t * σ < |L| := not_le.1 hL
    let b : Bool := decide (L < 0)
    have hham := noiseSensitivity_le_two_mul_hammingDist_div (by linarith : δ ≤ 1) f b
    have hcard_le : hammingDist f (fun _ => b) ≤
        #{v : Fin m → Bool | t * σ ≤ |∑ j, aTail j * signVal (v j)|} := by
      refine card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, ?_⟩
      have hsign := hf v
      have hne : f v ≠ b := (mem_filter.1 hv).2
      generalize ∑ j, aTail j * signVal (v j) = S at hsign ⊢
      cases hf_eq : f v <;> by_cases hneg : L < 0 <;> simp_all [b, signVal]
      · linarith [le_abs_self S, abs_of_neg hneg]
      · linarith [neg_le_abs S, abs_of_nonneg hneg]
    have hhoeff := card_filter_le_abs_sum_mul_signVal_le aTail hT (t := t * σ) (by positivity)
    rw [show (t * σ) ^ 2 / (2 * ∑ j, aTail j ^ 2) = t ^ 2 / 2 by real_log [σ],
      Fintype.card_fin] at hhoeff
    have hdiv : (hammingDist f (fun _ => b) : ℝ) / 2 ^ m ≤ 2 * Real.exp (-(t ^ 2 / 2)) :=
      (div_le_iff₀ (by positivity)).2 ((Nat.cast_le.2 hcard_le).trans (hhoeff.trans_eq (by ring)))
    simp only [hL, ite_false, zero_mul, add_zero]
    rw [Fintype.card_fin] at hham
    linarith

private theorem sum_sq_filter_ge_pos {n r : ℕ} {a : Fin n → ℝ}
    (ha_pos : ∀ j, 0 < a j) (hr : r < n) :
    0 < ∑ i : Fin n with r ≤ i.val, a i ^ 2 :=
  lt_of_lt_of_le (sq_pos_of_pos (ha_pos ⟨r, hr⟩))
    (single_le_sum (f := fun i : Fin n => a i ^ 2) (fun _ _ => sq_nonneg _)
      (mem_filter.2 ⟨mem_univ _, le_rfl⟩))

/-- Geometric tail-variance decay: if the first `K` sorted weights each violate `η`-regularity,
then every weight in the prefix `j < K - s` exceeds `t * √(T K)`. -/
private theorem antitone_tail_decay_gt {n s K : ℕ} {a : Fin n → ℝ} {η t : ℝ}
    (ha_pos : ∀ j, 0 < a j) (hη0 : 0 < η) (hη1 : η < 1 / 2) (ht : 0 < t)
    (hs : t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ))) (hKn : K < n)
    (hbig : ∀ j : ℕ, (hj : j < K) →
      η * √(∑ i : Fin n with j ≤ i.val, a i ^ 2) < a ⟨j, lt_trans hj hKn⟩)
    {j : ℕ} (hj : j < K - s) :
    t * √(∑ i : Fin n with K ≤ i.val, a i ^ 2) < a ⟨j, by omega⟩ := by
  let T : ℕ → ℝ := fun r => ∑ i : Fin n with r ≤ i.val, a i ^ 2
  have hT_pos (r : ℕ) (hr : r < n) : 0 < T r := sum_sq_filter_ge_pos ha_pos hr
  have hη_sq_lt : η ^ 2 < 1 := by nlinarith
  have hstep (r : ℕ) (hr : r < K) : T (r + 1) ≤ (1 - η ^ 2) * T r := by
    have hsq : η ^ 2 * T r < a ⟨r, lt_trans hr hKn⟩ ^ 2 := by
      have := hT_pos r (lt_trans hr hKn)
      real_log [hbig r hr]
    have hT_eq : T r = a ⟨r, lt_trans hr hKn⟩ ^ 2 + T (r + 1) := by
      dsimp only [T]
      rw [show (univ.filter fun i : Fin n => r ≤ i.val) =
        insert ⟨r, lt_trans hr hKn⟩ (univ.filter fun i : Fin n => r + 1 ≤ i.val) by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega,
        sum_insert (by simp)]
    linarith
  have hdecay : ∀ (d r : ℕ), r + d ≤ K → T (r + d) ≤ (1 - η ^ 2) ^ d * T r := fun d => by
    induction d with
    | zero => exact fun r _ => by simp
    | succ d ih =>
      intro r hr
      rw [← add_assoc]
      exact (hstep (r + d) (by omega)).trans <|
        (mul_le_mul_of_nonneg_left (ih r (by omega)) (by linarith)).trans_eq
          (by rw [pow_succ']; ring)
  have hdec : T K ≤ (1 - η ^ 2) ^ (s + 1) * T j :=
    (sum_le_sum_of_subset_of_nonneg (fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      omega) fun _ _ _ => sq_nonneg _).trans (hdecay (s + 1) j (by omega))
  have hTK_pos := hT_pos K hKn
  have hTj_pos := hT_pos j (by omega)
  real_log [hs, hdec, hbig j (by omega)]

/-- Branch 2 of Lemma 4.7: if every prefix weight `j < K` violates `η`-regularity, then `NS_δ[g]`
is bounded by `K * δ + 4 exp (-t ^ 2 / 2) + √(2 / (π (K - s))) * c_{⌊⌊δ⁻¹⌋ / 2⌋}`. -/
private theorem noiseSensitivity_large_criticalIndex_le
    {n s K : ℕ} {g : BooleanFunction n} {a : Fin n → ℝ} {θ δ η t : ℝ}
    (hg : ∀ y, 0 < signVal (g y) * (∑ j, a j * signVal (y j) - θ))
    (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hη0 : 0 < η) (hη1 : η < 1 / 2) (ht : 0 < t)
    (hs : t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ))) (hK : s < K) (hKn : K < n)
    (hbig : ∀ j : ℕ, (hj : j < K) →
      η * √(∑ i : Fin n with j ≤ i.val, a i ^ 2) < a ⟨j, lt_trans hj hKn⟩) :
    noiseSensitivity δ g ≤
      (K : ℝ) * δ + 4 * Real.exp (-(t ^ 2 / 2)) +
        √(2 / (Real.pi * (K - s : ℕ))) *
          (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) := by
  have hK_le : K ≤ n := hKn.le
  let T : ℕ → ℝ := fun j => ∑ i : Fin n with j ≤ i.val, a i ^ 2
  have hTK_pos : 0 < T K := sum_sq_filter_ge_pos ha_pos hKn
  set σ : ℝ := √(T K)
  set cM : ℝ := ((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)
  let aTail : Fin (n - K) → ℝ := fun j => a (splitEquiv hK_le (Sum.inr j))
  have hTail_sq : ∑ j, aTail j ^ 2 = T K := sum_sq_splitEquiv_inr hK_le a
  let L : (Fin K → Bool) → ℝ := fun u =>
    ∑ j : Fin K, a (splitEquiv hK_le (Sum.inl j)) * signVal (u j) - θ
  let tailFn : (Fin K → Bool) → BooleanFunction (n - K) := fun u v =>
    g fun i => Sum.elim u v ((splitEquiv hK_le).symm i)
  have hlo : (𝔼 u : Fin K → Bool, if |L u| ≤ t * σ then (1 : ℝ) else 0) ≤
      √(2 / (Real.pi * (K - s : ℕ))) := by
    let aHead : Fin K → ℝ := fun j => -2 * a (splitEquiv hK_le (Sum.inl j))
    let c0 : ℝ := (∑ j : Fin K, a (splitEquiv hK_le (Sum.inl j))) - θ
    have hL_eq (u : Fin K → Bool) : L u = c0 + ∑ j : Fin K, aHead j * ((u j).toNat : ℝ) := by
      dsimp only [L, c0, aHead]
      rw [sub_add_eq_add_sub, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      cases u j <;> simp only [signVal_false, signVal_true, Bool.toNat_false, Bool.toNat_true,
        Nat.cast_zero, Nat.cast_one] <;> ring
    let S : Finset (Fin K) := univ.filter fun j => j.val < K - s
    let δ_LO : ℝ := 2 * a ⟨K - s - 1, by omega⟩
    have hLO_wts : ∀ j ∈ S, δ_LO ≤ |aHead j| := fun j hj => by
      have hle : splitEquiv hK_le (Sum.inl j) ≤ ⟨K - s - 1, by omega⟩ := by
        simp only [Fin.le_def, splitEquiv_inl_val]
        have := (mem_filter.1 hj).2
        omega
      simp only [aHead, δ_LO, abs_mul, abs_neg, abs_two, abs_of_pos (ha_pos _)]
      linarith [ha_anti hle]
    have hLO_P : ∀ x y : ℝ, |c0 + x| ≤ t * σ → |c0 + y| ≤ t * σ → |x - y| < δ_LO :=
      fun x y hx hy => by
        have htri : |x - y| ≤ |c0 + x| + |c0 + y| := by
          simpa only [add_sub_add_left_eq_sub] using abs_sub (c0 + x) (c0 + y)
        have := antitone_tail_decay_gt ha_pos hη0 hη1 ht hs hKn hbig (j := K - s - 1) (by omega)
        dsimp only [δ_LO, σ, T] at *
        linarith
    have hcard_LO := Cslib.Combinatorics.LittlewoodOfford.card_filter_sum_bool_le_of_subset
      aHead S (fun x => |c0 + x| ≤ t * σ) hLO_wts hLO_P
    rw [Fintype.card_fin, show #S = K - s by
      simp only [S, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le K s)]] at hcard_LO
    rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    simp only [hL_eq]
    refine (div_le_div_of_nonneg_right (Nat.cast_le.2 hcard_LO) (by positivity)).trans ?_
    have hpow : (2 : ℝ) ^ K = 2 ^ (K - (K - s)) * 2 ^ (K - s) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.sub_le K s)]
    push_cast
    rw [hpow, mul_div_mul_left _ _ (by positivity)]
    exact (choose_half_div_two_pow_lt_sqrt (by omega : 1 ≤ K - s)).le
  refine (noiseSensitivity_split_le hK_le hδ0.le (by linarith) g).trans ?_
  rw [add_assoc]
  gcongr
  refine (expect_le_expect (g := fun u => 4 * Real.exp (-(t ^ 2 / 2)) +
      (if |L u| ≤ t * σ then (1 : ℝ) else 0) * cM) fun u _ => ?_).trans ?_
  · have h := noiseSensitivity_tail_le_of_margin (f := tailFn u) (aTail := aTail) (L := L u)
      hδ0 hδ1 ht (hTail_sq.symm ▸ hTK_pos) fun v => by
        simpa only [L, sub_sub_eq_add_sub, add_sub_assoc] using
          splitEquiv_tail_linear_pos hK_le hg u v
    simpa only [hTail_sq] using h
  · rw [expect_add_distrib, Fintype.expect_const, ← expect_mul]
    gcongr

/-- **Lemma 4.7 (Critical-Index Dichotomy)**: splits a linear threshold function at its
`η`-critical index `k` into either a `k < K` regular-tail branch (bounded via `hR`) or a `k ≥ K`
large-critical-index branch (bounded via Hoeffding's inequality [Hoeffding1963],
Erdős–Littlewood–Offord anti-concentration [Erdos1945], and the sharp central-binomial Peres
bound [Peres2004], [Servedio2007], [ODonnell2014]). -/
theorem noiseSensitivity_le_criticalIndex_dichotomy
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f)
    {δ η t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (ht : 0 < t)
    {s K : ℕ} (hs : t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ))) (hK : s < K)
    {R : ℝ} (hR : ∀ (k : ℕ) (g : BooleanFunction k) (a : Fin k → ℝ) (θ : ℝ),
      (∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ)) →
      0 < ∑ i, a i ^ 2 →
      (∀ i, |a i| ≤ η * √(∑ j, a j ^ 2)) →
      noiseSensitivity (⌊δ⁻¹⌋₊ : ℝ)⁻¹ g ≤ R) :
    noiseSensitivity δ f ≤
      max (K * δ + R)
        (K * δ + 4 * Real.exp (-(t ^ 2 / 2)) +
          √(2 / (Real.pi * (K - s : ℕ))) *
            (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2))) := by
  obtain ⟨n, g, a, θ, hns_eq, hg, ha_pos, ha_anti⟩ := exists_ordered_ptf_rep hf δ
  rw [hns_eq]
  by_cases hnK : n ≤ K
  · have h1 : noiseSensitivity δ g ≤ (n : ℝ) * δ := by
      simpa only [Fintype.card_fin] using noiseSensitivity_le_card_mul hδ0.le (by linarith) g
    refine le_trans ?_ (le_max_right _ _)
    rw [add_assoc]
    exact (h1.trans (by gcongr)).trans (le_add_of_nonneg_right (by positivity))
  have hKn : K < n := not_le.1 hnK
  let T : ℕ → ℝ := fun j => ∑ i : Fin n with j ≤ i.val, a i ^ 2
  have hex : ∃ j : ℕ, j = n ∨ ∃ h : j < n, a ⟨j, h⟩ ≤ η * √(T j) := ⟨n, Or.inl rfl⟩
  classical
  let k : ℕ := Nat.find hex
  by_cases hkK : k < K
  · have hkn : k < n := lt_trans hkK hKn
    have hk_le : k ≤ n := hkn.le
    have hk_reg : a ⟨k, hkn⟩ ≤ η * √(T k) := (Nat.find_spec hex).resolve_left hkn.ne |>.2
    have hm2 : 2 ≤ ⌊δ⁻¹⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_ofNat, le_inv_comm₀ two_pos hδ0]; linarith)
    have hδm : δ ≤ (⌊δ⁻¹⌋₊ : ℝ)⁻¹ :=
      (le_inv_comm₀ hδ0 (by cast_linarith)).2 (Nat.floor_le (inv_nonneg.2 hδ0.le))
    have hm_half : (⌊δ⁻¹⌋₊ : ℝ)⁻¹ ≤ 1 / 2 :=
      one_div (2 : ℝ) ▸ inv_anti₀ two_pos (by exact_mod_cast hm2)
    have hT_split : ∑ j : Fin (n - k), a (splitEquiv hk_le (Sum.inr j)) ^ 2 = T k :=
      sum_sq_splitEquiv_inr hk_le a
    have hTk_pos : 0 < T k := sum_sq_filter_ge_pos ha_pos hkn
    have hexp_le : (𝔼 u : Fin k → Bool,
        noiseSensitivity δ fun v : Fin (n - k) → Bool =>
          g fun i => Sum.elim u v ((splitEquiv hk_le).symm i)) ≤ R :=
      expect_le univ_nonempty fun u _ =>
        (noiseSensitivity_mono hδm hm_half _).trans
          (hR (n - k) _ (fun j => a (splitEquiv hk_le (Sum.inr j)))
            (θ - ∑ j : Fin k, a (splitEquiv hk_le (Sum.inl j)) * signVal (u j))
            (splitEquiv_tail_linear_pos hk_le hg u) (hT_split.symm ▸ hTk_pos) fun j => by
              rw [hT_split, abs_of_pos (ha_pos _)]
              exact (ha_anti (Fin.le_def.2
                ((splitEquiv_inr_val hk_le j).symm ▸ Nat.le_add_right k j.val))).trans hk_reg)
    refine ((noiseSensitivity_split_le hk_le hδ0.le (by linarith) g).trans ?_).trans
      (le_max_left _ _)
    gcongr
  · refine (noiseSensitivity_large_criticalIndex_le hg ha_pos ha_anti hδ0 hδ1 hη0 hη1 ht hs hK hKn
      fun j hj => ?_).trans (le_max_right _ _)
    have hnot := Nat.find_min hex (lt_of_lt_of_le hj (not_lt.1 hkK))
    push Not at hnot
    exact hnot.2 (lt_trans hj hKn)

/-! ### Part C: Flagship quantitative bound and exact asymptotic constant `2 / π` -/

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  real_log [hhalf]

private theorem inv_sqrt_one_sub_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    1 / √(1 - u) ≤ 1 + u := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
  refine (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith [sq_nonneg u]

/-- Leading-constant reduction for the Theorem 4.6 main factor in the small-`η` regime. -/
private theorem regular_main_term_le {m bmax : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hm_pos : (0 : ℝ) < m) (hbmax_div : (bmax : ℝ) / m ≤ η / 20)
    (hpm_sharp : binomWeight m ((m - 1) / 2 + 1) ≤ √(2 / Real.pi) * (1 + η) * √δ) :
    let v0 : ℝ := (1 - η) * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    binomWeight m ((m - 1) / 2 + 1) * (1 / √(1 + Real.pi * v0 / (2 * m))) ≤
      2 / Real.pi * √δ + 4 * η * √δ := by
  intro v0
  have hpi_v0 : (Real.pi / 2) * (1 - 2 * η) ≤ 1 + Real.pi * v0 / (2 * m) := by
    have hv_eq : Real.pi * v0 / (2 * m) = (1 - η) * (1 - (bmax : ℝ) / m) * (Real.pi / 2 - 1) := by
      dsimp only [v0]
      field_simp
    rw [hv_eq]
    nlinarith [Real.pi_gt_three, show 1 - 2 * η ≤ (1 - η) * (1 - (bmax : ℝ) / m) by nlinarith]
  have hinv_rt : 1 / √(1 + Real.pi * v0 / (2 * m)) ≤ √(2 / Real.pi) * (1 + 2 * η) := by
    have hpos1 : 0 < 1 - 2 * η := by linarith
    have hpos2 : 0 < 1 + Real.pi * v0 / (2 * m) := by nlinarith [Real.pi_gt_three]
    exact (show 1 / √(1 + Real.pi * v0 / (2 * m)) ≤ √(2 / Real.pi) * (1 / √(1 - 2 * η)) by
        real_log [hpi_v0]).trans
      (mul_le_mul_of_nonneg_left
        (inv_sqrt_one_sub_le_one_add (by linarith) (by linarith)) (Real.sqrt_nonneg _))
  have hmul := (mul_le_mul hpm_sharp hinv_rt (by positivity) (by positivity)).trans_eq
    (show _ = (2 / Real.pi) * ((1 + η) * (1 + 2 * η)) * √δ by real_log)
  have hpi1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have hfin : 2 / Real.pi * ((1 + η) * (1 + 2 * η)) ≤ 2 / Real.pi + 4 * η := by
    nlinarith only [hpi1, hη0, show (1 + η) * (1 + 2 * η) ≤ 1 + 4 * η by nlinarith,
      show (0 : ℝ) ≤ 2 / Real.pi by positivity]
  nlinarith only [hmul, hfin, Real.sqrt_nonneg δ]

/-- Chebyshev error reduction `(48 m + 2 η² bmax m) / (η² (1 - 2/π)² (m - bmax)²) ≤ 8 η`
in the small-`η` regime. -/
private theorem regular_cheb_error_le {m bmax : ℕ} {δ η : ℝ}
    (hη0 : 0 < η) (hη_lt : η < 1 / 10) (hm_pos : (0 : ℝ) < m)
    (hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ) (hδ_le_η6 : δ ≤ η ^ 6)
    (hbmax_mul : (bmax : ℝ) ≤ η / 20 * m) :
    (48 * m + 2 * η ^ 2 * bmax * m) /
      (η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) ≤ 8 * η := by
  have hpi_sub_ge := one_third_le_one_sub_two_div_pi
  have hden_ge : η ^ 2 * (m : ℝ) ^ 2 / 36 ≤
      η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2 := by
    have h1 : (1 / 9 : ℝ) ≤ (1 - 2 / Real.pi) ^ 2 := by nlinarith
    have h2 : (m : ℝ) ^ 2 / 4 ≤ ((m : ℝ) - bmax) ^ 2 := by nlinarith
    nlinarith [sq_nonneg η, mul_le_mul h1 h2 (by positivity) (by positivity)]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hη3_m : 500 ≤ η ^ 3 * m := by
    have hδ_pos : 0 < δ := by linarith [inv_pos.2 hm_pos]
    real_log [hminv_le, hδ_le_η6, hη_lt]
  nlinarith [mul_le_mul_of_nonneg_right hη3_m hm_pos.le,
    mul_le_mul_of_nonneg_left hbmax_mul (mul_nonneg (sq_nonneg η) hm_pos.le)]

/-- Elementary numerical reduction of the Theorem 4.6 upper bound in the small-`η` regime
(`η < 1 / 10`, `m ≥ 10 ^ 6`). -/
private theorem regular_bound_le {m bmax : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hm_ge : (10 ^ 6 : ℝ) ≤ m) (hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ) (hδ_le_η6 : δ ≤ η ^ 6)
    (hlogm_gt1 : 1 < Real.log (m : ℝ))
    (hbmax_ge : 2 * √((m : ℝ) * Real.log (m : ℝ)) ≤ bmax)
    (hbmax_div : (bmax : ℝ) / m ≤ η / 20)
    (hpm_sharp : binomWeight m ((m - 1) / 2 + 1) ≤ √(2 / Real.pi) * (1 + η) * √δ)
    (hpm_sqrt : binomWeight m ((m - 1) / 2 + 1) ≤ √δ) :
    let v0 : ℝ := (1 - η) * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    let gam : ℝ := 1 / √(Real.pi * v0)
    binomWeight m ((m - 1) / 2 + 1) *
      (1 / √(1 + Real.pi * v0 / (2 * m)) +
        6 * gam / √Real.pi +
        Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) +
        (48 * m + 2 * η ^ 2 * bmax * m) /
          (η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
        60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ)) ≤
      2 / Real.pi * √δ + 985 * η * √δ := by
  intro v0 gam
  have hm_pos : (0 : ℝ) < m := by linarith
  have hpi_sub_ge := one_third_le_one_sub_two_div_pi
  have hbmax_mul : (bmax : ℝ) ≤ η / 20 * m := (div_le_iff₀ hm_pos).1 hbmax_div
  have hv0_ge : (m : ℝ) / 4 ≤ v0 := by
    have hmb : (199 / 200 : ℝ) * m ≤ (m : ℝ) - bmax := by nlinarith only [hbmax_mul, hη_lt, hm_pos]
    have h1 : (3 / 10 : ℝ) ≤ (1 - η) * (1 - 2 / Real.pi) := by nlinarith only [hη_lt, hpi_sub_ge]
    dsimp only [v0]
    nlinarith only [hmb, h1]
  have hv0_pos : 0 < v0 := by linarith
  have hinv_m_le_η2 : (m : ℝ)⁻¹ ≤ η ^ 2 := by real_log [hminv_le, hδ_le_η6, hη_lt]
  have hterm1 := regular_main_term_le hδ0 hη0 hη_lt hm_pos hbmax_div hpm_sharp
  have hterm2 : 6 * gam / √Real.pi ≤ 12 * η := by
    real_log [gam, hv0_ge, Real.pi_gt_three, hinv_m_le_η2]
  have hterm3 : Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) ≤ η := by
    have hrt_ge : (1000 : ℝ) ≤ √((m : ℝ) * Real.log (m : ℝ)) := by real_log [hm_ge, hlogm_gt1]
    have hlb : √(2 * (m : ℝ) * Real.log (m : ℝ)) ≤ (bmax : ℝ) - 1 := by
      linarith [show √(2 * (m : ℝ) * Real.log (m : ℝ)) ≤ (3 / 2 : ℝ) * √((m : ℝ) * Real.log (m : ℝ))
        by real_log [show (2 : ℝ) ≤ (3 / 2) ^ 2 by norm_num]]
    have hsq : Real.log (m : ℝ) ≤ ((bmax : ℝ) - 1) ^ 2 / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hlb, Real.sqrt_nonneg (2 * (m : ℝ) * Real.log (m : ℝ)),
        Real.sq_sqrt (show 0 ≤ 2 * (m : ℝ) * Real.log (m : ℝ) by positivity)]
    real_log [hsq, hminv_le, hδ_le_η6, hη_lt]
  have hterm4 := regular_cheb_error_le hη0 hη_lt hm_pos hminv_le hδ_le_η6 hbmax_mul
  have hterm5 : 60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ) ≤ 960 * η := by
    have h3 : 3 + η ^ 2 * m ≤ 4 * η ^ 2 * m := by
      have : 1 ≤ η ^ 2 * m := by real_log [hinv_m_le_η2]
      linarith
    real_log [h3, hv0_ge]
  have hmul_err := mul_le_mul hpm_sqrt (show 6 * gam / √Real.pi +
    Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) +
    (48 * m + 2 * η ^ 2 * bmax * m) / (η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
    60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ) ≤ 981 * η by linarith)
    (by positivity) (Real.sqrt_nonneg δ)
  linarith

/-- Sharp and coarse upper bounds on the middle binomial weight at `m = ⌊δ⁻¹⌋₊` in the
small-`η` regime (`η < 1 / 10`, `δ ≤ η ^ 6`, `m ≥ 10 ^ 6`). -/
private theorem binomWeight_mid_floor_inv_bounds {m : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hm_ge : 10 ^ 6 ≤ m) (hδinv_lt : δ⁻¹ < (m : ℝ) + 1)
    (hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ) (hδ_le_η6 : δ ≤ η ^ 6) :
    binomWeight m ((m - 1) / 2 + 1) ≤ √(2 / Real.pi) * (1 + η) * √δ ∧
      binomWeight m ((m - 1) / 2 + 1) ≤ √δ := by
  have hm_ge_r : (10 ^ 6 : ℝ) ≤ m := by exact_mod_cast hm_ge
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_half : (0 : ℝ) < (m : ℝ) - 1 / 2 := by linarith
  have h1_div_mhalf : 1 / ((m : ℝ) - 1 / 2) ≤ δ * (1 + η) ^ 2 := by
    rw [div_le_iff₀ hm_half]
    have h4δ : 4 * δ ≤ η := by real_log [hδ_le_η6, hη_lt]
    have h1 : (m : ℝ) + 1 ≤ (1 + 2 * (m : ℝ)⁻¹) * ((m : ℝ) - 1 / 2) := by
      nlinarith only [hm_ge_r, inv_mul_cancel₀ hm_pos.ne', inv_pos.2 hm_pos]
    have hδ_mul : 1 ≤ δ * ((m : ℝ) + 1) := by
      nlinarith only [hδinv_lt, hδ0, mul_inv_cancel₀ hδ0.ne']
    nlinarith only [hδ0, hδ_mul, h1, h4δ, hminv_le, hm_half,
      mul_le_mul_of_nonneg_right (show 1 + 2 * (m : ℝ)⁻¹ ≤ (1 + η) ^ 2 by nlinarith) hm_half.le]
  have hpm_sharp : binomWeight m ((m - 1) / 2 + 1) ≤ √(2 / Real.pi) * (1 + η) * √δ :=
    (binomWeight_mid_lt_sqrt (by omega : 2 ≤ m)).le.trans (by real_log [h1_div_mhalf])
  have hcoeff : √(2 / Real.pi) * (1 + η) ≤ 1 := by
    refine (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [one_third_le_one_sub_two_div_pi]
  exact ⟨hpm_sharp, hpm_sharp.trans (by nlinarith [Real.sqrt_nonneg δ])⟩

/-- Bounds on `bmax = ⌈2 √(m log m)⌉₊` in the small-`η` regime (`η < 1/10`, `δ < 10⁻⁶`). -/
private theorem bmax_small_eta_bounds {m : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 10 ^ 6) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hm_ge : (10 ^ 6 : ℝ) ≤ m) (hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ)
    (hlogm_gt1 : 1 < Real.log (m : ℝ)) (hlogm_le : Real.log (m : ℝ) ≤ Real.log (Real.exp 1 / δ))
    (hη_cube : η ^ 3 = √δ * Real.log (Real.exp 1 / δ)) (hsqrtδ_le_η3 : √δ ≤ η ^ 3) :
    let bmax : ℕ := ⌈2 * √((m : ℝ) * Real.log (m : ℝ))⌉₊
    2 ≤ bmax ∧ (bmax : ℝ) / m ≤ η / 20 ∧ bmax ≤ m / 2 := by
  intro bmax
  have hm_pos : (0 : ℝ) < m := by linarith
  have hb1 : 2 ≤ bmax := by
    have : (1 : ℝ) ≤ √((m : ℝ) * Real.log (m : ℝ)) := by real_log [hm_ge, hlogm_gt1]
    exact_mod_cast (by linarith [Nat.le_ceil (2 * √((m : ℝ) * Real.log (m : ℝ)))] : (2 : ℝ) ≤ bmax)
  have hsqrt_mlogm : 2 * √((m : ℝ) * Real.log (m : ℝ)) ≤ 4 * (m : ℝ) * η ^ 3 := by
    real_log [hlogm_le, hminv_le, hη_cube, hsqrtδ_le_η3]
  have hbmax_div : (bmax : ℝ) / m ≤ η / 20 := by
    have hm_η3_ge1 : (1 : ℝ) ≤ (m : ℝ) * η ^ 3 := by real_log [hminv_le, hδ_lt, hsqrtδ_le_η3]
    have hbmax_le_r : (bmax : ℝ) ≤ 5 * (m : ℝ) * η ^ 3 := by
      linarith [Nat.ceil_lt_add_one (a := 2 * √((m : ℝ) * Real.log (m : ℝ))) (by positivity)]
    rw [div_le_iff₀ hm_pos]
    nlinarith [mul_le_mul_of_nonneg_left (show 5 * η ^ 2 ≤ 1 / 20 by nlinarith)
      (mul_nonneg hm_pos.le hη0.le)]
  have hb2 : bmax ≤ m / 2 := by
    have : 2 * bmax ≤ m := by
      exact_mod_cast (by nlinarith [(div_le_iff₀ hm_pos).1 hbmax_div] : 2 * (bmax : ℝ) ≤ m)
    omega
  exact ⟨hb1, hbmax_div, hb2⟩

/-- Explicit critical-index parameter choice `(t, s, K)` in the small-`η` regime satisfying the
tail-decay hypothesis `t² ≤ η² (1 - η²)^{-(s+1)}` and bounding `K δ`, `4 exp(-t²/2)`, and the
Littlewood–Offord term by `10 η √δ`. -/
private theorem exists_criticalIndex_params_small_eta {δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hlog_gt1 : 1 < Real.log δ⁻¹) (hδ_le_η6 : δ ≤ η ^ 6)
    (hη_cube : η ^ 3 = √δ * Real.log (Real.exp 1 / δ))
    (hpm_sqrt : binomWeight ⌊δ⁻¹⌋₊ ((⌊δ⁻¹⌋₊ - 1) / 2 + 1) ≤ √δ)
    (hm_ge : 1 ≤ ⌊δ⁻¹⌋₊) :
    ∃ (t : ℝ) (s K : ℕ), 0 < t ∧ t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ)) ∧ s < K ∧
      (K : ℝ) * δ ≤ 5 * η * √δ ∧
      4 * Real.exp (-(t ^ 2 / 2)) +
        √(2 / (Real.pi * (K - s : ℕ))) *
          (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) ≤ 5 * η * √δ := by
  set L₁ : ℝ := Real.log (Real.exp 1 / δ)
  have hL1_eq : L₁ = 1 + Real.log δ⁻¹ := by real_log [L₁]
  have hL1_gt1 : 1 < L₁ := by linarith
  have hη2_le : η ^ 2 ≤ 1 / 100 := by nlinarith
  set t : ℝ := √(2 * Real.log δ⁻¹)
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht_sq : t ^ 2 = 2 * Real.log δ⁻¹ := Real.sq_sqrt (by linarith)
  have ht_div_η_ge1 : 1 ≤ t ^ 2 / η ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hη0), ht_sq]
    linarith
  set s : ℕ := ⌈η⁻¹ ^ 2 * Real.log (t ^ 2 / η ^ 2)⌉₊
  set K : ℕ := s + ⌈η⁻¹ ^ 2⌉₊
  have hK : s < K := by
    have := Nat.ceil_pos.2 (by positivity : 0 < η⁻¹ ^ 2)
    omega
  have h1sub_pos : 0 < 1 - η ^ 2 := by linarith
  have hs : t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ)) := by
    have h1 : 1 - η ^ 2 ≤ Real.exp (-(η ^ 2)) := by linarith [Real.add_one_le_exp (-(η ^ 2))]
    have h4 : Real.log (t ^ 2 / η ^ 2) ≤ ((s + 1 : ℕ) : ℝ) * η ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right
        (Nat.le_ceil _ : η⁻¹ ^ 2 * Real.log (t ^ 2 / η ^ 2) ≤ (s : ℝ)) (sq_nonneg η)
      have hlhs : η⁻¹ ^ 2 * Real.log (t ^ 2 / η ^ 2) * η ^ 2 = Real.log (t ^ 2 / η ^ 2) := by
        field_simp
      push_cast
      linarith [sq_nonneg η]
    real_log [h1, h4]
  have hδ_le_ηsqrt : δ ≤ η * √δ := by real_log [hδ_le_η6, hη_lt]
  have hKδ_le : (K : ℝ) * δ ≤ 5 * η * √δ := by
    have hlog_ratio : Real.log (t ^ 2 / η ^ 2) ≤ 2 * L₁ := by
      have hratio : t ^ 2 / η ^ 2 ≤ (Real.exp 1 / δ) ^ 2 := by
        real_log [show t ^ 2 ≤ 2 * L₁ by linarith,
          show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)],
          show L₁ ≤ Real.exp 1 / δ by
            linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 / δ)],
          hδ_le_η6, hη_lt]
      exact (Real.log_le_log (by positivity) hratio).trans_eq (by rw [Real.log_pow]; norm_num; rfl)
    have hK_le : (K : ℝ) ≤ 3 * L₁ / η ^ 2 + 2 := by
      have h1 : η⁻¹ ^ 2 * Real.log (t ^ 2 / η ^ 2) ≤ 2 * L₁ / η ^ 2 := by
        rw [inv_pow, inv_mul_eq_div]
        gcongr
      have h2 : η⁻¹ ^ 2 ≤ L₁ / η ^ 2 := by
        rw [inv_pow, inv_eq_one_div]
        gcongr
      push_cast [K]
      linarith [Nat.ceil_lt_add_one (a := η⁻¹ ^ 2 * Real.log (t ^ 2 / η ^ 2))
        (mul_nonneg (by positivity) (Real.log_nonneg ht_div_η_ge1)),
        Nat.ceil_lt_add_one (a := η⁻¹ ^ 2) (by positivity),
        show 2 * L₁ / η ^ 2 + L₁ / η ^ 2 = 3 * L₁ / η ^ 2 by ring]
    have hterm_a : 3 * L₁ / η ^ 2 * δ = 3 * η * √δ := by real_log [hη_cube]
    nlinarith only [hK_le, hterm_a, hδ_le_ηsqrt, hδ0]
  have hexp_t_le : 4 * Real.exp (-(t ^ 2 / 2)) ≤ 4 * η * √δ := by real_log [ht_sq, hδ_le_ηsqrt]
  have hlo_term : √(2 / (Real.pi * (K - s : ℕ))) *
      (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) ≤ η * √δ := by
    have hKs_ge : η⁻¹ ^ 2 ≤ ((K - s : ℕ) : ℝ) := (Nat.add_sub_cancel_left s _).symm ▸ Nat.le_ceil _
    have hrt_le : √(2 / (Real.pi * (K - s : ℕ))) ≤ η := by
      have : (0 : ℝ) < (K - s : ℕ) := lt_of_lt_of_le (by positivity) hKs_ge
      real_log [hKs_ge, show (2 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three]]
    exact mul_le_mul hrt_le (binomWeight_mid_eq_centralBinom hm_ge ▸ hpm_sqrt)
      (by positivity) hη0.le
  exact ⟨t, s, K, ht_pos, hs, hK, hKδ_le, by linarith⟩

/-- **Flagship quantitative bound**: every linear threshold function `f` satisfies
`NS_δ[f] ≤ (2 / π) √δ + 4000 δ ^ (2 / 3) (log (e / δ)) ^ (1 / 3)` for all `0 < δ ≤ 1 / 2`
[Peres2004], [Servedio2007], [ODonnell2014]. -/
theorem IsPTF.noiseSensitivity_le_two_div_pi_mul_sqrt_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤
      2 / Real.pi * √δ +
        4000 * δ ^ (2 / 3 : ℝ) * (Real.log (Real.exp 1 / δ)) ^ (1 / 3 : ℝ) := by
  revert hf
  set L₁ : ℝ := Real.log (Real.exp 1 / δ)
  set η : ℝ := δ ^ (1 / 6 : ℝ) * L₁ ^ (1 / 3 : ℝ)
  have hδinv_ge2 : (2 : ℝ) ≤ δ⁻¹ := (le_inv_comm₀ two_pos hδ0).2 (by linarith)
  have hL1_gt1 : 1 < L₁ := by
    have hL1_eq : L₁ = 1 + Real.log δ⁻¹ := by real_log [L₁]
    linarith [Real.log_pos (by linarith : (1 : ℝ) < δ⁻¹)]
  have hη_pos : 0 < η := by positivity
  have hδsixth_le_η : δ ^ (1 / 6 : ℝ) ≤ η := by real_log [η, hL1_gt1]
  have hη_mul_sqrt : η * √δ = δ ^ (2 / 3 : ℝ) * L₁ ^ (1 / 3 : ℝ) := by real_log [η]
  have hη_cube : η ^ 3 = √δ * L₁ := by real_log [η]
  have hsqrtδ_le_η3 : √δ ≤ η ^ 3 := by nlinarith only [hη_cube, hL1_gt1, Real.sqrt_nonneg δ]
  -- Case 1: large `η ≥ 1 / 10`.
  by_cases hη_large : 1 / 10 ≤ η
  · intro hf
    have hsqrt7 : √(7 : ℝ) ≤ 3 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    rw [mul_assoc 4000, ← hη_mul_sqrt, ← mul_assoc]
    exact (hf.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul hδ0.le hδ1).trans
      (by nlinarith only [hsqrt7, hη_large, Real.sqrt_nonneg δ,
        show (0 : ℝ) ≤ 2 / Real.pi by positivity])
  -- Case 2: small `η < 1 / 10`, hence `δ < 10⁻⁶` and `m = ⌊δ⁻¹⌋₊ ≥ 10⁶`.
  have hη_lt : η < 1 / 10 := not_le.1 hη_large
  have hδ_lt : δ < 1 / 10 ^ 6 := by real_log [hδsixth_le_η, hη_lt]
  have hδ_le_η6 : δ ≤ η ^ 6 := by real_log [hsqrtδ_le_η3]
  set m : ℕ := ⌊δ⁻¹⌋₊
  have hm_ge : 10 ^ 6 ≤ m := Nat.le_floor (by
    rw [Nat.cast_pow, Nat.cast_ofNat, le_inv_comm₀ (by positivity) hδ0]
    simpa only [one_div] using hδ_lt.le)
  have hm_ge_r : (10 ^ 6 : ℝ) ≤ m := by exact_mod_cast hm_ge
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_le_δinv : (m : ℝ) ≤ δ⁻¹ := Nat.floor_le (inv_nonneg.2 hδ0.le)
  have hδinv_lt : δ⁻¹ < (m : ℝ) + 1 := Nat.lt_floor_add_one δ⁻¹
  have hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ := by real_log [show δ⁻¹ ≤ 2 * (m : ℝ) by linarith]
  obtain ⟨hpm_sharp, hpm_sqrt⟩ :=
    binomWeight_mid_floor_inv_bounds hδ0 hη_pos hη_lt hm_ge hδinv_lt hminv_le hδ_le_η6
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by real_log [exp_one_le_four, hm_ge_r]
  have hlogm_le_L1 : Real.log (m : ℝ) ≤ L₁ := by real_log [L₁, hm_le_δinv]
  set bmax : ℕ := ⌈2 * √((m : ℝ) * Real.log (m : ℝ))⌉₊
  obtain ⟨hb1, hbmax_div, hb2⟩ := bmax_small_eta_bounds hδ0 hδ_lt hη_pos hη_lt hm_ge_r hminv_le
    hlogm_gt1 hlogm_le_L1 hη_cube hsqrtδ_le_η3
  obtain ⟨t, s, K, ht_pos, hs, hK, hKδ_le, htail_le⟩ :=
    exists_criticalIndex_params_small_eta hδ0 hη_pos hη_lt
      (lt_of_lt_of_le hlogm_gt1 (Real.log_le_log hm_pos hm_le_δinv)) hδ_le_η6 hη_cube hpm_sqrt
      (by omega)
  intro hf
  have hdich := noiseSensitivity_le_criticalIndex_dichotomy hf hδ0 hδ1 hη_pos (by linarith) ht_pos
    hs hK (R := 2 / Real.pi * √δ + 985 * η * √δ) fun k g' a' θ' hg' ha' hreg' =>
      (noiseSensitivity_inv_le_of_regular hg' ha' hη_pos (by linarith) hreg' (by omega) hb1 hb2
        hη_pos (by linarith)).trans
        (regular_bound_le hδ0 hη_pos hη_lt hm_ge_r hminv_le hδ_le_η6 hlogm_gt1 (Nat.le_ceil _)
          hbmax_div hpm_sharp hpm_sqrt)
  rw [mul_assoc 4000, ← hη_mul_sqrt, ← mul_assoc]
  refine hdich.trans (max_le ?_ ?_)
  · linarith [mul_nonneg hη_pos.le (Real.sqrt_nonneg δ)]
  · linarith [mul_nonneg hη_pos.le (Real.sqrt_nonneg δ),
      show (0 : ℝ) ≤ 2 / Real.pi * √δ by positivity]

/-- **Uniform asymptotic upper bound**: for every `ε > 0`, there is `δ₀ > 0` such that every
linear threshold function on any number of variables satisfies `NS_δ[f] ≤ (2 / π + ε) √δ` for
all `δ ∈ (0, δ₀)` [Peres2004], [ODonnell2014]. -/
theorem IsPTF.eventually_noiseSensitivity_le_two_div_pi_add {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∀ (n : ℕ) (f : BooleanFunction n), IsPTF 1 f →
        noiseSensitivity δ f ≤ (2 / Real.pi + ε) * √δ := by
  refine ⟨min (1 / 2) ((ε / 8000) ^ 12), lt_min (by norm_num) (by positivity), ?_⟩
  rintro δ ⟨hδ0, hδ_lt⟩ n f hf
  obtain ⟨hδ1, hδ_ε⟩ := lt_min_iff.1 hδ_lt
  have hmain := hf.noiseSensitivity_le_two_div_pi_mul_sqrt_add hδ0 hδ1.le
  clear hf
  set L₁ : ℝ := Real.log (Real.exp 1 / δ)
  have hL1_pos : 0 < L₁ :=
    Real.log_pos ((one_lt_div hδ0).2 (by linarith [Real.add_one_le_exp (1 : ℝ)]))
  have hL1_le : L₁ ≤ 8 * δ ^ (-(1 / 4 : ℝ)) := by
    have hlog_le : Real.log ((Real.exp 1 / δ) ^ (1 / 4 : ℝ)) ≤ (Real.exp 1 / δ) ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (Real.exp 1 / δ) ^ (1 / 4 : ℝ))]
    linarith [show L₁ = 4 * Real.log ((Real.exp 1 / δ) ^ (1 / 4 : ℝ)) by real_log [L₁],
      show 4 * (Real.exp 1 / δ) ^ (1 / 4 : ℝ) ≤ 8 * δ ^ (-(1 / 4 : ℝ)) by
        real_log [exp_one_le_four]]
  have herr : 4000 * δ ^ (2 / 3 : ℝ) * L₁ ^ (1 / 3 : ℝ) ≤ ε * √δ := by real_log [hL1_le, hδ_ε]
  linarith

/-- **Matching lower bound from odd majorities**: for every `0 < δ ≤ 1 / 2`, the supremum of
`NS_δ[f] / √δ` over all linear threshold functions is at least `2 / π` [ODonnell2014]. -/
theorem two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    2 / Real.pi ≤
      sSup {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n),
        IsPTF 1 f ∧ r = noiseSensitivity δ f / √δ} := by
  set S : Set ℝ := {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n),
    IsPTF 1 f ∧ r = noiseSensitivity δ f / √δ}
  have hbdd : BddAbove S := ⟨5 * √(7 : ℝ) / 16, by
    rintro r ⟨n, f, hf, rfl⟩
    rw [div_le_iff₀ (Real.sqrt_pos.2 hδ0)]
    exact hf.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul hδ0.le hδ1⟩
  have hlim_le : Real.arccos (1 - 2 * δ) / Real.pi / √δ ≤ sSup S :=
    le_of_tendsto ((tendsto_noiseSensitivity_majority hδ0.le (by linarith)).div_const √δ)
      (Eventually.of_forall fun m =>
        le_csSup hbdd ⟨2 * m + 1, majority (2 * m + 1), isPTF_one_threshold _ _, rfl⟩)
  have harccos : 2 * √δ ≤ Real.arccos (1 - 2 * δ) := by
    set θ : ℝ := Real.arcsin (√δ)
    have hsin : Real.sin θ = √δ :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg δ]) (Real.sqrt_le_one.2 (by linarith))
    have hcos : Real.cos (2 * θ) = 1 - 2 * δ := by
      have h2 := Real.sin_sq_add_cos_sq θ
      rw [hsin, Real.sq_sqrt hδ0.le] at h2
      linarith [Real.cos_two_mul θ]
    rw [← hcos, Real.arccos_cos (by linarith [Real.arcsin_nonneg.2 (Real.sqrt_nonneg δ)])
      (by linarith [Real.arcsin_le_pi_div_two (√δ)])]
    linarith [Real.sin_le (Real.arcsin_nonneg.2 (Real.sqrt_nonneg δ))]
  refine le_trans ?_ hlim_le
  rw [le_div_iff₀ (Real.sqrt_pos.2 hδ0), div_mul_eq_mul_div]
  gcongr

/-- **Exact asymptotic constant `2 / π` in Peres's theorem**: as `δ → 0⁺`, the supremum of
`NS_δ[f] / √δ` over all linear threshold functions converges to `2 / π` [Peres2004],
[ODonnell2014]. -/
theorem tendsto_sSup_isPTF_one_noiseSensitivity_div_sqrt :
    Filter.Tendsto
      (fun δ : ℝ =>
        sSup {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n),
          IsPTF 1 f ∧ r = noiseSensitivity δ f / √δ})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / Real.pi)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    IsPTF.eventually_noiseSensitivity_le_two_div_pi_add (ε := ε / 2) (by linarith)
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀_pos (by norm_num), fun δ hδ0 hdist => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hdist
  have hlo := two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt hδ0 (lt_min_iff.1 hdist).2.le
  have hhi : sSup {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n),
      IsPTF 1 f ∧ r = noiseSensitivity δ f / √δ} ≤ 2 / Real.pi + ε / 2 :=
    csSup_le ⟨_, 1, majority 1, isPTF_one_threshold _ _, rfl⟩ fun r ⟨n, f, hf, hr⟩ => by
      rw [hr, div_le_iff₀ (Real.sqrt_pos.2 hδ0)]
      exact hδ₀ δ ⟨hδ0, (lt_min_iff.1 hdist).1⟩ n f hf
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlo)]
  exact sub_lt_iff_lt_add'.2 (hhi.trans_lt (by linarith only [hε]))

end Cslib.BitString
