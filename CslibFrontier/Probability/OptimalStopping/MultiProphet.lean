/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.MatroidProphet
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Probability.OptimalStopping.ProphetIID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multiple-choice `k`-prophet inequality

A gambler with selection capacity `k ≥ 1` observes `n` independent nonnegative values
`X₀, …, Xₙ₋₁` with laws `μ : Fin n → PMF ℝ≥0` sequentially in fixed (adversarial) order and may
accept at most `k` of them, collecting their sum. The offline prophet selects the `k` largest
values, collecting `MatroidProphet.expectedOpt (MatroidProphet.uniformMatroid (Fin n) k) μ`.

Whereas `MatroidProphet.expectedOpt_uniformMatroid_le_two_mul` establishes the `1/2` bound for
every `k`, this module proves **Alaei's `1 - 1 / √(k + 3)` multiple-choice prophet inequality**
([Alaei2014]): for every `k ≥ 1`, an online `k`-selection algorithm achieves expected total weight
at least `(1 - 1 / √(k + 3)) · E[OPT_k]` (`exists_multiProphet_bound`), matching `1/2` at `k = 1`,
strictly beating `1/2` for every `k ≥ 2` (`one_half_lt_magicianGamma`), and approaching `1` at the
optimal `1 - O(1 / √k)` rate (`tendsto_magicianGamma`). The result requires no integrability
hypothesis (`expectedOpt` may be `⊤`) and applies to arbitrary countable-support discrete laws with
atoms, under any arrival order (`exists_multiProphet_bound_perm`).

The proof follows Alaei's `γ`-conservative magician framework ([Alaei2014]):

1. **Ex-ante relaxation**: fix an offline optimal `k`-subset `I*(w)` for each realization `w` and
   let `xᵢ = P(i ∈ I*(X))`, so `∑ᵢ xᵢ ≤ k`. For each `i` with `xᵢ > 0`,
   `Prophet.exists_tieAccept_eq` yields a threshold `(τᵢ, coinᵢ)` accepting item `i` with
   probability `xᵢ` and expected accepted value at least `E[Xᵢ · 1_{i ∈ I*(X)}]`.
2. **`γ`-conservative magician** (`magicianDist`, `magician_openProb_eq`): given `k ≥ 1`,
   `γ = 1 - 1 / √(k + 3)`, and independent break probabilities `xᵢ ∈ [0, 1]` with `∑ᵢ xᵢ ≤ k`,
   the threshold magician tracks the law `pᵢ` of broken wands `Wᵢ ∈ {0, …, k}` and opens box `i`
   with state-dependent probability `magicianOpenProb k γ pᵢ s` (with `magicianOpenProb … k = 0`),
   achieving exact marginal opening probability `γ` whenever `pᵢ k ≤ 1 - γ`.
   The stop-loss potential `Φᵢ(s) = E[(Wᵢ - s)₊]` satisfies the monotone recurrence
   `Φ_{i+1}(s) ≤ max(Φᵢ(s), (1 - xᵢ) Φᵢ(s) + xᵢ (Φᵢ(s - 1) - (1 - γ)))`.
   For `k = 1`, `Φᵢ(0) ≤ γ ∑_{j<i} xⱼ ≤ 1/2 = 1 - γ`. For `k ≥ 2`, an explicit `C¹` convex
   quadratic spline super-solution `U(t, s) = f_R(a t - s)` with `a = 1 - 1/(2s) - 1/(2s²)` and
   `R = a² / (4(a - γ))` (where `s = √(k + 3)`) bounds `pᵢ(k) = Φᵢ(k - 1) ≤ U(k, k - 1) ≤ 1 - γ`
   at every step (`magicianDist_last_le`).
3. **Online execution and derandomization**: running the magician online with independent
   per-step coins achieves exact opening probability `γ` at every item independently of its value,
   giving expected total weight at least `γ · E[OPT_k]`. Averaging over the finite coin table
   extracts a single deterministic online `k`-selection policy `DetKPolicy n` with the same bound.

## Main definitions

* `Cslib.Probability.OptimalStopping.MultiProphet.magicianGamma`: Alaei's competitive ratio
  `1 - 1 / √(k + 3)`.
* `Cslib.Probability.OptimalStopping.MultiProphet.magicianDist`,
  `Cslib.Probability.OptimalStopping.MultiProphet.magicianOpenProb`: the `γ`-conservative magician's
  wand-count distribution sequence and state-dependent opening probabilities.
* `Cslib.Probability.OptimalStopping.MultiProphet.DetKPolicy`,
  `Cslib.Probability.OptimalStopping.MultiProphet.detKRun`,
  `Cslib.Probability.OptimalStopping.MultiProphet.expectedDetKWeight`: deterministic online
  `k`-selection policies, their accepted subset, and their expected weight.

## Main results

* `Cslib.Probability.OptimalStopping.MultiProphet.magicianGamma_one`,
  `Cslib.Probability.OptimalStopping.MultiProphet.one_half_lt_magicianGamma`,
  `Cslib.Probability.OptimalStopping.MultiProphet.tendsto_magicianGamma`: `magicianGamma 1 = 1/2`,
  `1/2 < magicianGamma k` for `k ≥ 2`, and `magicianGamma k → 1`.
* `Cslib.Probability.OptimalStopping.MultiProphet.magicianOpenProb_mem_Icc`,
  `Cslib.Probability.OptimalStopping.MultiProphet.magicianOpenProb_last`,
  `Cslib.Probability.OptimalStopping.MultiProphet.magicianDist_valid`: basic validity of the
  magician's opening probabilities (in `[0, 1]`, vanishing at `k`) and wand-count distributions.
* `Cslib.Probability.OptimalStopping.MultiProphet.magicianDist_last_le`,
  `Cslib.Probability.OptimalStopping.MultiProphet.magician_openProb_eq`: Alaei's `γ`-conservative
  magician opens every box with exact probability `1 - 1 / √(k + 3)`.
* `Cslib.Probability.OptimalStopping.MultiProphet.detKRun_card_le`: `detKRun` always selects at
  most `k` items.
* `Cslib.Probability.OptimalStopping.MultiProphet.exists_multiProphet_bound`,
  `Cslib.Probability.OptimalStopping.MultiProphet.exists_multiProphet_bound_perm`: the
  `1 - 1 / √(k + 3)` multiple-choice `k`-prophet inequality (in standard and arbitrary arrival
  orders).

## References

* [S. Alaei, *Bayesian Combinatorial Auctions: Expanding Single Buyer Mechanisms to Many
  Buyers*][Alaei2014]
-/

public section

namespace Cslib.Probability.OptimalStopping.MultiProphet

open Cslib.Probability.PMF
open Cslib.Probability.OptimalStopping
open Cslib.Probability.OptimalStopping.Prophet
open Cslib.Probability.OptimalStopping.MatroidProphet
open scoped ENNReal NNReal

/-! ### Alaei's competitive ratio `1 - 1 / √(k + 3)` -/

/-- Alaei's multiple-choice competitive ratio `1 - 1 / √(k + 3)`. -/
@[expose] noncomputable def magicianGamma (k : ℕ) : ℝ :=
  1 - 1 / Real.sqrt ((k : ℝ) + 3)

theorem magicianGamma_one : magicianGamma 1 = 1 / 2 := by
  unfold magicianGamma
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h4]

theorem magicianGamma_pos (k : ℕ) : 0 < magicianGamma k := by
  unfold magicianGamma
  have h1 : (1 : ℝ) < Real.sqrt ((k : ℝ) + 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hdiv : 1 / Real.sqrt ((k : ℝ) + 3) < 1 := by
    rw [div_lt_one (by linarith)]
    exact h1
  linarith

theorem magicianGamma_lt_one (k : ℕ) : magicianGamma k < 1 := by
  unfold magicianGamma
  have hpos : 0 < Real.sqrt ((k : ℝ) + 3) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < 1 / Real.sqrt ((k : ℝ) + 3) := by positivity
  linarith

/-- For every `k ≥ 2`, `1 - 1 / √(k + 3)` strictly beats the `1/2` barrier. -/
theorem one_half_lt_magicianGamma {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2 : ℝ) < magicianGamma k := by
  unfold magicianGamma
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt : (2 : ℝ) < Real.sqrt ((k : ℝ) + 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hdiv : 1 / Real.sqrt ((k : ℝ) + 3) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) hsqrt
  linarith

/-- As the capacity `k → ∞`, Alaei's ratio `1 - 1 / √(k + 3)` tends to `1`. -/
theorem tendsto_magicianGamma :
    Filter.Tendsto magicianGamma Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 3) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Filter.Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 3)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp h1 (max b 0 ^ 2)
      refine ⟨N, fun n hn => ?_⟩
      have hge : max b 0 ^ 2 ≤ (n : ℝ) + 3 := hN n hn
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt ((n : ℝ) + 3) := Real.sqrt_le_sqrt hge
  have h3 : Filter.Tendsto (fun k : ℕ => 1 / Real.sqrt ((k : ℝ) + 3)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h2
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  change Filter.Tendsto (fun k : ℕ => 1 - 1 / Real.sqrt ((k : ℝ) + 3)) Filter.atTop (nhds 1)
  simpa only [sub_zero] using h4

/-! ### Quadratic spline super-solution for the `γ`-conservative magician -/

/-- Convex `C¹` quadratic spline `f_R(z)`: `0` on `(-∞, -R]`, `(z + R)² / (4R)` on `[-R, R]`,
and `z` on `[R, ∞)`. -/
private noncomputable def qSpline (R z : ℝ) : ℝ :=
  if z ≤ -R then 0
  else if z ≤ R then (z + R) ^ 2 / (4 * R)
  else z

/-- Derivative of `qSpline R`: `0` on `(-∞, -R]`, `(z + R) / (2R)` on `[-R, R]`, `1` on `[R, ∞)`. -/
private noncomputable def qSplineDeriv (R z : ℝ) : ℝ :=
  if z ≤ -R then 0
  else if z ≤ R then (z + R) / (2 * R)
  else 1

private theorem qSpline_nonneg {R : ℝ} (hR : 0 < R) (z : ℝ) : 0 ≤ qSpline R z := by
  unfold qSpline
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · linarith

private theorem id_le_qSpline {R : ℝ} (hR : 0 < R) (z : ℝ) : z ≤ qSpline R z := by
  unfold qSpline
  split_ifs with h1 h2
  · linarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z - R)]
  · exact le_rfl

private theorem qSpline_mono {R : ℝ} (hR : 0 < R) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    qSpline R z₁ ≤ qSpline R z₂ := by
  unfold qSpline
  split_ifs with h1 h2 h3 h4 h5
  · exact le_rfl
  · positivity
  · linarith
  · linarith
  · have hpos : 0 ≤ z₁ + R := by linarith
    have hle : z₁ + R ≤ z₂ + R := by linarith
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hpos hle 2) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z₁ - R)]
  · linarith
  · linarith
  · exact hz

/-- Convexity lower bound: `qSpline R z + h * qSplineDeriv R z ≤ qSpline R (z + h)` for `h ≥ 0`. -/
private theorem qSpline_convex_step {R : ℝ} (hR : 0 < R) (z : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    qSpline R z + h * qSplineDeriv R z ≤ qSpline R (z + h) := by
  unfold qSpline qSplineDeriv
  split_ifs with h1 h2 h3 h4 h5 h6
  · linarith
  · simp only [mul_zero, add_zero]; positivity
  · linarith
  · linarith
  · have h4R : (0 : ℝ) < 4 * R := by positivity
    rw [show (z + R) ^ 2 / (4 * R) + h * ((z + R) / (2 * R)) =
      ((z + R) ^ 2 + 2 * h * (z + R)) / (4 * R) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg h]) h4R.le
  · have h4R : (0 : ℝ) < 4 * R := by positivity
    rw [show (z + R) ^ 2 / (4 * R) + h * ((z + R) / (2 * R)) =
      ((z + R) ^ 2 + 2 * h * (z + R)) / (4 * R) by field_simp; ring,
      div_le_iff₀ h4R]
    nlinarith [sq_nonneg (R - z), mul_nonneg (show 0 ≤ R - z by linarith)
      (show 0 ≤ z + h - R by linarith)]
  · linarith
  · linarith
  · linarith

/-- Key finite-difference inequality for `qSpline`: for every `R ≥ 1 / 2`, `a ∈ [0, 1]`, and
`z ∈ ℝ`, `qSpline R (z + 1) - qSpline R z - a * qSplineDeriv R z ≤ (1 - a) + a² / (4R)`. -/
private theorem qSpline_diff_le {R a : ℝ} (hR : 1 / 2 ≤ R) (ha1 : a ≤ 1) (z : ℝ) :
    qSpline R (z + 1) - qSpline R z - a * qSplineDeriv R z ≤ (1 - a) + a ^ 2 / (4 * R) := by
  have hRpos : 0 < R := by linarith
  have h4R : 0 < 4 * R := by positivity
  have h1_4R : 1 / (4 * R) ≤ (1 - a) + a ^ 2 / (4 * R) := by
    rw [← sub_nonneg]
    have : (1 - a) + a ^ 2 / (4 * R) - 1 / (4 * R) =
        (1 - a) * (4 * R - (1 + a)) / (4 * R) := by field_simp; ring
    rw [this]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) h4R.le
  unfold qSpline qSplineDeriv
  split_ifs with h1 h2 h3 h4 h5 h6
  · have : 0 ≤ (1 - a) + a ^ 2 / (4 * R) := add_nonneg (by linarith) (by positivity)
    linarith
  · linarith
  · linarith
  · have hu : 0 ≤ z + 1 + R := by linarith
    have hu1 : z + 1 + R ≤ 1 := by linarith
    have hsq : (z + 1 + R) ^ 2 / (4 * R) ≤ 1 / (4 * R) :=
      div_le_div_of_nonneg_right (by nlinarith) h4R.le
    linarith
  · have hLHS : (z + 1 + R) ^ 2 / (4 * R) - (z + R) ^ 2 / (4 * R) - a * ((z + R) / (2 * R)) =
        (1 - a) * ((z + R) / (2 * R)) + 1 / (4 * R) := by field_simp; ring
    rw [hLHS]
    have hslope : (z + R) / (2 * R) ≤ 1 - 1 / (2 * R) := by
      rw [show 1 - 1 / (2 * R) = (2 * R - 1) / (2 * R) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hstep1 : (1 - a) * ((z + R) / (2 * R)) + 1 / (4 * R) ≤
        (1 - a) * (1 - 1 / (2 * R)) + 1 / (4 * R) := by gcongr
    have hstep2 : (1 - a) * (1 - 1 / (2 * R)) + 1 / (4 * R) ≤ (1 - a) + a ^ 2 / (4 * R) := by
      rw [← sub_nonneg]
      have : (1 - a) + a ^ 2 / (4 * R) - ((1 - a) * (1 - 1 / (2 * R)) + 1 / (4 * R)) =
          (a - 1) ^ 2 / (4 * R) := by field_simp; ring
      rw [this]; positivity
    exact hstep1.trans hstep2
  · linarith
  · linarith
  · rw [← sub_nonneg]
    have : (1 - a) + a ^ 2 / (4 * R) - ((z + 1) - (z + R) ^ 2 / (4 * R) - a * ((z + R) / (2 * R))) =
        (R - z - a) ^ 2 / (4 * R) := by field_simp; ring
    rw [this]; positivity
  · have : 0 ≤ a ^ 2 / (4 * R) := by positivity
    linarith

/-- Closed-form spline verification for Alaei's `γ = 1 - 1 / √(k + 3)` for every `k ≥ 2`. -/
private theorem exists_qSpline_params {k : ℕ} (hk : 2 ≤ k) :
    ∃ a R : ℝ,
      magicianGamma k ≤ a ∧ a ≤ 1 ∧ 1 / 2 ≤ R ∧
      (1 - a) + a ^ 2 / (4 * R) ≤ 1 - magicianGamma k ∧
      qSpline R (a * k - ((k : ℝ) - 1)) ≤ 1 - magicianGamma k := by
  set s : ℝ := Real.sqrt ((k : ℝ) + 3) with hs_def
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs_sq : s ^ 2 = (k : ℝ) + 3 := Real.sq_sqrt (by positivity)
  have hs_ge_sq : (5 : ℝ) ≤ s ^ 2 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_gt2 : (2 : ℝ) < s := by
    rw [hs_def, Real.lt_sqrt (by norm_num)]; linarith
  have hs_sub1 : 0 < s - 1 := by linarith
  have hs_ge223 : (223 / 100 : ℝ) ≤ s := by
    rw [hs_def, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  set γ : ℝ := magicianGamma k with hγ_def
  have hγ_eq : γ = 1 - 1 / s := rfl
  set a : ℝ := 1 - 1 / (2 * s) - 1 / (2 * s ^ 2) with ha_def
  set R : ℝ := (2 * s + 1) ^ 2 * (s - 1) / (8 * s ^ 2) with hR_def
  have ha_sub_γ : a - γ = (s - 1) / (2 * s ^ 2) := by
    rw [ha_def, hγ_eq]; field_simp; ring
  have ha_fac : a = (2 * s + 1) * (s - 1) / (2 * s ^ 2) := by
    rw [ha_def]; field_simp; ring
  have ha_ge : γ ≤ a := by
    have : 0 ≤ a - γ := by rw [ha_sub_γ]; positivity
    linarith
  have ha_le : a ≤ 1 := by
    rw [ha_def]
    have h1 : 0 ≤ 1 / (2 * s) := by positivity
    have h2 : 0 ≤ 1 / (2 * s ^ 2) := by positivity
    linarith
  have hR_ge : 1 / 2 ≤ R := by
    rw [hR_def, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hpoly : 4 * s ^ 3 - 4 * s ^ 2 - 3 * s - 1 =
        4 * s ^ 2 * (s - 2) + 4 * s * (s - 2) + 5 * (s - 2) + 9 := by ring
    nlinarith
  have hR_pos : 0 < R := by linarith
  have hdiff : (1 - a) + a ^ 2 / (4 * R) = 1 - γ := by
    have hs1 : s - 1 ≠ 0 := hs_sub1.ne'
    have h2s1 : 2 * s + 1 ≠ 0 := by linarith
    rw [ha_fac, hR_def, hγ_eq]
    field_simp
    ring
  refine ⟨a, R, ha_ge, ha_le, hR_ge, hdiff.le, ?_⟩
  set z : ℝ := a * k - ((k : ℝ) - 1) with hz_def
  have hk_eq : (k : ℝ) = s ^ 2 - 3 := by linarith
  have hz_add_R : z + R = (4 * s ^ 2 + 9 * s + 11) / (8 * s ^ 2) := by
    rw [hz_def, ha_def, hR_def, hk_eq]
    field_simp
    ring
  have hz_le_R : z ≤ R := by
    have hdiff_zR : 2 * R - (z + R) = (8 * s ^ 3 - 4 * s ^ 2 - 15 * s - 13) / (8 * s ^ 2) := by
      rw [hR_def, hz_add_R]; field_simp; ring
    have hnum : 0 ≤ 8 * s ^ 3 - 4 * s ^ 2 - 15 * s - 13 := by
      have hfac : 8 * s ^ 3 - 4 * s ^ 2 - 15 * s - 13 =
          (8 * s - 4) * (s ^ 2 - 5) + (25 * s - 33) := by ring
      rw [hfac]
      nlinarith
    have : 0 ≤ 2 * R - (z + R) := by rw [hdiff_zR]; positivity
    linarith
  have hz_gt_negR : ¬ (z ≤ -R) := by
    have : 0 < z + R := by rw [hz_add_R]; positivity
    linarith
  simp only [qSpline, hz_gt_negR, hz_le_R, ↓reduceIte, hγ_eq, sub_sub_cancel]
  rw [div_le_div_iff₀ (by positivity) hs_pos]
  have hLHS_RHS : 4 * R * 1 - s * (z + R) ^ 2 =
      (112 * s ^ 4 - 72 * s ^ 3 - 265 * s ^ 2 - 230 * s - 121) / (64 * s ^ 3) := by
    rw [hR_def, hz_add_R]; field_simp; ring
  have hpoly_pos : 0 ≤ 112 * s ^ 4 - 72 * s ^ 3 - 265 * s ^ 2 - 230 * s - 121 := by
    set d : ℝ := s - 223 / 100 with hd_def
    have hd : 0 ≤ d := by linarith
    have hs_d : s = d + 223 / 100 := by linarith
    rw [hs_d]
    have hexp :
        112 * (d + 223 / 100) ^ 4 - 72 * (d + 223 / 100) ^ 3 -
          265 * (d + 223 / 100) ^ 2 - 230 * (d + 223 / 100) - 121 =
        112 * d ^ 4 + (23176 / 25) * d ^ 3 + (1621943 / 625) * d ^ 2 +
          (38782494 / 15625) * d + 15283539 / 781250 := by ring
    rw [hexp]
    positivity
  have hsub : 0 ≤ 4 * R * 1 - s * (z + R) ^ 2 := by rw [hLHS_RHS]; positivity
  linarith

/-! ### The `γ`-conservative magician on `Fin (k + 1)` -/

/-- Cumulative mass strictly below `s` under `p : Fin (k + 1) → ℝ`. -/
private def magicianCdf {k : ℕ} (p : Fin (k + 1) → ℝ) (s : ℕ) : ℝ :=
  ∑ j : Fin (k + 1), if j.val < s then p j else 0

/-- State-dependent box-opening probability of the `γ`-conservative magician when `s` wands have
broken so far (always `0` at `s = k`). -/
noncomputable def magicianOpenProb (k : ℕ) (γ : ℝ) (p : Fin (k + 1) → ℝ)
    (s : Fin (k + 1)) : ℝ :=
  if s.val < k ∧ p s ≠ 0 then
    (min (magicianCdf p (s.val + 1)) γ - min (magicianCdf p s.val) γ) / p s
  else 0

/-- One step of the `γ`-conservative magician's wand-count distribution transition on a box with
break probability `x`. -/
private noncomputable def magicianStep (k : ℕ) (γ x : ℝ) (p : Fin (k + 1) → ℝ)
    (s : Fin (k + 1)) : ℝ :=
  let flow : ℕ → ℝ := fun j =>
    if j < k then x * (min (magicianCdf p (j + 1)) γ - min (magicianCdf p j) γ) else 0
  p s - flow s.val + if 0 < s.val then flow (s.val - 1) else 0

/-- Distribution of broken wands before step `i` under the `γ`-conservative magician on break
probabilities `x : Fin n → ℝ`. -/
noncomputable def magicianDist {n : ℕ} (k : ℕ) (γ : ℝ) (x : Fin n → ℝ) :
    ℕ → Fin (k + 1) → ℝ
  | 0 => fun s => if s.val = 0 then 1 else 0
  | i + 1 =>
      if h : i < n then magicianStep k γ (x ⟨i, h⟩) (magicianDist k γ x i)
      else magicianDist k γ x i

private theorem sum_prefix_succ {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    (∑ j : Fin n, if j.val < i + 1 then x j else 0) =
      (∑ j : Fin n, if j.val < i then x j else 0) + x ⟨i, hi⟩ := by
  have hpt (j : Fin n) :
      (if j.val < i + 1 then x j else 0) =
        (if j.val < i then x j else 0) + (if j = ⟨i, hi⟩ then x j else 0) := by
    by_cases h1 : j.val < i
    · have hne : j ≠ ⟨i, hi⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, Nat.lt_succ_of_lt h1, hne]
    · by_cases h2 : j = ⟨i, hi⟩
      · subst h2; simp
      · have hne : j.val ≠ i := fun hv => h2 (Fin.ext hv)
        have hnot : ¬ (j.val < i + 1) := by omega
        simp [h1, h2, hnot]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp

private theorem magicianCdf_zero {k : ℕ} (p : Fin (k + 1) → ℝ) : magicianCdf p 0 = 0 := by
  simp [magicianCdf]

private theorem magicianCdf_succ {k : ℕ} (p : Fin (k + 1) → ℝ) {s : ℕ} (hs : s < k + 1) :
    magicianCdf p (s + 1) = magicianCdf p s + p ⟨s, hs⟩ :=
  sum_prefix_succ p hs

private theorem magicianCdf_diff {k : ℕ} (p : Fin (k + 1) → ℝ) (s : Fin (k + 1)) :
    magicianCdf p (s.val + 1) - magicianCdf p s.val = p s := by
  rw [magicianCdf_succ p s.isLt]
  have hmk : (⟨s.val, s.isLt⟩ : Fin (k + 1)) = s := Fin.ext rfl
  rw [hmk]; ring

private theorem magicianCdf_top {k : ℕ} (p : Fin (k + 1) → ℝ) :
    magicianCdf p (k + 1) = ∑ j : Fin (k + 1), p j := by
  unfold magicianCdf
  refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]

private theorem magicianCdf_mono {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) : magicianCdf p s₁ ≤ magicianCdf p s₂ := by
  unfold magicianCdf
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact hp j
  · exact le_rfl

private theorem min_sub_min_nonneg {a b c : ℝ} (hab : a ≤ b) : 0 ≤ min b c - min a c :=
  sub_nonneg.mpr (min_le_min_right c hab)

private theorem min_sub_min_le {a b c : ℝ} (hab : a ≤ b) : min b c - min a c ≤ b - a := by
  rcases le_total a c with hac | hca
  · rcases le_total b c with hbc | hcb
    · rw [min_eq_left hbc, min_eq_left hac]
    · rw [min_eq_right hcb, min_eq_left hac]; linarith
  · rw [min_eq_right (hca.trans hab), min_eq_right hca]; linarith

private theorem mul_magicianOpenProb {k : ℕ} (γ : ℝ) (p : Fin (k + 1) → ℝ)
    {s : Fin (k + 1)} (hs : s.val < k) :
    p s * magicianOpenProb k γ p s =
      min (magicianCdf p (s.val + 1)) γ - min (magicianCdf p s.val) γ := by
  unfold magicianOpenProb
  by_cases hp0 : p s = 0
  · simp only [hp0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_mul]
    rw [magicianCdf_succ p (by omega)]
    have hmk : (⟨s.val, by omega⟩ : Fin (k + 1)) = s := Fin.ext rfl
    rw [hmk, hp0, add_zero, sub_self]
  · simp only [hs, hp0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact mul_div_cancel₀ _ hp0

/-- The state-dependent opening probability `magicianOpenProb k γ p s` lies in `[0, 1]` whenever
`p` is nonnegative. -/
theorem magicianOpenProb_mem_Icc {k : ℕ} (γ : ℝ) {p : Fin (k + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (s : Fin (k + 1)) :
    0 ≤ magicianOpenProb k γ p s ∧ magicianOpenProb k γ p s ≤ 1 := by
  unfold magicianOpenProb
  split_ifs with h
  · have hpos : 0 < p s := lt_of_le_of_ne (hp s) (Ne.symm h.2)
    have hle : magicianCdf p s.val ≤ magicianCdf p (s.val + 1) :=
      magicianCdf_mono hp (Nat.le_succ _)
    refine ⟨div_nonneg (min_sub_min_nonneg hle) hpos.le, ?_⟩
    rw [div_le_one hpos, ← magicianCdf_diff p s]
    exact min_sub_min_le hle
  · exact ⟨le_rfl, zero_le_one⟩

/-- When all `k` wands have broken (`s = Fin.last k`), the magician never opens a box. -/
theorem magicianOpenProb_last (k : ℕ) (γ : ℝ) (p : Fin (k + 1) → ℝ) :
    magicianOpenProb k γ p (Fin.last k) = 0 := by
  simp [magicianOpenProb]

private theorem magicianStep_nonneg {k : ℕ} {γ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {p : Fin (k + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (s : Fin (k + 1)) :
    0 ≤ magicianStep k γ x p s := by
  unfold magicianStep
  dsimp only
  have hflow_le :
      (if s.val < k then x * (min (magicianCdf p (s.val + 1)) γ - min (magicianCdf p s.val) γ)
        else 0) ≤ p s := by
    split_ifs with hs
    · have hle : magicianCdf p s.val ≤ magicianCdf p (s.val + 1) :=
        magicianCdf_mono hp (Nat.le_succ _)
      calc x * (min (magicianCdf p (s.val + 1)) γ - min (magicianCdf p s.val) γ)
          ≤ 1 * (min (magicianCdf p (s.val + 1)) γ - min (magicianCdf p s.val) γ) := by
            gcongr; exact min_sub_min_nonneg hle
        _ = min (magicianCdf p (s.val + 1)) γ - min (magicianCdf p s.val) γ := one_mul _
        _ ≤ p s := by rw [← magicianCdf_diff p s]; exact min_sub_min_le hle
    · exact hp s
  have hprev : 0 ≤ if 0 < s.val then
      (if s.val - 1 < k then
        x * (min (magicianCdf p (s.val - 1 + 1)) γ - min (magicianCdf p (s.val - 1)) γ) else 0)
      else 0 := by
    split_ifs <;> [exact mul_nonneg hx0 (min_sub_min_nonneg (magicianCdf_mono hp (Nat.le_succ _)));
      exact le_rfl; exact le_rfl]
  linarith

private theorem sum_magicianStep {k : ℕ} (γ x : ℝ) (p : Fin (k + 1) → ℝ) :
    ∑ s : Fin (k + 1), magicianStep k γ x p s = ∑ s : Fin (k + 1), p s := by
  let f : ℕ → ℝ := fun j =>
    if j < k then x * (min (magicianCdf p (j + 1)) γ - min (magicianCdf p j) γ) else 0
  change ∑ s : Fin (k + 1), (p s - f s.val + if 0 < s.val then f (s.val - 1) else 0) = _
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hshift : ∑ s : Fin (k + 1), (if 0 < s.val then f (s.val - 1) else 0) =
      ∑ s : Fin (k + 1), f s.val := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hlast : f (Fin.last k).val = 0 := by simp [f]
    rw [hlast, add_zero]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ,
      Nat.zero_lt_succ, Nat.add_sub_cancel, Fin.val_castSucc]
  linarith

/-- For break probabilities `x i ∈ [0, 1]`, every step `magicianDist k γ x i` is a valid
probability distribution on `Fin (k + 1)`. -/
theorem magicianDist_valid {n : ℕ} (k : ℕ) (γ : ℝ) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    ∀ i : ℕ, (∀ s, 0 ≤ magicianDist k γ x i s) ∧ ∑ s, magicianDist k γ x i s = 1
  | 0 => by
      refine ⟨fun s => by simp only [magicianDist]; split_ifs <;> norm_num, ?_⟩
      simp only [magicianDist]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
  | i + 1 => by
      obtain ⟨hnn, hsum⟩ := magicianDist_valid k γ hx0 hx1 i
      simp only [magicianDist]
      split_ifs with h
      · exact ⟨fun s => magicianStep_nonneg (hx0 ⟨i, h⟩) (hx1 ⟨i, h⟩) hnn s,
          (sum_magicianStep γ (x ⟨i, h⟩) _).trans hsum⟩
      · exact ⟨hnn, hsum⟩

/-- Stop-loss potential `Φ(p, s) = E[(W - s)₊]` for a distribution `p` on `Fin (k + 1)`. -/
private def stopLoss {k : ℕ} (p : Fin (k + 1) → ℝ) (s : ℕ) : ℝ :=
  ∑ j : Fin (k + 1), if s ≤ j.val then ((j.val - s : ℕ) : ℝ) * p j else 0

private theorem stopLoss_last {k : ℕ} (hk : 1 ≤ k) (p : Fin (k + 1) → ℝ) :
    stopLoss p (k - 1) = p ⟨k, Nat.lt_succ_self k⟩ := by
  unfold stopLoss
  rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
  · have hle : k - 1 ≤ k := Nat.sub_le k 1
    have hsub : k - (k - 1) = 1 := by omega
    simp [hle, hsub]
  · intro j _ hj
    have hlt : j.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
      (fun hv => hj (Fin.ext hv))
    by_cases hle : k - 1 ≤ j.val
    · have : j.val - (k - 1) = 0 := by omega
      simp [hle, this]
    · simp [hle]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem stopLoss_sub_succ {k : ℕ} (p : Fin (k + 1) → ℝ) (hsum : ∑ j, p j = 1) (s : ℕ) :
    stopLoss p s - stopLoss p (s + 1) = 1 - magicianCdf p (s + 1) := by
  have h1 : stopLoss p s - stopLoss p (s + 1) =
      ∑ j : Fin (k + 1), if s + 1 ≤ j.val then p j else 0 := by
    unfold stopLoss
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : s + 1 ≤ j.val
    · have h0 : s ≤ j.val := by omega
      have hcast : ((j.val - s : ℕ) : ℝ) - ((j.val - (s + 1) : ℕ) : ℝ) = 1 := by
        have : j.val - s = (j.val - (s + 1)) + 1 := by omega
        rw [this]; push_cast; ring
      simp only [h0, h1, ↓reduceIte]
      rw [← sub_mul, hcast, one_mul]
    · by_cases h0 : s ≤ j.val
      · have heq : j.val - s = 0 := by omega
        simp [h0, h1, heq]
      · simp [h0, h1]
  rw [h1]
  have hpart : (∑ j : Fin (k + 1), if j.val < s + 1 then p j else 0) +
      (∑ j : Fin (k + 1), if s + 1 ≤ j.val then p j else 0) = ∑ j : Fin (k + 1), p j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < s + 1
    · have hge : ¬ (s + 1 ≤ j.val) := by omega
      simp [hj, hge]
    · have hge : s + 1 ≤ j.val := by omega
      simp [hj, hge]
  unfold magicianCdf
  linarith

/-- Exact one-step recurrence for the stop-loss potential under `magicianStep`. -/
private theorem stopLoss_magicianStep {k : ℕ} (γ x : ℝ) (p : Fin (k + 1) → ℝ) (s : ℕ) :
    stopLoss (magicianStep k γ x p) s - stopLoss p s =
      if s < k then x * (min (magicianCdf p k) γ - min (magicianCdf p s) γ) else 0 := by
  let f : ℕ → ℝ := fun j =>
    if j < k then x * (min (magicianCdf p (j + 1)) γ - min (magicianCdf p j) γ) else 0
  have hstep : stopLoss (magicianStep k γ x p) s - stopLoss p s =
      ∑ j : Fin (k + 1), if s ≤ j.val then
        ((j.val - s : ℕ) : ℝ) * ((if 0 < j.val then f (j.val - 1) else 0) - f j.val)
      else 0 := by
    unfold stopLoss magicianStep
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if s ≤ j.val then ((j.val - s : ℕ) : ℝ) *
        (p j - f j.val + if 0 < j.val then f (j.val - 1) else 0) else 0) -
      (if s ≤ j.val then ((j.val - s : ℕ) : ℝ) * p j else 0) = _
    split_ifs <;> ring
  rw [hstep]
  have hsum_f : (∑ j : Fin (k + 1), if s ≤ j.val then
      ((j.val - s : ℕ) : ℝ) * ((if 0 < j.val then f (j.val - 1) else 0) - f j.val)
    else 0) = ∑ j ∈ Finset.Ico s k, f j := by
    have hsplit : (∑ j : Fin (k + 1), if s ≤ j.val then
        ((j.val - s : ℕ) : ℝ) * ((if 0 < j.val then f (j.val - 1) else 0) - f j.val)
      else 0) =
        (∑ j : Fin (k + 1), if s ≤ j.val then
          ((j.val - s : ℕ) : ℝ) * (if 0 < j.val then f (j.val - 1) else 0) else 0) -
        (∑ j : Fin (k + 1), if s ≤ j.val then ((j.val - s : ℕ) : ℝ) * f j.val else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (if s ≤ (0 : Fin (k + 1)).val then
        (((0 : Fin (k + 1)).val - s : ℕ) : ℝ) *
          (if 0 < (0 : Fin (k + 1)).val then f ((0 : Fin (k + 1)).val - 1) else 0)
        else 0) = 0 := by simp
    have hlast : (if s ≤ (Fin.last k).val then
        (((Fin.last k).val - s : ℕ) : ℝ) * f (Fin.last k).val else 0) = 0 := by
      simp [f]
    rw [h0, zero_add, hlast, add_zero, ← Finset.sum_sub_distrib]
    have hfin : (∑ j : Fin k,
        ((if s ≤ j.val + 1 then ((j.val + 1 - s : ℕ) : ℝ) * f j.val else 0) -
          (if s ≤ j.val then ((j.val - s : ℕ) : ℝ) * f j.val else 0))) =
        ∑ j : Fin k, if s ≤ j.val then f j.val else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : s ≤ j.val
      · have hj1 : s ≤ j.val + 1 := by omega
        have hcast : ((j.val + 1 - s : ℕ) : ℝ) - ((j.val - s : ℕ) : ℝ) = 1 := by
          have : j.val + 1 - s = (j.val - s) + 1 := by omega
          rw [this]; push_cast; ring
        simp only [hj, hj1, ↓reduceIte]
        rw [← sub_mul, hcast, one_mul]
      · by_cases hj1 : s ≤ j.val + 1
        · have heq : j.val + 1 - s = 0 := by omega
          simp [hj, hj1, heq]
        · simp [hj, hj1]
    have hconv : (∑ j : Fin k,
        ((if s ≤ j.succ.val then ((j.succ.val - s : ℕ) : ℝ) *
            (if 0 < j.succ.val then f (j.succ.val - 1) else 0) else 0) -
          (if s ≤ j.castSucc.val then ((j.castSucc.val - s : ℕ) : ℝ) * f j.castSucc.val
            else 0))) =
        ∑ j : Fin k, if s ≤ j.val then f j.val else 0 := by
      simpa only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel,
        Fin.val_castSucc] using hfin
    rw [hconv, Fin.sum_univ_eq_sum_range (fun j => if s ≤ j then f j else 0) k]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  rw [hsum_f]
  split_ifs with hsk
  · have hcongr : ∑ j ∈ Finset.Ico s k, f j =
        x * ∑ j ∈ Finset.Ico s k,
          (min (magicianCdf p (j + 1)) γ - min (magicianCdf p j) γ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [f, (Finset.mem_Ico.mp hj).2]
    rw [hcongr, Finset.sum_Ico_sub (fun j => min (magicianCdf p j) γ) hsk.le]
  · rw [Finset.Ico_eq_empty_of_le (not_lt.mp hsk), Finset.sum_empty]

/-- Unconditional upper bound on `stopLoss (magicianStep k γ x p) 0`. -/
private theorem stopLoss_magicianStep_zero_le {k : ℕ} {γ x : ℝ} (hγ : 0 ≤ γ) (hx0 : 0 ≤ x)
    (p : Fin (k + 1) → ℝ) :
    stopLoss (magicianStep k γ x p) 0 ≤ stopLoss p 0 + γ * x := by
  have h := stopLoss_magicianStep γ x p 0
  rw [magicianCdf_zero, min_eq_left hγ, sub_zero] at h
  split_ifs at h
  · have hmin : min (magicianCdf p k) γ ≤ γ := min_le_right _ _
    have hmul : x * min (magicianCdf p k) γ ≤ x * γ := mul_le_mul_of_nonneg_left hmin hx0
    linarith
  · have : 0 ≤ γ * x := mul_nonneg hγ hx0
    linarith

private theorem sum_prefix_of_ge {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (hi : ¬ (i < n)) :
    (∑ j : Fin n, if j.val < i + 1 then x j else 0) =
      ∑ j : Fin n, if j.val < i then x j else 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < i := lt_of_lt_of_le j.isLt (not_lt.mp hi)
  simp [hj, Nat.lt_succ_of_lt hj]

/-- Mean broken-wand bound: `E[W_i] = stopLoss (magicianDist k γ x i) 0 ≤ γ * ∑_{j<i} x_j`. -/
private theorem stopLoss_magicianDist_zero_le {n k : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) :
    ∀ i : ℕ, stopLoss (magicianDist k γ x i) 0 ≤ γ * ∑ j : Fin n, if j.val < i then x j else 0
  | 0 => by
      have hz : stopLoss (magicianDist k γ x 0) 0 = 0 := by
        unfold stopLoss magicianDist
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j.val = 0 <;> simp [hj]
      simp [hz]
  | i + 1 => by
      have ih := stopLoss_magicianDist_zero_le (k := k) hγ0 hx0 i
      by_cases hi : i < n
      · rw [show magicianDist k γ x (i + 1) =
          magicianStep k γ (x ⟨i, hi⟩) (magicianDist k γ x i) by simp [magicianDist, hi],
          sum_prefix_succ x hi]
        have hstep := stopLoss_magicianStep_zero_le (k := k) hγ0 (hx0 ⟨i, hi⟩)
          (magicianDist k γ x i)
        linarith
      · rw [show magicianDist k γ x (i + 1) = magicianDist k γ x i by simp [magicianDist, hi],
          sum_prefix_of_ge x hi]
        exact ih

/-- Unconditional monotone inequality for `stopLoss (magicianStep k γ x p) (s + 1)`. -/
private theorem stopLoss_magicianStep_succ_le {k : ℕ} {γ x : ℝ} (hx0 : 0 ≤ x)
    {p : Fin (k + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) (s : ℕ) :
    stopLoss (magicianStep k γ x p) (s + 1) ≤
      max (stopLoss p (s + 1))
        ((1 - x) * stopLoss p (s + 1) + x * (stopLoss p s - (1 - γ))) := by
  have h := stopLoss_magicianStep γ x p (s + 1)
  have hsub := stopLoss_sub_succ p hsum s
  split_ifs at h with hsk
  · have hcdf_le : magicianCdf p (s + 1) ≤ magicianCdf p k := magicianCdf_mono hp hsk.le
    rcases le_total γ (magicianCdf p (s + 1)) with hγle | hltγ
    · have h0 : min (magicianCdf p k) γ - min (magicianCdf p (s + 1)) γ = 0 := by
        rw [min_eq_right (hγle.trans hcdf_le), min_eq_right hγle, sub_self]
      rw [h0, mul_zero] at h
      have heq : stopLoss (magicianStep k γ x p) (s + 1) = stopLoss p (s + 1) := by linarith
      rw [heq]; exact le_max_left _ _
    · have hle : min (magicianCdf p k) γ - min (magicianCdf p (s + 1)) γ ≤
          γ - magicianCdf p (s + 1) := by
        rw [min_eq_left hltγ]
        linarith [min_le_right (magicianCdf p k) γ]
      have hmul : x * (min (magicianCdf p k) γ - min (magicianCdf p (s + 1)) γ) ≤
          x * (γ - magicianCdf p (s + 1)) := mul_le_mul_of_nonneg_left hle hx0
      have hrewrite : stopLoss p (s + 1) + x * (γ - magicianCdf p (s + 1)) =
          (1 - x) * stopLoss p (s + 1) + x * (stopLoss p s - (1 - γ)) := by
        nlinarith
      exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

/-- Inductive super-solution bound for `stopLoss (magicianDist k γ x i) s` via `qSpline`. -/
private theorem stopLoss_magicianDist_le_qSpline {n k : ℕ} {γ a R : ℝ}
    (hγ0 : 0 ≤ γ) (ha_ge : γ ≤ a) (ha_le : a ≤ 1) (hR : 1 / 2 ≤ R)
    (hdiff : (1 - a) + a ^ 2 / (4 * R) ≤ 1 - γ)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    ∀ (i : ℕ) (s : ℕ),
      stopLoss (magicianDist k γ x i) s ≤
        qSpline R (a * (∑ j : Fin n, if j.val < i then x j else 0) - s)
  | 0, s => by
      have hRpos : 0 < R := by linarith
      have h0 : stopLoss (magicianDist k γ x 0) s = 0 := by
        unfold stopLoss magicianDist
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j.val = 0 <;> simp [hj]
      rw [h0]
      exact qSpline_nonneg hRpos _
  | i + 1, s => by
      have hRpos : 0 < R := by linarith
      have ha0 : 0 ≤ a := hγ0.trans ha_ge
      obtain ⟨hnn, hsum⟩ := magicianDist_valid k γ hx0 hx1 i
      by_cases hi : i < n
      · rw [show magicianDist k γ x (i + 1) =
          magicianStep k γ (x ⟨i, hi⟩) (magicianDist k γ x i) by simp [magicianDist, hi],
          sum_prefix_succ x hi]
        set t : ℝ := ∑ j : Fin n, if j.val < i then x j else 0
        set xi : ℝ := x ⟨i, hi⟩
        have hxi0 : 0 ≤ xi := hx0 ⟨i, hi⟩
        have hxi1 : xi ≤ 1 := hx1 ⟨i, hi⟩
        cases s with
        | zero =>
          have h0 := stopLoss_magicianDist_zero_le (k := k) hγ0 hx0 i
          have hstep := stopLoss_magicianStep_zero_le (k := k) hγ0 hxi0 (magicianDist k γ x i)
          have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => by
            split_ifs <;> [exact hx0 j; exact le_rfl]
          have hlin : γ * (t + xi) ≤ a * (t + xi) := mul_le_mul_of_nonneg_right ha_ge (by linarith)
          have hid := id_le_qSpline hRpos (a * (t + xi) - (0 : ℕ))
          simp only [Nat.cast_zero, sub_zero] at hid ⊢
          linarith
        | succ s =>
          have ih1 :=
            stopLoss_magicianDist_le_qSpline (k := k) hγ0 ha_ge ha_le hR hdiff hx0 hx1 i s
          have ih2 :=
            stopLoss_magicianDist_le_qSpline (k := k) hγ0 ha_ge ha_le hR hdiff hx0 hx1 i (s + 1)
          have hrec := stopLoss_magicianStep_succ_le (k := k) (γ := γ) hxi0 hnn hsum s
          set z : ℝ := a * t - ((s + 1 : ℕ) : ℝ)
          have hz1 : a * t - (s : ℝ) = z + 1 := by simp only [z]; push_cast; ring
          have hzn : a * (t + xi) - ((s + 1 : ℕ) : ℝ) = z + a * xi := by
            simp only [z]; push_cast; ring
          rw [hzn]
          rw [hz1] at ih1
          refine hrec.trans (max_le ?_ ?_)
          · exact ih2.trans (qSpline_mono hRpos (by nlinarith))
          · have hmono :
                (1 - xi) * stopLoss (magicianDist k γ x i) (s + 1) +
                  xi * (stopLoss (magicianDist k γ x i) s - (1 - γ)) ≤
                (1 - xi) * qSpline R z + xi * (qSpline R (z + 1) - (1 - γ)) := by
              have h1 : (1 - xi) * stopLoss (magicianDist k γ x i) (s + 1) ≤
                  (1 - xi) * qSpline R z := mul_le_mul_of_nonneg_left ih2 (by linarith)
              have h2 : xi * (stopLoss (magicianDist k γ x i) s - (1 - γ)) ≤
                  xi * (qSpline R (z + 1) - (1 - γ)) :=
                mul_le_mul_of_nonneg_left (by linarith) hxi0
              linarith
            have hconv := qSpline_convex_step hRpos z (mul_nonneg ha0 hxi0)
            have hdiff_z := qSpline_diff_le hR ha_le z
            have hmul : xi * (qSpline R (z + 1) - qSpline R z - (1 - γ)) ≤
                xi * (a * qSplineDeriv R z) :=
              mul_le_mul_of_nonneg_left (by linarith) hxi0
            linarith
      · rw [show magicianDist k γ x (i + 1) = magicianDist k γ x i by simp [magicianDist, hi],
          sum_prefix_of_ge x hi]
        exact stopLoss_magicianDist_le_qSpline (k := k) hγ0 ha_ge ha_le hR hdiff hx0 hx1 i s

/-- **Alaei's `γ`-conservative magician feasibility bound**: for every capacity `k ≥ 1` and break
probabilities `x : Fin n → ℝ` in `[0, 1]` with `∑ i, x i ≤ k`, at every step `i` the probability
that all `k` wands are broken is at most `1 - magicianGamma k = 1 / √(k + 3)`. -/
theorem magicianDist_last_le {n k : ℕ} (hk : 1 ≤ k) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hsum : ∑ i, x i ≤ k) (i : ℕ) :
    magicianDist k (magicianGamma k) x i ⟨k, Nat.lt_succ_self k⟩ ≤ 1 - magicianGamma k := by
  have hγ0 : 0 ≤ magicianGamma k := (magicianGamma_pos k).le
  have hsub_sum : ∑ j : Fin n, (if j.val < i then x j else 0) ≤ k := by
    calc ∑ j : Fin n, (if j.val < i then x j else 0)
        ≤ ∑ j : Fin n, x j :=
          Finset.sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; exact hx0 j]
      _ ≤ k := hsum
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [← stopLoss_last (le_refl 1) (magicianDist 1 (magicianGamma 1) x i)]
    have h0 := stopLoss_magicianDist_zero_le (k := 1) hγ0 hx0 i
    have hmul : magicianGamma 1 * ∑ j : Fin n, (if j.val < i then x j else 0) ≤
        magicianGamma 1 * 1 := mul_le_mul_of_nonneg_left (by simpa using hsub_sum) hγ0
    rw [magicianGamma_one] at h0 hmul ⊢
    exact h0.trans (by linarith)
  · obtain ⟨a, R, ha_ge, ha_le, hR, hdiff, hend⟩ := exists_qSpline_params hk2
    have ha0 : 0 ≤ a := hγ0.trans ha_ge
    have hRpos : 0 < R := by linarith
    rw [← stopLoss_last hk (magicianDist k (magicianGamma k) x i)]
    refine (stopLoss_magicianDist_le_qSpline hγ0 ha_ge ha_le hR hdiff hx0 hx1 i (k - 1)).trans ?_
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hcast]
    exact (qSpline_mono hRpos (by nlinarith)).trans hend

/-- **Alaei's `γ`-conservative magician marginal guarantee**: at every step `i`, the marginal
probability that the magician opens box `i` equals `magicianGamma k = 1 - 1 / √(k + 3)`. -/
theorem magician_openProb_eq {n k : ℕ} (hk : 1 ≤ k) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hsum : ∑ i, x i ≤ k) (i : ℕ) :
    ∑ s : Fin (k + 1),
      magicianDist k (magicianGamma k) x i s *
        magicianOpenProb k (magicianGamma k) (magicianDist k (magicianGamma k) x i) s =
      magicianGamma k := by
  set p := magicianDist k (magicianGamma k) x i
  set γ := magicianGamma k
  obtain ⟨_, hsum1⟩ := magicianDist_valid k γ hx0 hx1 i
  have hlast : p ⟨k, Nat.lt_succ_self k⟩ ≤ 1 - γ := magicianDist_last_le hk hx0 hx1 hsum i
  have hcdf_k : γ ≤ magicianCdf p k := by
    have htop := magicianCdf_succ p (s := k) (Nat.lt_succ_self k)
    rw [magicianCdf_top, hsum1] at htop
    linarith
  rw [Fin.sum_univ_castSucc, magicianOpenProb_last, mul_zero, add_zero]
  have hterms : ∑ s : Fin k, p s.castSucc * magicianOpenProb k γ p s.castSucc =
      ∑ s : Fin k, (min (magicianCdf p (s.val + 1)) γ - min (magicianCdf p s.val) γ) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    exact mul_magicianOpenProb γ p s.isLt
  rw [hterms, Fin.sum_univ_eq_sum_range (fun s => min (magicianCdf p (s + 1)) γ -
      min (magicianCdf p s) γ) k, Finset.sum_range_sub (fun s => min (magicianCdf p s) γ) k,
    magicianCdf_zero, min_eq_left (magicianGamma_pos k).le, min_eq_right hcdf_k, sub_zero]

/-! ### Deterministic online `k`-selection policies -/

/-- A deterministic online `k`-selection policy: at arrival `i : Fin n`, given the subset `A` of
earlier items already accepted and the current item's value `x : ℝ≥0`, decides whether to accept
item `i`. -/
abbrev DetKPolicy (n : ℕ) : Type := (i : Fin n) → Finset (Fin n) → ℝ≥0 → Bool

/-- Run a deterministic online `k`-selection policy over the first `m ≤ n` items, never exceeding
capacity `k`. -/
private def detKRunAux {n : ℕ} (k : ℕ) (policy : DetKPolicy n) (w : Fin n → ℝ≥0) :
    (m : ℕ) → m ≤ n → Finset (Fin n)
  | 0, _ => ∅
  | m + 1, hm =>
      let A := detKRunAux k policy w m (Nat.le_of_succ_le hm)
      let i : Fin n := ⟨m, hm⟩
      if A.card < k ∧ policy i A (w i) = true then insert i A else A

/-- The subset of `Fin n` accepted by running the deterministic online `k`-selection policy
`policy` on weights `w : Fin n → ℝ≥0`, enforcing the capacity bound `k`. -/
@[expose] def detKRun {n : ℕ} (k : ℕ) (policy : DetKPolicy n) (w : Fin n → ℝ≥0) : Finset (Fin n) :=
  (List.finRange n).foldl
    (fun A i => if A.card < k ∧ policy i A (w i) = true then insert i A else A) ∅

private theorem foldl_take_finRange_eq_detKRunAux {n : ℕ} (k : ℕ) (policy : DetKPolicy n)
    (w : Fin n → ℝ≥0) :
    ∀ (m : ℕ) (hm : m ≤ n),
      ((List.finRange n).take m).foldl
          (fun A i => if A.card < k ∧ policy i A (w i) = true then insert i A else A) ∅ =
        detKRunAux k policy w m hm
  | 0, _ => by simp [detKRunAux]
  | m + 1, hm => by
      have htake : (List.finRange n).take (m + 1) =
          (List.finRange n).take m ++ [⟨m, hm⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_take_finRange_eq_detKRunAux k policy w m (Nat.le_of_succ_le hm)]
      rfl

private theorem detKRun_eq_detKRunAux {n : ℕ} (k : ℕ) (policy : DetKPolicy n) (w : Fin n → ℝ≥0) :
    detKRun k policy w = detKRunAux k policy w n le_rfl := by
  rw [detKRun, ← List.take_of_length_le (l := List.finRange n) (i := n) (by simp)]
  exact foldl_take_finRange_eq_detKRunAux k policy w n le_rfl

private theorem detKRunAux_card_le {n : ℕ} (k : ℕ) (policy : DetKPolicy n) (w : Fin n → ℝ≥0) :
    ∀ (m : ℕ) (hm : m ≤ n), (detKRunAux k policy w m hm).card ≤ k
  | 0, _ => by simp [detKRunAux]
  | m + 1, hm => by
      have ih := detKRunAux_card_le k policy w m (Nat.le_of_succ_le hm)
      simp only [detKRunAux]
      split_ifs with h
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · exact ih

private theorem detKRunAux_subset_lt {n : ℕ} (k : ℕ) (policy : DetKPolicy n) (w : Fin n → ℝ≥0) :
    ∀ (m : ℕ) (hm : m ≤ n) (j : Fin n), j ∈ detKRunAux k policy w m hm → j.val < m
  | 0, _, _, hj => by simp [detKRunAux] at hj
  | m + 1, hm, j, hj => by
      simp only [detKRunAux] at hj
      split_ifs at hj with h
      · rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Nat.lt_succ_self m
        · exact Nat.lt_succ_of_lt (detKRunAux_subset_lt k policy w m (Nat.le_of_succ_le hm) j hj')
      · exact Nat.lt_succ_of_lt (detKRunAux_subset_lt k policy w m (Nat.le_of_succ_le hm) j hj)

/-- Every deterministic online `k`-selection policy outputs a subset of size at most `k`. -/
theorem detKRun_card_le {n : ℕ} (k : ℕ) (policy : DetKPolicy n) (w : Fin n → ℝ≥0) :
    (detKRun k policy w).card ≤ k := by
  rw [detKRun_eq_detKRunAux]
  exact detKRunAux_card_le k policy w n le_rfl

/-- Expected total weight collected by a deterministic online `k`-selection policy `policy` under
independent nonnegative weight laws `μ : Fin n → PMF ℝ≥0`. -/
@[expose] noncomputable def expectedDetKWeight {n : ℕ} (k : ℕ) (policy : DetKPolicy n)
    (μ : Fin n → PMF ℝ≥0) : ℝ≥0∞ :=
  ∑' w, piFin μ w * ∑ i ∈ detKRun k policy w, (w i : ℝ≥0∞)

/-! ### Ex-ante relaxation and online magician reduction -/

/-- A canonical offline optimal `k`-subset attaining `optWeight (uniformMatroid (Fin n) k) w`. -/
private noncomputable def optSubset {n : ℕ} (k : ℕ) (w : Fin n → ℝ≥0) : Finset (Fin n) :=
  open scoped Classical in
  let S := Finset.univ.filter fun I : Finset (Fin n) => I.card ≤ k
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  (Finset.exists_mem_eq_sup S hne fun I => ∑ i ∈ I, w i).choose

private theorem optSubset_spec {n : ℕ} (k : ℕ) (w : Fin n → ℝ≥0) :
    (optSubset k w).card ≤ k ∧
      ∑ i ∈ optSubset k w, w i = optWeight (uniformMatroid (Fin n) k) w := by
  classical
  unfold optSubset
  let S := Finset.univ.filter fun I : Finset (Fin n) => I.card ≤ k
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  have hspec := (Finset.exists_mem_eq_sup S hne fun I => ∑ i ∈ I, w i).choose_spec
  refine ⟨(Finset.mem_filter.mp hspec.1).2, ?_⟩
  rw [← hspec.2]
  simp only [optWeight, uniformMatroid_indep_finset_iff, S]

/-- Ex-ante threshold optimality: for any event `E : (Fin n → ℝ≥0) → Prop` whose probability equals
the acceptance probability of `(τ, coin)` on coordinate `i`, the expected accepted value under
`(τ, coin)` is at least `E[w i · 1_{E w}]`, with no integrability hypothesis. -/
private theorem exAnte_threshold_ge {n : ℕ} (μ : Fin n → PMF ℝ≥0) (i : Fin n)
    (E : (Fin n → ℝ≥0) → Prop) [DecidablePred E] (τ : ℝ≥0) (coin : PMF Bool)
    (heq : (withCoin coin (μ i)).toOuterMeasure {o | tieAccept τ o = true} =
      (piFin μ).toOuterMeasure {w | E w}) :
    ∑' w, piFin μ w * (if E w then (w i : ℝ≥0∞) else 0) ≤
      ∑' o, withCoin coin (μ i) o * (if tieAccept τ o then (o.1 : ℝ≥0∞) else 0) := by
  set pE : ℝ≥0∞ := (piFin μ).toOuterMeasure {w | E w}
  have hpE_ne_top : pE ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _)
  have hτ_ne_top : (τ : ℝ≥0∞) * pE ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hpE_ne_top
  have hsum_E : ∑' w, piFin μ w * (if E w then (1 : ℝ≥0∞) else 0) = pE := by
    dsimp only [pE]
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun w => ?_
    by_cases h : E w <;> simp [Set.indicator, h]
  have hsum_A : ∑' o, withCoin coin (μ i) o * (if tieAccept τ o then (1 : ℝ≥0∞) else 0) = pE := by
    rw [← heq, PMF.toOuterMeasure_apply]
    refine tsum_congr fun o => ?_
    cases h : tieAccept τ o <;> simp [Set.indicator, h]
  have hpt (w : Fin n → ℝ≥0) (b : Bool) :
      (if E w then (w i : ℝ≥0∞) else 0) + (if tieAccept τ (w i, b) then (τ : ℝ≥0∞) else 0) ≤
        (if tieAccept τ (w i, b) then (w i : ℝ≥0∞) else 0) + (if E w then (τ : ℝ≥0∞) else 0) := by
    by_cases hE : E w <;> cases hA : tieAccept τ (w i, b)
    · have hle : w i ≤ τ := by
        simp only [tieAccept, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hA
        exact hA.1
      simp only [hE, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
      exact_mod_cast hle
    · simp only [hE, ↓reduceIte, le_refl]
    · simp only [hE, Bool.false_eq_true, ↓reduceIte, le_refl]
    · have hge : τ ≤ w i := by
        simp only [tieAccept, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hA
        rcases hA with h | ⟨h, -⟩
        · exact h.le
        · exact h.ge
      simp only [hE, ↓reduceIte, zero_add, add_zero]
      exact_mod_cast hge
  have hjoint :
      (∑' w, piFin μ w * (if E w then (w i : ℝ≥0∞) else 0)) + (τ : ℝ≥0∞) * pE ≤
        (∑' o, withCoin coin (μ i) o * (if tieAccept τ o then (o.1 : ℝ≥0∞) else 0)) +
          (τ : ℝ≥0∞) * pE := by
    have hL :
        ∑' w, piFin μ w * ∑' b : Bool, coin b *
          ((if E w then (w i : ℝ≥0∞) else 0) + (if tieAccept τ (w i, b) then (τ : ℝ≥0∞) else 0)) =
        (∑' w, piFin μ w * (if E w then (w i : ℝ≥0∞) else 0)) + (τ : ℝ≥0∞) * pE := by
      have hinner (w : Fin n → ℝ≥0) :
          ∑' b : Bool, coin b *
            ((if E w then (w i : ℝ≥0∞) else 0) +
              (if tieAccept τ (w i, b) then (τ : ℝ≥0∞) else 0)) =
          (if E w then (w i : ℝ≥0∞) else 0) +
            ∑' b : Bool, coin b * (if tieAccept τ (w i, b) then (τ : ℝ≥0∞) else 0) := by
        simp_rw [mul_add, tsum_add, tsum_mul_const]
      simp_rw [hinner, mul_add, tsum_add]
      congr 1
      have hmarg :
          ∑' w, piFin μ w * ∑' b : Bool, coin b * (if tieAccept τ (w i, b) then (τ : ℝ≥0∞) else 0) =
            ∑' x, μ i x * ∑' b : Bool, coin b * (if tieAccept τ (x, b) then (τ : ℝ≥0∞) else 0) := by
        rw [← piFin_map_eval μ i, tsum_map_mul]
      rw [hmarg, ← hsum_A, ← ENNReal.tsum_mul_left]
      have hw : ∑' o, withCoin coin (μ i) o * ((τ : ℝ≥0∞) * (if tieAccept τ o then 1 else 0)) =
          ∑' x, μ i x * ∑' b : Bool, coin b * (if tieAccept τ (x, b) then (τ : ℝ≥0∞) else 0) := by
        rw [tsum_withCoin_mul]
        refine tsum_congr fun x => ?_
        congr 1
        rw [tsum_bool, add_comm]
        simp [mul_ite]
      rw [← hw]
      exact tsum_congr fun o => by ring
    have hR :
        ∑' w, piFin μ w * ∑' b : Bool, coin b *
          ((if tieAccept τ (w i, b) then (w i : ℝ≥0∞) else 0) +
            (if E w then (τ : ℝ≥0∞) else 0)) =
        (∑' o, withCoin coin (μ i) o * (if tieAccept τ o then (o.1 : ℝ≥0∞) else 0)) +
          (τ : ℝ≥0∞) * pE := by
      have hinner (w : Fin n → ℝ≥0) :
          ∑' b : Bool, coin b *
            ((if tieAccept τ (w i, b) then (w i : ℝ≥0∞) else 0) +
              (if E w then (τ : ℝ≥0∞) else 0)) =
          (∑' b : Bool, coin b * (if tieAccept τ (w i, b) then (w i : ℝ≥0∞) else 0)) +
            (if E w then (τ : ℝ≥0∞) else 0) := by
        simp_rw [mul_add, tsum_add, tsum_mul_const]
      simp_rw [hinner, mul_add, tsum_add]
      congr 1
      · have hmarg :
            ∑' w, piFin μ w *
              ∑' b : Bool, coin b * (if tieAccept τ (w i, b) then (w i : ℝ≥0∞) else 0) =
            ∑' x, μ i x *
              ∑' b : Bool, coin b * (if tieAccept τ (x, b) then (x : ℝ≥0∞) else 0) := by
          rw [← piFin_map_eval μ i, tsum_map_mul]
        rw [hmarg, tsum_withCoin_mul]
        refine tsum_congr fun x => ?_
        congr 1
        rw [tsum_bool, add_comm]
      · rw [← hsum_E, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        by_cases h : E w <;> simp [h, mul_comm]
    rw [← hL, ← hR]
    refine tsum_le_tsum fun w => mul_le_mul_right (tsum_le_tsum fun b =>
      mul_le_mul_right (hpt w b) _) _
  exact ENNReal.le_of_add_le_add_right hτ_ne_top hjoint

/-- Per-item acceptance configuration for the magician online algorithm. -/
private structure ItemConfig (n k : ℕ) where
  acc : Fin n → ℝ≥0 → Bool → Bool
  tieCoin : Fin n → PMF Bool
  magCoin : Fin n → Fin (k + 1) → PMF Bool

/-- Deterministic online policy induced by fixing a tie-breaking coin table `b` and a magician
coin table `c`. -/
private def magicianPolicy {n k : ℕ} (cfg : ItemConfig n k) (b : Fin n → Bool)
    (c : Fin n → Fin (k + 1) → Bool) : DetKPolicy n :=
  fun i A v => if h : A.card < k then c i ⟨A.card, by omega⟩ && cfg.acc i v (b i) else false

/-- Joint finite `PMF` over the coin tables `(b, c)`. -/
private noncomputable def coinTablePMF {n k : ℕ} (cfg : ItemConfig n k) :
    PMF ((Fin n → Bool) × (Fin n → Fin (k + 1) → Bool)) :=
  (piFin cfg.tieCoin).bind fun b =>
    (Cslib.Probability.PMF.pi fun i : Fin n =>
      Cslib.Probability.PMF.pi fun s : Fin (k + 1) => cfg.magCoin i s).map fun c => (b, c)

private theorem coinTablePMF_apply {n k : ℕ} (cfg : ItemConfig n k)
    (b : Fin n → Bool) (c : Fin n → Fin (k + 1) → Bool) :
    coinTablePMF cfg (b, c) =
      (∏ i : Fin n, cfg.tieCoin i (b i)) *
        ∏ i : Fin n, ∏ s : Fin (k + 1), cfg.magCoin i s (c i s) := by
  rw [coinTablePMF, PMF.bind_apply, tsum_eq_single b]
  · rw [piFin_apply]
    congr 1
    rw [PMF.map_apply, tsum_eq_single c]
    · simp [Cslib.Probability.PMF.pi_apply]
    · intro c' hc'
      simp [Ne.symm hc']
  · intro b' hb'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ => by simp [Ne.symm hb'], mul_zero]

/-- Prefix independence lemma: `detKRunAux` on the first `m` items depends only on coordinates
`j < m` of `(w, b, c)`. -/
private theorem detKRunAux_magicianPolicy_congr {n k : ℕ} (cfg : ItemConfig n k)
    (w₁ w₂ : Fin n → ℝ≥0) (b₁ b₂ : Fin n → Bool) (c₁ c₂ : Fin n → Fin (k + 1) → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (∀ j : Fin n, j.val < m → w₁ j = w₂ j ∧ b₁ j = b₂ j ∧ c₁ j = c₂ j) →
      detKRunAux k (magicianPolicy cfg b₁ c₁) w₁ m hm =
        detKRunAux k (magicianPolicy cfg b₂ c₂) w₂ m hm
  | 0, _, _ => rfl
  | m + 1, hm, hEq => by
      have hpre := detKRunAux_magicianPolicy_congr cfg w₁ w₂ b₁ b₂ c₁ c₂ m (Nat.le_of_succ_le hm)
        fun j hj => hEq j (Nat.lt_succ_of_lt hj)
      have hcur := hEq ⟨m, hm⟩ (Nat.lt_succ_self m)
      have hpol : magicianPolicy cfg b₁ c₁ ⟨m, hm⟩
            (detKRunAux k (magicianPolicy cfg b₂ c₂) w₂ m (Nat.le_of_succ_le hm)) (w₁ ⟨m, hm⟩) =
          magicianPolicy cfg b₂ c₂ ⟨m, hm⟩
            (detKRunAux k (magicianPolicy cfg b₂ c₂) w₂ m (Nat.le_of_succ_le hm)) (w₂ ⟨m, hm⟩) := by
        simp only [magicianPolicy, hcur.1, hcur.2.1, hcur.2.2]
      dsimp only [detKRunAux]
      rw [hpre, hpol]

/-- Decoupling step `i₀` from all other coordinates under the product law over `(w, b, c)`. -/
private theorem tsum_decouple_step {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (i₀ : Fin n) (F : (Fin n → ℝ≥0) → (Fin n → Bool) → (Fin n → Fin (k + 1) → Bool) → ℝ≥0∞)
    (G : ℝ≥0 → Bool → (Fin (k + 1) → Bool) → ℝ≥0∞)
    (hF : ∀ w₁ w₂ b₁ b₂ c₁ c₂,
      (∀ j, j ≠ i₀ → w₁ j = w₂ j ∧ b₁ j = b₂ j ∧ c₁ j = c₂ j) →
      F w₁ b₁ c₁ = F w₂ b₂ c₂) :
    (∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
        (F w bc.1 bc.2 * G (w i₀) (bc.1 i₀) (bc.2 i₀))) =
      (∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc * F w bc.1 bc.2) *
      (∑' x, μ i₀ x * ∑' b : Bool, cfg.tieCoin i₀ b *
        ∑' ci : Fin (k + 1) → Bool,
          Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci * G x b ci) := by
  classical
  let eW : (ℝ≥0 × ({j : Fin n // j ≠ i₀} → ℝ≥0)) ≃ (Fin n → ℝ≥0) :=
    { toFun := fun ⟨x, r⟩ j => if h : j = i₀ then x else r ⟨j, h⟩
      invFun := fun w => (w i₀, fun j => w j.val)
      left_inv := fun ⟨x, r⟩ => by
        ext
        · simp
        · rename_i j; simp [j.property]
      right_inv := fun w => by funext j; by_cases h : j = i₀ <;> simp [h] }
  let eB : (Bool × ({j : Fin n // j ≠ i₀} → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun ⟨b, r⟩ j => if h : j = i₀ then b else r ⟨j, h⟩
      invFun := fun f => (f i₀, fun j => f j.val)
      left_inv := fun ⟨b, r⟩ => by
        ext
        · simp
        · rename_i j; simp [j.property]
      right_inv := fun f => by funext j; by_cases h : j = i₀ <;> simp [h] }
  let eC : ((Fin (k + 1) → Bool) × ({j : Fin n // j ≠ i₀} → Fin (k + 1) → Bool)) ≃
      (Fin n → Fin (k + 1) → Bool) :=
    { toFun := fun ⟨ci, r⟩ j => if h : j = i₀ then ci else r ⟨j, h⟩
      invFun := fun f => (f i₀, fun j => f j.val)
      left_inv := fun ⟨ci, r⟩ => by
        ext
        · simp
        · rename_i j s; simp [j.property]
      right_inv := fun f => by funext j; by_cases h : j = i₀ <;> simp [h] }
  have hsplit_prod {α : Type} (g : Fin n → α → ℝ≥0∞) (a : α) (r : {j : Fin n // j ≠ i₀} → α) :
      (∏ j : Fin n, g j (if h : j = i₀ then a else r ⟨j, h⟩)) =
        g i₀ a * ∏ j : {j : Fin n // j ≠ i₀}, g j.val (r j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceDIte]
    congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩)
      fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  have hpiW (x : ℝ≥0) (r : {j : Fin n // j ≠ i₀} → ℝ≥0) :
      piFin μ (eW (x, r)) = μ i₀ x * ∏ j : {j : Fin n // j ≠ i₀}, μ j.val (r j) := by
    rw [piFin_apply]
    exact hsplit_prod (fun j v => μ j v) x r
  have hpiBC (b : Bool) (rB : {j : Fin n // j ≠ i₀} → Bool)
      (ci : Fin (k + 1) → Bool) (rC : {j : Fin n // j ≠ i₀} → Fin (k + 1) → Bool) :
      coinTablePMF cfg (eB (b, rB), eC (ci, rC)) =
        (cfg.tieCoin i₀ b * Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci) *
        ((∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j)) *
          ∏ j : {j : Fin n // j ≠ i₀}, Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j)) := by
    rw [coinTablePMF_apply]
    have h1 : ∏ j : Fin n, cfg.tieCoin j (eB (b, rB) j) =
        cfg.tieCoin i₀ b * ∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j) :=
      hsplit_prod (fun j v => cfg.tieCoin j v) b rB
    have h2 : ∏ j : Fin n, ∏ s : Fin (k + 1), cfg.magCoin j s (eC (ci, rC) j s) =
        Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
          ∏ j : {j : Fin n // j ≠ i₀}, Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j) := by
      simp only [← Cslib.Probability.PMF.pi_apply]
      exact hsplit_prod (fun j v => Cslib.Probability.PMF.pi (cfg.magCoin j) v) ci rC
    rw [h1, h2]; ring
  let F' : ({j : Fin n // j ≠ i₀} → ℝ≥0) → ({j : Fin n // j ≠ i₀} → Bool) →
      ({j : Fin n // j ≠ i₀} → Fin (k + 1) → Bool) → ℝ≥0∞ :=
    fun rW rB rC => F (eW (0, rW)) (eB (false, rB)) (eC (fun _ => false, rC))
  have hF_eq (x : ℝ≥0) (rW : {j : Fin n // j ≠ i₀} → ℝ≥0)
      (b : Bool) (rB : {j : Fin n // j ≠ i₀} → Bool)
      (ci : Fin (k + 1) → Bool) (rC : {j : Fin n // j ≠ i₀} → Fin (k + 1) → Bool) :
      F (eW (x, rW)) (eB (b, rB)) (eC (ci, rC)) = F' rW rB rC :=
    hF _ _ _ _ _ _ fun j hj => by simp [eW, eB, eC, hj]
  have hfactor : ∀ (H : ℝ≥0 → Bool → (Fin (k + 1) → Bool) → ℝ≥0∞),
      (∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
        (F w bc.1 bc.2 * H (w i₀) (bc.1 i₀) (bc.2 i₀))) =
      (∑' rW, (∏ j : {j : Fin n // j ≠ i₀}, μ j.val (rW j)) *
        ∑' rB, (∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j)) *
        ∑' rC, (∏ j : {j : Fin n // j ≠ i₀}, Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j)) *
          F' rW rB rC) *
      (∑' x, μ i₀ x * ∑' b : Bool, cfg.tieCoin i₀ b *
        ∑' ci : Fin (k + 1) → Bool,
          Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci * H x b ci) := by
    intro H
    rw [← eW.tsum_eq, tsum_prod']
    have hstep1 (x : ℝ≥0) (rW : {j : Fin n // j ≠ i₀} → ℝ≥0) :
        piFin μ (eW (x, rW)) *
          (∑' bc, coinTablePMF cfg bc *
            (F (eW (x, rW)) bc.1 bc.2 * H (eW (x, rW) i₀) (bc.1 i₀) (bc.2 i₀))) =
        ((∏ j : {j : Fin n // j ≠ i₀}, μ j.val (rW j)) *
          ∑' rB, (∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j)) *
          ∑' rC, (∏ j : {j : Fin n // j ≠ i₀},
            Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j)) *
            F' rW rB rC) *
        (μ i₀ x * ∑' b : Bool, cfg.tieCoin i₀ b *
          ∑' ci : Fin (k + 1) → Bool,
            Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci * H x b ci) := by
      rw [hpiW, show eW (x, rW) i₀ = x by simp [eW]]
      rw [tsum_prod', ← eB.tsum_eq, tsum_prod']
      have hinnerB (b : Bool) (rB : {j : Fin n // j ≠ i₀} → Bool) :
          ∑' c, coinTablePMF cfg (eB (b, rB), c) *
            (F (eW (x, rW)) (eB (b, rB)) c * H x (eB (b, rB) i₀) (c i₀)) =
          (cfg.tieCoin i₀ b * ∑' ci, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci * H x b ci) *
          ((∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j)) *
            ∑' rC, (∏ j : {j : Fin n // j ≠ i₀},
              Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j)) * F' rW rB rC) := by
        rw [← eC.tsum_eq, tsum_prod', show eB (b, rB) i₀ = b by simp [eB]]
        simp_rw [hpiBC, hF_eq, show ∀ ci rC, eC (ci, rC) i₀ = ci by intro _ _; simp [eC]]
        calc ∑' ci, ∑' rC,
              (cfg.tieCoin i₀ b * Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci) *
                ((∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j)) *
                  ∏ j : {j : Fin n // j ≠ i₀},
                    Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j)) *
                (F' rW rB rC * H x b ci)
            = ∑' ci, (cfg.tieCoin i₀ b *
                  (Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci * H x b ci)) *
                ((∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j)) *
                  ∑' rC, (∏ j : {j : Fin n // j ≠ i₀},
                    Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j)) * F' rW rB rC) := by
                refine tsum_congr fun ci => ?_
                rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
                exact tsum_congr fun rC => by ring
          _ = (∑' ci, cfg.tieCoin i₀ b *
                  (Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci * H x b ci)) *
                ((∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j)) *
                  ∑' rC, (∏ j : {j : Fin n // j ≠ i₀},
                    Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j)) * F' rW rB rC) :=
                ENNReal.tsum_mul_right
          _ = _ := by rw [ENNReal.tsum_mul_left]
      simp_rw [hinnerB]
      have hBsplit :
          ∑' b, ∑' rB,
            (cfg.tieCoin i₀ b * ∑' ci, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci * H x b ci) *
            ((∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j)) *
              ∑' rC, (∏ j : {j : Fin n // j ≠ i₀},
                Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j)) * F' rW rB rC) =
          (∑' b, cfg.tieCoin i₀ b * ∑' ci,
              Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci * H x b ci) *
          (∑' rB, (∏ j : {j : Fin n // j ≠ i₀}, cfg.tieCoin j.val (rB j)) *
              ∑' rC, (∏ j : {j : Fin n // j ≠ i₀},
                Cslib.Probability.PMF.pi (cfg.magCoin j.val) (rC j)) * F' rW rB rC) := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun b => ENNReal.tsum_mul_left
      rw [hBsplit]
      ring
    simp_rw [hstep1]
    rw [tsum_comm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun rW => ENNReal.tsum_mul_left
  rw [hfactor G]
  have h1 := hfactor (fun _ _ _ => 1)
  have hone :
      (∑' x, μ i₀ x * ∑' b : Bool, cfg.tieCoin i₀ b *
        ∑' ci : Fin (k + 1) → Bool, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci * 1) = 1 := by
    simp only [mul_one, PMF.tsum_coe]
  rw [hone, mul_one] at h1
  simp only [mul_one] at h1
  rw [h1]

/-- **Alaei's multiple-choice `k`-prophet inequality** ([Alaei2014]): for every capacity `k ≥ 1`,
every `n : ℕ`, and all independent nonnegative distributions `μ : Fin n → PMF ℝ≥0` (with no
integrability hypothesis), there exists a deterministic online `k`-selection policy `policy`
(selecting at most `k` items on every realization) achieving expected total weight at least
`(1 - 1 / √(k + 3)) · expectedOpt (uniformMatroid (Fin n) k) μ`. -/
theorem exists_multiProphet_bound {n k : ℕ} (hk : 1 ≤ k) (μ : Fin n → PMF ℝ≥0) :
    ∃ policy : DetKPolicy n,
      ENNReal.ofReal (magicianGamma k) * expectedOpt (uniformMatroid (Fin n) k) μ ≤
        expectedDetKWeight k policy μ := by
  classical
  let xE : Fin n → ℝ≥0∞ := fun i => (piFin μ).toOuterMeasure {w | i ∈ optSubset k w}
  let x : Fin n → ℝ := fun i => (xE i).toReal
  have hxE_le1 (i : Fin n) : xE i ≤ 1 := toOuterMeasure_le_one _ _
  have hxE_ne_top (i : Fin n) : xE i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hxE_le1 i)
  have hx0 (i : Fin n) : 0 ≤ x i := ENNReal.toReal_nonneg
  have hx1 (i : Fin n) : x i ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (hxE_le1 i)
  have hx_sum : ∑ i : Fin n, x i ≤ k := by
    have hsumE : ∑ i : Fin n, xE i ≤ k := by
      have hrew : ∑ i : Fin n, xE i =
          ∑' w, piFin μ w * ((optSubset k w).card : ℝ≥0∞) := by
        have h1 (i : Fin n) : xE i = ∑' w, piFin μ w * (if i ∈ optSubset k w then 1 else 0) := by
          dsimp only [xE]
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun w => ?_
          by_cases h : i ∈ optSubset k w <;> simp [Set.indicator, h]
        simp_rw [h1]
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine tsum_congr fun w => ?_
        rw [← Finset.mul_sum]
        congr 1
        simp
      rw [hrew]
      exact tsum_mul_le_of_forall_le _ fun w => by exact_mod_cast (optSubset_spec k w).1
    rw [← ENNReal.toReal_sum fun i _ => hxE_ne_top i]
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top k) hsumE
    simpa using this
  -- Build per-item threshold acceptance rules matching x_i.
  have hitem (i : Fin n) : ∃ (acc : ℝ≥0 → Bool → Bool) (coin : PMF Bool),
      (∑' v, μ i v * ∑' b : Bool, coin b * (if acc v b then (1 : ℝ≥0∞) else 0)) = xE i ∧
      ∑' w, piFin μ w * (if i ∈ optSubset k w then (w i : ℝ≥0∞) else 0) ≤
        ∑' v, μ i v * ∑' b : Bool, coin b * (if acc v b then (v : ℝ≥0∞) else 0) := by
    by_cases h0 : xE i = 0
    · refine ⟨fun _ _ => false, PMF.pure false, by simp [h0], ?_⟩
      have hzero : ∑' w, piFin μ w * (if i ∈ optSubset k w then (w i : ℝ≥0∞) else 0) = 0 := by
        refine tsum_eq_zero_iff.mpr fun w => ?_
        by_cases hm : i ∈ optSubset k w
        · have hw0 : piFin μ w = 0 := by
            have hle : piFin μ w ≤ xE i := by
              rw [show xE i = ∑' w', Set.indicator {w' | i ∈ optSubset k w'} (piFin μ) w' from
                PMF.toOuterMeasure_apply _ _]
              have hle' := le_tsum (f := fun w' =>
                Set.indicator {w' | i ∈ optSubset k w'} (piFin μ) w') w
              simpa [Set.indicator, hm] using hle'
            rw [h0, nonpos_iff_eq_zero] at hle; exact hle
          simp [hw0]
        · simp [hm]
      rw [hzero]
      exact bot_le
    · obtain ⟨τ, coin, hacc⟩ := exists_tieAccept_eq (μ i) (pos_iff_ne_zero.mpr h0) (hxE_le1 i)
      refine ⟨fun v b => tieAccept τ (v, b), coin, ?_, ?_⟩
      · have hp : (withCoin coin (μ i)).toOuterMeasure {o | tieAccept τ o = true} =
            ∑' v, μ i v * ∑' b : Bool, coin b * (if tieAccept τ (v, b) then (1 : ℝ≥0∞) else 0) := by
          rw [PMF.toOuterMeasure_apply]
          have hrew : (∑' o, ({o | tieAccept τ o = true} : Set _).indicator (withCoin coin (μ i)) o)
              = ∑' o, withCoin coin (μ i) o * (if tieAccept τ o then (1 : ℝ≥0∞) else 0) := by
            refine tsum_congr fun o => ?_
            cases h : tieAccept τ o <;> simp [Set.indicator, h]
          rw [hrew, tsum_withCoin_mul]
          refine tsum_congr fun v => ?_
          congr 1; rw [tsum_bool, add_comm]
        rw [← hp, hacc]
      · have hge := exAnte_threshold_ge μ i (fun w => i ∈ optSubset k w) τ coin hacc
        rw [tsum_withCoin_mul] at hge
        refine hge.trans_eq ?_
        refine tsum_congr fun v => ?_
        congr 1; rw [tsum_bool, add_comm]
  choose acc tieCoin hacc_prob hacc_val using hitem
  set γ : ℝ := magicianGamma k
  let p : ℕ → Fin (k + 1) → ℝ := magicianDist k γ x
  have hp_valid (m : ℕ) := magicianDist_valid k γ hx0 hx1 m
  let magCoin : Fin n → Fin (k + 1) → PMF Bool := fun i s =>
    let q := magicianOpenProb k γ (p i.val) s
    have hq := magicianOpenProb_mem_Icc γ (hp_valid i.val).1 s
    Cslib.Probability.PMF.coin ⟨q, hq.1, hq.2⟩
  let cfg : ItemConfig n k := ⟨acc, tieCoin, magCoin⟩
  -- Key induction: after m items, the card of detKRunAux has exact law p m!
  have hcard_dist : ∀ (m : ℕ) (hm : m ≤ n) (s : Fin (k + 1)),
      (∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
        if (detKRunAux k (magicianPolicy cfg bc.1 bc.2) w m hm).card = s.val then 1 else 0) =
        ENNReal.ofReal (p m s) := by
    intro m
    induction m with
    | zero =>
      intro hm s
      change (∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
        if (0 : ℕ) = s.val then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (p 0 s)
      have hconst :
          ∑' bc, coinTablePMF cfg bc * (if (0 : ℕ) = s.val then (1 : ℝ≥0∞) else 0) =
            if (0 : ℕ) = s.val then 1 else 0 := tsum_mul_const _ _
      rw [hconst, tsum_mul_const]
      by_cases hs : s.val = 0
      · simp [p, magicianDist, hs]
      · simp [p, magicianDist, hs, Ne.symm hs]
    | succ m ih =>
      intro hm s
      set i₀ : Fin n := ⟨m, hm⟩
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      have hcard_step (w : Fin n → ℝ≥0) (b : Fin n → Bool) (c : Fin n → Fin (k + 1) → Bool) :
          let A := detKRunAux k (magicianPolicy cfg b c) w m hm'
          (if (detKRunAux k (magicianPolicy cfg b c) w (m + 1) hm).card = s.val then (1 : ℝ≥0∞)
            else 0) =
          (if A.card = s.val then (1 : ℝ≥0∞) else 0) *
            (if s.val < k ∧ c i₀ s = true ∧ cfg.acc i₀ (w i₀) (b i₀) = true then 0 else 1) +
          (if hpos : 0 < s.val then
            (if A.card = s.val - 1 then (1 : ℝ≥0∞) else 0) *
              (if c i₀ ⟨s.val - 1, by omega⟩ = true ∧ cfg.acc i₀ (w i₀) (b i₀) = true
                then 1 else 0)
            else 0) := by
        intro A
        have hi0_notMem : i₀ ∉ A := fun hmem =>
          lt_irrefl m (detKRunAux_subset_lt k _ w m hm' i₀ hmem)
        have hstep : detKRunAux k (magicianPolicy cfg b c) w (m + 1) hm =
            if A.card < k ∧ magicianPolicy cfg b c i₀ A (w i₀) = true then insert i₀ A else A :=
          rfl
        have hpol : (A.card < k ∧ magicianPolicy cfg b c i₀ A (w i₀) = true) ↔
            ∃ hlt : A.card < k, c i₀ ⟨A.card, by omega⟩ = true ∧
              cfg.acc i₀ (w i₀) (b i₀) = true := by
          simp only [magicianPolicy]
          constructor
          · rintro ⟨hlt, h⟩; simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at h; exact ⟨hlt, h⟩
          · rintro ⟨hlt, hc, ha⟩; exact ⟨hlt, by simp [hlt, hc, ha]⟩
        by_cases hinc : A.card < k ∧ magicianPolicy cfg b c i₀ A (w i₀) = true
        · obtain ⟨hlt, hc, ha⟩ := hpol.mp hinc
          have hcard_eq : (detKRunAux k (magicianPolicy cfg b c) w (m + 1) hm).card = A.card + 1 :=
            by simp only [hstep, hinc, and_self, ↓reduceIte,
              Finset.card_insert_of_notMem hi0_notMem]
          rw [hcard_eq]
          by_cases h1 : A.card + 1 = s.val
          · have hpos : 0 < s.val := by omega
            have hsub : A.card = s.val - 1 := by omega
            have hne : A.card ≠ s.val := by omega
            have hfin : (⟨s.val - 1, by omega⟩ : Fin (k + 1)) = ⟨A.card, by omega⟩ :=
              Fin.ext hsub.symm
            simp only [h1, ↓reduceIte]
            simp only [hne, ↓reduceIte, zero_mul, zero_add]
            simp only [hpos, ↓reduceDIte, hsub, ↓reduceIte, one_mul, hfin, hc, ha, and_self]
          · by_cases h2 : A.card = s.val
            · have hsk : s.val < k := by omega
              have hfin : (⟨A.card, by omega⟩ : Fin (k + 1)) = s := Fin.ext h2
              rw [hfin] at hc
              by_cases hpos : 0 < s.val
              · have hne_sub : s.val ≠ s.val - 1 := by omega
                simp only [h1, ↓reduceIte]
                simp only [h2, hsk, hc, ha, and_self, ↓reduceIte, mul_zero, zero_add]
                simp only [hpos, ↓reduceDIte, hne_sub, ↓reduceIte, zero_mul]
              · simp only [h1, ↓reduceIte]
                simp only [h2, hsk, hc, ha, and_self, ↓reduceIte, mul_zero, hpos, ↓reduceDIte,
                  add_zero]
            · by_cases hpos : 0 < s.val
              · have hne_sub : A.card ≠ s.val - 1 := by omega
                simp only [h1, h2, hpos, hne_sub, ↓reduceIte, ↓reduceDIte, zero_mul, add_zero]
              · simp only [h1, h2, hpos, ↓reduceIte, ↓reduceDIte, zero_mul, add_zero]
        · have hcard_eq : (detKRunAux k (magicianPolicy cfg b c) w (m + 1) hm).card = A.card := by
            simp only [hstep, hinc, ↓reduceIte]
          rw [hcard_eq]
          have hnot : ∀ hlt : A.card < k,
              ¬ (c i₀ ⟨A.card, by omega⟩ = true ∧ cfg.acc i₀ (w i₀) (b i₀) = true) :=
            fun hlt h => hinc (hpol.mpr ⟨hlt, h⟩)
          by_cases h2 : A.card = s.val
          · have hfail : ¬ (s.val < k ∧ c i₀ s = true ∧ cfg.acc i₀ (w i₀) (b i₀) = true) := by
              rintro ⟨hsk, hc, ha⟩
              have hlt : A.card < k := by omega
              have hfin : (⟨A.card, by omega⟩ : Fin (k + 1)) = s := Fin.ext h2
              exact hnot hlt ⟨by rwa [hfin], ha⟩
            by_cases hpos : 0 < s.val
            · have hne_sub : s.val ≠ s.val - 1 := by omega
              simp only [h2, hfail, ↓reduceIte, mul_one]
              simp only [hpos, ↓reduceDIte, hne_sub, ↓reduceIte, zero_mul, add_zero]
            · simp only [h2, hfail, hpos, ↓reduceIte, ↓reduceDIte, mul_one, add_zero]
          · by_cases hpos : 0 < s.val
            · by_cases h3 : A.card = s.val - 1
              · have hlt : A.card < k := by have := s.isLt; omega
                have hfin : (⟨s.val - 1, by omega⟩ : Fin (k + 1)) = ⟨A.card, by omega⟩ :=
                  Fin.ext h3.symm
                have hfail : ¬ (c i₀ ⟨s.val - 1, by omega⟩ = true ∧
                    cfg.acc i₀ (w i₀) (b i₀) = true) := by
                  rw [hfin]; exact hnot hlt
                simp only [h2, ↓reduceIte, zero_mul, zero_add]
                simp only [hpos, ↓reduceDIte, h3, hfail, ↓reduceIte, mul_zero]
              · simp only [h2, hpos, h3, ↓reduceIte, ↓reduceDIte, zero_mul, add_zero]
            · simp only [h2, hpos, ↓reduceIte, ↓reduceDIte, zero_mul, add_zero]
      simp_rw [hcard_step, mul_add, tsum_add, mul_add, tsum_add]
      have hcongr_pre (t : ℕ) :
          ∀ w₁ w₂ b₁ b₂ c₁ c₂,
            (∀ j, j ≠ i₀ → w₁ j = w₂ j ∧ b₁ j = b₂ j ∧ c₁ j = c₂ j) →
            (if (detKRunAux k (magicianPolicy cfg b₁ c₁) w₁ m hm').card = t then (1 : ℝ≥0∞) else 0)
              =
            (if (detKRunAux k (magicianPolicy cfg b₂ c₂) w₂ m hm').card = t then (1 : ℝ≥0∞) else 0)
        := fun w₁ w₂ b₁ b₂ c₁ c₂ hEq => by
          rw [detKRunAux_magicianPolicy_congr cfg w₁ w₂ b₁ b₂ c₁ c₂ m hm' fun j hj =>
            hEq j (fun h => by rw [h] at hj; exact lt_irrefl _ hj)]
      have hstep_prob (u : Fin (k + 1)) :
          (∑' v, μ i₀ v * ∑' b : Bool, cfg.tieCoin i₀ b *
            ∑' ci : Fin (k + 1) → Bool, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
              (if ci u = true ∧ cfg.acc i₀ v b = true then (1 : ℝ≥0∞) else 0)) =
          ENNReal.ofReal (magicianOpenProb k γ (p m) u * x i₀) := by
        have hci (v : ℝ≥0) (b : Bool) :
            ∑' ci : Fin (k + 1) → Bool, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
              (if ci u = true ∧ cfg.acc i₀ v b = true then (1 : ℝ≥0∞) else 0) =
            (if cfg.acc i₀ v b = true then (1 : ℝ≥0∞) else 0) * cfg.magCoin i₀ u true := by
          have hmap := Cslib.Probability.PMF.tsum_map_mul
            (Cslib.Probability.PMF.pi (cfg.magCoin i₀)) (fun ci => ci u)
            (fun bit => if bit = true ∧ cfg.acc i₀ v b = true then (1 : ℝ≥0∞) else 0)
          rw [Cslib.Probability.PMF.pi_map_eval] at hmap
          rw [← hmap, tsum_bool]
          cases cfg.acc i₀ v b <;> simp
        simp_rw [hci, ← mul_assoc, ENNReal.tsum_mul_right, ← mul_assoc]
        rw [ENNReal.tsum_mul_right]
        have hacc_eq : ∑' v, μ i₀ v * ∑' b : Bool, cfg.tieCoin i₀ b *
            (if cfg.acc i₀ v b = true then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (x i₀) := by
          rw [hacc_prob i₀, ENNReal.ofReal_toReal (hxE_ne_top i₀)]
        rw [hacc_eq]
        have hq := magicianOpenProb_mem_Icc γ (hp_valid m).1 u
        have hmc : cfg.magCoin i₀ u true = ENNReal.ofReal (magicianOpenProb k γ (p m) u) := by
          simp [cfg, magCoin, coin_apply, i₀]
        rw [hmc, mul_comm, ← ENNReal.ofReal_mul hq.1]
      -- Evaluate first term via decoupling.
      have hT1 :
          (∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
            ((if (detKRunAux k (magicianPolicy cfg bc.1 bc.2) w m hm').card = s.val then 1 else 0) *
              (if s.val < k ∧ bc.2 i₀ s = true ∧ cfg.acc i₀ (w i₀) (bc.1 i₀) = true
                then 0 else 1))) =
          ENNReal.ofReal (p m s - if s.val < k then
            x i₀ * (min (magicianCdf (p m) (s.val + 1)) γ - min (magicianCdf (p m) s.val) γ)
            else 0) := by
        rw [tsum_decouple_step μ cfg i₀
          (F := fun w b c => if (detKRunAux k (magicianPolicy cfg b c) w m hm').card = s.val
            then 1 else 0)
          (G := fun v b ci => if s.val < k ∧ ci s = true ∧ cfg.acc i₀ v b = true then 0 else 1)
          (hcongr_pre s.val), ih hm' s]
        by_cases hsk : s.val < k
        · have hcompl :
              (∑' v, μ i₀ v * ∑' b : Bool, cfg.tieCoin i₀ b *
                ∑' ci : Fin (k + 1) → Bool, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                  (if s.val < k ∧ ci s = true ∧ cfg.acc i₀ v b = true then (0 : ℝ≥0∞) else 1)) =
              ENNReal.ofReal (1 - magicianOpenProb k γ (p m) s * x i₀) := by
            have hadd :
                (∑' v, μ i₀ v * ∑' b : Bool, cfg.tieCoin i₀ b *
                  ∑' ci : Fin (k + 1) → Bool, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                    (if s.val < k ∧ ci s = true ∧ cfg.acc i₀ v b = true then (0 : ℝ≥0∞) else 1)) +
                (∑' v, μ i₀ v * ∑' b : Bool, cfg.tieCoin i₀ b *
                  ∑' ci : Fin (k + 1) → Bool, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                    (if ci s = true ∧ cfg.acc i₀ v b = true then (1 : ℝ≥0∞) else 0)) = 1 := by
              rw [← tsum_add]
              have h1 : ∀ v, μ i₀ v * (∑' b, cfg.tieCoin i₀ b *
                  ∑' ci, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                    (if s.val < k ∧ ci s = true ∧ cfg.acc i₀ v b = true then (0 : ℝ≥0∞) else 1)) +
                μ i₀ v * (∑' b, cfg.tieCoin i₀ b *
                  ∑' ci, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                    (if ci s = true ∧ cfg.acc i₀ v b = true then (1 : ℝ≥0∞) else 0)) =
                  μ i₀ v * 1 := by
                intro v
                rw [← mul_add, ← tsum_add]
                congr 1
                have h2 : ∀ b, cfg.tieCoin i₀ b *
                    (∑' ci, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                      (if s.val < k ∧ ci s = true ∧ cfg.acc i₀ v b = true
                        then (0 : ℝ≥0∞) else 1)) +
                  cfg.tieCoin i₀ b *
                    (∑' ci, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                      (if ci s = true ∧ cfg.acc i₀ v b = true then (1 : ℝ≥0∞) else 0)) =
                  cfg.tieCoin i₀ b * 1 := by
                  intro b
                  rw [← mul_add, ← tsum_add]
                  congr 1
                  have h3 : ∀ ci, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                      (if s.val < k ∧ ci s = true ∧ cfg.acc i₀ v b = true
                        then (0 : ℝ≥0∞) else 1) +
                    Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                      (if ci s = true ∧ cfg.acc i₀ v b = true then (1 : ℝ≥0∞) else 0) =
                    Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci := by
                    intro ci
                    by_cases hc : ci s = true ∧ cfg.acc i₀ v b = true <;> simp [hsk, hc]
                  simp_rw [h3, PMF.tsum_coe]
                simp_rw [h2, tsum_mul_const]
              simp_rw [h1, tsum_mul_const]
            rw [hstep_prob s] at hadd
            have hnn1 : 0 ≤ magicianOpenProb k γ (p m) s * x i₀ :=
              mul_nonneg (magicianOpenProb_mem_Icc γ (hp_valid m).1 s).1 (hx0 i₀)
            rw [ENNReal.ofReal_sub 1 hnn1, ENNReal.ofReal_one]
            exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd
          rw [hcompl, ← ENNReal.ofReal_mul ((hp_valid m).1 s)]
          simp only [hsk, ↓reduceIte]
          congr 1
          have hm_op := mul_magicianOpenProb γ (p m) hsk
          dsimp only [p] at hm_op ⊢
          rw [← hm_op]
          ring
        · have hone :
              (∑' v, μ i₀ v * ∑' b : Bool, cfg.tieCoin i₀ b *
                ∑' ci : Fin (k + 1) → Bool, Cslib.Probability.PMF.pi (cfg.magCoin i₀) ci *
                  (if s.val < k ∧ ci s = true ∧ cfg.acc i₀ v b = true then (0 : ℝ≥0∞) else 1)) =
                1 := by
            simp only [hsk, false_and, ↓reduceIte, mul_one, PMF.tsum_coe]
          rw [hone, mul_one]
          simp only [hsk, ↓reduceIte, sub_zero]
      -- Evaluate second term via decoupling.
      have hT2 :
          (∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
            (if hpos : 0 < s.val then
              (if (detKRunAux k (magicianPolicy cfg bc.1 bc.2) w m hm').card = s.val - 1
                then 1 else 0) *
              (if bc.2 i₀ ⟨s.val - 1, by omega⟩ = true ∧ cfg.acc i₀ (w i₀) (bc.1 i₀) = true
                then 1 else 0)
            else 0)) =
          ENNReal.ofReal (if 0 < s.val then
            if s.val - 1 < k then
              x i₀ * (min (magicianCdf (p m) (s.val - 1 + 1)) γ -
                min (magicianCdf (p m) (s.val - 1)) γ)
            else 0
            else 0) := by
        by_cases hpos : 0 < s.val
        · simp only [hpos, ↓reduceDIte, ↓reduceIte]
          have hlt : s.val - 1 < k := by have := s.isLt; omega
          set u : Fin (k + 1) := ⟨s.val - 1, by omega⟩
          rw [tsum_decouple_step μ cfg i₀
            (F := fun w b c => if (detKRunAux k (magicianPolicy cfg b c) w m hm').card = s.val - 1
              then 1 else 0)
            (G := fun v b ci => if ci u = true ∧ cfg.acc i₀ v b = true then 1 else 0)
            (hcongr_pre (s.val - 1)), ih hm' u, hstep_prob u,
            ← ENNReal.ofReal_mul ((hp_valid m).1 u)]
          simp only [hlt, ↓reduceIte]
          congr 1
          have hm_op := mul_magicianOpenProb γ (p m) (s := u) hlt
          have hu_val : u.val = s.val - 1 := rfl
          dsimp only [p] at hm_op ⊢
          rw [hu_val] at hm_op
          rw [← hm_op]
          ring
        · simp [hpos]
      rw [hT1, hT2]
      have h1nn : 0 ≤ p m s - if s.val < k then
          x i₀ * (min (magicianCdf (p m) (s.val + 1)) γ - min (magicianCdf (p m) s.val) γ)
          else 0 := by
        split_ifs with hsk
        · have hle : magicianCdf (p m) s.val ≤ magicianCdf (p m) (s.val + 1) :=
            magicianCdf_mono (hp_valid m).1 (Nat.le_succ _)
          have hdiff : magicianCdf (p m) (s.val + 1) - magicianCdf (p m) s.val = p m s := by
            rw [magicianCdf_succ (p m) (by omega)]
            have hmk : (⟨s.val, by omega⟩ : Fin (k + 1)) = s := Fin.ext rfl
            rw [hmk]; ring
          have hmin_le : min (magicianCdf (p m) (s.val + 1)) γ - min (magicianCdf (p m) s.val) γ ≤
              p m s := by rw [← hdiff]; exact min_sub_min_le hle
          have hmin_nn := min_sub_min_nonneg (c := γ) hle
          nlinarith [hx0 i₀, hx1 i₀]
        · linarith [(hp_valid m).1 s]
      have h2nn : 0 ≤ if 0 < s.val then
          if s.val - 1 < k then
            x i₀ * (min (magicianCdf (p m) (s.val - 1 + 1)) γ -
              min (magicianCdf (p m) (s.val - 1)) γ)
          else 0
          else 0 := by
        split_ifs
        · exact mul_nonneg (hx0 i₀) (min_sub_min_nonneg (magicianCdf_mono (hp_valid m).1
            (Nat.le_succ _)))
        · exact le_rfl
        · exact le_rfl
      rw [← ENNReal.ofReal_add h1nn h2nn]
      congr 1
      have hmlt : m < n := hm
      simp only [p, magicianDist, hmlt, ↓reduceDIte, magicianStep, i₀]
  -- Evaluate the expected total weight of the randomized magician over (b, c).
  have hrand_ge :
      ENNReal.ofReal γ * expectedOpt (uniformMatroid (Fin n) k) μ ≤
        ∑' bc, coinTablePMF cfg bc * expectedDetKWeight k (magicianPolicy cfg bc.1 bc.2) μ := by
    have havg :
        ∑' bc, coinTablePMF cfg bc * expectedDetKWeight k (magicianPolicy cfg bc.1 bc.2) μ =
          ∑ i : Fin n, ∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
            if i ∈ detKRun k (magicianPolicy cfg bc.1 bc.2) w then (w i : ℝ≥0∞) else 0 := by
      have hswap :
          ∑' bc, coinTablePMF cfg bc * expectedDetKWeight k (magicianPolicy cfg bc.1 bc.2) μ =
            ∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
              ∑ i ∈ detKRun k (magicianPolicy cfg bc.1 bc.2) w, (w i : ℝ≥0∞) := by
        simp_rw [expectedDetKWeight, ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun w => ?_
        exact tsum_congr fun bc => by ring
      rw [hswap]
      have hrew (w : Fin n → ℝ≥0) (bc : (Fin n → Bool) × (Fin n → Fin (k + 1) → Bool)) :
          ∑ i ∈ detKRun k (magicianPolicy cfg bc.1 bc.2) w, (w i : ℝ≥0∞) =
            ∑ i : Fin n, if i ∈ detKRun k (magicianPolicy cfg bc.1 bc.2) w then (w i : ℝ≥0∞)
              else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [hrew, Finset.mul_sum,
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), Finset.mul_sum,
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    -- For each item i, i ∈ detKRun iff step i accepted it!
    have hitem_mem (i : Fin n) (w : Fin n → ℝ≥0) (b : Fin n → Bool)
        (c : Fin n → Fin (k + 1) → Bool) :
        i ∈ detKRun k (magicianPolicy cfg b c) w ↔
          let A := detKRunAux k (magicianPolicy cfg b c) w i.val i.isLt.le
          ∃ hlt : A.card < k, c i ⟨A.card, by omega⟩ = true ∧ cfg.acc i (w i) (b i) = true := by
      have hpersist : ∀ (m : ℕ) (hm : m ≤ n), i.val < m →
          (i ∈ detKRunAux k (magicianPolicy cfg b c) w m hm ↔
            i ∈ detKRunAux k (magicianPolicy cfg b c) w (i.val + 1) i.isLt) := by
        intro m
        induction m with
        | zero => intro _ h; omega
        | succ m ihm =>
          intro hm hlt
          by_cases heq : m = i.val
          · subst heq; rfl
          · have hlt' : i.val < m := by omega
            have hm' : m ≤ n := Nat.le_of_succ_le hm
            have hstep : detKRunAux k (magicianPolicy cfg b c) w (m + 1) hm =
                if (detKRunAux k (magicianPolicy cfg b c) w m hm').card < k ∧
                    magicianPolicy cfg b c ⟨m, hm⟩
                      (detKRunAux k (magicianPolicy cfg b c) w m hm') (w ⟨m, hm⟩) = true
                then insert ⟨m, hm⟩ (detKRunAux k (magicianPolicy cfg b c) w m hm')
                else detKRunAux k (magicianPolicy cfg b c) w m hm' := rfl
            rw [hstep]
            split_ifs with h
            · rw [Finset.mem_insert, or_iff_right (fun hEq => by
                have hv : i.val = m := congrArg Fin.val hEq; omega)]
              exact ihm hm' hlt'
            · exact ihm hm' hlt'
      rw [detKRun_eq_detKRunAux, hpersist n le_rfl i.isLt]
      set A := detKRunAux k (magicianPolicy cfg b c) w i.val i.isLt.le
      have hnotMem : i ∉ A := fun hm => lt_irrefl i.val (detKRunAux_subset_lt k _ w i.val _ i hm)
      have hstep : detKRunAux k (magicianPolicy cfg b c) w (i.val + 1) i.isLt =
          if A.card < k ∧ magicianPolicy cfg b c i A (w i) = true then insert i A else A := rfl
      rw [hstep]
      have hpol_iff : (A.card < k ∧ magicianPolicy cfg b c i A (w i) = true) ↔
          ∃ hlt : A.card < k, c i ⟨A.card, by omega⟩ = true ∧ cfg.acc i (w i) (b i) = true := by
        simp only [magicianPolicy]
        constructor
        · rintro ⟨hlt, h⟩; simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at h; exact ⟨hlt, h⟩
        · rintro ⟨hlt, hc, ha⟩; exact ⟨hlt, by simp [hlt, hc, ha]⟩
      by_cases hcond : A.card < k ∧ magicianPolicy cfg b c i A (w i) = true
      · simp only [hcond, and_self, ↓reduceIte, Finset.mem_insert_self, true_iff]
        exact hpol_iff.mp hcond
      · simp only [hcond, ↓reduceIte, hnotMem, false_iff]
        exact fun h => hcond (hpol_iff.mpr h)
    have hitem_eq (i : Fin n) :
        (∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
          if i ∈ detKRun k (magicianPolicy cfg bc.1 bc.2) w then (w i : ℝ≥0∞) else 0) =
        ENNReal.ofReal γ *
          ∑' v, μ i v * ∑' b : Bool, cfg.tieCoin i b * (if cfg.acc i v b then (v : ℝ≥0∞) else 0) :=
      by
        have hdecomp (w : Fin n → ℝ≥0) (bc : (Fin n → Bool) × (Fin n → Fin (k + 1) → Bool)) :
            (if i ∈ detKRun k (magicianPolicy cfg bc.1 bc.2) w then (w i : ℝ≥0∞) else 0) =
              ∑ s : Fin k,
                (if (detKRunAux k (magicianPolicy cfg bc.1 bc.2) w i.val i.isLt.le).card = s.val
                  then (1 : ℝ≥0∞) else 0) *
                (if bc.2 i s.castSucc = true ∧ cfg.acc i (w i) (bc.1 i) = true then (w i : ℝ≥0∞)
                  else 0) := by
          set A := detKRunAux k (magicianPolicy cfg bc.1 bc.2) w i.val i.isLt.le
          by_cases hlt : A.card < k
          · rw [Finset.sum_eq_single ⟨A.card, hlt⟩]
            · simp only [↓reduceIte, one_mul]
              have hfin : (⟨A.card, hlt⟩ : Fin k).castSucc = ⟨A.card, by omega⟩ := Fin.ext rfl
              rw [hfin]
              by_cases h : bc.2 i ⟨A.card, by omega⟩ = true ∧ cfg.acc i (w i) (bc.1 i) = true
              · have hmem : i ∈ detKRun k (magicianPolicy cfg bc.1 bc.2) w :=
                  (hitem_mem i w bc.1 bc.2).mpr ⟨hlt, h⟩
                simp [hmem, h]
              · have hmem : i ∉ detKRun k (magicianPolicy cfg bc.1 bc.2) w := fun hm => by
                  obtain ⟨_, hc, ha⟩ := (hitem_mem i w bc.1 bc.2).mp hm
                  exact h ⟨hc, ha⟩
                simp [hmem, h]
            · intro s _ hs
              have hne : A.card ≠ s.val := fun hv => hs (Fin.ext hv.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hmem : i ∉ detKRun k (magicianPolicy cfg bc.1 bc.2) w := fun hm => by
              obtain ⟨hlt', _⟩ := (hitem_mem i w bc.1 bc.2).mp hm
              exact hlt hlt'
            rw [ite_eq_right fun h => absurd h hmem]
            symm
            refine Finset.sum_eq_zero fun s _ => ?_
            have hne : A.card ≠ s.val := by have := s.isLt; omega
            simp [hne]
        simp_rw [hdecomp, Finset.mul_sum,
          Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), Finset.mul_sum,
          Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        have hterm (s : Fin k) :
            (∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc *
              ((if (detKRunAux k (magicianPolicy cfg bc.1 bc.2) w i.val i.isLt.le).card = s.val
                  then (1 : ℝ≥0∞) else 0) *
                (if bc.2 i s.castSucc = true ∧ cfg.acc i (w i) (bc.1 i) = true then (w i : ℝ≥0∞)
                  else 0))) =
            ENNReal.ofReal (p i.val s.castSucc * magicianOpenProb k γ (p i.val) s.castSucc) *
              ∑' v, μ i v * ∑' b : Bool, cfg.tieCoin i b *
                (if cfg.acc i v b then (v : ℝ≥0∞) else 0) := by
          rw [tsum_decouple_step μ cfg i
            (F := fun w b c =>
              if (detKRunAux k (magicianPolicy cfg b c) w i.val i.isLt.le).card = s.val
              then 1 else 0)
            (G := fun v b ci => if ci s.castSucc = true ∧ cfg.acc i v b = true then (v : ℝ≥0∞)
              else 0)
            fun w₁ w₂ b₁ b₂ c₁ c₂ hEq => by
              rw [detKRunAux_magicianPolicy_congr cfg w₁ w₂ b₁ b₂ c₁ c₂ i.val i.isLt.le fun j hj =>
                hEq j (fun h => by rw [h] at hj; exact lt_irrefl _ hj)]]
          have hcs : s.val = (s.castSucc : ℕ) := rfl
          rw [hcs, hcard_dist i.val i.isLt.le s.castSucc]
          have hci (v : ℝ≥0) (b : Bool) :
              ∑' ci : Fin (k + 1) → Bool, Cslib.Probability.PMF.pi (cfg.magCoin i) ci *
                (if ci s.castSucc = true ∧ cfg.acc i v b = true then (v : ℝ≥0∞) else 0) =
              cfg.magCoin i s.castSucc true * (if cfg.acc i v b = true then (v : ℝ≥0∞) else 0) := by
            have hmap := Cslib.Probability.PMF.tsum_map_mul
              (Cslib.Probability.PMF.pi (cfg.magCoin i)) (fun ci => ci s.castSucc)
              (fun bit => if bit = true ∧ cfg.acc i v b = true then (v : ℝ≥0∞) else 0)
            rw [Cslib.Probability.PMF.pi_map_eval] at hmap
            rw [← hmap, tsum_bool]
            cases cfg.acc i v b <;> simp
          simp_rw [hci]
          have hpull :
              (∑' v, μ i v * ∑' b : Bool, cfg.tieCoin i b *
                (cfg.magCoin i s.castSucc true *
                  (if cfg.acc i v b = true then (v : ℝ≥0∞) else 0))) =
              cfg.magCoin i s.castSucc true *
                ∑' v, μ i v * ∑' b : Bool, cfg.tieCoin i b *
                  (if cfg.acc i v b = true then (v : ℝ≥0∞) else 0) := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun v => ?_
            rw [← mul_assoc, mul_comm (cfg.magCoin i s.castSucc true), mul_assoc]
            congr 1
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun b => by ring
          rw [hpull, ← mul_assoc]
          congr 1
          have hmc : cfg.magCoin i s.castSucc true =
              ENNReal.ofReal (magicianOpenProb k γ (p i.val) s.castSucc) := by
            simp [cfg, magCoin, coin_apply]
          rw [hmc, ← ENNReal.ofReal_mul ((hp_valid i.val).1 s.castSucc)]
        simp_rw [hterm, ← Finset.sum_mul]
        congr 1
        rw [← ENNReal.ofReal_sum_of_nonneg fun s _ =>
          mul_nonneg ((hp_valid i.val).1 s.castSucc)
            (magicianOpenProb_mem_Icc γ (hp_valid i.val).1 s.castSucc).1]
        congr 1
        have hopen := magician_openProb_eq hk hx0 hx1 hx_sum i.val
        rw [Fin.sum_univ_castSucc, magicianOpenProb_last, mul_zero, add_zero] at hopen
        exact hopen
    rw [havg]
    simp_rw [hitem_eq, ← Finset.mul_sum]
    have hopt_eq : expectedOpt (uniformMatroid (Fin n) k) μ =
        ∑ i : Fin n, ∑' w, piFin μ w * (if i ∈ optSubset k w then (w i : ℝ≥0∞) else 0) := by
      rw [expectedOpt, piFintype_eq_map_piFin μ (Equiv.refl (Fin n)), tsum_map_mul]
      simp only [Equiv.refl_symm, Equiv.refl_apply]
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine tsum_congr fun w => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← (optSubset_spec k w).2]
      push_cast
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hopt_eq]
    exact mul_le_mul_right (Finset.sum_le_sum fun i _ => hacc_val i) _
  -- Derandomize over the finite coin-table type.
  obtain ⟨bc, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun bc : (Fin n → Bool) × (Fin n → Fin (k + 1) → Bool) =>
      expectedDetKWeight k (magicianPolicy cfg bc.1 bc.2) μ) Finset.univ_nonempty
  refine ⟨magicianPolicy cfg bc.1 bc.2, hrand_ge.trans ?_⟩
  exact tsum_mul_le_of_forall_le _ fun bc' => hmax bc' (Finset.mem_univ bc')

/-- **Multiple-choice `k`-prophet inequality for arbitrary arrival orders**: for any finite ground
set `E`, capacity `k ≥ 1`, independent nonnegative distributions `μ : E → PMF ℝ≥0`, and arrival
bijection `σ : Fin (Fintype.card E) ≃ E`, there exists a deterministic online `k`-selection policy
in the order `σ` achieving at least `(1 - 1 / √(k + 3)) · expectedOpt (uniformMatroid E k) μ`. -/
theorem exists_multiProphet_bound_perm {E : Type*} [Fintype E] {k : ℕ} (hk : 1 ≤ k)
    (μ : E → PMF ℝ≥0) (σ : Fin (Fintype.card E) ≃ E) :
    ∃ policy : DetKPolicy (Fintype.card E),
      ENNReal.ofReal (magicianGamma k) * expectedOpt (uniformMatroid E k) μ ≤
        expectedDetKWeight k policy (μ ∘ σ) := by
  classical
  obtain ⟨policy, h⟩ := exists_multiProphet_bound hk (μ ∘ σ)
  refine ⟨policy, ?_⟩
  have hopt_eq : expectedOpt (uniformMatroid E k) μ =
      expectedOpt (uniformMatroid (Fin (Fintype.card E)) k) (μ ∘ σ) := by
    rw [expectedOpt, piFintype_eq_map_piFin μ σ, tsum_map_mul, expectedOpt,
      piFintype_eq_map_piFin (μ ∘ σ) (Equiv.refl _), tsum_map_mul]
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    refine tsum_congr fun v => ?_
    congr 2
    simp only [optWeight, uniformMatroid_indep_finset_iff]
    refine le_antisymm (Finset.sup_le fun I hI => ?_) (Finset.sup_le fun J hJ => ?_)
    · let J : Finset (Fin (Fintype.card E)) := I.map σ.symm.toEmbedding
      have hJ : J ∈ Finset.univ.filter fun J : Finset (Fin (Fintype.card E)) => J.card ≤ k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [J] using (Finset.mem_filter.mp hI).2⟩
      have hsum : ∑ x ∈ I, v (σ.symm x) = ∑ i ∈ J, v i := by
        simp [J, Finset.sum_map]
      rw [hsum]
      exact Finset.le_sup (f := fun J : Finset (Fin (Fintype.card E)) => ∑ i ∈ J, v i) hJ
    · let I : Finset E := J.map σ.toEmbedding
      have hI : I ∈ Finset.univ.filter fun I : Finset E => I.card ≤ k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [I] using (Finset.mem_filter.mp hJ).2⟩
      have hsum : ∑ i ∈ J, v i = ∑ x ∈ I, v (σ.symm x) := by
        simp [I, Finset.sum_map]
      rw [hsum]
      exact Finset.le_sup (f := fun I : Finset E => ∑ x ∈ I, v (σ.symm x)) hI
  rwa [hopt_eq]

end Cslib.Probability.OptimalStopping.MultiProphet
