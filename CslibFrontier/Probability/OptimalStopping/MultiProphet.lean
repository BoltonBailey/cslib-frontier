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
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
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
  rw [magicianGamma, show ((1 : ℕ) : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem magicianGamma_pos (k : ℕ) : 0 < magicianGamma k := by
  rw [magicianGamma, sub_pos, div_lt_one (Real.sqrt_pos.mpr (by positivity)),
    Real.lt_sqrt (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem magicianGamma_lt_one (k : ℕ) : magicianGamma k < 1 := by
  rw [magicianGamma]
  linarith [show (0 : ℝ) < 1 / Real.sqrt ((k : ℝ) + 3) by positivity]

/-- For every `k ≥ 2`, `1 - 1 / √(k + 3)` strictly beats the `1/2` barrier. -/
theorem one_half_lt_magicianGamma {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2 : ℝ) < magicianGamma k := by
  rw [magicianGamma]
  have hsqrt : (2 : ℝ) < Real.sqrt ((k : ℝ) + 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    cast_linarith only [hk]
  linarith [one_div_lt_one_div_of_lt (by norm_num) hsqrt]

/-- As the capacity `k → ∞`, Alaei's ratio `1 - 1 / √(k + 3)` tends to `1`. -/
theorem tendsto_magicianGamma :
    Filter.Tendsto magicianGamma Filter.atTop (nhds 1) := by
  have h2 : Filter.Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 3)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨⌈max b 0 ^ 2⌉₊, fun n hn => by
      have hge : max b 0 ^ 2 ≤ (n : ℝ) + 3 :=
        (Nat.le_ceil _).trans <| by exact_mod_cast hn.trans (Nat.le_add_right n 3)
      exact (le_max_left b 0).trans <|
        (Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt hge)⟩
  change Filter.Tendsto (fun k : ℕ => 1 - 1 / Real.sqrt ((k : ℝ) + 3)) Filter.atTop (nhds 1)
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop h2)

/-! ### Quadratic spline super-solution for the `γ`-conservative magician -/

/-- Convex `C¹` quadratic spline `f_R(z)`: `0` on `(-∞, -R]`, `(z + R)² / (4R)` on `[-R, R]`,
and `z` on `[R, ∞)`. Variationally, `f_R(z) = sup_{y ∈ [0, 1]} (y z + R y (1 - y))`. -/
private noncomputable def qSpline (R z : ℝ) : ℝ :=
  if z ≤ -R then 0
  else if z ≤ R then (z + R) ^ 2 / (4 * R)
  else z

/-- Derivative of `qSpline R`: `0` on `(-∞, -R]`, `(z + R) / (2R)` on `[-R, R]`, `1` on `[R, ∞)`. -/
private noncomputable def qSplineDeriv (R z : ℝ) : ℝ :=
  if z ≤ -R then 0
  else if z ≤ R then (z + R) / (2 * R)
  else 1

private theorem qSplineDeriv_mem_Icc {R : ℝ} (hR : 0 < R) (z : ℝ) :
    0 ≤ qSplineDeriv R z ∧ qSplineDeriv R z ≤ 1 := by
  unfold qSplineDeriv
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Legendre-dual identity: `qSpline R z` equals its quadratic variational value at
`y = qSplineDeriv R z`. -/
private theorem qSpline_eq_tangent {R : ℝ} (hR : 0 < R) (z : ℝ) :
    qSpline R z = qSplineDeriv R z * z + R * qSplineDeriv R z * (1 - qSplineDeriv R z) := by
  unfold qSpline qSplineDeriv
  split_ifs
  · ring
  · field_simp; ring
  · ring

/-- First-order optimality of `qSplineDeriv R z` maximizing `y ↦ y z + R y (1 - y)` on `[0, 1]`. -/
private theorem qSplineDeriv_opt {R y : ℝ} (hR : 0 < R) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (z : ℝ) :
    (y - qSplineDeriv R z) * (z + R - 2 * R * qSplineDeriv R z) ≤ 0 := by
  unfold qSplineDeriv
  split_ifs with h1 h2
  · nlinarith
  · rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  · nlinarith

/-- Variational lower bound: `y z + R y (1 - y) ≤ qSpline R z` for all `y ∈ [0, 1]`. -/
private theorem affine_le_qSpline {R y : ℝ} (hR : 0 < R) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (z : ℝ) :
    y * z + R * y * (1 - y) ≤ qSpline R z := by
  rw [qSpline_eq_tangent hR z]
  nlinarith [qSplineDeriv_opt hR hy0 hy1 z, sq_nonneg (y - qSplineDeriv R z)]

private theorem qSpline_nonneg {R : ℝ} (hR : 0 < R) (z : ℝ) : 0 ≤ qSpline R z := by
  simpa using affine_le_qSpline hR le_rfl zero_le_one z

private theorem id_le_qSpline {R : ℝ} (hR : 0 < R) (z : ℝ) : z ≤ qSpline R z := by
  simpa using affine_le_qSpline hR zero_le_one le_rfl z

/-- Convexity lower bound: `qSpline R z + h * qSplineDeriv R z ≤ qSpline R (z + h)`. -/
private theorem qSpline_convex_step {R : ℝ} (hR : 0 < R) (z h : ℝ) :
    qSpline R z + h * qSplineDeriv R z ≤ qSpline R (z + h) := by
  obtain ⟨hy0, hy1⟩ := qSplineDeriv_mem_Icc hR z
  rw [qSpline_eq_tangent hR z]
  linarith [affine_le_qSpline hR hy0 hy1 (z + h)]

private theorem qSpline_mono {R : ℝ} (hR : 0 < R) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    qSpline R z₁ ≤ qSpline R z₂ := by
  have hstep := qSpline_convex_step hR z₁ (z₂ - z₁)
  rw [add_sub_cancel] at hstep
  nlinarith [(qSplineDeriv_mem_Icc hR z₁).1]

/-- Key finite-difference inequality for `qSpline`: for every `R > 0`, `a ≤ 1`, and `z ∈ ℝ`,
`qSpline R (z + 1) - qSpline R z - a * qSplineDeriv R z ≤ (1 - a) + a² / (4R)`. -/
private theorem qSpline_diff_le {R a : ℝ} (hR : 0 < R) (ha1 : a ≤ 1) (z : ℝ) :
    qSpline R (z + 1) - qSpline R z - a * qSplineDeriv R z ≤ (1 - a) + a ^ 2 / (4 * R) := by
  set y₀ := qSplineDeriv R z
  set y₁ := qSplineDeriv R (z + 1)
  obtain ⟨hy₁0, hy₁1⟩ := qSplineDeriv_mem_Icc hR (z + 1)
  have hopt := qSplineDeriv_opt hR hy₁0 hy₁1 z
  have hid : qSpline R (z + 1) - qSpline R z =
      y₁ + (y₁ - y₀) * (z + R - 2 * R * y₀) - R * (y₁ - y₀) ^ 2 := by
    rw [qSpline_eq_tangent hR (z + 1), qSpline_eq_tangent hR z]
    ring
  have hquad : a * (y₁ - y₀) - R * (y₁ - y₀) ^ 2 ≤ a ^ 2 / (4 * R) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * R * (y₁ - y₀) - a)]
  have hprod : 0 ≤ (1 - a) * (1 - y₁) := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hy₁1)
  linarith

/-- Global quadratic upper envelope: `qSpline R z ≤ (z + R)² / (4R)` for all `R > 0` and `z`. -/
private theorem qSpline_le_sq {R : ℝ} (hR : 0 < R) (z : ℝ) :
    qSpline R z ≤ (z + R) ^ 2 / (4 * R) := by
  unfold qSpline
  split_ifs
  · positivity
  · exact le_rfl
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z - R)]

/-- Closed-form spline verification for Alaei's `γ = 1 - 1 / √(k + 3)` for every `k ≥ 2`. -/
private theorem exists_qSpline_params {k : ℕ} (hk : 2 ≤ k) :
    ∃ a R : ℝ,
      magicianGamma k ≤ a ∧ a ≤ 1 ∧ 0 < R ∧
      (1 - a) + a ^ 2 / (4 * R) ≤ 1 - magicianGamma k ∧
      qSpline R (a * k - ((k : ℝ) - 1)) ≤ 1 - magicianGamma k := by
  set s : ℝ := Real.sqrt ((k : ℝ) + 3)
  have hs_sq : s ^ 2 = (k : ℝ) + 3 := Real.sq_sqrt (by positivity)
  have hs_ge_sq : (5 : ℝ) ≤ s ^ 2 := by cast_linarith only [hk, hs_sq]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sub1 : 0 < s - 1 := by nlinarith
  set γ : ℝ := magicianGamma k
  have hγ_eq : γ = 1 - 1 / s := rfl
  let a : ℝ := 1 - 1 / (2 * s) - 1 / (2 * s ^ 2)
  let R : ℝ := (2 * s + 1) ^ 2 * (s - 1) / (8 * s ^ 2)
  have ha_sub_γ : a - γ = (s - 1) / (2 * s ^ 2) := by
    dsimp only [a]
    rw [hγ_eq]
    field_simp
    ring
  have ha_ge : γ ≤ a := sub_nonneg.mp (ha_sub_γ ▸ by positivity)
  have ha_le : a ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / (2 * s) + 1 / (2 * s ^ 2) by positivity]
  have hR_pos : 0 < R := by positivity
  have hdiff : (1 - a) + a ^ 2 / (4 * R) = 1 - γ := by
    have hs1 : s - 1 ≠ 0 := hs_sub1.ne'
    have h2s1 : 2 * s + 1 ≠ 0 := by linarith
    dsimp only [a, R]
    rw [hγ_eq]
    field_simp
    ring
  refine ⟨a, R, ha_ge, ha_le, hR_pos, hdiff.le, (qSpline_le_sq hR_pos _).trans ?_⟩
  let z : ℝ := a * k - ((k : ℝ) - 1)
  have hz_add_R : z + R = (4 * s ^ 2 + 9 * s + 11) / (8 * s ^ 2) := by
    have hk_eq : (k : ℝ) = s ^ 2 - 3 := by linarith
    dsimp only [z, a, R]
    rw [hk_eq]
    field_simp
    ring
  change (z + R) ^ 2 / (4 * R) ≤ 1 - γ
  rw [hγ_eq, sub_sub_cancel, div_le_div_iff₀ (by positivity) hs_pos]
  have hLHS_RHS : 4 * R * 1 - s * (z + R) ^ 2 =
      (112 * s ^ 4 - 72 * s ^ 3 - 265 * s ^ 2 - 230 * s - 121) / (64 * s ^ 3) := by
    rw [hz_add_R]
    dsimp only [R]
    field_simp
    ring
  have hpoly_pos : 0 ≤ 112 * s ^ 4 - 72 * s ^ 3 - 265 * s ^ 2 - 230 * s - 121 := by
    set u : ℝ := s ^ 2 - 5
    have hu : 0 ≤ u := by linarith
    have hs2 : s ^ 2 = u + 5 := by linarith
    have hA_eq : 112 * s ^ 4 - 265 * s ^ 2 - 121 = 112 * u ^ 2 + 855 * u + 1354 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
      ring
    have hdiff_sq : (112 * s ^ 4 - 265 * s ^ 2 - 121) ^ 2 - ((72 * s ^ 2 + 230) * s) ^ 2 =
        12544 * u ^ 4 + 186336 * u ^ 3 + 923441 * u ^ 2 + 1542440 * u + 92816 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, mul_pow, hs2]
      ring
    have hsq : ((72 * s ^ 2 + 230) * s) ^ 2 ≤ (112 * s ^ 4 - 265 * s ^ 2 - 121) ^ 2 := by
      have hpos : 0 ≤ 12544 * u ^ 4 + 186336 * u ^ 3 + 923441 * u ^ 2 + 1542440 * u + 92816 := by
        positivity
      linarith
    have hB : (72 * s ^ 2 + 230) * s ≤ 112 * s ^ 4 - 265 * s ^ 2 - 121 :=
      (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (hA_eq ▸ by positivity))
    linarith
  linarith [show 0 ≤ 4 * R * 1 - s * (z + R) ^ 2 from hLHS_RHS ▸ by positivity]

/-! ### The `γ`-conservative magician on `Fin (k + 1)` -/

/-- Prefix sum `∑_{j < i} x j` for a finite vector `x : Fin n → ℝ`. Serves both as the
cumulative distribution `F_p(s) = P(W < s)` on `Fin (k + 1)` and as cumulative break mass. -/
private def prefixSum {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ j : Fin n, if j.val < i then x j else 0

/-- State-dependent box-opening probability of the `γ`-conservative magician when `s` wands have
broken so far (always `0` at `s = k`). -/
noncomputable def magicianOpenProb (k : ℕ) (γ : ℝ) (p : Fin (k + 1) → ℝ)
    (s : Fin (k + 1)) : ℝ :=
  if s.val < k ∧ p s ≠ 0 then
    (min (prefixSum p (s.val + 1)) γ - min (prefixSum p s.val) γ) / p s
  else 0

/-- One step of the `γ`-conservative magician's wand-count distribution transition on a box with
break probability `x`. -/
private noncomputable def magicianStep (k : ℕ) (γ x : ℝ) (p : Fin (k + 1) → ℝ)
    (s : Fin (k + 1)) : ℝ :=
  let flow : ℕ → ℝ := fun j =>
    if j < k then x * (min (prefixSum p (j + 1)) γ - min (prefixSum p j) γ) else 0
  p s - flow s.val + if 0 < s.val then flow (s.val - 1) else 0

/-- Distribution of broken wands before step `i` under the `γ`-conservative magician on break
probabilities `x : Fin n → ℝ`. -/
noncomputable def magicianDist {n : ℕ} (k : ℕ) (γ : ℝ) (x : Fin n → ℝ) :
    ℕ → Fin (k + 1) → ℝ
  | 0 => fun s => if s.val = 0 then 1 else 0
  | i + 1 =>
      if h : i < n then magicianStep k γ (x ⟨i, h⟩) (magicianDist k γ x i)
      else magicianDist k γ x i

@[local simp] private theorem prefixSum_zero {n : ℕ} (x : Fin n → ℝ) : prefixSum x 0 = 0 := by
  simp [prefixSum]

private theorem prefixSum_succ {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    prefixSum x (i + 1) = prefixSum x i + x ⟨i, hi⟩ := by
  rw [prefixSum, prefixSum,
    show x ⟨i, hi⟩ = ∑ j : Fin n, if j = ⟨i, hi⟩ then x j else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j.val i with hlt | heq | hgt
  · have hne : j ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne hlt.ne
    simp [hlt, Nat.lt_succ_of_lt hlt, hne]
  · obtain rfl : j = ⟨i, hi⟩ := Fin.ext heq
    simp
  · have hne : j ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne hgt.ne'
    simp [not_lt.mpr hgt.le, not_lt.mpr (Nat.succ_le_of_lt hgt), hne]

private theorem prefixSum_of_ge {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (hi : ¬ (i < n)) :
    prefixSum x (i + 1) = prefixSum x i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < i := lt_of_lt_of_le j.isLt (not_lt.mp hi)
  simp [hj, Nat.lt_succ_of_lt hj]

private theorem prefixSum_diff {n : ℕ} (x : Fin n → ℝ) (s : Fin n) :
    prefixSum x (s.val + 1) - prefixSum x s.val = x s := by
  rw [prefixSum_succ x s.isLt, Fin.eta]
  ring

private theorem prefixSum_top {n : ℕ} (x : Fin n → ℝ) :
    prefixSum x n = ∑ j : Fin n, x j :=
  Finset.sum_congr rfl fun j _ => by simp [j.isLt]

private theorem prefixSum_mono {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) : prefixSum x s₁ ≤ prefixSum x s₂ := by
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact hx j
  · exact le_rfl

private theorem prefixSum_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : ℕ) :
    0 ≤ prefixSum x i := by
  simpa using prefixSum_mono hx (Nat.zero_le i)

private theorem prefixSum_le_sum {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : ℕ) :
    prefixSum x i ≤ ∑ j, x j :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; exact hx j]

private theorem min_sub_min_le {a b c : ℝ} (hab : a ≤ b) : min b c - min a c ≤ b - a := by
  rcases le_total a c with hac | hca
  · rcases le_total b c with hbc | hcb
    · rw [min_eq_left hbc, min_eq_left hac]
    · rw [min_eq_right hcb, min_eq_left hac]; linarith
  · rw [min_eq_right (hca.trans hab), min_eq_right hca]; linarith

private theorem mul_magicianOpenProb {k : ℕ} (γ : ℝ) (p : Fin (k + 1) → ℝ)
    {s : Fin (k + 1)} (hs : s.val < k) :
    p s * magicianOpenProb k γ p s =
      min (prefixSum p (s.val + 1)) γ - min (prefixSum p s.val) γ := by
  unfold magicianOpenProb
  by_cases hp0 : p s = 0
  · simp only [hp0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_mul]
    rw [prefixSum_succ p s.isLt, Fin.eta, hp0, add_zero, sub_self]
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
    have hle : prefixSum p s.val ≤ prefixSum p (s.val + 1) := prefixSum_mono hp (Nat.le_succ _)
    refine ⟨div_nonneg (sub_nonneg.mpr (min_le_min_right γ hle)) hpos.le, ?_⟩
    rw [div_le_one hpos, ← prefixSum_diff p s]
    exact min_sub_min_le hle
  · exact ⟨le_rfl, zero_le_one⟩

/-- When all `k` wands have broken (`s = Fin.last k`), the magician never opens a box. -/
theorem magicianOpenProb_last (k : ℕ) (γ : ℝ) (p : Fin (k + 1) → ℝ) :
    magicianOpenProb k γ p (Fin.last k) = 0 := by
  simp [magicianOpenProb]

open Fin.NatCast in
/-- Mass at state `s` after one step comes from staying at `s` or advancing from its predecessor. -/
private theorem magicianStep_eq_stay_add_advance {k : ℕ} (γ x : ℝ) (p : Fin (k + 1) → ℝ)
    (s : Fin (k + 1)) :
    let u : Fin (k + 1) := (s.val - 1 : ℕ)
    magicianStep k γ x p s = p s * (1 - magicianOpenProb k γ p s * x) +
      if 0 < s.val then p u * (magicianOpenProb k γ p u * x) else 0 := by
  dsimp only
  have hflow (t : Fin (k + 1)) : p t * (magicianOpenProb k γ p t * x) =
      if t.val < k then
        x * (min (prefixSum p (t.val + 1)) γ - min (prefixSum p t.val) γ)
      else 0 := by
    split_ifs with ht
    · rw [← mul_magicianOpenProb γ p ht]; ring
    · simp [magicianOpenProb, ht]
  simp only [magicianStep, mul_sub, mul_one, hflow,
    Fin.val_cast_of_lt (by omega : s.val - 1 < k + 1)]

private theorem magicianStep_nonneg {k : ℕ} {γ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {p : Fin (k + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (s : Fin (k + 1)) :
    0 ≤ magicianStep k γ x p s := by
  rw [magicianStep_eq_stay_add_advance]
  have hq := magicianOpenProb_mem_Icc γ hp
  refine add_nonneg (mul_nonneg (hp s) (sub_nonneg.mpr ?_)) ?_
  · exact (mul_le_of_le_one_left hx0 (hq s).2).trans hx1
  · split_ifs
    · exact mul_nonneg (hp _) (mul_nonneg (hq _).1 hx0)
    · exact le_rfl

private theorem sum_magicianStep {k : ℕ} (γ x : ℝ) (p : Fin (k + 1) → ℝ) :
    ∑ s : Fin (k + 1), magicianStep k γ x p s = ∑ s : Fin (k + 1), p s := by
  let f : ℕ → ℝ := fun j =>
    if j < k then x * (min (prefixSum p (j + 1)) γ - min (prefixSum p j) γ) else 0
  change ∑ s : Fin (k + 1), (p s - f s.val + if 0 < s.val then f (s.val - 1) else 0) = _
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hshift : ∑ s : Fin (k + 1), (if 0 < s.val then f (s.val - 1) else 0) =
      ∑ s : Fin (k + 1), f s.val := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, show f (Fin.last k).val = 0 by simp [f], add_zero]
    simp
  linarith

/-- For break probabilities `x i ∈ [0, 1]`, every step `magicianDist k γ x i` is a valid
probability distribution on `Fin (k + 1)`. -/
theorem magicianDist_valid {n : ℕ} (k : ℕ) (γ : ℝ) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    ∀ i : ℕ, (∀ s, 0 ≤ magicianDist k γ x i s) ∧ ∑ s, magicianDist k γ x i s = 1
  | 0 => ⟨fun s => by simp only [magicianDist]; split_ifs <;> norm_num, by
      rw [Finset.sum_eq_single (0 : Fin (k + 1))] <;> simp [magicianDist]⟩
  | i + 1 => by
      obtain ⟨hnn, hsum⟩ := magicianDist_valid k γ hx0 hx1 i
      simp only [magicianDist]
      split_ifs with h
      · exact ⟨fun s => magicianStep_nonneg (hx0 ⟨i, h⟩) (hx1 ⟨i, h⟩) hnn s,
          (sum_magicianStep γ (x ⟨i, h⟩) _).trans hsum⟩
      · exact ⟨hnn, hsum⟩

/-- Stop-loss potential `Φ(p, s) = E[(W - s)₊]` for a distribution `p` on `Fin (k + 1)`. -/
private def stopLoss {k : ℕ} (p : Fin (k + 1) → ℝ) (s : ℕ) : ℝ :=
  ∑ j : Fin (k + 1), ((j.val - s : ℕ) : ℝ) * p j

private theorem natCast_sub_sub_succ (a s : ℕ) :
    ((a - s : ℕ) : ℝ) - ((a - (s + 1) : ℕ) : ℝ) = if s < a then 1 else 0 := by
  split_ifs with h
  · rw [show a - s = (a - (s + 1)) + 1 by omega]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]; simp

private theorem stopLoss_magicianDist_zero {n k : ℕ} (γ : ℝ) (x : Fin n → ℝ)
    (s : ℕ) : stopLoss (magicianDist k γ x 0) s = 0 :=
  Finset.sum_eq_zero fun j _ => by by_cases hj : j.val = 0 <;> simp [magicianDist, hj]

private theorem stopLoss_last {k : ℕ} (hk : 1 ≤ k) (p : Fin (k + 1) → ℝ) :
    stopLoss p (k - 1) = p ⟨k, Nat.lt_succ_self k⟩ := by
  rw [stopLoss, Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
  · rw [show k - (k - 1) = 1 by omega]; simp
  · intro j _ hj
    have hlt : j.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun hv => hj (Fin.ext hv)
    rw [Nat.sub_eq_zero_of_le (by omega)]
    simp
  · simp

private theorem stopLoss_sub_succ {k : ℕ} (p : Fin (k + 1) → ℝ) (hsum : ∑ j, p j = 1) (s : ℕ) :
    stopLoss p s - stopLoss p (s + 1) = 1 - prefixSum p (s + 1) := by
  have hdiff : stopLoss p s - stopLoss p (s + 1) =
      ∑ j : Fin (k + 1), if j.val < s + 1 then 0 else p j := by
    rw [stopLoss, stopLoss, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_mul, natCast_sub_sub_succ]
    split_ifs <;> first | omega | simp
  have hpart : prefixSum p (s + 1) + ∑ j : Fin (k + 1), (if j.val < s + 1 then 0 else p j) =
      ∑ j, p j := by
    rw [prefixSum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  linarith

/-- Exact one-step recurrence for the stop-loss potential under `magicianStep`. -/
private theorem stopLoss_magicianStep {k : ℕ} (γ x : ℝ) (p : Fin (k + 1) → ℝ) (s : ℕ) :
    stopLoss (magicianStep k γ x p) s - stopLoss p s =
      if s < k then x * (min (prefixSum p k) γ - min (prefixSum p s) γ) else 0 := by
  let f : ℕ → ℝ := fun j =>
    if j < k then x * (min (prefixSum p (j + 1)) γ - min (prefixSum p j) γ) else 0
  have h1 : stopLoss (magicianStep k γ x p) s - stopLoss p s =
      (∑ j : Fin (k + 1), ((j.val - s : ℕ) : ℝ) * if 0 < j.val then f (j.val - 1) else 0) -
      ∑ j : Fin (k + 1), ((j.val - s : ℕ) : ℝ) * f j.val := by
    simp only [stopLoss, magicianStep, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (((0 : Fin (k + 1)).val - s : ℕ) : ℝ) *
      (if 0 < (0 : Fin (k + 1)).val then f ((0 : Fin (k + 1)).val - 1) else 0) = 0 := by simp
  have hlast : (((Fin.last k).val - s : ℕ) : ℝ) * f (Fin.last k).val = 0 := by simp [f]
  rw [h0, zero_add, hlast, add_zero, ← Finset.sum_sub_distrib]
  have hfin : ∑ j : Fin k,
      ((((j.succ.val - s : ℕ) : ℝ) * if 0 < j.succ.val then f (j.succ.val - 1) else 0) -
        ((j.castSucc.val - s : ℕ) : ℝ) * f j.castSucc.val) =
      ∑ j : Fin k, if s ≤ j.val then f j.val else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Fin.val_castSucc]
    rw [← sub_mul, ← Nat.succ_sub_succ j.val s, natCast_sub_sub_succ]
    split_ifs <;> first | omega | simp
  rw [hfin, Fin.sum_univ_eq_sum_range (fun j => if s ≤ j then f j else 0) k, ← Finset.sum_filter,
    show (Finset.range k).filter (s ≤ ·) = Finset.Ico s k by ext j; simp [and_comm]]
  split_ifs with hsk
  · have hcongr : ∑ j ∈ Finset.Ico s k, f j =
        x * ∑ j ∈ Finset.Ico s k, (min (prefixSum p (j + 1)) γ - min (prefixSum p j) γ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by simp [f, (Finset.mem_Ico.mp hj).2]
    rw [hcongr, Finset.sum_Ico_sub (fun j => min (prefixSum p j) γ) hsk.le]
  · rw [Finset.Ico_eq_empty_of_le (not_lt.mp hsk), Finset.sum_empty]

/-- Unconditional upper bound on `stopLoss (magicianStep k γ x p) 0`. -/
private theorem stopLoss_magicianStep_zero_le {k : ℕ} {γ x : ℝ} (hγ : 0 ≤ γ) (hx0 : 0 ≤ x)
    (p : Fin (k + 1) → ℝ) :
    stopLoss (magicianStep k γ x p) 0 ≤ stopLoss p 0 + γ * x := by
  have h := stopLoss_magicianStep γ x p 0
  rw [prefixSum_zero, min_eq_left hγ, sub_zero] at h
  split_ifs at h
  · linarith [mul_le_mul_of_nonneg_left (min_le_right (prefixSum p k) γ) hx0]
  · linarith [mul_nonneg hγ hx0]

/-- Mean broken-wand bound: `E[W_i] = stopLoss (magicianDist k γ x i) 0 ≤ γ * prefixSum x i`. -/
private theorem stopLoss_magicianDist_zero_le {n k : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) :
    ∀ i : ℕ, stopLoss (magicianDist k γ x i) 0 ≤ γ * prefixSum x i
  | 0 => by simp [stopLoss_magicianDist_zero]
  | i + 1 => by
      have ih := stopLoss_magicianDist_zero_le (k := k) hγ0 hx0 i
      by_cases hi : i < n
      · rw [show magicianDist k γ x (i + 1) =
            magicianStep k γ (x ⟨i, hi⟩) (magicianDist k γ x i) by simp [magicianDist, hi],
          prefixSum_succ x hi]
        linarith [stopLoss_magicianStep_zero_le (k := k) hγ0 (hx0 ⟨i, hi⟩) (magicianDist k γ x i)]
      · rw [show magicianDist k γ x (i + 1) = magicianDist k γ x i by simp [magicianDist, hi],
          prefixSum_of_ge x hi]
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
  · rcases le_total γ (prefixSum p (s + 1)) with hγle | hltγ
    · rw [min_eq_right (hγle.trans (prefixSum_mono hp hsk.le)), min_eq_right hγle, sub_self,
        mul_zero] at h
      exact le_max_of_le_left (by linarith)
    · have hle : min (prefixSum p k) γ - min (prefixSum p (s + 1)) γ ≤ γ - prefixSum p (s + 1) := by
        rw [min_eq_left hltγ]
        linarith [min_le_right (prefixSum p k) γ]
      have hmul := mul_le_mul_of_nonneg_left hle hx0
      exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by linarith)

/-- Inductive super-solution bound for `stopLoss (magicianDist k γ x i) s` via `qSpline`. -/
private theorem stopLoss_magicianDist_le_qSpline {n k : ℕ} {γ a R : ℝ}
    (hγ0 : 0 ≤ γ) (ha_ge : γ ≤ a) (ha_le : a ≤ 1) (hR : 0 < R)
    (hdiff : (1 - a) + a ^ 2 / (4 * R) ≤ 1 - γ)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    ∀ (i : ℕ) (s : ℕ),
      stopLoss (magicianDist k γ x i) s ≤ qSpline R (a * prefixSum x i - s)
  | 0, s => by
      rw [stopLoss_magicianDist_zero]
      exact qSpline_nonneg hR _
  | i + 1, s => by
      have ha0 : 0 ≤ a := hγ0.trans ha_ge
      obtain ⟨hnn, hsum⟩ := magicianDist_valid k γ hx0 hx1 i
      by_cases hi : i < n
      · rw [show magicianDist k γ x (i + 1) =
            magicianStep k γ (x ⟨i, hi⟩) (magicianDist k γ x i) by simp [magicianDist, hi],
          prefixSum_succ x hi]
        set t : ℝ := prefixSum x i
        set xi : ℝ := x ⟨i, hi⟩
        have hxi0 : 0 ≤ xi := hx0 ⟨i, hi⟩
        have hxi1 : xi ≤ 1 := hx1 ⟨i, hi⟩
        cases s with
        | zero =>
          have h0 := stopLoss_magicianDist_zero_le (k := k) hγ0 hx0 i
          have hstep := stopLoss_magicianStep_zero_le (k := k) hγ0 hxi0 (magicianDist k γ x i)
          have hlin := mul_le_mul_of_nonneg_right ha_ge (add_nonneg (prefixSum_nonneg hx0 i) hxi0)
          simpa using (hstep.trans (by linarith)).trans (id_le_qSpline hR _)
        | succ s =>
          have ih1 :=
            stopLoss_magicianDist_le_qSpline (k := k) hγ0 ha_ge ha_le hR hdiff hx0 hx1 i s
          have ih2 :=
            stopLoss_magicianDist_le_qSpline (k := k) hγ0 ha_ge ha_le hR hdiff hx0 hx1 i (s + 1)
          have hrec := stopLoss_magicianStep_succ_le (k := k) (γ := γ) hxi0 hnn hsum s
          set z : ℝ := a * t - ((s + 1 : ℕ) : ℝ)
          rw [show a * (t + xi) - ((s + 1 : ℕ) : ℝ) = z + a * xi by dsimp [z]; push_cast; ring]
          rw [show a * t - (s : ℝ) = z + 1 by dsimp [z]; push_cast; ring] at ih1
          refine hrec.trans (max_le (ih2.trans (qSpline_mono hR (by nlinarith))) ?_)
          have h1 := mul_le_mul_of_nonneg_left ih2 (sub_nonneg.mpr hxi1)
          have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right ih1 (1 - γ)) hxi0
          have h3 := mul_le_mul_of_nonneg_left
            (show qSpline R (z + 1) - qSpline R z - (1 - γ) ≤ a * qSplineDeriv R z by
              linarith [qSpline_diff_le hR ha_le z]) hxi0
          linarith [qSpline_convex_step hR z (a * xi)]
      · rw [show magicianDist k γ x (i + 1) = magicianDist k γ x i by simp [magicianDist, hi],
          prefixSum_of_ge x hi]
        exact stopLoss_magicianDist_le_qSpline (k := k) hγ0 ha_ge ha_le hR hdiff hx0 hx1 i s

/-- **Alaei's `γ`-conservative magician feasibility bound**: for every capacity `k ≥ 1` and break
probabilities `x : Fin n → ℝ` in `[0, 1]` with `∑ i, x i ≤ k`, at every step `i` the probability
that all `k` wands are broken is at most `1 - magicianGamma k = 1 / √(k + 3)`. -/
theorem magicianDist_last_le {n k : ℕ} (hk : 1 ≤ k) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hsum : ∑ i, x i ≤ k) (i : ℕ) :
    magicianDist k (magicianGamma k) x i ⟨k, Nat.lt_succ_self k⟩ ≤ 1 - magicianGamma k := by
  have hγ0 : 0 ≤ magicianGamma k := (magicianGamma_pos k).le
  have hsub_sum : prefixSum x i ≤ k := (prefixSum_le_sum hx0 i).trans hsum
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [← stopLoss_last (le_refl 1) (magicianDist 1 (magicianGamma 1) x i)]
    have h0 := stopLoss_magicianDist_zero_le (k := 1) hγ0 hx0 i
    simp only [Nat.sub_self, Nat.cast_one, magicianGamma_one] at hsub_sum h0 ⊢
    nlinarith
  · obtain ⟨a, R, ha_ge, ha_le, hR, hdiff, hend⟩ := exists_qSpline_params hk2
    rw [← stopLoss_last hk (magicianDist k (magicianGamma k) x i)]
    refine (stopLoss_magicianDist_le_qSpline hγ0 ha_ge ha_le hR hdiff hx0 hx1 i (k - 1)).trans ?_
    rw [Nat.cast_sub hk, Nat.cast_one]
    exact (qSpline_mono hR (by nlinarith [hγ0.trans ha_ge])).trans hend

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
  have hcdf_k : γ ≤ prefixSum p k := by
    have htop := prefixSum_succ p (Nat.lt_succ_self k)
    rw [prefixSum_top, (magicianDist_valid k γ hx0 hx1 i).2] at htop
    linarith [magicianDist_last_le hk hx0 hx1 hsum i]
  rw [Fin.sum_univ_castSucc, magicianOpenProb_last, mul_zero, add_zero,
    Finset.sum_congr rfl fun s _ => mul_magicianOpenProb γ p s.isLt]
  simp only [Fin.val_castSucc]
  rw [Fin.sum_univ_eq_sum_range (fun s => min (prefixSum p (s + 1)) γ - min (prefixSum p s) γ) k,
    Finset.sum_range_sub (fun s => min (prefixSum p s) γ) k,
    prefixSum_zero, min_eq_left (magicianGamma_pos k).le, min_eq_right hcdf_k, sub_zero]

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
      have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm⟩] := by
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

/-- An item belongs to the run on the first `m` items exactly when it arrived before `m` and the
run accepted it at its own step. -/
private theorem mem_detKRunAux_iff {n : ℕ} (k : ℕ) (policy : DetKPolicy n) (w : Fin n → ℝ≥0)
    (i : Fin n) : ∀ (m : ℕ) (hm : m ≤ n), i ∈ detKRunAux k policy w m hm ↔
      i.val < m ∧ (detKRunAux k policy w i.val i.isLt.le).card < k ∧
        policy i (detKRunAux k policy w i.val i.isLt.le) (w i) = true
  | 0, _ => by simp [detKRunAux]
  | m + 1, hm => by
      have ih := mem_detKRunAux_iff k policy w i m (Nat.le_of_succ_le hm)
      have hnot : i ∉ detKRunAux k policy w i.val i.isLt.le := fun h =>
        lt_irrefl _ (detKRunAux_subset_lt k policy w _ _ i h)
      simp only [detKRunAux]
      by_cases him : i.val = m
      · obtain rfl : i = ⟨m, hm⟩ := Fin.ext him
        split_ifs <;> simp_all
      · have hlt : i.val < m + 1 ↔ i.val < m := by omega
        split_ifs <;> simp [Fin.ext_iff, him, ih, hlt]

/-- One step of the run adds the arriving item exactly when the run has room and the policy
accepts it. -/
private theorem card_detKRunAux_succ {n : ℕ} (k : ℕ) (policy : DetKPolicy n) (w : Fin n → ℝ≥0)
    (m : ℕ) (hm : m + 1 ≤ n) :
    (detKRunAux k policy w (m + 1) hm).card =
      (detKRunAux k policy w m (Nat.le_of_succ_le hm)).card +
        if (detKRunAux k policy w m (Nat.le_of_succ_le hm)).card < k ∧
          policy ⟨m, hm⟩ (detKRunAux k policy w m (Nat.le_of_succ_le hm)) (w ⟨m, hm⟩) = true
        then 1 else 0 := by
  have hnot : (⟨m, hm⟩ : Fin n) ∉ detKRunAux k policy w m (Nat.le_of_succ_le hm) := fun h =>
    lt_irrefl m (detKRunAux_subset_lt k _ w m _ _ h)
  simp only [detKRunAux]
  split_ifs <;> simp [Finset.card_insert_of_notMem hnot]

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
  rw [tsum_withCoin_mul_ite_tieAccept, heq, toOuterMeasure_eq_tsum_mul_indicator,
    ← ENNReal.tsum_mul_left, ← piFin_map_eval μ i, tsum_map_mul, ← tsum_add]
  refine tsum_le_tsum fun w => ?_
  by_cases hE : E w
  · simp only [hE, ↓reduceIte, Set.indicator_of_mem, Set.mem_ofPred_eq, Pi.one_apply, mul_one]
    rw [mul_comm (τ : ℝ≥0∞), ← mul_add, ← ENNReal.coe_add]
    exact mul_le_mul_right (by exact_mod_cast le_add_tsub) _
  · simp [hE]

/-- Under independent draws, the expectation of `F t * G (t i)` factorises when `F` ignores
coordinate `i`: the product form of `PMF.tsum_piFintype_decouple` for `piFin`. -/
private theorem tsum_piFin_mul_indep {α : Type} {n : ℕ} (p : Fin n → PMF α) (i : Fin n)
    (F : (Fin n → α) → ℝ≥0∞) (G : α → ℝ≥0∞)
    (hF : ∀ t₁ t₂ : Fin n → α, (∀ j, j ≠ i → t₁ j = t₂ j) → F t₁ = F t₂) :
    ∑' t, piFin p t * (F t * G (t i)) = (∑' t, piFin p t * F t) * ∑' a, p i a * G a := by
  have hP : piFintype p = piFin p := by
    rw [piFintype_eq_map_piFin p (Equiv.refl _)]
    exact PMF.map_id _
  have h := tsum_piFintype_decouple p i (fun t a => F t * G a) fun t _ z => by
    rw [hF _ t fun j hj => Function.update_of_ne hj _ _]
  rw [hP] at h
  rw [h, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun t => ?_
  rw [← piFin_map_eval p i, tsum_map_mul, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => by ring

/-- Per-item acceptance configuration for the magician online algorithm. -/
private structure ItemConfig (n k : ℕ) where
  acc : Fin n → ℝ≥0 × Bool → Bool
  tieCoin : Fin n → PMF Bool
  magCoin : Fin n → Fin (k + 1) → PMF Bool

open Fin.NatCast in
/-- Deterministic online policy induced by fixing a tie-breaking coin table `b` and a magician
coin table `c`: with `s` items accepted so far, accept item `i` when the magician coin `c i s`
and the item's own acceptance rule both say so. -/
private def magicianPolicy {n k : ℕ} (cfg : ItemConfig n k) (b : Fin n → Bool)
    (c : Fin n → Fin (k + 1) → Bool) : DetKPolicy n :=
  fun i A v => c i (A.card : Fin (k + 1)) && cfg.acc i (v, b i)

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
      dsimp only [detKRunAux]
      rw [hpre]
      simp only [magicianPolicy, hcur.1, hcur.2.1, hcur.2.2]
      rfl

/-- The coins of item `i`: its tie-breaking coin and its magician coins. -/
private noncomputable def itemCoins {n k : ℕ} (cfg : ItemConfig n k) (i : Fin n) :
    PMF (Bool × (Fin (k + 1) → Bool)) :=
  (cfg.tieCoin i).bind fun b => (Cslib.Probability.PMF.pi (cfg.magCoin i)).map (b, ·)

/-- Joint `PMF` over the coin tables `(b, c)`. -/
private noncomputable def coinTablePMF {n k : ℕ} (cfg : ItemConfig n k) :
    PMF ((Fin n → Bool) × (Fin n → Fin (k + 1) → Bool)) :=
  (piFin (itemCoins cfg)).map fun t => (fun i => (t i).1, fun i => (t i).2)

/-- Expectation over the weights and both coin tables. -/
private noncomputable def jointExp {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (F : (Fin n → ℝ≥0) → (Fin n → Bool) → (Fin n → Fin (k + 1) → Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' w, piFin μ w * ∑' bc, coinTablePMF cfg bc * F w bc.1 bc.2

/-- Expectation over item `i`'s weight, tie-breaking coin and magician coins. -/
private noncomputable def itemExp {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (i : Fin n) (G : ℝ≥0 → Bool → (Fin (k + 1) → Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' v, μ i v * ∑' bc, itemCoins cfg i bc * G v bc.1 bc.2

private theorem jointExp_const {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (a : ℝ≥0∞) : jointExp μ cfg (fun _ _ _ => a) = a := by
  simp only [jointExp, tsum_mul_const]

private theorem jointExp_add {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (F G : (Fin n → ℝ≥0) → (Fin n → Bool) → (Fin n → Fin (k + 1) → Bool) → ℝ≥0∞) :
    jointExp μ cfg (fun w b c => F w b c + G w b c) = jointExp μ cfg F + jointExp μ cfg G := by
  simp only [jointExp, mul_add, tsum_add]

private theorem jointExp_sum {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → ℝ≥0) → (Fin n → Bool) → (Fin n → Fin (k + 1) → Bool) → ℝ≥0∞) :
    jointExp μ cfg (fun w b c => ∑ j ∈ s, F j w b c) = ∑ j ∈ s, jointExp μ cfg (F j) := by
  simp only [jointExp, Finset.mul_sum,
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]

private theorem itemExp_const {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (i : Fin n) (a : ℝ≥0∞) : itemExp μ cfg i (fun _ _ _ => a) = a := by
  simp only [itemExp, tsum_mul_const]

private theorem itemExp_ite_compl {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (i : Fin n) (P : ℝ≥0 → Bool → (Fin (k + 1) → Bool) → Prop)
    [∀ v b ci, Decidable (P v b ci)] :
    itemExp μ cfg i (fun v b ci => if P v b ci then 0 else 1) =
      1 - itemExp μ cfg i (fun v b ci => if P v b ci then 1 else 0) := by
  refine ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ?_
  conv_rhs => rw [← itemExp_const μ cfg i 1]
  simp only [itemExp, ← mul_add, ← tsum_add]
  congr! 6
  split_ifs <;> simp

/-- Accepting item `i` in magician state `u` factorises into the magician coin and the item's
own acceptance rule. -/
private theorem itemExp_coin_acc {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (i : Fin n) (u : Fin (k + 1)) (g : ℝ≥0 × Bool → ℝ≥0∞) :
    itemExp μ cfg i (fun v b ci => if ci u = true ∧ cfg.acc i (v, b) = true then g (v, b) else 0) =
      cfg.magCoin i u true *
        ∑' o, withCoin (cfg.tieCoin i) (μ i) o * if cfg.acc i o then g o else 0 := by
  have hci (o : ℝ≥0 × Bool) :
      ∑' ci, Cslib.Probability.PMF.pi (cfg.magCoin i) ci *
          (if ci u = true ∧ cfg.acc i o = true then g o else 0) =
        cfg.magCoin i u true * if cfg.acc i o then g o else 0 := by
    rw [← tsum_map_mul (Cslib.Probability.PMF.pi (cfg.magCoin i)) (fun ci => ci u)
      (fun bit => if bit = true ∧ cfg.acc i o = true then g o else 0),
      Cslib.Probability.PMF.pi_map_eval, tsum_bool]
    cases cfg.acc i o <;> simp
  rw [tsum_withCoin_mul, ← ENNReal.tsum_mul_left]
  simp only [itemExp, itemCoins, tsum_bind_mul, tsum_map_mul, hci, tsum_bool]
  exact tsum_congr fun v => by ring

/-- Decoupling item `i₀` from the other coordinates under the joint law of `(w, b, c)`. -/
private theorem jointExp_mul_itemExp {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (i₀ : Fin n)
    (F : (Fin n → ℝ≥0) → (Fin n → Bool) → (Fin n → Fin (k + 1) → Bool) → ℝ≥0∞)
    (G : ℝ≥0 → Bool → (Fin (k + 1) → Bool) → ℝ≥0∞)
    (hF : ∀ w₁ w₂ b₁ b₂ c₁ c₂,
      (∀ j, j ≠ i₀ → w₁ j = w₂ j ∧ b₁ j = b₂ j ∧ c₁ j = c₂ j) →
      F w₁ b₁ c₁ = F w₂ b₂ c₂) :
    jointExp μ cfg (fun w b c => F w b c * G (w i₀) (b i₀) (c i₀)) =
      jointExp μ cfg F * itemExp μ cfg i₀ G := by
  simp only [jointExp, itemExp, coinTablePMF, tsum_map_mul]
  have hin (w : Fin n → ℝ≥0) := tsum_piFin_mul_indep (itemCoins cfg) i₀
    (fun t => F w (fun j => (t j).1) (fun j => (t j).2)) (fun a => G (w i₀) a.1 a.2)
    fun t₁ t₂ h => hF _ _ _ _ _ _ fun j hj => ⟨rfl, by rw [h j hj], by rw [h j hj]⟩
  simp only [hin]
  exact tsum_piFin_mul_indep μ i₀
    (fun w => ∑' t, piFin (itemCoins cfg) t * F w (fun j => (t j).1) (fun j => (t j).2))
    (fun x => ∑' a, itemCoins cfg i₀ a * G x a.1 a.2) fun w₁ w₂ h =>
    tsum_congr fun t => by rw [hF _ _ _ _ _ _ fun j hj => ⟨h j hj, rfl, rfl⟩]

/-- The size of the set accepted before item `i` is independent of item `i`'s randomness. -/
private theorem jointExp_prefixCard_mul {n k : ℕ} (μ : Fin n → PMF ℝ≥0) (cfg : ItemConfig n k)
    (i : Fin n) (t : ℕ)
    (G : ℝ≥0 → Bool → (Fin (k + 1) → Bool) → ℝ≥0∞) :
    jointExp μ cfg (fun w b c =>
        (if (detKRunAux k (magicianPolicy cfg b c) w i.val i.isLt.le).card = t then 1 else 0) *
          G (w i) (b i) (c i)) =
      jointExp μ cfg (fun w b c =>
        if (detKRunAux k (magicianPolicy cfg b c) w i.val i.isLt.le).card = t then 1 else 0) *
        itemExp μ cfg i G :=
  jointExp_mul_itemExp μ cfg i _ G fun w₁ w₂ b₁ b₂ c₁ c₂ h => by
    rw [detKRunAux_magicianPolicy_congr cfg w₁ w₂ b₁ b₂ c₁ c₂ i.val i.isLt.le fun j hj =>
      h j (Fin.ne_of_val_ne hj.ne)]

open Fin.NatCast in
/-- One magician step as indicators: from `a` accepted items, the step accepts when `a < k`, the
magician coin `cs a` and the acceptance bit `acc` all say so. -/
private theorem ite_card_step {k a : ℕ} (s : Fin (k + 1)) (cs : Fin (k + 1) → Bool)
    (acc : Bool) :
    (if a + (if a < k ∧ (cs a && acc) = true then 1 else 0) = s.val then (1 : ℝ≥0∞) else 0) =
      (if a = s.val then 1 else 0) * (if s.val < k ∧ cs s = true ∧ acc = true then 0 else 1) +
      (if a = s.val - 1 then 1 else 0) *
        (if 0 < s.val then
          if s.val - 1 < k ∧ cs (s.val - 1 : ℕ) = true ∧ acc = true then 1 else 0
        else 0) := by
  simp only [Bool.and_eq_true]
  rcases eq_or_ne a s.val with rfl | h1
  · have hzero (X : ℝ≥0∞) :
        (if s.val = s.val - 1 then (1 : ℝ≥0∞) else 0) * (if 0 < s.val then X else 0) = 0 := by
      cases h : s.val <;> simp
    rw [Fin.cast_val_eq_self, hzero, add_zero, ite_eq_left rfl, one_mul]
    by_cases hp : s.val < k ∧ cs s = true ∧ acc = true <;> simp [hp]
  · rw [ite_eq_right h1, zero_mul, zero_add]
    rcases eq_or_ne (a + 1) s.val with h2 | h2
    · have hpos : 0 < s.val := by omega
      obtain rfl : a = s.val - 1 := by omega
      rw [ite_eq_left rfl, one_mul, ite_eq_left hpos]
      by_cases hp : s.val - 1 < k ∧ cs (s.val - 1 : ℕ) = true ∧ acc = true <;> simp [hp, h1, h2]
    · rw [ite_eq_right (by by_cases hp : a < k ∧ cs a = true ∧ acc = true <;> simp [hp, h1, h2])]
      rcases Nat.eq_zero_or_pos s.val with h | h
      · simp [h]
      · rw [ite_eq_right (by omega : a ≠ s.val - 1), zero_mul]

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
  have hx0 (i : Fin n) : 0 ≤ x i := ENNReal.toReal_nonneg
  have hx1 (i : Fin n) : x i ≤ 1 := by ennreal_to_real using hxE_le1 i
  have hx_sum : ∑ i : Fin n, x i ≤ k := by
    have hsumE : ∑ i : Fin n, xE i ≤ k := by
      simp only [xE, toOuterMeasure_eq_tsum_mul_indicator,
        ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← Finset.mul_sum]
      refine tsum_mul_le_of_forall_le _ fun w => ?_
      simpa [Set.indicator_apply, Finset.filter_mem_eq_inter] using (optSubset_spec k w).1
    ennreal_to_real using hsumE
  have hitem (i : Fin n) : ∃ (acc : ℝ≥0 × Bool → Bool) (coin : PMF Bool),
      (withCoin coin (μ i)).toOuterMeasure {o | acc o = true} = xE i ∧
      ∑' w, piFin μ w * (if i ∈ optSubset k w then (w i : ℝ≥0∞) else 0) ≤
        ∑' o, withCoin coin (μ i) o * (if acc o then (o.1 : ℝ≥0∞) else 0) := by
    by_cases h0 : xE i = 0
    · refine ⟨fun _ => false, PMF.pure false, by simp [h0], ?_⟩
      have hdisj := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp h0
      refine (tsum_eq_zero_iff.mpr fun w => ?_).trans_le zero_le
      by_cases hm : i ∈ optSubset k w
      · simp [(PMF.apply_eq_zero_iff _ _).mpr (Set.disjoint_right.mp hdisj hm)]
      · simp [hm]
    · obtain ⟨τ, coin, hacc⟩ := exists_tieAccept_eq (μ i) (pos_iff_ne_zero.mpr h0) (hxE_le1 i)
      exact ⟨tieAccept τ, coin, hacc, exAnte_threshold_ge μ i _ τ coin hacc⟩
  choose acc tieCoin hacc_prob hacc_val using hitem
  set γ : ℝ := magicianGamma k
  let p : ℕ → Fin (k + 1) → ℝ := magicianDist k γ x
  have hp_valid (m : ℕ) := magicianDist_valid k γ hx0 hx1 m
  have hq (m : ℕ) (s : Fin (k + 1)) := magicianOpenProb_mem_Icc γ (hp_valid m).1 s
  let cfg : ItemConfig n k := ⟨acc, tieCoin, fun i s => coin ⟨_, hq i.val s⟩⟩
  have hcoin (i : Fin n) (s : Fin (k + 1)) (g : ℝ≥0 × Bool → ℝ≥0∞) :
      itemExp μ cfg i (fun v b ci =>
          if s.val < k ∧ ci s = true ∧ cfg.acc i (v, b) = true then g (v, b) else 0) =
        ENNReal.ofReal (magicianOpenProb k γ (p i.val) s) *
          ∑' o, withCoin (tieCoin i) (μ i) o * if acc i o then g o else 0 := by
    by_cases hsk : s.val < k
    · simp only [hsk, true_and, itemExp_coin_acc, cfg, p, coin_apply, ↓reduceIte]
    · simp [hsk, itemExp_const, magicianOpenProb]
  have hprob (i : Fin n) (s : Fin (k + 1)) :
      itemExp μ cfg i (fun v b ci =>
          if s.val < k ∧ ci s = true ∧ cfg.acc i (v, b) = true then 1 else 0) =
        ENNReal.ofReal (magicianOpenProb k γ (p i.val) s * x i) := by
    have hofReal_x : ENNReal.ofReal (x i) = xE i :=
      ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)
    rw [hcoin i s fun _ => 1, ENNReal.ofReal_mul (hq _ _).1, hofReal_x,
      ← hacc_prob i, toOuterMeasure_eq_tsum_mul_indicator]
    exact congrArg _ (tsum_congr fun o => by cases h : acc i o <;> simp [h])
  open Fin.NatCast in
  have hcard_dist : ∀ (m : ℕ) (hm : m ≤ n) (s : Fin (k + 1)),
      jointExp μ cfg (fun w b c =>
        if (detKRunAux k (magicianPolicy cfg b c) w m hm).card = s.val then 1 else 0) =
        ENNReal.ofReal (p m s) := by
    intro m
    induction m with
    | zero =>
      intro hm s
      simp only [detKRunAux, Finset.card_empty, p, magicianDist, eq_comm (a := 0)]
      split_ifs <;> simp [jointExp_const]
    | succ m ih =>
      intro hm s
      obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin n, i₀.val = m := ⟨⟨m, hm⟩, rfl⟩
      set u : Fin (k + 1) := ((s.val - 1 : ℕ) : Fin (k + 1))
      have hu : u.val = s.val - 1 := Fin.val_cast_of_lt (by omega)
      conv_lhs =>
        arg 3
        ext w b c
        rw [card_detKRunAux_succ]
        exact ite_card_step s (c i₀) (cfg.acc i₀ (w i₀, b i₀))
      simp_rw [← hu, Fin.cast_val_eq_self]
      rw [jointExp_add,
        jointExp_prefixCard_mul μ cfg i₀ s.val
          (fun v b ci => if s.val < k ∧ ci s = true ∧ cfg.acc i₀ (v, b) = true then 0 else 1),
        jointExp_prefixCard_mul μ cfg i₀ u.val (fun v b ci => if 0 < s.val then
          if u.val < k ∧ ci u = true ∧ cfg.acc i₀ (v, b) = true then 1 else 0 else 0),
        ih, ih, itemExp_ite_compl, hprob]
      have hqx (t : Fin (k + 1)) : 0 ≤ magicianOpenProb k γ (p i₀) t * x i₀ :=
        mul_nonneg (hq _ t).1 (hx0 i₀)
      have hstay : 0 ≤ 1 - magicianOpenProb k γ (p i₀) s * x i₀ :=
        sub_nonneg.mpr ((mul_le_of_le_one_left (hx0 i₀) (hq _ s).2).trans (hx1 i₀))
      rw [show p (i₀.val + 1) s = magicianStep k γ (x i₀) (p i₀) s by
            simp [p, magicianDist, i₀.isLt],
        magicianStep_eq_stay_add_advance]
      by_cases hpos : 0 < s.val
      · simp only [hpos, ite_true, hprob]
        rw [ENNReal.ofReal_add (mul_nonneg ((hp_valid _).1 s) hstay)
            (mul_nonneg ((hp_valid _).1 u) (hqx u)), ENNReal.ofReal_mul ((hp_valid _).1 u),
          ENNReal.ofReal_mul ((hp_valid _).1 s), ENNReal.ofReal_sub _ (hqx s), ENNReal.ofReal_one]
      · simp only [hpos, ite_false, itemExp_const, mul_zero, add_zero]
        rw [ENNReal.ofReal_mul ((hp_valid _).1 s), ENNReal.ofReal_sub _ (hqx s), ENNReal.ofReal_one]
  have hitem_eq (i : Fin n) :
      jointExp μ cfg (fun w b c =>
          if i ∈ detKRun k (magicianPolicy cfg b c) w then (w i : ℝ≥0∞) else 0) =
        ENNReal.ofReal γ *
          ∑' o, withCoin (tieCoin i) (μ i) o * (if acc i o then (o.1 : ℝ≥0∞) else 0) := by
    have hdecomp (w : Fin n → ℝ≥0) (b : Fin n → Bool) (c : Fin n → Fin (k + 1) → Bool) :
        (if i ∈ detKRun k (magicianPolicy cfg b c) w then (w i : ℝ≥0∞) else 0) =
          ∑ s : Fin (k + 1),
            (if (detKRunAux k (magicianPolicy cfg b c) w i.val i.isLt.le).card = s.val then 1
              else 0) *
              (if s.val < k ∧ c i s = true ∧ cfg.acc i (w i, b i) = true then (w i : ℝ≥0∞)
                else 0) := by
      have hle := detKRunAux_card_le k (magicianPolicy cfg b c) w i.val i.isLt.le
      rw [Finset.sum_eq_single
        ((detKRunAux k (magicianPolicy cfg b c) w i.val i.isLt.le).card : Fin (k + 1))]
      · rw [Fin.val_cast_of_lt (Nat.lt_succ_of_le hle)]
        simp [detKRun_eq_detKRunAux, mem_detKRunAux_iff, magicianPolicy]
      · intro t _ ht
        rw [ite_eq_right_iff.mpr fun h => (ht (by rw [h, Fin.cast_val_eq_self])).elim, zero_mul]
      · simp
    simp_rw [hdecomp]
    rw [jointExp_sum, Finset.sum_congr rfl fun s _ => by
      rw [jointExp_prefixCard_mul μ cfg i s.val (fun v b ci =>
          if s.val < k ∧ ci s = true ∧ cfg.acc i (v, b) = true then (v : ℝ≥0∞) else 0),
        hcard_dist, hcoin i s fun o => o.1,
        ← mul_assoc, ← ENNReal.ofReal_mul ((hp_valid _).1 s)],
      ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun s _ =>
        mul_nonneg ((hp_valid _).1 s) (hq _ s).1, magician_openProb_eq hk hx0 hx1 hx_sum]
  have hrand_ge :
      ENNReal.ofReal γ * expectedOpt (uniformMatroid (Fin n) k) μ ≤
        ∑' bc, coinTablePMF cfg bc * expectedDetKWeight k (magicianPolicy cfg bc.1 bc.2) μ := by
    have havg :
        ∑' bc, coinTablePMF cfg bc * expectedDetKWeight k (magicianPolicy cfg bc.1 bc.2) μ =
          ∑ i, jointExp μ cfg (fun w b c =>
            if i ∈ detKRun k (magicianPolicy cfg b c) w then (w i : ℝ≥0∞) else 0) := by
      rw [← jointExp_sum]
      simp only [jointExp, expectedDetKWeight, Finset.sum_ite_mem, Finset.univ_inter,
        ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      exact tsum_congr fun w => tsum_congr fun bc => by ring
    have hopt_eq : expectedOpt (uniformMatroid (Fin n) k) μ =
        ∑ i : Fin n, ∑' w, piFin μ w * (if i ∈ optSubset k w then (w i : ℝ≥0∞) else 0) := by
      rw [expectedOpt, piFintype_eq_map_piFin μ (Equiv.refl (Fin n)), tsum_map_mul,
        ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine tsum_congr fun w => ?_
      rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      simpa using congrArg (fun r : ℝ≥0 => piFin μ w * (r : ℝ≥0∞)) (optSubset_spec k w).2.symm
    rw [havg, hopt_eq, Finset.mul_sum]
    simp_rw [hitem_eq]
    exact Finset.sum_le_sum fun i _ => by gcongr; exact hacc_val i
  obtain ⟨bc, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun bc : (Fin n → Bool) × (Fin n → Fin (k + 1) → Bool) =>
      expectedDetKWeight k (magicianPolicy cfg bc.1 bc.2) μ) Finset.univ_nonempty
  exact ⟨magicianPolicy cfg bc.1 bc.2,
    hrand_ge.trans (tsum_mul_le_of_forall_le _ fun bc' => hmax bc' (Finset.mem_univ bc'))⟩

/-- **Multiple-choice `k`-prophet inequality for arbitrary arrival orders**: for any finite ground
set `E`, capacity `k ≥ 1`, independent nonnegative distributions `μ : E → PMF ℝ≥0`, and arrival
bijection `σ : Fin (Fintype.card E) ≃ E`, there exists a deterministic online `k`-selection policy
in the order `σ` achieving at least `(1 - 1 / √(k + 3)) · expectedOpt (uniformMatroid E k) μ`. -/
theorem exists_multiProphet_bound_perm {E : Type*} [Fintype E] {k : ℕ} (hk : 1 ≤ k)
    (μ : E → PMF ℝ≥0) (σ : Fin (Fintype.card E) ≃ E) :
    ∃ policy : DetKPolicy (Fintype.card E),
      ENNReal.ofReal (magicianGamma k) * expectedOpt (uniformMatroid E k) μ ≤
        expectedDetKWeight k policy (μ ∘ σ) := by
  rw [← expectedOpt_uniformMatroid_comp_equiv σ k μ]
  exact exists_multiProphet_bound hk (μ ∘ σ)

end Cslib.Probability.OptimalStopping.MultiProphet
