/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Core
import CslibFrontier.Foundations.MeasureTheory.Integral.UnitInterval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Full-information secretary problem: asymptotic threshold constant and limit

Establishes the Gilbert–Mosteller asymptotic threshold constant `gmC ≈ 0.804352…` (unique positive
root of `∫_0^1 (e^{c x} - 1) / x dx = 1`) and proves that the optimal full-information win
probability `gmValue n 0` converges to `gilbertMostellerConst = gmLimIntegral gmC`
(`tendsto_gmValue_zero`).

## Main definitions

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmSeries`, `.gmC`: the defining integral
  equation `G(c) = ∫_0^1 (e^{c x} - 1) / x dx` and its unique root `c ≈ 0.804352…`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmLimIntegral`, `.gilbertMostellerConst`:
  the limiting integral `I(c) = ∫_0^1 ∫_0^1 exp(-c v / (1 - v t)) dt dv` and its value at `gmC`.

## Main results

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmSeries_gmC`, `.gmC_mem_Ioo`: existence
  and tight localization `gmC ∈ (0.8043, 0.8044)`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmLimIntegral_anti`: `gmLimIntegral` is
  antitone on `[0, ∞)`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.tendsto_gmValue_zero`:
  `Tendsto (fun n => gmValue n 0) atTop (nhds gilbertMostellerConst)`.

## References

* [J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*][GilbertMosteller1966]
-/

public section

namespace Cslib.Probability.OptimalStopping.FullInfoSecretary

open MeasureTheory Filter Topology
open Cslib.ForMathlib.MeasureTheory (integral_sum_mul_pow)

/-! ### Elementary integral helpers and Gilbert–Mosteller threshold constant `gmC` -/

private theorem integral_zero_one_poly_bracket {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (N : ℕ) (a : ℕ → ℝ) (E : ℝ)
    (hlo : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ m ∈ Finset.range N, a m * t ^ m ≤ f t)
    (hhi : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ (∑ m ∈ Finset.range N, a m * t ^ m) + E * t ^ N) :
    (∑ m ∈ Finset.range N, a m / ((m + 1 : ℕ) : ℝ)) ≤ ∫ t in (0 : ℝ)..1, f t ∧
      ∫ t in (0 : ℝ)..1, f t ≤
        (∑ m ∈ Finset.range N, a m / ((m + 1 : ℕ) : ℝ)) + E / ((N + 1 : ℕ) : ℝ) := by
  have hint_poly : IntervalIntegrable (fun t : ℝ => ∑ m ∈ Finset.range N, a m * t ^ m)
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint_err : IntervalIntegrable (fun t : ℝ => E * t ^ N) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hsum : ∫ t in (0 : ℝ)..1, ∑ m ∈ Finset.range N, a m * t ^ m =
      ∑ m ∈ Finset.range N, a m / ((m + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using integral_sum_mul_pow a N
  refine ⟨?_, ?_⟩
  · rw [← hsum]
    exact intervalIntegral.integral_mono_on zero_le_one hint_poly hf hlo
  · have hle := intervalIntegral.integral_mono_on zero_le_one hf (hint_poly.add hint_err) hhi
    rw [intervalIntegral.integral_add hint_poly hint_err, hsum, intervalIntegral.integral_const_mul,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero N), sub_zero, mul_div_assoc', mul_one]
      at hle
    simpa only [Nat.cast_add, Nat.cast_one] using hle

/-- The singularity-free integrand `∫_{u=0}^1 c · e^{c x u} du`, which equals `(e^{c x} - 1) / x`
for `x ≠ 0` and `c` at `x = 0`. -/
private noncomputable def gmIntegrand (c x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, c * Real.exp (c * x * u)

private theorem gmIntegrand_eq_div {c x : ℝ} (hx : x ≠ 0) :
    gmIntegrand c x = (Real.exp (c * x) - 1) / x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [gmIntegrand]
  · unfold gmIntegrand
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.exp (mul_ne_zero hc hx), integral_exp,
      smul_eq_mul, inv_mul_eq_div, mul_one, mul_zero, Real.exp_zero]
    field_simp [hc, hx]

private theorem gmIntegrand_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ gmIntegrand c x :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => mul_nonneg hc (Real.exp_pos _).le

private theorem gmIntegrand_strictMono_x {c : ℝ} (hc : 0 < c) : StrictMono (gmIntegrand c) := by
  intro x₁ x₂ hx
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun u hu => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le hc.le) hu.1.le)) hc.le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hc⟩

private theorem gmIntegrand_continuous (c : ℝ) : Continuous (gmIntegrand c) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by unfold Function.uncurry; fun_prop) 0 1

/-- The Gilbert–Mosteller equation function `G(c) = ∫_0^1 (e^{c x} - 1) / x dx`. -/
@[expose] noncomputable def gmSeries (c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, c * Real.exp (c * x * u)

private theorem gmSeries_eq (c : ℝ) : gmSeries c = ∫ x in (0 : ℝ)..1, gmIntegrand c x := rfl

private theorem gmSeries_strictMono : StrictMonoOn gmSeries (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  rw [gmSeries_eq, gmSeries_eq]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (gmIntegrand_continuous c₁).continuousOn (gmIntegrand_continuous c₂).continuousOn
    (fun x hx => intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun u : ℝ => c₁ * Real.exp (c₁ * x * u)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun u : ℝ => c₂ * Real.exp (c₂ * x * u)).intervalIntegrable 0 1)
      fun u hu => mul_le_mul hlt.le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlt.le hx.1.le) hu.1))
        (Real.exp_pos _).le hc₂)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (by fun_prop : Continuous fun u : ℝ => c₁ * Real.exp (c₁ * (1 / 2) * u)).continuousOn
        (by fun_prop : Continuous fun u : ℝ => c₂ * Real.exp (c₂ * (1 / 2) * u)).continuousOn
        (fun u hu => mul_le_mul hlt.le (Real.exp_le_exp.mpr (by nlinarith [hu.1]))
          (Real.exp_pos _).le hc₂)
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          mul_lt_mul' hlt.le (Real.exp_lt_exp.mpr (by nlinarith)) (Real.exp_pos _).le
            (lt_of_le_of_lt hc₁ hlt)⟩⟩

private theorem gmSeries_continuous : Continuous gmSeries := by
  change Continuous (fun c => ∫ x in (0 : ℝ)..1, gmIntegrand c x)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

private theorem gmSeries_bounds {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.range N, c ^ (m + 1) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) ≤
      gmSeries c ∧
    gmSeries c ≤
      (∑ m ∈ Finset.range N, c ^ (m + 1) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) +
        c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
          (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ 2) := by
  rw [gmSeries_eq]
  let b : ℕ → ℝ := fun m => c ^ (m + 1) / ((m + 1).factorial : ℝ)
  let F : ℝ := c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
    (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ))
  have hterm (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      (∑ m ∈ Finset.range N, b m * x ^ m) ≤ gmIntegrand c x ∧
        gmIntegrand c x ≤ (∑ m ∈ Finset.range N, b m * x ^ m) + F * x ^ N := by
    let a : ℕ → ℝ := fun m => c ^ (m + 1) * x ^ m / (m.factorial : ℝ)
    let E : ℝ := c ^ (N + 1) * x ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ))
    have hpoly_eq (u : ℝ) : ∑ m ∈ Finset.range N, a m * u ^ m =
        c * ∑ m ∈ Finset.range N, (c * x * u) ^ m / (m.factorial : ℝ) := by
      sum_ring [a, mul_pow, pow_succ]
    have hbr := integral_zero_one_poly_bracket
      ((by fun_prop : Continuous fun u : ℝ => c * Real.exp (c * x * u)).intervalIntegrable 0 1)
      N a E
      (fun u hu => by
        rw [hpoly_eq u]
        exact mul_le_mul_of_nonneg_left
          (Real.sum_le_exp_of_nonneg (mul_nonneg (mul_nonneg hc0 hx.1) hu.1) N) hc0)
      (fun u hu => by
        have hE_eq : E * u ^ N =
            c * ((c * x * u) ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) := by
          simp only [E, mul_pow, pow_succ]
          ring
        rw [hpoly_eq u, hE_eq, ← mul_add]
        have hb := Real.exp_bound' (mul_nonneg (mul_nonneg hc0 hx.1) hu.1)
          (by nlinarith [hx.1, hx.2, hu.1, hu.2, mul_nonneg hc0 hx.1]) hN
        push_cast at hb ⊢
        exact mul_le_mul_of_nonneg_left hb hc0)
    have hsum_eq : ∑ m ∈ Finset.range N, a m / ((m + 1 : ℕ) : ℝ) =
        ∑ m ∈ Finset.range N, b m * x ^ m :=
      Finset.sum_congr rfl fun m _ => by
        simp only [a, b, Nat.factorial_succ, div_div]
        push_cast
        ring
    have herr_eq : E / ((N + 1 : ℕ) : ℝ) = F * x ^ N := by
      simp only [E, F]
      ring
    simpa only [gmIntegrand, hsum_eq, herr_eq] using hbr
  have hbr := integral_zero_one_poly_bracket ((gmIntegrand_continuous c).intervalIntegrable 0 1)
    N b F (fun x hx => (hterm x hx).1) (fun x hx => (hterm x hx).2)
  have hsum_eq : ∑ m ∈ Finset.range N, b m / ((m + 1 : ℕ) : ℝ) =
      ∑ m ∈ Finset.range N, c ^ (m + 1) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun m _ => by
      simp only [b]
      ring
  have herr_eq : F / ((N + 1 : ℕ) : ℝ) =
      c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
        (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    simp only [F]
    ring
  simpa only [hsum_eq, herr_eq] using hbr

private theorem gmSeries_lo_lt_one : gmSeries (8043 / 10000) < 1 := by
  refine lt_of_le_of_lt (gmSeries_bounds (c := 8043 / 10000) (by norm_num) (by norm_num) 8
    (by omega)).2 ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

private theorem one_lt_gmSeries_hi : 1 < gmSeries (8044 / 10000) := by
  refine lt_of_lt_of_le ?_ (gmSeries_bounds (c := 8044 / 10000) (by norm_num) (by norm_num) 8
    (by omega)).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

private theorem exists_gmC : ∃ c ∈ Set.Icc (8043 / 10000 : ℝ) (8044 / 10000), gmSeries c = 1 :=
  intermediate_value_Icc (by norm_num) gmSeries_continuous.continuousOn
    ⟨gmSeries_lo_lt_one.le, one_lt_gmSeries_hi.le⟩

/-- The Gilbert–Mosteller threshold constant `c ≈ 0.804352…`, the unique positive root of
`∫_0^1 (e^{c x} - 1) / x dx = 1`. -/
noncomputable def gmC : ℝ := exists_gmC.choose

theorem gmSeries_gmC : gmSeries gmC = 1 := exists_gmC.choose_spec.2

theorem gmC_mem_Ioo : gmC ∈ Set.Ioo (8043 / 10000 : ℝ) (8044 / 10000) := by
  obtain ⟨hmem, _⟩ := exists_gmC.choose_spec
  refine ⟨lt_of_le_of_ne hmem.1 fun h => ?_, lt_of_le_of_ne hmem.2 fun h => ?_⟩
  · have hlo := gmSeries_lo_lt_one
    rw [h, gmSeries_gmC] at hlo
    exact lt_irrefl _ hlo
  · have hhi := one_lt_gmSeries_hi
    rw [← h, gmSeries_gmC] at hhi
    exact lt_irrefl _ hhi

/-- Positivity of the Gilbert–Mosteller threshold constant `gmC`. -/
theorem gmC_pos : 0 < gmC := lt_trans (by norm_num) gmC_mem_Ioo.1

/-- The limiting win-probability integral `I(c) = ∫_0^1 ∫_0^1 exp(-c v / (1 - v t)) dt dv`. -/
@[expose] noncomputable def gmLimIntegral (c : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    if v * t < 1 then Real.exp (-c * v / (1 - v * t)) else 0

/-- The Gilbert–Mosteller constant `c_GM ≈ 0.580164…`, the limiting optimal win probability in the
full-information secretary problem. -/
@[expose] noncomputable def gilbertMostellerConst : ℝ :=
  gmLimIntegral gmC

/-! ### Asymptotic behavior of `gmThreshold k` and convergence of `gmValue n 0` -/

private theorem gmSum_exp_neg_div (d : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    gmSum k (Real.exp (-d / (k : ℝ))) =
      (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, gmIntegrand d ((j : ℝ) / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by cast_linarith
  unfold gmSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hjpos : (0 : ℝ) < (j : ℝ) := by cast_linarith
  rw [gmIntegrand_eq_div (div_pos hjpos hkpos).ne', ← Real.exp_natCast_mul, ← Real.exp_neg,
    show -((j : ℝ) * (-d / (k : ℝ))) = d * ((j : ℝ) / (k : ℝ)) by ring]
  field_simp [hkpos.ne', hjpos.ne']

private theorem exp_neg_gmC_div_lt_gmThreshold {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-gmC / (k : ℝ)) < gmThreshold k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by cast_linarith
  rw [← (gmSum_strictAntiOn hk).lt_iff_gt (gmThreshold_pos hk) (Real.exp_pos _),
    gmSum_gmThreshold hk, ← gmSeries_gmC, gmSum_exp_neg_div gmC hk, gmSeries_eq,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, add_comm 1]
  have htel := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun i : ℕ => (i : ℝ) / (k : ℝ)) (f := gmIntegrand gmC) (n := k) fun _ _ =>
      (gmIntegrand_continuous gmC).intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_div, div_self hkpos.ne'] at htel
  rw [← htel]
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hk⟩ fun i _ => ?_
  have hlt : (i : ℝ) / (k : ℝ) < ((i + 1 : ℕ) : ℝ) / (k : ℝ) := by
    gcongr
    cast_linarith
  calc ∫ x in ((i : ℝ) / (k : ℝ))..(((i + 1 : ℕ) : ℝ) / (k : ℝ)), gmIntegrand gmC x
      < ∫ _ in ((i : ℝ) / (k : ℝ))..(((i + 1 : ℕ) : ℝ) / (k : ℝ)),
          gmIntegrand gmC (((i + 1 : ℕ) : ℝ) / (k : ℝ)) :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
          (gmIntegrand_continuous gmC).continuousOn continuousOn_const
          (fun _ hx => (gmIntegrand_strictMono_x gmC_pos).monotone hx.2)
          ⟨((i : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / (k : ℝ)) / 2,
            ⟨by linarith, by linarith⟩, gmIntegrand_strictMono_x gmC_pos (by linarith)⟩
    _ = 1 / (k : ℝ) * gmIntegrand gmC (((i + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show ((i + 1 : ℕ) : ℝ) / (k : ℝ) - (i : ℝ) / (k : ℝ) = 1 / (k : ℝ) by
            push_cast
            ring]

private theorem eventually_gmThreshold_lt_exp {c' : ℝ} (hc0 : 0 < c') (hc' : c' < gmC) :
    ∀ᶠ k : ℕ in atTop, gmThreshold k < Real.exp (-c' / (k : ℝ)) := by
  have hgap : 0 < 1 - gmSeries c' := by
    rw [← gmSeries_gmC]
    exact sub_pos.mpr (gmSeries_strictMono hc0.le gmC_pos.le hc')
  obtain ⟨K, hK⟩ := exists_nat_gt (gmIntegrand c' 1 / (1 - gmSeries c'))
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by cast_linarith
  have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left K 1).trans hk
  rw [← (gmSum_strictAntiOn hk1).lt_iff_gt (Real.exp_pos _) (gmThreshold_pos hk1),
    gmSum_gmThreshold hk1, gmSum_exp_neg_div c' hk1]
  conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show k - 1 + 1 = k by omega]
  rw [mul_add, div_self hkpos.ne']
  have hbody : (1 / (k : ℝ)) *
      ∑ j ∈ Finset.Icc 1 (k - 1), gmIntegrand c' ((j : ℝ) / (k : ℝ)) ≤ gmSeries c' := by
    let g (x : ℝ) := gmIntegrand c' (x / (k : ℝ))
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (0 + (k : ℝ))) := fun _ _ _ _ hxy =>
      (gmIntegrand_strictMono_x hc0).monotone (div_le_div_of_nonneg_right hxy hkpos.le)
    have hsum_le := hmono.sum_le_integral
    have hint : ∫ x in (0 : ℝ)..(k : ℝ), g x = (k : ℝ) * gmSeries c' := by
      simp only [g, gmSeries_eq, intervalIntegral.integral_comp_div (gmIntegrand c') hkpos.ne',
        zero_div, div_self hkpos.ne', smul_eq_mul]
    simp only [zero_add, hint] at hsum_le
    rw [← Nat.sub_add_cancel hk1, Finset.sum_range_succ'] at hsum_le
    have hge0 : 0 ≤ g 0 := by simpa [g] using gmIntegrand_nonneg hc0.le 0
    have hsum_eq : ∑ j ∈ Finset.Icc 1 (k - 1), gmIntegrand c' ((j : ℝ) / (k : ℝ)) =
        ∑ i ∈ Finset.range (k - 1), g ↑(i + 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, add_comm 1, g]
    rw [hsum_eq, one_div_mul_eq_div, div_le_iff₀ hkpos]
    simp only [Nat.cast_zero, Nat.sub_add_cancel hk1] at hsum_le
    linarith
  have htail : 1 / (k : ℝ) * gmIntegrand c' 1 < 1 - gmSeries c' := by
    have h1 := (div_lt_iff₀ hgap).mp (lt_of_lt_of_le hK hkK)
    rw [one_div_mul_eq_div, div_lt_iff₀ hkpos]
    linarith
  linarith

private noncomputable def gmKernel (d v t : ℝ) : ℝ :=
  if v * t < 1 then Real.exp (-d * v / (1 - v * t)) else 0

private noncomputable def gmInner (d v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, gmKernel d v t

private theorem gmKernel_nonneg (d v t : ℝ) : 0 ≤ gmKernel d v t := by
  unfold gmKernel
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

private theorem gmKernel_le_one {d : ℝ} (hd : 0 ≤ d) {v t : ℝ} (hv : 0 ≤ v) :
    gmKernel d v t ≤ 1 := by
  unfold gmKernel
  split_ifs with h
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
  · exact zero_le_one

private theorem gmKernel_anti_t {d : ℝ} (hd : 0 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    AntitoneOn (gmKernel d v) (Set.Icc 0 1) := by
  intro t₁ _ t₂ _ hle
  unfold gmKernel
  split_ifs with h1 h2
  · refine Real.exp_le_exp.mpr ((div_le_div_iff₀ (by linarith) (by linarith)).mpr ?_)
    have hden : 1 - v * t₂ ≤ 1 - v * t₁ := by nlinarith
    nlinarith [mul_nonneg hd hv]
  · exact absurd (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hv) h1) h2
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem gmKernel_anti_v {d : ℝ} (hd : 0 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun v => gmKernel d v t) (Set.Icc 0 1) := by
  intro v₁ _ v₂ _ hle
  dsimp only
  unfold gmKernel
  split_ifs with h1 h2
  · refine Real.exp_le_exp.mpr ((div_le_div_iff₀ (by linarith) (by linarith)).mpr ?_)
    have : -d * v₁ * (1 - v₂ * t) - -d * v₂ * (1 - v₁ * t) = d * (v₂ - v₁) := by ring
    nlinarith
  · exact absurd (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) h1) h2
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem gmKernel_intervalIntegrable_t {d : ℝ} (hd : 0 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    IntervalIntegrable (gmKernel d v) volume 0 1 := by
  have h := gmKernel_anti_t hd hv
  rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
  exact h.intervalIntegrable

private theorem gmInner_anti_v {d : ℝ} (hd : 0 ≤ d) : AntitoneOn (gmInner d) (Set.Icc 0 1) :=
  fun _ hv₁ _ hv₂ hle => intervalIntegral.integral_mono_on zero_le_one
    (gmKernel_intervalIntegrable_t hd hv₂.1) (gmKernel_intervalIntegrable_t hd hv₁.1)
    fun _ ht => gmKernel_anti_v hd ht.1 hv₁ hv₂ hle

private theorem gmInner_intervalIntegrable_on {d a b : ℝ} (hd : 0 ≤ d)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (gmInner d) volume a b :=
  ((gmInner_anti_v hd).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- Interval integrability of the inner integral of `gmLimIntegral c` on `[0, 1]`. -/
theorem gmLimIntegral_inner_intervalIntegrable {c : ℝ} (hc : 0 ≤ c) :
    IntervalIntegrable
      (fun v : ℝ => ∫ t in (0 : ℝ)..1,
        if v * t < 1 then Real.exp (-c * v / (1 - v * t)) else 0)
      volume 0 1 :=
  gmInner_intervalIntegrable_on hc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private theorem gmInner_bounds {d : ℝ} (hd : 0 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ gmInner d v ∧ gmInner d v ≤ 1 :=
  ⟨intervalIntegral.integral_nonneg zero_le_one fun _ _ => gmKernel_nonneg d v _,
    (intervalIntegral.integral_mono_on zero_le_one (gmKernel_intervalIntegrable_t hd hv)
      intervalIntegrable_const fun _ _ => gmKernel_le_one hd hv).trans_eq (by simp)⟩

/-- `gmLimIntegral` is antitone on `[0, ∞)`. -/
theorem gmLimIntegral_anti : AntitoneOn gmLimIntegral (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hle
  refine intervalIntegral.integral_mono_on zero_le_one
    (gmLimIntegral_inner_intervalIntegrable hc₂) (gmLimIntegral_inner_intervalIntegrable hc₁)
    fun v hv => intervalIntegral.integral_mono_on zero_le_one
      (gmKernel_intervalIntegrable_t hc₂ hv.1) (gmKernel_intervalIntegrable_t hc₁ hv.1)
      fun t ht => ?_
  split_ifs with h
  · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [hv.1, ht.1]) (by linarith))
  · exact le_rfl

/-- Monotone right-Riemann sum bracket on `[0, 1]` for an antitone function bounded in `[0, 1]`. -/
private theorem antitone_riemann_bounds {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc 0 1))
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) (h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in (0 : ℝ)..1, f x) - 1 / (m : ℝ) ≤
      (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / (m : ℝ)) ∧
    (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / (m : ℝ)) ≤
      ∫ x in (0 : ℝ)..1, f x := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by cast_linarith
  let g (x : ℝ) := f (x / m)
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) (0 + (m : ℝ))) := fun x hx y hy hxy =>
    hf ⟨div_nonneg hx.1 hmpos.le, (div_le_one hmpos).mpr (by simpa only [zero_add] using hx.2)⟩
       ⟨div_nonneg hy.1 hmpos.le, (div_le_one hmpos).mpr (by simpa only [zero_add] using hy.2)⟩
       (div_le_div_of_nonneg_right hxy hmpos.le)
  have hleft := hanti.integral_le_sum
  have hright := hanti.sum_le_integral
  have hint : ∫ x in (0 : ℝ)..(m : ℝ), g x = (m : ℝ) * ∫ x in (0 : ℝ)..1, f x := by
    simp only [g, intervalIntegral.integral_comp_div f hmpos.ne', zero_div, div_self hmpos.ne',
      smul_eq_mul]
  simp only [zero_add, hint] at hleft hright
  have htel := Finset.sum_range_sub (fun i : ℕ => g i) m
  rw [Finset.sum_sub_distrib, Nat.cast_zero,
    show g 0 = f 0 by simp [g], show g m = f 1 by simp [g, hmpos.ne']] at htel
  have hdiff : f 0 - f 1 ≤ 1 := by
    linarith [h1 0 ⟨le_rfl, zero_le_one⟩, h0 1 ⟨zero_le_one, le_rfl⟩]
  change (∫ x in (0 : ℝ)..1, f x) - 1 / (m : ℝ) ≤
      (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, g j ∧
    (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, g j ≤ ∫ x in (0 : ℝ)..1, f x
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1, one_div, ← div_eq_inv_mul]
  refine ⟨(le_div_iff₀ hmpos).mpr ?_,
    (div_le_iff₀ hmpos).mpr (by simpa only [mul_comm] using hright)⟩
  rw [sub_mul, inv_mul_cancel₀ hmpos.ne', mul_comm _ (m : ℝ)]
  linarith

/-- The exponential double sum appearing when replacing `t_k` by `exp (-d / k)` in the exact
formula for `gmValue n 0`. -/
private noncomputable def gmExpSum (d : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ k ∈ Finset.Icc 1 (n - 1),
      ∑ j ∈ Finset.Icc 1 k, Real.exp (-d * ((n - j : ℕ) : ℝ) / (k : ℝ)) / ((n - j : ℕ) : ℝ)

private theorem gmExpSum_bounds {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    gmLimIntegral d - (3 + Real.log (n : ℝ)) / (n : ℝ) ≤ gmExpSum d n ∧
      gmExpSum d n ≤ gmLimIntegral d := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Swap the order of summation: `m = n - j ∈ [1, n - 1]`, then `k ∈ [n - m, n - 1]`.
  have hswap : gmExpSum d n =
      (1 / (n : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (n - 1),
          (1 / (m : ℝ)) *
            ∑ j ∈ Finset.Icc 1 m,
              gmKernel d ((m : ℝ) / (n : ℝ)) ((j : ℝ) / (m : ℝ)) := by
    unfold gmExpSum
    congr 1
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (Finset.Icc 1 (n - 1)) (Finset.Icc 1)
        (fun p => Real.exp (-d * ((n - p.2 : ℕ) : ℝ) / (p.1 : ℝ)) / ((n - p.2 : ℕ) : ℝ)),
      ← Finset.sum_sigma (Finset.Icc 1 (n - 1)) (Finset.Icc 1)
        (fun q => (1 / (q.1 : ℝ)) * gmKernel d ((q.1 : ℝ) / (n : ℝ)) ((q.2 : ℝ) / (q.1 : ℝ)))]
    have hmem (p : Σ _ : ℕ, ℕ) (hp : p ∈ (Finset.Icc 1 (n - 1)).sigma (Finset.Icc 1)) :
        (⟨n - p.2, n - p.1⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.Icc 1 (n - 1)).sigma (Finset.Icc 1) := by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      omega
    have hinv (p : Σ _ : ℕ, ℕ) (hp : p ∈ (Finset.Icc 1 (n - 1)).sigma (Finset.Icc 1)) :
        (⟨n - (n - p.1), n - (n - p.2)⟩ : Σ _ : ℕ, ℕ) = p := by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
    refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ => (⟨n - p.2, n - p.1⟩ : Σ _ : ℕ, ℕ))
      (fun q => ⟨n - q.2, n - q.1⟩) hmem hmem hinv hinv fun ⟨k, j⟩ hp => ?_
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    have hne : (k : ℝ) ≠ 0 ∧ ((n - j : ℕ) : ℝ) ≠ 0 :=
      ⟨by exact_mod_cast (show k ≠ 0 by omega), by exact_mod_cast (show n - j ≠ 0 by omega)⟩
    have hprod : ((n - j : ℕ) : ℝ) / n * (((n - k : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) =
        ((n - k : ℕ) : ℝ) / n := by grind
    have hlt : ((n - k : ℕ) : ℝ) / n < 1 :=
      (div_lt_one hnpos).mpr (by exact_mod_cast (show n - k < n by omega))
    simp only [gmKernel, hprod, hlt, ↓reduceIte]
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    rw [show -d * (((n - j : ℕ) : ℝ) / n) / (1 - ((n - k : ℕ) : ℝ) / n) =
      -d * ((n - j : ℕ) : ℝ) / k by grind]
    ring
  rw [hswap]
  have hinner_bd (m : ℕ) (hm : m ∈ Finset.Icc 1 (n - 1)) :=
    antitone_riemann_bounds (gmKernel_anti_t hd (by positivity : 0 ≤ (m : ℝ) / (n : ℝ)))
      (fun t _ => gmKernel_nonneg d _ t)
      (fun _ _ => gmKernel_le_one hd (by positivity)) (Finset.mem_Icc.mp hm).1
  have houter := antitone_riemann_bounds (gmInner_anti_v hd)
    (fun _ hv => (gmInner_bounds hd hv.1).1) (fun _ hv => (gmInner_bounds hd hv.1).2)
    (m := n) (by omega)
  have hsplit_n : ∑ m ∈ Finset.Icc 1 n, gmInner d ((m : ℝ) / (n : ℝ)) =
      (∑ m ∈ Finset.Icc 1 (n - 1), gmInner d ((m : ℝ) / (n : ℝ))) + gmInner d 1 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      show n - 1 + 1 = n by omega, div_self hnpos.ne']
  rw [hsplit_n, mul_add] at houter
  have hg1 := gmInner_bounds hd zero_le_one
  have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  change (∫ v in (0 : ℝ)..1, gmInner d v) - (3 + Real.log (n : ℝ)) / (n : ℝ) ≤ _ ∧
    _ ≤ ∫ v in (0 : ℝ)..1, gmInner d v
  constructor
  · have hharm : ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (n : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))
        fun _ _ _ => by positivity).trans <| by
          simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
            one_div] using harmonic_le_one_add_log n
    have hsum_lo := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun m hm => (hinner_bd m hm).1) hinv_nn
    rw [Finset.sum_sub_distrib, mul_sub] at hsum_lo
    change 1 / (n : ℝ) * ∑ m ∈ Finset.Icc 1 (n - 1), gmInner d ((m : ℝ) / n) - _ ≤ _ at hsum_lo
    linarith [houter.1, mul_le_mul_of_nonneg_left hharm hinv_nn,
      mul_le_mul_of_nonneg_left hg1.2 hinv_nn,
      show (3 + Real.log (n : ℝ)) / (n : ℝ) =
        1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) * (1 + Real.log (n : ℝ)) by ring]
  · have hsum_hi := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun m hm => (hinner_bd m hm).2) hinv_nn
    change _ ≤ 1 / (n : ℝ) * ∑ m ∈ Finset.Icc 1 (n - 1), gmInner d ((m : ℝ) / n) at hsum_hi
    linarith [houter.2, mul_nonneg hinv_nn hg1.1]

private theorem tendsto_gmExpSum {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (gmExpSum d) atTop (nhds (gmLimIntegral d)) := by
  have hlog : Tendsto (fun n : ℕ => (3 + Real.log (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (3 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp
        tendsto_natCast_atTop_atTop).congr fun n => by simp
    simpa [add_div] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => gmLimIntegral d - (3 + Real.log (n : ℝ)) / (n : ℝ))
    (h := fun _ => gmLimIntegral d)
    (by simpa using tendsto_const_nhds.sub hlog) tendsto_const_nhds
    (by filter_upwards [eventually_ge_atTop 2] with n hn; exact (gmExpSum_bounds hd hn).1)
    (by filter_upwards [eventually_ge_atTop 2] with n hn; exact (gmExpSum_bounds hd hn).2)

private theorem gmLimIntegral_sub_le {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂)
    (hdiff : c₂ - c₁ ≤ 1) :
    gmLimIntegral c₁ - gmLimIntegral c₂ ≤ 2 * Real.sqrt (c₂ - c₁) := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · set δ : ℝ := Real.sqrt (c₂ - c₁)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hδ_le1 : δ ≤ 1 := Real.sqrt_le_one.mpr hdiff
    have hδ_sq : δ ^ 2 = c₂ - c₁ := Real.sq_sqrt (sub_nonneg.mpr hle)
    have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hdI : (1 - δ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hsplit (c : ℝ) (hc : 0 ≤ c) :
        gmLimIntegral c = (∫ v in (0 : ℝ)..(1 - δ), gmInner c v) +
          ∫ v in (1 - δ)..1, gmInner c v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (gmInner_intervalIntegrable_on hc h0I hdI)
        (gmInner_intervalIntegrable_on hc hdI h1I)).symm
    rw [hsplit c₁ hc₁, hsplit c₂ hc₂]
    have htail : (∫ v in (1 - δ)..1, gmInner c₁ v) - (∫ v in (1 - δ)..1, gmInner c₂ v) ≤ δ := by
      have hupper : ∫ v in (1 - δ)..1, gmInner c₁ v ≤ δ :=
        (intervalIntegral.integral_mono_on (by linarith)
          (gmInner_intervalIntegrable_on hc₁ hdI h1I) intervalIntegrable_const
          fun v hv => (gmInner_bounds hc₁ (by linarith [hv.1])).2).trans_eq (by simp)
      have hlower : 0 ≤ ∫ v in (1 - δ)..1, gmInner c₂ v :=
        intervalIntegral.integral_nonneg (by linarith) fun v hv =>
          (gmInner_bounds hc₂ (by linarith [hv.1])).1
      linarith
    have hmain : (∫ v in (0 : ℝ)..(1 - δ), gmInner c₁ v) -
        (∫ v in (0 : ℝ)..(1 - δ), gmInner c₂ v) ≤ δ := by
      have hint1 := gmInner_intervalIntegrable_on hc₁ h0I hdI
      have hint2 := gmInner_intervalIntegrable_on hc₂ h0I hdI
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine (intervalIntegral.integral_mono_on (by linarith) (hint1.sub hint2)
        (intervalIntegrable_const (c := δ)) fun v hv => ?_).trans (by simp; nlinarith)
      unfold gmInner
      rw [← intervalIntegral.integral_sub (gmKernel_intervalIntegrable_t hc₁ hv.1)
        (gmKernel_intervalIntegrable_t hc₂ hv.1)]
      refine (intervalIntegral.integral_mono_on zero_le_one
        ((gmKernel_intervalIntegrable_t hc₁ hv.1).sub (gmKernel_intervalIntegrable_t hc₂ hv.1))
        (intervalIntegrable_const (c := δ)) fun t ht => ?_).trans_eq (by simp)
      have hvt : v * t ≤ 1 - δ := (mul_le_of_le_one_right hv.1 ht.2).trans hv.2
      have hlt1 : v * t < 1 := by linarith
      unfold gmKernel
      simp only [hlt1, ↓reduceIte]
      set u := v / (1 - v * t)
      have hu_nn : 0 ≤ u := div_nonneg hv.1 (by linarith)
      have hu_le : u ≤ 1 / δ := (div_le_div_iff₀ (by linarith) hδ_pos).mpr (by nlinarith [hv.2])
      have hexp_diff : Real.exp (-c₁ * u) - Real.exp (-c₂ * u) ≤ (c₂ - c₁) * u := by
        have hfac : Real.exp (-c₁ * u) - Real.exp (-c₂ * u) =
            Real.exp (-c₁ * u) * (1 - Real.exp (-(c₂ - c₁) * u)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]
          congr 2
          ring
        rw [hfac]
        have h1 : Real.exp (-c₁ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h2 : 1 - Real.exp (-(c₂ - c₁) * u) ≤ (c₂ - c₁) * u := by
          linarith [Real.add_one_le_exp (-(c₂ - c₁) * u)]
        have h3 : 0 ≤ 1 - Real.exp (-(c₂ - c₁) * u) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        nlinarith
      rw [show -c₁ * v / (1 - v * t) = -c₁ * u by ring,
        show -c₂ * v / (1 - v * t) = -c₂ * u by ring]
      calc Real.exp (-c₁ * u) - Real.exp (-c₂ * u)
          ≤ (c₂ - c₁) * u := hexp_diff
        _ ≤ (c₂ - c₁) * (1 / δ) := mul_le_mul_of_nonneg_left hu_le (by linarith)
        _ = δ := by
            rw [← hδ_sq]
            field_simp [hδ_pos.ne']
    linarith

/-- **Gilbert–Mosteller asymptotic limit** ([GilbertMosteller1966]): as `n → ∞`, the optimal
full-information win probability `gmValue n 0` converges to `gilbertMostellerConst`. -/
theorem tendsto_gmValue_zero :
    Tendsto (fun n : ℕ => gmValue n 0) atTop (nhds gilbertMostellerConst) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp_pow (d : ℝ) (k m : ℕ) :
      Real.exp (-d * (m : ℝ) / (k : ℝ)) = Real.exp (-d / (k : ℝ)) ^ m := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  -- Lower bound: `gmValue n 0 ≥ gmExpSum gmC n` for all `n ≥ 1`.
  have hlo : ∀ᶠ n : ℕ in atTop, gilbertMostellerConst - ε < gmValue n 0 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_gmExpSum gmC_pos.le) ε hε
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hN n ((le_max_left N 1).trans hn))
    have hsum : gmExpSum gmC n ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1),
        ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j _ =>
        div_le_div_of_nonneg_right (by
          rw [hexp_pow]
          exact pow_le_pow_left₀ (Real.exp_pos _).le
            (exp_neg_gmC_div_lt_gmThreshold (Finset.mem_Icc.mp hk).1).le _) (by positivity))
        (by positivity)
    rw [gmValue_zero_eq_sum hn1]
    unfold gilbertMostellerConst
    linarith [hdist.1, show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  -- Upper bound: pick `c' < gmC` so `gmLimIntegral c' ≤ gilbertMostellerConst + ε / 3`.
  let δ : ℝ := min (gmC / 2) (min 1 ((ε / 6) ^ 2))
  have hδ_pos : 0 < δ := lt_min (by linarith [gmC_pos]) (lt_min zero_lt_one (by positivity))
  let c' : ℝ := gmC - δ
  have hc'_pos : 0 < c' := by linarith [min_le_left (gmC / 2) (min 1 ((ε / 6) ^ 2)), gmC_pos]
  have hlim_close : gmLimIntegral c' ≤ gilbertMostellerConst + ε / 3 := by
    have hbd := gmLimIntegral_sub_le hc'_pos.le (by linarith)
      (by linarith [(min_le_right (gmC / 2) (min 1 ((ε / 6) ^ 2))).trans (min_le_left _ _)])
    have hsqrt : Real.sqrt (gmC - c') ≤ ε / 6 :=
      (Real.sqrt_le_sqrt (by linarith [(min_le_right (gmC / 2)
        (min 1 ((ε / 6) ^ 2))).trans (min_le_right _ _)])).trans_eq (Real.sqrt_sq (by positivity))
    unfold gilbertMostellerConst
    linarith
  have hhi : ∀ᶠ n : ℕ in atTop, gmValue n 0 < gilbertMostellerConst + ε := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_gmThreshold_lt_exp hc'_pos (by linarith))
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 + (K : ℝ) ^ 2) / (ε / 3))
    filter_upwards [eventually_ge_atTop (max (2 * K + 2) (M + K + 2))] with n hn
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by cast_linarith
    have hnk_pos : (0 : ℝ) < ((n - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - K by omega)
    rw [gmValue_zero_eq_sum hn1,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n - 1)) (· < K), mul_add]
    have hhead : (1 / (n : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (· < K),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) ≤
        (K : ℝ) ^ 2 / ((n - K : ℕ) : ℝ) := by
      have hcard : ((Finset.Icc 1 (n - 1)).filter (· < K)).card ≤ K :=
        (Finset.card_le_card fun _ hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans_eq
          (Finset.card_range K)
      have hsum : ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (· < K),
          ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) ≤
          ((Finset.Icc 1 (n - 1)).filter (· < K)).card • ((K : ℝ) / ((n - K : ℕ) : ℝ)) :=
        Finset.sum_le_card_nsmul _ _ _ fun k hk =>
          (Finset.sum_le_card_nsmul _ _ (1 / ((n - K : ℕ) : ℝ)) fun j hj =>
            (div_le_div_of_nonneg_right
              (pow_le_one₀ (gmThreshold_nonneg k) (gmThreshold_lt_one k).le)
              (Nat.cast_nonneg _)).trans
              (one_div_le_one_div_of_le hnk_pos (by
                have := (Finset.mem_filter.mp hk).2
                have := (Finset.mem_Icc.mp hj).2
                exact_mod_cast (show n - K ≤ n - j by omega)))).trans (by
            rw [Nat.card_Icc, nsmul_eq_mul, mul_one_div, Nat.add_sub_cancel]
            exact div_le_div_of_nonneg_right
              (by exact_mod_cast (Finset.mem_filter.mp hk).2.le) hnk_pos.le)
      have hle := mul_le_mul
        (show (1 : ℝ) / (n : ℝ) ≤ 1 from (div_le_one hnpos).mpr (by cast_linarith)) hsum
        (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ =>
          div_nonneg (pow_nonneg (gmThreshold_nonneg k) _) (by positivity)) zero_le_one
      rw [one_mul, nsmul_eq_mul] at hle
      calc _ ≤ (K : ℝ) * ((K : ℝ) / ((n - K : ℕ) : ℝ)) := hle.trans (by gcongr)
        _ = _ := by ring
    have htail : (1 / (n : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => ¬ k < K),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) ≤
        gmLimIntegral c' :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
        Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (by
          rw [hexp_pow]
          exact pow_le_pow_left₀ (gmThreshold_nonneg k)
            (hK k (not_lt.mp (Finset.mem_filter.mp hk).2)).le _) (by positivity))
        (by positivity)).trans <|
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => div_nonneg (Real.exp_pos _).le (by positivity))
        (by positivity)).trans (gmExpSum_bounds hc'_pos.le (by omega)).2
    have h2 : (1 + (K : ℝ) ^ 2) / ((n - K : ℕ) : ℝ) < ε / 3 :=
      (div_lt_iff₀ hnk_pos).mpr <| by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 3)).mp
          (hM.trans (show (M : ℝ) < ((n - K : ℕ) : ℝ) by exact_mod_cast (show M < n - K by omega)))
        linarith
    linarith [one_div_le_one_div_of_le hnk_pos (by exact_mod_cast Nat.sub_le n K :
        ((n - K : ℕ) : ℝ) ≤ (n : ℝ)),
      show 1 / ((n - K : ℕ) : ℝ) + (K : ℝ) ^ 2 / ((n - K : ℕ) : ℝ) =
        (1 + (K : ℝ) ^ 2) / ((n - K : ℕ) : ℝ) by ring]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.and hhi)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN n hn).1], by linarith [(hN n hn).2]⟩

end Cslib.Probability.OptimalStopping.FullInfoSecretary
