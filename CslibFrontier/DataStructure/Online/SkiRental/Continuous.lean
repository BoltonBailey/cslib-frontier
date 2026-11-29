/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Continuous-time randomized ski rental: exact `e/(e-1)` competitiveness, tight

This file formalizes the continuous-time ski-rental problem with purchase price `B > 0` and unit
rental rate, following [Karlin, Manasse, McGeoch, and Owicki, *Competitive randomized algorithms
for nonuniform problems*][KarlinManasseMcGeochOwicki1994] and [Borodin and El-Yaniv, *Online
Computation and Competitive Analysis*][BorodinElYaniv1998].

A deterministic strategy chooses a buy time `t ≥ 0`: on ski duration `x ≥ 0`, it rents at unit rate
until stopping if `x < t` (paying `x`), and rents up to time `t` then buys if `t ≤ x` (paying
`t + B`, `continuousCost`). At the boundary `x = t`, the skier buys and pays `t + B`. The offline
optimum is `continuousOpt B x = min x B` (`continuousOpt_le_continuousCost`,
`exists_continuousCost_eq_continuousOpt`). The deterministic break-even strategy `t = B` is
`2`-competitive (`continuousCost_breakEven_le`), with equality at `x = B`.

**Upper bound.** Drawing the buy time `t ∈ [0, B]` from the Karlin–Manasse–McGeoch–Owicki density
`buyDensity B t = exp (t / B) / (B * (e - 1))` yields a probability measure `buyMeasure B` on
`[0, B]` (`integral_buyDensity`, `isProbabilityMeasure_buyMeasure`, `buyMeasure_Iio_zero`) whose
expected cost on every ski duration `x ≥ 0` is **exact**:
`∫ t in 0..B, buyDensity B t * continuousCost B t x = (e / (e - 1)) * min x B`
(`integral_buyDensity_mul_continuousCost`, and as measure integrals
`lintegral_buyMeasure_continuousCost`, `integral_buyMeasure_continuousCost`).

**Lower bound.** Every Borel probability measure `μ` on `[0, ∞)` (`μ (Set.Iio 0) = 0`) has
competitive ratio at least `e / (e - 1)` against an oblivious adversary, stated both via Lebesgue
`lintegral` (`exp_div_exp_sub_one_le_of_continuous_competitive`) and via real Bochner integration
(`exp_div_exp_sub_one_le_of_continuous_competitive_real`; integrability of `continuousCost B · x`
holds automatically for every finite measure on `[0, ∞)` by `integrable_continuousCost`). The proof
applies Tonelli's theorem (`lintegral_lintegral_swap`) against the continuous adversary
distribution `advMeasure B` with density `(1 / B) * exp (-x / B)` on `[0, B]` plus a point mass
`exp (-1)` at `2 * B`: every buy time `t ≥ 0` incurs expected cost at least `B`
(`le_lintegral_advMeasure_continuousCost`), while the expected offline optimum is
`B * (1 - exp (-1))` (`lintegral_advMeasure_continuousOpt`).

## Main definitions

* `SkiRental.continuousCost`: continuous-time ski-rental cost `if x < t then x else t + B`.
* `SkiRental.continuousOpt`: offline optimum `min x B`.
* `SkiRental.buyDensity`, `SkiRental.buyMeasure`: the optimal buy-time density and probability
  measure on `[0, B]`.
* `SkiRental.advMeasure`: the matching oblivious adversary distribution on `[0, ∞)`.

## Main results

* `continuousOpt_le_continuousCost`, `exists_continuousCost_eq_continuousOpt`: `min x B` is the
  offline optimum over all buy times `t ≥ 0`.
* `continuousCost_breakEven_le`: deterministic break-even (`t = B`) is `2`-competitive.
* `integrable_continuousCost`: `continuousCost B · x` is integrable under every finite measure on
  `[0, ∞)`.
* `integral_buyDensity`, `isProbabilityMeasure_buyMeasure`, `buyMeasure_Iio_zero`: `buyMeasure B`
  is a probability measure supported on `[0, ∞)`.
* `integral_buyDensity_mul_continuousCost`, `lintegral_buyMeasure_continuousCost`,
  `integral_buyMeasure_continuousCost`: the exact `e/(e-1)` upper bound.
* `isProbabilityMeasure_advMeasure`, `advMeasure_Iio_zero`, `lintegral_advMeasure_continuousOpt`,
  `le_lintegral_advMeasure_continuousCost`: properties of the continuous Yao adversary.
* `exp_div_exp_sub_one_le_of_continuous_competitive`,
  `exp_div_exp_sub_one_le_of_continuous_competitive_real`: the matching `e/(e-1)` lower bound for
  arbitrary probability measures on `[0, ∞)`.

## References

* [A. R. Karlin, M. S. Manasse, L. A. McGeoch, and S. Owicki, *Competitive randomized algorithms
  for nonuniform problems*][KarlinManasseMcGeochOwicki1994]
* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Cslib.DataStructure.Online.SkiRental

/-! ### Continuous-time cost and offline optimum -/

/-- Continuous-time ski-rental cost with purchase price `B`, buy time `t`, and ski duration `x`:
if skiing stops strictly before `t` (`x < t`) the skier pays only rent `x`; otherwise (`t ≤ x`)
the skier rents until `t` and buys at cost `B`, paying `t + B`. At the boundary `x = t`, the skier
buys and pays `t + B`. -/
@[expose]
noncomputable def continuousCost (B t x : ℝ) : ℝ :=
  if x < t then x else t + B

/-- Offline optimal continuous-time ski-rental cost for purchase price `B` and duration `x`:
rent for `x` if `x ≤ B`, or buy immediately at `t = 0` for `B` if `B ≤ x`. -/
abbrev continuousOpt (B x : ℝ) : ℝ :=
  min x B

/-- Continuous-time ski-rental cost is nonnegative whenever `B`, `t`, and `x` are nonnegative. -/
theorem continuousCost_nonneg {B t x : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ continuousCost B t x := by
  unfold continuousCost
  split_ifs <;> linarith

/-- Every buy time `t ≥ 0` costs at least `continuousOpt B x = min x B`. -/
theorem continuousOpt_le_continuousCost {B t x : ℝ} (ht : 0 ≤ t) :
    continuousOpt B x ≤ continuousCost B t x := by
  unfold continuousCost
  split_ifs
  · exact min_le_left x B
  · exact (min_le_right x B).trans (by linarith)

/-- The offline optimum `continuousOpt B x` is attained by some buy time `t ≥ 0`. -/
theorem exists_continuousCost_eq_continuousOpt {B x : ℝ} (hx : 0 ≤ x) :
    ∃ t ≥ 0, continuousCost B t x = continuousOpt B x := by
  by_cases h : x ≤ B
  · refine ⟨x + 1, by linarith, ?_⟩
    simp only [continuousCost, lt_add_one, ↓reduceIte, continuousOpt, min_eq_left h]
  · refine ⟨0, le_rfl, ?_⟩
    simp only [continuousCost, not_lt.mpr hx, ↓reduceIte, zero_add, continuousOpt,
      min_eq_right (le_of_not_ge h)]

/-- Deterministic break-even (`t = B`) is `2`-competitive for continuous-time ski rental, with
equality at `x = B`. -/
theorem continuousCost_breakEven_le {B x : ℝ} (hx : 0 ≤ x) :
    continuousCost B B x ≤ 2 * continuousOpt B x := by
  unfold continuousCost continuousOpt
  split_ifs with h
  · rw [min_eq_left h.le]
    linarith
  · rw [min_eq_right (le_of_not_gt h)]
    linarith

/-! ### Calculus and measure helpers -/

private theorem hasDerivAt_exp_div {B : ℝ} (hB : B ≠ 0) (t : ℝ) :
    HasDerivAt (fun u => Real.exp (u / B)) (Real.exp (t / B) / B) t := by
  exact (((hasDerivAt_id t).div_const B).exp).congr_deriv (by dsimp; field_simp)

private theorem hasDerivAt_neg_exp_neg_div {B : ℝ} (hB : B ≠ 0) (x : ℝ) :
    HasDerivAt (fun u => -Real.exp (-u / B)) (Real.exp (-x / B) / B) x := by
  exact (((hasDerivAt_id x).neg.div_const B).exp.neg).congr_deriv (by dsimp; field_simp)

private theorem hasDerivAt_neg_add_mul_exp_neg_div {B : ℝ} (hB : B ≠ 0) (x : ℝ) :
    HasDerivAt (fun u => -(u + B) * Real.exp (-u / B)) (Real.exp (-x / B) / B * x) x := by
  have h1 : HasDerivAt (fun u => -(u + B)) (-1) x := ((hasDerivAt_id x).add_const B).neg
  have h2 : HasDerivAt (fun u => Real.exp (-u / B)) (Real.exp (-x / B) * (-1 / B)) x :=
    ((hasDerivAt_id x).neg.div_const B).exp
  exact (h1.mul h2).congr_deriv (by field_simp; ring)

private theorem measurable_continuousCost_prod (B : ℝ) :
    Measurable (fun p : ℝ × ℝ => continuousCost B p.1 p.2) :=
  Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
    measurable_snd (measurable_fst.add_const B)

private theorem measurable_continuousCost_left (B x : ℝ) :
    Measurable (fun t : ℝ => continuousCost B t x) :=
  (measurable_continuousCost_prod B).comp (measurable_id.prodMk measurable_const)

private theorem measurable_continuousCost_right (B t : ℝ) :
    Measurable (fun x : ℝ => continuousCost B t x) :=
  (measurable_continuousCost_prod B).comp (measurable_const.prodMk measurable_id)

private theorem volume_ae_ne (c : ℝ) : ∀ᵐ u ∂volume, u ≠ c := by
  rw [ae_iff]
  simp only [Classical.not_not]
  exact measure_singleton c

private theorem ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ t ∂μ, 0 ≤ t := by
  rw [ae_iff]
  simp only [not_le]
  exact hμ

private theorem intervalIntegral_split {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∫ u in a..b, f u = (∫ u in a..c, f u) + ∫ u in c..b, f u :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (.inl ⟨hac, hcb⟩))))
    (hf.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (.inl ⟨hac, hcb⟩))))).symm

private theorem intervalIntegrable_ite_lt {a b c : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun u => if u < c then f u else g u) volume a b := by
  by_cases hac : c ≤ a
  · refine (hg.intervalIntegrable a b).congr fun u hu => ?_
    rw [uIoc_of_le hab] at hu
    simp only [not_lt.mpr (hac.trans hu.1.le), ↓reduceIte]
  · have hac' : a < c := lt_of_not_ge hac
    by_cases hcb : c ≤ b
    · have h1 : IntervalIntegrable (fun u => if u < c then f u else g u) volume a c := by
        refine (hf.intervalIntegrable a c).congr_ae ?_
        filter_upwards [ae_restrict_of_ae (volume_ae_ne c),
          ae_restrict_mem measurableSet_uIoc] with u huc hu
        rw [uIoc_of_le hac'.le] at hu
        simp only [lt_of_le_of_ne hu.2 huc, ↓reduceIte]
      have h2 : IntervalIntegrable (fun u => if u < c then f u else g u) volume c b := by
        refine (hg.intervalIntegrable c b).congr fun u hu => ?_
        rw [uIoc_of_le hcb] at hu
        simp only [not_lt.mpr hu.1.le, ↓reduceIte]
      exact h1.trans h2
    · refine (hf.intervalIntegrable a b).congr fun u hu => ?_
      rw [uIoc_of_le hab] at hu
      simp only [lt_of_le_of_lt hu.2 (lt_of_not_ge hcb), ↓reduceIte]

private theorem lintegral_withDensity_Icc_eq_ofReal_intervalIntegral {B : ℝ} (hB : 0 ≤ B)
    {d f : ℝ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ t, 0 ≤ d t)
    (hf_meas : Measurable f) (hf_nn : ∀ t ∈ Set.Ioc 0 B, 0 ≤ f t)
    (hint : IntervalIntegrable (fun t => d t * f t) volume 0 B) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂((volume.restrict (Set.Icc 0 B)).withDensity
      (fun t => ENNReal.ofReal (d t))) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..B, d t * f t) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hd_meas.ennreal_ofReal hf_meas.ennreal_ofReal]
  simp_rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hd_nn _)]
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 B)] fun t => d t * f t :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => mul_nonneg (hd_nn t) (hf_nn t ht)
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hB]

/-! ### Optimal continuous randomized strategy -/

/-- The Karlin–Manasse–McGeoch–Owicki buy-time density `exp (t / B) / (B * (e - 1))` on `[0, B]`.
-/
@[expose]
noncomputable def buyDensity (B t : ℝ) : ℝ :=
  Real.exp (t / B) / (B * (Real.exp 1 - 1))

/-- `buyDensity B` is strictly positive everywhere whenever `0 < B`. -/
theorem buyDensity_pos {B : ℝ} (hB : 0 < B) (t : ℝ) : 0 < buyDensity B t :=
  div_pos (Real.exp_pos _) (mul_pos hB (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)))

private theorem continuous_buyDensity (B : ℝ) : Continuous (buyDensity B) := by
  unfold buyDensity
  fun_prop

private theorem integral_buyDensity_interval {B : ℝ} (hB : 0 < B) (a b : ℝ) :
    ∫ t in a..b, buyDensity B t =
      (Real.exp (b / B) - Real.exp (a / B)) / (Real.exp 1 - 1) := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun u => Real.exp (u / B) / (Real.exp 1 - 1)) (buyDensity B t) t := by
    intro t _
    convert (hasDerivAt_exp_div hB.ne' t).div_const (Real.exp 1 - 1) using 1
    rw [buyDensity, div_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_buyDensity B).intervalIntegrable a b), sub_div]

/-- `buyDensity B` integrates to `1` over `[0, B]`. -/
theorem integral_buyDensity {B : ℝ} (hB : 0 < B) :
    ∫ t in (0 : ℝ)..B, buyDensity B t = 1 := by
  rw [integral_buyDensity_interval hB, div_self hB.ne', zero_div, Real.exp_zero,
    div_self (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)).ne']

private theorem integral_buyDensity_mul_add {B : ℝ} (hB : 0 < B) (a : ℝ) :
    ∫ t in (0 : ℝ)..a, buyDensity B t * (t + B) =
      a * Real.exp (a / B) / (Real.exp 1 - 1) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun u => u * Real.exp (u / B) / (Real.exp 1 - 1))
        (buyDensity B t * (t + B)) t := by
    intro t _
    have hmul := (hasDerivAt_id t).mul (hasDerivAt_exp_div hB.ne' t)
    refine (hmul.div_const (Real.exp 1 - 1)).congr_deriv ?_
    have hBne : B ≠ 0 := hB.ne'
    have hene : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)).ne'
    unfold buyDensity
    dsimp
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => buyDensity B t * (t + B)) volume 0 a :=
    ((continuous_buyDensity B).mul (continuous_id.add continuous_const)).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_mul, zero_div, sub_zero]

private theorem intervalIntegrable_buyDensity_mul_continuousCost {B x : ℝ} (hB : 0 < B) :
    IntervalIntegrable (fun t => buyDensity B t * continuousCost B t x) volume 0 B := by
  have hf : Continuous (fun t => buyDensity B t * (t + B)) :=
    (continuous_buyDensity B).mul (continuous_id.add continuous_const)
  have hg : Continuous (fun t => buyDensity B t * x) :=
    (continuous_buyDensity B).mul continuous_const
  refine (intervalIntegrable_ite_lt (c := x) hB.le hf hg).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (volume_ae_ne x)] with t htx
  unfold continuousCost
  rcases lt_or_gt_of_ne htx with hlt | hgt
  · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]
  · simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte]

/-- **Continuous-time upper bound** ([KarlinManasseMcGeochOwicki1994]; [BorodinElYaniv1998]):
for every purchase price `B > 0` and ski duration `x ≥ 0`, the expected cost under `buyDensity B`
on `[0, B]` is **exact**: `(e / (e - 1)) * min x B`. -/
theorem integral_buyDensity_mul_continuousCost {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..B, buyDensity B t * continuousCost B t x =
      (Real.exp 1 / (Real.exp 1 - 1)) * continuousOpt B x := by
  by_cases hxB : x ≤ B
  · rw [intervalIntegral_split hx hxB (intervalIntegrable_buyDensity_mul_continuousCost hB)]
    have hleft : ∫ t in (0 : ℝ)..x, buyDensity B t * continuousCost B t x =
        x * Real.exp (x / B) / (Real.exp 1 - 1) := by
      rw [← integral_buyDensity_mul_add hB x]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx] at ht
      simp only [continuousCost, not_lt.mpr ht.2, ↓reduceIte]
    have hright : ∫ t in x..B, buyDensity B t * continuousCost B t x =
        x * ((Real.exp 1 - Real.exp (x / B)) / (Real.exp 1 - 1)) := by
      have hcongr : ∫ t in x..B, buyDensity B t * continuousCost B t x =
          ∫ t in x..B, buyDensity B t * x := by
        rw [intervalIntegral.integral_of_le hxB, intervalIntegral.integral_of_le hxB]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        simp only [continuousCost, ht.1, ↓reduceIte]
      rw [hcongr, intervalIntegral.integral_mul_const, integral_buyDensity_interval hB,
        div_self hB.ne', mul_comm]
    rw [hleft, hright, continuousOpt, min_eq_left hxB]
    ring
  · have hB_le : B ≤ x := le_of_not_ge hxB
    have hcongr : ∫ t in (0 : ℝ)..B, buyDensity B t * continuousCost B t x =
        ∫ t in (0 : ℝ)..B, buyDensity B t * (t + B) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hB.le] at ht
      simp only [continuousCost, not_lt.mpr (ht.2.trans hB_le), ↓reduceIte]
    rw [hcongr, integral_buyDensity_mul_add hB B, div_self hB.ne', continuousOpt,
      min_eq_right hB_le]
    ring

/-- The Karlin–Manasse–McGeoch–Owicki buy-time probability measure on `[0, B]`, defined by
density `buyDensity B` with respect to Lebesgue measure restricted to `[0, B]`. -/
noncomputable def buyMeasure (B : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 B)).withDensity (fun t => ENNReal.ofReal (buyDensity B t))

/-- `buyMeasure B` is a probability measure whenever `0 < B`. -/
theorem isProbabilityMeasure_buyMeasure {B : ℝ} (hB : 0 < B) :
    IsProbabilityMeasure (buyMeasure B) := by
  rw [isProbabilityMeasure_iff, buyMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← setLIntegral_congr Ioc_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_buyDensity B).integrableOn_Ioc)
      (Filter.Eventually.of_forall fun t => (buyDensity_pos hB t).le),
    ← intervalIntegral.integral_of_le hB.le, integral_buyDensity hB, ENNReal.ofReal_one]

/-- `buyMeasure B` is supported on `[0, ∞)` (it assigns measure `0` to `(-∞, 0)`). -/
theorem buyMeasure_Iio_zero (B : ℝ) : buyMeasure B (Set.Iio 0) = 0 := by
  rw [buyMeasure, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have hdisj : Set.Iio (0 : ℝ) ∩ Set.Icc 0 B = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1)
  rw [hdisj, Measure.restrict_empty, lintegral_zero_measure]

/-- For every fixed `B` and `x`, `t ↦ continuousCost B t x` is bounded by `|x| + |B|` on `[0, ∞)`,
so it is integrable under every finite measure `μ` supported on `[0, ∞)`. -/
theorem integrable_continuousCost {B : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (x : ℝ) :
    Integrable (fun t => continuousCost B t x) μ := by
  refine Integrable.of_bound (measurable_continuousCost_left B x).aestronglyMeasurable
    (|x| + |B|) ((ae_nonneg_of_Iio_zero hμ).mono fun t ht => ?_)
  rw [Real.norm_eq_abs, continuousCost]
  split_ifs with h
  · linarith [abs_nonneg B]
  · have htx : t ≤ x := le_of_not_gt h
    have hx0 : 0 ≤ x := ht.trans htx
    calc |t + B| ≤ |t| + |B| := abs_add_le t B
      _ = t + |B| := by rw [abs_of_nonneg ht]
      _ ≤ x + |B| := by linarith
      _ = |x| + |B| := by rw [abs_of_nonneg hx0]

/-- Exact expected cost of `buyMeasure B` as an extended-real Lebesgue integral. -/
theorem lintegral_buyMeasure_continuousCost {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) :
    ∫⁻ t, ENNReal.ofReal (continuousCost B t x) ∂(buyMeasure B) =
      ENNReal.ofReal ((Real.exp 1 / (Real.exp 1 - 1)) * continuousOpt B x) := by
  rw [buyMeasure, lintegral_withDensity_Icc_eq_ofReal_intervalIntegral hB.le
    (continuous_buyDensity B).measurable (fun t => (buyDensity_pos hB t).le)
    (measurable_continuousCost_left B x)
    (fun t ht => continuousCost_nonneg hB.le ht.1.le hx)
    (intervalIntegrable_buyDensity_mul_continuousCost hB),
    integral_buyDensity_mul_continuousCost hB hx]

/-- Exact expected cost of `buyMeasure B` as a real Bochner integral. -/
theorem integral_buyMeasure_continuousCost {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) :
    ∫ t, continuousCost B t x ∂(buyMeasure B) =
      (Real.exp 1 / (Real.exp 1 - 1)) * continuousOpt B x := by
  have : IsProbabilityMeasure (buyMeasure B) := isProbabilityMeasure_buyMeasure hB
  have hnn : 0 ≤ᵐ[buyMeasure B] fun t => continuousCost B t x :=
    (ae_nonneg_of_Iio_zero (buyMeasure_Iio_zero B)).mono fun t ht =>
      continuousCost_nonneg hB.le ht hx
  have hof := ofReal_integral_eq_lintegral_ofReal
    (integrable_continuousCost (buyMeasure_Iio_zero B) x) hnn
  rw [lintegral_buyMeasure_continuousCost hB hx] at hof
  have hrhs_nn : 0 ≤ (Real.exp 1 / (Real.exp 1 - 1)) * continuousOpt B x :=
    mul_nonneg (div_nonneg (Real.exp_pos 1).le
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)).le) (le_min hx hB.le)
  have hlhs_nn : 0 ≤ ∫ t, continuousCost B t x ∂(buyMeasure B) := integral_nonneg_of_ae hnn
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hof

/-! ### Matching continuous Yao adversary and lower bound -/

/-- Continuous adversary density `(1 / B) * exp (-x / B)` on `[0, B]`. -/
private noncomputable def advDensity (B x : ℝ) : ℝ :=
  Real.exp (-x / B) / B

private theorem advDensity_nonneg {B : ℝ} (hB : 0 < B) (x : ℝ) : 0 ≤ advDensity B x :=
  div_nonneg (Real.exp_pos _).le hB.le

private theorem continuous_advDensity (B : ℝ) : Continuous (advDensity B) := by
  unfold advDensity
  fun_prop

private theorem integral_advDensity_interval {B : ℝ} (hB : 0 < B) (a b : ℝ) :
    ∫ x in a..b, advDensity B x = Real.exp (-a / B) - Real.exp (-b / B) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun u => -Real.exp (-u / B)) (advDensity B x) x := fun x _ =>
    hasDerivAt_neg_exp_neg_div hB.ne' x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_advDensity B).intervalIntegrable a b)]
  ring

private theorem integral_advDensity_mul_id {B : ℝ} (hB : 0 < B) (a : ℝ) :
    ∫ x in (0 : ℝ)..a, advDensity B x * x = B - (a + B) * Real.exp (-a / B) := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun u => -(u + B) * Real.exp (-u / B)) (advDensity B x * x) x := fun x _ =>
    hasDerivAt_neg_add_mul_exp_neg_div hB.ne' x
  have hint : IntervalIntegrable (fun x => advDensity B x * x) volume 0 a :=
    ((continuous_advDensity B).mul continuous_id).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_add, neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

/-- The continuous-time Yao adversary distribution on ski durations `x ∈ [0, ∞)`: density
`(1 / B) * exp (-x / B)` on `[0, B]` plus a point mass `exp (-1)` at `2 * B`. -/
noncomputable def advMeasure (B : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 B)).withDensity (fun x => ENNReal.ofReal (advDensity B x)) +
    ENNReal.ofReal (Real.exp (-1)) • Measure.dirac (2 * B)

/-- `advMeasure B` is a probability measure whenever `0 < B`. -/
theorem isProbabilityMeasure_advMeasure {B : ℝ} (hB : 0 < B) :
    IsProbabilityMeasure (advMeasure B) := by
  have h1e : 0 ≤ 1 - Real.exp (-1) := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).le
  rw [isProbabilityMeasure_iff, advMeasure, add_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← setLIntegral_congr Ioc_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_advDensity B).integrableOn_Ioc)
      (Filter.Eventually.of_forall fun x => advDensity_nonneg hB x),
    ← intervalIntegral.integral_of_le hB.le, integral_advDensity_interval hB,
    neg_zero, zero_div, Real.exp_zero, neg_div, div_self hB.ne',
    ← ENNReal.ofReal_add h1e (Real.exp_pos _).le, sub_add_cancel, ENNReal.ofReal_one]

/-- `advMeasure B` is supported on `[0, ∞)` whenever `0 < B`. -/
theorem advMeasure_Iio_zero {B : ℝ} (hB : 0 < B) : advMeasure B (Set.Iio 0) = 0 := by
  rw [advMeasure, add_apply, smul_apply, smul_eq_mul,
    withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hdisj : Set.Iio (0 : ℝ) ∩ Set.Icc 0 B = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1)
  have hnotmem : 2 * B ∉ Set.Iio (0 : ℝ) := not_lt.mpr (by linarith)
  rw [hdisj, Measure.restrict_empty, lintegral_zero_measure,
    Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem hnotmem, mul_zero, add_zero]

/-- Expected offline optimum under `advMeasure B`: `B * (1 - exp (-1))`. -/
theorem lintegral_advMeasure_continuousOpt {B : ℝ} (hB : 0 < B) :
    ∫⁻ x, ENNReal.ofReal (continuousOpt B x) ∂(advMeasure B) =
      ENNReal.ofReal (B * (1 - Real.exp (-1))) := by
  have hmeas_opt : Measurable (fun x => continuousOpt B x) := measurable_id.min measurable_const
  have hcont_opt : Continuous (fun x => advDensity B x * continuousOpt B x) :=
    (continuous_advDensity B).mul (continuous_id.min continuous_const)
  rw [advMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ hmeas_opt.ennreal_ofReal,
    lintegral_withDensity_Icc_eq_ofReal_intervalIntegral hB.le
      (continuous_advDensity B).measurable (advDensity_nonneg hB) hmeas_opt
      (fun x hx => le_min hx.1.le hB.le) (hcont_opt.intervalIntegrable 0 B)]
  have hcongr : ∫ x in (0 : ℝ)..B, advDensity B x * continuousOpt B x =
      ∫ x in (0 : ℝ)..B, advDensity B x * x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hB.le] at hx
    simp only [continuousOpt, min_eq_left hx.2]
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..B, advDensity B x * x :=
    intervalIntegral.integral_nonneg hB.le fun x hx => mul_nonneg (advDensity_nonneg hB x) hx.1
  rw [hcongr]
  rw [integral_advDensity_mul_id hB B, neg_div, div_self hB.ne'] at hint_nn ⊢
  have hmin2B : continuousOpt B (2 * B) = B := min_eq_right (by linarith)
  rw [hmin2B, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add hint_nn (mul_nonneg (Real.exp_pos _).le hB.le)]
  congr 1
  ring

private theorem intervalIntegrable_advDensity_mul_continuousCost {B t : ℝ} (hB : 0 < B) :
    IntervalIntegrable (fun x => advDensity B x * continuousCost B t x) volume 0 B := by
  have hf : Continuous (fun x => advDensity B x * x) :=
    (continuous_advDensity B).mul continuous_id
  have hg : Continuous (fun x => advDensity B x * (t + B)) :=
    (continuous_advDensity B).mul continuous_const
  simpa only [continuousCost, mul_ite] using intervalIntegrable_ite_lt (c := t) hB.le hf hg

/-- **Every buy time `t ≥ 0` incurs expected cost at least `B` against `advMeasure B`** (with exact
equality for `0 ≤ t ≤ B` and for `2 * B < t`). -/
theorem le_lintegral_advMeasure_continuousCost {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t) :
    ENNReal.ofReal B ≤ ∫⁻ x, ENNReal.ofReal (continuousCost B t x) ∂(advMeasure B) := by
  rw [advMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_continuousCost_right B t).ennreal_ofReal,
    lintegral_withDensity_Icc_eq_ofReal_intervalIntegral hB.le
      (continuous_advDensity B).measurable (advDensity_nonneg hB)
      (measurable_continuousCost_right B t)
      (fun x hx => continuousCost_nonneg hB.le ht hx.1.le)
      (intervalIntegrable_advDensity_mul_continuousCost hB),
    smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..B, advDensity B x * continuousCost B t x :=
    intervalIntegral.integral_nonneg hB.le fun x hx =>
      mul_nonneg (advDensity_nonneg hB x) (continuousCost_nonneg hB.le ht hx.1)
  have h2B_nn : 0 ≤ Real.exp (-1) * continuousCost B t (2 * B) :=
    mul_nonneg (Real.exp_pos _).le (continuousCost_nonneg hB.le ht (by linarith))
  rw [← ENNReal.ofReal_add hint_nn h2B_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases htB : t ≤ B
  · rw [intervalIntegral_split ht htB (intervalIntegrable_advDensity_mul_continuousCost hB)]
    have hleft : ∫ x in (0 : ℝ)..t, advDensity B x * continuousCost B t x =
        B - (t + B) * Real.exp (-t / B) := by
      rw [← integral_advDensity_mul_id hB t]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume_ae_ne t] with x hxt hx
      rw [uIoc_of_le ht] at hx
      simp only [continuousCost, lt_of_le_of_ne hx.2 hxt, ↓reduceIte]
    have hright : ∫ x in t..B, advDensity B x * continuousCost B t x =
        (Real.exp (-t / B) - Real.exp (-1)) * (t + B) := by
      have hcongr : ∫ x in t..B, advDensity B x * continuousCost B t x =
          ∫ x in t..B, advDensity B x * (t + B) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le htB] at hx
        simp only [continuousCost, not_lt.mpr hx.1, ↓reduceIte]
      rw [hcongr, intervalIntegral.integral_mul_const, integral_advDensity_interval hB,
        show -B / B = -1 by field_simp]
    have hdirac : continuousCost B t (2 * B) = t + B := by
      simp only [continuousCost, not_lt.mpr (by linarith : t ≤ 2 * B), ↓reduceIte]
    rw [hleft, hright, hdirac]
    linarith
  · have hBt : B < t := lt_of_not_ge htB
    have hcongr : ∫ x in (0 : ℝ)..B, advDensity B x * continuousCost B t x =
        ∫ x in (0 : ℝ)..B, advDensity B x * x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hB.le] at hx
      simp only [continuousCost, lt_of_le_of_lt hx.2 hBt, ↓reduceIte]
    rw [hcongr, integral_advDensity_mul_id hB B, neg_div, div_self hB.ne']
    have hdirac : 2 * B ≤ continuousCost B t (2 * B) := by
      unfold continuousCost
      split_ifs <;> linarith
    have hmul_le : Real.exp (-1) * (2 * B) ≤ Real.exp (-1) * continuousCost B t (2 * B) :=
      mul_le_mul_of_nonneg_left hdirac (Real.exp_pos _).le
    linarith

/-- **Continuous-time randomized lower bound** ([KarlinManasseMcGeochOwicki1994];
[BorodinElYaniv1998]; [Yao1977]): for every purchase price `B > 0` and every Borel probability
measure `μ` on `[0, ∞)` (`μ (Set.Iio 0) = 0`), if `μ` is `c`-competitive in expected cost (measured
via Lebesgue `lintegral`, requiring no integrability assumption on `μ`), then `e / (e - 1) ≤ c`. -/
theorem exp_div_exp_sub_one_le_of_continuous_competitive {B : ℝ} {c : ℝ≥0∞} (hB : 0 < B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hcomp : ∀ x ≥ 0, ∫⁻ t, ENNReal.ofReal (continuousCost B t x) ∂μ ≤
      c * ENNReal.ofReal (continuousOpt B x)) :
    ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) ≤ c := by
  have : IsProbabilityMeasure (advMeasure B) := isProbabilityMeasure_advMeasure hB
  have h1 : ENNReal.ofReal B ≤
      ∫⁻ t, ∫⁻ x, ENNReal.ofReal (continuousCost B t x) ∂(advMeasure B) ∂μ :=
    calc ENNReal.ofReal B
        = ∫⁻ _t, ENNReal.ofReal B ∂μ := by simp
      _ ≤ ∫⁻ t, ∫⁻ x, ENNReal.ofReal (continuousCost B t x) ∂(advMeasure B) ∂μ :=
          lintegral_mono_ae ((ae_nonneg_of_Iio_zero hμ).mono fun t ht =>
            le_lintegral_advMeasure_continuousCost hB ht)
  have h2 : ∫⁻ t, ∫⁻ x, ENNReal.ofReal (continuousCost B t x) ∂(advMeasure B) ∂μ =
      ∫⁻ x, ∫⁻ t, ENNReal.ofReal (continuousCost B t x) ∂μ ∂(advMeasure B) :=
    lintegral_lintegral_swap (measurable_continuousCost_prod B).ennreal_ofReal.aemeasurable
  have h3 : ∫⁻ x, ∫⁻ t, ENNReal.ofReal (continuousCost B t x) ∂μ ∂(advMeasure B) ≤
      c * ENNReal.ofReal (B * (1 - Real.exp (-1))) :=
    calc ∫⁻ x, ∫⁻ t, ENNReal.ofReal (continuousCost B t x) ∂μ ∂(advMeasure B)
        ≤ ∫⁻ x, c * ENNReal.ofReal (continuousOpt B x) ∂(advMeasure B) :=
            lintegral_mono_ae ((ae_nonneg_of_Iio_zero (advMeasure_Iio_zero hB)).mono fun x hx =>
              hcomp x hx)
      _ = c * ∫⁻ x, ENNReal.ofReal (continuousOpt B x) ∂(advMeasure B) :=
            lintegral_const_mul c (measurable_id.min measurable_const).ennreal_ofReal
      _ = c * ENNReal.ofReal (B * (1 - Real.exp (-1))) := by
            rw [lintegral_advMeasure_continuousOpt hB]
  have hbound : ENNReal.ofReal B ≤ c * ENNReal.ofReal (B * (1 - Real.exp (-1))) :=
    (h1.trans_eq h2).trans h3
  have hden_pos : 0 < B * (1 - Real.exp (-1)) :=
    mul_pos hB (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hratio : ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) =
      ENNReal.ofReal B / ENNReal.ofReal (B * (1 - Real.exp (-1))) := by
    rw [← ENNReal.ofReal_div_of_pos hden_pos, Real.exp_neg]
    congr 1
    have hne : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)).ne'
    field_simp
  rw [hratio]
  exact ENNReal.div_le_of_le_mul hbound

/-- Bochner-integral corollary of `exp_div_exp_sub_one_le_of_continuous_competitive`: for every
purchase price `B > 0` and every Borel probability measure `μ` on `[0, ∞)` (`μ (Set.Iio 0) = 0`),
if `∫ t, continuousCost B t x ∂μ ≤ c * continuousOpt B x` for all `x ≥ 0`, then `e / (e - 1) ≤ c`.
Integrability of `continuousCost B · x` holds unconditionally by `integrable_continuousCost`. -/
theorem exp_div_exp_sub_one_le_of_continuous_competitive_real {B c : ℝ} (hB : 0 < B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hcomp : ∀ x ≥ 0, ∫ t, continuousCost B t x ∂μ ≤ c * continuousOpt B x) :
    Real.exp 1 / (Real.exp 1 - 1) ≤ c := by
  have hle := exp_div_exp_sub_one_le_of_continuous_competitive (c := ENNReal.ofReal c) hB μ hμ
    fun x hx => by
      have hnn : 0 ≤ᵐ[μ] fun t => continuousCost B t x :=
        (ae_nonneg_of_Iio_zero hμ).mono fun t ht => continuousCost_nonneg hB.le ht hx
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_continuousCost hμ x) hnn,
        ← ENNReal.ofReal_mul' (le_min hx hB.le)]
      exact ENNReal.ofReal_le_ofReal (hcomp x hx)
  have he_pos : 0 < Real.exp 1 / (Real.exp 1 - 1) :=
    div_pos (Real.exp_pos 1) (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos))
  have hc_nn : 0 ≤ c := by
    by_contra hlt
    rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hlt)] at hle
    exact not_le_of_gt (ENNReal.ofReal_pos.mpr he_pos) hle
  exact (ENNReal.ofReal_le_ofReal_iff hc_nn).mp hle

end Cslib.DataStructure.Online.SkiRental
