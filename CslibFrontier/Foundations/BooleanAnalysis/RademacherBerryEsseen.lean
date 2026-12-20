/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Probability.Gaussian.CDF
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Error function and 1D Berry–Esseen for finite Rademacher sums

This module develops two closely related analytic tools for finite Rademacher sums
`W(ε) = ∑ r, signVal (ε r) * c r` over `ε : Fin ℓ → Bool`:

1. **The Gaussian error function** `gaussianErf x = (2 / √π) ∫₀ˣ exp (-t²) dt`, its identity
   `gaussianErf x = 2 Φ(√2 x) - 1` (`gaussianErf_eq_two_mul_cdf_sub_one`), monotonicity,
   increment bounds, concavity on `[0, ∞)` (`concaveOn_gaussianErf`), and finite Jensen
   inequality (`expect_gaussianErf_le`).
2. **Anti-concentration and 1D Berry–Esseen via Stein's method** [Berry1941, Esseen1942, Stein1972]
   for finite Rademacher sums (`rademacher_antiConcentration`, `rademacher_berryEsseen`, and
   `rademacher_abs_sub_lt_le_gaussianErf`). Unlike the Lindeberg invariance bound in
   `CslibFrontier.Foundations.Probability.InvarianceSums` (`O(γ^(1/4))`, [ODonnell2014]), the
   Stein-method proof here achieves the optimal linear third-moment error `O(∑ c r ^ 3)` (with an
   explicit constant `30`).

## Main definitions

* `Cslib.BitString.gaussianErf`: the Gaussian error function `(2 / √π) ∫₀ˣ exp (-t²) dt`.

## Main results

* `Cslib.BitString.gaussianErf_eq_two_mul_cdf_sub_one`: `gaussianErf x = 2 Φ(√2 x) - 1`.
* `Cslib.BitString.gaussianErf_nonneg`, `Cslib.BitString.gaussianErf_mono`,
  `Cslib.BitString.gaussianErf_le_two_div_sqrt_pi_mul`, `Cslib.BitString.gaussianErf_sub_le`:
  basic monotonicity and increment bounds for `gaussianErf`.
* `Cslib.BitString.concaveOn_gaussianErf`, `Cslib.BitString.expect_gaussianErf_le`:
  concavity and Jensen's inequality for `gaussianErf` on `[0, ∞)`.
* `Cslib.BitString.rademacher_antiConcentration`: elementary small-ball bound for Rademacher sums.
* `Cslib.BitString.rademacher_antiConcentration_of_abs_le`: the same bound `(b - a) + 8τ` for
  signed coefficients with `|c r| ≤ τ` (the regular case of the halfspace regularity lemma).
* `Cslib.BitString.rademacher_berryEsseen`: 1D Berry–Esseen bound via Stein's method for finite
  Rademacher sums (`|Pr[∑ ε_r c_r ≤ z] - Φ(z)| ≤ 30 ∑ c_r³`).
* `Cslib.BitString.rademacher_abs_sub_lt_le_gaussianErf`: centered-interval anti-concentration
  comparing `Pr[|∑ ε_r D_r - θ| < B]` to `gaussianErf (B / √(2 V))`.

## References

* [Berry1941] A. C. Berry, *The Accuracy of the Gaussian Approximation to the Sum of Independent
  Variates*, 1941.
* [Esseen1942] C.-G. Esseen, *On the Liapounoff Limit of Error in the Theory of Probability*, 1942.
* [Stein1972] C. Stein, *A Bound for the Error in the Normal Approximation to the Distribution of
  a Sum of Dependent Random Variables*, 1972.
* [ODonnell2014] R. O'Donnell, *Analysis of Boolean Functions*, 2014.
* [Servedio2007] R. A. Servedio, *Every Linear Threshold Function Has a Low-Weight Approximator*,
  2007.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators NNReal

namespace Cslib.BitString

/-! ### The Gaussian error function -/

/-- The Gaussian error function `erf(x) = (2 / √π) ∫₀ˣ exp (-t²) dt`. -/
@[expose] noncomputable def gaussianErf (x : ℝ) : ℝ :=
  2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

/-- The Gaussian error function satisfies `gaussianErf x = 2 Φ(√2 x) - 1`. -/
theorem gaussianErf_eq_two_mul_cdf_sub_one (x : ℝ) :
    gaussianErf x =
      2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (√2 * x) - 1 := by
  have hcdf : cdf (gaussianReal 0 1) (√2 * x) - 2⁻¹ =
      ∫ u in (0 : ℝ)..(√2 * x), gaussianPDFReal 0 1 u := by
    rw [← cdf_gaussianReal_zero_zero one_ne_zero]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_cdf_gaussianReal 0 one_ne_zero u)
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable _ _)).symm
  have hsq2 : √(2 : ℝ) ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left (f := gaussianPDFReal 0 1)
    (a := 0) (b := x) hsq2
  rw [mul_zero, smul_eq_mul, ← hcdf] at hcomp
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    show ∀ t : ℝ, -(2 * t ^ 2) / 2 = -(t ^ 2) from fun t => by ring,
    intervalIntegral.integral_const_mul] at hcomp
  rw [gaussianErf, show 2 / √Real.pi = 2 * √2 * (√(2 * Real.pi))⁻¹ by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
    field_simp]
  field_simp [hsq2] at hcomp ⊢
  linarith

/-- `gaussianErf` is nonnegative on `[0, ∞)`. -/
theorem gaussianErf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gaussianErf x :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hx fun _ _ => (Real.exp_pos _).le)

/-- `gaussianErf` is monotone on `ℝ`. -/
theorem gaussianErf_mono : Monotone gaussianErf := fun a b hab => by
  rw [gaussianErf_eq_two_mul_cdf_sub_one, gaussianErf_eq_two_mul_cdf_sub_one]
  linarith [monotone_cdf (gaussianReal 0 1) (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg 2))]

/-- For `0 ≤ a ≤ b`, the increment `gaussianErf b - gaussianErf a` is at most
`(2 / √π) (b - a) exp (-a²)`. -/
theorem gaussianErf_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    gaussianErf b - gaussianErf a ≤ 2 / √Real.pi * (b - a) * Real.exp (-(a ^ 2)) := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  rw [gaussianErf, gaussianErf, ← mul_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (b := a)
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b),
    add_sub_cancel_left, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
    intervalIntegrable_const fun t ht =>
      Real.exp_le_exp.2 (neg_le_neg (pow_le_pow_left₀ ha ht.1 2))).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul])

/-- For `x ≥ 0`, `gaussianErf x ≤ (2 / √π) * x`. -/
theorem gaussianErf_le_two_div_sqrt_pi_mul {x : ℝ} (hx : 0 ≤ x) :
    gaussianErf x ≤ 2 / √Real.pi * x := by
  have h0 : gaussianErf 0 = 0 := by simp [gaussianErf]
  simpa only [h0, sub_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero, mul_one] using
    gaussianErf_sub_le (a := 0) (b := x) le_rfl hx

/-- The derivative of `gaussianErf` at `x` is `(2 / √π) * exp (-x²)`. -/
private theorem hasDerivAt_gaussianErf (x : ℝ) :
    HasDerivAt gaussianErf (2 / √Real.pi * Real.exp (-(x ^ 2))) x := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_mul (2 / √Real.pi)

/-- `gaussianErf` is concave on `[0, ∞)`. -/
theorem concaveOn_gaussianErf : ConcaveOn ℝ (Set.Ici 0) gaussianErf := by
  have hdiff : Differentiable ℝ gaussianErf := fun x => (hasDerivAt_gaussianErf x).differentiableAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun x hx y hy hxy => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_gaussianErf x).deriv, (hasDerivAt_gaussianErf y).deriv]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (neg_le_neg (pow_le_pow_left₀ hx.le hxy 2))) (by positivity)

/-- Jensen's inequality for `gaussianErf` under a finite uniform average of nonnegative values. -/
theorem expect_gaussianErf_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : (𝔼 i, gaussianErf (f i)) ≤ gaussianErf (𝔼 i, f i) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  simpa only [Fintype.expect_eq_sum_div_card, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] using
    concaveOn_gaussianErf.le_map_sum (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
      fun i _ => hf i

/-! ### Rademacher sums and elementary anti-concentration -/

/-- On a finite type, a strict upper bound `f a < t` is equivalent to `f a ≤ t - η` for some
positive `η ≤ δ`. -/
private theorem exists_pos_le_iff_lt {α : Type*} [Finite α] (f : α → ℝ) (t δ : ℝ)
    (hδ : 0 < δ) : ∃ η, 0 < η ∧ η ≤ δ ∧ ∀ a, f a < t ↔ f a ≤ t - η := by
  cases nonempty_fintype α
  let S : Finset α := Finset.univ.filter (fun a => f a < t)
  by_cases hS : S.Nonempty
  · set m := S.inf' hS fun a => t - f a
    have hm : 0 < m := (Finset.lt_inf'_iff hS).2 fun a ha => sub_pos.2 (Finset.mem_filter.1 ha).2
    exact ⟨min δ m, lt_min hδ hm, min_le_left _ _, fun a =>
      ⟨fun hlt => by
        have hinf := Finset.inf'_le (s := S) (fun a => t - f a)
          (Finset.mem_filter.2 ⟨Finset.mem_univ a, hlt⟩)
        linarith [min_le_right δ m],
       fun hle => by linarith [lt_min hδ hm]⟩⟩
  · exact ⟨δ, hδ, le_rfl, fun a =>
      ⟨fun hlt => absurd ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, hlt⟩⟩ hS,
       fun hle => absurd ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, by linarith⟩⟩ hS⟩⟩

/-- The second moment of `∑ r, signVal (ε r) * c r` equals `∑ r, c r ^ 2`. -/
private theorem expect_rademacherSum_sq {ℓ : ℕ} (c : Fin ℓ → ℝ) :
    (𝔼 ε : Fin ℓ → Bool, (∑ r, signVal (ε r) * c r) ^ 2) = ∑ r, c r ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun r _ => (Finset.sum_eq_single r (fun s _ hsr => ?_)
    (fun hr => absurd (Finset.mem_univ r) hr)).trans ?_
  · rw [show (fun ε : Fin ℓ → Bool => signVal (ε r) * c r * (signVal (ε s) * c s)) =
        fun ε => (signVal (ε r) * signVal (ε s)) * (c r * c s) from funext fun _ => by ring,
      ← Finset.expect_mul, Fintype.expect_apply_pair (fun a b => signVal a * signVal b) hsr.symm]
    simp only [Fintype.expect_bool, signVal_false, signVal_true]
    norm_num
  · simp only [show ∀ ε : Fin ℓ → Bool, signVal (ε r) * c r * (signVal (ε r) * c r) = c r * c r
      from fun ε => by rw [mul_mul_mul_comm, signVal_mul_self, one_mul], Fintype.expect_const]

/-- If `∑ c r ^ 2 ≤ 1`, then `𝔼 |∑ signVal (ε r) * c r| ≤ 1` by Cauchy–Schwarz. -/
private theorem expect_abs_rademacherSum_le_one {ℓ : ℕ} {c : Fin ℓ → ℝ}
    (hsum : ∑ r, c r ^ 2 ≤ 1) :
    (𝔼 ε : Fin ℓ → Bool, |∑ r, signVal (ε r) * c r|) ≤ 1 := by
  have hsq : (𝔼 ε : Fin ℓ → Bool, |∑ r, signVal (ε r) * c r| ^ 2) ≤ 1 := by
    simp_rw [sq_abs]
    exact (expect_rademacherSum_sq c).trans_le hsum
  simpa only [Real.sqrt_one] using Real.expect_le_sqrt_of_expect_sq_le Finset.univ hsq

/-- Resampling coordinate `r` of a Rademacher sum gives the symmetric difference over `±c r`. -/
private theorem expect_signVal_mul_rademacher {ℓ : ℕ} (c : Fin ℓ → ℝ) (r : Fin ℓ)
    (F : ℝ → ℝ) :
    (𝔼 ε : Fin ℓ → Bool, signVal (ε r) * c r * F (∑ s, signVal (ε s) * c s)) =
      𝔼 ε : Fin ℓ → Bool,
        c r / 2 * (F ((∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s) + c r) -
          F ((∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s) - c r)) := by
  rw [← Fintype.expect_expect_update
    (fun ε : Fin ℓ → Bool => signVal (ε r) * c r * F (∑ s, signVal (ε s) * c s)) r]
  refine Finset.expect_congr rfl fun ε _ => ?_
  have hsum_upd (b : Bool) : (∑ s, signVal (Function.update ε r b s) * c s) =
      (∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s) + signVal b * c r := by
    rw [← Finset.add_sum_erase Finset.univ (fun s => signVal (Function.update ε r b s) * c s)
      (Finset.mem_univ r), Function.update_self, add_comm]
    exact congrArg (· + _)
      (Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])
  simp only [Function.update_self, hsum_upd, Fintype.expect_bool, signVal_false, signVal_true,
    one_mul, neg_one_mul, ← sub_eq_add_neg]
  ring

/-- Clipped linear ramp centered at `(a + b) / 2` with half-width `(b - a + 2 δ) / 2`. -/
private noncomputable def rademacherRamp (a b δ x : ℝ) : ℝ :=
  max (-((b - a + 2 * δ) / 2)) (min ((b - a + 2 * δ) / 2) (x - (a + b) / 2))

private theorem rademacherRamp_mono (a b δ : ℝ) : Monotone (rademacherRamp a b δ) :=
  fun _ _ hxy => max_le_max_left _ (min_le_min_left _ (sub_le_sub_right hxy _))

private theorem abs_rademacherRamp_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) (x : ℝ) :
    |rademacherRamp a b δ x| ≤ (b - a + 2 * δ) / 2 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem rademacherRamp_eq_sub {a b δ x : ℝ} (hx1 : a - δ ≤ x) (hx2 : x ≤ b + δ) :
    rademacherRamp a b δ x = x - (a + b) / 2 := by
  simp only [rademacherRamp, min_eq_right (by linarith : x - (a + b) / 2 ≤ (b - a + 2 * δ) / 2),
    max_eq_right (by linarith : -((b - a + 2 * δ) / 2) ≤ x - (a + b) / 2)]

/-- For unit-variance nonnegative weights, coordinates with `2 c r ≤ 4 ∑ c s ^ 3` carry at least
half of the total variance. -/
private theorem rademacher_variance_small_coords {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hsum : ∑ r, c r ^ 2 = 1) :
    1 / 2 ≤ ∑ r ∈ Finset.univ.filter (fun r => 2 * c r ≤ 4 * ∑ s, c s ^ 3), c r ^ 2 := by
  set γ : ℝ := ∑ s, c s ^ 3
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith : ∑ r, c r ^ 2 ≠ 0)
  have hγ_pos : 0 < γ := Finset.sum_pos' (fun r _ => pow_nonneg (hc r) 3)
    ⟨r₀, Finset.mem_univ r₀, pow_pos (lt_of_le_of_ne (hc r₀) fun h0 => hr₀ (by simp [← h0])) 3⟩
  have hbad : 4 * γ * ∑ r ∈ Finset.univ.filter (fun r => ¬ 2 * c r ≤ 4 * γ), c r ^ 2 ≤ 2 * γ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun r hr => by
        nlinarith [lt_of_not_ge (Finset.mem_filter.1 hr).2, sq_nonneg (c r)]).trans
      ((Finset.sum_le_univ_sum_of_nonneg
        fun r => mul_nonneg zero_le_two (pow_nonneg (hc r) 3)).trans_eq
        (Finset.mul_sum _ _ _).symm)
  nlinarith [Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => 2 * c r ≤ 4 * γ)
    (fun r => c r ^ 2)]

/-- Coordinate lower bound for `rademacherRamp` when `2 c r ≤ δ`. -/
private theorem rademacher_ramp_term_lower {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : ∀ r, 0 ≤ c r)
    {a b δ : ℝ} {r : Fin ℓ} (hr : 2 * c r ≤ δ) :
    c r ^ 2 * (𝔼 ε : Fin ℓ → Bool,
        if a ≤ ∑ s, signVal (ε s) * c s ∧ ∑ s, signVal (ε s) * c s ≤ b then (1 : ℝ) else 0) ≤
      𝔼 ε : Fin ℓ → Bool,
        signVal (ε r) * c r * rademacherRamp a b δ (∑ s, signVal (ε s) * c s) := by
  rw [expect_signVal_mul_rademacher c r (rademacherRamp a b δ), Finset.mul_expect]
  refine Finset.expect_le_expect fun ε _ => ?_
  have hW_eq : ∑ s, signVal (ε s) * c s =
      (∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s) + signVal (ε r) * c r := by
    rw [← Finset.add_sum_erase Finset.univ (fun s => signVal (ε s) * c s) (Finset.mem_univ r),
      add_comm]
  split_ifs with hmem
  · cases hε : ε r <;>
      simp only [hε, signVal_false, signVal_true, one_mul, neg_one_mul] at hW_eq <;>
      rw [rademacherRamp_eq_sub (by linarith [hmem.1, hc r]) (by linarith [hmem.2, hc r]),
        rademacherRamp_eq_sub (by linarith [hmem.1, hc r]) (by linarith [hmem.2, hc r])] <;>
      linarith
  · rw [mul_zero]
    exact mul_nonneg (by linarith [hc r])
      (sub_nonneg.2 (rademacherRamp_mono a b δ (by linarith [hc r])))

/-- Elementary anti-concentration for a unit-variance Rademacher sum: the probability of landing
in `[a, b]` is at most `(b - a) + 8 ∑ c r ^ 3` (Stein's method ramp argument, [Stein1972]). -/
theorem rademacher_antiConcentration {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hsum : ∑ r, c r ^ 2 = 1) {a b : ℝ} (hab : a ≤ b) :
    (𝔼 ε : Fin ℓ → Bool,
      if a ≤ ∑ r, signVal (ε r) * c r ∧ ∑ r, signVal (ε r) * c r ≤ b then (1 : ℝ) else 0) ≤
    (b - a) + 8 * ∑ r, c r ^ 3 := by
  set W : (Fin ℓ → Bool) → ℝ := fun ε => ∑ r, signVal (ε r) * c r
  set δ : ℝ := 4 * ∑ r, c r ^ 3 with hδ_def
  have hδ_nn : 0 ≤ δ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => pow_nonneg (hc r) 3)
  set M : ℝ := (b - a + 2 * δ) / 2 with hM_def
  have hupper : (𝔼 ε : Fin ℓ → Bool, W ε * rademacherRamp a b δ (W ε)) ≤ M := by
    calc (𝔼 ε : Fin ℓ → Bool, W ε * rademacherRamp a b δ (W ε))
        ≤ 𝔼 ε : Fin ℓ → Bool, M * |W ε| := Finset.expect_le_expect fun ε _ =>
          ((le_abs_self _).trans_eq (abs_mul _ _)).trans
            ((mul_le_mul_of_nonneg_left (abs_rademacherRamp_le hab hδ_nn (W ε))
              (abs_nonneg _)).trans_eq (mul_comm _ _))
      _ = M * 𝔼 ε : Fin ℓ → Bool, |W ε| := (Finset.mul_expect _ _ _).symm
      _ ≤ M := (mul_le_mul_of_nonneg_left (expect_abs_rademacherSum_le_one hsum.le)
          (by linarith)).trans_eq (mul_one M)
  set p : ℝ := 𝔼 ε : Fin ℓ → Bool, if a ≤ W ε ∧ W ε ≤ b then (1 : ℝ) else 0
  have hlower : (1 / 2) * p ≤ 𝔼 ε : Fin ℓ → Bool, W ε * rademacherRamp a b δ (W ε) := by
    simp_rw [W, Finset.sum_mul, Finset.expect_sum_comm]
    refine (mul_le_mul_of_nonneg_right (rademacher_variance_small_coords hc hsum)
      (Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun r hr =>
      rademacher_ramp_term_lower hc (Finset.mem_filter.1 hr).2).trans
      (Finset.sum_le_univ_sum_of_nonneg fun r => ?_)
    rw [expect_signVal_mul_rademacher c r (rademacherRamp a b δ)]
    exact Finset.expect_nonneg fun _ _ =>
      mul_nonneg (by linarith [hc r])
        (sub_nonneg.2 (rademacherRamp_mono a b δ (by linarith [hc r])))
  linarith [hlower.trans hupper]

open Finset in
/-- **Anti-concentration of a regular Rademacher sum.** If `∑ c r ^ 2 = 1` and every `|c r| ≤ τ`,
the Rademacher sum `∑ ±c r` lies in `[a, b]` with probability at most `(b - a) + 8τ`. Signs of the
coefficients are absorbed into the Rademacher variables, and `∑ |c r| ^ 3 ≤ τ ∑ c r ^ 2 = τ`
reduces this to `rademacher_antiConcentration`. This is the regular case of the critical-index
regularity lemma for halfspaces [Servedio2007]. -/
theorem rademacher_antiConcentration_of_abs_le {ℓ : ℕ} (c : Fin ℓ → ℝ) {τ : ℝ}
    (hsum : ∑ r, c r ^ 2 = 1) (hreg : ∀ r, |c r| ≤ τ) {a b : ℝ} (hab : a ≤ b) :
    (𝔼 ε : Fin ℓ → Bool,
      if a ≤ ∑ r, signVal (ε r) * c r ∧ ∑ r, signVal (ε r) * c r ≤ b then (1 : ℝ) else 0) ≤
    (b - a) + 8 * τ := by
  let e : (Fin ℓ → Bool) ≃ (Fin ℓ → Bool) :=
    Function.Involutive.toPerm (fun ε r => xor (ε r) (decide (c r < 0))) fun ε =>
      funext fun r => by simp
  have hflip (ε : Fin ℓ → Bool) : ∑ r, signVal (ε r) * c r = ∑ r, signVal (e ε r) * |c r| := by
    refine sum_congr rfl fun r _ => ?_
    change signVal (ε r) * c r = signVal (xor (ε r) (decide (c r < 0))) * |c r|
    rcases lt_or_ge (c r) 0 with h | h
    · cases ε r <;> simp [signVal, h, abs_of_neg h]
    · cases ε r <;> simp [signVal, not_lt.2 h, abs_of_nonneg h]
  have hsum' : ∑ r, |c r| ^ 2 = 1 := by simpa [sq_abs] using hsum
  have hcube : ∑ r, |c r| ^ 3 ≤ τ :=
    calc ∑ r, |c r| ^ 3 = ∑ r, |c r| * |c r| ^ 2 := sum_congr rfl fun r _ => by ring
      _ ≤ ∑ r, τ * |c r| ^ 2 :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hreg r) (sq_nonneg _)
      _ = τ := by rw [← mul_sum, hsum', mul_one]
  simp_rw [hflip]
  rw [Fintype.expect_equiv e _ (fun ε =>
    if a ≤ ∑ r, signVal (ε r) * |c r| ∧ ∑ r, signVal (ε r) * |c r| ≤ b then (1 : ℝ) else 0)
    fun _ => rfl]
  linarith [rademacher_antiConcentration (c := fun r => |c r|) (fun _ => abs_nonneg _) hsum' hab]

/-! ### Mills's ratio bounds for the standard Gaussian -/

/-- Mills's ratio `R(t) = (1 - Φ(t)) / φ(t)` for the standard Gaussian. -/
private noncomputable def millsRatio (t : ℝ) : ℝ :=
  (1 - cdf (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t

private theorem gaussianPDFReal_neg (t : ℝ) :
    gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t := by
  simp only [gaussianPDFReal_def, sub_zero, neg_sq]

private theorem hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  convert hasDerivAt_gaussianPDFReal 0 1 x using 1
  simp only [sub_zero, NNReal.coe_one, div_one]

private theorem tendsto_gaussianPDFReal_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => -(1 / 2) * z ^ 2) atTop atBot :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num)
  have h' := (tendsto_exp_atBot.comp h).const_mul (√(2 * Real.pi))⁻¹
  rw [mul_zero] at h'
  refine h'.congr fun z => ?_
  simp only [gaussianPDFReal_def, Function.comp_apply, NNReal.coe_one, mul_one, sub_zero]
  rw [show -(1 / 2 : ℝ) * z ^ 2 = -z ^ 2 / 2 by ring]

/-- For all `t : ℝ`, `t * R(t) ≤ 1` (from `𝔼[(Z - t)₊] = φ(t) - t P(Z > t) ≥ 0`). -/
private theorem mul_millsRatio_le_one (t : ℝ) : t * millsRatio t ≤ 1 := by
  have hnonneg : 0 ≤ ∫ z, max (z - t) 0 ∂gaussianReal 0 1 :=
    integral_nonneg fun z => le_max_right (z - t) 0
  rw [integral_max_sub_gaussianReal,
    show (gaussianReal 0 1).real (Ioi t) = 1 - cdf (gaussianReal 0 1) t by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]] at hnonneg
  rw [millsRatio, mul_div_assoc', div_le_one (gaussianPDFReal_pos 0 1 t one_ne_zero)]
  linarith

/-- For `t ≥ 0`, Mills's ratio satisfies `R(t) ≤ 2`. -/
private theorem millsRatio_le_two {t : ℝ} (ht : 0 ≤ t) : millsRatio t ≤ 2 := by
  have hderiv (x : ℝ) : HasDerivAt millsRatio (x * millsRatio x - 1) x := by
    have hφ_ne : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    refine (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub 1).div
      (hasDerivAt_gaussianPDFReal_std x) hφ_ne).congr_deriv ?_
    rw [millsRatio]
    field_simp [hφ_ne]
    ring
  refine (antitone_of_deriv_nonpos (fun x => (hderiv x).differentiableAt) (fun x => by
    rw [(hderiv x).deriv]
    linarith [mul_millsRatio_le_one x]) ht).trans ?_
  rw [millsRatio, cdf_gaussianReal_zero_zero one_ne_zero, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div,
    Real.exp_zero, div_inv_eq_mul]
  linarith [show √(2 * Real.pi) ≤ 4 from
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩]

/-- Lower bound on Mills's ratio: `t / (1 + t ^ 2) ≤ R(t)` for all `t : ℝ`. -/
private theorem div_one_add_sq_le_millsRatio (t : ℝ) : t / (1 + t ^ 2) ≤ millsRatio t := by
  let h : ℝ → ℝ := fun x =>
    (1 - cdf (gaussianReal 0 1) x) - x / (1 + x ^ 2) * gaussianPDFReal 0 1 x
  have hderiv (x : ℝ) : HasDerivAt h (-(2 / (1 + x ^ 2) ^ 2) * gaussianPDFReal 0 1 x) x := by
    have hden : 1 + x ^ 2 ≠ 0 := by positivity
    have hq : HasDerivAt (fun u => u / (1 + u ^ 2)) ((1 - x ^ 2) / (1 + x ^ 2) ^ 2) x :=
      ((hasDerivAt_id' x).div (show HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * x) x from
        ((hasDerivAt_pow 2 x).const_add (1 : ℝ)).congr_deriv (by norm_num)) hden).congr_deriv
        (by ring)
    refine (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub 1).sub
      (hq.mul (hasDerivAt_gaussianPDFReal_std x))).congr_deriv ?_
    field_simp [hden]
    ring
  have htend_prod : Tendsto (fun x => x / (1 + x ^ 2) * gaussianPDFReal 0 1 x) atTop (𝓝 0) :=
    squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx =>
        mul_nonneg (div_nonneg hx (by positivity)) (gaussianPDFReal_nonneg 0 1 x))
      ((eventually_ge_atTop (0 : ℝ)).mono fun x _ =>
        mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 x)
          ((div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (x - 1)])))
      tendsto_gaussianPDFReal_atTop
  have hnonneg : 0 ≤ h t := le_of_tendsto
    (by simpa only [sub_self, sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_cdf_atTop (gaussianReal 0 1))).sub htend_prod)
    ((eventually_ge_atTop t).mono fun _ hs => antitone_of_deriv_nonpos
      (fun x => (hderiv x).differentiableAt) (fun x => by
        rw [(hderiv x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
          (gaussianPDFReal_nonneg 0 1 x)) hs)
  rw [millsRatio, le_div_iff₀ (gaussianPDFReal_pos 0 1 t one_ne_zero)]
  dsimp only [h] at hnonneg
  linarith

/-- For `t ≥ 0`, `0 ≤ (1 + t ^ 2) * R(t) - t ≤ 4`. -/
private theorem millsRatio_aux_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 + t ^ 2) * millsRatio t - t ∧ (1 + t ^ 2) * millsRatio t - t ≤ 4 := by
  refine ⟨by
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)).1
      (div_one_add_sq_le_millsRatio t)], ?_⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · have h1 := mul_le_mul_of_nonneg_left
      ((le_div_iff₀' (by linarith : 0 < t)).2 (mul_millsRatio_le_one t))
      (by positivity : 0 ≤ 1 + t ^ 2)
    have h2 : (1 + t ^ 2) * (1 / t) - t = t⁻¹ := by
      field_simp [(by linarith : t ≠ 0)]
      ring
    linarith [inv_le_one_of_one_le₀ ht1]
  · nlinarith [millsRatio_le_two ht]

/-! ### Stein equation solution for the indicator `1_{u ≤ z}` -/

/-- Left branch `Φ(u) (1 - Φ(z)) / φ(u)` of the Stein solution. -/
private noncomputable def steinSolLeft (z u : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) u * (1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 u

/-- Right branch `Φ(z) (1 - Φ(u)) / φ(u)` of the Stein solution. -/
private noncomputable def steinSolRight (z u : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) u) / gaussianPDFReal 0 1 u

/-- The Stein solution `f_z(u)` for the indicator `1_{u ≤ z}`. -/
private noncomputable def steinSol (z u : ℝ) : ℝ :=
  if u ≤ z then steinSolLeft z u else steinSolRight z u

/-- The right-hand side `f_z'(u) = u f_z(u) + 1_{u ≤ z} - Φ(z)` of the Stein equation. -/
private noncomputable def steinDeriv (z u : ℝ) : ℝ :=
  u * steinSol z u + (if u ≤ z then 1 else 0) - cdf (gaussianReal 0 1) z

/-- The smooth component `g_z(u) = u f_z(u)` of `steinDeriv z`. -/
private noncomputable def steinG (z u : ℝ) : ℝ :=
  u * steinSol z u

/-- Derivative of the left branch `u ↦ u * steinSolLeft z u`. -/
private noncomputable def steinGLeftDeriv (z u : ℝ) : ℝ :=
  (1 - cdf (gaussianReal 0 1) z) *
    (u + (1 + u ^ 2) * cdf (gaussianReal 0 1) u / gaussianPDFReal 0 1 u)

/-- Derivative of the right branch `u ↦ u * steinSolRight z u`. -/
private noncomputable def steinGRightDeriv (z u : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z * ((1 + u ^ 2) * millsRatio u - u)

private theorem steinSol_eq_right {z w : ℝ} (hzw : z ≤ w) :
    steinSol z w = steinSolRight z w := by
  rcases eq_or_lt_of_le hzw with rfl | hlt
  · simp only [steinSol, le_rfl, ↓reduceIte, steinSolLeft, steinSolRight]
  · simp only [steinSol, not_le.2 hlt, ↓reduceIte]

private theorem hasDerivAt_steinSolLeft (z u : ℝ) :
    HasDerivAt (steinSolLeft z) (u * steinSolLeft z u + 1 - cdf (gaussianReal 0 1) z) u := by
  have hφ_ne : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  refine (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).mul_const _).div
    (hasDerivAt_gaussianPDFReal_std u) hφ_ne).congr_deriv ?_
  rw [steinSolLeft]
  field_simp [hφ_ne]
  ring

private theorem hasDerivAt_steinSolRight (z u : ℝ) :
    HasDerivAt (steinSolRight z) (u * steinSolRight z u - cdf (gaussianReal 0 1) z) u := by
  have hφ_ne : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  refine ((((hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).const_sub 1).const_mul _).div
    (hasDerivAt_gaussianPDFReal_std u) hφ_ne).congr_deriv ?_
  rw [steinSolRight]
  field_simp [hφ_ne]
  ring

/-- `steinDeriv z` is interval integrable on any bounded interval and integrates to the
increment of `steinSol z`. -/
private theorem intervalIntegrable_and_integral_steinDeriv (z : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (steinDeriv z) volume a b ∧
      ∫ u in a..b, steinDeriv z u = steinSol z b - steinSol z a := by
  have hbranch (F F' : ℝ → ℝ) {x y : ℝ} (hcont : Continuous F')
      (hderiv : ∀ u, HasDerivAt F (F' u) u) (heq : EqOn (steinDeriv z) F' (uIoc x y))
      (hx : steinSol z x = F x) (hy : steinSol z y = F y) :
      IntervalIntegrable (steinDeriv z) volume x y ∧
        ∫ u in x..y, steinDeriv z u = steinSol z y - steinSol z x :=
    ⟨(hcont.intervalIntegrable x y).congr fun _ hu => (heq hu).symm, by
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun _ hu => heq hu),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
          (hcont.intervalIntegrable x y), hx, hy]⟩
  have hleft (x y : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) :=
    hbranch (steinSolLeft z) (fun u => u * steinSolLeft z u + 1 - cdf (gaussianReal 0 1) z)
      (((continuous_id.mul (continuous_iff_continuousAt.2 fun u =>
        (hasDerivAt_steinSolLeft z u).continuousAt)).add continuous_const).sub continuous_const)
      (hasDerivAt_steinSolLeft z)
      (fun u hu => by
        rw [uIoc_of_le hxy] at hu
        simp only [steinDeriv, steinSol, hu.2.trans hyz, ↓reduceIte])
      (by simp only [steinSol, hxy.trans hyz, ↓reduceIte])
      (by simp only [steinSol, hyz, ↓reduceIte])
  have hright (x y : ℝ) (hxy : x ≤ y) (hzx : z ≤ x) :=
    hbranch (steinSolRight z) (fun u => u * steinSolRight z u - cdf (gaussianReal 0 1) z)
      ((continuous_id.mul (continuous_iff_continuousAt.2 fun u =>
        (hasDerivAt_steinSolRight z u).continuousAt)).sub continuous_const)
      (hasDerivAt_steinSolRight z)
      (fun u hu => by
        rw [uIoc_of_le hxy] at hu
        simp only [steinDeriv, steinSol, not_le.2 (lt_of_le_of_lt hzx hu.1), ↓reduceIte, add_zero])
      (steinSol_eq_right hzx) (steinSol_eq_right (hzx.trans hxy))
  rcases le_total b z with hbz | hzb
  · exact hleft a b hab hbz
  · rcases le_total z a with hza | haz
    · exact hright a b hab hza
    · have h1 := hleft a z haz le_rfl
      have h2 := hright z b hzb le_rfl
      exact ⟨h1.1.trans h2.1, by
        rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]
        ring⟩

/-- Mean-value increment bound for a function whose derivative lies in `[0, 5 + 2 |u|]`. -/
private theorem abs_sub_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ u, HasDerivAt f (f' u) u)
    (hbnd : ∀ u ∈ Ioo a b, 0 ≤ f' u ∧ f' u ≤ 5 + 2 * |u|) :
    |f b - f a| ≤ (b - a) * (5 + 2 * max |a| |b|) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hcI, hc⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (continuous_iff_continuousAt.2 fun u => (hderiv u).continuousAt).continuousOn
      (fun u _ => hderiv u)
    have hcb := hbnd c hcI
    have hcabs : |c| ≤ max |a| |b| :=
      abs_le.2 ⟨by linarith [hcI.1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [hcI.2, le_abs_self b, le_max_right |a| |b|]⟩
    have hdiff : f b - f a = (b - a) * f' c := by
      rw [hc, mul_div_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
    rw [hdiff, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hab) hcb.1)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hab)

private theorem hasDerivAt_mul_steinSolLeft (z u : ℝ) :
    HasDerivAt (fun t => t * steinSolLeft z t) (steinGLeftDeriv z u) u := by
  have hφ_ne : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  refine ((hasDerivAt_id u).mul (hasDerivAt_steinSolLeft z u)).congr_deriv ?_
  simp only [steinGLeftDeriv, steinSolLeft, id]
  field_simp [hφ_ne]
  ring

private theorem hasDerivAt_mul_steinSolRight (z u : ℝ) :
    HasDerivAt (fun t => t * steinSolRight z t) (steinGRightDeriv z u) u := by
  have hφ_ne : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  refine ((hasDerivAt_id u).mul (hasDerivAt_steinSolRight z u)).congr_deriv ?_
  simp only [steinGRightDeriv, steinSolRight, millsRatio, id]
  field_simp [hφ_ne]
  ring

private theorem steinGLeftDeriv_bounds {z u : ℝ} (huz : u ≤ z) :
    0 ≤ steinGLeftDeriv z u ∧ steinGLeftDeriv z u ≤ 5 + 2 * |u| := by
  have hΦz0 : 0 ≤ 1 - cdf (gaussianReal 0 1) z := sub_nonneg.2 (cdf_le_one (gaussianReal 0 1) z)
  have hΦz1 : 1 - cdf (gaussianReal 0 1) z ≤ 1 := by linarith [cdf_nonneg (gaussianReal 0 1) z]
  dsimp only [steinGLeftDeriv]
  rcases lt_or_ge u 0 with hu | hu
  · have hmb := millsRatio_aux_bounds (show 0 ≤ -u by linarith)
    rw [show u + (1 + u ^ 2) * cdf (gaussianReal 0 1) u / gaussianPDFReal 0 1 u =
        (1 + (-u) ^ 2) * millsRatio (-u) - -u by
      rw [show cdf (gaussianReal 0 1) u = 1 - cdf (gaussianReal 0 1) (-u) by
          simpa only [neg_neg] using cdf_gaussianReal_neg one_ne_zero (-u),
        ← gaussianPDFReal_neg u, millsRatio]
      ring]
    exact ⟨mul_nonneg hΦz0 hmb.1, by nlinarith [abs_nonneg u]⟩
  · have hφu : 0 < gaussianPDFReal 0 1 u := gaussianPDFReal_pos 0 1 u one_ne_zero
    have hΦu0 : 0 ≤ cdf (gaussianReal 0 1) u := cdf_nonneg (gaussianReal 0 1) u
    have hmb := millsRatio_aux_bounds hu
    refine ⟨mul_nonneg hΦz0 (add_nonneg hu
      (div_nonneg (mul_nonneg (by positivity) hΦu0) hφu.le)), ?_⟩
    have hterm2 : (1 + u ^ 2) * cdf (gaussianReal 0 1) u *
        ((1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 u) ≤ (1 + u ^ 2) * millsRatio u := by
      have h1 : cdf (gaussianReal 0 1) u ≤ 1 := cdf_le_one (gaussianReal 0 1) u
      have h2 : cdf (gaussianReal 0 1) u ≤ cdf (gaussianReal 0 1) z :=
        monotone_cdf (gaussianReal 0 1) huz
      rw [millsRatio, mul_assoc, ← one_mul ((1 - cdf (gaussianReal 0 1) u) / gaussianPDFReal 0 1 u)]
      gcongr
    rw [abs_of_nonneg hu]
    nlinarith [show (1 - cdf (gaussianReal 0 1) z) *
        (u + (1 + u ^ 2) * cdf (gaussianReal 0 1) u / gaussianPDFReal 0 1 u) =
      (1 - cdf (gaussianReal 0 1) z) * u + (1 + u ^ 2) * cdf (gaussianReal 0 1) u *
        ((1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 u) by ring]

private theorem steinGRightDeriv_bounds {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) :
    0 ≤ steinGRightDeriv z u ∧ steinGRightDeriv z u ≤ 5 + 2 * |u| := by
  have hmb := millsRatio_aux_bounds (hz.trans hzu)
  dsimp only [steinGRightDeriv]
  exact ⟨mul_nonneg (cdf_nonneg _ _) hmb.1,
    by nlinarith [cdf_nonneg (gaussianReal 0 1) z, cdf_le_one (gaussianReal 0 1) z, abs_nonneg u]⟩

private theorem steinG_lip_of_le {z a b : ℝ} (hz : 0 ≤ z) (hab : a ≤ b) :
    |steinG z b - steinG z a| ≤ (b - a) * (5 + 2 * max |a| |b|) := by
  have hleft_mvt (p q : ℝ) (hpq : p ≤ q) (hqz : q ≤ z) :
      |steinG z q - steinG z p| ≤ (q - p) * (5 + 2 * max |p| |q|) := by
    rw [show steinG z q - steinG z p = q * steinSolLeft z q - p * steinSolLeft z p by
      simp only [steinG, steinSol, hpq.trans hqz, hqz, ↓reduceIte]]
    exact abs_sub_le_of_hasDerivAt_bound hpq (hasDerivAt_mul_steinSolLeft z)
      (fun u hu => steinGLeftDeriv_bounds (hu.2.le.trans hqz))
  have hright_mvt (p q : ℝ) (hpq : p ≤ q) (hzp : z ≤ p) :
      |steinG z q - steinG z p| ≤ (q - p) * (5 + 2 * max |p| |q|) := by
    rw [show steinG z q - steinG z p = q * steinSolRight z q - p * steinSolRight z p by
      simp only [steinG, steinSol_eq_right (hzp.trans hpq), steinSol_eq_right hzp]]
    exact abs_sub_le_of_hasDerivAt_bound hpq (hasDerivAt_mul_steinSolRight z)
      (fun u hu => steinGRightDeriv_bounds hz (hzp.trans hu.1.le))
  rcases le_total b z with hbz | hzb
  · exact hleft_mvt a b hab hbz
  · rcases le_total z a with hza | haz
    · exact hright_mvt a b hab hza
    · have hzabs : |z| ≤ max |a| |b| :=
        abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
          by linarith [le_abs_self b, le_max_right |a| |b|]⟩
      have h1 := (hleft_mvt a z haz le_rfl).trans
        (mul_le_mul_of_nonneg_left (c := 5 + 2 * max |a| |b|)
          (by linarith [max_le (le_max_left |a| |b|) hzabs]) (sub_nonneg.2 haz))
      have h2 := (hright_mvt z b hzb le_rfl).trans
        (mul_le_mul_of_nonneg_left (c := 5 + 2 * max |a| |b|)
          (by linarith [max_le hzabs (le_max_right |a| |b|)]) (sub_nonneg.2 hzb))
      linarith [abs_sub_le (steinG z b) (steinG z z) (steinG z a)]

/-- Lipschitz/growth bound on `g_z(u) = u * f_z(u)` for `z ≥ 0`:
`|g_z(x) - g_z(y)| ≤ |x - y| * (5 + 2 * max |x| |y|)`. -/
private theorem steinG_lip {z : ℝ} (hz : 0 ≤ z) (x y : ℝ) :
    |steinG z x - steinG z y| ≤ |x - y| * (5 + 2 * max |x| |y|) := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (steinG z x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact steinG_lip_of_le hz hxy
  · rw [abs_of_nonneg (sub_nonneg.2 hyx), max_comm |x| |y|]
    exact steinG_lip_of_le hz hyx

/-! ### 1D Berry–Esseen theorem for finite Rademacher sums -/

/-- Stein identity for a finite Rademacher sum `W(ε) = ∑ signVal (ε r) * c r` with unit
variance `∑ c r ^ 2 = 1`: rewrites `P[W ≤ z] - Φ(z)` as a sum of interval-integral differences
of `steinDeriv z`. -/
private theorem rademacher_stein_identity {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hsum : ∑ r, c r ^ 2 = 1) (z : ℝ) :
    (𝔼 ε : Fin ℓ → Bool, if ∑ r, signVal (ε r) * c r ≤ z then (1 : ℝ) else 0) -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z =
      ∑ r, 𝔼 ε : Fin ℓ → Bool,
        c r / 2 * ∫ t in (-c r)..(c r),
          (steinDeriv z (∑ s, signVal (ε s) * c s) -
            steinDeriv z ((∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s) + t)) := by
  set W : (Fin ℓ → Bool) → ℝ := fun ε => ∑ r, signVal (ε r) * c r
  have h1 : (𝔼 ε : Fin ℓ → Bool, if W ε ≤ z then (1 : ℝ) else 0) - cdf (gaussianReal 0 1) z =
      (𝔼 ε : Fin ℓ → Bool, steinDeriv z (W ε)) - 𝔼 ε : Fin ℓ → Bool, W ε * steinSol z (W ε) := by
    rw [← Finset.expect_sub_distrib,
      ← Fintype.expect_const (ι := Fin ℓ → Bool) (cdf (gaussianReal 0 1) z),
      ← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl fun ε _ => by
      simp only [steinDeriv]
      ring
  rw [h1, ← one_mul (𝔼 ε, steinDeriv z (W ε)), ← hsum, Finset.sum_mul,
    show (𝔼 ε : Fin ℓ → Bool, W ε * steinSol z (W ε)) =
      ∑ r, 𝔼 ε : Fin ℓ → Bool, signVal (ε r) * c r * steinSol z (W ε) by
      simp_rw [W, Finset.sum_mul, Finset.expect_sum_comm],
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_expect, expect_signVal_mul_rademacher c r (steinSol z),
    ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun ε _ => ?_
  set Wr : ℝ := ∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s
  have hftc := intervalIntegrable_and_integral_steinDeriv z (a := Wr + -c r) (b := Wr + c r)
    (by linarith [hc r])
  rw [show c r ^ 2 * steinDeriv z (W ε) = c r / 2 * ∫ _t in (-c r)..(c r), steinDeriv z (W ε) by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring,
    sub_eq_add_neg Wr (c r), ← hftc.2,
    ← intervalIntegral.integral_comp_add_left (f := steinDeriv z) Wr, ← mul_sub,
    ← intervalIntegral.integral_sub intervalIntegrable_const
      (by simpa only [add_sub_cancel_left] using hftc.1.comp_add_left Wr)]

/-- Pointwise bound on the Stein interval integral when perturbing `Wr` by `s * cr` (`|s| = 1`). -/
private theorem abs_half_mul_integral_steinDeriv_sub_le {z cr Wr s : ℝ} (hz : 0 ≤ z)
    (hcr : 0 ≤ cr) (hs : |s| = 1) :
    |cr / 2 * ∫ t in (-cr)..cr, (steinDeriv z (Wr + s * cr) - steinDeriv z (Wr + t))| ≤
      cr ^ 2 * (2 * cr * (5 + 2 * (|Wr| + cr)) +
        if z - 2 * cr ≤ Wr + s * cr ∧ Wr + s * cr ≤ z + 2 * cr then (1 : ℝ) else 0) := by
  set w := Wr + s * cr
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ cr / 2), ← Real.norm_eq_abs,
    show cr ^ 2 * (2 * cr * (5 + 2 * (|Wr| + cr)) +
        if z - 2 * cr ≤ w ∧ w ≤ z + 2 * cr then (1 : ℝ) else 0) =
      cr / 2 * ((2 * cr * (5 + 2 * (|Wr| + cr)) +
        if z - 2 * cr ≤ w ∧ w ≤ z + 2 * cr then (1 : ℝ) else 0) * |cr - -cr|) by
      rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * cr)]
      ring]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_) (by linarith)
  rw [uIoc_of_le (by linarith)] at ht
  have ht_abs : |t| ≤ cr := abs_le.2 ⟨ht.1.le, ht.2⟩
  have hsc : |s * cr| = cr := by rw [abs_mul, hs, one_mul, abs_of_nonneg hcr]
  have hdiff_x : |w - (Wr + t)| ≤ 2 * cr := by
    rw [show w - (Wr + t) = s * cr - t by ring]
    linarith [abs_sub (s * cr) t]
  have hmax_x : max |w| |Wr + t| ≤ |Wr| + cr :=
    max_le (by linarith [abs_add_le Wr (s * cr)]) (by linarith [abs_add_le Wr t])
  have hsmooth : |steinG z w - steinG z (Wr + t)| ≤ 2 * cr * (5 + 2 * (|Wr| + cr)) :=
    (steinG_lip hz w (Wr + t)).trans (mul_le_mul hdiff_x (by linarith)
      (by linarith [le_max_left |w| |Wr + t|, abs_nonneg w]) (by linarith))
  have hind : |(if w ≤ z then (1 : ℝ) else 0) - (if Wr + t ≤ z then (1 : ℝ) else 0)| ≤
      if z - 2 * cr ≤ w ∧ w ≤ z + 2 * cr then (1 : ℝ) else 0 := by
    have hdist := abs_le.1 hdiff_x
    split_ifs <;> grind
  rw [Real.norm_eq_abs, show steinDeriv z w - steinDeriv z (Wr + t) =
      (steinG z w - steinG z (Wr + t)) +
        ((if w ≤ z then (1 : ℝ) else 0) - (if Wr + t ≤ z then (1 : ℝ) else 0)) by
    simp only [steinDeriv, steinG]
    ring]
  exact (abs_add_le _ _).trans (add_le_add hsmooth hind)

/-- Per-coordinate Stein error bound in the proof of `rademacher_berryEsseen_nonneg`. -/
private theorem rademacher_berryEsseen_coord_le {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hsum : ∑ r, c r ^ 2 = 1) {z : ℝ} (hz : 0 ≤ z) (r : Fin ℓ) :
    |𝔼 ε : Fin ℓ → Bool, c r / 2 * ∫ t in (-c r)..(c r),
        (steinDeriv z (∑ s, signVal (ε s) * c s) -
          steinDeriv z ((∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s) + t))| ≤
      22 * c r ^ 3 + 8 * (∑ s, c s ^ 3) * c r ^ 2 := by
  set W : (Fin ℓ → Bool) → ℝ := fun ε => ∑ s, signVal (ε s) * c s
  set Wr : (Fin ℓ → Bool) → ℝ := fun ε => ∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s
  have hcr_le1 : c r ≤ 1 := by
    nlinarith [hc r,
      (Finset.single_le_sum (fun s _ => sq_nonneg (c s)) (Finset.mem_univ r)).trans_eq hsum]
  have hWr_abs : (𝔼 ε : Fin ℓ → Bool, |Wr ε|) ≤ 1 := by
    have hWr_eq (ε : Fin ℓ → Bool) : Wr ε = ∑ s, signVal (ε s) * Function.update c r 0 s := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self, mul_zero,
        zero_add]
      exact Finset.sum_congr rfl fun s hs => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    simpa only [hWr_eq] using expect_abs_rademacherSum_le_one
      ((Finset.sum_le_sum fun s _ => by
        rcases eq_or_ne s r with rfl | hsr
        · simp [sq_nonneg]
        · simp [hsr]).trans_eq hsum)
  change |𝔼 ε : Fin ℓ → Bool, c r / 2 * ∫ t in (-c r)..(c r),
      (steinDeriv z (W ε) - steinDeriv z (Wr ε + t))| ≤ _
  refine ((Finset.abs_expect_le Finset.univ _).trans
    (Finset.expect_le_expect (g := fun ε => c r ^ 2 * (2 * c r * (5 + 2 * (|Wr ε| + c r)) +
      if z - 2 * c r ≤ W ε ∧ W ε ≤ z + 2 * c r then (1 : ℝ) else 0)) fun ε _ => ?_)).trans ?_
  · rw [show W ε = Wr ε + signVal (ε r) * c r by
      simp only [W, Wr]
      rw [← Finset.add_sum_erase Finset.univ (fun s => signVal (ε s) * c s)
        (Finset.mem_univ r), add_comm]]
    exact abs_half_mul_integral_steinDeriv_sub_le hz (hc r) (abs_signVal (ε r))
  · rw [← Finset.mul_expect, Finset.expect_add_distrib, ← Finset.mul_expect,
      Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
      Finset.expect_add_distrib, Fintype.expect_const,
      show 22 * c r ^ 3 + 8 * (∑ s, c s ^ 3) * c r ^ 2 =
        c r ^ 2 * (22 * c r + 8 * ∑ s, c s ^ 3) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [
      (mul_le_mul_of_nonneg_left (by linarith : 5 + 2 * ((𝔼 ε : Fin ℓ → Bool, |Wr ε|) + c r) ≤ 9)
        (by linarith [hc r] : 0 ≤ 2 * c r)).trans_eq (show 2 * c r * 9 = 18 * c r by ring),
      (rademacher_antiConcentration hc hsum (by linarith [hc r]) :
        (𝔼 ε : Fin ℓ → Bool, if z - 2 * c r ≤ W ε ∧ W ε ≤ z + 2 * c r then (1 : ℝ) else 0) ≤
        (z + 2 * c r - (z - 2 * c r)) + 8 * ∑ r, c r ^ 3)]) (sq_nonneg _)

/-- 1D Berry–Esseen bound for `z ≥ 0` via Stein's method. -/
private theorem rademacher_berryEsseen_nonneg {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hsum : ∑ r, c r ^ 2 = 1) {z : ℝ} (hz : 0 ≤ z) :
    |(𝔼 ε : Fin ℓ → Bool, if ∑ r, signVal (ε r) * c r ≤ z then (1 : ℝ) else 0) -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z| ≤
    30 * ∑ r, c r ^ 3 := by
  rw [rademacher_stein_identity hc hsum z]
  refine ((Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun r _ => rademacher_berryEsseen_coord_le hc hsum hz r)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  ring

/-- **1D Berry–Esseen theorem for finite Rademacher sums** via Stein's method
[Berry1941, Esseen1942, Stein1972]: for nonnegative weights with `∑ c r ^ 2 = 1`, the Kolmogorov
distance between `∑ signVal (ε r) c r` and the standard Gaussian is at most `30 ∑ c r ^ 3`.

The constant `30` is non-optimal (the classical theorem holds with a smaller universal constant),
but achieves the optimal linear third-moment rate `O(∑ c r ^ 3)` with a self-contained Stein-method
proof. -/
theorem rademacher_berryEsseen {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hsum : ∑ r, c r ^ 2 = 1) (z : ℝ) :
    |(𝔼 ε : Fin ℓ → Bool, if ∑ r, signVal (ε r) * c r ≤ z then (1 : ℝ) else 0) -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z| ≤
    30 * ∑ r, c r ^ 3 := by
  rcases le_or_gt 0 z with hz | hz
  · exact rademacher_berryEsseen_nonneg hc hsum hz
  · set W : (Fin ℓ → Bool) → ℝ := fun ε => ∑ r, signVal (ε r) * c r
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    obtain ⟨η, hη_pos, hη_le, hiff⟩ :=
      exists_pos_le_iff_lt W (-z) (min (-z) ε') (lt_min (by linarith) hε')
    have hprob : (𝔼 ε : Fin ℓ → Bool, if W ε ≤ z then (1 : ℝ) else 0) =
        1 - 𝔼 ε : Fin ℓ → Bool, if W ε ≤ -z - η then (1 : ℝ) else 0 := by
      rw [← Fintype.expect_comp_not (fun ε : Fin ℓ → Bool => if W ε ≤ z then (1 : ℝ) else 0),
        eq_sub_iff_add_eq, ← Finset.expect_add_distrib]
      refine (Finset.expect_congr rfl fun ε _ => ?_).trans (Fintype.expect_const (1 : ℝ))
      simp only [show W (fun r => !ε r) = -W ε by
          simp only [W, signVal_not, neg_mul, Finset.sum_neg_distrib],
        show (-W ε ≤ z) ↔ ¬ W ε < -z from ⟨fun h => by linarith, fun h => by linarith⟩, hiff ε]
      split_ifs <;> norm_num
    have hcdf_diff : |cdf (gaussianReal 0 1) (-z) - cdf (gaussianReal 0 1) (-z - η)| ≤ ε' := by
      rw [abs_of_nonneg (sub_nonneg.2 (monotone_cdf (gaussianReal 0 1) (by linarith)))]
      have hanti := gaussianReal_real_Iic_add_le 0 (-z - η) one_ne_zero hη_pos.le
      rw [← cdf_eq_real, ← cdf_eq_real, sub_add_cancel] at hanti
      have hsqrt_ge1 : (1 : ℝ) ≤ √(2 * Real.pi * (1 : ℝ≥0)) :=
        Real.one_le_sqrt.2 (by
          simp only [NNReal.coe_one, mul_one]
          linarith [Real.pi_gt_three])
      linarith [div_le_self hη_pos.le hsqrt_ge1, hη_le.trans (min_le_right _ _)]
    rw [show (𝔼 ε : Fin ℓ → Bool, if W ε ≤ z then (1 : ℝ) else 0) - cdf (gaussianReal 0 1) z =
        (cdf (gaussianReal 0 1) (-z) - cdf (gaussianReal 0 1) (-z - η)) -
          ((𝔼 ε : Fin ℓ → Bool, if W ε ≤ -z - η then (1 : ℝ) else 0) -
            cdf (gaussianReal 0 1) (-z - η)) by
      rw [hprob, show cdf (gaussianReal 0 1) z = 1 - cdf (gaussianReal 0 1) (-z) by
        simpa only [neg_neg] using cdf_gaussianReal_neg one_ne_zero (-z)]
      ring]
    linarith [rademacher_berryEsseen_nonneg hc hsum (z := -z - η)
        (by linarith [hη_le.trans (min_le_left _ _)]),
      abs_sub (cdf (gaussianReal 0 1) (-z) - cdf (gaussianReal 0 1) (-z - η))
        ((𝔼 ε : Fin ℓ → Bool, if W ε ≤ -z - η then (1 : ℝ) else 0) -
          cdf (gaussianReal 0 1) (-z - η))]

/-- Anderson's inequality in CDF/erf form: any interval of half-width `B / σ` has standard
Gaussian mass at most `gaussianErf (B / (√2 * σ))`. -/
private theorem cdf_gaussianReal_sub_le_gaussianErf {σ θ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) :
    cdf (gaussianReal 0 1) ((θ + B) / σ) - cdf (gaussianReal 0 1) ((θ - B) / σ) ≤
      gaussianErf (B / (√2 * σ)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_Icc (p q : ℝ) (hpq : p ≤ q) :
      cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) p = (gaussianReal 0 1).real (Icc p q) := by
    rw [cdf_eq_real, cdf_eq_real, ← measureReal_sdiff (Iic_subset_Iic.2 hpq) measurableSet_Iic,
      Iic_sdiff_Iic, measureReal_congr Ioc_ae_eq_Icc]
  rw [hcdf_Icc _ _ (div_le_div_of_nonneg_right (by linarith) hσ.le), sub_div, add_div]
  refine (ENNReal.toReal_mono (measure_ne_top _ _)
    (by simpa only [zero_sub, zero_add] using gaussianReal_Icc_le 0 1 (θ / σ) (B / σ))).trans_eq ?_
  rw [← Measure.real_def, ← hcdf_Icc (-(B / σ)) (B / σ) (by linarith [div_nonneg hB hσ.le]),
    cdf_gaussianReal_neg one_ne_zero (B / σ), gaussianErf_eq_two_mul_cdf_sub_one,
    show √2 * (B / (√2 * σ)) = B / σ by
      have : √(2 : ℝ) ≠ 0 := by positivity
      field_simp]
  ring

/-- **Centered-interval anti-concentration** for a finite Rademacher sum:
`Pr[|∑ signVal (ε r) D r - θ| < B] ≤ gaussianErf (B / √(2 V)) + 60 (∑ D r ^ 3) / V ^ (3 / 2)`,
where `V = ∑ D r ^ 2 > 0` (consequence of `rademacher_berryEsseen` and Gaussian Anderson
inequality). -/
theorem rademacher_abs_sub_lt_le_gaussianErf {ℓ : ℕ} {D : Fin ℓ → ℝ} (hD : ∀ r, 0 ≤ D r)
    (hV : 0 < ∑ r, D r ^ 2) (θ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (𝔼 ε : Fin ℓ → Bool, if |∑ r, signVal (ε r) * D r - θ| < B then (1 : ℝ) else 0) ≤
    gaussianErf (B / √(2 * ∑ r, D r ^ 2)) +
      60 * (∑ r, D r ^ 3) / (∑ r, D r ^ 2) ^ (3 / 2 : ℝ) := by
  set V : ℝ := ∑ r, D r ^ 2
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · simp only [show ∀ x : ℝ, ¬ |x| < 0 from fun x => not_lt.2 (abs_nonneg x), ↓reduceIte,
      Finset.expect_const_zero, zero_div, show gaussianErf 0 = 0 by simp [gaussianErf], zero_add]
    exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => pow_nonneg (hD r) 3))
      (Real.rpow_nonneg hV.le _)
  · set σ : ℝ := √V
    have hσ_pos : 0 < σ := Real.sqrt_pos.2 hV
    let c : Fin ℓ → ℝ := fun r => D r / σ
    have hc : ∀ r, 0 ≤ c r := fun r => div_nonneg (hD r) hσ_pos.le
    have hsum_c : ∑ r, c r ^ 2 = 1 := by
      simp only [c, div_pow, σ, Real.sq_sqrt hV.le, ← Finset.sum_div]
      exact div_self hV.ne'
    have hcube_c : ∑ r, c r ^ 3 = (∑ r, D r ^ 3) / V ^ (3 / 2 : ℝ) := by
      simp only [c, div_pow, ← Finset.sum_div, show σ ^ 3 = V ^ (3 / 2 : ℝ) by
        rw [show σ = V ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow V, ← Real.rpow_natCast,
          ← Real.rpow_mul hV.le]
        norm_num]
    set W : (Fin ℓ → Bool) → ℝ := fun ε => ∑ r, signVal (ε r) * c r
    set lo : ℝ := (θ - B) / σ
    set hi : ℝ := (θ + B) / σ
    obtain ⟨η, hη_pos, hη_le, hiff_hi⟩ := exists_pos_le_iff_lt W hi (hi - lo)
      (sub_pos.2 (div_lt_div_of_pos_right (by linarith) hσ_pos))
    have hprob_eq :
        (𝔼 ε : Fin ℓ → Bool, if |∑ r, signVal (ε r) * D r - θ| < B then (1 : ℝ) else 0) =
        (𝔼 ε : Fin ℓ → Bool, if W ε ≤ hi - η then (1 : ℝ) else 0) -
          𝔼 ε : Fin ℓ → Bool, if W ε ≤ lo then (1 : ℝ) else 0 := by
      rw [← Finset.expect_sub_distrib]
      refine Finset.expect_congr rfl fun ε _ => ?_
      have habs_iff : |∑ r, signVal (ε r) * D r - θ| < B ↔ lo < W ε ∧ W ε ≤ hi - η := by
        rw [show ∑ r, signVal (ε r) * D r = σ * W ε by
            simp only [W, c, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by field_simp [hσ_pos.ne'],
          abs_lt, ← hiff_hi ε, div_lt_iff₀ hσ_pos, lt_div_iff₀ hσ_pos]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [if_congr habs_iff rfl rfl]
      split_ifs <;> grind
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) V, hprob_eq, mul_div_assoc, ← hcube_c]
    linarith [(abs_le.1 (rademacher_berryEsseen hc hsum_c (hi - η))).2,
      (abs_le.1 (rademacher_berryEsseen hc hsum_c lo)).1,
      monotone_cdf (gaussianReal 0 1) (by linarith : hi - η ≤ hi),
      cdf_gaussianReal_sub_le_gaussianErf (θ := θ) hσ_pos hB_pos.le]

end Cslib.BitString
