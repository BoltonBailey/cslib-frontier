/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy Coefficient Bounds, Pringsheim's Theorem, and Exponential Growth

This module develops complex-analytic foundations for coefficient asymptotics of generating
functions, following `[FlajoletSedgewick2009, Section IV.3, pp. 240–246]`:

* **Pringsheim's Theorem** (`[FlajoletSedgewick2009, Section IV.3, Theorem IV.6, p. 240]`):
  `Cslib.Combinatorics.Analytic.pringsheim_no_analytic_continuation` and
  `Cslib.Combinatorics.Analytic.pringsheim_not_analyticAt` prove that a power series with
  nonnegative real coefficients and finite positive radius of convergence `R` admits no analytic
  continuation across the positive real point `R` (using the shared recentered-coefficient lower
  bound `Cslib.Combinatorics.Analytic.le_norm_changeOrigin_ofScalars`, following Note IV.13,
  pp. 240, 242).
* **Exponential Growth Formula** (`[FlajoletSedgewick2009, Section IV.3, Theorem IV.7 & Eq. (17) /
  Note IV.14, p. 244]`):
  `Cslib.Combinatorics.Analytic.exponential_growth_formula` equates the radius of convergence to
  the supremum radius of open disks on which `f` admits an analytic continuation (`g =ᶠ[𝓝 0] f`)
  and deduces `limsup ‖p.coeff n‖ ^ (1 / n) = R⁻¹`;
  `Cslib.Combinatorics.Analytic.exponential_growth_formula_of_nonneg` combines this with
  Pringsheim's theorem to equate `R` for nonnegative-coefficient series to the supremum radius of
  positive-real analytic continuation (`∀ x ≥ 0, ENNReal.ofReal x < r → AnalyticAt ℂ g (x : ℂ)`),
  yielding `limsup a n ^ (1 / n) = R⁻¹`. Both call the real-valued Cauchy–Hadamard formula
  `Cslib.Combinatorics.Analytic.limsup_norm_coeff_rpow_eq_inv_radius` (Eq. (17) & Note IV.14,
  proved over any `NontriviallyNormedField` from Mathlib's
  `FormalMultilinearSeries.radius_inv_eq_limsup`).
* **Derived Cauchy / saddle-point coefficient bounds** (`[FlajoletSedgewick2009, Section IV.3,
  Proposition IV.1 Eq. (18), p. 246]`): `Cslib.Combinatorics.Analytic.norm_coeff_le_div_pow` proves
  the individual-circle bound `‖p.coeff n‖ ≤ M / r ^ n` for `DiffContOnCl ℂ f (Metric.ball 0 r)`
  (omitting the infimum over `r` and the nonnegative specialization Eq. (19)), and
  `Cslib.Combinatorics.Analytic.isBigO_coeff_inv_pow` deduces `p.coeff n = O(r⁻¹ ^ n)` by
  compactness of `Metric.sphere 0 r`.

## Main results

* `Cslib.Combinatorics.Analytic.norm_coeff_le_div_pow`: Cauchy's coefficient bound
  `‖p.coeff n‖ ≤ M / r ^ n` from a boundary sup-norm bound on `Metric.sphere 0 r`.
* `Cslib.Combinatorics.Analytic.isBigO_coeff_inv_pow`: exponential decay `p.coeff n = O(r⁻¹ ^ n)`
  for any function continuous on `Metric.closedBall 0 r` and differentiable on `Metric.ball 0 r`.
* `Cslib.Combinatorics.Analytic.le_norm_changeOrigin_ofScalars`: termwise nonnegative lower
  bound on re-centered power series coefficients `p.changeOrigin x₀`.
* `Cslib.Combinatorics.Analytic.pringsheim_no_analytic_continuation`: Pringsheim's Theorem ruling
  out any analytic continuation across `z = R` for nonnegative power series of radius `R`.
* `Cslib.Combinatorics.Analytic.pringsheim_not_analyticAt`: specialization showing `f` itself is
  not analytic at `z = R`.
* `Cslib.Combinatorics.Analytic.limsup_norm_coeff_rpow_eq_inv_radius`: real-valued
  Cauchy–Hadamard formula `limsup ‖p.coeff n‖ ^ (1 / n) = R⁻¹` when `p.radius = ENNReal.ofReal R`
  (Eq. (17) / Note IV.14).
* `Cslib.Combinatorics.Analytic.exponential_growth_formula`: Theorem IV.7 (general
  disk-analyticity supremum form) `limsup ‖p.coeff n‖ ^ (1 / n) = R⁻¹`.
* `Cslib.Combinatorics.Analytic.exponential_growth_formula_of_nonneg`: Theorem IV.7 (nonnegative
  positive-real-analyticity supremum form via Pringsheim) `limsup a n ^ (1 / n) = R⁻¹`.

## References

* `[FlajoletSedgewick2009, Section IV.3, Theorem IV.6 (p. 240; Note IV.13, pp. 240, 242),
  Theorem IV.7 & Eq. (17) / Note IV.14 (p. 244), and Proposition IV.1 Eq. (18) (p. 246)]`
-/

public section

open Complex Metric Set Filter Asymptotics
open scoped Topology NNReal ENNReal Real

namespace Cslib.Combinatorics.Analytic

section CauchyCoefficients

/-- **Cauchy's coefficient inequality**: under `DiffContOnCl ℂ f (ball 0 r)` with `0 < r` and
`‖f z‖ ≤ M` on `sphere 0 r`, the `n`-th Taylor coefficient at `0` satisfies
`‖p.coeff n‖ ≤ M / r ^ n`. -/
theorem norm_coeff_le_div_pow {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball 0 r)) (hp : HasFPowerSeriesAt f p 0)
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖p.coeff n‖ ≤ M / r ^ n := by
  have hEq := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hM
  rw [hEq, FormalMultilinearSeries.coeff_ofScalars, norm_div, Complex.norm_natCast]
  calc
    ‖iteratedDeriv n f 0‖ / (n.factorial : ℝ)
        ≤ (n.factorial * M / r ^ n) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right hder hfac_pos.le
    _ = M / r ^ n := by field_simp [hfac_pos.ne']

/-- **Exponential coefficient bound on a disk**: if `f` is continuous on `closedBall 0 r` and
differentiable on `ball 0 r` (`0 < r`) with Taylor series `p` at `0`, then
`p.coeff n = O(r⁻¹ ^ n)`. -/
theorem isBigO_coeff_inv_pow {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball 0 r)) (hp : HasFPowerSeriesAt f p 0) :
    (fun n : ℕ => p.coeff n) =O[atTop] fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  have hcont : ContinuousOn (fun z => ‖f z‖) (sphere (0 : ℂ) r) :=
    (hf.continuousOn_ball.mono sphere_subset_closedBall).norm
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hcont
  refine IsBigO.of_bound (max M 0) (.of_forall fun n => ?_)
  have hbound : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ max M 0 := fun z hz =>
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)).trans (le_max_left _ _)
  have hle := norm_coeff_le_div_pow hr hf hp hbound n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv, inv_pow] using hle

end CauchyCoefficients

section Pringsheim

/-- For a scalar power series `p` with nonnegative real coefficients `a n ≥ 0`, every term of the
re-centered series `p.changeOrigin x₀` at `0 ≤ x₀ < p.radius` dominates each individual binomial
contribution `C(k + l, l) * a (k + l) * x₀ ^ l`. -/
theorem le_norm_changeOrigin_ofScalars {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀)
    (hx₀_lt : ENNReal.ofReal x₀ < (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius)
    (k l : ℕ) :
    ((k + l).choose l : ℝ) * a (k + l) * x₀ ^ l ≤
      ‖(FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).changeOrigin (x₀ : ℂ) k‖ := by
  set p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hx₀_rad : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) < (p.changeOriginSeries k).radius := by
    have hnorm : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal x₀ := by
      simp [ENNReal.ofReal_eq_coe_nnreal hx₀, Real.nnNorm_of_nonneg hx₀]
    exact hnorm.symm ▸ hx₀_lt.trans_le (p.le_changeOriginSeries_radius k)
  have hsum := (p.changeOriginSeries k).hasSum (mem_eball_zero_iff.mpr hx₀_rad)
  have hterm : ∀ m : ℕ,
      (p.changeOriginSeries k m (fun _ => (x₀ : ℂ))) (fun _ => (1 : ℂ)) =
        ((((k + m).choose m : ℝ) * a (k + m) * x₀ ^ m : ℝ) : ℂ) := by
    intro m
    simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply,
      FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    have hsingle : ∀ s : { s : Finset (Fin (k + m)) // s.card = m },
        p (k + m) (s.val.piecewise (fun _ => (x₀ : ℂ)) (fun _ => (1 : ℂ))) =
          (a (k + m) : ℂ) * (x₀ : ℂ) ^ m := fun s => by
      simp [p, FormalMultilinearSeries.ofScalars, List.prod_ofFn, Finset.prod_piecewise, s.property]
    simp only [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card { s : Finset (Fin (k + m)) // s.card = m } = (k + m).choose m := by
      rw [Fintype.card_subtype, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    push_cast
    ring
  have hsum_eval : HasSum (fun m : ℕ => ((((k + m).choose m : ℝ) * a (k + m) * x₀ ^ m : ℝ) : ℂ))
      ((p.changeOrigin (x₀ : ℂ) k) (fun _ => (1 : ℂ))) := by
    rw [FormalMultilinearSeries.changeOrigin]
    simpa only [hterm] using hasSum_apply hsum (fun _ => (1 : ℂ))
  have hsum_re := Complex.reCLM.hasSum hsum_eval
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hsum_re
  have hle_re : ((k + l).choose l : ℝ) * a (k + l) * x₀ ^ l ≤
      ((p.changeOrigin (x₀ : ℂ) k) (fun _ => (1 : ℂ))).re := by
    rw [← hsum_re.tsum_eq]
    exact hsum_re.summable.le_tsum l fun m _ => by positivity [ha (k + m)]
  exact hle_re.trans <| (Complex.re_le_norm _).trans <| by simp

/-- **Pringsheim's Theorem**: let `a : ℕ → ℝ` satisfy `a n ≥ 0` for all `n`, and let `f` be
represented on `Metric.ball 0 R` by `∑ a_n z^n` with finite positive radius of convergence
`R` (`p.radius = ENNReal.ofReal R`). Then `f` admits no analytic continuation to any open disk
`Metric.ball (R : ℂ) δ` (`δ > 0`). -/
theorem pringsheim_no_analytic_continuation {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ}
    (hRad : (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius = ENNReal.ofReal R)
    {f g : ℂ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)) 0
      (ENNReal.ofReal R))
    {δ : ℝ} (hδ : 0 < δ) (hg : AnalyticOnNhd ℂ g (ball (R : ℂ) δ))
    (heq : EqOn g f (ball (0 : ℂ) R ∩ ball (R : ℂ) δ)) : False := by
  set p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hR : 0 < R := ENNReal.ofReal_pos.mp hf.r_pos
  set h : ℝ := min (R / 2) (δ / 3)
  have hh_pos : 0 < h := lt_min (half_pos hR) (div_pos hδ (by norm_num))
  have hh_R : h ≤ R / 2 := min_le_left _ _
  have hh_δ : h ≤ δ / 3 := min_le_right _ _
  set x₀ : ℝ := R - h
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀_lt : x₀ < R := by linarith
  let y : ℝ≥0 := ⟨3 * h / 2, by positivity⟩
  let r' : ℝ≥0 := ⟨7 * h / 4, by positivity⟩
  have hxR : dist (x₀ : ℂ) (R : ℂ) = h := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show x₀ - R = -h by ring, abs_neg, abs_of_pos hh_pos]
  have hsub : closedBall (x₀ : ℂ) (r' : ℝ) ⊆ ball (R : ℂ) δ := fun z hz =>
    mem_ball.mpr (by
      linarith [dist_triangle z (x₀ : ℂ) (R : ℂ), mem_closedBall.mp hz, hxR,
        show (r' : ℝ) = 7 * h / 4 from rfl])
  have hg_ps : HasFPowerSeriesOnBall g (cauchyPowerSeries g (x₀ : ℂ) r') (x₀ : ℂ) r' :=
    (hg.differentiableOn.mono hsub).hasFPowerSeriesOnBall
      (NNReal.coe_pos.mp (show (0 : ℝ) < 7 * h / 4 by positivity))
  have hx₀_eNorm : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) < ENNReal.ofReal R := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
    exact ENNReal.coe_lt_coe.mpr (by simpa [Real.nnNorm_of_nonneg hx₀_pos.le] using hx₀_lt)
  have hf_ps := hf.changeOrigin hx₀_eNorm
  rw [zero_add] at hf_ps
  have hx₀_mem : (x₀ : ℂ) ∈ ball (0 : ℂ) R ∩ ball (R : ℂ) δ :=
    ⟨mem_ball_zero_iff.mpr (by simpa [abs_of_pos hx₀_pos] using hx₀_lt),
      mem_ball.mpr (by linarith [hxR])⟩
  have hq_eq : cauchyPowerSeries g (x₀ : ℂ) r' = p.changeOrigin (x₀ : ℂ) :=
    hg_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hf_ps.hasFPowerSeriesAt
      (Filter.eventually_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds hx₀_mem) heq)
  have hy_lt : (y : ℝ≥0∞) < (p.changeOrigin (x₀ : ℂ)).radius :=
    hq_eq ▸ (ENNReal.coe_lt_coe.mpr (show y < r' by
      exact_mod_cast (by linarith : (3 * h / 2 : ℝ) < 7 * h / 4))).trans_le hg_ps.r_le
  have hsum_q := (p.changeOrigin (x₀ : ℂ)).summable_norm_mul_pow hy_lt
  have hbound : ∀ n : ℕ, ‖p n‖ * (x₀ + (y : ℝ)) ^ n ≤
      ∑' k : ℕ, ‖p.changeOrigin (x₀ : ℂ) k‖ * (y : ℝ) ^ k := fun n => by
    have hpn : ‖p n‖ = a n := by
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, FormalMultilinearSeries.coeff_ofScalars,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha n)]
    rw [hpn, add_comm x₀ (y : ℝ), add_pow, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk => ?_).trans
      (hsum_q.sum_le_tsum (Finset.range (n + 1)) fun k _ => by positivity)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hterm := le_norm_changeOrigin_ofScalars ha hx₀_pos.le
      (hRad ▸ (ENNReal.ofReal_lt_ofReal_iff hR).mpr hx₀_lt) k (n - k)
    rw [Nat.add_sub_of_le hkn, Nat.choose_symm hkn] at hterm
    linarith [mul_le_mul_of_nonneg_right hterm (pow_nonneg y.coe_nonneg k)]
  have hrad_ge : ENNReal.ofReal (x₀ + (y : ℝ)) ≤ p.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    exact p.le_radius_of_bound _ (r := ⟨x₀ + y, by positivity⟩) hbound
  have hle : x₀ + (y : ℝ) ≤ R := (ENNReal.ofReal_le_ofReal_iff hR.le).mp (hRad ▸ hrad_ge)
  linarith [show (y : ℝ) = 3 * h / 2 from rfl]

/-- **Pringsheim's Theorem (`AnalyticAt` form)**: a function represented on `Metric.ball 0 R` by a
nonnegative-coefficient power series of radius `R` is not analytic at `R`. -/
theorem pringsheim_not_analyticAt {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ}
    (hRad : (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius = ENNReal.ofReal R)
    {f : ℂ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)) 0
      (ENNReal.ofReal R)) :
    ¬ AnalyticAt ℂ f (R : ℂ) := by
  intro han
  obtain ⟨δ, hδ, hg⟩ := han.exists_ball_analyticOnNhd
  exact pringsheim_no_analytic_continuation ha hRad hf hδ hg (fun _ _ => rfl)

end Pringsheim

section ExponentialGrowth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- **Real Cauchy–Hadamard formula** (`[FlajoletSedgewick2009, Section IV.3, Eq. (17) & Note IV.14,
p. 244]`): if `p` has finite positive radius of convergence `p.radius = ENNReal.ofReal R`
(`0 < R`), then `limsup_{n → ∞} ‖p.coeff n‖ ^ (1 / n) = R⁻¹`. -/
theorem limsup_norm_coeff_rpow_eq_inv_radius {p : FormalMultilinearSeries 𝕜 𝕜 E} {R : ℝ}
    (hR : 0 < R) (hRad : p.radius = ENNReal.ofReal R) :
    limsup (fun n : ℕ => ‖p.coeff n‖ ^ (1 / (n : ℝ))) atTop = R⁻¹ := by
  let u : ℕ → ℝ≥0∞ := fun n => ((‖p n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)
  have hinv : limsup u atTop = ENNReal.ofReal R⁻¹ := by
    rw [← p.radius_inv_eq_limsup, hRad, ← ENNReal.ofReal_inv_of_pos hR]
  have hlt : limsup u atTop < ENNReal.ofReal (R⁻¹ + 1) :=
    hinv ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  have hle : ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal (R⁻¹ + 1) :=
    (eventually_lt_of_limsup_lt hlt).mono fun _ h => h.le
  have hto := ENNReal.limsup_toReal_eq ENNReal.ofReal_ne_top hle
  rw [hinv, ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le)] at hto
  simpa only [u, ENNReal.coe_toReal, NNReal.coe_rpow, coe_nnNorm,
    FormalMultilinearSeries.norm_apply_eq_norm_coef] using hto

private lemma sum_eventuallyEq_of_hasFPowerSeriesAt {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) : p.sum =ᶠ[𝓝 0] f :=
  hp.eventually_hasSum.mono fun z hz => by simpa [FormalMultilinearSeries.sum] using hz.tsum_eq

/-- **Exponential Growth Formula (general analytic-singularity form)**
(`[FlajoletSedgewick2009, Section IV.3, Theorem IV.7, p. 244]`): if `f` has Taylor series `p` at
`0` and `R > 0` is the supremum radius of open disks `Metric.eball 0 r` on which `f` admits an
analytic continuation `g =ᶠ[𝓝 0] f`, then `limsup_{n → ∞} ‖p.coeff n‖ ^ (1 / n) = R⁻¹`. -/
theorem exponential_growth_formula {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ}
    (hR : 0 < R) (hp : HasFPowerSeriesAt f p 0)
    (hRad : sSup {r : ℝ≥0∞ | ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (eball 0 r) ∧ g =ᶠ[𝓝 0] f} =
      ENNReal.ofReal R) :
    limsup (fun n : ℕ => ‖p.coeff n‖ ^ (1 / (n : ℝ))) atTop = R⁻¹ := by
  have hp_rad : p.radius = ENNReal.ofReal R := by
    rw [← hRad]
    refine le_antisymm
      (le_sSup ⟨p.sum, (p.hasFPowerSeriesOnBall hp.radius_pos).analyticOnNhd,
        sum_eventuallyEq_of_hasFPowerSeriesAt hp⟩)
      (sSup_le fun r ⟨g, hg, heq⟩ => ENNReal.le_of_forall_nnreal_lt fun r' hr' => ?_)
    rcases eq_or_ne r' 0 with rfl | hr'_ne
    · exact zero_le
    · have hsub : closedBall (0 : ℂ) (r' : ℝ) ⊆ eball (0 : ℂ) r := fun z hz => by
        rw [mem_eball_zero_iff]
        calc
          ‖z‖ₑ ≤ (r' : ℝ≥0∞) := by
            rw [eNorm_le_coe]
            exact mem_closedBall_zero_iff.mp hz
          _ < r := hr'
      have hg_ps := (hg.differentiableOn.mono hsub).hasFPowerSeriesOnBall
        (pos_iff_ne_zero.mpr hr'_ne)
      have hq_eq : cauchyPowerSeries g 0 r' = p :=
        hg_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hp heq
      exact hq_eq ▸ hg_ps.r_le
  exact limsup_norm_coeff_rpow_eq_inv_radius hR hp_rad

/-- **Exponential Growth Formula (nonnegative-series positive-real form)**
(`[FlajoletSedgewick2009, Section IV.3, Theorem IV.7 & Theorem IV.6, pp. 240, 244]`): if `f` has
nonnegative real Taylor coefficients `a n ≥ 0` at `0` and `R > 0` is the supremum of radii `r`
such that `f` admits a continuation `g =ᶠ[𝓝 0] f` analytic at every nonnegative real `0 ≤ x < r`,
then `limsup_{n → ∞} a n ^ (1 / n) = R⁻¹`. -/
theorem exponential_growth_formula_of_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)) 0)
    (hRad : sSup {r : ℝ≥0∞ | ∃ g : ℂ → ℂ,
        (∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < r → AnalyticAt ℂ g (x : ℂ)) ∧ g =ᶠ[𝓝 0] f} =
      ENNReal.ofReal R) :
    limsup (fun n : ℕ => a n ^ (1 / (n : ℝ))) atTop = R⁻¹ := by
  set p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hp_sum := p.hasFPowerSeriesOnBall hp.radius_pos
  have hp_rad : p.radius = ENNReal.ofReal R := by
    rw [← hRad]
    refine le_antisymm (le_sSup ⟨p.sum, fun x hx hxr => hp_sum.analyticOnNhd (x : ℂ) ?_,
        sum_eventuallyEq_of_hasFPowerSeriesAt hp⟩) (sSup_le fun r ⟨g, hg, heq⟩ => ?_)
    · rw [mem_eball_zero_iff]
      change (‖(x : ℂ)‖₊ : ℝ≥0∞) < p.radius
      simpa [ENNReal.ofReal_eq_coe_nnreal hx, Real.nnNorm_of_nonneg hx] using hxr
    · by_contra hlt
      push Not at hlt
      have hne_top : p.radius ≠ ⊤ := ne_top_of_lt hlt
      set R₀ : ℝ := p.radius.toReal
      have hR₀_pos : 0 < R₀ := ENNReal.toReal_pos hp.radius_pos.ne' hne_top
      have hRad₀ : p.radius = ENNReal.ofReal R₀ := (ENNReal.ofReal_toReal hne_top).symm
      obtain ⟨δ, hδ, hg_ball⟩ := (hg R₀ hR₀_pos.le (hRad₀ ▸ hlt)).exists_ball_analyticOnNhd
      set S₁ : Set ℂ := ((↑) : ℝ → ℂ) '' Ico 0 R₀
      set S₂ : Set ℂ := ball (0 : ℂ) R₀ ∩ ball (R₀ : ℂ) δ
      have hS₁ : IsPreconnected S₁ :=
        isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn
      have hS₂ : IsPreconnected S₂ :=
        ((convex_ball (0 : ℂ) R₀).inter (convex_ball (R₀ : ℂ) δ)).isPreconnected
      set x₁ : ℝ := R₀ - min (R₀ / 2) (δ / 2)
      have hx₁_mem : (x₁ : ℂ) ∈ S₁ ∩ S₂ := by
        have hmin_pos : 0 < min (R₀ / 2) (δ / 2) := lt_min (half_pos hR₀_pos) (half_pos hδ)
        refine ⟨⟨x₁, ⟨by linarith [min_le_left (R₀ / 2) (δ / 2)], by linarith⟩, rfl⟩,
          mem_ball_zero_iff.mpr ?_, mem_ball.mpr ?_⟩
        · rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith [min_le_left (R₀ / 2) (δ / 2)])]
          linarith
        · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            show x₁ - R₀ = -min (R₀ / 2) (δ / 2) by ring, abs_neg, abs_of_pos hmin_pos]
          linarith [min_le_right (R₀ / 2) (δ / 2)]
      have hg_an : AnalyticOnNhd ℂ g (S₁ ∪ S₂) := by
        rintro z (⟨x, ⟨hx0, hxR⟩, rfl⟩ | hz)
        · exact hg x hx0 (((ENNReal.ofReal_lt_ofReal_iff hR₀_pos).mpr hxR).trans (hRad₀ ▸ hlt))
        · exact hg_ball z hz.2
      have hsum_an : AnalyticOnNhd ℂ p.sum (S₁ ∪ S₂) := by
        refine hp_sum.analyticOnNhd.mono ?_
        rw [hRad₀, Metric.eball_ofReal]
        rintro z (⟨x, ⟨hx0, hxR⟩, rfl⟩ | hz)
        · exact mem_ball_zero_iff.mpr (by simpa [abs_of_nonneg hx0] using hxR)
        · exact hz.1
      have heq_on : EqOn g p.sum (S₁ ∪ S₂) :=
        hg_an.eqOn_of_preconnected_of_eventuallyEq hsum_an (hS₁.union' ⟨_, hx₁_mem⟩ hS₂)
          (Or.inl ⟨0, ⟨le_rfl, hR₀_pos⟩, by simp⟩)
          (heq.trans (sum_eventuallyEq_of_hasFPowerSeriesAt hp).symm)
      exact pringsheim_no_analytic_continuation ha hRad₀ (hRad₀ ▸ hp_sum) hδ hg_ball
        (heq_on.mono subset_union_right)
  have hlim := limsup_norm_coeff_rpow_eq_inv_radius hR hp_rad
  have hcoeff : ∀ n : ℕ, ‖p.coeff n‖ = a n := fun n => by
    rw [FormalMultilinearSeries.coeff_ofScalars, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ha n)]
  simpa only [hcoeff] using hlim

end ExponentialGrowth

/-! ### Boundary and non-vacuity checks -/

private example (n : ℕ) :
    ‖(FormalMultilinearSeries.ofScalars ℂ (fun _ : ℕ => (1 : ℂ))).coeff n‖ ≤
      2 / (1 / 2 : ℝ) ^ n := by
  have hp := Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ => 1 / (1 - z)) (ball 0 1) :=
    (differentiableOn_const 1).div ((differentiableOn_const 1).sub differentiableOn_id)
      fun w hw => sub_ne_zero.mpr fun h => by
        have hlt := mem_ball_zero_iff.mp hw
        rw [← h, norm_one] at hlt
        linarith
  have hf : DiffContOnCl ℂ (fun z : ℂ => 1 / (1 - z)) (ball 0 (1 / 2)) :=
    hf_diff.diffContOnCl_ball (closedBall_subset_ball (by norm_num))
  refine norm_coeff_le_div_pow (f := fun z : ℂ => 1 / (1 - z)) (by norm_num) hf
    (by simpa [Pi.one_def] using hp.hasFPowerSeriesAt) (fun z hz => ?_) n
  have hnorm : ‖z‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hz
  have hsub : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, hnorm] at this
    linarith
  rw [one_div, norm_inv]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private example : ¬ AnalyticAt ℂ (fun z : ℂ => 1 / (1 - z)) (1 : ℂ) := by
  have hp := Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero
  have hrad : (FormalMultilinearSeries.ofScalars ℂ fun _ : ℕ => ((1 : ℝ) : ℂ)).radius =
      ENNReal.ofReal 1 := by
    simpa [ENNReal.ofReal_one] using
      FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ (fun _ => (1 : ℂ))
        (r := (1 : ℝ≥0)) one_ne_zero (by simp)
  exact pringsheim_not_analyticAt (a := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hrad
    (by simpa [ENNReal.ofReal_one, Pi.one_def] using hp)

private example :
    limsup (fun n : ℕ =>
      ‖(FormalMultilinearSeries.ofScalars ℂ (fun _ : ℕ => (1 : ℂ))).coeff n‖ ^ (1 / (n : ℝ)))
      atTop = (1 : ℝ)⁻¹ := by
  have hp := Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero
  have hrad : (FormalMultilinearSeries.ofScalars ℂ fun _ : ℕ => ((1 : ℝ) : ℂ)).radius =
      ENNReal.ofReal 1 := by
    simpa [ENNReal.ofReal_one] using
      FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ (fun _ => (1 : ℂ))
        (r := (1 : ℝ≥0)) one_ne_zero (by simp)
  have hsSup : sSup {r : ℝ≥0∞ | ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (eball 0 r) ∧
      g =ᶠ[𝓝 0] fun z : ℂ => 1 / (1 - z)} = ENNReal.ofReal 1 := by
    refine le_antisymm (sSup_le fun r ⟨g, hg, heq⟩ => ?_)
      (le_sSup ⟨fun z : ℂ => 1 / (1 - z), by simpa [ENNReal.ofReal_one] using hp.analyticOnNhd,
        EventuallyEq.rfl⟩)
    by_contra hlt
    push Not at hlt
    have h1_mem : (1 : ℂ) ∈ eball (0 : ℂ) r := by
      simpa [mem_eball_zero_iff, ENNReal.ofReal_one] using hlt
    obtain ⟨δ, hδ, hg_ball⟩ := (hg 1 h1_mem).exists_ball_analyticOnNhd
    have hsub : ball (0 : ℂ) 1 ⊆ eball (0 : ℂ) r := by
      rw [← Metric.eball_ofReal, ENNReal.ofReal_one]
      exact Metric.eball_subset_eball (ENNReal.ofReal_one ▸ hlt.le)
    have heq_on : EqOn g (fun z : ℂ => 1 / (1 - z)) (ball (0 : ℂ) 1) :=
      (hg.mono hsub).eqOn_of_preconnected_of_eventuallyEq
        (by
          have h1 := hp.analyticOnNhd
          rw [← ENNReal.ofReal_one, Metric.eball_ofReal] at h1
          exact h1)
        (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) heq
    exact pringsheim_no_analytic_continuation (a := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hrad
      (by simpa [ENNReal.ofReal_one, Pi.one_def] using hp) hδ hg_ball
      (heq_on.mono inter_subset_left)
  exact exponential_growth_formula one_pos (by simpa [Pi.one_def] using hp.hasFPowerSeriesAt) hsSup

private example :
    limsup (fun n : ℕ => (1 : ℝ) ^ (1 / (n : ℝ))) atTop = (1 : ℝ)⁻¹ := by
  have hp := Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero
  have hsSup : sSup {r : ℝ≥0∞ | ∃ g : ℂ → ℂ,
      (∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < r → AnalyticAt ℂ g (x : ℂ)) ∧
      g =ᶠ[𝓝 0] fun z : ℂ => 1 / (1 - z)} = ENNReal.ofReal 1 := by
    refine le_antisymm (sSup_le fun r ⟨g, hg, heq⟩ => ?_)
      (le_sSup ⟨fun z : ℂ => 1 / (1 - z), fun x hx hxr => hp.analyticOnNhd (x : ℂ) (by
        rw [mem_eball_zero_iff]
        change (‖(x : ℂ)‖₊ : ℝ≥0∞) < 1
        simpa [ENNReal.ofReal_eq_coe_nnreal hx, Real.nnNorm_of_nonneg hx,
          ENNReal.ofReal_one] using hxr), EventuallyEq.rfl⟩)
    by_contra hlt
    push Not at hlt
    have hg_an : AnalyticOnNhd ℂ g (((↑) : ℝ → ℂ) '' Ico 0 1) := by
      rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact hg x hx0 (((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx1).trans hlt)
    have hf_an : AnalyticOnNhd ℂ (fun z : ℂ => 1 / (1 - z)) (((↑) : ℝ → ℂ) '' Ico 0 1) := by
      rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact hp.analyticOnNhd (x : ℂ) (by
        rw [mem_eball_zero_iff]
        change (‖(x : ℂ)‖₊ : ℝ≥0∞) < 1
        simpa [Real.nnNorm_of_nonneg hx0] using hx1)
    have heq_on := hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an
      (isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn)
      ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩ heq
    have hcont : ContinuousAt (fun x : ℝ => (1 - (x : ℂ)) * g (x : ℂ)) 1 :=
      (continuousAt_const.sub Complex.continuous_ofReal.continuousAt).mul
        ((hg 1 zero_le_one hlt).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have h1 : Tendsto (fun x : ℝ => (1 - (x : ℂ)) * g (x : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      tendsto_const_nhds.congr' <|
        Filter.eventually_of_mem (Ico_mem_nhdsLT zero_lt_one) fun x hx => by
          dsimp only
          rw [heq_on ⟨x, hx, rfl⟩, mul_one_div_cancel (sub_ne_zero.mpr (by
            exact_mod_cast hx.2.ne'))]
    have h0 : Tendsto (fun x : ℝ => (1 - (x : ℂ)) * g (x : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact one_ne_zero (tendsto_nhds_unique h1 h0)
  exact exponential_growth_formula_of_nonneg (a := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    one_pos (by simpa [Pi.one_def] using hp.hasFPowerSeriesAt) hsSup

end Cslib.Combinatorics.Analytic
