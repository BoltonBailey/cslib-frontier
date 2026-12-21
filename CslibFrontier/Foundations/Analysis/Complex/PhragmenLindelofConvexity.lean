/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib.Analysis.Complex.PhragmenLindelof`)

public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofStrip
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Basic
import CslibFrontier.Foundations.Analysis.Complex.StripPoissonExtension
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rademacher Convexity Theorems for Vertical Strips

Formalizes Rademacher's Phragmén–Lindelöf strip convexity interpolation for shifted polynomial
powers `‖Q + s‖ ^ α` ([Rademacher1959], §§2–4, pp. 192–197):

* `Cslib.ForMathlib.Complex.rademacher_strip_interpolant`: Theorem 1 of [Rademacher1959] (§2,
  eqs. (2.1)–(2.3)). For `a < b`, `0 < Q + a`, and `γ ≤ δ`, constructs a strip interpolant `φ`
  (`DiffContOnCl`, i.e., analytic on `a < s.re < b` and continuous on `a ≤ s.re ≤ b`; unlike
  [Rademacher1959] §2 which calls `φ` regular analytic on the closed strip, boundary
  analyticity is not needed for Theorems 2 and 2a) with `‖φ(a + it)‖ = ‖Q + a + it‖ ^ γ`,
  `‖φ(b + it)‖ = ‖Q + b + it‖ ^ δ`, `‖Q + s‖ ^ L(s.re) ≤ ‖φ(s)‖`, and logarithmic exponent growth.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow`: Theorem 2 of [Rademacher1959]
  (§3, eqs. (3.1)–(3.4)) when `β ≤ α`.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth`:
  quadratic-exponential growth wrapper for Theorem 2.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_lt`: Theorem 2a of
  [Rademacher1959] (§4, pp. 196–197, eqs. (4.1)–(4.7)) when `α < β`, with explicit constant
  factor `M_Q ^ 2 = (max (((Q + a) / (Q + b)) ^ α) (((Q + b) / (Q + a)) ^ β)) ^ 2`.

## References

* [Rademacher1959], §§2–4, Theorems 1, 2, and 2a (pp. 192–197).
-/

open Complex Filter Real Set InnerProductSpace
open scoped Asymptotics Topology Laplacian

namespace Cslib.ForMathlib.Complex

/-! ### Maximum principle and boundary data helpers -/

private lemma second_deriv_nonpos_of_isLocalMax {φ : ℝ → ℝ} {x₀ : ℝ}
    (hc : ContDiffAt ℝ 2 φ x₀) (hmax : IsLocalMax φ x₀) : deriv (deriv φ) x₀ ≤ 0 := by
  by_contra! hpos
  have hmin : IsLocalMin φ x₀ := isLocalMin_of_deriv_deriv_pos hpos
    (hmax.hasDerivAt_eq_zero (hc.differentiableAt two_ne_zero).hasDerivAt) hc.continuousAt
  have hev : φ =ᶠ[𝓝 x₀] fun _ => φ x₀ := (hmax.and hmin).mono fun _ h => le_antisymm h.1 h.2
  have hd : deriv φ =ᶠ[𝓝 x₀] fun _ => 0 := hev.deriv.trans (by simp [deriv_const'])
  have h0 : deriv (deriv φ) x₀ = 0 := by rw [hd.deriv_eq, deriv_const']
  linarith

private lemma line_second_deriv_eq_iteratedFDeriv {φ : ℂ → ℝ} {s₀ d : ℂ}
    (hc : ContDiffAt ℝ 2 φ s₀) :
    deriv (deriv (fun t : ℝ => φ (s₀ + t • d))) 0 = iteratedFDeriv ℝ 2 φ s₀ ![d, d] := by
  let γ : ℝ → ℂ := fun t => s₀ + t • d
  have hγ0 : γ 0 = s₀ := by simp [γ]
  have hγ_d : ∀ t : ℝ, HasDerivAt γ d t := fun t => by
    simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add s₀
  have hcont_t : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 s₀) :=
    hγ0 ▸ (by fun_prop : ContinuousAt γ 0).tendsto
  have hderiv1 : deriv (φ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ φ (γ t) d := by
    filter_upwards [hcont_t.eventually (hc.eventually (by decide))] with t ht
    exact ((ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_d t)).deriv
  have hf1 : DifferentiableAt ℝ (fun z => fderiv ℝ φ z d) (γ 0) := by
    rw [hγ0]
    exact ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const d)
  have hderiv2 : HasDerivAt (fun t : ℝ => fderiv ℝ φ (γ t) d)
      (fderiv ℝ (fun z => fderiv ℝ φ z d) s₀ d) 0 := by
    simpa only [Function.comp_def, hγ0] using hf1.hasFDerivAt.comp_hasDerivAt 0 (hγ_d 0)
  have hf2 : fderiv ℝ (fun z => fderiv ℝ φ z d) s₀ d = iteratedFDeriv ℝ 2 φ s₀ ![d, d] := by
    rw [iteratedFDeriv_two_apply]
    have hfderiv_d : fderiv ℝ (fun z => fderiv ℝ φ z d) s₀ =
        (ContinuousLinearMap.apply ℝ ℝ d).comp (fderiv ℝ (fderiv ℝ φ) s₀) :=
      (((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const d s₀)).fderiv.trans (by ext; simp)
    rw [hfderiv_d]; rfl
  exact hderiv1.deriv_eq.trans (hderiv2.deriv.trans hf2)

private lemma iteratedFDeriv_two_nonpos_of_isLocalMax {φ : ℂ → ℝ} {s₀ : ℂ}
    (hc : ContDiffAt ℝ 2 φ s₀) (hmax : IsLocalMax φ s₀) (d : ℂ) :
    iteratedFDeriv ℝ 2 φ s₀ ![d, d] ≤ 0 := by
  let γ : ℝ → ℂ := fun t => s₀ + t • d
  have hγ : ContDiffAt ℝ 2 γ 0 :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.of_le le_top
  rw [← line_second_deriv_eq_iteratedFDeriv hc]
  exact second_deriv_nonpos_of_isLocalMax
    ((by simpa [γ] using hc : ContDiffAt ℝ 2 φ (γ 0)).comp 0 hγ)
    ((by simpa [γ] using hmax : IsLocalMax φ (γ 0)).comp_continuous
      (by fun_prop : ContinuousAt γ 0))

private lemma iteratedFDeriv_two_affine_re_mul {lam mu : ℝ} {u : ℂ → ℝ} {s₀ : ℂ}
    (hu : ContDiffAt ℝ 2 u s₀) (d : ℂ) :
    iteratedFDeriv ℝ 2 (fun s => (lam * s.re + mu) * u s) s₀ ![d, d] =
      2 * (lam * d.re) * fderiv ℝ u s₀ d +
        (lam * s₀.re + mu) * iteratedFDeriv ℝ 2 u s₀ ![d, d] := by
  let ℓ : ℂ → ℝ := fun s => lam * s.re + mu
  have hℓ : ContDiffAt ℝ 2 ℓ s₀ :=
    ((contDiff_const.mul Complex.reCLM.contDiff).add contDiff_const).contDiffAt.of_le le_top
  rw [← line_second_deriv_eq_iteratedFDeriv (hℓ.mul hu), ← line_second_deriv_eq_iteratedFDeriv hu]
  let φ : ℝ → ℝ := fun t => u (s₀ + t • d)
  have hφ : ContDiffAt ℝ 2 φ 0 :=
    (by simpa [φ] using hu : ContDiffAt ℝ 2 u (s₀ + (0 : ℝ) • d)).comp 0
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.of_le le_top)
  let g : ℝ → ℝ := fun t => lam * d.re * t + ℓ s₀
  have hgf : (fun t : ℝ => ℓ (s₀ + t • d) * u (s₀ + t • d)) = fun t => g t * φ t := by
    ext t; simp only [g, ℓ, φ, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
  have hd1 :
      deriv (fun t => g t * φ t) =ᶠ[𝓝 (0 : ℝ)] fun t => lam * d.re * φ t + g t * deriv φ t := by
    filter_upwards [hφ.eventually (by decide)] with t ht
    have hg_d : HasDerivAt g (lam * d.re) t := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id t).const_mul (lam * d.re)).add_const (ℓ s₀)
    simpa only [Pi.mul_def, mul_comm (deriv φ t)] using
      (hg_d.mul (ht.differentiableAt two_ne_zero).hasDerivAt).deriv
  have hdφ : DifferentiableAt ℝ (deriv φ) 0 := by
    simpa [fderiv_eq_smul_deriv] using
      (((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const (1 : ℝ)))
  have hder0 : deriv φ 0 = fderiv ℝ u s₀ d := by
    have hγ : HasDerivAt (fun t : ℝ => s₀ + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add s₀
    exact (((by simpa using (hu.differentiableAt two_ne_zero).hasFDerivAt :
      HasFDerivAt u (fderiv ℝ u s₀) (s₀ + (0 : ℝ) • d))).comp_hasDerivAt 0 hγ).deriv
  have hd2 : HasDerivAt (fun t : ℝ => lam * d.re * φ t + g t * deriv φ t)
      (lam * d.re * deriv φ 0 + (lam * d.re * deriv φ 0 + ℓ s₀ * deriv (deriv φ) 0)) 0 := by
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul (lam * d.re)).add_const (ℓ s₀)).mul
      hdφ.hasDerivAt
    simpa [Pi.add_def, Pi.mul_def, g] using
      ((hφ.differentiableAt two_ne_zero).hasDerivAt.const_mul (lam * d.re)).add h2
  rw [hgf, hd1.deriv.eq_of_nhds, hd2.deriv, hder0]
  dsimp [g, ℓ, φ]; ring

private lemma fderiv_re_clog_add_one_pos {Q : ℝ} {s₀ : ℂ} (hre : 0 < ((Q : ℂ) + s₀).re) :
    0 < fderiv ℝ (fun s : ℂ => (Complex.log ((Q : ℂ) + s)).re) s₀ 1 := by
  have hf := (Complex.reCLM.hasFDerivAt.comp s₀
    ((((hasDerivAt_id' s₀).const_add (Q : ℂ)).clog
      (Or.inl hre)).hasFDerivAt.restrictScalars ℝ)).fderiv
  have hval : fderiv ℝ (fun s : ℂ => (Complex.log ((Q : ℂ) + s)).re) s₀ 1 =
      ((1 : ℂ) / ((Q : ℂ) + s₀)).re := by
    simpa [Function.comp_def] using ContinuousLinearMap.ext_iff.mp hf 1
  rw [hval, one_div, Complex.inv_re]
  exact div_pos hre (Complex.normSq_pos.mpr fun h => by simp [h] at hre)

private lemma laplacian_linear_mul_log_contradiction {Q lam mu : ℝ} {H : ℂ → ℂ} {U : Set ℂ}
    {s₀ : ℂ} (hU : IsOpen U) (hs₀ : s₀ ∈ U) (hU_Q : ∀ s ∈ U, 0 < Q + s.re) (hlam : 0 < lam)
    (hdH : DifferentiableOn ℂ H U)
    (hmax : IsLocalMax (fun s : ℂ =>
      (lam * s.re + mu) * (Complex.log ((Q : ℂ) + s)).re - (H s).re) s₀) : False := by
  let u : ℂ → ℝ := fun s => (Complex.log ((Q : ℂ) + s)).re
  have hdLf : DifferentiableOn ℂ (fun s => Complex.log ((Q : ℂ) + s)) U := fun _ hs =>
    ((differentiableAt_id.const_add (Q : ℂ)).clog
      (Or.inl (by simpa using hU_Q _ hs))).differentiableWithinAt
  have hu : HarmonicAt u s₀ := (hdLf.analyticAt (hU.mem_nhds hs₀)).harmonicAt_re
  have hv : HarmonicAt (fun s => (H s).re) s₀ := (hdH.analyticAt (hU.mem_nhds hs₀)).harmonicAt_re
  have hlu : ContDiffAt ℝ 2 (fun s => (lam * s.re + mu) * u s) s₀ :=
    (((contDiff_const.mul Complex.reCLM.contDiff).add contDiff_const).contDiffAt.of_le
      le_top).mul hu.1
  have hΔ_max : Δ ((fun s => (lam * s.re + mu) * u s) - fun s => (H s).re) s₀ ≤ 0 := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    exact add_nonpos (iteratedFDeriv_two_nonpos_of_isLocalMax (hlu.sub hv.1) hmax 1)
      (iteratedFDeriv_two_nonpos_of_isLocalMax (hlu.sub hv.1) hmax I)
  have hΔu : iteratedFDeriv ℝ 2 u s₀ ![1, 1] + iteratedFDeriv ℝ 2 u s₀ ![I, I] = 0 := by
    simpa [laplacian_eq_iteratedFDeriv_complexPlane] using hu.2.eq_of_nhds
  rw [hlu.laplacian_sub hv.1, hv.2.eq_of_nhds, Pi.zero_apply, sub_zero,
    laplacian_eq_iteratedFDeriv_complexPlane] at hΔ_max
  dsimp only at hΔ_max
  rw [iteratedFDeriv_two_affine_re_mul hu.1 1, iteratedFDeriv_two_affine_re_mul hu.1 I] at hΔ_max
  simp only [Complex.one_re, Complex.I_re, mul_one, mul_zero, zero_mul, zero_add] at hΔ_max
  have : 2 * lam * fderiv ℝ u s₀ 1 ≤ 0 := by linear_combination hΔ_max - (lam * s₀.re + mu) * hΔu
  nlinarith [fderiv_re_clog_add_one_pos (by simpa using hU_Q s₀ hs₀ : 0 < ((Q : ℂ) + s₀).re)]

private noncomputable def stripBoundaryBase (α₀ q₀ L y : ℝ) : ℝ :=
  (α₀ / 2) * Real.log (q₀ ^ 2 + (L * y) ^ 2)

private lemma hasDerivAt_stripBoundaryBase {α₀ q₀ L : ℝ} (hq : 0 < q₀) (y : ℝ) :
    HasDerivAt (stripBoundaryBase α₀ q₀ L)
      (α₀ * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)) y := by
  have hden : q₀ ^ 2 + (L * y) ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun v : ℝ => q₀ ^ 2 + (L * v) ^ 2) (2 * L * (L * y)) y := by
    have hlin : HasDerivAt (fun v : ℝ => L * v) L y := by simpa using (hasDerivAt_id y).const_mul L
    convert (hlin.pow 2).const_add (q₀ ^ 2) using 1
    ring
  refine ((hinner.log hden).const_mul (α₀ / 2)).congr_deriv ?_
  change (α₀ / 2) * (2 * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)) =
    α₀ * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)
  ring

private lemma abs_deriv_stripBoundaryBase_le {α₀ q₀ L : ℝ} (hq : 0 < q₀) (hL : 0 ≤ L) (y : ℝ) :
    |α₀ * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)| ≤ |α₀| * L / (2 * q₀) := by
  have hden : 0 < q₀ ^ 2 + (L * y) ^ 2 := by positivity
  have h2ab : 2 * q₀ * |L * y| ≤ q₀ ^ 2 + (L * y) ^ 2 := by
    have hsq := sq_nonneg (q₀ - |L * y|); rw [sub_sq, sq_abs] at hsq; linarith
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
  calc |α₀ * L * (L * y)| * (2 * q₀)
      = |α₀| * L * (2 * q₀ * |L * y|) := by rw [abs_mul, abs_mul, abs_of_nonneg hL]; ring
    _ ≤ |α₀| * L * (q₀ ^ 2 + (L * y) ^ 2) :=
        mul_le_mul_of_nonneg_left h2ab (mul_nonneg (abs_nonneg _) hL)

private lemma abs_stripBoundaryBase_le {α₀ q₀ L : ℝ} (hq : 0 < q₀) (y : ℝ) :
    |stripBoundaryBase α₀ q₀ L y| ≤
      (|α₀| / 2) * (max |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)| + 2) *
        (1 + Real.log (1 + |y|)) := by
  let M₀ : ℝ := max |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)| + 2
  have hden : 0 < q₀ ^ 2 + (L * y) ^ 2 := by positivity
  have hlo : Real.log (q₀ ^ 2) ≤ Real.log (q₀ ^ 2 + (L * y) ^ 2) :=
    Real.log_le_log (sq_pos_of_pos hq) (by nlinarith [sq_nonneg (L * y)])
  have hhi : Real.log (q₀ ^ 2 + (L * y) ^ 2) ≤
      Real.log (q₀ ^ 2 + L ^ 2) + 2 * Real.log (1 + |y|) := by
    have hbd : q₀ ^ 2 + (L * y) ^ 2 ≤ (q₀ ^ 2 + L ^ 2) * (1 + |y|) ^ 2 := by
      have h1 : 1 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
      have h2 : y ^ 2 ≤ (1 + |y|) ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      nlinarith [sq_nonneg q₀, sq_nonneg L]
    calc Real.log (q₀ ^ 2 + (L * y) ^ 2)
        ≤ Real.log ((q₀ ^ 2 + L ^ 2) * (1 + |y|) ^ 2) := Real.log_le_log hden hbd
      _ = Real.log (q₀ ^ 2 + L ^ 2) + 2 * Real.log (1 + |y|) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  have habs_log : |Real.log (q₀ ^ 2 + (L * y) ^ 2)| ≤ M₀ * (1 + Real.log (1 + |y|)) := by
    have hlog_nn : 0 ≤ Real.log (1 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have hM : 0 ≤ max |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (q₀ ^ 2)),
        le_max_left |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)|, mul_nonneg hM hlog_nn],
      by nlinarith [le_abs_self (Real.log (q₀ ^ 2 + L ^ 2)),
        le_max_right |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)|]⟩
  rw [stripBoundaryBase, abs_mul, abs_div, (abs_of_pos two_pos : |(2 : ℝ)| = 2)]
  calc (|α₀| / 2) * |Real.log (q₀ ^ 2 + (L * y) ^ 2)|
      ≤ (|α₀| / 2) * (M₀ * (1 + Real.log (1 + |y|))) := by gcongr
    _ = ((|α₀| / 2) * M₀) * (1 + Real.log (1 + |y|)) := by ring

/-! ### Rademacher Theorem 1: Analytic Strip Interpolant -/

private lemma norm_add_ofReal_pos {a Q : ℝ} (hQ : 0 < Q + a) {s : ℂ} (hsa : a ≤ s.re) :
    0 < ‖(Q : ℂ) + s‖ :=
  lt_of_lt_of_le hQ (by simpa [add_comm] using add_re_le_norm_add_ofReal (Q := Q) hsa)

private lemma abs_log_norm_add_ofReal_le {a b Q : ℝ} (hQ : 0 < Q + a)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    |Real.log ‖(Q : ℂ) + s‖| ≤
      (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1) * (1 + Real.log (1 + |s.im|)) := by
  have hlo : Q + a ≤ ‖(Q : ℂ) + s‖ := by
    simpa [add_comm] using add_re_le_norm_add_ofReal (Q := Q) hsa
  have hhi : ‖(Q : ℂ) + s‖ ≤ (Q + b + 1) * (1 + |s.im|) := by
    have htri : ‖(Q : ℂ) + s‖ ≤ |Q + s.re| + |s.im| := by
      simpa using Complex.norm_le_abs_re_add_abs_im ((Q : ℂ) + s)
    rw [abs_of_pos (by linarith : 0 < Q + s.re)] at htri
    nlinarith [abs_nonneg s.im]
  have h1 : Real.log (Q + a) ≤ Real.log ‖(Q : ℂ) + s‖ := Real.log_le_log hQ hlo
  have h2 : Real.log ‖(Q : ℂ) + s‖ ≤ Real.log (Q + b + 1) + Real.log (1 + |s.im|) :=
    (Real.log_le_log (lt_of_lt_of_le hQ hlo) hhi).trans_eq
      (Real.log_mul (by linarith) (by linarith [abs_nonneg s.im]))
  have hlog_nn : 0 ≤ Real.log (1 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hM : 0 ≤ max |Real.log (Q + a)| |Real.log (Q + b + 1)| :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log (Q + a)),
      le_max_left |Real.log (Q + a)| |Real.log (Q + b + 1)|, mul_nonneg hM hlog_nn],
    by nlinarith [le_abs_self (Real.log (Q + b + 1)),
      le_max_right |Real.log (Q + a)| |Real.log (Q + b + 1)|]⟩

private noncomputable def stripQuadBarrier (a b : ℝ) (z : ℂ) : ℂ :=
  (((b - a) / 2 : ℝ) : ℂ) ^ 2 - (z - (((a + b) / 2 : ℝ) : ℂ)) ^ 2

private lemma stripQuadBarrier_re_ge {a b : ℝ} {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) :
    z.im ^ 2 ≤ (stripQuadBarrier a b z).re := by
  have hre : (stripQuadBarrier a b z).re =
      ((b - a) / 2) ^ 2 - (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 := by
    simp [stripQuadBarrier, sq, Complex.mul_re]; ring
  nlinarith [sq_nonneg ((b - a) / 2), hza, hzb]

private lemma stripBoundary_half (α₀ : ℝ) {q₀ L : ℝ} (hq : 0 < q₀) (hL : 0 < L) :
    ∃ h : ℂ → ℂ, Continuous h ∧ DifferentiableOn ℂ h {z : ℂ | 0 < z.re ∧ z.re < 1} ∧
      (∀ y : ℝ, (h ((y : ℂ) * I)).re = stripBoundaryBase α₀ q₀ L y) ∧
      (∀ y : ℝ, (h (1 + (y : ℂ) * I)).re = 0) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
        |(h z).re| ≤ K * (1 + Real.log (1 + |z.im|)) := by
  let f' : ℝ → ℝ := fun y => α₀ * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)
  let M := (|α₀| / 2) * (max |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)| + 2)
  have hf'_cont : Continuous f' :=
    Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity
  exact exists_strip_harmonic_holomorphic_extension (C := M)
    (hasDerivAt_stripBoundaryBase hq) hf'_cont (abs_stripBoundaryBase_le hq)
    (abs_deriv_stripBoundaryBase_le hq hL.le)

private lemma strip_extension_pullback_bound {L K y₀ t : ℝ} (hL : 0 < L) (hK : 0 ≤ K)
    {M : ℝ} (hM1 : 1 ≤ M) (hMinv : L⁻¹ ≤ M)
    (hb : |y₀| ≤ K * (1 + Real.log (1 + |t| / L))) :
    |y₀| ≤ K * (1 + Real.log M) * (1 + Real.log (1 + |t|)) := by
  have hlog_im : Real.log (1 + |t| / L) ≤ Real.log M + Real.log (1 + |t|) :=
    (Real.log_le_log (by positivity) (by
      have h1 : L⁻¹ * |t| ≤ M * |t| := mul_le_mul_of_nonneg_right hMinv (abs_nonneg _)
      rw [show |t| / L = L⁻¹ * |t| by ring]
      nlinarith)).trans_eq (Real.log_mul (by positivity) (by positivity))
  have hlog_nn : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  calc |y₀| ≤ K * (1 + Real.log M + Real.log (1 + |t|)) :=
        hb.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
    _ ≤ K * (1 + Real.log M) * (1 + Real.log (1 + |t|)) := by
        nlinarith [mul_nonneg hK (mul_nonneg hM_nn hlog_nn)]

private lemma norm_add_line_sq {Q x L : ℝ} (hL : L ≠ 0) {s : ℂ} (hs : s.re = x) (sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) :
    (Q + x) ^ 2 + (L * (sgn * s.im / L)) ^ 2 = ‖(Q : ℂ) + s‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, hs]
  rw [mul_div_cancel₀ _ hL, mul_pow, hsgn, one_mul, sq, sq]

private lemma stripBoundaryBase_eq_log {α₀ Q x L : ℝ} (hL : L ≠ 0) {s : ℂ} (hs : s.re = x)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    stripBoundaryBase α₀ (Q + x) L (sgn * s.im / L) = α₀ * Real.log ‖(Q : ℂ) + s‖ := by
  rw [stripBoundaryBase, norm_add_line_sq hL hs sgn hsgn, Real.log_pow]
  ring

private lemma rademacher_interpolant_core {a b Q γ δ : ℝ} (hab : a < b) (hQ : 0 < Q + a) :
    ∃ H : ℂ → ℂ, Continuous H ∧ DifferentiableOn ℂ H {s : ℂ | a < s.re ∧ s.re < b} ∧
      (∀ s : ℂ, s.re = a → (H s).re = γ * Real.log ‖(Q : ℂ) + s‖) ∧
      (∀ s : ℂ, s.re = b → (H s).re = δ * Real.log ‖(Q : ℂ) + s‖) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        |(H s).re| ≤ K * (1 + Real.log (1 + |s.im|)) := by
  let L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  obtain ⟨h₁, h₁_cont, h₁_hol, h₁_0, h₁_1, K₁, hK₁, hK₁_bd⟩ := stripBoundary_half γ hQ hL
  obtain ⟨h₂, hc₂, hh₂, h₂₀, h₂₁, K₂, hK₂, hb₂⟩ := stripBoundary_half δ (by linarith : 0 < Q + b) hL
  let τ : ℂ → ℂ := fun s => (s - (a : ℂ)) / (L : ℂ)
  refine ⟨fun s => h₁ (τ s) + h₂ (1 - τ s), (h₁_cont.comp (by fun_prop)).add
    (hc₂.comp (by fun_prop)), fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · have hτd : DifferentiableAt ℂ τ s := (differentiableAt_id.sub_const _).div_const _
    have hτ_bd : 0 < (τ s).re ∧ (τ s).re < 1 := (show (τ s).re = (s.re - a) / L by simp [τ]) ▸
      ⟨div_pos (by linarith [hs.1]) hL, (div_lt_one hL).mpr (by linarith [hs.2])⟩
    exact (((h₁_hol.differentiableAt ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
        hτ_bd)).comp s hτd).add
      ((hh₂.differentiableAt ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
        ⟨by simp; linarith [hτ_bd.2], by simp; linarith [hτ_bd.1]⟩)).comp s
        (differentiableAt_const 1 |>.sub hτd))).differentiableWithinAt
  · rw [Complex.add_re, show τ s = ((1 * s.im / L : ℝ) : ℂ) * I from Complex.ext (by simp [τ, hs])
        (by simp [τ]), show 1 - ((1 * s.im / L : ℝ) : ℂ) * I = 1 + ((-s.im / L : ℝ) : ℂ) * I from
        Complex.ext (by simp) (by simp [neg_div]), h₁_0 _, h₂₁ _, add_zero,
      stripBoundaryBase_eq_log hL.ne' hs 1 (one_pow 2)]
  · rw [Complex.add_re, show τ s = 1 + ((s.im / L : ℝ) : ℂ) * I from Complex.ext (by
        simp [τ, hs, show (b - a) / L = 1 from div_self hL.ne']) (by simp [τ]),
      show 1 - (1 + ((s.im / L : ℝ) : ℂ) * I) = ((-1 * s.im / L : ℝ) : ℂ) * I from
        Complex.ext (by simp) (by simp [neg_div]), h₁_1 _, h₂₀ _, zero_add,
      stripBoundaryBase_eq_log hL.ne' hs (-1) (by norm_num)]
  · refine ⟨(K₁ + K₂) * (1 + Real.log (max 1 L⁻¹)), mul_nonneg (add_nonneg hK₁ hK₂)
        (add_nonneg zero_le_one (Real.log_nonneg (le_max_left 1 L⁻¹))), fun s hsa hsb => ?_⟩
    have him : |(τ s).im| = |s.im| / L := by simp [τ, abs_div, abs_of_pos hL]
    have hre1 : 0 ≤ (τ s).re ∧ (τ s).re ≤ 1 := (show (τ s).re = (s.re - a) / L by simp [τ]) ▸
      ⟨div_nonneg (by linarith) hL.le, (div_le_one hL).mpr (by linarith)⟩
    have hb₁ := strip_extension_pullback_bound hL hK₁ (le_max_left 1 L⁻¹) (le_max_right 1 L⁻¹)
      (him ▸ hK₁_bd _ hre1.1 hre1.2)
    have hb₂ := strip_extension_pullback_bound hL hK₂ (le_max_left 1 L⁻¹) (le_max_right 1 L⁻¹)
      ((by simp [Complex.sub_im, him] : |(1 - τ s).im| = |s.im| / L) ▸
        hb₂ _ (by simp; linarith [hre1.2]) (by simp; linarith [hre1.1]))
    exact (abs_add_le _ _).trans ((add_le_add hb₁ hb₂).trans_eq (by ring))

private lemma abs_strip_affine_le {a b γ δ lam mu : ℝ} (hab : a < b)
    (hlin : ∀ σ : ℝ, lam * σ + mu = γ * ((b - σ) / (b - a)) + δ * ((σ - a) / (b - a)))
    {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) : |lam * x + mu| ≤ max |γ| |δ| := by
  have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have hs1 : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self (sub_pos.mpr hab).ne']
  rw [hlin]
  calc |γ * ((b - x) / (b - a)) + δ * ((x - a) / (b - a))|
      ≤ |γ| * ((b - x) / (b - a)) + |δ| * ((x - a) / (b - a)) := by
        simpa [abs_mul, abs_of_nonneg h1, abs_of_nonneg h2] using
          abs_add_le (γ * ((b - x) / (b - a))) (δ * ((x - a) / (b - a)))
    _ ≤ max |γ| |δ| * ((b - x) / (b - a)) + max |γ| |δ| * ((x - a) / (b - a)) := by gcongr <;> simp
    _ = max |γ| |δ| := by rw [← mul_add, hs1, mul_one]

private lemma strip_out_neg_of_quad {a b C₀ ε : ℝ} {u₀ : ℂ → ℝ} (hC₀ : 0 ≤ C₀)
    (hε : 0 < ε) (hu₀ : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → u₀ z ≤ C₀ * (1 + Real.log (1 + |z.im|)))
    {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) (hzt : 1 + 2 * C₀ / ε < |z.im|) :
    u₀ z - ε * (stripQuadBarrier a b z).re ≤ 0 := by
  have hz_t : 1 < |z.im| := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hzt
  have hlog : 1 + Real.log (1 + |z.im|) ≤ 2 * |z.im| := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |z.im|)]
  have hlt : 2 * C₀ < |z.im| * ε := (div_lt_iff₀ hε).mp (by linarith)
  nlinarith [hu₀ z hza hzb, mul_le_mul_of_nonneg_left hlog hC₀,
    stripQuadBarrier_re_ge hza hzb, sq_abs z.im]

private lemma diffContOnCl_add_cpow_const {a b Q : ℝ} (c : ℂ) (hQ : 0 < Q + a) :
    DiffContOnCl ℂ (fun s : ℂ => ((Q : ℂ) + s) ^ c) {s : ℂ | a < s.re ∧ s.re < b} := by
  have hcl : closure {s : ℂ | a < s.re ∧ s.re < b} ⊆ {s : ℂ | a ≤ s.re ∧ s.re ≤ b} :=
    closure_minimal (fun _ hs => ⟨hs.1.le, hs.2.le⟩)
      ((isClosed_Ici.preimage Complex.continuous_re).inter
        (isClosed_Iic.preimage Complex.continuous_re))
  exact ⟨fun _ hs => ((differentiableAt_id.const_add (Q : ℂ)).cpow_const
      (Or.inl (by simp; linarith [hs.1]))).differentiableWithinAt,
    fun _ hs => ((continuousAt_cpow_const (Or.inl (by simp; linarith [(hcl hs).1]))).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt⟩

private lemma strip_exists_localMax {a b T : ℝ} {g : ℂ → ℝ} {s : ℂ} (hsa : a ≤ s.re)
    (hsb : s.re ≤ b) (hgs : 0 < g s) (hcont : ContinuousOn g (Icc a b ×ℂ Icc (-T) T))
    (hout : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → T < |z.im| → g z ≤ 0)
    (hbd : ∀ z : ℂ, z.re = a ∨ z.re = b → g z ≤ 0) :
    ∃ s₀ : ℂ, (a < s₀.re ∧ s₀.re < b) ∧ IsLocalMax g s₀ := by
  have hs_S : s ∈ Icc a b ×ℂ Icc (-T) T :=
    ⟨⟨hsa, hsb⟩, abs_le.mp (not_lt.mp fun h => by linarith [hout s hsa hsb h, hgs])⟩
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn ⟨s, hs_S⟩ hcont
  have hpos : 0 < g s₀ := lt_of_lt_of_le hgs (hmax hs_S)
  have hint : a < s₀.re ∧ s₀.re < b :=
    ⟨lt_of_le_of_ne hs₀.1.1 fun h => by linarith [hbd s₀ (Or.inl h.symm)],
     lt_of_le_of_ne hs₀.1.2 fun h => by linarith [hbd s₀ (Or.inr h)]⟩
  refine ⟨s₀, hint, ?_⟩
  filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hint] with z hz
  exact if hzt : |z.im| ≤ T then hmax ⟨⟨hz.1.le, hz.2.le⟩, abs_le.mp hzt⟩
    else (hout z hz.1.le hz.2.le (not_le.mp hzt)).trans hpos.le

private lemma norm_add_cpow_exp_log_bound {a b Q : ℝ} (c : ℝ) (hQ : 0 < Q + a)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖((Q : ℂ) + s) ^ (c : ℂ)‖ ≤
      Real.exp (|c| * (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1) *
        (1 + Real.log (1 + |s.im|))) := by
  have hpos := norm_add_ofReal_pos hQ hsa
  rw [Complex.norm_cpow_real, Real.rpow_def_of_pos hpos, mul_comm]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul c (Real.log ‖(Q : ℂ) + s‖)).symm ▸
    (mul_le_mul_of_nonneg_left (abs_log_norm_add_ofReal_le hQ hsa hsb)
      (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm))

private lemma strip_affine_mul_log_sub_le {a b Q γ δ lam mu K : ℝ} {H : ℂ → ℂ} (hab : a < b)
    (hQ : 0 < Q + a)
    (hlin : ∀ σ : ℝ, lam * σ + mu = γ * ((b - σ) / (b - a)) + δ * ((σ - a) / (b - a)))
    (hK_bd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |(H z).re| ≤ K * (1 + Real.log (1 + |z.im|))) :
    ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re - (H z).re ≤
        (max |γ| |δ| * (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1) + K) *
          (1 + Real.log (1 + |z.im|)) := by
  intro z hza hzb
  have hb := (abs_mul (lam * z.re + mu) (Real.log ‖(Q : ℂ) + z‖)).symm ▸
    mul_le_mul (abs_strip_affine_le hab hlin hza hzb)
      (abs_log_norm_add_ofReal_le hQ hza hzb) (abs_nonneg _)
      (le_trans (abs_nonneg _) (le_max_left _ _))
  rw [Complex.log_re]
  nlinarith [le_abs_self ((lam * z.re + mu) * Real.log ‖(Q : ℂ) + z‖),
    le_abs_self (-(H z).re), abs_neg (H z).re, hK_bd z hza hzb]

private lemma strip_quad_sub_boundary_nonpos {a b Q γ δ lam mu ε : ℝ} {H : ℂ → ℂ} (hab : a < b)
    (hε : 0 < ε)
    (hlin : ∀ σ : ℝ, lam * σ + mu = γ * ((b - σ) / (b - a)) + δ * ((σ - a) / (b - a)))
    (hH_a : ∀ z : ℂ, z.re = a → (H z).re = γ * Real.log ‖(Q : ℂ) + z‖)
    (hH_b : ∀ z : ℂ, z.re = b → (H z).re = δ * Real.log ‖(Q : ℂ) + z‖)
    {z : ℂ} (hz : z.re = a ∨ z.re = b) :
    (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re - (H z).re -
      ε * (stripQuadBarrier a b z).re ≤ 0 := by
  have hψz : 0 ≤ (stripQuadBarrier a b z).re := (sq_nonneg z.im).trans
    (stripQuadBarrier_re_ge (hz.elim (fun h => h.symm.le) (fun h => h ▸ hab.le))
      (hz.elim (fun h => h ▸ hab.le) (fun h => h.le)))
  have hu_eq : (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re - (H z).re = 0 := by
    rw [Complex.log_re, hlin]
    rcases hz with hz | hz
    · rw [hH_a z hz, hz]; field_simp [(sub_pos.mpr hab).ne']; ring
    · rw [hH_b z hz, hz]; field_simp [(sub_pos.mpr hab).ne']; ring
  linarith [mul_nonneg hε.le hψz]

private lemma continuousOn_strip_quad_sub {a b Q lam mu ε T : ℝ} {H : ℂ → ℂ}
    (hQ : 0 < Q + a) (hH_cont : Continuous H) :
    ContinuousOn (fun z : ℂ => (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re -
      (H z).re - ε * (stripQuadBarrier a b z).re)
      (Icc a b ×ℂ Icc (-T) T) := fun z hz =>
  ((Continuous.continuousAt (by fun_prop) |>.mul (Complex.continuous_re.continuousAt.comp
    ((continuousAt_clog (Or.inl (by simp; linarith [hz.1.1]))).comp
      (continuousAt_const.add continuousAt_id))) |>.sub
    (Complex.continuous_re.comp hH_cont).continuousAt).sub
      (Continuous.continuousAt (by dsimp [stripQuadBarrier]; fun_prop))).continuousWithinAt

private lemma rademacher_strip_interpolant_eq {a b Q γ : ℝ} (hab : a < b) (hQ : 0 < Q + a) :
    ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ {s : ℂ | a < s.re ∧ s.re < b} ∧
      (∀ s : ℂ, a ≤ s.re → s.re ≤ b → φ s ≠ 0) ∧
      (∀ s : ℂ, s.re = a → ‖φ s‖ = ‖(Q : ℂ) + s‖ ^ γ) ∧
      (∀ s : ℂ, s.re = b → ‖φ s‖ = ‖(Q : ℂ) + s‖ ^ γ) ∧
      (∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖(Q : ℂ) + s‖ ^ (γ * ((b - s.re) / (b - a)) + γ * ((s.re - a) / (b - a))) ≤ ‖φ s‖) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖φ s‖ ≤ Real.exp (K * (1 + Real.log (1 + |s.im|))) :=
  ⟨fun s => ((Q : ℂ) + s) ^ (γ : ℂ), diffContOnCl_add_cpow_const (γ : ℂ) hQ,
    fun s hsa _ => by dsimp only; rw [cpow_def_of_ne_zero (fun h => by
      have hre : ((Q : ℂ) + s).re = 0 := by simp [h]
      simp at hre; linarith)]; exact Complex.exp_ne_zero _,
    fun _ _ => Complex.norm_cpow_real _ _, fun _ _ => Complex.norm_cpow_real _ _,
    fun s _ _ => by rw [Complex.norm_cpow_real,
      show γ * ((b - s.re) / (b - a)) + γ * ((s.re - a) / (b - a)) = γ by
        field_simp [(sub_pos.mpr hab).ne']; ring],
    |γ| * (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1), by positivity,
    fun s hsa hsb => norm_add_cpow_exp_log_bound γ hQ hsa hsb⟩

/-- **Rademacher Strip Interpolant** ([Rademacher1959], Theorem 1, pp. 192–194, eqs. (2.1)–(2.3)).

For `a < b`, `0 < Q + a`, and `γ ≤ δ`, constructs a function `φ : ℂ → ℂ` analytic on
`{a < s.re ∧ s.re < b}`, continuous on its closure `{a ≤ s.re ∧ s.re ≤ b}`, nonvanishing there,
matching `‖Q + s‖ ^ γ` on `s.re = a` and `‖Q + s‖ ^ δ` on `s.re = b`, and satisfying
`‖Q + s‖ ^ (γ * ((b - s.re) / (b - a)) + δ * ((s.re - a) / (b - a))) ≤ ‖φ s‖` together with
exponential-logarithmic growth `‖φ s‖ ≤ Real.exp (K * (1 + Real.log (1 + |s.im|)))`.
(Unlike [Rademacher1959], §2, which states regularity on the closed strip, `DiffContOnCl` proves
analyticity on the open strip and continuity on the closed strip, sufficing for Theorems 2/2a.) -/
public theorem rademacher_strip_interpolant {a b Q γ δ : ℝ}
    (hab : a < b) (hQ : 0 < Q + a) (hγδ : γ ≤ δ) :
    ∃ φ : ℂ → ℂ,
      DiffContOnCl ℂ φ {s : ℂ | a < s.re ∧ s.re < b} ∧
      (∀ s : ℂ, a ≤ s.re → s.re ≤ b → φ s ≠ 0) ∧
      (∀ s : ℂ, s.re = a → ‖φ s‖ = ‖(Q : ℂ) + s‖ ^ γ) ∧
      (∀ s : ℂ, s.re = b → ‖φ s‖ = ‖(Q : ℂ) + s‖ ^ δ) ∧
      (∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖(Q : ℂ) + s‖ ^ (γ * ((b - s.re) / (b - a)) + δ * ((s.re - a) / (b - a))) ≤ ‖φ s‖) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖φ s‖ ≤ Real.exp (K * (1 + Real.log (1 + |s.im|))) := by
  rcases hγδ.eq_or_lt with rfl | hlt
  · exact rademacher_strip_interpolant_eq hab hQ
  obtain ⟨H, hc, hh, ha, hb, K, hK, hbd⟩ := rademacher_interpolant_core (γ := γ) (δ := δ) hab hQ
  refine ⟨fun s => Complex.exp (H s), ⟨fun s hs => (hh s hs).cexp,
    (Complex.continuous_exp.comp hc).continuousOn⟩, fun _ _ _ => Complex.exp_ne_zero _,
    fun s hs => by rw [Complex.norm_exp, ha s hs, mul_comm, ← Real.rpow_def_of_pos
      (norm_add_ofReal_pos hQ hs.symm.le)],
    fun s hs => by rw [Complex.norm_exp, hb s hs, mul_comm, ← Real.rpow_def_of_pos
      (norm_add_ofReal_pos hQ (hs ▸ hab.le))],
    fun s hsa hsb => ?_, K, hK, fun s hsa hsb => (Complex.norm_exp _).trans_le
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hbd s hsa hsb)))⟩
  by_contra hbad
  push Not at hbad
  let lam := (δ - γ) / (b - a)
  let mu := γ - lam * a
  have hlin : ∀ σ : ℝ, lam * σ + mu = γ * ((b - σ) / (b - a)) + δ * ((σ - a) / (b - a)) :=
    fun σ => by dsimp [lam, mu]; field_simp [(sub_pos.mpr hab).ne']; ring
  let u₀ : ℂ → ℝ := fun z => (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re - (H z).re
  let ψ : ℂ → ℝ := fun z => (stripQuadBarrier a b z).re
  have hu₀ : 0 < u₀ s := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_add_ofReal_pos hQ hsa),
      Real.exp_lt_exp] at hbad
    dsimp [u₀]; rw [Complex.log_re, hlin]; linarith
  let ε := u₀ s / (2 * max (ψ s) 1)
  have hε : 0 < ε := by positivity
  have hεψ : ε * ψ s ≤ u₀ s / 2 := (mul_le_mul_of_nonneg_left
    (le_max_left _ _) hε.le).trans_eq (by dsimp [ε]; field_simp)
  obtain ⟨s₀, hs₀_int, hg_max_loc⟩ := strip_exists_localMax hsa hsb
    (by dsimp [u₀, ψ] at hu₀ hεψ; linarith) (continuousOn_strip_quad_sub hQ hc)
    (fun z hza hzb hzt => strip_out_neg_of_quad (by positivity) hε
      (strip_affine_mul_log_sub_le hab hQ hlin hbd) hza hzb hzt)
    (fun z hz => strip_quad_sub_boundary_nonpos hab hε hlin ha hb hz)
  exact laplacian_linear_mul_log_contradiction (Q := Q) (lam := lam) (mu := mu)
    (H := fun z => H z + (ε : ℂ) * stripQuadBarrier a b z)
    (isOpen_Ioo.preimage Complex.continuous_re) hs₀_int
    (fun _ hz => by linarith [(hz.1 : a < _)])
    (div_pos (sub_pos.mpr hlt) (sub_pos.mpr hab))
    (hh.add (Differentiable.differentiableOn (by dsimp [stripQuadBarrier]; fun_prop)))
    (by simpa only [u₀, ψ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, sub_add_eq_sub_sub] using hg_max_loc)

/-! ### Rademacher Theorem 2 and Theorem 2a -/

private lemma isBigO_exp_exp_mul_log_growth {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a b c D K C₀ : ℝ} (hab : a < b) (hc : c < π / (b - a)) (hK : 0 ≤ K)
    {f : ℂ → E} {g : ℂ → ℂ} {h : ℂ → F}
    (hf : f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
      fun z => Real.exp (D * Real.exp (c * |z.im|)))
    (hg : ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖g s‖ ≤ Real.exp (K * (1 + Real.log (1 + |s.im|)) + C₀))
    (hh : ∀ s : ℂ, ‖h s‖ ≤ ‖g s‖ * ‖f s‖) :
    ∃ c' < π / (b - a), ∃ D',
      h =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
        fun z => Real.exp (D' * Real.exp (c' * |z.im|)) := by
  let c' : ℝ := (max c 0 + π / (b - a)) / 2
  have hc' : c' < π / (b - a) := by
    dsimp [c']; linarith [max_lt hc (div_pos Real.pi_pos (sub_pos.mpr hab))]
  have hc'_pos : 0 < c' := by
    dsimp [c']; linarith [le_max_right c 0, div_pos Real.pi_pos (sub_pos.mpr hab)]
  obtain ⟨M, hM⟩ := hf.bound
  let M' := max M 1
  let D' := max D 0 + K * max 1 c'⁻¹ + max C₀ 0 + max (Real.log M') 0
  refine ⟨c', hc', D', Asymptotics.IsBigO.of_bound 1 ?_⟩
  filter_upwards [hM, eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)]
    with z hfz hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hfz
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖f z‖ ≤ Real.exp (Real.log M' + D * Real.exp (c * |z.im|)) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    exact hfz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h2 : 1 + Real.log (1 + |z.im|) ≤ max 1 c'⁻¹ * Real.exp (c' * |z.im|) := by
    have hm2 : 1 ≤ max 1 c'⁻¹ * c' := (inv_mul_cancel₀ hc'_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) c'⁻¹) hc'_pos.le)
    have hl : 1 + Real.log (1 + |z.im|) ≤ max 1 c'⁻¹ * (1 + c' * |z.im|) := by
      nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |z.im|),
        le_max_left (1 : ℝ) c'⁻¹, abs_nonneg z.im]
    exact hl.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (c' * |z.im|)]) (by positivity))
  have hexp1 : 1 ≤ Real.exp (c' * |z.im|) := Real.one_le_exp (by positivity)
  have hbd_D : D * Real.exp (c * |z.im|) ≤ max D 0 * Real.exp (c' * |z.im|) :=
    mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by dsimp [c']; linarith [le_max_left c 0, hc'_pos]) (abs_nonneg z.im)))
      (Real.exp_pos _).le (le_max_right _ _)
  calc ‖h z‖ ≤ ‖g z‖ * ‖f z‖ := hh z
    _ ≤ Real.exp ((K * (1 + Real.log (1 + |z.im|)) + C₀) +
          (Real.log M' + D * Real.exp (c * |z.im|))) :=
        Real.exp_add _ _ ▸ mul_le_mul (hg z hz.1.le hz.2.le) h1 (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (D' * Real.exp (c' * |z.im|)) := Real.exp_le_exp.mpr (by
        have hK2 := mul_le_mul_of_nonneg_left h2 hK
        dsimp [D']
        linarith [(le_max_left C₀ 0).trans (le_mul_of_one_le_right (le_max_right C₀ 0) hexp1),
          (le_max_left (Real.log M') 0).trans
            (le_mul_of_one_le_right (le_max_right (Real.log M') 0) hexp1)])

private lemma exp_strip_interp_eq {a b A' B' x : ℝ} (hab : a ≠ b) :
    (Real.exp ((b * Real.log A' - a * Real.log B') / (b - a)))⁻¹ *
        Real.exp (-((Real.log B' - Real.log A') / (b - a)) * x) =
      Real.exp (-(((b - x) / (b - a)) * Real.log A' + ((x - a) / (b - a)) * Real.log B')) := by
  rw [← Real.exp_neg, ← Real.exp_add]
  congr 1; have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hne]; ring

private lemma strip_edge_weight_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {E₀ ν C' α₀ x : ℝ} {φ : ℂ → ℂ} {f : ℂ → E} {z : ℂ}
    (hE₀ : 0 < E₀) (hC' : 0 < C') (hpos : 0 < ‖(x : ℂ) + z‖)
    (hE : E₀⁻¹ * Real.exp (-ν * z.re) = C'⁻¹) (hφ : ‖φ z‖ = ‖(x : ℂ) + z‖ ^ (-α₀))
    (hf : ‖f z‖ ≤ C' * ‖(x : ℂ) + z‖ ^ α₀) :
    ‖(((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) * φ z) • f z‖ ≤ 1 := by
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hE₀).le,
    Complex.norm_exp, show (-((ν : ℂ) * z)).re = -ν * z.re by simp, hE, hφ, Real.rpow_neg hpos.le]
  calc C'⁻¹ * (‖(x : ℂ) + z‖ ^ α₀)⁻¹ * ‖f z‖
      ≤ C'⁻¹ * (‖(x : ℂ) + z‖ ^ α₀)⁻¹ * (C' * ‖(x : ℂ) + z‖ ^ α₀) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 1 := by field_simp [hC'.ne', (Real.rpow_pos_of_pos hpos α₀).ne']

private lemma strip_exp_weight_props {a b E₀ ν K : ℝ} (hE₀ : 0 < E₀)
    {φ : ℂ → ℂ} (hφ_dc : DiffContOnCl ℂ φ {z : ℂ | a < z.re ∧ z.re < b})
    (hφ_ub : ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖φ z‖ ≤ Real.exp (K * (1 + Real.log (1 + |z.im|)))) :
    DiffContOnCl ℂ (fun z => ((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) * φ z)
        {z : ℂ | a < z.re ∧ z.re < b} ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) * φ z‖ ≤
        Real.exp (K * (1 + Real.log (1 + |z.im|)) + (Real.log E₀⁻¹ + |ν| * max |a| |b|)) := by
  have hw0 : Differentiable ℂ fun z : ℂ => ((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) :=
    (Complex.differentiable_exp.comp ((differentiable_id.const_mul (ν : ℂ)).neg)).const_mul _
  refine ⟨⟨fun z hz => hw0.differentiableAt.differentiableWithinAt.mul (hφ_dc.differentiableOn z
    hz), fun z hz => hw0.continuous.continuousAt.continuousWithinAt.mul (hφ_dc.continuousOn z hz)⟩,
    fun z hza hzb => ?_⟩
  have hre : -ν * z.re ≤ |ν| * max |a| |b| := (le_abs_self _).trans <|
    (abs_mul (-ν) z.re).symm ▸ abs_neg ν ▸ mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
       by linarith [le_abs_self b, le_max_right |a| |b|]⟩) (abs_nonneg _)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hE₀).le,
    Complex.norm_exp, show (-((ν : ℂ) * z)).re = -ν * z.re by simp, Real.exp_add, Real.exp_add,
    Real.exp_log (inv_pos.mpr hE₀)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (inv_pos.mpr hE₀).le)
    (hφ_ub z hza hzb) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma tendsto_max_rpow_mul_le {A B θa θb C R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθa : 0 ≤ θa) (hθb : 0 ≤ θb)
    (hε : ∀ ε : ℝ, 0 < ε → C ≤ (max A ε) ^ θa * (max B ε) ^ θb * R) :
    C ≤ A ^ θa * B ^ θb * R := by
  have ht : ∀ {X θ : ℝ}, 0 ≤ X → 0 ≤ θ →
      Tendsto (fun ε : ℝ => (max X ε) ^ θ) (𝓝[>] 0) (𝓝 (X ^ θ)) := fun {X θ} hX hθ => by
    simpa [Function.comp_def, max_eq_left hX] using
      ((Real.continuous_rpow_const hθ).tendsto (max X 0)).comp
        ((continuous_const.max continuous_id).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto (((ht hA hθa).mul (ht hB hθb)).mul_const R)
    (eventually_nhdsWithin_of_forall fun ε hε_pos => hε ε hε_pos)

private lemma nonneg_of_strip_edge_bound {E : Type*} [NormedAddCommGroup E]
    {a Q α A : ℝ} (hQ : 0 < Q + a) {f : ℂ → E}
    (hf : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ A * ‖(Q : ℂ) + s‖ ^ α) : 0 ≤ A := by
  have hpos : 0 < ‖(Q : ℂ) + (a : ℂ)‖ ^ α := Real.rpow_pos_of_pos
    (lt_of_lt_of_le (by simpa [Complex.add_re] using hQ) (Complex.re_le_norm _)) α
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf a (Complex.ofReal_re a))) hpos

/-- **Rademacher Strip Convexity** ([Rademacher1959], Theorem 2, p. 195, eqs. (3.1)–(3.4)).

Suppose `a < b`, `0 < Q + a`, and `β ≤ α`. If `f : ℂ → E` is analytic on `{a < s.re ∧ s.re < b}`,
continuous on its closure `{a ≤ s.re ∧ s.re ≤ b}`, satisfies Mathlib's Phragmén–Lindelöf
double-exponential growth condition with exponent `c < π / (b - a)`, and satisfies
`‖f s‖ ≤ A * ‖Q + s‖ ^ α` on `s.re = a` and `‖f s‖ ≤ B * ‖Q + s‖ ^ β` on `s.re = b`, then on the
closed strip `a ≤ s.re ≤ b`,
`‖f s‖ ≤ A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *`
`‖Q + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a)))`. -/
public theorem norm_le_on_closed_strip_of_convex_rpow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q α β A B : ℝ} (hab : a < b) (hQ : 0 < Q + a) (hβα : β ≤ α)
    {f : ℂ → E} (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ c < π / (b - a), ∃ D,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
        fun z => Real.exp (D * Real.exp (c * |z.im|)))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ A * ‖(Q : ℂ) + s‖ ^ α)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ B * ‖(Q : ℂ) + s‖ ^ β) :
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖f s‖ ≤ A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *
        ‖(Q : ℂ) + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a))) := by
  have hA := nonneg_of_strip_edge_bound hQ hleft
  have hB := nonneg_of_strip_edge_bound (by linarith : 0 < Q + b) hright
  obtain ⟨φ, hφ_dc, hφ_nz, hφ_a, hφ_b, hφ_lb, K, hK, hφ_ub⟩ :=
    rademacher_strip_interpolant hab hQ (neg_le_neg hβα)
  obtain ⟨c, hc, D, hfO⟩ := hgrowth
  intro s hsa hsb
  refine tendsto_max_rpow_mul_le hA hB (div_nonneg (by linarith) (by linarith))
    (div_nonneg (by linarith) (by linarith)) fun ε hε_pos => ?_
  have hA' : 0 < max A ε := lt_of_lt_of_le hε_pos (le_max_right _ _)
  have hB' : 0 < max B ε := lt_of_lt_of_le hε_pos (le_max_right _ _)
  let ν := (Real.log (max B ε) - Real.log (max A ε)) / (b - a)
  let E₀ := Real.exp ((b * Real.log (max A ε) - a * Real.log (max B ε)) / (b - a))
  have hE₀ : 0 < E₀ := Real.exp_pos _
  let w : ℂ → ℂ := fun z => ((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) * φ z
  obtain ⟨hw_dc, hw_bd⟩ := strip_exp_weight_props (ν := ν) hE₀ hφ_dc hφ_ub
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hE : ∀ x : ℝ, E₀⁻¹ * Real.exp (-ν * x) =
      ((max A ε) ^ ((b - x) / (b - a)) * (max B ε) ^ ((x - a) / (b - a)))⁻¹ := fun x => by
    dsimp [E₀, ν]
    rw [exp_strip_interp_eq hab.ne, Real.exp_neg, Real.exp_add, Real.rpow_def_of_pos hA',
      Real.rpow_def_of_pos hB', mul_comm _ (Real.log (max A ε)), mul_comm _ (Real.log (max B ε))]
  have hg_strip := PhragmenLindelof.vertical_strip (hw_dc.smul hhol)
    (isBigO_exp_exp_mul_log_growth hab hc hK hfO hw_bd fun z => norm_smul_le (w z) (f z))
    (fun z hz =>
      have hpos := norm_add_ofReal_pos hQ hz.symm.le
      strip_edge_weight_le hE₀ hA' hpos (by simpa [hz, div_self hba_ne] using hE a)
        (hφ_a z hz) ((hleft z hz).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))))
    (fun z hz =>
      have hpos := norm_add_ofReal_pos hQ (hz ▸ hab.le)
      strip_edge_weight_le hE₀ hB' hpos (by simpa [hz, div_self hba_ne] using hE b)
        (hφ_b z hz) ((hright z hz).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))))
    hsa hsb
  have hpos := norm_add_ofReal_pos hQ hsa
  have hφ_inv : ‖φ s‖⁻¹ ≤
      ‖(Q : ℂ) + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a))) := by
    rw [show α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a)) =
        -((-α) * ((b - s.re) / (b - a)) + (-β) * ((s.re - a) / (b - a))) by ring,
      Real.rpow_neg hpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (hφ_lb s hsa hsb)
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hE₀).le,
    Complex.norm_exp, show (-((ν : ℂ) * s)).re = -ν * s.re by simp, hE s.re] at hg_strip
  have hR : 0 < (max A ε) ^ ((b - s.re) / (b - a)) * (max B ε) ^ ((s.re - a) / (b - a)) := by
    positivity
  have hmul : ‖f s‖ ≤
      (max A ε) ^ ((b - s.re) / (b - a)) * (max B ε) ^ ((s.re - a) / (b - a)) * ‖φ s‖⁻¹ :=
    (le_div_iff₀' (mul_pos (inv_pos.mpr hR) (norm_pos_iff.mpr (hφ_nz s hsa hsb)))).mpr hg_strip
      |>.trans_eq (by field_simp [hR.ne', norm_ne_zero_iff.mpr (hφ_nz s hsa hsb)])
  exact hmul.trans (mul_le_mul_of_nonneg_left hφ_inv hR.le)

/-- Quadratic-exponential growth wrapper for `norm_le_on_closed_strip_of_convex_rpow`
([Rademacher1959], Theorem 2). -/
public theorem norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q α β A B : ℝ} (hab : a < b) (hQ : 0 < Q + a) (hβα : β ≤ α)
    {f : ℂ → E} (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ M B₀ : ℝ, ∀ s : ℂ, a < s.re ∧ s.re < b →
      ‖f s‖ ≤ M * Real.exp (B₀ * (1 + |s.im|) ^ 2))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ A * ‖(Q : ℂ) + s‖ ^ α)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ B * ‖(Q : ℂ) + s‖ ^ β) :
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖f s‖ ≤ A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *
        ‖(Q : ℂ) + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a))) :=
  norm_le_on_closed_strip_of_convex_rpow hab hQ hβα hhol
    (isBigO_exp_exp_of_quadratic_exp_growth hab hgrowth) hleft hright

private lemma norm_add_reflect_le_ratio {a b Q : ℝ} (hab : a < b) (hQ : 0 < Q + a)
    {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) :
    ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ ≤ ((Q + b) / (Q + a)) * ‖(Q : ℂ) + z‖ := by
  have hQb : 0 < Q + b := by linarith
  have hQz : 0 ≤ Q + z.re := by linarith
  have hM : 1 ≤ (Q + b) / (Q + a) := (one_le_div hQ).mpr (by linarith)
  have hsq : ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ ^ 2 ≤
      (((Q + b) / (Q + a)) * ‖(Q : ℂ) + z‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.sub_re,
      Complex.add_im, Complex.ofReal_im, Complex.sub_im, zero_add, zero_sub]
    have hre_sq : (Q + (a + b - z.re)) ^ 2 ≤ ((Q + b) / (Q + a)) ^ 2 * (Q + z.re) ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq' (by linarith [mul_nonneg (div_nonneg hQb.le hQ.le) hQz]) (by
        calc Q + (a + b - z.re) ≤ Q + b := by linarith
          _ = ((Q + b) / (Q + a)) * (Q + a) := by field_simp [hQ.ne']
          _ ≤ ((Q + b) / (Q + a)) * (Q + z.re) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have him_sq : (-z.im) * (-z.im) ≤ ((Q + b) / (Q + a)) ^ 2 * (z.im * z.im) := by
      rw [neg_mul_neg]; exact le_mul_of_one_le_left (mul_self_nonneg _) (one_le_pow₀ hM)
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_add_reflect_div_rpow_le {a b Q α β e : ℝ} (hab : a < b) (hQ : 0 < Q + a)
    (hαe : α ≤ e) (heβ : e ≤ β) {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) :
    (‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ / ‖(Q : ℂ) + z‖) ^ e ≤
      max (((Q + a) / (Q + b)) ^ α) (((Q + b) / (Q + a)) ^ β) := by
  have hQb : 0 < Q + b := by linarith
  let refl : ℂ → ℂ := fun w => ((a + b : ℝ) : ℂ) - w
  have hrz_a : a ≤ (refl z).re := by simp [refl]; linarith
  have hrz_b : (refl z).re ≤ b := by simp [refl]; linarith
  have hnz_pos := norm_add_ofReal_pos hQ hza
  have hnr_pos := norm_add_ofReal_pos hQ hrz_a
  have h_le : ‖(Q : ℂ) + refl z‖ / ‖(Q : ℂ) + z‖ ≤ (Q + b) / (Q + a) :=
    (div_le_iff₀ hnz_pos).mpr (norm_add_reflect_le_ratio hab hQ hza hzb)
  have h_sym := norm_add_reflect_le_ratio hab hQ hrz_a hrz_b
  simp only [refl, sub_sub_cancel] at h_sym
  have h_lo : (Q + a) / (Q + b) ≤ ‖(Q : ℂ) + refl z‖ / ‖(Q : ℂ) + z‖ := by
    rw [div_le_div_iff₀ hQb hnz_pos]
    have hmul := mul_le_mul_of_nonneg_left h_sym hQ.le
    have h_eq : (Q + a) * (((Q + b) / (Q + a)) * ‖(Q : ℂ) + refl z‖) =
        (Q + b) * ‖(Q : ℂ) + refl z‖ := by field_simp [hQ.ne']
    linarith
  have hu_pos : 0 < ‖(Q : ℂ) + refl z‖ / ‖(Q : ℂ) + z‖ := div_pos hnr_pos hnz_pos
  rcases le_or_gt 0 e with he0 | he0
  · exact ((Real.rpow_le_rpow hu_pos.le h_le he0).trans (Real.rpow_le_rpow_of_exponent_le
      ((one_le_div hQ).mpr (by linarith)) heβ)).trans (le_max_right _ _)
  · exact ((Real.rpow_le_rpow_of_nonpos (div_pos hQ hQb) h_lo he0.le).trans
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hQ hQb) ((div_le_one hQb).mpr (by linarith))
        hαe)).trans (le_max_left _ _)

private lemma norm_add_reflect_rpow_le {a b Q α β e : ℝ} (hab : a < b) (hQ : 0 < Q + a)
    (hαe : α ≤ e) (heβ : e ≤ β) {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) :
    ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ ^ e ≤
      max (((Q + a) / (Q + b)) ^ α) (((Q + b) / (Q + a)) ^ β) * ‖(Q : ℂ) + z‖ ^ e := by
  have hnz := norm_add_ofReal_pos hQ hza
  have hnr := norm_add_ofReal_pos hQ (s := ((a + b : ℝ) : ℂ) - z) (by simp; linarith)
  have hdiv : ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ ^ e =
      (‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ / ‖(Q : ℂ) + z‖) ^ e * ‖(Q : ℂ) + z‖ ^ e := by
    rw [Real.div_rpow hnr.le hnz.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hnz e).ne']
  rw [hdiv]
  exact mul_le_mul_of_nonneg_right
    (norm_add_reflect_div_rpow_le hab hQ hαe heβ hza hzb) (Real.rpow_nonneg hnz.le _)

private lemma isBigO_reflect_exp_exp {E : Type*} [NormedAddCommGroup E]
    {a b c D : ℝ} {f : ℂ → E}
    (hfO : f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
      fun z => Real.exp (D * Real.exp (c * |z.im|))) :
    (fun z => f (((a + b : ℝ) : ℂ) - z))
      =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
        fun z => Real.exp (D * Real.exp (c * |z.im|)) := by
  have hrefl_ten : Tendsto (fun z : ℂ => ((a + b : ℝ) : ℂ) - z)
      (comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b})
      (comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b}) := by
    refine Tendsto.inf (tendsto_comap_iff.mpr ?_) (tendsto_principal_principal.mpr
      fun z hz => ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩)
    rw [show (_root_.abs ∘ Complex.im) ∘ (fun z : ℂ => ((a + b : ℝ) : ℂ) - z) =
      (_root_.abs ∘ Complex.im) by ext z; simp]
    exact tendsto_comap
  simpa only [Function.comp_def, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
    hfO.comp_tendsto hrefl_ten

/-- **Rademacher Strip Convexity (Increasing Exponents)** ([Rademacher1959], Theorem 2a,
pp. 196–197, eqs. (4.1)–(4.7)).

When `α < β`, the convexity interpolation still holds across the strip up to the explicit factor
`M_Q ^ 2 = (max (((Q + a) / (Q + b)) ^ α) (((Q + b) / (Q + a)) ^ β)) ^ 2` (equivalently
`(max (r ^ (-α)) (r ^ β)) ^ 2` where `r = (Q + b) / (Q + a)`). -/
public theorem norm_le_on_closed_strip_of_convex_rpow_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q α β A B : ℝ} (hab : a < b) (hQ : 0 < Q + a) (hαβ : α < β)
    {f : ℂ → E} (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ c < π / (b - a), ∃ D,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
        fun z => Real.exp (D * Real.exp (c * |z.im|)))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ A * ‖(Q : ℂ) + s‖ ^ α)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ B * ‖(Q : ℂ) + s‖ ^ β) :
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖f s‖ ≤ (max (((Q + a) / (Q + b)) ^ α) (((Q + b) / (Q + a)) ^ β)) ^ 2 *
        A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *
        ‖(Q : ℂ) + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a))) := by
  have hA := nonneg_of_strip_edge_bound hQ hleft
  have hB := nonneg_of_strip_edge_bound (by linarith : 0 < Q + b) hright
  let M_Q := max (((Q + a) / (Q + b)) ^ α) (((Q + b) / (Q + a)) ^ β)
  let refl : ℂ → ℂ := fun z => ((a + b : ℝ) : ℂ) - z
  let g : ℂ → E := fun z => f (refl z)
  have hM_pos : 0 < M_Q :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos (by linarith) hQ) β) (le_max_right _ _)
  have hg_dc : DiffContOnCl ℂ g {s : ℂ | a < s.re ∧ s.re < b} := hhol.comp
    ⟨fun _ _ => (differentiableAt_const _ |>.sub differentiableAt_id).differentiableWithinAt,
      (continuous_const.sub continuous_id).continuousOn⟩
    (fun _ hz => ⟨by simp [refl]; linarith [hz.2], by simp [refl]; linarith [hz.1]⟩)
  obtain ⟨c, hc, D, hfO⟩ := hgrowth
  have hg_left : ∀ z : ℂ, z.re = a → ‖g z‖ ≤ (M_Q * B) * ‖(Q : ℂ) + z‖ ^ β := fun z hz => by
    have hpow := norm_add_reflect_rpow_le (a := a) (b := b) (Q := Q) hab hQ hαβ.le le_rfl
      hz.symm.le (hz ▸ hab.le)
    exact (hright (refl z) (by simp [refl, hz])).trans
      ((mul_le_mul_of_nonneg_left hpow hB).trans_eq (by ring))
  have hg_right : ∀ z : ℂ, z.re = b → ‖g z‖ ≤ (M_Q * A) * ‖(Q : ℂ) + z‖ ^ α := fun z hz => by
    have hpow := norm_add_reflect_rpow_le (a := a) (b := b) (Q := Q) hab hQ le_rfl hαβ.le
      (hz ▸ hab.le) hz.le
    exact (hleft (refl z) (by simp [refl, hz])).trans
      ((mul_le_mul_of_nonneg_left hpow hA).trans_eq (by ring))
  have hg_strip := norm_le_on_closed_strip_of_convex_rpow hab hQ hαβ.le hg_dc
    ⟨c, hc, D, isBigO_reflect_exp_exp hfO⟩ hg_left hg_right
  intro s hsa hsb
  let θa := (b - s.re) / (b - a)
  let θb := (s.re - a) / (b - a)
  let e := α * θa + β * θb
  have hθ_sum : θa + θb = 1 := by
    dsimp [θa, θb]
    rw [← add_div, sub_add_sub_cancel, div_self (sub_pos.mpr hab).ne']
  have hrefl_re : ∀ w : ℂ, (refl w).re = a + b - w.re := fun w => by simp [refl]
  have hbd := hg_strip (refl s) (by rw [hrefl_re]; linarith) (by rw [hrefl_re]; linarith)
  rw [show (b - (refl s).re) / (b - a) = θb by rw [hrefl_re]; dsimp [θb]; ring,
    show ((refl s).re - a) / (b - a) = θa by rw [hrefl_re]; dsimp [θa]; ring,
    show g (refl s) = f s by simp [g, refl], show β * θb + α * θa = e by ring] at hbd
  have hM_mul : (M_Q * B) ^ θb * (M_Q * A) ^ θa = M_Q * A ^ θa * B ^ θb := by
    rw [Real.mul_rpow hM_pos.le hB, Real.mul_rpow hM_pos.le hA,
      show M_Q ^ θb * B ^ θb * (M_Q ^ θa * A ^ θa) =
        (M_Q ^ θa * M_Q ^ θb) * A ^ θa * B ^ θb by ring,
      ← Real.rpow_add hM_pos, hθ_sum, Real.rpow_one]
  have hαe : α ≤ e := by
    rw [← mul_one α, ← hθ_sum, mul_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hαβ.le
      (div_nonneg (sub_nonneg.mpr hsa) (sub_pos.mpr hab).le)) _
  have heβ : e ≤ β := by
    rw [← mul_one β, ← hθ_sum, mul_add]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hαβ.le
      (div_nonneg (sub_nonneg.mpr hsb) (sub_pos.mpr hab).le)) _
  have hrpow := norm_add_reflect_rpow_le (a := a) (b := b) (Q := Q) (α := α) (β := β) (e := e)
    hab hQ hαe heβ hsa hsb
  rw [hM_mul] at hbd
  exact hbd.trans ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by ring))

end Cslib.ForMathlib.Complex
