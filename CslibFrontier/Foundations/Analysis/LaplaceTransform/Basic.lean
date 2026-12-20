/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/LaplaceTransform.lean`)

public import CslibFrontier.Foundations.Analysis.LaplaceTransform.Measure
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The one-sided Laplace transform

For `f : ℝ → E` with values in a complex normed space, the one-sided **Laplace transform** is
`laplace f s = ∫ t in Ioi 0, exp (-s t) • f t` for `s : ℂ`
(`Cslib.ForMathlib.LaplaceTransform.laplace`). It converges at `s`
(`Cslib.ForMathlib.LaplaceTransform.LaplaceConvergent f s`) when this integrand is integrable on
`(0, ∞)`, i.e. when the integral converges absolutely; at other `s` the Bochner integral, and so
`laplace f s`, is `0`. Only the values of `f` on `(0, ∞)` are used; the value `f 0` plays a role
only in the derivative rule (`CslibFrontier/Foundations/Analysis/LaplaceTransform/Deriv.lean`).

The names and statement shapes follow the open Mathlib PR mathlib4#40582 (`laplace`,
`LaplaceConvergent`, `laplaceConvergent_of_isBigO_exp`, `laplace_cexp_smul`), so that these
definitions can be replaced by Mathlib's if it lands; nothing is copied from it.

## Holomorphy

If `f` is a.e.-strongly measurable on `(0, ∞)` (for instance locally integrable on `[0, ∞)`) and
of exponential order `σ`, i.e. `‖f t‖ ≤ M exp (σ t)` for `t > 0`, then `laplace f` converges on the
open half-plane `re s > σ` (`laplaceConvergent_of_norm_le_exp`) and is holomorphic there
(`differentiableOn_laplace`), with derivative `-laplace (t • f)` (`hasDerivAt_laplace`).

`laplace f` is the transform of the measure `f · volume`
(`Cslib.ForMathlib.MeasureTheory.Measure.laplace_volume`), and these results are the case
`μ = volume` of the holomorphy theorem for measures,
`Cslib.ForMathlib.MeasureTheory.Measure.hasDerivAt_laplace`, applied at a point `σ < c < re s`
where the exponential-order bound gives convergence. That theorem differentiates
under the integral sign with Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
dominating `t exp (-z t) f t` for `z` near `s` by a multiple of `exp (-c t) ‖f t‖`. Two
alternatives were rejected. The substitution
`t = -log x` turns `laplace f s` into the Mellin transform of `x ↦ f (-log x)` at `s`, but the
holomorphy theorem of `Mathlib.Analysis.MellinTransform` is stated with `IsBigO` hypotheses at `0`
and `∞` on `(0, ∞)`, and transporting the exponential-order bound, local integrability and the
derivative through the change of variables costs more than the direct proof.
`CslibFrontier.Foundations.Analysis.Calculus.ParametricIntegralExp` requires integrability of
`exp (c ‖φ t‖) ‖g t‖` for *every* `c`, which fails for every nonzero function of exponential
order here, so it does not apply.

## Main definitions

* `Cslib.ForMathlib.LaplaceTransform.LaplaceConvergent f s`: `t ↦ exp (-s t) • f t` is integrable
  on `(0, ∞)`.
* `Cslib.ForMathlib.LaplaceTransform.laplace f s = ∫ t in Ioi 0, exp (-s t) • f t`.

## Main results

* `Cslib.ForMathlib.MeasureTheory.Measure.laplace_volume`,
  `Cslib.ForMathlib.MeasureTheory.Measure.laplaceConvergent_volume_iff`: `laplace f` is the
  transform of the measure `f · volume`.
* Linearity: `Cslib.ForMathlib.LaplaceTransform.laplace_add`, `laplace_sub`, `laplace_neg`,
  `laplace_const_smul`, `laplace_const_mul`, `laplace_mul_const`, `laplace_sum`,
  `Cslib.ForMathlib.ContinuousLinearMap.laplace_comp`, `laplace_apply`.
* `Cslib.ForMathlib.LaplaceTransform.LaplaceConvergent.of_re_le`: convergence at `s` gives
  convergence on `re s' ≥ re s`.
* `Cslib.ForMathlib.LaplaceTransform.laplaceConvergent_of_norm_le_exp`,
  `laplaceConvergent_of_isBigO_exp`: convergence for exponential order `σ` on `re s > σ`;
  `tendsto_cexp_smul_of_norm_le_exp`: the damped integrand tends to `0`;
  `norm_laplace_le_of_norm_le_exp`: the bound `‖laplace f s‖ ≤ M / (re s - σ)`.
* `Cslib.ForMathlib.LaplaceTransform.hasDerivAt_laplace`, `differentiableOn_laplace`: holomorphy
  on `re s > σ`, with `deriv (laplace f) s = -laplace (t • f) s`;
  `laplaceConvergent_ofReal_smul_of_norm_le_exp`: the transform of `t • f` converges there.
* `Cslib.ForMathlib.LaplaceTransform.laplace_cexp_smul`: the frequency-shift rule
  `laplace (exp (a t) • f) s = laplace f (s - a)`.
* `Cslib.ForMathlib.LaplaceTransform.laplace_cexp`, `laplace_mul_cexp`:
  `laplace (exp (a t)) s = 1 / (s - a)` and `laplace (t exp (a t)) s = 1 / (s - a) ^ 2` for
  `re s > re a`.

## References

* [Widder1941], Chapter II. Widder transforms a function `α` of bounded variation on every
  `[0, R]` by the Laplace–Stieltjes integral `∫₀^∞ e^{-st} dα(t)`, taken as an improper Riemann–
  Stieltjes integral that may converge only conditionally; `laplace` is a Lebesgue (Bochner)
  integral over `(0, ∞)` and converges only absolutely. Compare:
  * §1, Theorem 1, p. 36, and Corollaries 1a and 1b, p. 37: the integral converges for
    `re s > σ_c` and diverges for `re s < σ_c`, where `σ_c` is the abscissa of convergence.
  * §3, Theorem 3.1, p. 46: absolute convergence at `s₀` gives absolute convergence on
    `re s ≥ re s₀` (`LaplaceConvergent.of_re_le`).
  * §2, Theorem 2.1 and its proof, pp. 38–39: if `α(t) = O(e^{γt})`, then `∫₀^∞ e^{-st} α(t) dt`
    converges absolutely for `re s > γ` (`laplaceConvergent_of_norm_le_exp`).
  * §5, Theorem 5a, p. 57: the transform is analytic for `re s > σ_c`, with
    `f^{(k)}(s) = ∫₀^∞ e^{-st} (-t)^k dα(t)` (`hasDerivAt_laplace`, `differentiableOn_laplace`).
    Widder's proof uses uniform convergence on discs and Weierstrass's theorem; here the
    hypothesis is the exponential-order bound and the proof is by dominated differentiation.
  * §14, Theorem 14a, p. 94, and the example `φ(t) = e^{2t}`, `f(s) = 1/(s - 2)` on p. 95
    (`laplace_cexp`): if `f(s) = Σ aₙ n!/s^{n+1}` for `|s| > c`, then `f` is the transform of
    `Σ aₙ tⁿ` on `re s > c`.
  * §5, p. 58, equation (2), in the proof of Theorem 5b: a real shift of a Laplace–Stieltjes
    integral, `f(s + σ_c) = ∫₀^∞ e^{-st} dβ(t)` with `β(t) = ∫₀^t e^{-σ_c u} dα(u)`
    (`laplace_cexp_smul`).
* S. Boyd, *EE263: Introduction to Linear Dynamical Systems*, Stanford, lecture notes
  "Solution via Laplace transform and matrix exponential" (Stanford Engineering Everywhere
  handout `10-expm.pdf`), slide 10–2: the transform of a matrix-valued function, taken entrywise,
  converges on `re s > a` when every entry is bounded by `α e^{a t}`.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

namespace Cslib.ForMathlib.LaplaceTransform

/-- The one-sided Laplace transform of `f` **converges** at `s : ℂ`: the integrand
`t ↦ exp (-s t) • f t` is integrable on `(0, ∞)`. -/
@[expose] def LaplaceConvergent (f : ℝ → E) (s : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => Complex.exp (-s * t) • f t) (Ioi 0)

/-- The one-sided **Laplace transform** `∫ t in Ioi 0, exp (-s t) • f t`. It is `0` where the
integral does not converge (`LaplaceConvergent`). -/
@[expose] def laplace (f : ℝ → E) (s : ℂ) : E :=
  ∫ t : ℝ in Ioi 0, Complex.exp (-s * t) • f t

end Cslib.ForMathlib.LaplaceTransform

variable {f g : ℝ → E} {s : ℂ}

namespace Cslib.ForMathlib.LaplaceTransform

/-- The Laplace transform depends only on the values of `f` on `(0, ∞)`. -/
theorem laplace_congr (h : EqOn f g (Ioi 0)) : laplace f s = laplace g s :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp [h ht]

/-- Convergence depends only on the values of `f` on `(0, ∞)`. -/
theorem LaplaceConvergent.congr (hf : LaplaceConvergent f s) (h : EqOn f g (Ioi 0)) :
    LaplaceConvergent g s :=
  hf.congr_fun (fun t ht => by simp [h ht]) measurableSet_Ioi

end Cslib.ForMathlib.LaplaceTransform

namespace Cslib.ForMathlib.MeasureTheory.Measure

/-- **The function transform is the transform of the measure `f · volume`.** Lebesgue measure
does not see the endpoint `0`, so integrating over `[0, ∞)` or `(0, ∞)` is the same. -/
theorem laplace_volume : laplace volume f s = LaplaceTransform.laplace f s :=
  integral_Ici_eq_integral_Ioi

/-- Convergence of the function transform is convergence of the transform of `f · volume`. -/
theorem laplaceConvergent_volume_iff :
    LaplaceConvergent volume f s ↔ LaplaceTransform.LaplaceConvergent f s :=
  integrableOn_Ici_iff_integrableOn_Ioi

end Cslib.ForMathlib.MeasureTheory.Measure

namespace Cslib.ForMathlib.LaplaceTransform

/-! ### Linearity -/

theorem LaplaceConvergent.add (hf : LaplaceConvergent f s) (hg : LaplaceConvergent g s) :
    LaplaceConvergent (fun t => f t + g t) s := by
  simp only [LaplaceConvergent, smul_add] at *
  exact hf.add hg

theorem LaplaceConvergent.neg (hf : LaplaceConvergent f s) :
    LaplaceConvergent (fun t => -f t) s := by
  simp only [LaplaceConvergent, smul_neg] at *
  exact hf.neg

theorem LaplaceConvergent.sub (hf : LaplaceConvergent f s) (hg : LaplaceConvergent g s) :
    LaplaceConvergent (fun t => f t - g t) s := by
  simp only [LaplaceConvergent, smul_sub] at *
  exact hf.sub hg

theorem LaplaceConvergent.const_smul (hf : LaplaceConvergent f s) (c : ℂ) :
    LaplaceConvergent (fun t => c • f t) s := by
  simp only [LaplaceConvergent] at *
  simp_rw [smul_comm _ c]
  exact hf.smul c

theorem laplace_add (hf : LaplaceConvergent f s) (hg : LaplaceConvergent g s) :
    laplace (fun t => f t + g t) s = laplace f s + laplace g s := by
  unfold laplace
  simp_rw [smul_add]
  exact integral_add hf hg

theorem laplace_neg (f : ℝ → E) (s : ℂ) : laplace (fun t => -f t) s = -laplace f s := by
  unfold laplace
  simp_rw [smul_neg]
  exact integral_neg _

theorem laplace_sub (hf : LaplaceConvergent f s) (hg : LaplaceConvergent g s) :
    laplace (fun t => f t - g t) s = laplace f s - laplace g s := by
  unfold laplace
  simp_rw [smul_sub]
  exact integral_sub hf hg

theorem laplace_const_smul (f : ℝ → E) (s c : ℂ) :
    laplace (fun t => c • f t) s = c • laplace f s := by
  simp_rw [laplace, smul_comm _ c]
  exact integral_smul c _

theorem LaplaceConvergent.const_mul {f : ℝ → ℂ} (hf : LaplaceConvergent f s) (c : ℂ) :
    LaplaceConvergent (fun t => c * f t) s :=
  hf.const_smul c

theorem LaplaceConvergent.mul_const {f : ℝ → ℂ} (hf : LaplaceConvergent f s) (c : ℂ) :
    LaplaceConvergent (fun t => f t * c) s := by
  simp_rw [mul_comm _ c]
  exact hf.const_mul c

theorem laplace_const_mul (f : ℝ → ℂ) (s c : ℂ) :
    laplace (fun t => c * f t) s = c * laplace f s :=
  laplace_const_smul f s c

theorem laplace_mul_const (f : ℝ → ℂ) (s c : ℂ) :
    laplace (fun t => f t * c) s = laplace f s * c := by
  simp_rw [mul_comm _ c]
  exact laplace_const_mul f s c

theorem LaplaceConvergent.sum {ι : Type*} {f : ι → ℝ → E} {u : Finset ι}
    (hf : ∀ i ∈ u, LaplaceConvergent (f i) s) : LaplaceConvergent (fun t => ∑ i ∈ u, f i t) s := by
  unfold LaplaceConvergent at *
  simp_rw [Finset.smul_sum]
  exact integrable_finsetSum u hf

theorem laplace_sum {ι : Type*} {f : ι → ℝ → E} {u : Finset ι}
    (hf : ∀ i ∈ u, LaplaceConvergent (f i) s) :
    laplace (fun t => ∑ i ∈ u, f i t) s = ∑ i ∈ u, laplace (f i) s := by
  unfold laplace
  simp_rw [Finset.smul_sum]
  exact integral_finsetSum u hf

end Cslib.ForMathlib.LaplaceTransform

namespace Cslib.ForMathlib.ContinuousLinearMap

/-- A continuous linear map commutes with the Laplace transform where it converges. -/
theorem laplaceConvergent_comp (L : E →L[ℂ] F) (hf : LaplaceTransform.LaplaceConvergent f s) :
    LaplaceTransform.LaplaceConvergent (fun t => L (f t)) s := by
  have h := L.integrable_comp hf
  simp only [map_smul] at h
  exact h

/-- A continuous linear map commutes with the Laplace transform where it converges. -/
theorem laplace_comp [CompleteSpace E] [CompleteSpace F] (L : E →L[ℂ] F)
    (hf : LaplaceTransform.LaplaceConvergent f s) :
    LaplaceTransform.laplace (fun t => L (f t)) s = L (LaplaceTransform.laplace f s) := by
  have h := L.integral_comp_comm hf
  simp only [map_smul] at h
  unfold LaplaceTransform.laplace
  exact h

end Cslib.ForMathlib.ContinuousLinearMap

namespace Cslib.ForMathlib.LaplaceTransform

open Cslib.ForMathlib.ContinuousLinearMap (laplace_comp laplaceConvergent_comp)
open Cslib.ForMathlib.MeasureTheory.Measure (laplace_volume laplaceConvergent_volume_iff)

/-- The Laplace transform of a function with values in a finite product is computed
coordinatewise. -/
theorem laplace_apply {ι : Type*} [Fintype ι] [CompleteSpace E] {f : ℝ → ι → E}
    (hf : LaplaceConvergent f s) (i : ι) : laplace f s i = laplace (fun t => f t i) s :=
  (laplace_comp (_root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => E) i) hf).symm

/-- Coordinates of a convergent Laplace transform converge. -/
theorem LaplaceConvergent.apply {ι : Type*} [Fintype ι] {f : ℝ → ι → E}
    (hf : LaplaceConvergent f s) (i : ι) : LaplaceConvergent (fun t => f t i) s :=
  laplaceConvergent_comp (_root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => E) i) hf

/-- A function into a finite product converges iff all its coordinates do. -/
theorem laplaceConvergent_pi_iff {ι : Type*} [Fintype ι] {f : ℝ → ι → E} :
    LaplaceConvergent f s ↔ ∀ i, LaplaceConvergent (fun t => f t i) s := by
  exact integrable_pi_iff (f := fun (t : ℝ) i => Complex.exp (-s * t) • f t i)

/-! ### Convergence on half-planes -/

/-- Measurability of `f` on `(0, ∞)` follows from convergence at one point. -/
theorem LaplaceConvergent.aestronglyMeasurable (hf : LaplaceConvergent f s) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  (laplaceConvergent_volume_iff.2 hf).aestronglyMeasurable.mono_measure
    (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)

/-- **Convergence on a half-plane.** If the Laplace transform of `f` converges at `s`, it
converges at every `s'` with `re s ≤ re s'`. -/
theorem LaplaceConvergent.of_re_le (hf : LaplaceConvergent f s) {s' : ℂ} (h : s.re ≤ s'.re) :
    LaplaceConvergent f s' :=
  laplaceConvergent_volume_iff.1 ((laplaceConvergent_volume_iff.2 hf).of_re_le h)

/-- The damped integrand inherits an exponential bound: if `‖f t‖ ≤ M exp (σ t)` at `t`, then
`‖exp (-s t) • f t‖ ≤ M exp ((σ - re s) t)`. -/
private theorem norm_cexp_smul_le {M σ t : ℝ} (h : ‖f t‖ ≤ M * Real.exp (σ * t)) :
    ‖Complex.exp (-s * t) • f t‖ ≤ M * Real.exp ((σ - s.re) * t) := by
  rw [norm_smul, norm_cexp_neg_mul]
  calc Real.exp (-s.re * t) * ‖f t‖ ≤ Real.exp (-s.re * t) * (M * Real.exp (σ * t)) := by
        gcongr
    _ = M * Real.exp ((σ - s.re) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

/-- **Convergence for exponential order.** If `f` is a.e.-strongly measurable on `(0, ∞)` and
`‖f t‖ ≤ M exp (σ t)` for `t > 0`, the Laplace transform of `f` converges at every `s` with
`σ < re s`. -/
theorem laplaceConvergent_of_norm_le_exp {M σ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t)) (hs : σ < s.re) :
    LaplaceConvergent f s := by
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := σ - s.re) (by linarith) 0).const_mul M)
    ((Continuous.aestronglyMeasurable (by fun_prop)).smul hf)
    ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun t ht =>
      norm_cexp_smul_le (hM t ht))

/-- **Convergence for exponential order, asymptotic form.** If `f` is locally integrable on
`[0, ∞)` and `f = O(exp (σ t))` as `t → ∞`, the Laplace transform of `f` converges at every `s`
with `σ < re s`. -/
theorem laplaceConvergent_of_isBigO_exp {σ : ℝ} (hf : LocallyIntegrableOn f (Ici 0))
    (ho : f =O[atTop] fun t => Real.exp (σ * t)) (hs : σ < s.re) : LaplaceConvergent f s := by
  have hloc : LocallyIntegrableOn (fun t : ℝ => Complex.exp (-s * t) • f t) (Ici 0) :=
    hf.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)
  have ho' : (fun t : ℝ => Complex.exp (-s * t) • f t) =O[atTop]
      fun t => Real.exp ((σ - s.re) * t) := by
    obtain ⟨c, hc⟩ := ho.bound
    refine IsBigO.of_bound c ?_
    filter_upwards [hc] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at ht
    rw [norm_smul, norm_cexp_neg_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-s.re * t) * ‖f t‖ ≤ Real.exp (-s.re * t) * (c * Real.exp (σ * t)) := by
          gcongr
      _ = c * Real.exp ((σ - s.re) * t) := by
          rw [mul_left_comm, ← Real.exp_add]
          ring_nf
  exact (hloc.integrableOn_of_isBigO_atTop ho' ⟨Ioi 0, Ioi_mem_atTop 0,
    integrableOn_exp_mul_Ioi (by linarith) 0⟩).mono_set Ioi_subset_Ici_self

/-- **A bound on the transform for exponential order.** If `‖f t‖ ≤ M exp (σ t)` for `t > 0`,
then `‖laplace f s‖ ≤ M / (re s - σ)` for every `s` with `σ < re s`. -/
theorem norm_laplace_le_of_norm_le_exp {M σ : ℝ}
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t)) (hs : σ < s.re) :
    ‖laplace f s‖ ≤ M / (s.re - σ) := by
  have hint := (integrableOn_exp_mul_Ioi (a := σ - s.re) (by linarith) 0).const_mul M
  calc ‖laplace f s‖ ≤ ∫ t in Ioi 0, M * Real.exp ((σ - s.re) * t) :=
        norm_integral_le_of_norm_le hint
          ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun t ht =>
            norm_cexp_smul_le (hM t ht))
    _ = M / (s.re - σ) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero,
          show σ - s.re = -(s.re - σ) by ring, div_neg, neg_div, neg_neg, mul_one_div]

/-- **The damped integrand vanishes at infinity.** If `‖f t‖ ≤ M exp (σ t)` for `t > 0` and
`σ < re s`, then `exp (-s t) • f t → 0` as `t → ∞`. -/
theorem tendsto_cexp_smul_of_norm_le_exp {M σ : ℝ}
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t)) (hs : σ < s.re) :
    Tendsto (fun t : ℝ => Complex.exp (-s * t) • f t) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => M * Real.exp ((σ - s.re) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 hs))).const_mul M
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact norm_cexp_smul_le (hM t ht)

/-! ### Holomorphy -/

/-- Under an exponential-order bound of rate `σ`, the transform of `f · volume` converges at every
real `c > σ`. -/
private theorem laplaceConvergent_volume_ofReal {M σ c : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t)) (hc : σ < c) :
    ForMathlib.MeasureTheory.Measure.LaplaceConvergent volume f (c : ℂ) :=
  laplaceConvergent_volume_iff.2 (laplaceConvergent_of_norm_le_exp hf hM (by simpa))

/-- **Convergence of the transform of `t • f`.** If `f` is a.e.-strongly measurable on `(0, ∞)`
and `‖f t‖ ≤ M exp (σ t)` for `t > 0`, the Laplace transform of `fun t => (t : ℂ) • f t`
converges at every `s` with `σ < re s`. -/
theorem laplaceConvergent_ofReal_smul_of_norm_le_exp {M σ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t)) (hs : σ < s.re) :
    LaplaceConvergent (fun t => (t : ℂ) • f t) s := by
  obtain ⟨c, hc1, hc2⟩ := exists_between hs
  exact laplaceConvergent_volume_iff.1
    ((laplaceConvergent_volume_ofReal hf hM hc1).ofReal_smul (by simpa))

/-- **The Laplace transform is holomorphic on the half-plane of exponential order**, with
derivative `-laplace (t • f)`. If `f` is a.e.-strongly measurable on `(0, ∞)` and
`‖f t‖ ≤ M exp (σ t)` for `t > 0`, then at every `s` with `σ < re s` the Laplace transform of
`f` has complex derivative `-laplace (fun t => (t : ℂ) • f t) s`. The transform of `t • f`
converges there (`laplaceConvergent_ofReal_smul_of_norm_le_exp`). -/
theorem hasDerivAt_laplace {M σ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t)) (hs : σ < s.re) :
    HasDerivAt (laplace f) (-laplace (fun t => (t : ℂ) • f t) s) s := by
  obtain ⟨c, hc1, hc2⟩ := exists_between hs
  have h := ForMathlib.MeasureTheory.Measure.hasDerivAt_laplace
    (laplaceConvergent_volume_ofReal hf hM hc1) (s := s) (by simpa)
  rw [show ForMathlib.MeasureTheory.Measure.laplace volume f = laplace f from
      funext fun _ => laplace_volume, laplace_volume] at h
  exact h

/-- **The Laplace transform is holomorphic on the half-plane of exponential order.** If `f` is
a.e.-strongly measurable on `(0, ∞)` and `‖f t‖ ≤ M exp (σ t)` for `t > 0`, the Laplace transform
of `f` is complex differentiable on the open half-plane `re s > σ`. -/
theorem differentiableOn_laplace {M σ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t)) :
    DifferentiableOn ℂ (laplace f) {s | σ < s.re} := fun _ hs =>
  (hasDerivAt_laplace hf hM hs).differentiableAt.differentiableWithinAt

/-- The derivative of the Laplace transform on the half-plane of exponential order is
`deriv (laplace f) s = -laplace (fun t => (t : ℂ) • f t) s`. -/
theorem deriv_laplace {M σ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t)) (hs : σ < s.re) :
    deriv (laplace f) s = -laplace (fun t => (t : ℂ) • f t) s :=
  (hasDerivAt_laplace hf hM hs).deriv

/-! ### The frequency-shift rule -/

private theorem cexp_smul_cexp_smul (a s : ℂ) (t : ℝ) (v : E) :
    Complex.exp (-s * t) • Complex.exp (a * t) • v = Complex.exp (-(s - a) * t) • v := by
  rw [smul_smul, ← Complex.exp_add]
  ring_nf

/-- Convergence of the frequency-shifted transform: `exp (a t) • f t` converges at `s` iff `f`
converges at `s - a`. -/
theorem laplaceConvergent_cexp_smul_iff (a : ℂ) :
    LaplaceConvergent (fun t => Complex.exp (a * t) • f t) s ↔ LaplaceConvergent f (s - a) := by
  simp only [LaplaceConvergent, cexp_smul_cexp_smul]

/-- **The frequency-shift rule** `laplace (fun t => exp (a t) • f t) s = laplace f (s - a)`, for
all `a s : ℂ` (both sides are `0` where they do not converge). -/
theorem laplace_cexp_smul (f : ℝ → E) (a s : ℂ) :
    laplace (fun t => Complex.exp (a * t) • f t) s = laplace f (s - a) := by
  simp only [laplace, cexp_smul_cexp_smul]

/-! ### Basic transforms -/

/-- The exponential `exp (a t)` has a convergent Laplace transform on `re s > re a`. -/
theorem laplaceConvergent_cexp {a : ℂ} (hs : a.re < s.re) :
    LaplaceConvergent (fun t : ℝ => Complex.exp (a * t)) s := by
  have h := integrableOn_exp_mul_complex_Ioi (a := a - s) (by simpa using hs) 0
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [smul_eq_mul, ← Complex.exp_add]
  ring_nf

/-- **The transform of an exponential**: `laplace (fun t => exp (a t)) s = 1 / (s - a)` on
`re s > re a`. -/
theorem laplace_cexp {a : ℂ} (hs : a.re < s.re) :
    laplace (fun t : ℝ => Complex.exp (a * t)) s = 1 / (s - a) := by
  have h := integral_exp_mul_complex_Ioi (a := a - s) (by simpa using hs) 0
  have e : laplace (fun t : ℝ => Complex.exp (a * t)) s =
      ∫ t : ℝ in Ioi 0, Complex.exp ((a - s) * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul, ← Complex.exp_add]
    ring_nf
  rw [e, h]
  have hne : a - s ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div, ← div_neg, neg_sub]

/-- The transform of `t exp (a t)` converges on `re s > re a`. -/
theorem laplaceConvergent_mul_cexp {a : ℂ} (hs : a.re < s.re) :
    LaplaceConvergent (fun t : ℝ => (t : ℂ) * Complex.exp (a * t)) s :=
  laplaceConvergent_ofReal_smul_of_norm_le_exp (M := 1) (Continuous.aestronglyMeasurable
    (by fun_prop)) (fun t _ => by rw [one_mul, Complex.norm_exp]; simp) hs

/-- **The transform of `t exp (a t)`**: `laplace (fun t => t exp (a t)) s = 1 / (s - a) ^ 2` on
`re s > re a`. It is computed from `laplace_cexp` by the derivative rule `hasDerivAt_laplace`. -/
theorem laplace_mul_cexp {a : ℂ} (hs : a.re < s.re) :
    laplace (fun t : ℝ => (t : ℂ) * Complex.exp (a * t)) s = 1 / (s - a) ^ 2 := by
  have hle : ∀ t ∈ Ioi (0 : ℝ), ‖Complex.exp (a * t)‖ ≤ 1 * Real.exp (a.re * t) :=
    fun t _ => by rw [one_mul, Complex.norm_exp]; simp
  have h1 := hasDerivAt_laplace (Continuous.aestronglyMeasurable (by fun_prop)) hle hs
  have hne : s - a ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith
  have h2 : HasDerivAt (fun z : ℂ => 1 / (z - a)) (-1 / (s - a) ^ 2) s := by
    convert (hasDerivAt_const s (1 : ℂ)).div ((hasDerivAt_id s).sub_const a) hne using 1
    · funext z
      simp
    · simp
  have heq : laplace (fun t : ℝ => Complex.exp (a * t)) =ᶠ[𝓝 s] fun z => 1 / (z - a) := by
    have ho : IsOpen {z : ℂ | a.re < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds hs] with z hz using laplace_cexp hz
  have h3 := (h1.congr_of_eventuallyEq heq.symm).unique h2
  simp only [smul_eq_mul] at h3
  rw [neg_div] at h3
  exact neg_injective h3

end Cslib.ForMathlib.LaplaceTransform

end
