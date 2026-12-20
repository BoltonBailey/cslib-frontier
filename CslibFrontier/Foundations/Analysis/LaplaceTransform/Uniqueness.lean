/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, with `Mathlib/Analysis/LaplaceTransform.lean`)

public import CslibFrontier.Foundations.Analysis.LaplaceTransform.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniqueness of the Laplace transform (Lerch's theorem)

**Lerch's theorem**: a function is determined, almost everywhere on `(0, ∞)`, by the values of
its Laplace transform on an arithmetic progression `s₀, s₀ + l, s₀ + 2 l, …` with `l > 0`, as
soon as the transform converges absolutely at `s₀`; in particular by its values at the real
points of a ray `s > σ`.

## Proof

Put `g t = exp (-s₀ t) • f t`, which is integrable on `(0, ∞)`. The hypothesis says that
`∫ t in Ioi 0, (exp (-l t)) ^ n • g t = 0` for every `n : ℕ`: the moments of `g`, pushed to
`(0, 1)` by `x = exp (-l t)`, vanish. By linearity `∫ p (exp (-l t)) • g t = 0` for every real
polynomial `p`, and by the Weierstrass approximation theorem
(`exists_polynomial_near_of_continuousOn`) and a dominated estimate the same holds with `p`
replaced by any function `φ` continuous on `[0, 1]`. A smooth test function `ψ` with compact
support in `(0, ∞)` is of this form, `ψ t = φ (exp (-l t))` with `φ x = ψ (-log x / l)`, so
`∫ ψ t • g t = 0` for all such `ψ`, and `g = 0` a.e. on `(0, ∞)` by Mathlib's
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`. This is Lerch's substitution
`z = e^{-lt}` and his use of the Weierstrass theorem ([Lerch1903], §II, pp. 345–347, below).

The other classical route, Fourier injectivity on a vertical line `re s = c`, needs the
transform on a whole vertical line, which the values on a real ray give only after an analytic
continuation argument, and it needs Fourier inversion for vector-valued `L¹` functions. The
moment route uses only the values on the progression and two Mathlib theorems, so it gives the
stronger statement with the shorter proof.

## Main results

* `Cslib.ForMathlib.LaplaceTransform.ae_eq_zero_of_laplace_add_nat_mul_eq_zero`: if `laplace f`
  converges absolutely at `s₀` and `laplace f (s₀ + n l) = 0` for all `n : ℕ`, with `l > 0`, then
  `f = 0` a.e. on `(0, ∞)`.
* `Cslib.ForMathlib.LaplaceTransform.ae_eq_of_laplace_eq`: if `laplace f` and `laplace g` converge
  absolutely at `σ : ℝ` and agree at every real `s > σ`, then `f = g` a.e. on `(0, ∞)`.
* `Cslib.ForMathlib.LaplaceTransform.eqOn_of_laplace_eq`,
  `Cslib.ForMathlib.LaplaceTransform.eqOn_of_laplace_eq_of_norm_le_exp`: for functions continuous
  on `[0, ∞)` (and of exponential order, in the second form), the same hypotheses give `f = g` on
  `[0, ∞)`.
* `Cslib.ForMathlib.LaplaceTransform.tendsto_laplace_ofReal_atTop`: for `‖f t‖ ≤ M exp (σ t)`,
  `laplace f s → 0` as `s → ∞` along the reals (used to recover the feedthrough from a transfer
  function).

## References

* [Lerch1903]: M. Lerch, "Sur un point de la théorie des fonctions génératrices d'Abel",
  *Acta Mathematica* 27 (1903), 339–351, §II, pp. 345–347 (checked against the open DML-CZ scan,
  https://dml.cz/handle/10338.dmlcz/501554). Lerch takes a real function `φ` on `(0, ∞)` whose
  integral `J(a) = ∫₀^∞ e^{-ax} φ(x) dx` (equation (5)) exists, as an improper integral, at a
  real `a = c`, and shows by parts that it exists for every `a > c` (equation (5°)). If `J`
  vanishes at the positive terms `a = b + μα`, `μ = 1, 2, 3, …`, of an arithmetic progression,
  the substitution `e^{-αx} = z` turns this into vanishing moments
  `∫₀¹ z^{μ-1} χ(z) dz = 0` (equation (6), p. 346), where `χ` is continuous on `[0, 1]` and built
  from the primitive `ψ(x) = ∫₀^x e^{-cz} φ(z) dz`; approximating `χ` by a polynomial (the
  Weierstrass theorem of his §I) gives `χ = 0`, so `ψ = 0`. The theorem on p. 347 states: if
  `J(a)` exists for some `a`, it exists for every larger value, and it cannot vanish at infinitely
  many positive `a` forming an arithmetic progression unless `J ≡ 0` and, "en général",
  `φ(x) = 0`; the proof concludes `φ = 0` except at most on "un certain ensemble intégrable".

  `ae_eq_zero_of_laplace_add_nat_mul_eq_zero` differs as follows: it assumes absolute (Bochner)
  convergence (`LaplaceConvergent`) at the first term `s₀` of the progression `s₀ + n l`,
  `n = 0, 1, …`, `l > 0`, where `s₀` may be complex; `f` takes values in a complex Banach space;
  and the conclusion is `f = 0` almost everywhere on `(0, ∞)` for Lebesgue measure. Lerch's use
  of the primitive `ψ` allows conditionally convergent integrals; the proof here takes the
  moments of `e^{-s₀ t} f t` itself, which needs absolute convergence, and tests them against
  smooth compactly supported functions instead of approximating `χ`.
* [Widder1941]: D. V. Widder, *The Laplace Transform*, Princeton Mathematical Series 6,
  Princeton University Press, 1941, Chapter II, §6, as background for the Stieltjes-integral
  form. The detailed locators below (pages of the second printing, 1946) await verification
  against a publicly accessible copy:
  * Theorem 6.2, pp. 61–62 (attributed to Lerch): if `s₀` is in the region of convergence of
    `∫₀^∞ e^{-st} dα(t)`, `l > 0`, `α` is normalized and the integral vanishes at `s₀ + n l` for
    `n = 0, 1, 2, …`, then `α = 0` on `[0, ∞)`. Corollary 6.2b, p. 62: if `φ` is in `L` on every
    `(0, R)` and `∫₀^∞ e^{-(s₀ + n l) t} φ(t) dt = 0` for `n = 0, 1, …`, then `φ = 0` almost
    everywhere.
  * Theorem 6.3, p. 63: two functions whose transforms agree for all `s` in a common region of
    convergence agree for almost all `t > 0` (compare `ae_eq_of_laplace_eq`).
  * Theorem 6.1, pp. 60–61: the moment theorem for Stieltjes integrals on `[0, 1]`, also proved
    by Weierstrass approximation.
-/

public section

open MeasureTheory Set Filter Topology Polynomial

noncomputable section

namespace Cslib.ForMathlib.LaplaceTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℝ → E} {l : ℝ}

/-! ### Moments on `(0, 1)` -/

private theorem exp_neg_mem_Icc (hl : 0 < l) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(l * t)) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith)⟩

/-- Vanishing moments `∫ (exp (-l t)) ^ n • g t` give vanishing integrals against polynomials in
`exp (-l t)`. -/
private theorem integral_eval_smul_eq_zero (hl : 0 < l) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-(l * t)) ^ n • g t = 0) (p : ℝ[X]) :
    ∫ t in Ioi 0, p.eval (Real.exp (-(l * t))) • g t = 0 := by
  have hint : ∀ n : ℕ, IntegrableOn (fun t => Real.exp (-(l * t)) ^ n • g t) (Ioi 0) := fun n =>
    hg.bdd_smul (𝕜 := ℝ) (φ := fun t => Real.exp (-(l * t)) ^ n) 1
      (Continuous.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun t (ht : 0 < t) => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_one₀ (exp_neg_mem_Icc hl ht).1 (exp_neg_mem_Icc hl ht).2)
  simp_rw [eval_eq_sum_range, Finset.sum_smul, mul_smul]
  refine (integral_finsetSum _ fun i _ => (hint i).smul (p.coeff i)).trans
    (Finset.sum_eq_zero fun i _ => ?_)
  simp only [Pi.smul_apply]
  rw [integral_smul, h i, smul_zero]

/-- Vanishing integrals against polynomials in `exp (-l t)` give vanishing integrals against
`φ (exp (-l t))` for every `φ` continuous on `[0, 1]`, by the Weierstrass approximation theorem. -/
private theorem integral_comp_smul_eq_zero (hl : 0 < l) (hg : IntegrableOn g (Ioi 0))
    (hp : ∀ p : ℝ[X], ∫ t in Ioi 0, p.eval (Real.exp (-(l * t))) • g t = 0) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) : ∫ t in Ioi 0, φ (Real.exp (-(l * t))) • g t = 0 := by
  have hint : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc 0 1) →
      IntegrableOn (fun t => ψ (Real.exp (-(l * t))) • g t) (Ioi 0) := fun ψ hψ => by
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
    refine hg.bdd_smul (𝕜 := ℝ) (φ := fun t => ψ (Real.exp (-(l * t)))) D ?_
      ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun t ht =>
      hD _ (exp_neg_mem_Icc hl ht))
    exact (hψ.comp (Continuous.continuousOn (by fun_prop)) fun t ht =>
      exp_neg_mem_Icc hl ht).aestronglyMeasurable measurableSet_Ioi
  set I := ∫ t in Ioi 0, φ (Real.exp (-(l * t))) • g t
  set K := ∫ t in Ioi 0, ‖g t‖
  have hK : 0 ≤ K := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  have hle : ∀ δ > 0, ‖I‖ ≤ δ * K := fun δ hδ => by
    obtain ⟨p, hpφ⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ δ hδ
    have e : I = ∫ t in Ioi 0,
        (φ (Real.exp (-(l * t))) - p.eval (Real.exp (-(l * t)))) • g t := by
      simp_rw [sub_smul]
      rw [integral_sub (hint φ hφ) (hint _ (p.continuous.continuousOn)), hp p, sub_zero]
    rw [e, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hg.norm.const_mul δ)
      ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun t ht => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hpφ _ (exp_neg_mem_Icc hl ht)).le (norm_nonneg _)
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _))
  have h := hle (ε / (K + 1)) (by positivity)
  rw [zero_add]
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- A continuous function `ψ` with compact support in `(0, ∞)` is `φ (exp (-l t))` for the
function `φ x = ψ (-log x / l)`, which is continuous on `ℝ`. -/
private theorem continuous_comp_neg_log (hl : 0 < l) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ioi 0) :
    Continuous fun x => ψ (-Real.log x / l) := by
  obtain ⟨b, hb⟩ := hc.isCompact.bddAbove
  have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hsub h)
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.exp_pos (-(l * b)))] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    by_cases hy0 : y = 0
    · simp [hy0, h0]
    refine (image_eq_zero_of_notMem_tsupport fun h => ?_).symm
    have h1 : -Real.log y / l ≤ b := hb h
    have h2 : Real.log |y| < -(l * b) := (Real.log_lt_iff_lt_exp (abs_pos.2 hy0)).2 hy
    rw [Real.log_abs, div_le_iff₀ hl] at *
    nlinarith
  · exact hψ.continuousAt.comp ((Real.continuousAt_log hx).neg.div_const l)

/-! ### Lerch's theorem -/

private theorem cexp_smul_eq (s₀ : ℂ) (n : ℕ) (t : ℝ) (v : E) :
    Real.exp (-(l * t)) ^ n • Complex.exp (-s₀ * t) • v =
      Complex.exp (-(s₀ + n * l) * t) • v := by
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  ring_nf

/-- **Lerch's theorem** ([Lerch1903], §II, p. 347). If the Laplace transform of `f` converges
absolutely at `s₀` and vanishes at every point `s₀ + n l` of an arithmetic progression with step
`l > 0`, `n : ℕ`, then `f = 0` almost everywhere on `(0, ∞)`. Lerch assumes only that the
real integral exists, possibly conditionally, at a real point; here `s₀` may be complex and `f`
Banach-valued (see the module docstring). -/
theorem ae_eq_zero_of_laplace_add_nat_mul_eq_zero [CompleteSpace E] {s₀ : ℂ} (hl : 0 < l)
    (hf : LaplaceConvergent f s₀) (h : ∀ n : ℕ, laplace f (s₀ + n * l) = 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hmom : ∀ n : ℕ,
      ∫ t in Ioi 0, Real.exp (-(l * t)) ^ n • Complex.exp (-s₀ * t) • f t = 0 := fun n => by
    simp_rw [cexp_smul_eq]
    exact h n
  have hp := integral_eval_smul_eq_zero hl hf hmom
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (U := Ioi (0 : ℝ)) (f := fun t : ℝ => Complex.exp (-s₀ * t) • f t)
    hf.locallyIntegrableOn fun ψ hψ hc hsub => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsub h), zero_smul]]
      refine (setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_).trans
        (integral_comp_smul_eq_zero hl hf hp
          (continuous_comp_neg_log hl hψ.continuous hc hsub).continuousOn)
      rw [Real.log_exp, neg_neg, mul_div_cancel_left₀ _ hl.ne']
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).2 hae] with t ht
  have e : f t = Complex.exp (s₀ * t) • Complex.exp (-s₀ * t) • f t := by
    rw [smul_smul, ← Complex.exp_add, show (s₀ * t + -s₀ * t : ℂ) = 0 by ring, Complex.exp_zero,
      one_smul]
  rw [e, ht, smul_zero, Pi.zero_apply]

/-- **Lerch's theorem, two functions on a real ray.** If the Laplace transforms of `f` and `g`
converge absolutely at the real point `σ` and agree at every real `s > σ`, then `f = g` almost
everywhere on `(0, ∞)`. -/
theorem ae_eq_of_laplace_eq [CompleteSpace E] {σ : ℝ} (hf : LaplaceConvergent f σ)
    (hg : LaplaceConvergent g σ) (h : ∀ s : ℝ, σ < s → laplace f s = laplace g s) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have hc : LaplaceConvergent (fun t => f t - g t) ((σ + 1 : ℝ) : ℂ) :=
    (hf.sub hg).of_re_le (by simp)
  have h0 := ae_eq_zero_of_laplace_add_nat_mul_eq_zero one_pos hc fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have e : ((σ + 1 : ℝ) : ℂ) + n * ((1 : ℝ) : ℂ) = ((σ + 1 + n : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, laplace_sub (hf.of_re_le (by simp only [Complex.ofReal_re]; linarith))
      (hg.of_re_le (by simp only [Complex.ofReal_re]; linarith)), sub_eq_zero]
    exact h _ (by linarith)
  filter_upwards [h0] with t ht
  exact sub_eq_zero.1 ht

/-- **Lerch's theorem for continuous functions.** If `f` and `g` are continuous on `[0, ∞)`,
their Laplace transforms converge at the real point `σ` and agree at every real `s > σ`, then
`f = g` on `[0, ∞)`. -/
theorem eqOn_of_laplace_eq [CompleteSpace E] {σ : ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) (hfL : LaplaceConvergent f σ) (hgL : LaplaceConvergent g σ)
    (h : ∀ s : ℝ, σ < s → laplace f s = laplace g s) : EqOn f g (Ici 0) :=
  (Measure.eqOn_open_of_ae_eq (ae_eq_of_laplace_eq hfL hgL h) isOpen_Ioi
    (hf.mono Ioi_subset_Ici_self) (hg.mono Ioi_subset_Ici_self)).of_subset_closure hf hg
    Ioi_subset_Ici_self (by rw [closure_Ioi])

/-- **Lerch's theorem for continuous functions of exponential order.** If `f` and `g` are
continuous on `[0, ∞)` with `‖f t‖ ≤ M exp (σ t)` and `‖g t‖ ≤ M' exp (σ t)` for `t > 0`, and
`laplace f s = laplace g s` for every real `s > σ`, then `f = g` on `[0, ∞)`. -/
theorem eqOn_of_laplace_eq_of_norm_le_exp [CompleteSpace E] {M M' σ : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t))
    (hgM : ∀ t ∈ Ioi (0 : ℝ), ‖g t‖ ≤ M' * Real.exp (σ * t))
    (h : ∀ s : ℝ, σ < s → laplace f s = laplace g s) : EqOn f g (Ici 0) :=
  eqOn_of_laplace_eq (σ := σ + 1) hf hg
    (laplaceConvergent_of_norm_le_exp ((hf.mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) hfM (by simp))
    (laplaceConvergent_of_norm_le_exp ((hg.mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) hgM (by simp))
    fun s hs => h s (by linarith)

/-! ### Decay of the transform -/

/-- **The transform vanishes at infinity.** If `‖f t‖ ≤ M exp (σ t)` for `t > 0`, then
`laplace f s → 0` as `s → ∞` along the reals, since `‖laplace f s‖ ≤ M / (s - σ)` for `s > σ`. -/
theorem tendsto_laplace_ofReal_atTop {M σ : ℝ}
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ * t)) :
    Tendsto (fun s : ℝ => laplace f s) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => M / (s + -σ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-σ) tendsto_id)
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop σ] with s hs
  have hb := norm_laplace_le_of_norm_le_exp hM (s := s) (by simpa using hs)
  rwa [Complex.ofReal_re, sub_eq_add_neg] at hb

end Cslib.ForMathlib.LaplaceTransform

end
