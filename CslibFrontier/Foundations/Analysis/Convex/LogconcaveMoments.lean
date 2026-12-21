/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.Logconcave
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Moment inequalities and isotropic pointwise bounds for 1D log-concave functions

This module establishes the halfline moment inequalities and isotropic 1D pointwise density bounds
for log-concave functions from Lovász–Vempala [LovaszVempala2007] (author-hosted March 2005
version, §5.2).

## Main definitions

* `Cslib.ForMathlib.Convex.moment`: the `n`-th halfline moment `∫ t in Ioi 0, t ^ n * g t`.

## Main results

* `Cslib.ForMathlib.Convex.moment_sq_le`: log-convexity of the moment sequence `M_n(g)` for
  nonnegative `g` with finite `n`-th and `(n + 2)`-th moments on `(0, ∞)` (generalizing the
  rapid-decay hypothesis of [LovaszVempala2007], Lemma 5.3(a), pp. 14–15).
* `Cslib.ForMathlib.Convex.moment_antitone_sq_le`: log-convexity of the shifted sequence
  `M'_0(g) = g 0`, `M'_n(g) = n * M_{n-1}(g)` for antitone `g` on `[0, ∞)` with finite `(n + 1)`-th
  moment on `(0, ∞)` (deriving nonnegativity and generalizing rapid decay while avoiding the
  differentiability reduction used in the proof of [LovaszVempala2007], Lemma 5.3(b), pp. 14–15).
* `Cslib.ForMathlib.Convex.moment_factorial_logconcave`: log-concavity of `M_n(g) / n!` for
  log-concave `g` on `(0, ∞)` ([LovaszVempala2007], Lemma 5.3(c), pp. 15–16).
* `Cslib.ForMathlib.Convex.zero_mul_moment_one_le`: `g 0 * M_1(g) ≤ M_0(g) ^ 2` for log-concave
  `g` on `[0, ∞)` ([LovaszVempala2007], Lemma 5.3(d), pp. 15–16).
* `Cslib.ForMathlib.Convex.le_one_of_isotropic`: `g x ≤ 1` for every mean-zero log-concave
  density with `1 ≤ ∫ x, x ^ 2 * g x` (strengthening [LovaszVempala2007], Lemma 5.5(a), p. 17).
* `Cslib.ForMathlib.Convex.one_div_eight_le_of_isotropic`: `1 / 8 ≤ g 0` for every mean-zero
  log-concave density with `∫ x, x ^ 2 * g x ≤ 1` (strengthening [LovaszVempala2007], Lemma 5.5(b),
  p. 17).

## References

* [LovaszVempala2007] L. Lovász and S. Vempala, *The Geometry of Logconcave Functions and Sampling
  Algorithms*, *Random Structures & Algorithms* 30(3), 307–358, 2007 (author-hosted March 2005
  version, §5.2, pp. 14–17).
-/

public section

open MeasureTheory Real Set Filter Topology Cslib.ForMathlib.Analysis
open scoped ENNReal NNReal Pointwise

namespace Cslib.ForMathlib.Convex

section Moments

/-- The `n`-th halfline moment `∫ t in Set.Ioi 0, t ^ n * g t` of a function `g : ℝ → ℝ`
([LovaszVempala2007], §5.2, p. 14). -/
@[expose] noncomputable def moment (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ n * g t

private theorem moment_nonneg {g : ℝ → ℝ} (hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t) (k : ℕ) :
    0 ≤ moment g k :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (pow_nonneg ht.le k) (hnn t ht)

private theorem ae_eq_zero_of_moment_eq_zero {g : ℝ → ℝ} (hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t)
    {k : ℕ} (hint : IntegrableOn (fun t => t ^ k * g t) (Ioi 0)) (hm0 : moment g k = 0) :
    g =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (pow_nonneg ht.le k) (hnn t ht)) hint).1 hm0
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht ht0
  exact (mul_eq_zero.1 ht).resolve_left (pow_pos ht0 k).ne'

private theorem moment_const_mul_exp {β γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    moment (fun t => β * exp (-γ * t)) n = β * (n.factorial : ℝ) / γ ^ (n + 1) := by
  have h1 : moment (fun t => β * exp (-γ * t)) n =
      β * ∫ t in Ioi (0 : ℝ), (t : ℝ) ^ (n : ℝ) * exp (-γ * t ^ (1 : ℝ)) := by
    rw [moment, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [rpow_natCast, rpow_one]
    ring
  have hlt : (-1 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h1, integral_rpow_mul_exp_neg_mul_rpow one_pos hlt hγ]
  simp only [div_one, Gamma_nat_eq_factorial]
  rw [show -((n : ℝ) + 1) = -((n + 1 : ℕ) : ℝ) by push_cast; ring, rpow_neg hγ.le,
    rpow_natCast]
  ring

private theorem moment_sq_le_on {s : Set ℝ} (hs : MeasurableSet s) {v ρ : ℝ → ℝ}
    (hv : ∀ t ∈ s, 0 ≤ v t) (hρ : ∀ t ∈ s, 0 ≤ ρ t) (n : ℕ)
    (hvm : AEStronglyMeasurable v (volume.restrict s))
    (hn : IntegrableOn (fun t => v t ^ n * ρ t) s)
    (hn2 : IntegrableOn (fun t => v t ^ (n + 2) * ρ t) s) :
    (∫ t in s, v t ^ (n + 1) * ρ t) ^ 2 ≤
      (∫ t in s, v t ^ n * ρ t) * (∫ t in s, v t ^ (n + 2) * ρ t) := by
  have hn1 : IntegrableOn (fun t => v t ^ (n + 1) * ρ t) s := by
    refine ((hn.add hn2).const_mul (2⁻¹ : ℝ)).mono'
      ((hvm.mul hn.aestronglyMeasurable).congr
        (ae_restrict_of_forall_mem hs fun t _ => by
          dsimp only [Pi.mul_apply]
          rw [← mul_assoc, ← pow_succ']))
      (ae_restrict_of_forall_mem hs fun t ht => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hv t ht) _) (hρ t ht))]
    have h2 : 2 * v t ≤ 1 + v t ^ 2 := by nlinarith [sq_nonneg (v t - 1)]
    have hmul := mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg (hv t ht) n) (hρ t ht))
    dsimp only [Pi.mul_apply, Pi.add_apply]
    linarith [show (1 + v t ^ 2) * (v t ^ n * ρ t) = v t ^ n * ρ t + v t ^ (n + 2) * ρ t by ring,
      show 2 * v t * (v t ^ n * ρ t) = 2 * (v t ^ (n + 1) * ρ t) by ring]
  let A := ∫ t in s, v t ^ n * ρ t
  let B := ∫ t in s, v t ^ (n + 1) * ρ t
  let C := ∫ t in s, v t ^ (n + 2) * ρ t
  have hquad (x : ℝ) : 0 ≤ A * (x * x) + (2 * B) * x + C := by
    have h12 : IntegrableOn (fun t => x * x * (v t ^ n * ρ t) + 2 * x * (v t ^ (n + 1) * ρ t)) s :=
      (hn.const_mul _).add (hn1.const_mul _)
    have hnn : 0 ≤ ∫ t in s, (x * x * (v t ^ n * ρ t) + 2 * x * (v t ^ (n + 1) * ρ t)) +
        v t ^ (n + 2) * ρ t := setIntegral_nonneg hs fun t ht => by
      have hsq : 0 ≤ (v t + x) ^ 2 * (v t ^ n * ρ t) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hv t ht) n) (hρ t ht))
      have hid : (v t + x) ^ 2 * (v t ^ n * ρ t) =
          (x * x * (v t ^ n * ρ t) + 2 * x * (v t ^ (n + 1) * ρ t)) + v t ^ (n + 2) * ρ t := by
        simp only [pow_succ]
        ring
      linarith
    rw [integral_add h12 hn2, integral_add (hn.const_mul _) (hn1.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  linarith

/-- The moment sequence `n ↦ moment g n` of a nonnegative function on `(0, ∞)` is log-convex:
`moment g (n + 1) ^ 2 ≤ moment g n * moment g (n + 2)`, assuming the weighted-integrability
preconditions `IntegrableOn (fun t => t ^ n * g t) (Ioi 0)` and
`IntegrableOn (fun t => t ^ (n + 2) * g t) (Ioi 0)` (which generalize the rapid-decay assumption of
[LovaszVempala2007], Lemma 5.3(a), pp. 14–15; without them, Lean's totalized integral sets
divergent moments to `0`, falsifying the inequality for e.g. `g t = (1 + t)⁻¹ ^ 3` at `n = 0`). -/
theorem moment_sq_le {g : ℝ → ℝ} (n : ℕ) (hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t)
    (hn : IntegrableOn (fun t => t ^ n * g t) (Ioi 0))
    (hn2 : IntegrableOn (fun t => t ^ (n + 2) * g t) (Ioi 0)) :
    moment g (n + 1) ^ 2 ≤ moment g n * moment g (n + 2) :=
  moment_sq_le_on measurableSet_Ioi (fun _ ht => ht.le) hnn n
    continuous_id.aestronglyMeasurable hn hn2

private theorem antitone_integrableOn_pow_mul {g : ℝ → ℝ}
    (hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t) (hant : AntitoneOn g (Ici 0)) {m k : ℕ}
    (hint : IntegrableOn (fun t => t ^ m * g t) (Ioi 0)) (hk : k ≤ m) :
    IntegrableOn (fun t => t ^ k * g t) (Ioi 0) := by
  have hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    have hpow : AEStronglyMeasurable (fun t : ℝ => (t ^ m)⁻¹) (volume.restrict (Ioi 0)) :=
      (continuous_pow m).measurable.inv.aestronglyMeasurable
    refine (hpow.mul hint.aestronglyMeasurable).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have htp : t ^ m ≠ 0 := (pow_pos ht m).ne'
    simp [htp]
  have hioc : IntegrableOn (fun t : ℝ => (Ioc (0 : ℝ) 1).indicator (fun _ => g 0) t) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
  refine (hioc.add hint).mono' ((continuous_pow k).aestronglyMeasurable.mul hgm)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have hgt := hnn t ht.le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le k) hgt)]
  dsimp only [Pi.add_apply]
  by_cases ht1 : t ≤ 1
  · have hle : t ^ k * g t ≤ g 0 := by
      simpa using mul_le_mul (pow_le_one₀ ht.le ht1)
        (hant (mem_Ici.2 le_rfl) ht.le ht.le) hgt zero_le_one
    have hm_nn : 0 ≤ t ^ m * g t := mul_nonneg (pow_nonneg ht.le m) hgt
    rw [indicator_of_mem (mem_Ioc.2 ⟨ht, ht1⟩)]
    linarith
  · push Not at ht1
    have hle : t ^ k * g t ≤ t ^ m * g t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1.le hk) hgt
    rw [indicator_of_notMem fun h => ht1.not_ge (mem_Ioc.1 h).2]
    linarith

private theorem antitone_superlevel_ae {g : ℝ → ℝ} (hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t)
    (hant : AntitoneOn g (Ici 0)) (hint : IntegrableOn g (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    let S : Set ℝ := {t ∈ Ioi (0 : ℝ) | y < g t}
    S =ᵐ[volume] Ioc 0 (volume.real S) := by
  intro S
  let R := sSup S
  have hbdd : BddAbove S := ⟨(∫ t in Ioi (0 : ℝ), g t) / y, fun t ht => (le_div_iff₀' hy).2 <| by
    have h1 := setIntegral_mono_on integrableOn_const (hint.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc fun _ hu => (lt_of_lt_of_le ht.2 (hant hu.1.le ht.1.le hu.2)).le
    have h2 : ∫ u in Ioc 0 t, g u ≤ ∫ u in Ioi (0 : ℝ), g u := setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => hnn u hu.le)
      (ae_of_all _ fun _ hu => (mem_Ioc.1 hu).1)
    simpa [Real.volume_real_Ioc_of_le ht.1.le, mul_comm] using h1.trans h2⟩
  have h1 : Ioo 0 R ⊆ S := fun t ht => by
    obtain ⟨u, hu, htu⟩ := (lt_csSup_iff hbdd (by_contra fun hem => by
      have h : t < R := ht.2; simp only [R, Set.not_nonempty_iff_eq_empty.1 hem,
        Real.sSup_empty] at h; linarith [ht.1])).1 ht.2
    exact ⟨ht.1, lt_of_lt_of_le hu.2 (hant ht.1.le hu.1.le htu.le)⟩
  have h2 : S ⊆ Ioc 0 R := fun t ht => ⟨ht.1, le_csSup hbdd ht⟩
  have hSae : S =ᵐ[volume] Ioc 0 R := by
    filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := R)] with t ht
    exact ⟨fun h => h2 h, fun h => h1 (ht.mpr h)⟩
  have hR : volume.real S = R := by
    rw [measureReal_def, measure_congr hSae, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (Real.sSup_nonneg (s := S) fun _ ht => (mem_Ioi.1 ht.1).le)]
  exact hR ▸ hSae

private theorem moment_eq_layercake_antitone {g : ℝ → ℝ}
    (hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t) (hant : AntitoneOn g (Ici 0))
    (hint0 : IntegrableOn g (Ioi 0))
    (hRm : Measurable (fun y => volume.real {t ∈ Ioi (0 : ℝ) | y < g t})) {j : ℕ}
    (hintj : IntegrableOn (fun t => t ^ j * g t) (Ioi 0)) :
    let R : ℝ → ℝ := fun y => volume.real {t ∈ Ioi (0 : ℝ) | y < g t}
    (j + 1 : ℝ) * moment g j = ∫ y in Ioo 0 (g 0), R y ^ (j + 1) ∧
      IntegrableOn (fun y => R y ^ (j + 1)) (Ioo 0 (g 0)) := by
  intro R
  let ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (t ^ j))
  have hlhs : ∫⁻ t, ENNReal.ofReal (g t) ∂ν = ENNReal.ofReal (moment g j) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (continuous_pow j).measurable.ennreal_ofReal.aemeasurable hint0.aemeasurable.ennreal_ofReal,
      moment, ofReal_integral_eq_lintegral_ofReal hintj (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht => mul_nonneg (pow_nonneg ht.le j) (hnn t ht.le))]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      simp [ENNReal.ofReal_mul (pow_nonneg ht.le j)]
  have hlayer := lintegral_eq_lintegral_meas_lt ν
    (withDensity_absolutelyContinuous _ _ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      hnn t ht.le)) (hint0.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _))
  have heq : ∫⁻ y in Ioo 0 (g 0), ENNReal.ofReal (R y ^ (j + 1)) =
      ENNReal.ofReal ((j + 1 : ℝ) * moment g j) := by
    rw [ENNReal.ofReal_mul (by positivity), ← hlhs, hlayer,
      ← lintegral_const_mul _ (Antitone.measurable fun _ _ h =>
        measure_mono fun _ ht => lt_of_le_of_lt h ht),
      ← Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self (μ := volume),
      ← lintegral_indicator measurableSet_Ioo]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_).symm
    have hν : ENNReal.ofReal (j + 1 : ℝ) * ν {t | y < g t} = ENNReal.ofReal (R y ^ (j + 1)) := by
      rw [withDensity_apply', Measure.restrict_restrict₀' measurableSet_Ioi.nullMeasurableSet,
        inter_comm, setLIntegral_congr (show Ioi (0 : ℝ) ∩ {t | y < g t} =ᵐ[volume] Ioc 0 (R y)
          from antitone_superlevel_ae hnn hant hint0 hy),
        ← ofReal_integral_eq_lintegral_ofReal
          ((continuous_pow j).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => pow_nonneg ht.1.le j),
        ← intervalIntegral.integral_of_le measureReal_nonneg, integral_pow,
        zero_pow (Nat.succ_ne_zero j), sub_zero, ← ENNReal.ofReal_mul (by positivity),
        mul_div_cancel₀ _ (by positivity)]
    by_cases hy1 : y < g 0
    · rw [indicator_of_mem (mem_Ioo.2 ⟨hy, hy1⟩), hν]
    · rw [indicator_of_notMem fun (h : y ∈ Ioo 0 (g 0)) => hy1 h.2, hν]
      have hem : {t ∈ Ioi (0 : ℝ) | y < g t} = ∅ := eq_empty_of_forall_notMem fun t ht =>
        not_lt.2 ((hant (mem_Ici.2 le_rfl) ht.1.le ht.1.le).trans (not_lt.1 hy1)) ht.2
      simp only [R, hem, measureReal_empty, zero_pow (Nat.succ_ne_zero j), ENNReal.ofReal_zero]
  have hRint : IntegrableOn (fun y => R y ^ (j + 1)) (Ioo 0 (g 0)) :=
    ⟨(hRm.pow_const (j + 1)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ =>
        pow_nonneg measureReal_nonneg _)).2 (heq ▸ ENNReal.ofReal_lt_top)⟩
  have hint_eq := ofReal_integral_eq_lintegral_ofReal hRint
    (.of_forall fun _ => pow_nonneg measureReal_nonneg _)
  rw [heq, ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioo fun _ _ => pow_nonneg measureReal_nonneg _)
    (mul_nonneg (by positivity) (moment_nonneg (fun t ht => hnn t ht.le) j))] at hint_eq
  exact ⟨hint_eq.symm, hRint⟩

/-- For an antitone function `g` on `[0, ∞)` with finite `(n + 1)`-th moment on `(0, ∞)`
(`IntegrableOn (fun t => t ^ (n + 1) * g t) (Ioi 0)`), `g` is nonnegative on `[0, ∞)` and the
shifted moment sequence `M'_0(g) = g 0`, `M'_k(g) = k * moment g (k - 1)` (`k ≥ 1`) is log-convex
(generalizing the rapid-decay assumption of [LovaszVempala2007], Lemma 5.3(b), pp. 14–15, and
avoiding the differentiability reduction used in its proof; without the weighted-integrability
hypothesis, Lean's totalized integral sets divergent moments to `0`, falsifying the inequality for
e.g. `g t = (1 + t)⁻¹ ^ 2` at `n = 0` and `g t = (1 + t)⁻¹ ^ 3` at `n = 1`). -/
theorem moment_antitone_sq_le {g : ℝ → ℝ} (n : ℕ) (hant : AntitoneOn g (Ici 0))
    (hint : IntegrableOn (fun t => t ^ (n + 1) * g t) (Ioi 0)) :
    let m : ℕ → ℝ := fun k => match k with | 0 => g 0 | j + 1 => (j + 1 : ℝ) * moment g j
    m (n + 1) ^ 2 ≤ m n * m (n + 2) := by
  intro m
  have hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t := fun t₀ ht₀ => by
    by_contra! hlt
    have hc : IntegrableOn (fun _ : ℝ => -g t₀) (Ioi (max t₀ 1)) :=
      Integrable.mono (hint.mono_set (Ioi_subset_Ioi (zero_le_one.trans (le_max_right t₀ 1))))
        continuous_const.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi
          fun t ht => by
            have ht1 : 1 ≤ t := (le_max_right t₀ 1).trans ht.le
            have hgt := hant ht₀ (zero_le_one.trans ht1) ((le_max_left t₀ 1).trans ht.le)
            rw [Real.norm_of_nonneg (neg_pos.2 hlt).le, Real.norm_eq_abs]
            exact le_trans (by nlinarith [one_le_pow₀ ht1 (n := n + 1)]) (neg_le_abs _))
    simp [integrableOn_const_iff, hlt.ne] at hc
  rcases (hnn 0 (mem_Ici.2 le_rfl)).eq_or_lt with hg0 | hg0_pos
  · have hm_zero (j : ℕ) : moment g j = 0 := setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      simp [le_antisymm (hg0 ▸ hant (mem_Ici.2 le_rfl) ht.le ht.le) (hnn t ht.le)]
    cases n <;> simp [m, ← hg0, hm_zero]
  let R : ℝ → ℝ := fun y => volume.real {t ∈ Ioi (0 : ℝ) | y < g t}
  have hRm : Measurable R := Measurable.ennreal_toReal (Antitone.measurable
    fun _ _ hy => measure_mono fun _ ht => ⟨ht.1, lt_of_le_of_lt hy ht.2⟩)
  have hmk (k : ℕ) (hk : k ≤ n + 2) : m k = ∫ y in Ioo 0 (g 0), R y ^ k * 1 ∧
      IntegrableOn (fun y => R y ^ k * 1) (Ioo 0 (g 0)) := by
    cases k with
    | zero => refine ⟨by simp [m, Real.volume_real_Ioo_of_le hg0_pos.le], by simp⟩
    | succ j =>
      obtain ⟨heq, hintR⟩ := moment_eq_layercake_antitone hnn hant
        (by simpa using antitone_integrableOn_pow_mul hnn hant hint (Nat.zero_le _)) hRm
        (antitone_integrableOn_pow_mul hnn hant hint (Nat.le_of_succ_le_succ hk))
      simpa only [m, mul_one] using And.intro heq hintR
  have hsq := moment_sq_le_on measurableSet_Ioo (fun _ _ => measureReal_nonneg)
    (fun _ _ => zero_le_one) n hRm.aestronglyMeasurable (hmk n (by omega)).2 (hmk (n + 2) le_rfl).2
  rwa [← (hmk n (by omega)).1, ← (hmk (n + 1) (by omega)).1, ← (hmk (n + 2) le_rfl).1] at hsq

private theorem ratio_superlevel_convex {g : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hg : IsLogconcave (s.indicator g)) {β γ : ℝ} (hβ : 0 < β) :
    Convex ℝ (s ∩ {t | β * exp (-γ * t) ≤ g t}) := by
  have hexp : IsLogconcave (fun t : ℝ => β⁻¹ * exp (γ * t)) := by
    have hconc : ConcaveOn ℝ univ (fun t : ℝ => γ * t) :=
      (LinearMap.mul ℝ ℝ γ).concaveOn convex_univ
    simpa using (isLogconcave_indicator_exp hconc).const_mul (inv_pos.2 hβ).le
  have hconv := (hexp.mul hg).convex_superlevel 1
  have heq : s ∩ {t | β * exp (-γ * t) ≤ g t} =
      s ∩ {t | 1 ≤ (β⁻¹ * exp (γ * t)) * s.indicator g t} := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hts, hle⟩ => ⟨hts, ?_⟩, fun ⟨hts, hle⟩ => ⟨hts, ?_⟩⟩
    · rw [indicator_of_mem hts, mul_comm β⁻¹ (exp (γ * t)), mul_assoc]
      calc (1 : ℝ) = (exp (γ * t) * exp (-γ * t)) * (β⁻¹ * β) := by
            rw [← exp_add, neg_mul, add_neg_cancel, exp_zero, inv_mul_cancel₀ hβ.ne', mul_one]
        _ = exp (γ * t) * (β⁻¹ * (β * exp (-γ * t))) := by ring
        _ ≤ exp (γ * t) * (β⁻¹ * g t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (inv_pos.2 hβ).le)
              (exp_pos _).le
    · rw [indicator_of_mem hts] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (mul_pos hβ (exp_pos (-γ * t))).le
      calc β * exp (-γ * t) = (β * exp (-γ * t)) * 1 := (mul_one _).symm
        _ ≤ (β * exp (-γ * t)) * (β⁻¹ * exp (γ * t) * g t) := hmul
        _ = (β * β⁻¹) * (exp (-γ * t) * exp (γ * t)) * g t := by ring
        _ = g t := by
            rw [mul_inv_cancel₀ hβ.ne', ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one,
              one_mul]
  rw [heq]
  exact hs.inter hconv

private theorem integral_Ioi_pow_mul_diff_exp {g : ℝ → ℝ} (n : ℕ) {β γ : ℝ} (hγ : 0 < γ)
    (hint : IntegrableOn (fun t => t ^ n * g t) (Ioi 0)) :
    IntegrableOn (fun t => t ^ n * (β * exp (-γ * t) - g t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ n * (β * exp (-γ * t) - g t) =
        moment (fun t => β * exp (-γ * t)) n - moment g n := by
  have hinh : IntegrableOn (fun t => t ^ n * (β * exp (-γ * t))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
      (b := γ) (neg_one_lt_zero.trans_le n.cast_nonneg) one_pos hγ).const_mul β)
      (fun t _ => by simp only [rpow_natCast, rpow_one]; ring) measurableSet_Ioi
  have hsub : (fun t => t ^ n * (β * exp (-γ * t) - g t)) =
      (fun t => t ^ n * (β * exp (-γ * t))) - (fun t => t ^ n * g t) := by
    ext t
    simp [mul_sub]
  refine ⟨hsub ▸ hinh.sub hint, ?_⟩
  simp_rw [mul_sub]
  exact integral_sub hinh hint

private theorem integral_poly_mul_diff_exp {g : ℝ → ℝ} (n : ℕ) {β γ : ℝ} (hγ : 0 < γ)
    (hint0 : IntegrableOn (fun t => t ^ n * g t) (Ioi 0))
    (hint1 : IntegrableOn (fun t => t ^ (n + 1) * g t) (Ioi 0))
    (hint2 : IntegrableOn (fun t => t ^ (n + 2) * g t) (Ioi 0)) (c₂ c₁ c₀ : ℝ)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (c₂ * t ^ 2 + c₁ * t + c₀) * (β * exp (-γ * t) - g t)) :
    0 ≤ c₂ * (moment (fun t => β * exp (-γ * t)) (n + 2) - moment g (n + 2)) +
        c₁ * (moment (fun t => β * exp (-γ * t)) (n + 1) - moment g (n + 1)) +
        c₀ * (moment (fun t => β * exp (-γ * t)) n - moment g n) := by
  obtain ⟨hd0, heq0⟩ := integral_Ioi_pow_mul_diff_exp n hγ hint0 (β := β)
  obtain ⟨hd1, heq1⟩ := integral_Ioi_pow_mul_diff_exp (n + 1) hγ hint1 (β := β)
  obtain ⟨hd2, heq2⟩ := integral_Ioi_pow_mul_diff_exp (n + 2) hγ hint2 (β := β)
  have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), (c₂ * t ^ 2 + c₁ * t + c₀) * t ^ n * (β * exp (-γ * t) - g t) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      (mul_nonneg (hpos t ht) (pow_nonneg ht.le n)).trans_eq (by ring)
  have hid (t : ℝ) : (c₂ * t ^ 2 + c₁ * t + c₀) * t ^ n * (β * exp (-γ * t) - g t) =
      c₂ * (t ^ (n + 2) * (β * exp (-γ * t) - g t)) +
        c₁ * (t ^ (n + 1) * (β * exp (-γ * t) - g t)) +
        c₀ * (t ^ n * (β * exp (-γ * t) - g t)) := by
    simp only [pow_add, pow_one]
    ring
  have h21 : IntegrableOn (fun t => c₂ * (t ^ (n + 2) * (β * exp (-γ * t) - g t)) +
      c₁ * (t ^ (n + 1) * (β * exp (-γ * t) - g t))) (Ioi 0) :=
    (hd2.const_mul c₂).add (hd1.const_mul c₁)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hid t,
    integral_add h21 (hd0.const_mul c₀), integral_add (hd2.const_mul c₂) (hd1.const_mul c₁),
    integral_const_mul, integral_const_mul, integral_const_mul, heq2, heq1, heq0] at h0
  exact h0

private theorem moment_le_matched_exp {g : ℝ → ℝ} {n : ℕ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hg : IsLogconcave ((Ioi (0 : ℝ)).indicator g))
    (hint0 : IntegrableOn (fun t => t ^ n * g t) (Ioi 0))
    (hint1 : IntegrableOn (fun t => t ^ (n + 1) * g t) (Ioi 0))
    (hint2 : IntegrableOn (fun t => t ^ (n + 2) * g t) (Ioi 0))
    (hhn : moment (fun t => β * exp (-γ * t)) n = moment g n)
    (hhn2 : moment (fun t => β * exp (-γ * t)) (n + 2) = moment g (n + 2)) :
    moment (fun t => β * exp (-γ * t)) (n + 1) ≤ moment g (n + 1) := by
  let h : ℝ → ℝ := fun t => β * exp (-γ * t)
  let A : Set ℝ := Ioi (0 : ℝ) ∩ {t | h t ≤ g t}
  have hAconv : Convex ℝ A := ratio_superlevel_convex (convex_Ioi 0) hg hβ
  have h_quad (c₂ c₁ c₀ : ℝ) (hc1 : c₁ < 0)
      (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (c₂ * t ^ 2 + c₁ * t + c₀) * (h t - g t)) :
      moment h (n + 1) ≤ moment g (n + 1) := by
    have h0 := integral_poly_mul_diff_exp n hγ hint0 hint1 hint2 c₂ c₁ c₀ hpos
    simp only [hhn, hhn2, sub_self, mul_zero, add_zero, zero_add] at h0
    nlinarith
  have hAbdd_below : BddBelow A := ⟨0, fun _ ht => ht.1.le⟩
  by_cases hAbdd : BddAbove A
  · by_cases hAne : A.Nonempty
    · let a := sInf A
      let b := sSup A
      have ⟨t₀, ht₀⟩ := hAne
      have hab_le : a ≤ b := (csInf_le hAbdd_below ht₀).trans (le_csSup hAbdd ht₀)
      have ha_nn : 0 ≤ a := le_csInf hAne fun _ ht => ht.1.le
      have hb_pos : 0 < b := lt_of_lt_of_le ht₀.1 (le_csSup hAbdd ht₀)
      refine h_quad 1 (-(a + b)) (a * b) (by linarith) fun t ht => ?_
      have hid : 1 * t ^ 2 + -(a + b) * t + a * b = (t - a) * (t - b) := by ring
      rw [hid]
      rcases lt_trichotomy t a with hta | rfl | hta
      · have hlt : g t < h t := not_le.1 fun hge => hta.not_ge (csInf_le hAbdd_below ⟨ht, hge⟩)
        exact mul_nonneg (by nlinarith) (sub_pos.2 hlt).le
      · simp
      · rcases lt_trichotomy t b with htb | rfl | htb
        · obtain ⟨x, hx, hxa⟩ := (csInf_lt_iff hAbdd_below hAne).1 hta
          obtain ⟨y, hy, hby⟩ := (lt_csSup_iff hAbdd hAne).1 htb
          have hmem := hAconv.ordConnected.out hx hy ⟨hxa.le, hby.le⟩
          exact mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sub_nonpos.2 hmem.2)
        · simp
        · have hlt : g t < h t := not_le.1 fun hge => htb.not_ge (le_csSup hAbdd ⟨ht, hge⟩)
          exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_pos.2 hlt).le
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      refine h_quad 1 (-2) 1 (by norm_num) fun t ht => ?_
      have hlt : g t < h t := not_le.1 fun hge => by
        have hmem : t ∈ A := ⟨ht, hge⟩
        simp [hAne] at hmem
      rw [show 1 * t ^ 2 + -2 * t + 1 = (t - 1) ^ 2 by ring]
      exact mul_nonneg (sq_nonneg _) (sub_pos.2 hlt).le
  · have hAne : A.Nonempty := by_contra fun hem =>
      hAbdd (Set.not_nonempty_iff_eq_empty.1 hem ▸ bddAbove_empty)
    let a := sInf A
    refine h_quad 0 (-1) a (by norm_num) fun t ht => ?_
    have hid : (0 * t ^ 2 + -1 * t + a) * (h t - g t) = (t - a) * (g t - h t) := by ring
    rw [hid]
    rcases lt_or_ge t a with hta | hta
    · have hlt : g t < h t := not_le.1 fun hge => hta.not_ge (csInf_le hAbdd_below ⟨ht, hge⟩)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.2 hlt.le)
    · rcases hta.eq_or_lt with rfl | hta_lt
      · simp
      · obtain ⟨x, hx, hxa⟩ := (csInf_lt_iff hAbdd_below hAne).1 hta_lt
        obtain ⟨y, hy, hty⟩ : ∃ y ∈ A, t < y := by
          by_contra! hno
          exact hAbdd ⟨t, hno⟩
        have hmem := hAconv.ordConnected.out hx hy ⟨hxa.le, hty.le⟩
        exact mul_nonneg (by linarith) (sub_nonneg.2 hmem.2)

/-- For a log-concave function `g` on `(0, ∞)` integrable on `(0, ∞)`, the sequence
`n ↦ moment g n / n!` is log-concave:
`(n + 1) * moment g n * moment g (n + 2) ≤ (n + 2) * moment g (n + 1) ^ 2`
([LovaszVempala2007], Lemma 5.3(c), pp. 15–16). -/
theorem moment_factorial_logconcave {g : ℝ → ℝ} (n : ℕ)
    (hg : IsLogconcave ((Ioi (0 : ℝ)).indicator g)) (hgi : IntegrableOn g (Ioi 0)) :
    (n + 1 : ℝ) * moment g n * moment g (n + 2) ≤ (n + 2 : ℝ) * moment g (n + 1) ^ 2 := by
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht => by simpa [ht] using hg.nonneg t
  have hint (k : ℕ) : IntegrableOn (fun t => t ^ k * g t) (Ioi 0) :=
    hg.integrableOn_pow_mul hgi k
  rcases (moment_nonneg hnn n).eq_or_lt with hn0 | hn_pos
  · rw [← hn0, mul_zero, zero_mul]
    positivity
  rcases (moment_nonneg hnn (n + 2)).eq_or_lt with hn20 | hn2_pos
  · rw [← hn20, mul_zero]
    positivity
  let γ : ℝ := √((n + 2 : ℝ) * (n + 1 : ℝ) * moment g n / moment g (n + 2))
  have hγ : 0 < γ := sqrt_pos.2 (by positivity)
  let β : ℝ := moment g n * γ ^ (n + 1) / (n.factorial : ℝ)
  have hβ : 0 < β :=
    div_pos (mul_pos hn_pos (pow_pos hγ _)) (Nat.cast_pos.2 (Nat.factorial_pos n))
  let h : ℝ → ℝ := fun t => β * exp (-γ * t)
  have hγ2 : γ ^ 2 = (n + 2 : ℝ) * (n + 1 : ℝ) * moment g n / moment g (n + 2) :=
    sq_sqrt (by positivity)
  have hhn : moment h n = moment g n := by
    rw [moment_const_mul_exp hγ n]
    dsimp only [β]
    field_simp
  have hhn2 : moment h (n + 2) = moment g (n + 2) := by
    rw [moment_const_mul_exp hγ (n + 2), Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [show γ ^ (n + 2 + 1) = γ ^ (n + 1) * γ ^ 2 by ring, hγ2]
    dsimp only [β]
    field_simp
    ring
  have hhn1 : moment h (n + 1) = moment g n * (n + 1 : ℝ) / γ := by
    rw [moment_const_mul_exp hγ (n + 1), Nat.factorial_succ]
    push_cast
    rw [show γ ^ (n + 1 + 1) = γ ^ (n + 1) * γ by ring]
    dsimp only [β]
    field_simp
  have hle := moment_le_matched_exp hβ hγ hg (hint n) (hint (n + 1)) (hint (n + 2)) hhn hhn2
  rw [hhn1] at hle
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  rw [div_pow, hγ2] at hsq
  have hpos : (0 : ℝ) < n + 2 := by positivity
  field_simp at hsq
  nlinarith

private theorem isLogconcave_Ioi_of_Ici {g : ℝ → ℝ}
    (hg : IsLogconcave ((Ici (0 : ℝ)).indicator g)) :
    IsLogconcave ((Ioi (0 : ℝ)).indicator g) := by
  simpa only [Set.indicator_indicator, Set.inter_eq_left.2 Ioi_subset_Ici_self] using
    hg.indicator (convex_Ioi 0)

/-- For a log-concave function `g` on `[0, ∞)` integrable on `(0, ∞)`,
`g 0 * moment g 1 ≤ moment g 0 ^ 2` ([LovaszVempala2007], Lemma 5.3(d), pp. 15–16). -/
theorem zero_mul_moment_one_le {g : ℝ → ℝ}
    (hg : IsLogconcave ((Ici (0 : ℝ)).indicator g)) (hgi : IntegrableOn g (Ioi 0)) :
    g 0 * moment g 1 ≤ moment g 0 ^ 2 := by
  have hg_oi : IsLogconcave ((Ioi (0 : ℝ)).indicator g) := isLogconcave_Ioi_of_Ici hg
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht => by simpa [ht.le] using hg.nonneg t
  have hint (k : ℕ) : IntegrableOn (fun t => t ^ k * g t) (Ioi 0) :=
    hg_oi.integrableOn_pow_mul hgi k
  rcases (by simpa using hg.nonneg 0 : 0 ≤ g 0).eq_or_lt with hg0 | hg0_pos
  · rw [← hg0, zero_mul]
    positivity
  rcases (moment_nonneg hnn 0).eq_or_lt with hm0 | hm0_pos
  · have hae := ae_eq_zero_of_moment_eq_zero hnn (by simpa using hint 0) hm0.symm
    have hm1 : moment g 1 = 0 := integral_eq_zero_of_ae (hae.mono fun t ht => by simp [ht])
    rw [hm1, mul_zero, ← hm0, sq, zero_mul]
  let γ : ℝ := g 0 / moment g 0
  have hγ : 0 < γ := div_pos hg0_pos hm0_pos
  let h : ℝ → ℝ := fun t => g 0 * exp (-γ * t)
  have hh0 : moment h 0 = moment g 0 := by
    rw [moment_const_mul_exp hγ 0]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one, γ]
    field_simp
  have hh1 : moment h 1 = moment g 0 ^ 2 / g 0 := by
    rw [moment_const_mul_exp hγ 1, Nat.factorial_one, Nat.cast_one, mul_one,
      show (1 : ℕ) + 1 = 2 by rfl]
    dsimp only [γ]
    field_simp
  suffices hle : moment g 1 ≤ moment h 1 by
    rw [hh1] at hle
    exact (le_div_iff₀' hg0_pos).1 hle
  let A : Set ℝ := Ici (0 : ℝ) ∩ {t | h t ≤ g t}
  have hAconv : Convex ℝ A := ratio_superlevel_convex (convex_Ici 0) hg hg0_pos
  have h0_mem : (0 : ℝ) ∈ A := ⟨mem_Ici.2 le_rfl, by simp [h]⟩
  by_cases hAbdd : BddAbove A
  · let a := sSup A
    have h0 := integral_poly_mul_diff_exp 0 hγ (hint 0) (hint 1) (hint 2) 0 1 (-a) fun t ht => by
      have hid : (0 * t ^ 2 + 1 * t + -a) * (h t - g t) = (t - a) * (h t - g t) := by ring
      rw [hid]
      rcases lt_trichotomy t a with hta | rfl | hta
      · obtain ⟨y, hy, hty⟩ := (lt_csSup_iff hAbdd ⟨0, h0_mem⟩).1 hta
        have hmem := hAconv.ordConnected.out h0_mem hy ⟨ht.le, hty.le⟩
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.2 hmem.2)
      · simp
      · have hlt : g t < h t := not_le.1 fun hge => hta.not_ge (le_csSup hAbdd ⟨ht.le, hge⟩)
        exact mul_nonneg (by linarith) (sub_pos.2 hlt).le
    rw [zero_mul, zero_add, hh0, sub_self, mul_zero, add_zero, one_mul] at h0
    linarith
  · have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t - h t := fun t ht => by
      obtain ⟨y, hy, hty⟩ : ∃ y ∈ A, t < y := by
        by_contra! hno
        exact hAbdd ⟨t, hno⟩
      exact sub_nonneg.2 (hAconv.ordConnected.out h0_mem hy ⟨ht.le, hty.le⟩).2
    obtain ⟨hd0, heq0⟩ := integral_Ioi_pow_mul_diff_exp 0 hγ (hint 0) (β := g 0)
    have hint_zero : ∫ t in Ioi (0 : ℝ), (g t - h t) = 0 := by
      have h0' : (fun t => g t - h t) = fun t => -(t ^ 0 * (h t - g t)) := by ext t; simp [h]
      rw [h0', integral_neg, heq0, hh0, sub_self, neg_zero]
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hpos)
      (hd0.neg.congr_fun (fun t _ => by simp [h]) measurableSet_Ioi)).1 hint_zero
    exact (integral_congr_ae (hae.mono fun t ht => by
      dsimp only [Pi.zero_apply] at ht ⊢; rw [show g t = h t by linarith])).le

end Moments

section Isotropic1D

private theorem shift_moments {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    (hg1 : ∫ x, g x = 1) (hmean : ∫ x, x * g x = 0) (z : ℝ) :
    let gp : ℝ → ℝ := fun t => g (z + t)
    let gm : ℝ → ℝ := fun t => g (z - t)
    IsLogconcave gp ∧ IntegrableOn gp (Ioi 0) ∧
      IsLogconcave gm ∧ IntegrableOn gm (Ioi 0) ∧
      moment gp 0 + moment gm 0 = 1 ∧
      moment gm 1 - moment gp 1 = z ∧
      moment gp 2 + moment gm 2 = (∫ x, x ^ 2 * g x) + z ^ 2 := by
  intro gp gm
  have h1 : Integrable (fun x => x * g x) := by
    simpa using hg.integrable_pow_mul hgi 1
  have h2 := hg.integrable_pow_mul hgi 2
  have hMp (k : ℕ) : moment gp k = ∫ x in Ioi z, (x - z) ^ k * g x := by
    have hmp := (measurePreserving_add_left volume z).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft z).measurableEmbedding (fun x => (x - z) ^ k * g x) (Ioi z)
    simpa [moment, gp, show (fun t => z + t) ⁻¹' Ioi z = Ioi (0 : ℝ) from ext fun _ => by simp]
      using hmp
  have hMm (k : ℕ) : moment gm k = ∫ x in Iio z, (z - x) ^ k * g x := by
    have hmp := (Measure.measurePreserving_sub_left volume z).setIntegral_preimage_emb
      (MeasurableEquiv.subLeft z).measurableEmbedding (fun x => (z - x) ^ k * g x) (Iio z)
    simpa [moment, gm, show (fun t => z - t) ⁻¹' Iio z = Ioi (0 : ℝ) from ext fun _ => by simp]
      using hmp
  have hsplit (φ : ℝ → ℝ) (hφ : Integrable φ) :
      (∫ x in Iio z, φ x) + (∫ x in Ioi z, φ x) = ∫ x, φ x := by
    simpa [compl_Iio, integral_Ici_eq_integral_Ioi] using
      integral_add_compl (s := Iio z) measurableSet_Iio hφ
  have hi1 : Integrable (fun x => (x - z) * g x) :=
    (h1.sub (hgi.const_mul z)).congr (.of_forall fun x => by simp [sub_mul])
  have hi2 : Integrable (fun x => (x - z) ^ 2 * g x) :=
    ((h2.sub (h1.const_mul (2 * z))).add (hgi.const_mul (z ^ 2))).congr
      (.of_forall fun x => by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
  refine ⟨hg.comp_affineMap (AffineMap.const ℝ ℝ z + AffineMap.id ℝ ℝ),
    (by simpa [gp, add_comm] using hgi.comp_add_right z : Integrable gp).integrableOn,
    hg.comp_affineMap (AffineMap.const ℝ ℝ z - AffineMap.id ℝ ℝ),
    (by simpa [gm, sub_eq_add_neg, neg_add_eq_sub] using
      hgi.comp_neg.comp_add_right (-z) : Integrable gm).integrableOn, ?_, ?_, ?_⟩
  · simp [hMp 0, hMm 0, add_comm, hsplit g hgi, hg1]
  · have hfull : ∫ x, (x - z) * g x = -z := by
      simp_rw [sub_mul]
      rw [integral_sub h1 (hgi.const_mul z), integral_const_mul, hmean, hg1]
      ring
    have hneg : ∫ x in Iio z, (z - x) * g x = -∫ x in Iio z, (x - z) * g x := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Iio fun x _ => by ring
    simp only [hMp 1, hMm 1, pow_one, hneg]
    linarith [hsplit (fun x => (x - z) * g x) hi1, hfull]
  · have hfull : ∫ x, (x - z) ^ 2 * g x = (∫ x, x ^ 2 * g x) + z ^ 2 := by
      have hid (x : ℝ) : (x - z) ^ 2 * g x = (x ^ 2 * g x - 2 * z * (x * g x)) + z ^ 2 * g x := by
        ring
      have h12 : Integrable (fun x => x ^ 2 * g x - 2 * z * (x * g x)) :=
        h2.sub (h1.const_mul (2 * z))
      rw [integral_congr_ae (.of_forall hid),
        integral_add h12 (hgi.const_mul (z ^ 2)),
        integral_sub h2 (h1.const_mul (2 * z)), integral_const_mul, integral_const_mul,
        hmean, hg1]
      ring
    have heq_m : ∫ x in Iio z, (z - x) ^ 2 * g x = ∫ x in Iio z, (x - z) ^ 2 * g x :=
      setIntegral_congr_fun measurableSet_Iio fun x _ => by ring
    rw [hMp 2, hMm 2, heq_m, add_comm, hsplit (fun x => (x - z) ^ 2 * g x) hi2, hfull]

private theorem halfline_isotropic_bounds {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : IntegrableOn f (Ioi 0)) (hf0 : 1 < f 0) (hf_le : moment f 0 ≤ 1) :
    moment f 1 ≤ moment f 0 ∧ moment f 2 ≤ 2 * moment f 0 * moment f 1 ∧
      (0 < moment f 0 → moment f 2 < 2 * moment f 0 * moment f 1) := by
  have hf_ci : IsLogconcave ((Ici (0 : ℝ)).indicator f) := hf.indicator (convex_Ici 0)
  have hf_oi : IsLogconcave ((Ioi (0 : ℝ)).indicator f) := hf.indicator (convex_Ioi 0)
  have hm0_nn : 0 ≤ moment f 0 := moment_nonneg (fun t _ => hf.nonneg t) 0
  have hm1_le : moment f 1 ≤ moment f 0 := by
    have hd := zero_mul_moment_one_le hf_ci hfi
    nlinarith
  have hlt : 0 < moment f 0 → moment f 2 < 2 * moment f 0 * moment f 1 := fun hm0_pos => by
    have hc := moment_factorial_logconcave 0 hf_oi hfi
    simp only [Nat.cast_zero, zero_add] at hc
    have hm1_pos : 0 < moment f 1 := by
      rcases (moment_nonneg (fun t _ => hf.nonneg t) 1).eq_or_lt with hm1_0 | hm1_p
      · have hae := ae_eq_zero_of_moment_eq_zero (fun t _ => hf.nonneg t)
          (hf_oi.integrableOn_pow_mul hfi 1) hm1_0.symm
        have hm0_0 : moment f 0 = 0 := integral_eq_zero_of_ae (hae.mono fun t ht => by simp [ht])
        linarith
      · exact hm1_p
    have hd := zero_mul_moment_one_le hf_ci hfi
    have h1 : moment f 1 < moment f 0 ^ 2 := by nlinarith
    have h2 : moment f 0 * moment f 2 < 2 * moment f 1 * moment f 0 ^ 2 := by nlinarith
    nlinarith
  refine ⟨hm1_le, ?_, hlt⟩
  rcases hm0_nn.eq_or_lt with hm0_0 | hm0_pos
  · have hae := ae_eq_zero_of_moment_eq_zero (fun t _ => hf.nonneg t) (by simpa using hfi)
      hm0_0.symm
    have hm2 : moment f 2 = 0 := integral_eq_zero_of_ae (hae.mono fun t ht => by simp [ht])
    simp [hm2, ← hm0_0]
  · exact (hlt hm0_pos).le

/-- Every mean-zero 1D log-concave density `g` with `1 ≤ ∫ x, x ^ 2 * g x` satisfies `g x ≤ 1`
for all `x : ℝ` (strengthening [LovaszVempala2007], Lemma 5.5(a), p. 17). -/
theorem le_one_of_isotropic {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    (hg1 : ∫ x, g x = 1) (hmean : ∫ x, x * g x = 0) (hvar : 1 ≤ ∫ x, x ^ 2 * g x) (z : ℝ) :
    g z ≤ 1 := by
  by_contra! hlt
  obtain ⟨hgp_lc, hgp_int, hgm_lc, hgm_int, h0, hdiff1, hsum2⟩ :=
    shift_moments hg hgi hg1 hmean z
  let gp := fun t => g (z + t)
  let gm := fun t => g (z - t)
  have hM0_nn : 0 ≤ moment gp 0 := moment_nonneg (fun t _ => hgp_lc.nonneg t) 0
  have hN0_nn : 0 ≤ moment gm 0 := moment_nonneg (fun t _ => hgm_lc.nonneg t) 0
  have hN1_nn : 0 ≤ moment gm 1 := moment_nonneg (fun t _ => hgm_lc.nonneg t) 1
  obtain ⟨hM1_le, hM2_le, hM2_lt⟩ :=
    halfline_isotropic_bounds hgp_lc hgp_int (by simpa [gp] using hlt) (by linarith [h0])
  obtain ⟨hN1_le, hN2_le, hN2_lt⟩ :=
    halfline_isotropic_bounds hgm_lc hgm_int (by simpa [gm] using hlt) (by linarith [h0])
  have hlow : 2 * (moment gp 0 * moment gp 1 + moment gm 0 * moment gm 1) ≤
      moment gp 2 + moment gm 2 := by
    have h1 : 1 + z ^ 2 ≤ moment gp 2 + moment gm 2 := by linarith [hvar, hsum2]
    have h2 : (moment gp 0 + moment gm 0) ^ 2 + (moment gp 1 - moment gm 1) ^ 2 =
        (moment gp 0 - moment gp 1) ^ 2 + (moment gm 0 - moment gm 1) ^ 2 +
          2 * (moment gp 0 * moment gm 0 - moment gp 1 * moment gm 1) +
          2 * (moment gp 0 * moment gp 1 + moment gm 0 * moment gm 1) := by ring
    have hprod : moment gp 1 * moment gm 1 ≤ moment gp 0 * moment gm 0 :=
      mul_le_mul hM1_le hN1_le hN1_nn hM0_nn
    rw [h0, show moment gp 1 - moment gm 1 = -z by linarith [hdiff1], neg_sq] at h2
    nlinarith [sq_nonneg (moment gp 0 - moment gp 1), sq_nonneg (moment gm 0 - moment gm 1)]
  rw [mul_add, ← mul_assoc, ← mul_assoc] at hlow
  by_cases hM0 : 0 < moment gp 0
  · exact absurd (hlow.trans_lt (add_lt_add_of_lt_of_le (hM2_lt hM0) hN2_le)) (lt_irrefl _)
  · have hN0 : 0 < moment gm 0 := by linarith [hM0_nn, show moment gp 0 + moment gm 0 = 1 from h0]
    exact absurd (hlow.trans_lt (add_lt_add_of_le_of_lt hM2_le (hN2_lt hN0))) (lt_irrefl _)

private theorem exists_gt_zero_of_not_antitone {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hnant : ¬ AntitoneOn f (Ici 0)) : ∃ x > (0 : ℝ), f 0 < f x := by
  simp only [AntitoneOn, mem_Ici, not_forall, not_le] at hnant
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hlt⟩ := hnant
  refine ⟨x₂, lt_of_le_of_ne hx₂ fun h => by
    have : x₁ = 0 := le_antisymm (h ▸ hx12) hx₁
    rw [← h, this] at hlt; exact hlt.false,
    lt_of_not_ge fun hle => hlt.not_ge ((hf.convex_superlevel (f x₂)).ordConnected.out
      (show f x₂ ≤ f 0 from hle) (le_rfl : f x₂ ≤ f x₂) ⟨hx₁, hx12⟩)⟩

private theorem antitone_side_of_isLogconcave {g : ℝ → ℝ} (hg : IsLogconcave g) :
    AntitoneOn g (Ici 0) ∨ AntitoneOn (fun t => g (-t)) (Ici 0) := by
  by_contra! hnot
  obtain ⟨x, hx, hgx⟩ := exists_gt_zero_of_not_antitone hg hnot.1
  have hg_neg : IsLogconcave (fun t => g (-t)) :=
    hg.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
  obtain ⟨y, hy, hgy⟩ := exists_gt_zero_of_not_antitone hg_neg hnot.2
  have hmin : min (g (-y)) (g x) ≤ g 0 :=
    (hg.convex_superlevel (min (g (-y)) (g x))).ordConnected.out
      (show min (g (-y)) (g x) ≤ g (-y) from min_le_left _ _)
      (show min (g (-y)) (g x) ≤ g x from min_le_right _ _) ⟨neg_nonpos.2 hy.le, hx.le⟩
  exact (lt_min (by simpa using hgy) hgx).not_ge hmin

private theorem one_div_eight_le_of_antitone {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    (hg1 : ∫ x, g x = 1) (hmean : ∫ x, x * g x = 0) (hvar : ∫ x, x ^ 2 * g x ≤ 1)
    (hant : AntitoneOn g (Ici 0)) : (1 / 8 : ℝ) ≤ g 0 := by
  have hint2 : Integrable (fun x => x ^ 2 * g x) := hg.integrable_pow_mul hgi 2
  have hs0 := moment_antitone_sq_le 0 hant
    (by simpa using (hg.integrable_pow_mul hgi 1).integrableOn)
  have hs1 := moment_antitone_sq_le 1 hant hint2.integrableOn
  dsimp only at hs0 hs1
  norm_num at hs0 hs1
  have hm0_low : exp (-1) ≤ moment g 0 := by
    have hici := hg.exp_neg_one_le_setIntegral_Ici_mean hgi hg1
    rw [hmean, integral_Ici_eq_integral_Ioi] at hici
    simpa [moment] using hici
  have hm0_pos : 0 < moment g 0 := lt_of_lt_of_le (exp_pos _) hm0_low
  have hm2_up : moment g 2 ≤ 1 := by
    have hle : moment g 2 ≤ ∫ x, x ^ 2 * g x :=
      setIntegral_le_integral hint2 (.of_forall fun x => mul_nonneg (sq_nonneg x) (hg.nonneg x))
    exact hle.trans hvar
  have h3 : moment g 0 ^ 4 ≤ g 0 ^ 2 * (moment g 0 * (3 * moment g 2)) := by
    calc moment g 0 ^ 4 = (moment g 0 ^ 2) ^ 2 := by ring
      _ ≤ (g 0 * (2 * moment g 1)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hs0 2
      _ = g 0 ^ 2 * (2 * moment g 1) ^ 2 := by ring
      _ ≤ g 0 ^ 2 * (moment g 0 * (3 * moment g 2)) := mul_le_mul_of_nonneg_left hs1 (sq_nonneg _)
  have h4 : moment g 0 ^ 3 ≤ g 0 ^ 2 * (3 * moment g 2) := by nlinarith
  have hexp3 : exp (-3) ≤ g 0 ^ 2 * 3 := by
    have hpow : exp (-3) ≤ moment g 0 ^ 3 := by
      have := pow_le_pow_left₀ (exp_pos _).le hm0_low 3
      rwa [← exp_natCast_mul, show ((3 : ℕ) : ℝ) * (-1 : ℝ) = -3 by norm_num] at this
    have h3m : g 0 ^ 2 * (3 * moment g 2) ≤ g 0 ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  have hexp_bound : (1 / 8 : ℝ) ^ 2 * 3 < exp (-3) := by
    have h1' : exp 1 < 2.72 := lt_trans exp_one_lt_d9 (by norm_num)
    have h3e : exp 3 < 64 / 3 := by
      have he3 : exp 3 = exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
      have hpow : exp 1 ^ 3 < 2.72 ^ 3 := pow_lt_pow_left₀ h1' (exp_pos 1).le (by norm_num)
      rw [he3]
      linarith [show (2.72 : ℝ) ^ 3 < 64 / 3 by norm_num]
    rw [exp_neg]
    have hinv : 3 / 64 < (exp 3)⁻¹ := (lt_inv_comm₀ (by positivity) (exp_pos 3)).2 (by linarith)
    linarith
  have hsq : (1 / 8 : ℝ) ^ 2 ≤ g 0 ^ 2 := by linarith
  nlinarith [hg.nonneg 0]

/-- Every mean-zero 1D log-concave density `g` with `∫ x, x ^ 2 * g x ≤ 1` satisfies `1 / 8 ≤ g 0`
(strengthening [LovaszVempala2007], Lemma 5.5(b), p. 17). -/
theorem one_div_eight_le_of_isotropic {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    (hg1 : ∫ x, g x = 1) (hmean : ∫ x, x * g x = 0) (hvar : ∫ x, x ^ 2 * g x ≤ 1) :
    (1 / 8 : ℝ) ≤ g 0 := by
  rcases antitone_side_of_isLogconcave hg with hant | hant
  · exact one_div_eight_le_of_antitone hg hgi hg1 hmean hvar hant
  · let g' : ℝ → ℝ := fun t => g (-t)
    have hg'_lc : IsLogconcave g' :=
      hg.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
    have hg'_int : Integrable g' := hgi.comp_neg
    have hg'_1 : ∫ t, g' t = 1 := (integral_neg_eq_self g volume).trans hg1
    have hg'_mean : ∫ t, t * g' t = 0 := by
      have h0 : ∫ t, t * g (-t) = -∫ t, t * g t := by
        have := integral_neg_eq_self (fun t => t * g (-t)) volume
        simpa [neg_mul, integral_neg] using this.symm
      rw [show (fun t => t * g' t) = fun t => t * g (-t) from rfl, h0, hmean, neg_zero]
    have hg'_var : ∫ t, t ^ 2 * g' t ≤ 1 := by
      have heq : ∫ t, t ^ 2 * g (-t) = ∫ t, t ^ 2 * g t := by
        have h := integral_neg_eq_self (fun t : ℝ => t ^ 2 * g (-t)) volume
        simp only [neg_sq, neg_neg] at h
        exact h.symm
      exact heq ▸ hvar
    simpa [g'] using one_div_eight_le_of_antitone hg'_lc hg'_int hg'_1 hg'_mean hg'_var hant

end Isotropic1D

section Witnesses

private example (n : ℕ) :
    let g := (Ici (0 : ℝ)).indicator (fun t => exp (-t))
    IsLogconcave ((Ici (0 : ℝ)).indicator g) ∧ IsLogconcave ((Ioi (0 : ℝ)).indicator g) ∧
      g 0 * moment g 1 = moment g 0 ^ 2 ∧
      (n + 1 : ℝ) * moment g n * moment g (n + 2) = (n + 2 : ℝ) * moment g (n + 1) ^ 2 := by
  intro g
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => -t) :=
    (-LinearMap.id (R := ℝ) (M := ℝ)).concaveOn (convex_Ici 0)
  have hg_ci : IsLogconcave g := by simpa [g] using isLogconcave_indicator_exp hconc
  have hg_ii : IsLogconcave ((Ici (0 : ℝ)).indicator g) := by
    rwa [Set.indicator_indicator, Set.inter_self]
  have hg_oi : IsLogconcave ((Ioi (0 : ℝ)).indicator g) := hg_ci.indicator (convex_Ioi 0)
  have hm (k : ℕ) : moment g k = (k.factorial : ℝ) := by
    have h1 : moment g k = moment (fun t => (1 : ℝ) * exp (-1 * t)) k :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        simp [g, (mem_Ioi.1 ht).le]
    rw [h1, moment_const_mul_exp one_pos k, one_pow, one_mul, div_one]
  refine ⟨hg_ii, hg_oi, ?_, ?_⟩
  · simp only [g, indicator_of_mem (mem_Ici.2 le_rfl), neg_zero, exp_zero, hm 0, hm 1,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, one_pow]
  · rw [hm n, hm (n + 1), hm (n + 2), Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

private example :
    let a := √3
    let g := (Icc (-a) a).indicator (fun _ => (2 * a)⁻¹)
    IsLogconcave g ∧ Integrable g ∧ ∫ x, g x = 1 ∧ ∫ x, x * g x = 0 ∧
      ∫ x, x ^ 2 * g x = 1 ∧ (∀ x, g x ≤ 1) ∧ (1 / 8 : ℝ) ≤ g 0 := by
  intro a g
  have ha : 0 < a := sqrt_pos.2 (by norm_num)
  have ha2 : a ^ 2 = 3 := sq_sqrt (by norm_num)
  have hg_lc : IsLogconcave g := by
    have hc : ConcaveOn ℝ (Icc (-a) a) (fun _ => Real.log (2 * a)⁻¹) :=
      concaveOn_const _ (convex_Icc (-a) a)
    simpa only [g, exp_log (by positivity : 0 < (2 * a)⁻¹)] using isLogconcave_indicator_exp hc
  have hgi : Integrable g :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hg1 : ∫ x, g x = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
    field_simp
    ring
  have hmean : ∫ x, x * g x = 0 := by
    have heq : (fun x => x * g x) = (Icc (-a) a).indicator (fun x => x * (2 * a)⁻¹) := by
      ext x
      by_cases hx : x ∈ Icc (-a) a <;> simp [g, hx]
    rw [heq, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ x ∈ uIcc (-a) a,
        HasDerivAt (fun t => t ^ 2 / 2 * (2 * a)⁻¹) (x * (2 * a)⁻¹) x := fun x _ =>
      (((hasDerivAt_pow 2 x).div_const 2).mul_const _).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)]
    ring
  have hvar : ∫ x, x ^ 2 * g x = 1 := by
    have heq : (fun x => x ^ 2 * g x) = (Icc (-a) a).indicator (fun x => x ^ 2 * (2 * a)⁻¹) := by
      ext x
      by_cases hx : x ∈ Icc (-a) a <;> simp [g, hx]
    rw [heq, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ x ∈ uIcc (-a) a,
        HasDerivAt (fun t => t ^ 3 / 3 * (2 * a)⁻¹) (x ^ 2 * (2 * a)⁻¹) x := fun x _ =>
      (((hasDerivAt_pow 3 x).div_const 3).mul_const _).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_pow 2).mul continuous_const).intervalIntegrable _ _)]
    have h3 : a ^ 3 = 3 * a := by rw [pow_succ, ha2]
    rw [show (-a) ^ 3 = -(a ^ 3) by ring, h3]
    field_simp
    norm_num
  exact ⟨hg_lc, hgi, hg1, hmean, hvar,
    fun x => le_one_of_isotropic hg_lc hgi hg1 hmean hvar.ge x,
    one_div_eight_le_of_isotropic hg_lc hgi hg1 hmean hvar.le⟩

private example :
    let g := (Icc (1 : ℝ) (3 / 2)).indicator (fun _ => (2 : ℝ))
    IsLogconcave g ∧ Integrable g ∧ ∫ x, g x = 1 ∧ 1 ≤ ∫ x, x ^ 2 * g x ∧ 1 < g 1 := by
  intro g
  have hg_lc : IsLogconcave g := by
    have hc : ConcaveOn ℝ (Icc (1 : ℝ) (3 / 2)) (fun _ => Real.log 2) :=
      concaveOn_const _ (convex_Icc (1 : ℝ) (3 / 2))
    simpa only [g, exp_log (by norm_num : (0 : ℝ) < 2)] using isLogconcave_indicator_exp hc
  have hgi : Integrable g :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hg1 : ∫ x, g x = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hvar : 1 ≤ ∫ x, x ^ 2 * g x := by
    have heq : (fun x => x ^ 2 * g x) = (Icc (1 : ℝ) (3 / 2)).indicator (fun x => 2 * x ^ 2) := by
      ext x
      by_cases hx : x ∈ Icc (1 : ℝ) (3 / 2) <;> simp [g, hx, mul_comm]
    have h1 : (Icc (1 : ℝ) (3 / 2)).indicator (fun _ => (2 : ℝ)) ≤
        (Icc (1 : ℝ) (3 / 2)).indicator (fun x => 2 * x ^ 2) := fun x => by
      by_cases hx : x ∈ Icc (1 : ℝ) (3 / 2)
      · simp only [indicator_of_mem hx]
        nlinarith [hx.1]
      · simp [hx]
    rw [heq]
    have hmono := integral_mono hgi (((continuous_const.mul (continuous_pow 2)).continuousOn
      |>.integrableOn_Icc).integrable_indicator measurableSet_Icc) h1
    exact hg1.ge.trans hmono
  refine ⟨hg_lc, hgi, hg1, hvar, ?_⟩
  rw [show g 1 = 2 from indicator_of_mem (by norm_num : (1 : ℝ) ∈ Icc 1 (3 / 2)) _]
  norm_num

end Witnesses

end Cslib.ForMathlib.Convex
