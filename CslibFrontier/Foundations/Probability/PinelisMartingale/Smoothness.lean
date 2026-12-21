/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Martingale.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Foundations.Probability.PinelisTwoSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(2, D)`-smooth Banach spaces and one-step martingale inequalities

Defines `(2, D)`-uniform smoothness (`IsTwoSmooth`), proves Hilbert spaces are `(2, 1)`-smooth
and `L^q` spaces (`q ≥ 2`) are `(2, √(q - 1))`-smooth, constructs a direct unsmoothed
`D²`-Lipschitz Fréchet derivative of `x ↦ ‖x‖² / 2` (substituting for Pinelis's
finite-dimensional Gaussian mollification reduction), and proves Proposition 2.5 (`L²` martingale
bound) and the one-step conditional `cosh` inequalities from [Pinelis1994] (Sections 2–3).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped ENNReal Topology

namespace Cslib.ForMathlib.Probability

/-! ### `(2, D)`-smooth normed spaces -/

/-- A normed space `E` is `(2, D)`-smooth ([Pinelis1994], `(2.1)`, p. 1680) if `0 < D` and
`‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D ^ 2 * ‖y‖ ^ 2` for all `x, y : E`. -/
@[expose]
def IsTwoSmooth (E : Type*) [SeminormedAddCommGroup E] (D : ℝ) : Prop :=
  0 < D ∧ ∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D ^ 2 * ‖y‖ ^ 2

/-- Monotonicity of `(2, D)`-uniform smoothness in `D`: if `E` is `(2, D)`-smooth and `D ≤ D'`,
then `E` is `(2, D')`-smooth. -/
lemma IsTwoSmooth.mono {E : Type*} [SeminormedAddCommGroup E] {D D' : ℝ}
    (h : IsTwoSmooth E D) (hle : D ≤ D') : IsTwoSmooth E D' := by
  refine ⟨lt_of_lt_of_le h.1 hle, fun x y => (h.2 x y).trans ?_⟩
  have hD : D ^ 2 ≤ D' ^ 2 := by nlinarith [h.1]
  nlinarith [sq_nonneg ‖y‖]

private lemma IsTwoSmooth.one_le_of_norm_ne_zero {E : Type*} [SeminormedAddCommGroup E] {D : ℝ}
    (h : IsTwoSmooth E D) {y : E} (hy : ‖y‖ ≠ 0) : 1 ≤ D := by
  have h0 := h.2 0 y
  simp only [zero_add, zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add] at h0
  have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hy
  have hD2 : 1 ≤ D ^ 2 := by nlinarith
  nlinarith [h.1]

/-- Any nontrivial `(2, D)`-smooth normed space satisfies `1 ≤ D`
([Pinelis1994], p. 1680, setting `x = 0` in `(2.1)`). -/
lemma IsTwoSmooth.one_le {E : Type*} [NormedAddCommGroup E] [Nontrivial E] {D : ℝ}
    (h : IsTwoSmooth E D) : 1 ≤ D := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  exact h.one_le_of_norm_ne_zero (norm_ne_zero_iff.mpr hy)

/-- Every real inner-product space is `(2, 1)`-smooth by the parallelogram law. -/
theorem isTwoSmooth_of_innerProductSpace (E : Type*) [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsTwoSmooth E 1 := by
  refine ⟨zero_lt_one, fun x y => ?_⟩
  have h := parallelogram_law_with_norm ℝ x y
  nlinarith

/-- For `2 ≤ q` and any measure `μ`, the real `L^q(μ)` space is `(2, √(q - 1))`-smooth
([Pinelis1994], Proposition 2.1, pp. 1680–1681, and `(2.1)`, p. 1680). -/
theorem isTwoSmooth_lp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {q : ℝ} (hq : 2 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    IsTwoSmooth (Lp ℝ (ENNReal.ofReal q) μ) √(q - 1) := by
  have hq1 : 0 < q - 1 := by linarith
  refine ⟨Real.sqrt_pos.mpr hq1, fun f g => ?_⟩
  let f' : Ω → ℝ := f
  let g' : Ω → ℝ := g
  have hpin := eLpNorm_add_sq_add_sub_sq_le_pinelis (μ := μ) hq (Lp.memLp f) (Lp.memLp g)
  have hadd : (eLpNorm (f' + g') (ENNReal.ofReal q) μ).toReal = ‖f + g‖ := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_add f g).symm)
  have hsub : (eLpNorm (f' - g') (ENNReal.ofReal q) μ).toReal = ‖f - g‖ := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub f g).symm)
  rw [hadd, hsub, ← Lp.norm_def, ← Lp.norm_def] at hpin
  simpa only [Real.sq_sqrt hq1.le] using hpin

/-! ### Smoothness of `‖·‖² / 2` and Proposition 2.5 -/

private lemma convexOn_half_norm_sq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun z : E => ‖z‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • x) (b • y)
  have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hba : a = 1 - b := by linarith
    rw [hba] at ha ⊢
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
  have hnsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  simp only [smul_eq_mul]
  nlinarith

private lemma line_convexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : ConvexOn ℝ Set.univ (fun t : ℝ => ‖x + t • y‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  have hlin : x + (a * s + b * t) • y = a • (x + s • y) + b • (x + t • y) := by
    calc x + (a * s + b * t) • y = (a + b) • x + (a * s + b * t) • y := by rw [hab, one_smul]
      _ = a • (x + s • y) + b • (x + t • y) := by module
  simp only [smul_eq_mul]
  rw [hlin]
  exact (convexOn_half_norm_sq E).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma line_half_norm_sq_second_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) (x y : E) (t h : ℝ) :
    ‖x + (t + h) • y‖ ^ 2 / 2 + ‖x + (t - h) • y‖ ^ 2 / 2 - 2 * (‖x + t • y‖ ^ 2 / 2) ≤
      D ^ 2 * ‖y‖ ^ 2 * h ^ 2 := by
  have hp : (x + t • y) + h • y = x + (t + h) • y := by rw [add_smul, add_assoc]
  have hm : (x + t • y) - h • y = x + (t - h) • y := by rw [sub_smul, add_sub_assoc]
  have h2 := hD.2 (x + t • y) (h • y)
  rw [hp, hm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
  linarith

private lemma line_half_norm_sq_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖x + s • y‖ ^ 2 / 2)
      (deriv (fun s : ℝ => ‖x + s • y‖ ^ 2 / 2) t) t := by
  set f : ℝ → ℝ := fun s => ‖x + s • y‖ ^ 2 / 2
  have hconv := line_convexOn_half_norm_sq x y
  have ht : t ∈ interior (Set.univ : Set ℝ) := by simp
  have hR := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior ht
  have hL := hconv.hasDerivWithinAt_leftDeriv_of_mem_interior ht
  set dR := derivWithin f (Set.Ioi t) t
  set dL := derivWithin f (Set.Iio t) t
  have hLR : dL ≤ dR := hconv.leftDeriv_le_rightDeriv_of_mem_interior ht
  have hdiff_le : ∀ h > 0, dR - dL ≤ D ^ 2 * ‖y‖ ^ 2 * h := fun h hh => by
    have h1 := hconv.rightDeriv_le_slope (Set.mem_univ t) (Set.mem_univ (t + h)) (by linarith)
      (hconv.differentiableWithinAt_Ioi_of_mem_interior ht)
    have h2 := hconv.slope_le_leftDeriv (Set.mem_univ (t - h)) (Set.mem_univ t) (by linarith)
      (hconv.differentiableWithinAt_Iio_of_mem_interior ht)
    have hs1 : slope f t (t + h) = (f (t + h) - f t) / h := by
      rw [slope_def_field, show t + h - t = h by ring, div_eq_inv_mul]
    have hs2 : slope f (t - h) t = (f t - f (t - h)) / h := by
      rw [slope_def_field, show t - (t - h) = h by ring, div_eq_inv_mul]
    have hsec := line_half_norm_sq_second_diff hD x y t h
    have hsl : (f (t + h) - f t) / h - (f t - f (t - h)) / h =
        (f (t + h) + f (t - h) - 2 * f t) / h := by
      field_simp; ring
    have hsub := sub_le_sub h1 h2
    rw [show derivWithin f (Set.Ioi t) t = dR from rfl,
      show derivWithin f (Set.Iio t) t = dL from rfl, hs1, hs2, hsl] at hsub
    dsimp only [f] at hsub
    exact hsub.trans ((div_le_iff₀ hh).mpr (by linarith))
  have hd_eq : dL = dR := by
    refine le_antisymm hLR ?_
    by_contra hlt
    push Not at hlt
    set δ := dR - dL
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hpos : 0 < D ^ 2 * ‖y‖ ^ 2 + 1 := by positivity
    have hbad := hdiff_le (δ / (2 * (D ^ 2 * ‖y‖ ^ 2 + 1))) (by positivity)
    have hgt : D ^ 2 * ‖y‖ ^ 2 * (δ / (2 * (D ^ 2 * ‖y‖ ^ 2 + 1))) < δ := by
      have h1 : D ^ 2 * ‖y‖ ^ 2 / (2 * (D ^ 2 * ‖y‖ ^ 2 + 1)) < 1 := by
        rw [div_lt_one (by linarith)]
        nlinarith [sq_nonneg D, sq_nonneg ‖y‖]
      nlinarith [show D ^ 2 * ‖y‖ ^ 2 * (δ / (2 * (D ^ 2 * ‖y‖ ^ 2 + 1))) =
        (D ^ 2 * ‖y‖ ^ 2 / (2 * (D ^ 2 * ‖y‖ ^ 2 + 1))) * δ by ring]
    linarith
  have hhas : HasDerivAt f dR t := by
    have hu := (hL.congr_deriv hd_eq).Iic_of_Iio.union hR.Ici_of_Ioi
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  rwa [← hhas.deriv] at hhas

private lemma antitone_step_of_midpoint_concave {g : ℝ → ℝ}
    (hmid : ∀ m h : ℝ, g (m + h) + g (m - h) ≤ 2 * g m) (s h : ℝ) :
    ∀ k : ℕ, g (s + (↑k + 1) * h) - g (s + ↑k * h) ≤ g (s + h) - g s := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := hmid (s + (↑k + 1) * h) h
    have h1 : s + (↑k + 1) * h + h = s + (↑(k + 1) + 1) * h := by push_cast; ring
    have h2 : s + (↑k + 1) * h - h = s + ↑k * h := by ring
    rw [h1, h2] at hm
    have h3 : s + ↑(k + 1) * h = s + (↑k + 1) * h := by push_cast; ring
    rw [h3]
    linarith

private lemma line_half_norm_sq_deriv_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) (x y : E) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ deriv (fun u : ℝ => ‖x + u • y‖ ^ 2 / 2) t -
        deriv (fun u : ℝ => ‖x + u • y‖ ^ 2 / 2) s ∧
      deriv (fun u : ℝ => ‖x + u • y‖ ^ 2 / 2) t -
          deriv (fun u : ℝ => ‖x + u • y‖ ^ 2 / 2) s ≤ D ^ 2 * ‖y‖ ^ 2 * (t - s) := by
  set f : ℝ → ℝ := fun u => ‖x + u • y‖ ^ 2 / 2
  set f' : ℝ → ℝ := deriv f
  have hf_diff : ∀ u, HasDerivAt f (f' u) u := line_half_norm_sq_hasDerivAt hD x y
  have hmono : Monotone f' := by
    intro a b hab
    exact (line_convexOn_half_norm_sq x y).monotoneOn_deriv
      (fun u _ => (hf_diff u).differentiableAt) (Set.mem_univ a) (Set.mem_univ b) hab
  refine ⟨sub_nonneg.mpr (hmono hst), ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  set g : ℝ → ℝ := fun u => f u - D ^ 2 * ‖y‖ ^ 2 / 2 * u ^ 2
  have hg_diff : ∀ u, HasDerivAt g (f' u - D ^ 2 * ‖y‖ ^ 2 * u) u := fun u => by
    have hq : HasDerivAt (fun u : ℝ => D ^ 2 * ‖y‖ ^ 2 / 2 * u ^ 2) (D ^ 2 * ‖y‖ ^ 2 * u) u := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 u).const_mul (D ^ 2 * ‖y‖ ^ 2 / 2)).congr_deriv
        (by ring)
    exact (hf_diff u).sub hq
  have hmid : ∀ m h : ℝ, g (m + h) + g (m - h) ≤ 2 * g m := fun m h => by
    have hsec := line_half_norm_sq_second_diff hD x y m h
    dsimp only [g, f]
    linarith [show D ^ 2 * ‖y‖ ^ 2 / 2 * (m + h) ^ 2 + D ^ 2 * ‖y‖ ^ 2 / 2 * (m - h) ^ 2 -
      2 * (D ^ 2 * ‖y‖ ^ 2 / 2 * m ^ 2) = D ^ 2 * ‖y‖ ^ 2 * h ^ 2 by ring]
  let hn : ℕ → ℝ := fun n => (t - s) / (n + 1 : ℝ)
  have h_sl : ∀ n : ℕ, slope g t (t - hn n) ≤ slope g s (s + hn n) := fun n => by
    have hh : 0 < hn n := by positivity
    have hstep := antitone_step_of_midpoint_concave hmid s (hn n) n
    have hts : (↑n + 1) * hn n = t - s := by
      dsimp [hn]
      exact mul_div_cancel₀ _ (by positivity)
    have hts1 : s + (↑n + 1) * hn n = t := by linarith
    have hts2 : s + ↑n * hn n = t - hn n := by linarith
    rw [hts1, hts2] at hstep
    rw [slope_def_field, show t - hn n - t = -hn n by ring, div_neg, ← neg_div, neg_sub,
      slope_def_field, add_sub_cancel_left]
    exact div_le_div_of_nonneg_right hstep hh.le
  have hhn_zero : Tendsto hn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_lim : ∀ (a c : ℝ), c ≠ 0 → Tendsto (fun n => slope g a (a + c * hn n)) atTop
      (𝓝 (f' a - D ^ 2 * ‖y‖ ^ 2 * a)) := fun a c hc => by
    have h0 : Tendsto (fun n => a + c * hn n) atTop (𝓝[≠] a) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hhn_zero),
          Filter.Eventually.of_forall fun n => by
            have : 0 < hn n := by positivity
            simp [hc, this.ne']⟩
    exact (hasDerivAt_iff_tendsto_slope.mp (hg_diff a)).comp h0
  have hle_lim := le_of_tendsto_of_tendsto
    (by simpa [sub_eq_add_neg] using h_lim t (-1) (by norm_num))
    (by simpa using h_lim s 1 one_ne_zero) (Filter.Eventually.of_forall h_sl)
  linarith

private noncomputable def pinelisGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : StrongDual ℝ E :=
  ‖x‖ • (exists_dual_vector'' ℝ x).choose

private lemma pinelisGrad_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖pinelisGrad x‖ ≤ ‖x‖ ∧ pinelisGrad x x = ‖x‖ ^ 2 := by
  let ℓ := (exists_dual_vector'' ℝ x).choose
  have h := (exists_dual_vector'' ℝ x).choose_spec
  refine ⟨?_, ?_⟩
  · simpa only [pinelisGrad, norm_smul, Real.norm_of_nonneg (norm_nonneg x)] using
      mul_le_of_le_one_right (norm_nonneg x) h.1
  · change ‖x‖ * ℓ x = ‖x‖ ^ 2
    rw [h.2]
    change ‖x‖ * (RCLike.ofReal ‖x‖) = ‖x‖ ^ 2
    simp only [RCLike.ofReal_real_eq_id, id_eq, sq]

private lemma half_norm_sq_sub_pinelisGrad_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x h : E) :
    0 ≤ ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - pinelisGrad x h := by
  have hdual := (exists_dual_vector'' ℝ x).choose_spec
  set ℓ := (exists_dual_vector'' ℝ x).choose
  have h1 : ℓ (x + h) ≤ ‖x + h‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ ℓ.le_opNorm (x + h)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hdual.1))
  have h2 : pinelisGrad x h ≤ ‖x‖ * (‖x + h‖ - ‖x‖) := by
    have hlin : pinelisGrad x h = ‖x‖ * (ℓ (x + h) - ‖x‖) := by
      change ‖x‖ * ℓ h = ‖x‖ * (ℓ (x + h) - ‖x‖)
      rw [map_add, hdual.2]
      change ‖x‖ * ℓ h = ‖x‖ * (RCLike.ofReal ‖x‖ + ℓ h - ‖x‖)
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      ring
    rw [hlin]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right h1 _) (norm_nonneg x)
  nlinarith [sq_nonneg (‖x + h‖ - ‖x‖)]

private lemma line_deriv_zero_eq_pinelisGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) (x y : E) :
    deriv (fun s : ℝ => ‖x + s • y‖ ^ 2 / 2) 0 = pinelisGrad x y := by
  set f : ℝ → ℝ := fun s => ‖x + s • y‖ ^ 2 / 2
  have hf0 := line_half_norm_sq_hasDerivAt hD x y 0
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), pinelisGrad x y ≤ slope f 0 t := by
    refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have hnn := half_norm_sq_sub_pinelisGrad_nonneg x (t • y)
    have ht0 : 0 < t := ht
    have hlin : pinelisGrad x (t • y) = t * pinelisGrad x y := by simp [map_smul, smul_eq_mul]
    rw [hlin] at hnn
    have hle : pinelisGrad x y ≤ (‖x + t • y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2) / t :=
      (le_div_iff₀ ht0).mpr (by linarith)
    simpa only [f, slope_def_field, sub_zero, zero_smul, add_zero] using hle
  have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), slope f 0 t ≤ pinelisGrad x y := by
    refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have hnn := half_norm_sq_sub_pinelisGrad_nonneg x (t • y)
    have ht0 : t < 0 := ht
    have hlin : pinelisGrad x (t • y) = t * pinelisGrad x y := by simp [map_smul, smul_eq_mul]
    rw [hlin] at hnn
    have hle : (‖x + t • y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2) / t ≤ pinelisGrad x y :=
      (div_le_iff_of_neg ht0).mpr (by linarith)
    simpa only [f, slope_def_field, sub_zero, zero_smul, add_zero] using hle
  have hlim_pos := (hasDerivAt_iff_tendsto_slope.mp hf0).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hx => ne_of_gt hx))
  have hlim_neg := (hasDerivAt_iff_tendsto_slope.mp hf0).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hx => ne_of_lt hx))
  exact le_antisymm (le_of_tendsto hlim_neg hneg) (ge_of_tendsto hlim_pos hpos)

private lemma half_norm_sq_taylor_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) (x h : E) :
    0 ≤ ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - pinelisGrad x h ∧
      ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - pinelisGrad x h ≤ D ^ 2 / 2 * ‖h‖ ^ 2 := by
  refine ⟨half_norm_sq_sub_pinelisGrad_nonneg x h, ?_⟩
  set f : ℝ → ℝ := fun s => ‖x + s • h‖ ^ 2 / 2
  set f' : ℝ → ℝ := deriv f
  set B : ℝ → ℝ := fun s => f 0 + f' 0 * s + D ^ 2 * ‖h‖ ^ 2 / 2 * s ^ 2
  have hg_diff : ∀ s, HasDerivAt (fun s => f s - B s)
      (f' s - (f' 0 + D ^ 2 * ‖h‖ ^ 2 * s)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => f 0 + f' 0 * s) (f' 0) s := by
      simpa only [zero_add, mul_one, id_eq] using
        (hasDerivAt_const s (f 0)).fun_add ((hasDerivAt_id s).const_mul (f' 0))
    have h2 : HasDerivAt (fun s : ℝ => D ^ 2 * ‖h‖ ^ 2 / 2 * s ^ 2)
        (D ^ 2 * ‖h‖ ^ 2 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul (D ^ 2 * ‖h‖ ^ 2 / 2)).congr_deriv (by ring)
    exact (line_half_norm_sq_hasDerivAt hD x h s).fun_sub (h1.fun_add h2)
  have hmvt := exists_hasDerivAt_eq_slope (fun s => f s - B s)
    (fun s => f' s - (f' 0 + D ^ 2 * ‖h‖ ^ 2 * s)) zero_lt_one
    (fun s _ => (hg_diff s).continuousAt.continuousWithinAt)
    (fun s _ => hg_diff s)
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hgc : f' c - (f' 0 + D ^ 2 * ‖h‖ ^ 2 * c) ≤ 0 := by
    have hbd := (line_half_norm_sq_deriv_bounds hD x h hc.1.le).2
    linarith
  have hg0 : f 0 - B 0 = 0 := by simp [B]
  have hlin : f 1 - B 1 ≤ 0 := by
    rw [sub_zero, div_one, hg0, sub_zero] at hslope
    exact hslope.symm.trans_le hgc
  have hf'0 : f' 0 = pinelisGrad x h := line_deriv_zero_eq_pinelisGrad hD x h
  have hf1 : f 1 = ‖x + h‖ ^ 2 / 2 := by simp [f]
  have hf0 : f 0 = ‖x‖ ^ 2 / 2 := by simp [f]
  dsimp only [B] at hlin
  rw [hf1, hf0, hf'0] at hlin
  linarith

private lemma pinelisGrad_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) (x y : E) :
    ‖pinelisGrad y - pinelisGrad x‖ ≤ D ^ 2 * ‖y - x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  by_cases hz : z = 0
  · simp [hz]
  by_cases hyx : y = x
  · simp [hyx]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have h_quad : ∀ t : ℝ, t * (pinelisGrad x z - pinelisGrad y z) ≤
      D ^ 2 / 2 * t ^ 2 * ‖z‖ ^ 2 + D ^ 2 / 2 * ‖y - x‖ ^ 2 := fun t => by
    have h1 := (half_norm_sq_taylor_bounds hD y (t • z)).2
    have h2 := (half_norm_sq_taylor_bounds hD x (y - x + t • z)).1
    have h3 := (half_norm_sq_taylor_bounds hD x (y - x)).2
    have hxy : x + (y - x + t • z) = y + t • z := by abel
    have hxy' : x + (y - x) = y := add_sub_cancel x y
    rw [hxy, map_add, map_smul, smul_eq_mul] at h2
    rw [hxy'] at h3
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    linarith
  have hbound : |pinelisGrad y z - pinelisGrad x z| ≤ D ^ 2 * ‖y - x‖ * ‖z‖ := by
    have hp := h_quad (‖y - x‖ / ‖z‖)
    have hn := h_quad (-(‖y - x‖ / ‖z‖))
    have hsq : (‖y - x‖ / ‖z‖) ^ 2 * ‖z‖ ^ 2 = ‖y - x‖ ^ 2 := by field_simp
    have hsq' : (-(‖y - x‖ / ‖z‖)) ^ 2 * ‖z‖ ^ 2 = ‖y - x‖ ^ 2 := by
      rw [neg_sq]; exact hsq
    rw [show D ^ 2 / 2 * (‖y - x‖ / ‖z‖) ^ 2 * ‖z‖ ^ 2 =
      D ^ 2 / 2 * ((‖y - x‖ / ‖z‖) ^ 2 * ‖z‖ ^ 2) by ring, hsq] at hp
    rw [show D ^ 2 / 2 * (-(‖y - x‖ / ‖z‖)) ^ 2 * ‖z‖ ^ 2 =
      D ^ 2 / 2 * ((-(‖y - x‖ / ‖z‖)) ^ 2 * ‖z‖ ^ 2) by ring, hsq'] at hn
    rw [abs_le]
    constructor
    · have h1 : (‖y - x‖ / ‖z‖) * (pinelisGrad x z - pinelisGrad y z) ≤ D ^ 2 * ‖y - x‖ ^ 2 := by
        linarith
      have h2 : (pinelisGrad x z - pinelisGrad y z) * ‖y - x‖ ≤ D ^ 2 * ‖y - x‖ ^ 2 * ‖z‖ := by
        calc (pinelisGrad x z - pinelisGrad y z) * ‖y - x‖
            = ((‖y - x‖ / ‖z‖) * (pinelisGrad x z - pinelisGrad y z)) * ‖z‖ := by field_simp
          _ ≤ (D ^ 2 * ‖y - x‖ ^ 2) * ‖z‖ := mul_le_mul_of_nonneg_right h1 hz_pos.le
      nlinarith
    · have h1 : -(‖y - x‖ / ‖z‖) * (pinelisGrad x z - pinelisGrad y z) ≤ D ^ 2 * ‖y - x‖ ^ 2 := by
        linarith
      have hsub : pinelisGrad y z - pinelisGrad x z = -(pinelisGrad x z - pinelisGrad y z) := by
        ring
      have h2 : (pinelisGrad y z - pinelisGrad x z) * ‖y - x‖ ≤ D ^ 2 * ‖y - x‖ ^ 2 * ‖z‖ := by
        rw [hsub]
        calc (-(pinelisGrad x z - pinelisGrad y z)) * ‖y - x‖
            = (-(‖y - x‖ / ‖z‖) * (pinelisGrad x z - pinelisGrad y z)) * ‖z‖ := by field_simp
          _ ≤ (D ^ 2 * ‖y - x‖ ^ 2) * ‖z‖ := mul_le_mul_of_nonneg_right h1 hz_pos.le
      nlinarith
  exact hbound

private lemma continuous_pinelisGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) : Continuous (pinelisGrad : E → StrongDual ℝ E) :=
  (LipschitzWith.of_dist_le_mul (K := NNReal.mk (D ^ 2) (sq_nonneg D)) fun x y => by
    simpa [dist_eq_norm, norm_sub_rev, NNReal.coe_mk] using pinelisGrad_lip hD x y).continuous

private lemma hasFDerivAt_half_sq_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) (x : E) :
    HasFDerivAt (fun z : E => ‖z‖ ^ 2 / 2) (pinelisGrad x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < 2 * c / (D ^ 2 + 1) by positivity)]
    with h hh
  rw [mem_ball_zero_iff] at hh
  have ht := half_norm_sq_taylor_bounds hD x h
  have hnorm : ‖‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - pinelisGrad x h‖ ≤ D ^ 2 / 2 * ‖h‖ * ‖h‖ := by
    rw [Real.norm_of_nonneg ht.1]; linarith [ht.2]
  have hcoef : D ^ 2 / 2 * ‖h‖ ≤ c := by
    have hhle : D ^ 2 / 2 * ‖h‖ ≤ (D ^ 2 + 1) / 2 * (2 * c / (D ^ 2 + 1)) :=
      mul_le_mul (div_le_div_of_nonneg_right (by linarith) zero_le_two) hh.le
        (norm_nonneg h) (by positivity)
    exact hhle.trans_eq (by field_simp)
  exact hnorm.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg h))

/-- Direct unsmoothed convex-analytic substitute for Pinelis's finite-dimensional Gaussian
mollification reduction ([Pinelis1994], Section 2, Lemma 2.2 and Remark 2.4, pp. 1682–1683;
`arXiv:1208.2200v2`, pp. 5, 7): in any `(2, D)`-smooth real normed space, `z ↦ ‖z‖ ^ 2 / 2` is
Fréchet differentiable everywhere with a `D ^ 2`-Lipschitz derivative `L` satisfying
`‖L x‖ ≤ ‖x‖`, `L x x = ‖x‖ ^ 2`, and
`0 ≤ ‖x + y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - L x y ≤ D ^ 2 / 2 * ‖y‖ ^ 2`. -/
theorem IsTwoSmooth.exists_hasFDerivAt_half_sq_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : ℝ} (hD : IsTwoSmooth E D) :
    ∃ L : E → StrongDual ℝ E,
      (∀ x, HasFDerivAt (fun z : E => ‖z‖ ^ 2 / 2) (L x) x) ∧
      (∀ x, ‖L x‖ ≤ ‖x‖ ∧ L x x = ‖x‖ ^ 2) ∧
      (∀ x y, ‖L y - L x‖ ≤ D ^ 2 * ‖y - x‖) ∧
      (∀ x y, 0 ≤ ‖x + y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - L x y ∧
        ‖x + y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - L x y ≤ D ^ 2 / 2 * ‖y‖ ^ 2) :=
  ⟨pinelisGrad, hasFDerivAt_half_sq_norm hD, pinelisGrad_spec, pinelisGrad_lip hD,
    half_norm_sq_taylor_bounds hD⟩

namespace PinelisInternal

/-- Conditional expectation of a martingale difference step vanishes a.e. -/
lemma condExp_martingale_diff_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P) (j : ℕ) :
    P[fun ω => M (j + 1) ω - M j ω | ℱ j] =ᵐ[P] 0 := by
  have hsub := condExp_sub (hM.integrable (j + 1)) (hM.integrable j) (ℱ j)
  have hmj := condExp_of_stronglyMeasurable (ℱ.le j) (hM.stronglyAdapted j) (hM.integrable j)
  filter_upwards [hsub, hM.condExp_ae_eq (Nat.le_succ j)] with ω h1 h2
  change P[fun ω => M (j + 1) ω - M j ω | ℱ j] ω = 0
  change P[fun ω => M (j + 1) ω - M j ω | ℱ j] ω = P[M (j + 1) | ℱ j] ω - P[M j | ℱ j] ω at h1
  rw [h1, h2, hmj, sub_self]

end PinelisInternal

open PinelisInternal

private lemma condExp_dual_apply_eq_zero {Ω E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℓ : Ω → StrongDual ℝ E} {d : Ω → E}
    (hℓ : StronglyMeasurable[m] ℓ) (hld : Integrable (fun ω => ℓ ω (d ω)) μ)
    (hd : Integrable d μ) (hcond : μ[d | m] =ᵐ[μ] 0) :
    μ[fun ω => ℓ ω (d ω) | m] =ᵐ[μ] 0 := by
  have hp := condExp_bilin_of_stronglyMeasurable_left (m := m) (mΩ := mΩ)
    (ContinuousLinearMap.id ℝ (StrongDual ℝ E)) hℓ hld hd
  refine hp.trans ?_
  filter_upwards [hcond] with ω hω
  simp [hω]

private lemma integral_norm_sq_step {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (L : E → StrongDual ℝ E)
    (hLnorm : ∀ x, ‖L x‖ ≤ ‖x‖) (hLcont : Continuous L)
    (hLtaylor : ∀ x y, ‖x + y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - L x y ≤ D ^ 2 / 2 * ‖y‖ ^ 2)
    (k : ℕ) (hk_int : Integrable (fun ω => ‖M k ω‖ ^ 2) P)
    (hkp1_int : Integrable (fun ω => ‖M (k + 1) ω‖ ^ 2) P) :
    ∫ ω, ‖M (k + 1) ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖M k ω‖ ^ 2 ∂P + D ^ 2 * ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ 2 ∂P := by
  have hd_sq_int : Integrable (fun ω => ‖M (k + 1) ω - M k ω‖ ^ 2) P := by
    refine ((hk_int.add hkp1_int).const_mul 2).mono'
      (((hM.stronglyAdapted (k + 1)).mono (ℱ.le _) |>.sub
        ((hM.stronglyAdapted k).mono (ℱ.le _))).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have hn : ‖M (k + 1) ω - M k ω‖ ≤ ‖M (k + 1) ω‖ + ‖M k ω‖ := norm_sub_le _ _
    have hsq : (‖M (k + 1) ω‖ + ‖M k ω‖) ^ 2 ≤ 2 * (‖M k ω‖ ^ 2 + ‖M (k + 1) ω‖ ^ 2) := by
      nlinarith [sq_nonneg (‖M (k + 1) ω‖ - ‖M k ω‖)]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hsq
  have hLd_int : Integrable (fun ω => L (M k ω) (M (k + 1) ω - M k ω)) P := by
    have h1_sm : StronglyMeasurable fun ω => L (M k ω) :=
      hLcont.comp_stronglyMeasurable ((hM.stronglyAdapted k).mono (ℱ.le _))
    have h2_sm : StronglyMeasurable fun ω => M (k + 1) ω - M k ω :=
      ((hM.stronglyAdapted (k + 1)).mono (ℱ.le _)).sub
        ((hM.stronglyAdapted k).mono (ℱ.le _))
    have hbilin : Continuous (Function.uncurry
        (fun (ℓ : StrongDual ℝ E) (v : E) => ℓ v)) :=
      (ContinuousLinearMap.id ℝ (StrongDual ℝ E)).continuous₂
    refine (hk_int.add hd_sq_int).mono'
      (hbilin.comp_stronglyMeasurable (h1_sm.prodMk h2_sm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have hop := (L (M k ω)).le_opNorm (M (k + 1) ω - M k ω)
    have h1 : ‖L (M k ω) (M (k + 1) ω - M k ω)‖ ≤ ‖M k ω‖ * ‖M (k + 1) ω - M k ω‖ :=
      hop.trans (mul_le_mul_of_nonneg_right (hLnorm (M k ω)) (norm_nonneg _))
    exact h1.trans (by
      change _ ≤ ‖M k ω‖ ^ 2 + ‖M (k + 1) ω - M k ω‖ ^ 2
      nlinarith [sq_nonneg (‖M k ω‖ - ‖M (k + 1) ω - M k ω‖)])
  let d : Ω → E := fun ω => M (k + 1) ω - M k ω
  have hd_cond : P[d | ℱ k] =ᵐ[P] 0 := condExp_martingale_diff_eq_zero hM k
  have hLint0 : ∫ ω, L (M k ω) (d ω) ∂P = 0 := by
    have h1_smk : StronglyMeasurable[ℱ k] (fun ω => L (M k ω)) :=
      hLcont.comp_stronglyMeasurable (hM.stronglyAdapted k)
    have hLcond := condExp_dual_apply_eq_zero (m := ℱ k) (mΩ := mΩ) (μ := P)
      h1_smk hLd_int ((hM.integrable (k + 1)).sub (hM.integrable k)) hd_cond
    rw [← integral_condExp (ℱ.le k)]
    exact (integral_congr_ae hLcond).trans (by simp only [Pi.zero_apply, integral_zero])
  have hpt : ∀ ω, ‖M (k + 1) ω‖ ^ 2 ≤
      ‖M k ω‖ ^ 2 + 2 * L (M k ω) (d ω) + D ^ 2 * ‖d ω‖ ^ 2 := fun ω => by
    have ht := hLtaylor (M k ω) (d ω)
    dsimp only [d] at ht ⊢
    rw [add_sub_cancel] at ht
    linarith
  have hint12 : Integrable (fun ω => ‖M k ω‖ ^ 2 + 2 * L (M k ω) (d ω)) P :=
    hk_int.add (hLd_int.const_mul 2)
  have him := integral_mono hkp1_int (hint12.add (hd_sq_int.const_mul (D ^ 2))) hpt
  change ∫ ω, ‖M (k + 1) ω‖ ^ 2 ∂P ≤
    ∫ ω, ‖M k ω‖ ^ 2 + 2 * L (M k ω) (d ω) + D ^ 2 * ‖d ω‖ ^ 2 ∂P at him
  rwa [integral_add hint12 (hd_sq_int.const_mul (D ^ 2)),
    integral_add hk_int (hLd_int.const_mul 2), integral_const_mul, hLint0, mul_zero, add_zero,
    integral_const_mul] at him

/-- **Pinelis (1994), Proposition 2.5** (p. 1683): in any `(2, D)`-smooth Banach space `E`, a
square-integrable martingale `M` satisfies
`𝔼‖M n‖² ≤ 𝔼‖M 0‖² + D² ∑_{k < n} 𝔼‖M (k + 1) - M k‖²`. -/
theorem IsTwoSmooth.integral_norm_sq_le {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (n : ℕ)
    (hL2 : ∀ k ≤ n, Integrable (fun ω => ‖M k ω‖ ^ 2) P) :
    ∫ ω, ‖M n ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖M 0 ω‖ ^ 2 ∂P + D ^ 2 * ∑ k ∈ Finset.range n, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ 2 ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun k hk => hL2 k (Nat.le_succ_of_le hk))
    have h2 := integral_norm_sq_step hM pinelisGrad (fun x => (pinelisGrad_spec x).1)
      (continuous_pinelisGrad hD) (fun x y => (half_norm_sq_taylor_bounds hD x y).2) n
      (hL2 n (Nat.le_succ n)) (hL2 (n + 1) le_rfl)
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-! ### Hyperbolic cosine smoothness and one-step conditional bounds -/

namespace PinelisInternal

/-- Elementary bound `cosh (a + b) ≤ cosh a * exp b` for `0 ≤ b` (and any `a : ℝ`). -/
lemma cosh_add_le_cosh_mul_exp {a b : ℝ} (hb : 0 ≤ b) :
    cosh (a + b) ≤ cosh a * exp b := by
  have hs_b : 0 ≤ sinh b := Real.sinh_nonneg_iff.mpr hb
  rw [Real.cosh_add]
  calc cosh a * cosh b + sinh a * sinh b
      ≤ cosh a * cosh b + cosh a * sinh b := by gcongr; exact (Real.sinh_lt_cosh a).le
    _ = cosh a * (cosh b + sinh b) := by ring
    _ = cosh a * exp b := by rw [Real.cosh_add_sinh]

end PinelisInternal

open PinelisInternal

private noncomputable def pinelisCoshGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (x : E) : StrongDual ℝ E :=
  (lam * sinh (lam * ‖x‖) / ‖x‖) • pinelisGrad x

private lemma continuous_pinelisCoshGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) (lam : ℝ) :
    Continuous (pinelisCoshGrad lam : E → StrongDual ℝ E) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont : ContinuousAt (fun y : E => |lam| * |sinh (lam * ‖y‖)|) 0 :=
      (continuous_const.mul ((Real.continuous_sinh.comp
        (continuous_const.mul continuous_norm)).abs)).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [dist_eq_norm, show pinelisCoshGrad lam (0 : E) = 0 by simp [pinelisCoshGrad], sub_zero]
    have hbound : ‖pinelisCoshGrad lam y‖ ≤ |lam| * |sinh (lam * ‖y‖)| := by
      by_cases hy0 : ‖y‖ = 0
      · have hgn : pinelisGrad y = 0 :=
          norm_eq_zero.mp (le_antisymm ((pinelisGrad_spec y).1.trans_eq hy0) (norm_nonneg _))
        simp [pinelisCoshGrad, hgn, hy0]
      · calc ‖pinelisCoshGrad lam y‖
            = |lam * sinh (lam * ‖y‖) / ‖y‖| * ‖pinelisGrad y‖ := by
                simp only [pinelisCoshGrad, norm_smul, Real.norm_eq_abs]
          _ ≤ |lam * sinh (lam * ‖y‖) / ‖y‖| * ‖y‖ :=
              mul_le_mul_of_nonneg_left (pinelisGrad_spec y).1 (abs_nonneg _)
          _ = |lam| * |sinh (lam * ‖y‖)| := by
              rw [abs_div, abs_mul, abs_of_nonneg (norm_nonneg y), div_mul_cancel₀ _ hy0]
    have hby := hball hy
    rw [norm_zero, mul_zero, Real.sinh_zero, abs_zero, mul_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity)] at hby
    exact hbound.trans_lt hby
  · have hs : ContinuousAt (fun y : E => lam * sinh (lam * ‖y‖) / ‖y‖) x :=
      ((continuous_const.mul (Real.continuous_sinh.comp
        (continuous_const.mul continuous_norm))).continuousAt).div
        continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)
    exact hs.smul (continuous_pinelisGrad hD).continuousAt

private lemma line_half_sq_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) (a b : E) (s : ℝ) :
    HasDerivAt (fun w : ℝ => ‖a + w • b‖ ^ 2 / 2) (pinelisGrad (a + s • b) b) s := by
  have hcomp := (hasFDerivAt_half_sq_norm hD (a + s • b)).comp_hasDerivAt s
    ((((hasDerivAt_id s).smul_const b).const_add a).congr_deriv (one_smul ℝ b))
  simpa only [Function.comp_def, id_eq] using hcomp

private lemma cosh_line_hasDeriv_zero_case {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) {lam : ℝ} (hlam : 0 < lam) {x y : E} (hy : y ≠ 0)
    {t₀ : ℝ} (ht₀ : x + t₀ • y = 0) :
    ∃ ψ' : ℝ → ℝ, Continuous ψ' ∧ ψ' 0 = pinelisCoshGrad lam x y ∧
      (∀ t, HasDerivAt (fun s => cosh (lam * ‖x + s • y‖)) (ψ' t) t) ∧
      (∀ t : ℝ, ∀ M, D ^ 2 * lam ^ 2 * ‖y‖ ^ 2 * cosh (lam * ‖x + t • y‖) < M →
        ∀ᶠ z in 𝓝[>] t, slope ψ' t z < M) := by
  have hnorm_eq : ∀ s, ‖x + s • y‖ = |s - t₀| * ‖y‖ := fun s => by
    rw [show x + s • y = (s - t₀) • y by rw [eq_neg_of_add_eq_zero_left ht₀]; module,
      norm_smul, Real.norm_eq_abs]
  have hcosh_eq : ∀ s, cosh (lam * ‖x + s • y‖) = cosh (lam * (s - t₀) * ‖y‖) := fun s => by
    rw [hnorm_eq, ← Real.cosh_abs (lam * (s - t₀) * ‖y‖), abs_mul, abs_mul,
      abs_of_pos hlam, abs_of_nonneg (norm_nonneg y), mul_assoc]
  let ψ' : ℝ → ℝ := fun s => lam * ‖y‖ * sinh (lam * (s - t₀) * ‖y‖)
  have hlin : ∀ t, HasDerivAt (fun s => lam * (s - t₀) * ‖y‖) (lam * ‖y‖) t := fun t =>
    (((hasDerivAt_id t).sub_const t₀).const_mul lam |>.mul_const ‖y‖).congr_deriv (by ring)
  refine ⟨ψ', by continuity, ?_, fun t => ?_, fun t M hM => ?_⟩
  · by_cases h0 : t₀ = 0
    · subst h0; simp [ψ', show x = 0 by simpa using ht₀, pinelisCoshGrad, pinelisGrad]
    · have hg : pinelisGrad x y = -t₀ * ‖y‖ ^ 2 := by
        rw [← line_deriv_zero_eq_pinelisGrad hD x y,
          show (fun s : ℝ => ‖x + s • y‖ ^ 2 / 2) = fun s => (s - t₀) ^ 2 * ‖y‖ ^ 2 / 2 from
            funext fun s => by rw [hnorm_eq, mul_pow, sq_abs]]
        exact ((((hasDerivAt_id 0).sub_const t₀).pow 2).mul_const (‖y‖ ^ 2) |>.div_const
          2).congr_deriv (by simp; ring) |>.deriv
      change lam * ‖y‖ * sinh (lam * (0 - t₀) * ‖y‖) =
        (lam * sinh (lam * ‖x‖) / ‖x‖) * pinelisGrad x y
      rw [hg, show ‖x‖ = |t₀| * ‖y‖ by simpa using hnorm_eq 0,
        show lam * (0 - t₀) * ‖y‖ = -(lam * t₀ * ‖y‖) by ring, Real.sinh_neg]
      rcases lt_or_gt_of_ne h0 with ht | ht
      · rw [abs_of_neg ht]; field_simp [norm_ne_zero_iff.mpr hy]; rw [Real.sinh_neg]
      · rw [abs_of_pos ht]; field_simp [norm_ne_zero_iff.mpr hy]
  · simp_rw [hcosh_eq]
    exact ((Real.hasDerivAt_cosh _).comp t (hlin t)).congr_deriv (by dsimp [ψ']; ring)
  · have hdψ' : HasDerivAt ψ' (lam ^ 2 * ‖y‖ ^ 2 * cosh (lam * ‖x + t • y‖)) t := by
      rw [hcosh_eq]
      exact (((Real.hasDerivAt_sinh _).comp t (hlin t)).const_mul (lam * ‖y‖)).congr_deriv (by ring)
    exact ((hasDerivAt_iff_tendsto_slope.mp hdψ').mono_left
      (nhdsWithin_mono t fun _ hz => ne_of_gt hz)).eventually_lt_const
      ((show lam ^ 2 * ‖y‖ ^ 2 * cosh (lam * ‖x + t • y‖) ≤
          D ^ 2 * lam ^ 2 * ‖y‖ ^ 2 * cosh (lam * ‖x + t • y‖) by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ D ^ 2 - 1 by
          nlinarith [hD.one_le_of_norm_ne_zero (norm_ne_zero_iff.mpr hy)])
          (show 0 ≤ lam ^ 2 * ‖y‖ ^ 2 * cosh (lam * ‖x + t • y‖) by positivity)]).trans_lt hM)

private lemma cosh_line_pos_lim_le {D lam u f' ny : ℝ} (h1D : 1 ≤ D) (hlam : 0 < lam)
    (hu : 0 < u) (hf2 : f' ^ 2 ≤ u ^ 2 * ny ^ 2) :
    (lam * (lam * u * cosh (lam * u) - sinh (lam * u)) / u ^ 2 * (f' / u)) * f' +
        (lam * sinh (lam * u) / u) * (D ^ 2 * ny ^ 2) ≤
      D ^ 2 * lam ^ 2 * ny ^ 2 * cosh (lam * u) := by
  have hs_le : sinh (lam * u) ≤ lam * u * cosh (lam * u) := Real.sinh_le_mul_cosh (by positivity)
  have h1 : lam * (lam * u * cosh (lam * u) - sinh (lam * u)) / u ^ 2 * (f' / u) * f' ≤
      lam ^ 2 * ny ^ 2 * cosh (lam * u) - lam * sinh (lam * u) / u * ny ^ 2 :=
    ((mul_le_mul_of_nonneg_left (a := lam * (lam * u * cosh (lam * u) - sinh (lam * u)) / u ^ 3)
      hf2 (by have := sub_nonneg.mpr hs_le; positivity)).trans_eq' (by ring)).trans_eq
      (by field_simp [hu.ne'])
  have h2 : (lam * sinh (lam * u) / u) * ny ^ 2 ≤ lam ^ 2 * ny ^ 2 * cosh (lam * u) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_right hs_le (mul_nonneg hlam.le (sq_nonneg ny))]
  linarith [h1, mul_le_mul_of_nonneg_left h2 (show 0 ≤ D ^ 2 - 1 by nlinarith),
    show (lam * sinh (lam * u) / u) * (D ^ 2 * ny ^ 2) - lam * sinh (lam * u) / u * ny ^ 2 =
      (D ^ 2 - 1) * (lam * sinh (lam * u) / u * ny ^ 2) by ring]

private lemma cosh_line_hasDeriv_pos_case {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) {lam : ℝ} (hlam : 0 < lam) {x y : E} (hy : y ≠ 0)
    (hpos : ∀ t : ℝ, x + t • y ≠ 0) :
    ∃ ψ' : ℝ → ℝ, Continuous ψ' ∧ ψ' 0 = pinelisCoshGrad lam x y ∧
      (∀ t, HasDerivAt (fun s => cosh (lam * ‖x + s • y‖)) (ψ' t) t) ∧
      (∀ t : ℝ, ∀ M, D ^ 2 * lam ^ 2 * ‖y‖ ^ 2 * cosh (lam * ‖x + t • y‖) < M →
        ∀ᶠ z in 𝓝[>] t, slope ψ' t z < M) := by
  let u : ℝ → ℝ := fun s => ‖x + s • y‖
  let f' : ℝ → ℝ := fun s => pinelisGrad (x + s • y) y
  let A : ℝ → ℝ := fun s => lam * sinh (lam * u s) / u s
  let ψ' : ℝ → ℝ := fun s => A s * f' s
  have hu_pos : ∀ s, 0 < u s := fun s => norm_pos_iff.mpr (hpos s)
  have hf'_cont : Continuous f' := ((continuous_pinelisGrad hD).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hf'_lip : ∀ t z : ℝ, t < z → slope f' t z ≤ D ^ 2 * ‖y‖ ^ 2 := fun t z hz => by
    have hbd := (line_half_norm_sq_deriv_bounds hD x y hz.le).2
    rw [(line_half_sq_hasDerivAt hD x y z).deriv, (line_half_sq_hasDerivAt hD x y t).deriv] at hbd
    rw [slope_def_field]; exact (div_le_iff₀ (sub_pos.mpr hz)).mpr hbd
  have hf'2 : ∀ t, f' t ^ 2 ≤ u t ^ 2 * ‖y‖ ^ 2 := fun t => by
    have h1 : |f' t| ≤ u t * ‖y‖ := (pinelisGrad (x + t • y)).le_opNorm y |>.trans
      (mul_le_mul_of_nonneg_right (pinelisGrad_spec (x + t • y)).1 (norm_nonneg y))
    nlinarith [sq_abs (f' t), abs_nonneg (f' t), norm_nonneg (x + t • y), norm_nonneg y]
  have hu_diff : ∀ s, HasDerivAt u (f' s / u s) s := fun s => by
    have h2f : HasDerivAt (fun t => ‖x + t • y‖ ^ 2) (2 * f' s) s := by
      simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        (line_half_sq_hasDerivAt hD x y s).const_mul 2
    have hsq : HasDerivAt (Real.sqrt ∘ fun t => ‖x + t • y‖ ^ 2) (f' s / u s) s :=
      ((Real.hasDerivAt_sqrt (pow_pos (hu_pos s) 2).ne').comp s h2f).congr_deriv (by
        rw [Real.sqrt_sq (norm_nonneg _)]; change 1 / (2 * u s) * (2 * f' s) = _; field_simp)
    simpa only [Function.comp_def, u, Real.sqrt_sq (norm_nonneg _)] using hsq
  have hA_cont : Continuous A := (continuous_const.mul (Real.continuous_sinh.comp
    (by continuity))).div (by continuity) fun s => (hu_pos s).ne'
  refine ⟨ψ', hA_cont.mul hf'_cont, by simp [ψ', A, f', u, pinelisCoshGrad], fun t => ?_,
      fun t M hM => ?_⟩
  · simpa [Function.comp_def, u] using ((Real.hasDerivAt_cosh (lam * u t)).comp t
      ((hu_diff t).const_mul lam)).congr_deriv (by dsimp only [ψ', A]; field_simp [(hu_pos t).ne'])
  · have hnum :=
      ((Real.hasDerivAt_sinh (lam * u t)).comp t ((hu_diff t).const_mul lam)).const_mul lam
    change HasDerivAt (fun s => lam * sinh (lam * u s)) _ t at hnum
    have hA_diff : HasDerivAt A
        (lam * (lam * u t * cosh (lam * u t) - sinh (lam * u t)) / u t ^ 2 * (f' t / u t)) t :=
      (hnum.div (hu_diff t) (hu_pos t).ne').congr_deriv (by field_simp [(hu_pos t).ne'])
    filter_upwards [((((hasDerivAt_iff_tendsto_slope.mp hA_diff).mono_left
          (nhdsWithin_mono t fun _ (hz : _ ∈ Set.Ioi t) => ne_of_gt hz)).mul
          ((hf'_cont.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds)).add
          (tendsto_const_nhds (x := A t * (D ^ 2 * ‖y‖ ^ 2)))).eventually_lt_const
        ((cosh_line_pos_lim_le (hD.one_le_of_norm_ne_zero (norm_ne_zero_iff.mpr hy))
          hlam (hu_pos t) (hf'2 t)).trans_lt hM), self_mem_nhdsWithin] with z hz_up hzt
    rw [show slope ψ' t z = slope A t z * f' z + A t * slope f' t z by
      simp only [ψ', slope_def_field]; field_simp [(sub_pos.mpr hzt).ne']; ring]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf'_lip t z hzt)
      (div_nonneg (mul_nonneg hlam.le (Real.sinh_nonneg_iff.mpr (mul_nonneg hlam.le
        (hu_pos t).le))) (hu_pos t).le))).trans_lt hz_up

private lemma cosh_line_step_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) {lam : ℝ} (hlam : 0 < lam) {x y : E} (hy : y ≠ 0) :
    ∃ ψ' : ℝ → ℝ, Continuous ψ' ∧ ψ' 0 = pinelisCoshGrad lam x y ∧
      (∀ t, HasDerivAt (fun s => cosh (lam * ‖x + s • y‖)) (ψ' t) t) ∧
      (∀ t : ℝ, ∀ M, D ^ 2 * lam ^ 2 * ‖y‖ ^ 2 * cosh (lam * ‖x + t • y‖) < M →
        ∀ᶠ z in 𝓝[>] t, slope ψ' t z < M) := by
  by_cases hzero : ∃ t₀ : ℝ, x + t₀ • y = 0
  · exact cosh_line_hasDeriv_zero_case hD hlam hy hzero.choose_spec
  · push Not at hzero
    exact cosh_line_hasDeriv_pos_case hD hlam hy hzero

private lemma cosh_norm_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) {lam : ℝ} (hlam : 0 ≤ lam) (x y : E) :
    cosh (lam * ‖x + y‖) ≤ cosh (lam * ‖x‖) + pinelisCoshGrad lam x y +
      D ^ 2 * (exp (lam * ‖y‖) - 1 - lam * ‖y‖) * cosh (lam * ‖x‖) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [pinelisCoshGrad]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨ψ', hψ'_cont, hψ'0, hψ_diff, hψ'_slope⟩ := cosh_line_step_hasDerivAt hD hlam_pos hy
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let B : ℝ → ℝ := fun t =>
    ψ' 0 + D ^ 2 * lam * ‖y‖ * cosh (lam * ‖x‖) * (exp (lam * t * ‖y‖) - 1)
  let B' : ℝ → ℝ := fun t => D ^ 2 * lam ^ 2 * ‖y‖ ^ 2 * cosh (lam * ‖x‖) * exp (lam * t * ‖y‖)
  have hB_diff : ∀ t, HasDerivAt B (B' t) t := fun t => by
    have hl : HasDerivAt (fun s => lam * s * ‖y‖) (lam * ‖y‖) t :=
      ((hasDerivAt_id t).const_mul lam |>.mul_const ‖y‖).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_exp _).comp t hl).sub_const 1).const_mul
      (D ^ 2 * lam * ‖y‖ * cosh (lam * ‖x‖))).const_add (ψ' 0) |>.congr_deriv (by dsimp [B']; ring)
  have hψ'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ' t ≤ B t := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary hψ'_cont.continuousOn
      (by simp [B]) (continuous_iff_continuousAt.mpr fun t => (hB_diff t).continuousAt).continuousOn
      (fun t _ => (hB_diff t).hasDerivWithinAt) fun t ht M hBM => ?_
    have ht0 : 0 ≤ t := ht.1
    have hnorm_t : ‖x + t • y‖ ≤ ‖x‖ + t * ‖y‖ :=
      (norm_add_le x (t • y)).trans (by rw [norm_smul, Real.norm_of_nonneg ht0])
    have hcosh_t : cosh (lam * ‖x + t • y‖) ≤ cosh (lam * ‖x‖) * exp (lam * t * ‖y‖) := by
      calc cosh (lam * ‖x + t • y‖)
          ≤ cosh (lam * ‖x‖ + lam * t * ‖y‖) := by
            rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            linarith [mul_le_mul_of_nonneg_left hnorm_t hlam_pos.le]
        _ ≤ cosh (lam * ‖x‖) * exp (lam * t * ‖y‖) := cosh_add_le_cosh_mul_exp (by positivity)
    have hB_eq : B' t = D ^ 2 * lam ^ 2 * ‖y‖ ^ 2 * (cosh (lam * ‖x‖) * exp (lam * t * ‖y‖)) := by
      dsimp [B']; ring
    exact (hψ'_slope t M ((mul_le_mul_of_nonneg_left hcosh_t (by positivity)).trans_lt
      (hB_eq ▸ hBM))).frequently
  let F : ℝ → ℝ := fun t => cosh (lam * ‖x + t • y‖) -
    (ψ' 0 * t + D ^ 2 * cosh (lam * ‖x‖) * (exp (lam * t * ‖y‖) - 1 - lam * t * ‖y‖))
  have hF_diff : ∀ t, HasDerivAt F (ψ' t - B t) t := fun t => by
    have hl : HasDerivAt (fun s => lam * s * ‖y‖) (lam * ‖y‖) t :=
      ((hasDerivAt_id t).const_mul lam |>.mul_const ‖y‖).congr_deriv (by ring)
    have h2 := (((Real.hasDerivAt_exp _).comp t hl).sub_const 1).sub hl
    exact ((hψ_diff t).sub (((hasDerivAt_id t).const_mul (ψ' 0)).add
      (h2.const_mul (D ^ 2 * cosh (lam * ‖x‖))))).congr_deriv (by dsimp [B]; ring)
  have hF_anti : AntitoneOn F (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun t => (hF_diff t).continuousAt).continuousOn
    (fun t _ => (hF_diff t).hasDerivWithinAt)
    fun t ht => sub_nonpos.mpr (hψ'_le t (interior_subset ht))
  have h01 := hF_anti (by simp) (by simp) zero_le_one
  simp only [F, zero_smul, add_zero, one_smul, mul_one, mul_zero, zero_mul, exp_zero,
    sub_self, sub_zero, hψ'0] at h01
  linarith

private lemma hoeffding_W_le {ψ ψ' : ℝ → ℝ} {D lam ny c K : ℝ}
    (hD : 0 < D) (hlam : 0 < lam)
    (hψ_pos : ∀ s, 0 < ψ s) (hψ_diff : ∀ s, HasDerivAt ψ (ψ' s) s) (hψ'_cont : Continuous ψ')
    (hψ'_slope : ∀ t : ℝ, ∀ M, D ^ 2 * lam ^ 2 * ny ^ 2 * ψ t < M →
      ∀ᶠ z in 𝓝[>] t, slope ψ' t z < M) (hny0 : 0 ≤ ny) (hny : ny ≤ c) (hK : K = lam * D * c) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ' t * cosh (K * t) - K * ψ t * sinh (K * t) ≤ ψ' 0 := by
  let W : ℝ → ℝ := fun s => ψ' s * cosh (K * s) - K * ψ s * sinh (K * s)
  have hW_cont : Continuous W := (hψ'_cont.mul (by continuity)).sub ((continuous_const.mul
    (continuous_iff_continuousAt.mpr fun s => (hψ_diff s).continuousAt)).mul (by continuity))
  refine image_le_of_liminf_slope_right_le_deriv_boundary hW_cont.continuousOn
    (by simp [W]) continuousOn_const (fun t _ => hasDerivWithinAt_const t _ (ψ' 0))
    fun t _ M hM => ?_
  let M₁ := K ^ 2 * ψ t + M / (2 * cosh (K * t))
  have hsq : D ^ 2 * lam ^ 2 * ny ^ 2 ≤ K ^ 2 :=
    (pow_le_pow_left₀ (by positivity) (by rw [hK]; nlinarith [mul_pos hlam hD] :
      D * lam * ny ≤ K) 2).trans_eq' (by ring)
  have hIoi : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ (hz : _ ∈ Set.Ioi t) => ne_of_gt hz
  let hs_lim (g : ℝ → ℝ) (g' : ℝ) (hg : HasDerivAt g g' t) :
      Tendsto (slope g t) (𝓝[>] t) (𝓝 g') := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left hIoi
  have hlim_rhs : Tendsto (fun z => M₁ * cosh (K * z) +
        ψ' t * slope (fun s => cosh (K * s)) t z - K * slope ψ t z * sinh (K * z) -
        K * ψ t * slope (fun s => sinh (K * s)) t z) (𝓝[>] t) (𝓝 (M / 2)) := by
    rw [← show M₁ * cosh (K * t) + ψ' t * (K * sinh (K * t)) - K * ψ' t * sinh (K * t) -
        K * ψ t * (K * cosh (K * t)) = M / 2 by
      dsimp [M₁]; field_simp [(Real.cosh_pos (K * t)).ne']; ring]
    exact (((tendsto_const_nhds.mul ((by continuity : Continuous fun s =>
        cosh (K * s)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).add
      (tendsto_const_nhds.mul (hs_lim _ _ (((Real.hasDerivAt_cosh (K * t)).comp t
        ((hasDerivAt_id t).const_mul K)).congr_deriv (by ring))))).sub
      ((tendsto_const_nhds.mul (hs_lim _ _ (hψ_diff t))).mul ((by continuity : Continuous fun s =>
        sinh (K * s)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).sub
      (tendsto_const_nhds.mul (hs_lim _ _ (((Real.hasDerivAt_sinh (K * t)).comp t
        ((hasDerivAt_id t).const_mul K)).congr_deriv (by ring))))
  refine ((hψ'_slope t M₁ (by linarith [div_pos hM (show 0 < 2 * cosh (K * t) by positivity),
      mul_le_mul_of_nonneg_right hsq (hψ_pos t).le])).and
    ((hlim_rhs.eventually_lt_const (half_lt_self hM)).and self_mem_nhdsWithin)).frequently.mono
    fun z ⟨hz1, hz2, hzt⟩ => ?_
  rw [show slope W t z = slope ψ' t z * cosh (K * z) + ψ' t * slope (fun s => cosh (K * s)) t z -
      K * slope ψ t z * sinh (K * z) - K * ψ t * slope (fun s => sinh (K * s)) t z by
    dsimp only [W]; simp only [slope_def_field]; field_simp [(sub_pos.mpr hzt).ne']; ring]
  nlinarith [mul_le_mul_of_nonneg_right hz1.le (Real.cosh_pos (K * z)).le]

private lemma cosh_norm_add_le_hoeffding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) {lam c : ℝ} (hlam : 0 ≤ lam) {x y : E} (hyc : ‖y‖ ≤ c) :
    cosh (lam * ‖x + y‖) ≤ cosh (lam * D * c) * cosh (lam * ‖x‖) +
      (sinh (lam * D * c) / (lam * D * c)) * pinelisCoshGrad lam x y := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [pinelisCoshGrad]
  by_cases hy : y = 0
  · simp [hy, pinelisCoshGrad]
    nlinarith [Real.one_le_cosh (lam * D * c), Real.cosh_pos (lam * ‖x‖)]
  have hK_pos : 0 < lam * D * c :=
    mul_pos (mul_pos hlam_pos hD.1) ((norm_pos_iff.mpr hy).trans_le hyc)
  obtain ⟨ψ', hψ'_cont, hψ'0, hψ_diff, hψ'_slope⟩ := cosh_line_step_hasDerivAt hD hlam_pos hy
  set K := lam * D * c
  let ψ : ℝ → ℝ := fun s => cosh (lam * ‖x + s • y‖)
  let Q : ℝ → ℝ := fun s => (ψ s - (ψ' 0 / K) * sinh (K * s)) / cosh (K * s)
  have hQ_diff : ∀ t, HasDerivAt Q
      ((ψ' t * cosh (K * t) - K * ψ t * sinh (K * t) - ψ' 0) / cosh (K * t) ^ 2) t := fun t => by
    have hs : HasDerivAt (fun s => ψ s - (ψ' 0 / K) * sinh (K * s))
        (ψ' t - ψ' 0 * cosh (K * t)) t :=
      ((hψ_diff t).sub (((Real.hasDerivAt_sinh (K * t)).comp t
        ((hasDerivAt_id t).const_mul K)).const_mul (ψ' 0 / K))).congr_deriv
        (by field_simp [hK_pos.ne'])
    have hc : HasDerivAt (fun s => cosh (K * s)) (K * sinh (K * t)) t :=
      ((Real.hasDerivAt_cosh (K * t)).comp t ((hasDerivAt_id t).const_mul K)).congr_deriv (by ring)
    refine (hs.div hc (Real.cosh_pos _).ne').congr_deriv ?_
    field_simp [(Real.cosh_pos _).ne', hK_pos.ne']
    linear_combination -ψ' 0 * Real.cosh_sq_sub_sinh_sq (K * t)
  have hQ_anti : AntitoneOn Q (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t => (hQ_diff t).continuousAt).continuousOn
      (fun t _ => (hQ_diff t).hasDerivWithinAt) fun t ht => div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hoeffding_W_le hD.1 hlam_pos (fun _ => Real.cosh_pos _) hψ_diff
          hψ'_cont hψ'_slope (norm_nonneg y) hyc rfl t (interior_subset ht))) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (hQ_anti (by simp) (by simp) zero_le_one)
    (Real.cosh_pos K).le
  simp only [Q, ψ, zero_smul, add_zero, one_smul, mul_zero, sinh_zero, mul_one, sub_zero,
    cosh_zero, div_one] at hmul
  rw [mul_div_cancel₀ _ (Real.cosh_pos K).ne', hψ'0] at hmul
  nlinarith [show (pinelisCoshGrad lam x y / K) * sinh K = (sinh K / K) * pinelisCoshGrad lam x y by
    ring]

private lemma integrable_cosh_add_pieces {Ω E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : IsTwoSmooth E D) {lam : ℝ} (hlam : 0 ≤ lam)
    {x d : Ω → E} (hm : m ≤ mΩ) (hx : StronglyMeasurable[m] x) (hd_int : Integrable d P)
    (hint : Integrable (fun ω => cosh (lam * ‖x ω‖) * exp (lam * ‖d ω‖)) P) :
    Integrable (fun ω => cosh (lam * ‖x ω‖)) P ∧
      Integrable (fun ω => cosh (lam * ‖x ω + d ω‖)) P ∧
      Integrable (fun ω => pinelisCoshGrad lam (x ω) (d ω)) P ∧
      Integrable (fun ω =>
        D ^ 2 * (exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) * cosh (lam * ‖x ω‖)) P := by
  have hx_cosh_sm : StronglyMeasurable[m] (fun ω => cosh (lam * ‖x ω‖)) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable hx
  have hint_cosh : Integrable (fun ω => cosh (lam * ‖x ω‖)) P :=
    hint.mono' (hx_cosh_sm.mono hm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
      nlinarith [Real.one_le_exp (mul_nonneg hlam (norm_nonneg (d ω))),
        Real.cosh_pos (lam * ‖x ω‖)])
  have hint_xd : Integrable (fun ω => cosh (lam * ‖x ω + d ω‖)) P := by
    refine hint.mono' (Real.continuous_cosh.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul
          ((hx.mono hm).aestronglyMeasurable.add hd_int.aestronglyMeasurable).norm))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    calc cosh (lam * ‖x ω + d ω‖)
        ≤ cosh (lam * ‖x ω‖ + lam * ‖d ω‖) := by
          rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          linarith [mul_le_mul_of_nonneg_left (norm_add_le (x ω) (d ω)) hlam]
      _ ≤ cosh (lam * ‖x ω‖) * exp (lam * ‖d ω‖) :=
          cosh_add_le_cosh_mul_exp (by positivity)
  have hint_grad : Integrable (fun ω => pinelisCoshGrad lam (x ω) (d ω)) P := by
    have hbilin : Continuous (Function.uncurry (fun (ℓ : StrongDual ℝ E) (v : E) => ℓ v)) :=
      (ContinuousLinearMap.id ℝ (StrongDual ℝ E)).continuous₂
    refine hint.mono' (hbilin.comp_aestronglyMeasurable
      ((((continuous_pinelisCoshGrad hD lam).comp_stronglyMeasurable hx).mono
        hm).aestronglyMeasurable.prodMk hd_int.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ω => ?_)
    have hn : ‖pinelisCoshGrad lam (x ω)‖ ≤ lam * sinh (lam * ‖x ω‖) := by
      by_cases hx0 : ‖x ω‖ = 0
      · have hgn : pinelisGrad (x ω) = 0 :=
          norm_eq_zero.mp (le_antisymm ((pinelisGrad_spec (x ω)).1.trans_eq hx0) (norm_nonneg _))
        simp [pinelisCoshGrad, hgn, hx0]
      · have hsn : 0 ≤ sinh (lam * ‖x ω‖) := Real.sinh_nonneg_iff.mpr (by positivity)
        calc ‖pinelisCoshGrad lam (x ω)‖
            ≤ |lam * sinh (lam * ‖x ω‖) / ‖x ω‖| * ‖x ω‖ := by
                simp only [pinelisCoshGrad, norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (pinelisGrad_spec (x ω)).1 (abs_nonneg _)
          _ = lam * sinh (lam * ‖x ω‖) := by
              rw [abs_of_nonneg (div_nonneg (mul_nonneg hlam hsn) (norm_nonneg _)),
                div_mul_cancel₀ _ hx0]
    have h1 := ((pinelisCoshGrad lam (x ω)).le_opNorm (d ω)).trans
      (mul_le_mul_of_nonneg_right
        (hn.trans (mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh _).le hlam)) (norm_nonneg _))
    nlinarith [Real.add_one_le_exp (lam * ‖d ω‖), Real.cosh_pos (lam * ‖x ω‖)]
  have hint_prod : Integrable (fun ω =>
      D ^ 2 * (exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) * cosh (lam * ‖x ω‖)) P := by
    have hphi_sm : AEStronglyMeasurable (fun ω => exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) P :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub
        continuous_const).sub (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
        hd_int.aestronglyMeasurable
    refine (hint.const_mul (D ^ 2)).mono' ((hphi_sm.const_mul (D ^ 2)).mul
      (hx_cosh_sm.mono hm).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ := by
      linarith [Real.add_one_le_exp (lam * ‖d ω‖)]
    have hle : exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ ≤ exp (lam * ‖d ω‖) := by
      linarith [mul_nonneg hlam (norm_nonneg (d ω))]
    have h1 := mul_le_mul_of_nonneg_left hle (sq_nonneg D)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [Real.cosh_pos (lam * ‖x ω‖)]
  exact ⟨hint_cosh, hint_xd, hint_grad, hint_prod⟩

/-- One-step conditional `cosh` inequality in any `(2, D)`-smooth Banach space
([Pinelis1994], Theorem 3.2 proof step, pp. 1684–1685; `arXiv:1208.2200v2`, p. 9, from which
Theorem 3.1 follows): for a martingale difference step `d` (`𝔼[d | m] = 0`) and `m`-measurable `x`,
`𝔼[cosh (λ ‖x + d‖) | m] ≤ (1 + D² 𝔼[exp (λ ‖d‖) - 1 - λ ‖d‖ | m]) * cosh (λ ‖x‖)`. -/
theorem IsTwoSmooth.condExp_cosh_norm_add_le {Ω E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} (hD : IsTwoSmooth E D) {lam : ℝ} (hlam : 0 ≤ lam)
    {x d : Ω → E} (hx : StronglyMeasurable[m] x) (hd_int : Integrable d P)
    (hd_cond : P[d | m] =ᵐ[P] 0)
    (hint : Integrable (fun ω => cosh (lam * ‖x ω‖) * exp (lam * ‖d ω‖)) P) :
    P[fun ω => cosh (lam * ‖x ω + d ω‖) | m] ≤ᵐ[P] fun ω =>
      (1 + D ^ 2 * P[fun ω' => exp (lam * ‖d ω'‖) - 1 - lam * ‖d ω'‖ | m] ω) *
        cosh (lam * ‖x ω‖) := by
  by_cases hm_le : m ≤ mΩ
  swap
  · simp only [condExp_of_not_le hm_le, Pi.zero_apply, mul_zero, add_zero, one_mul]
    exact Filter.Eventually.of_forall fun ω => (Real.cosh_pos _).le
  have hx_cosh_sm : StronglyMeasurable[m] (fun ω => cosh (lam * ‖x ω‖)) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable hx
  obtain ⟨hint_cosh, hint_xd, hint_grad, hint_prod⟩ :=
    integrable_cosh_add_pieces hD hlam hm_le hx hd_int hint
  have hmono := condExp_mono (m := m) hint_xd ((hint_cosh.add hint_grad).add hint_prod)
    (Filter.Eventually.of_forall fun ω => cosh_norm_add_le hD hlam (x ω) (d ω))
  have hadd1 := condExp_add (hint_cosh.add hint_grad) hint_prod m
  have hadd2 := condExp_add hint_cosh hint_grad m
  have hcx := condExp_of_stronglyMeasurable hm_le hx_cosh_sm hint_cosh
  have hgrad0 := condExp_dual_apply_eq_zero (m := m) (mΩ := mΩ) (μ := P)
    ((continuous_pinelisCoshGrad hD lam).comp_stronglyMeasurable hx) hint_grad hd_int hd_cond
  have hint_phi' : Integrable (fun ω => D ^ 2 * (exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖)) P := by
    refine hint_prod.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub
        continuous_const).sub (continuous_const.mul continuous_norm)).const_mul
        (D ^ 2)).comp_aestronglyMeasurable hd_int.aestronglyMeasurable
    · have hnn : 0 ≤ exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ := by
        linarith [Real.add_one_le_exp (lam * ‖d ω‖)]
      rw [Real.norm_of_nonneg (by positivity)]
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_cosh (lam * ‖x ω‖))
        (mul_nonneg (sq_nonneg D) hnn)
  have hmul_out := condExp_mul_of_stronglyMeasurable_right (m := m) (mΩ := mΩ) (μ := P)
    hx_cosh_sm hint_prod hint_phi'
  have hsmul := condExp_smul (m₀ := mΩ) (μ := P) (D ^ 2)
    (fun ω => exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) m
  filter_upwards [hmono, hadd1, hadd2, hgrad0, hmul_out, hsmul] with ω h1 h2 h3 h4 h5 h6
  change P[fun ω => cosh (lam * ‖x ω + d ω‖) | m] ω ≤
    P[(fun ω => cosh (lam * ‖x ω‖)) + (fun ω => pinelisCoshGrad lam (x ω) (d ω)) +
      (fun ω => D ^ 2 * (exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) * cosh (lam * ‖x ω‖)) | m] ω at h1
  have h5' : P[fun ω => D ^ 2 * (exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) * cosh (lam * ‖x ω‖) | m] ω =
      P[fun ω => D ^ 2 * (exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) | m] ω * cosh (lam * ‖x ω‖) := h5
  have h6' : P[fun ω => D ^ 2 * (exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) | m] ω =
      D ^ 2 * P[fun ω => exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ | m] ω := h6
  rw [h2, Pi.add_apply, h3, Pi.add_apply, hcx, h4, Pi.zero_apply, add_zero, h5', h6'] at h1
  linarith

/-- One-step conditional `cosh` Hoeffding inequality in any `(2, D)`-smooth Banach space
(used here to prove Theorem 3.5, [Pinelis1994], p. 1687; `arXiv:1208.2200v2`, p. 12, where Pinelis
cites Theorem 3 of Pinelis (1992) together with `(3.3)`, proved directly here via a Wronskian
differential inequality): if `‖d‖ ≤ c` a.s., `𝔼[d | m] = 0`, and `cosh (λ ‖x‖)` is integrable,
then `𝔼[cosh (λ ‖x + d‖) | m] ≤ cosh (λ D c) * cosh (λ ‖x‖)`. -/
theorem IsTwoSmooth.condExp_cosh_norm_add_le_cosh {Ω E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} (hD : IsTwoSmooth E D) {lam c : ℝ} (hlam : 0 ≤ lam)
    {x d : Ω → E} (hx : StronglyMeasurable[m] x) (hd_int : Integrable d P)
    (hd_cond : P[d | m] =ᵐ[P] 0) (hdc : ∀ᵐ ω ∂P, ‖d ω‖ ≤ c)
    (hint : Integrable (fun ω => cosh (lam * ‖x ω‖)) P) :
    P[fun ω => cosh (lam * ‖x ω + d ω‖) | m] ≤ᵐ[P] fun ω =>
      cosh (lam * D * c) * cosh (lam * ‖x ω‖) := by
  by_cases hm_le : m ≤ mΩ; swap
  · simp only [condExp_of_not_le hm_le]
    exact Filter.Eventually.of_forall fun ω => mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le
  have hx_cosh_sm : StronglyMeasurable[m] (fun ω => cosh (lam * ‖x ω‖)) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable hx
  have hint_exp : Integrable (fun ω => cosh (lam * ‖x ω‖) * exp (lam * ‖d ω‖)) P :=
    (hint.const_mul (exp (lam * c))).mono' ((hx_cosh_sm.mono hm_le).aestronglyMeasurable.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
        hd_int.aestronglyMeasurable)) (hdc.mono fun ω hω => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le)]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam))
        (Real.cosh_pos _).le).trans_eq (mul_comm _ _))
  obtain ⟨_, hint_xd, hint_grad, _⟩ := integrable_cosh_add_pieces hD hlam hm_le hx hd_int hint_exp
  set C := sinh (lam * D * c) / (lam * D * c)
  filter_upwards [condExp_mono (m := m) hint_xd
      ((hint.const_mul (cosh (lam * D * c))).add (hint_grad.const_mul C))
      (hdc.mono fun ω hω => cosh_norm_add_le_hoeffding hD hlam hω),
    condExp_add (hint.const_mul (cosh (lam * D * c))) (hint_grad.const_mul C) m,
    condExp_smul (m₀ := mΩ) (μ := P) (cosh (lam * D * c)) (fun ω => cosh (lam * ‖x ω‖)) m,
    condExp_smul (m₀ := mΩ) (μ := P) C (fun ω => pinelisCoshGrad lam (x ω) (d ω)) m,
    condExp_dual_apply_eq_zero (m := m) (mΩ := mΩ) (μ := P)
      ((continuous_pinelisCoshGrad hD lam).comp_stronglyMeasurable hx) hint_grad hd_int hd_cond]
    with ω h1 h2 h3 h4 h5
  rw [h2, Pi.add_apply] at h1
  change _ ≤ P[(cosh (lam * D * c)) • (fun ω => cosh (lam * ‖x ω‖)) | m] ω +
    P[C • (fun ω => pinelisCoshGrad lam (x ω) (d ω)) | m] ω at h1
  simpa [h3, h4, h5, condExp_of_stronglyMeasurable hm_le hx_cosh_sm hint] using h1

end Cslib.ForMathlib.Probability
