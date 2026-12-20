/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Probability.IID.Fintype
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Probability.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# Inner-product Chernoff tails for independent Gaussian coordinates

This module proves sub-Gaussian moment-generating-function and two-sided Chernoff tail bounds for
weighted sums (inner products) `∑ i, w i * e i` of independent centered Gaussian coordinates,
building on the general `Measure.pi` sub-Gaussian sum bounds in
`CslibFrontier.Probability.SubGaussian` and the `PMF.piFintype` product-measure bridge in
`CslibFrontier.Probability.IID.Fintype`:

1. **Weighted sub-Gaussian sums under `PMF.piFintype`**
   (`Cslib.ForMathlib.ProbabilityTheory.pmfPiFintype_abs_sum_mul_ge_le`):
   transfers `ProbabilityTheory.measurePi_abs_sum_mul_ge_le` to `Cslib.Probability.PMF.piFintype`
   on any measurable codomain (without countability or measurable-singleton hypotheses).
2. **Centered continuous Gaussians and bounded perturbations**
   (`Cslib.ForMathlib.ProbabilityTheory.hasSubgaussianMGF_id_gaussianReal_zero`,
   `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_abs_dotProduct_ge_le`,
   `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_width_abs_dotProduct_ge_le`,
   `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_width_abs_dotProduct_perturbed_ge_le`,
   `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_width_abs_round_ge_le`,
   `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_width_exists_abs_perturbed_ge_le`):
   at Gaussian width `α` (variance `α² / (2π)`, matching [Regev2009], §2), any linear functional
   `w ⬝ᵥ e` satisfies `Pr[|w ⬝ᵥ e| ≥ t] ≤ 2 exp (-π t² / (α² ‖w‖₂²))`, and absorbing a bounded
   perturbation (such as finite-precision truncation or nearest-integer rounding `round (c * e i)`)
   shifts `t` to `t - η`. A union bound over `M` rows yields an `ε` total tail budget.
3. **Independent centered discrete integer Gaussians**
   (`Cslib.ForMathlib.ZLattice.hasSubgaussianMGF_discreteGaussianInt_zero`,
   `Cslib.ForMathlib.ZLattice.piFintype_discreteGaussianInt_abs_sum_mul_ge_le`,
   `Cslib.ForMathlib.ZLattice.iid_discreteGaussianInt_wrap_le`,
   `Cslib.ForMathlib.ZLattice.sum_iid_discreteGaussianInt_wrap_le`):
   specializing `ZLattice.hasSubgaussianMGF_inner_discreteGaussian_zero` to `ℤ ⊂ ℝ` gives the same
   sub-Gaussian proxy `s² / (2π)` per coordinate for `ZLattice.discreteGaussianInt s hs 0`, yielding
   the mod-`q` wrap-around tail bound `Pr[q ≤ 2 |z ⬝ᵥ e|] ≤ 2 exp (-π q² / (4 s² ‖z‖₂²))` and the
   row-union `ε` budget for LWE kernel inversion.

## Scope

* All tail bounds are non-asymptotic and hold unconditionally for every weight vector (including
  zero weights, where the right-hand side evaluates to `2` or the event is empty).
* General sub-Gaussian MGF two-sided tails and `Measure.pi` weighted sums live in
  `CslibFrontier.Probability.SubGaussian`, and off-center discrete Gaussians and lattice-wide
  smoothing-parameter tails remain in
  `CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.pmfPiFintype_abs_sum_mul_ge_le`: two-sided Chernoff tail for
  weighted sums of independent coordinatewise sub-Gaussian random variables under `PMF.piFintype`.
* `Cslib.ForMathlib.ProbabilityTheory.hasSubgaussianMGF_id_gaussianReal_zero`,
  `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_abs_dotProduct_ge_le`,
  `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_width_abs_dotProduct_ge_le`: centered
  continuous Gaussian inner-product tails.
* `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_width_abs_dotProduct_perturbed_ge_le`,
  `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_width_abs_round_ge_le`,
  `Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_width_exists_abs_perturbed_ge_le`:
  perturbed/rounded Gaussian inner-product tails and `M`-row union bound.
* `Cslib.ForMathlib.ZLattice.hasSubgaussianMGF_discreteGaussianInt_zero`,
  `Cslib.ForMathlib.ZLattice.piFintype_discreteGaussianInt_abs_sum_mul_ge_le`,
  `Cslib.ForMathlib.ZLattice.iid_discreteGaussianInt_wrap_le`,
  `Cslib.ForMathlib.ZLattice.sum_iid_discreteGaussianInt_wrap_le`: independent centered integer
  discrete Gaussian inner-product and wrap-around tails.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], Lemma 2.9 (shifted-mass maximum underlying discrete Gaussian
  sub-Gaussianity)
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], §§2 and 4 (width-`α` Gaussian and rounded Gaussian conventions)
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Cslib.ForMathlib.ProbabilityTheory

section GeneralSubGaussian

/-- Two-sided Chernoff tail bound for a weighted sum of independent coordinatewise sub-Gaussian
random variables under `Cslib.Probability.PMF.piFintype p` on any measurable codomain (such as `ℤ`
or `ℝ`). -/
theorem pmfPiFintype_abs_sum_mul_ge_le {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (p : ι → PMF α) {f : ι → α → ℝ} {c : ι → ℝ≥0}
    (hf : ∀ i, HasSubgaussianMGF (f i) (c i) (p i).toMeasure)
    (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Cslib.Probability.PMF.piFintype p).toOuterMeasure {x | t ≤ |∑ i, w i * f i (x i)|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ∑ i, w i ^ 2 * (c i : ℝ)))) := by
  have hreal := measurePi_abs_sum_mul_ge_le hf w ht
  rw [← Cslib.Probability.PMF.toMeasure_piFintype] at hreal
  refine ((Cslib.Probability.PMF.piFintype p).toOuterMeasure_apply_le_toMeasure_apply _).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

end GeneralSubGaussian

section ContinuousGaussian

/-- A centered real Gaussian `gaussianReal 0 v` has sub-Gaussian MGF with variance proxy `v`. -/
theorem hasSubgaussianMGF_id_gaussianReal_zero (v : ℝ≥0) :
    HasSubgaussianMGF (fun x : ℝ => x) v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [mgf_fun_id_gaussianReal]
    simp

/-- Two-sided Chernoff tail bound for `w ⬝ᵥ e` under independent centered real Gaussians of
variance `v`. -/
theorem pi_gaussianReal_abs_dotProduct_ge_le {ι : Type*} [Fintype ι] (v : ℝ≥0)
    (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => gaussianReal 0 v).real {e | t ≤ |w ⬝ᵥ e|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (v : ℝ) * ∑ i, w i ^ 2)) := by
  have h := measurePi_abs_sum_mul_ge_le (ι := ι)
    (μ := fun _ => gaussianReal 0 v) (f := fun _ x => x) (c := fun _ => v)
    (fun _ => hasSubgaussianMGF_id_gaussianReal_zero v) w ht
  have hsum : (2 * ∑ i : ι, w i ^ 2 * (v : ℝ)) = 2 * (v : ℝ) * ∑ i : ι, w i ^ 2 := by
    rw [← Finset.sum_mul]
    ring
  simpa only [dotProduct, hsum] using h

/-- Two-sided Chernoff tail bound for `w ⬝ᵥ e` under independent centered real Gaussians of width
`α` (variance `α² / (2π)`, matching [Regev2009], §2). -/
theorem pi_gaussianReal_width_abs_dotProduct_ge_le {ι : Type*} [Fintype ι] (α : ℝ)
    (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).real
        {e | t ≤ |w ⬝ᵥ e|} ≤
      2 * Real.exp (-Real.pi * t ^ 2 / (α ^ 2 * ∑ i, w i ^ 2)) := by
  have h := pi_gaussianReal_abs_dotProduct_ge_le
    ((α ^ 2 / (2 * Real.pi)).toNNReal) w ht
  have hval : ((α ^ 2 / (2 * Real.pi)).toNNReal : ℝ) = α ^ 2 / (2 * Real.pi) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hval] at h
  have hexp : -t ^ 2 / (2 * (α ^ 2 / (2 * Real.pi)) * ∑ i, w i ^ 2) =
      -Real.pi * t ^ 2 / (α ^ 2 * ∑ i, w i ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show 2 * (α ^ 2 / (2 * Real.pi)) * ∑ i, w i ^ 2 = (α ^ 2 * ∑ i, w i ^ 2) / Real.pi by
        field_simp, div_div_eq_mul_div]
    ring
  rwa [hexp] at h

/-- Cauchy–Schwarz bound for a coordinatewise-bounded perturbation: if `|u i| ≤ δ` for every `i`,
then `|w ⬝ᵥ u| ≤ δ * √|ι| * √(∑ i, w i²)`. -/
private theorem abs_dotProduct_le_mul_sqrt_card {ι : Type*} [Fintype ι] (w u : ι → ℝ) {δ : ℝ}
    (hu : ∀ i, |u i| ≤ δ) :
    |w ⬝ᵥ u| ≤ δ * Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, w i ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hne
  · simp [Fintype.card_eq_zero]
  obtain ⟨i₀⟩ := hne
  have hδ : 0 ≤ δ := (abs_nonneg (u i₀)).trans (hu i₀)
  have hcs : (∑ i : ι, |w i| * 1) ^ 2 ≤ (∑ i : ι, |w i| ^ 2) * (∑ _i : ι, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |w i|) (fun _ => (1 : ℝ))
  have hl1 : ∑ i : ι, |w i| ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, w i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    refine Real.le_sqrt_of_sq_le ?_
    simpa only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      using hcs
  have htri : |w ⬝ᵥ u| ≤ δ * ∑ i, |w i| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
  exact htri.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl1 hδ)

/-- Perturbed Gaussian inner-product tail: if `f : (ι → ℝ) → ℝ` differs from `w ⬝ᵥ e` by at most
`η ≤ t` everywhere (e.g. finite-precision truncation or rounding), then
`Pr[t ≤ |f e|] ≤ 2 * exp (-π * (t - η)² / (α² * ∑ i, w i²))`. -/
theorem pi_gaussianReal_width_abs_dotProduct_perturbed_ge_le {ι : Type*} [Fintype ι] (α : ℝ)
    (w : ι → ℝ) (f : (ι → ℝ) → ℝ) {t η : ℝ} (hη : η ≤ t)
    (hf : ∀ e, |f e - w ⬝ᵥ e| ≤ η) :
    (Measure.pi fun _ : ι => gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).real
        {e | t ≤ |f e|} ≤
      2 * Real.exp (-Real.pi * (t - η) ^ 2 / (α ^ 2 * ∑ i, w i ^ 2)) := by
  refine (measureReal_mono fun e he => ?_).trans
    (pi_gaussianReal_width_abs_dotProduct_ge_le α w (sub_nonneg.mpr hη))
  change t ≤ |f e| at he
  change t - η ≤ |w ⬝ᵥ e|
  have hdiff := (abs_sub_abs_le_abs_sub (f e) (w ⬝ᵥ e)).trans (hf e)
  linarith

/-- Rounded-Gaussian integer inner-product tail: for `e` with independent width-`α` Gaussian
coordinates, real scale `c`, and `r i = round (c * e i)`, any integer vector `z` satisfies
`Pr[t ≤ |z ⬝ᵥ r|] ≤ 2 * exp (-π * (t - ‖z‖₁ / 2)² / ((c * α)² * ‖z‖₂²))` for `‖z‖₁ / 2 ≤ t`. -/
theorem pi_gaussianReal_width_abs_round_ge_le {ι : Type*} [Fintype ι] (c α : ℝ)
    (z : ι → ℤ) {t : ℝ} (ht : (∑ i, |(z i : ℝ)|) / 2 ≤ t) :
    (Measure.pi fun _ : ι => gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).real
        {e | t ≤ |((z ⬝ᵥ fun i => round (c * e i) : ℤ) : ℝ)|} ≤
      2 * Real.exp (-Real.pi * (t - (∑ i, |(z i : ℝ)|) / 2) ^ 2 /
        ((c * α) ^ 2 * ∑ i, (z i : ℝ) ^ 2)) := by
  let w : ι → ℝ := fun i => c * (z i : ℝ)
  have hpert : ∀ e : ι → ℝ,
      |((z ⬝ᵥ fun i => round (c * e i) : ℤ) : ℝ) - w ⬝ᵥ e| ≤ (∑ i, |(z i : ℝ)|) / 2 := by
    intro e
    have hdiff : ((z ⬝ᵥ fun i => round (c * e i) : ℤ) : ℝ) - w ⬝ᵥ e =
        ∑ i, (z i : ℝ) * ((round (c * e i) : ℝ) - c * e i) := by
      simp only [dotProduct, w, Int.cast_sum, Int.cast_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdiff, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [abs_sub_comm] using abs_sub_round (c * e i)) (abs_nonneg _)
  refine (pi_gaussianReal_width_abs_dotProduct_perturbed_ge_le α w
    (fun e => ((z ⬝ᵥ fun i => round (c * e i) : ℤ) : ℝ)) ht hpert).trans_eq ?_
  congr 2
  simp only [w, mul_pow, ← Finset.mul_sum]
  ring

private theorem two_mul_exp_neg_le_div {x y N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) (hx : 0 < x)
    (hbd : x * Real.log (2 * N / ε) ≤ y) :
    2 * Real.exp (-y / x) ≤ ε / N := by
  have hlog : Real.log (2 * N / ε) ≤ y / x := (le_div_iff₀ hx).mpr (by linarith)
  calc 2 * Real.exp (-y / x)
      ≤ 2 * Real.exp (-Real.log (2 * N / ε)) := by
        rw [neg_div]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) (by norm_num)
    _ = 2 * (2 * N / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = ε / N := by field_simp

/-- Row-union `ε` tail bound for perturbed Gaussian inner products: if each of `M` rows `Z j`
has perturbation at most `η < t` and satisfies `α² ‖Z j‖₂² ln(2M/ε) ≤ π (t - η)²`, then some
`|Z j ⬝ᵥ g e|` reaches `t` with probability at most `ε`. -/
theorem pi_gaussianReal_width_exists_abs_perturbed_ge_le {M : ℕ} {κ : Type*} [Fintype κ] (α : ℝ)
    (Z : Matrix (Fin M) κ ℝ) (g : (κ → ℝ) → (κ → ℝ)) {t η ε : ℝ}
    (hη : η < t) (hε : 0 < ε) (hg : ∀ j e, |Z j ⬝ᵥ g e - Z j ⬝ᵥ e| ≤ η)
    (hbd : ∀ j, α ^ 2 * (∑ i, Z j i ^ 2) * Real.log (2 * M / ε) ≤ Real.pi * (t - η) ^ 2) :
    (Measure.pi fun _ : κ => gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).real
        {e | ∃ j : Fin M, t ≤ |Z j ⬝ᵥ g e|} ≤ ε := by
  by_cases hα : α = 0
  · subst hα
    let μ := Measure.pi fun _ : κ => gaussianReal 0 ((0 ^ 2 / (2 * Real.pi)).toNNReal)
    have h01 : μ {0} = 1 := by
      simp [μ, Measure.pi_singleton, gaussianReal_zero_var]
    have hsub : {e : κ → ℝ | ∃ j : Fin M, t ≤ |Z j ⬝ᵥ g e|} ⊆ ({0} : Set (κ → ℝ))ᶜ := by
      intro e ⟨j, hj⟩ h0
      simp only [Set.mem_singleton_iff] at h0
      have hgj := hg j e
      rw [h0, dotProduct_zero, sub_zero] at hgj
      rw [h0] at hj
      linarith
    have hc : μ.real ({0} : Set (κ → ℝ))ᶜ = 0 := by
      rw [Measure.real_def, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
        measure_univ, h01, tsub_self, ENNReal.toReal_zero]
    exact ((measureReal_mono hsub).trans_eq hc).trans hε.le
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hempty : {e : κ → ℝ | ∃ j : Fin 0, t ≤ |Z j ⬝ᵥ g e|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨j, _⟩ => Fin.elim0 j
    rw [hempty, measureReal_empty]
    exact hε.le
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let μ := Measure.pi fun _ : κ => gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)
  have hunion : μ.real {e | ∃ j : Fin M, t ≤ |Z j ⬝ᵥ g e|} ≤
      ∑ j : Fin M, μ.real {e | t ≤ |Z j ⬝ᵥ g e|} := by
    have hset : {e | ∃ j : Fin M, t ≤ |Z j ⬝ᵥ g e|} = ⋃ j : Fin M, {e | t ≤ |Z j ⬝ᵥ g e|} := by
      ext e
      simp
    rw [hset]
    exact measureReal_iUnion_fintype_le _
  refine hunion.trans ((Finset.sum_le_sum (g := fun _ => ε / M) fun j _ => ?_).trans_eq (by
    simp [Finset.sum_const, mul_div_cancel₀ _ hMreal.ne']))
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (Z j i)).eq_or_lt with hzero | hpos
  · have hZj : Z j = 0 := funext fun i => sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hzero.symm i
        (Finset.mem_univ i))
    have hempty : {e : κ → ℝ | t ≤ |Z j ⬝ᵥ g e|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he => by
        change t ≤ |Z j ⬝ᵥ g e| at he
        have h0 := hg j e
        simp only [hZj, zero_dotProduct, sub_self, abs_zero] at he h0
        linarith
    rw [hempty, measureReal_empty]
    positivity
  · refine (pi_gaussianReal_width_abs_dotProduct_perturbed_ge_le α (Z j)
      (fun e => Z j ⬝ᵥ g e) hη.le (hg j)).trans ?_
    have hdiv := two_mul_exp_neg_le_div hMreal hε (mul_pos (sq_pos_of_ne_zero hα) hpos) (hbd j)
    simpa only [neg_mul, neg_div] using hdiv

/-- Concrete non-vacuity witness for perturbed continuous Gaussian inner products (`M = 2`,
`κ = Fin 2`, `α = 1`, `t = 17`, `η = 1`, `ε = 1 / 2`) with `Z = !![3, -1; 2, 5]` and coordinatewise
perturbation `1 / 20`. -/
private example :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![3, -1; 2, 5]
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun e i => e i + 1 / 20
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 ((1 ^ 2 / (2 * Real.pi)).toNNReal)).real
        {e | ∃ j : Fin 2, 17 ≤ |Z j ⬝ᵥ g e|} ≤ 1 / 2 := by
  intro Z g
  have hnorm (j : Fin 2) : ∑ i : Fin 2, Z j i ^ 2 ≤ 29 := by
    fin_cases j <;> simp [Z, Fin.sum_univ_two] <;> norm_num
  refine pi_gaussianReal_width_exists_abs_perturbed_ge_le 1 Z g (t := 17) (η := 1) (ε := 1 / 2)
    (by norm_num) (by norm_num) (fun j e => ?_) (fun j => ?_)
  · have hsub : Z j ⬝ᵥ g e - Z j ⬝ᵥ e = Z j ⬝ᵥ (fun _ => (1 / 20 : ℝ)) := by
      simp [g, dotProduct, Fin.sum_univ_two]
      ring
    rw [hsub]
    refine (abs_dotProduct_le_mul_sqrt_card (Z j) (fun _ => (1 / 20 : ℝ)) (δ := 1 / 20)
      (fun _ => by norm_num)).trans ?_
    have hsq : Real.sqrt (Fintype.card (Fin 2)) * Real.sqrt (∑ i : Fin 2, Z j i ^ 2) ≤ 20 := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      linarith [hnorm j]
    nlinarith
  · have hlog : Real.log (2 * (2 : ℕ) / (1 / 2 : ℝ)) ≤ 3 := by
      have h8 : (2 * (2 : ℕ) / (1 / 2 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hnn : 0 ≤ ∑ i : Fin 2, Z j i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hnorm j]

end ContinuousGaussian

end Cslib.ForMathlib.ProbabilityTheory

open ZLattice Cslib.ForMathlib.ProbabilityTheory

namespace Cslib.ForMathlib.ZLattice

/-- A centered discrete integer Gaussian `discreteGaussianInt s hs 0` has sub-Gaussian MGF with
variance proxy `s² / (2π)`. -/
theorem hasSubgaussianMGF_discreteGaussianInt_zero (s : ℝ) (hs : 0 < s) :
    HasSubgaussianMGF (fun x : ℤ => (x : ℝ)) ((s ^ 2 / (2 * Real.pi)).toNNReal)
      (discreteGaussianInt s hs 0).toMeasure := by
  have h := hasSubgaussianMGF_inner_discreteGaussian_zero intLatticeReal s hs (1 : ℝ)
  have h1 : HasSubgaussianMGF (fun z : intLatticeReal => (z : ℝ))
      ((s ^ 2 / (2 * Real.pi)).toNNReal) (discreteGaussian intLatticeReal s hs 0).toMeasure := by
    simpa only [RCLike.inner_apply, conj_trivial, one_mul, norm_one, mul_one] using h
  rw [discreteGaussianInt_eq_map,
    ← PMF.toMeasure_map _ _ (measurable_of_countable intLatticeRealEquiv.symm)]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · exact (integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable).mpr
      (by
        simpa only [Function.comp_def, coe_intLatticeRealEquiv_symm] using h1.integrable_exp_mul t)
  · rw [mgf_map (measurable_of_countable _).aemeasurable (by fun_prop)]
    simpa only [Function.comp_def, coe_intLatticeRealEquiv_symm] using h1.mgf_le t

/-- Two-sided Chernoff tail bound for a weighted sum of independent centered discrete integer
Gaussians of width `s` under `Cslib.Probability.PMF.piFintype`. -/
theorem piFintype_discreteGaussianInt_abs_sum_mul_ge_le {ι : Type*} [Fintype ι] (s : ℝ)
    (hs : 0 < s) (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Cslib.Probability.PMF.piFintype fun _ : ι => discreteGaussianInt s hs 0).toOuterMeasure
        {e | t ≤ |∑ i, w i * (e i : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.pi * t ^ 2 / (s ^ 2 * ∑ i, w i ^ 2))) := by
  have h := pmfPiFintype_abs_sum_mul_ge_le (p := fun _ : ι => discreteGaussianInt s hs 0)
    (f := fun _ x => (x : ℝ)) (c := fun _ => (s ^ 2 / (2 * Real.pi)).toNNReal)
    (fun _ => hasSubgaussianMGF_discreteGaussianInt_zero s hs) w ht
  have hval : ((s ^ 2 / (2 * Real.pi)).toNNReal : ℝ) = s ^ 2 / (2 * Real.pi) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hval] at h
  have hexp : -t ^ 2 / (2 * ∑ i, w i ^ 2 * (s ^ 2 / (2 * Real.pi))) =
      -Real.pi * t ^ 2 / (s ^ 2 * ∑ i, w i ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [← Finset.sum_mul,
      show 2 * ((∑ i, w i ^ 2) * (s ^ 2 / (2 * Real.pi))) = (s ^ 2 * ∑ i, w i ^ 2) / Real.pi by
        field_simp, div_div_eq_mul_div]
    ring
  rwa [hexp] at h

/-- Mod-`q` wrap-around tail bound for an integer inner product `z ⬝ᵥ e` against `N` i.i.d.
centered discrete integer Gaussians of width `s`, bounding the wrap event `q ≤ 2 * |z ⬝ᵥ e|`. -/
theorem iid_discreteGaussianInt_wrap_le {N q : ℕ} (s : ℝ) (hs : 0 < s) (z : Fin N → ℤ) :
    (Cslib.Probability.PMF.iid (discreteGaussianInt s hs 0) N).toOuterMeasure
        {e | (q : ℤ) ≤ 2 * |z ⬝ᵥ e|} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.pi * (q : ℝ) ^ 2 /
        (4 * s ^ 2 * ∑ i, (z i : ℝ) ^ 2))) := by
  rw [Cslib.Probability.PMF.iid_eq_piFintype]
  have h := piFintype_discreteGaussianInt_abs_sum_mul_ge_le s hs (fun i => (z i : ℝ))
    (t := (q : ℝ) / 2) (by positivity)
  have hset : {e : Fin N → ℤ | (q : ℤ) ≤ 2 * |z ⬝ᵥ e|} =
      {e : Fin N → ℤ | (q : ℝ) / 2 ≤ |∑ i, (z i : ℝ) * (e i : ℝ)|} := by
    ext e
    simp only [Set.mem_ofPred_eq, dotProduct]
    have hcast : (|(∑ i : Fin N, z i * e i : ℤ)| : ℝ) = |∑ i : Fin N, (z i : ℝ) * (e i : ℝ)| := by
      rw [← Int.cast_abs]
      simp
    rw [← hcast, div_le_iff₀ (show (0 : ℝ) < 2 by norm_num), mul_comm]
    exact_mod_cast Iff.rfl
  rw [hset]
  refine h.trans_eq ?_
  congr 3
  ring

/-- Row-union `ε` budget for mod-`q` wrap-around under `N` i.i.d. centered discrete integer
Gaussians: if `s² ‖Z j‖₂² ln(2M/ε) ≤ π q² / 4` for each of `M` rows `j`, then the sum of the `M`
wrap-around probabilities is at most `ENNReal.ofReal ε`. -/
theorem sum_iid_discreteGaussianInt_wrap_le {M N q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s) {ε : ℝ}
    (hε : 0 < ε) (Z : Matrix (Fin M) (Fin N) ℤ)
    (hbd : ∀ j, s ^ 2 * (∑ i, (Z j i : ℝ) ^ 2) * Real.log (2 * M / ε) ≤
      Real.pi * (q : ℝ) ^ 2 / 4) :
    ∑ j : Fin M,
        (Cslib.Probability.PMF.iid (discreteGaussianInt s hs 0) N).toOuterMeasure
          {e | (q : ℤ) ≤ 2 * |Z j ⬝ᵥ e|} ≤
      ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hrow (j : Fin M) :
      (Cslib.Probability.PMF.iid (discreteGaussianInt s hs 0) N).toOuterMeasure
        {e | (q : ℤ) ≤ 2 * |Z j ⬝ᵥ e|} ≤ ENNReal.ofReal (ε / M) := by
    rcases (Finset.sum_nonneg fun i _ => sq_nonneg (Z j i : ℝ)).eq_or_lt with hzero | hpos
    · have hZj : Z j = 0 := funext fun i => Int.cast_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hzero.symm i
          (Finset.mem_univ i)))
      have hempty : {e : Fin N → ℤ | (q : ℤ) ≤ 2 * |Z j ⬝ᵥ e|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he => by
          change (q : ℤ) ≤ 2 * |Z j ⬝ᵥ e| at he
          rw [hZj, zero_dotProduct, abs_zero, mul_zero] at he
          exact absurd he (not_le_of_gt (Int.natCast_pos.mpr (NeZero.pos q)))
      rw [hempty, MeasureTheory.measure_empty]
      exact zero_le
    · refine (iid_discreteGaussianInt_wrap_le s hs (Z j)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hdiv := two_mul_exp_neg_le_div hMreal hε (mul_pos (sq_pos_of_pos hs) hpos) (hbd j)
      have hexp : -Real.pi * (q : ℝ) ^ 2 / (4 * s ^ 2 * ∑ i, (Z j i : ℝ) ^ 2) =
          -(Real.pi * (q : ℝ) ^ 2 / 4) / (s ^ 2 * ∑ i, (Z j i : ℝ) ^ 2) := by ring
      rwa [hexp]
  calc ∑ j : Fin M,
        (Cslib.Probability.PMF.iid (discreteGaussianInt s hs 0) N).toOuterMeasure
          {e | (q : ℤ) ≤ 2 * |Z j ⬝ᵥ e|}
      ≤ ∑ _j : Fin M, ENNReal.ofReal (ε / M) := Finset.sum_le_sum fun j _ => hrow j
    _ = ENNReal.ofReal ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
          mul_div_cancel₀ _ hMreal.ne']

/-- Concrete non-vacuity witness (`N = 2`, `q = 17`, `s = 1`, `ε = 1 / 2`) on the `2 × 2`
nonsingular integer matrix `Z = !![3, -1; 2, 5]` (squared row norms `10` and `29`): the row-union
wrap-around probability under independent centered discrete integer Gaussians of width `1` is at
most `1 / 2`. -/
private example :
    let Z : Matrix (Fin 2) (Fin 2) ℤ := !![3, -1; 2, 5]
    ∑ j : Fin 2,
        (Cslib.Probability.PMF.iid (discreteGaussianInt 1 zero_lt_one 0) 2).toOuterMeasure
          {e | (17 : ℤ) ≤ 2 * |Z j ⬝ᵥ e|} ≤
      ENNReal.ofReal (1 / 2) := by
  intro Z
  refine sum_iid_discreteGaussianInt_wrap_le (M := 2) (N := 2) (q := 17) 1 zero_lt_one
    (by norm_num) Z fun j => ?_
  have hlog : Real.log (2 * (2 : ℕ) / (1 / 2 : ℝ)) ≤ 3 := by
    have h8 : (2 * (2 : ℕ) / (1 / 2 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hnorm : ∑ i : Fin 2, (Z j i : ℝ) ^ 2 ≤ 29 := by
    fin_cases j <;> simp [Z, Fin.sum_univ_two] <;> norm_num
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hnn : 0 ≤ ∑ i : Fin 2, (Z j i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

end Cslib.ForMathlib.ZLattice
