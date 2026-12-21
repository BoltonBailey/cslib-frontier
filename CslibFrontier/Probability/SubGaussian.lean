/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Moments/SubGaussian.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exponential moments of sub-Gaussian variables and empirical means

Two facts about sub-Gaussian moment-generating functions (Mathlib's `HasSubgaussianMGF`).

* If `X` is sub-Gaussian with variance proxy `c` and `2 s c < 1`, then
  `𝔼 exp (s X²) ≤ 1 / √(1 - 2 s c)`. The proof writes `exp (s y²)` as the moment-generating
  function of a standard Gaussian `g` at `√(2 s) y`, exchanges the two expectations and bounds
  `𝔼 exp (√(2 s) g X)` by the sub-Gaussian estimate; the remaining factor is the Gaussian
  integral `𝔼 exp (s c g²) = 1 / √(1 - 2 s c)`.
* **Hoeffding's lemma for an empirical mean**: for `m > 0` independent samples from `D` and `f`
  with values in `[0, 1]`, `∫ f ∂D - (∑ i, f (S i)) / m` is sub-Gaussian with variance proxy
  `1 / (4 m)` under `Measure.pi` [Hoeffding1963].

Together, at `s = 2 (m - 1)`, they bound `𝔼 exp (2 (m - 1) Δ²)` by `√m` for the deviation `Δ`
of an empirical mean; this is the exponential-moment step of McAllester's PAC-Bayes bound, where
[ShalevShwartzBenDavid2014, Section 31.1 and Exercise 31.1] uses the weaker bound `m`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.HasSubgaussianMGF.lintegral_exp_mul_le`,
  `ProbabilityTheory.HasSubgaussianMGF.lintegral_exp_mul_sq_le`: Lebesgue exponential moments of
  `t X` and `s X²`.
* `ProbabilityTheory.HasSubgaussianMGF.variance_le`: variance of a `c`-sub-Gaussian variable is at
  most `c`.
* `ProbabilityTheory.HasSubgaussianMGF.measure_abs_ge_le`: two-sided Chernoff tail bound from a
  sub-Gaussian MGF.
* `ProbabilityTheory.hasSubgaussianMGF_sum_mul_measurePi`,
  `ProbabilityTheory.measurePi_abs_sum_mul_ge_le`: additive variance proxy and two-sided Chernoff
  bound for weighted sums of independent coordinatewise sub-Gaussian random variables on
  `Measure.pi`.
* `Cslib.ForMathlib.ProbabilityTheory.measurePi_sum_emb_ge_add_le`,
  `Cslib.ForMathlib.ProbabilityTheory.measurePi_sum_emb_le_sub_le`: Hoeffding upper/lower tail
  bounds for coordinate-subset sums of `[a k, b k]`-bounded random variables on `Measure.pi`.
* `Cslib.ForMathlib.ProbabilityTheory.measureReal_pi_abs_sum_sub_le_le`: nearest-mean comparison
  error bound for coordinatewise sub-Gaussian observables on `Measure.pi`.
* `Cslib.Probability.hasSubgaussianMGF_integral_sub_sum_div`: the empirical mean of bounded
  i.i.d. samples is sub-Gaussian about its expectation.

## References

* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory
open scoped NNReal

namespace Cslib.ForMathlib.ProbabilityTheory

open _root_.ProbabilityTheory

/-- **Exponential moment as a Lebesgue integral**: if `X` is `c`-sub-Gaussian under `μ`, then
`∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ ≤ ENNReal.ofReal (Real.exp (c * t ^ 2 / 2))`. -/
theorem HasSubgaussianMGF.lintegral_exp_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ ≤ ENNReal.ofReal (Real.exp (c * t ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_exp_mul t)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (hX.mgf_le t)

/-- Coordinate-subset sum of independent coordinatewise sub-Gaussian random variables on
`Measure.pi μ` along an injective embedding `emb : κ ↪ ι`: variance proxies add. -/
private theorem hasSubgaussianMGF_sum_emb_measurePi {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] (emb : κ ↪ ι) {f : ∀ k, α (emb k) → ℝ} {c : κ → ℝ≥0}
    (hf : ∀ k, HasSubgaussianMGF (f k) (c k) (μ (emb k))) :
    HasSubgaussianMGF (fun x : ∀ i, α i => ∑ k, f k (x (emb k))) (∑ k, c k) (Measure.pi μ) := by
  have hind : iIndepFun (fun k (x : ∀ j, α j) => f k (x (emb k))) (Measure.pi μ) :=
    ((iIndepFun_pi (μ := μ) (X := fun _ => id) fun _ => aemeasurable_id).precomp
      emb.injective).comp₀ f (fun k => (measurable_pi_apply (emb k)).aemeasurable) fun k => by
        change AEMeasurable (f k) ((Measure.pi μ).map (Function.eval (emb k)))
        rw [(measurePreserving_eval μ (emb k)).map_eq]
        exact (hf k).aemeasurable
  exact HasSubgaussianMGF.sum_of_iIndepFun hind fun k _ =>
    HasSubgaussianMGF.of_map (Y := Function.eval (emb k)) (measurable_pi_apply (emb k)).aemeasurable
      (by rw [(measurePreserving_eval μ (emb k)).map_eq]; exact hf k)

/-- **Coordinate-subset Hoeffding MGF on `Measure.pi`** [Hoeffding1963]: if each `f k` is
a.e.-measurable and takes values a.e. in `[a k, b k]` under `μ (emb k)` along an embedding
`emb : κ ↪ ι`, then `∑ k, (f k (x (emb k)) - ∫ z, f k z ∂μ (emb k))` is sub-Gaussian under
`Measure.pi μ` with variance proxy `∑ k, (‖b k - a k‖₊ / 2) ^ 2`. -/
private theorem hasSubgaussianMGF_sum_sub_integral_emb_measurePi {ι κ : Type*} [Fintype ι]
    [Fintype κ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] (emb : κ ↪ ι) {f : ∀ k, α (emb k) → ℝ} {a b : κ → ℝ}
    (hm : ∀ k, AEMeasurable (f k) (μ (emb k)))
    (hb : ∀ k, ∀ᵐ z ∂μ (emb k), f k z ∈ Set.Icc (a k) (b k)) :
    HasSubgaussianMGF
      (fun x : ∀ i, α i => ∑ k, (f k (x (emb k)) - ∫ z, f k z ∂μ (emb k)))
      (∑ k, (‖b k - a k‖₊ / 2) ^ 2) (Measure.pi μ) :=
  hasSubgaussianMGF_sum_emb_measurePi emb fun k => hasSubgaussianMGF_of_mem_Icc (hm k) (hb k)

/-- **Negated coordinate-subset Hoeffding MGF on `Measure.pi`** [Hoeffding1963]: under the
hypotheses of `hasSubgaussianMGF_sum_sub_integral_emb_measurePi`,
`∑ k, (∫ z, f k z ∂μ (emb k) - f k (x (emb k)))` is sub-Gaussian under `Measure.pi μ` with
variance proxy `∑ k, (‖b k - a k‖₊ / 2) ^ 2`. -/
private theorem hasSubgaussianMGF_sum_integral_sub_emb_measurePi {ι κ : Type*} [Fintype ι]
    [Fintype κ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] (emb : κ ↪ ι) {f : ∀ k, α (emb k) → ℝ} {a b : κ → ℝ}
    (hm : ∀ k, AEMeasurable (f k) (μ (emb k)))
    (hb : ∀ k, ∀ᵐ z ∂μ (emb k), f k z ∈ Set.Icc (a k) (b k)) :
    HasSubgaussianMGF
      (fun x : ∀ i, α i => ∑ k, (∫ z, f k z ∂μ (emb k) - f k (x (emb k))))
      (∑ k, (‖b k - a k‖₊ / 2) ^ 2) (Measure.pi μ) :=
  (hasSubgaussianMGF_sum_sub_integral_emb_measurePi emb hm hb).neg.congr
    (ae_of_all _ fun _ => by simp only [Pi.neg_apply, ← Finset.sum_neg_distrib, neg_sub])

private theorem neg_sq_div_two_mul_sum_hoeffding {κ : Type*} [Fintype κ] (a b : κ → ℝ) (t : ℝ) :
    -t ^ 2 / (2 * ∑ k, (((‖b k - a k‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      -(2 * t ^ 2) / ∑ k, (b k - a k) ^ 2 := by
  have hsum : 2 * ∑ k, (((‖b k - a k‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (∑ k, (b k - a k) ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  rw [hsum, div_div_eq_mul_div, mul_comm, mul_neg]

/-- **Upper Hoeffding tail on `Measure.pi`** [Hoeffding1963]: for coordinatewise
`[a k, b k]`-bounded random variables along an embedding `emb : κ ↪ ι`, the sum exceeds its
expectation by `t ≥ 0` with probability at most `exp (-(2 * t²) / ∑ k, (b k - a k)²)`. -/
theorem measurePi_sum_emb_ge_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    (emb : κ ↪ ι) {f : ∀ k, α (emb k) → ℝ} {a b : κ → ℝ}
    (hm : ∀ k, AEMeasurable (f k) (μ (emb k)))
    (hb : ∀ k, ∀ᵐ z ∂μ (emb k), f k z ∈ Set.Icc (a k) (b k)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x : ∀ i, α i | (∑ k, ∫ z, f k z ∂μ (emb k)) + t ≤ ∑ k, f k (x (emb k))} ≤
      Real.exp (-(2 * t ^ 2) / ∑ k, (b k - a k) ^ 2) := by
  have h := (hasSubgaussianMGF_sum_sub_integral_emb_measurePi emb hm hb).measure_ge_le ht
  rw [NNReal.coe_sum, neg_sq_div_two_mul_sum_hoeffding] at h
  exact (measureReal_mono fun x hx => by
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib] at hx ⊢; linarith).trans h

/-- **Lower Hoeffding tail on `Measure.pi`** [Hoeffding1963]: for coordinatewise
`[a k, b k]`-bounded random variables along an embedding `emb : κ ↪ ι`, the sum falls below its
expectation by `t ≥ 0` with probability at most `exp (-(2 * t²) / ∑ k, (b k - a k)²)`. -/
theorem measurePi_sum_emb_le_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    (emb : κ ↪ ι) {f : ∀ k, α (emb k) → ℝ} {a b : κ → ℝ}
    (hm : ∀ k, AEMeasurable (f k) (μ (emb k)))
    (hb : ∀ k, ∀ᵐ z ∂μ (emb k), f k z ∈ Set.Icc (a k) (b k)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x : ∀ i, α i | ∑ k, f k (x (emb k)) ≤ (∑ k, ∫ z, f k z ∂μ (emb k)) - t} ≤
      Real.exp (-(2 * t ^ 2) / ∑ k, (b k - a k) ^ 2) := by
  have h := (hasSubgaussianMGF_sum_integral_sub_emb_measurePi emb hm hb).measure_ge_le ht
  rw [NNReal.coe_sum, neg_sq_div_two_mul_sum_hoeffding] at h
  exact (measureReal_mono fun x hx => by
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib] at hx ⊢; linarith).trans h

/-- **Nearest-mean comparison error bound on `Measure.pi`**: if `f i - m` is `c`-sub-Gaussian in
every coordinate under `μ i` and `0 ≤ Δ ≤ |m - m'|`, then the product probability that the
sample sum is at least as close to `m'` as to `m` is at most
`exp (-(Fintype.card ι * Δ ^ 2) / (8 * c))`. -/
theorem measureReal_pi_abs_sum_sub_le_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ} {m m' Δ : ℝ} {c : ℝ≥0} (hΔ : 0 ≤ Δ) (hw : Δ ≤ |m - m'|)
    (hf : ∀ i, HasSubgaussianMGF (fun ω => f i ω - m) c (μ i)) :
    (Measure.pi μ).real
        {x : ∀ i, α i | |∑ i, (f i (x i) - m')| ≤ |∑ i, (f i (x i) - m)|} ≤
      Real.exp (-(Fintype.card ι * Δ ^ 2) / (8 * c)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hN
  · simp [h0]
  rcases hΔ.eq_or_lt with rfl | hΔ
  · simp
  have hcore {g : ∀ i, α i → ℝ} (e : ℝ) (he : Δ ≤ e)
      (hg : ∀ i, HasSubgaussianMGF (g i) c (μ i)) :
      (Measure.pi μ).real {x | |∑ i, (g i (x i) - e)| ≤ |∑ i, g i (x i)|} ≤
        Real.exp (-(Fintype.card ι * Δ ^ 2) / (8 * c)) := by
    have hN' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
    refine ((measureReal_mono fun x hx => ?_).trans
      ((hasSubgaussianMGF_sum_emb_measurePi (Function.Embedding.refl ι) hg).measure_ge_le
        (ε := Fintype.card ι * Δ / 2) (by positivity))).trans_eq ?_
    · simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hx ⊢
      have hsq := sq_le_sq.mpr hx
      have h3 : Fintype.card ι * e ≤ 2 * ∑ i, g i (x i) :=
        le_of_mul_le_mul_left (by
          linarith [show (∑ i, g i (x i) - Fintype.card ι * e) ^ 2 =
            (∑ i, g i (x i)) ^ 2 - (Fintype.card ι * e) * (2 * ∑ i, g i (x i)) +
              (Fintype.card ι * e) * (Fintype.card ι * e) by ring]) (mul_pos hN' (hΔ.trans_le he))
      change (Fintype.card ι : ℝ) * Δ / 2 ≤ ∑ i, g i (x i)
      linarith [mul_le_mul_of_nonneg_left he hN'.le]
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul,
        NNReal.coe_natCast]
      rcases eq_or_ne (c : ℝ) 0 with hc | hc
      · simp [hc]
      · congr 1
        field_simp
        ring
  rcases le_total m m' with hle | hle
  · refine (measureReal_mono fun x hx => ?_).trans
      (hcore (m' - m) (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hw) hf)
    simpa only [Set.mem_ofPred_eq, sub_sub_sub_cancel_right] using hx
  · refine (measureReal_mono fun x hx => ?_).trans
      (hcore (m - m') (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hw) fun i => (hf i).neg)
    simpa only [Set.mem_ofPred_eq, Pi.neg_apply,
      show ∀ a, -(a - m) - (m - m') = -(a - m') from fun _ => by ring,
      Finset.sum_neg_distrib, abs_neg] using hx

end Cslib.ForMathlib.ProbabilityTheory

namespace ProbabilityTheory

/-- The Gaussian integral `𝔼 exp (a g²) = 1 / √(1 - 2a)` for a standard Gaussian `g` and
`a < 1 / 2`. -/
private theorem lintegral_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * x ^ 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.sqrt (1 - 2 * a))⁻¹ := by
  have hb : 0 < 1 / 2 - a := by linarith
  have hpt (x : ℝ) : gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (a * x ^ 2)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2)) := by
    have hexp : -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) + a * x ^ 2 = -(1 / 2 - a) * x ^ 2 := by
      push_cast; ring
    rw [gaussianPDF, gaussianPDFReal, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← Real.exp_add, hexp, NNReal.coe_one, mul_one]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  simp only [Pi.mul_apply, hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).const_mul _)
    (ae_of_all _ fun _ => by positivity), integral_const_mul, integral_gaussian]
  congr 1
  have h2 : (0 : ℝ) < 1 - 2 * a := by linarith
  rw [show Real.pi / (1 / 2 - a) = 2 * Real.pi / (1 - 2 * a) by
      rw [div_eq_div_iff hb.ne' h2.ne']; ring,
    Real.sqrt_div' _ h2.le]
  have : 0 < Real.sqrt (2 * Real.pi) := by positivity
  field_simp

/-- **The exponential moment of a square**: if `X` is sub-Gaussian with variance proxy `c` under
a probability measure, then `𝔼 exp (s X²) ≤ 1 / √(1 - 2 s c)` whenever `0 ≤ s` and `2 s c < 1`.
The proof integrates the sub-Gaussian bound against a standard Gaussian. -/
theorem HasSubgaussianMGF.lintegral_exp_mul_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ)
    {s : ℝ} (hs : 0 ≤ s) (hsc : 2 * s * c < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (1 - 2 * s * c))⁻¹ := by
  set t := Real.sqrt (2 * s)
  have ht : t ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
  -- `exp (s y²)` is the moment-generating function of a standard Gaussian at `t y`.
  have hgauss (y : ℝ) : ENNReal.ofReal (Real.exp (s * y ^ 2)) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * y * x)) ∂gaussianReal 0 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (t * y)
    simp only [mgf] at h
    rw [h]
    congr 2
    push_cast
    linear_combination -(y ^ 2 / 2) * ht
  have hmeas : AEMeasurable (Function.uncurry fun ω x => ENNReal.ofReal (Real.exp (t * X ω * x)))
      (μ.prod (gaussianReal 0 1)) :=
    (Real.measurable_exp.comp_aemeasurable
      ((hX.aemeasurable.comp_fst.const_mul t).mul measurable_snd.aemeasurable)).ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂μ
      = ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (Real.exp (t * X ω * x)) ∂gaussianReal 0 1 ∂μ :=
        lintegral_congr fun ω => hgauss (X ω)
    _ = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * x * X ω)) ∂μ ∂gaussianReal 0 1 := by
        rw [lintegral_lintegral_swap hmeas]
        exact lintegral_congr fun x => lintegral_congr fun ω => by rw [mul_right_comm]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((s * c) * x ^ 2)) ∂gaussianReal 0 1 := by
        refine lintegral_mono fun x =>
          (Cslib.ForMathlib.ProbabilityTheory.HasSubgaussianMGF.lintegral_exp_mul_le
            hX (t * x)).trans_eq ?_
        congr 2
        linear_combination ((c : ℝ) * x ^ 2 / 2) * ht
    _ = ENNReal.ofReal (Real.sqrt (1 - 2 * s * c))⁻¹ := by
        rw [lintegral_exp_mul_sq_gaussianReal (by linarith), mul_assoc]

private theorem two_add_sq_le_exp_add_exp_neg (u : ℝ) :
    2 + u ^ 2 ≤ Real.exp u + Real.exp (-u) := by
  suffices hpos : ∀ r : ℝ, 0 ≤ r → 2 + r ^ 2 ≤ Real.exp r + Real.exp (-r) by
    have hc := hpos |u| (abs_nonneg u)
    rw [sq_abs] at hc
    rcases le_total 0 u with h0 | h0
    · simpa only [abs_of_nonneg h0] using hc
    · simpa only [abs_of_nonpos h0, neg_neg, add_comm (Real.exp (-u))] using hc
  intro r hr
  let g : ℝ → ℝ := fun s => Real.exp s + Real.exp (-s) - 2 - s ^ 2
  let g' : ℝ → ℝ := fun s => Real.exp s - Real.exp (-s) - 2 * s
  have hdg' (s : ℝ) : HasDerivAt g' (Real.exp s + Real.exp (-s) - 2) s := by
    have h1 := ((Real.hasDerivAt_exp s).sub (((hasDerivAt_id s).neg).exp)).sub
      ((hasDerivAt_id s).const_mul 2)
    have heq : Real.exp s - Real.exp (-s) * -1 - 2 * 1 = Real.exp s + Real.exp (-s) - 2 := by ring
    exact heq ▸ h1
  have hdg'0 (s : ℝ) : 0 ≤ Real.exp s + Real.exp (-s) - 2 := by
    have h1 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp s = Real.exp (s / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have h3 : Real.exp (-s) = Real.exp (-(s / 2)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    nlinarith [sq_nonneg (Real.exp (s / 2) - Real.exp (-(s / 2)))]
  have hg'_mono : Monotone g' := monotone_of_deriv_nonneg (fun s => (hdg' s).differentiableAt)
    fun s => (hdg' s).deriv.symm ▸ hdg'0 s
  have hdg (s : ℝ) : HasDerivAt g (g' s) s := by
    have h1 := (((Real.hasDerivAt_exp s).add (((hasDerivAt_id s).neg).exp)).sub_const 2).sub
      (hasDerivAt_pow 2 s)
    have heq : Real.exp s + Real.exp (-s) * -1 - (2 : ℕ) * s ^ (2 - 1) = g' s := by
      dsimp [g']; ring
    exact heq ▸ h1
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdg s).continuousAt.continuousWithinAt)
      (fun s _ => (hdg s).differentiableAt.differentiableWithinAt)
      fun s hs => by
        rw [(hdg s).deriv]
        rw [interior_Ici] at hs
        simpa [g'] using hg'_mono hs.le
  have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  dsimp only [g] at h0; norm_num at h0; linarith

/-- A `c`-sub-Gaussian random variable on a probability space has variance at most `c`. -/
theorem HasSubgaussianMGF.variance_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c P) :
    variance X P ≤ (c : ℝ) := by
  have hmem : MemLp X 2 P := by simpa using h.memLp (2 : ℝ≥0)
  have hbound (t : ℝ) (ht : 0 < t) :
      ∫ ω, X ω ^ 2 ∂P ≤ 2 * (Real.exp ((c : ℝ) * t ^ 2 / 2) - 1) / t ^ 2 := by
    have hint1 : Integrable (fun ω => 1 + t ^ 2 * X ω ^ 2 / 2) P :=
      (integrable_const 1).add ((hmem.integrable_sq.const_mul (t ^ 2)).div_const 2)
    have hneg_int : Integrable (fun ω => Real.exp (-t * X ω)) P := h.integrable_exp_mul (-t)
    have hint2 : Integrable (fun ω => (Real.exp (t * X ω) + Real.exp (-t * X ω)) / 2) P :=
      ((h.integrable_exp_mul t).add hneg_int).div_const 2
    have hle := integral_mono hint1 hint2 fun ω => by
      have hc := two_add_sq_le_exp_add_exp_neg (t * X ω)
      rw [mul_pow, ← neg_mul] at hc; linarith
    rw [integral_add (integrable_const 1) ((hmem.integrable_sq.const_mul _).div_const 2),
      integral_const, integral_div, integral_const_mul, integral_div,
      integral_add (h.integrable_exp_mul t) hneg_int] at hle
    have hm1 : ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := h.mgf_le t
    have hm2 : ∫ ω, Real.exp (-t * X ω) ∂P ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      have h2 := h.mgf_le (-t)
      rw [mgf, neg_sq] at h2; exact h2
    simp only [probReal_univ, smul_eq_mul, mul_one] at hle
    rw [le_div_iff₀ (sq_pos_of_pos ht)]; linarith
  have hd : HasDerivAt (fun s : ℝ => Real.exp ((c : ℝ) * s / 2)) ((c : ℝ) / 2) 0 := by
    have h0 := (((hasDerivAt_id (0 : ℝ)).const_mul (c : ℝ)).div_const 2).exp
    have heq : Real.exp ((c : ℝ) * 0 / 2) * ((c : ℝ) * 1 / 2) = (c : ℝ) / 2 := by simp
    exact heq ▸ h0
  have htend : Filter.Tendsto (fun s : ℝ => 2 * (Real.exp ((c : ℝ) * s / 2) - 1) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c : ℝ)) := by
    have h2 := hd.tendsto_slope_zero_right.const_mul 2
    have hfn :
        (fun x : ℝ => 2 * (x⁻¹ • (Real.exp ((c : ℝ) * (0 + x) / 2) -
          Real.exp ((c : ℝ) * 0 / 2)))) =
        fun s : ℝ => 2 * (Real.exp ((c : ℝ) * s / 2) - 1) / s := by
      ext s; simp only [zero_add, mul_zero, zero_div, Real.exp_zero, smul_eq_mul]; ring
    rw [hfn, show 2 * ((c : ℝ) / 2) = (c : ℝ) by ring] at h2
    exact h2
  have hsq_tend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ ^ 2) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun _ => Set.mem_Ioi.mpr (by positivity))
    simpa using (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop
      (1 : ℝ) tendsto_natCast_atTop_atTop)).pow 2
  exact (variance_le_expectation_sq h.aestronglyMeasurable).trans
    (ge_of_tendsto (htend.comp hsq_tend)
      (Filter.Eventually.of_forall fun n => hbound (((n : ℝ) + 1)⁻¹) (by positivity)))

/-- Two-sided Chernoff tail bound `μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-t² / (2 * c))` from
`HasSubgaussianMGF X c μ`. -/
theorem HasSubgaussianMGF.measure_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have : IsFiniteMeasure μ := by simpa [integrable_const_iff] using h.integrable_exp_mul 0
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} :=
    fun ω hω => (Set.mem_union ω _ _).mpr (le_abs.mp (Set.mem_ofPred_eq.mp hω))
  linarith [(measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _),
    h.measure_ge_le ht, h.neg.measure_ge_le ht]

/-- Weighted sum of independent coordinatewise sub-Gaussian random variables on `Measure.pi μ`:
variance proxies add weighted by squared coefficients `w i ^ 2`. -/
theorem hasSubgaussianMGF_sum_mul_measurePi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ} {c : ι → ℝ≥0} (hf : ∀ i, HasSubgaussianMGF (f i) (c i) (μ i))
    (w : ι → ℝ) :
    HasSubgaussianMGF (fun x : ∀ i, α i => ∑ i, w i * f i (x i))
      (∑ i, NNReal.mk (w i ^ 2) (sq_nonneg (w i)) * c i) (Measure.pi μ) :=
  Cslib.ForMathlib.ProbabilityTheory.hasSubgaussianMGF_sum_emb_measurePi
    (Function.Embedding.refl ι) fun i => (hf i).const_mul (w i)

/-- Two-sided Chernoff tail bound for a weighted sum of independent coordinatewise sub-Gaussian
random variables on `Measure.pi μ`. -/
theorem measurePi_abs_sum_mul_ge_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ} {c : ι → ℝ≥0} (hf : ∀ i, HasSubgaussianMGF (f i) (c i) (μ i))
    (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x : ∀ i, α i | t ≤ |∑ i, w i * f i (x i)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, w i ^ 2 * (c i : ℝ))) := by
  have h := (hasSubgaussianMGF_sum_mul_measurePi hf w).measure_abs_ge_le ht
  simpa only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk] using h

end ProbabilityTheory

namespace Cslib.Probability

open ProbabilityTheory

/-- **Hoeffding's lemma for an empirical mean** [Hoeffding1963]: for `m > 0` independent samples
`S` from a probability measure `D` and a measurable `f` with values in `[0, 1]`, the deviation
`∫ f ∂D - (∑ i, f (S i)) / m` of the empirical mean is sub-Gaussian with variance proxy
`1 / (4 m)`. -/
theorem hasSubgaussianMGF_integral_sub_sum_div {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {f : Z → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) :
    HasSubgaussianMGF (fun S : Fin m → Z => ∫ z, f z ∂D - (∑ i, f (S i)) / m) (4 * m : ℝ≥0)⁻¹
      (Measure.pi fun _ => D) := by
  have hsum := (Cslib.ForMathlib.ProbabilityTheory.hasSubgaussianMGF_sum_integral_sub_emb_measurePi
    (μ := fun _ : Fin m => D) (Function.Embedding.refl (Fin m)) (f := fun _ => f) (a := fun _ => 0)
    (b := fun _ => 1) (fun _ => hf.aemeasurable) (fun _ => ae_of_all _ hf01)).const_mul
    (1 / (m : ℝ))
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  convert hsum using 2 with S
  · simp only [Function.Embedding.refl_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · change (4 * m : ℝ≥0)⁻¹ =
      NNReal.mk ((1 / (m : ℝ)) ^ 2) (sq_nonneg _) * ∑ _k : Fin m, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero,
      nnNorm_one]
    ext1
    push_cast [NNReal.coe_mk]
    field_simp
    ring

end Cslib.Probability
