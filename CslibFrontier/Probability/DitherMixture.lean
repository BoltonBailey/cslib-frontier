/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.ShiftMixture
import CslibFrontier.Probability.Divergence.HellingerDensity

/-!
# Gaussian traces drawn from a finite mixture: a Hellinger coupling bound

A trace is a vector of `d` samples. Under secret `b`, trace `j` is drawn as follows: an index `t`
is drawn from a declared law `μ` on a finite set `T`, the same under both secrets and independent
of the secret, and the trace is the component mean `M_b j t` plus Gaussian noise of variance `v`
in every sample, independent across samples. Index and noise are drawn afresh for every trace. The
law of one trace is the random-shift mixture of `Probability/ShiftMixture`,
`Cslib.Probability.gaussianMixture μ (M_b j) v`, and the law of `N` traces is the product of
these. Two instances of this model:
* **random shifts** (milestone 6 of #10769, as in `Probability/ShiftMixture`): `M_b j t` is the
  signal of secret `b` delayed by the shift `t`;
* **additive dither** (the `discrete_mixture` noise model of milestone 4b of #10769):
  `M_b j t = m_b j + D t`, a mean trace plus a dither vector `D t`. This credits the dither's
  exact discrete law, with no Gaussian approximation.

**Why Hellinger and not Kullback–Leibler.** For a coupling `π` of `μ` with itself (a law on
`T × T` whose two marginals are `μ`, `Cslib.Probability.IsWeightCoupling`), the two trace laws are
mixtures over `π` of Gaussians with means `M₀ t` and `M₁ t'`. Joint convexity of the KL
divergence then bounds the divergence by `E_π ‖M₀ t - M₁ t'‖² / (2 v)`. For additive dither,
both marginals of `π` have the same mean, so this is at least `‖m₀ - m₁‖² / (2 v)` (the second
moment is at least the squared mean), and the coupling bound for KL never improves on the
Gaussian floor of `Probability/Distinguishing`; this says nothing about the true divergence
between the mixtures, only about this route. The Hellinger affinity `B = ∫ √p √q` does better,
because it is jointly concave and the Gaussian affinity `exp (-‖Δ‖² / (8 v))` is bounded below by
`0` rather than growing without bound:
* per trace, `B ≥ ∑ π t t' · exp (-‖M₀ t - M₁ t'‖² / (8 v))` for every coupling `π`
  (pointwise Cauchy–Schwarz on the mixture densities, then
  `Cslib.Probability.integral_sqrt_prod_gaussianPDFReal_mul_sqrt`);
* affinities multiply over the independent traces and bound the advantage on the record
  (`Cslib.Probability.abs_measureReal_pi_withDensity_sub_le_of_affinity`, combining
  `Cslib.Probability.integral_sqrt_prod_mul_sqrt_prod` with the explicit-density Le Cam upper
  bound `Cslib.Probability.abs_measureReal_withDensity_sub_le`, `|P₀ A - P₁ A| ≤ √(1 - B²)`).

The result (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_coupling`): if trace
`j` has a coupling `π j` with `∑ π j t t' · (1 - exp (-‖M₀ j t - M₁ j t'‖² / (8 σ²))) ≤ h ≤ 1`,
every measurable test on `N` traces has advantage at most `√(1 - (1 - h)^(2N))`, and so at most
`√(2 N h)` (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_coupling`, which
also relaxes `1 - exp (-x)` to `min 1 x`). With rational weights, couplings, means and `σ²`, the
coupling checks and the per-trace cost bounds of the relaxed form are finitely many decidable
rational checks (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_rat`). The
coupling may differ from trace to trace.

**Never weaker than the floor.** The diagonal coupling `π t t = μ {t}` gives
`√(1 - exp (-N a² / (4 σ²)))` when the component means differ by at most `a` in Euclidean norm
for every index (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_diag`), which is
at most the bound `√(N a² / (4 σ²))` that
`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le` gives under the same hypothesis,
since `1 - exp (-x) ≤ x`.

**Where the dither helps, and where it does not.** A coupling that pairs `t` with a `t'` such that
`D t' = D t + m₀ - m₁` pays nothing on those pairs: for an `L`-level uniform dither with step equal
to the leakage `a`, the cyclic coupling costs only its one wrap-around pair, of mass `1/L`, so the
per-trace term is at most `1/L` instead of about `a² / (8 σ²)`
(`CslibFrontierTests/Probability/DitherMixture` has the instance). When the leakage is small
compared with the dither step, as after strong attenuation, this bound gains nothing over the
diagonal coupling: for a one-sample dither on a grid of step `δ` and leakage `|a| ≤ δ / 2`, every
pair has `|a + d - d'| ≥ |a|` (diagonal pairs exactly `|a|`, the others at least `δ - |a|`), and the
cost `1 - exp (-x² / (8 σ²))` of a pair increases with `|x|`, so no coupling does better than the
diagonal one, whose bound is the floor's up to `1 - exp (-x) ≤ x`. Gaining there needs the Fisher
information of the smoothed law `μ ∗ 𝓝(0, σ²)` (the stretch goal of milestone 3 of #10769), which is
not done here.

The tests are deterministic, non-adaptive tests on the whole record, as in
`Probability/Distinguishing`; the component means are fixed in advance.

## Main definitions

* `Cslib.Probability.IsWeightCoupling`: `π` is a coupling of finite weights `w` with themselves;
  decidable over `ℚ`, with the cast `Cslib.Probability.IsWeightCoupling.ratCast` to `ℝ`.

## Main results

* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_coupling`: the coupling bound.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_coupling`: its relaxed
  form `√(2 N h)`.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_rat`: the relaxed form with
  rational data.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_diag`: the diagonal coupling.
* `Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_sqrt`,
  `Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_of_diag`: the additive-dither
  corollaries.

## References

The proof uses, for explicit densities, two steps after
[A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], §2.4: the product rule
for the Hellinger affinity, property (iv), p. 83, and the upper bound of Le Cam's inequality,
Lemma 2.3, Eq. (2.17), p. 86 (see `Probability/Divergence/HellingerDensity`).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] {d N : ℕ}

/-! ### The affinity of one trace -/

omit [MeasurableSingletonClass T] in
/-- **Joint concavity of the affinity.** For every coupling `π` of `μ` with itself, the affinity
of the two mixture trace densities is at least the `π`-average of the Gaussian affinities. -/
private theorem sum_coupling_le_integral (μ : Measure T) (c₀ c₁ : T → Fin d → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {π : T → T → ℝ} (hπ0 : ∀ t t', 0 ≤ π t t')
    (hπ₁ : ∀ t, ∑ t', π t t' = μ.real {t}) (hπ₂ : ∀ t', ∑ t, π t t' = μ.real {t'}) :
    ∑ t, ∑ t', π t t' * Real.exp (-(∑ k, (c₀ t k - c₁ t' k) ^ 2) / (8 * v)) ≤
      ∫ x, √(mixDensity (fun t => μ.real {t}) c₀ v x) *
        √(mixDensity (fun t => μ.real {t}) c₁ v x) := by
  have hint (t t' : T) : Integrable fun x => √(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x) :=
    integrable_sqrt_mul_sqrt (gaussProd_nonneg _ _) (gaussProd_nonneg _ _)
      (integrable_gaussProd _ v) (integrable_gaussProd _ v)
  have hsum : Integrable fun x => ∑ t, ∑ t', π t t' *
      (√(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x)) :=
    integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => (hint t t').const_mul _
  calc ∑ t, ∑ t', π t t' * Real.exp (-(∑ k, (c₀ t k - c₁ t' k) ^ 2) / (8 * v))
      = ∫ x, ∑ t, ∑ t', π t t' * (√(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x)) := by
        rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ =>
          (hint t t').const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [integral_finsetSum _ fun t' _ => (hint t t').const_mul _]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [integral_const_mul]
        exact congrArg _ (integral_sqrt_prod_gaussianPDFReal_mul_sqrt _ _ hv).symm
    _ ≤ ∫ x, √(mixDensity (fun t => μ.real {t}) c₀ v x) *
          √(mixDensity (fun t => μ.real {t}) c₁ v x) := by
      refine integral_mono hsum (integrable_sqrt_mul_sqrt
        (mixDensity_nonneg (fun _ => measureReal_nonneg) c₀ v)
        (mixDensity_nonneg (fun _ => measureReal_nonneg) c₁ v)
        (integrable_mixDensity _ c₀ v) (integrable_mixDensity _ c₁ v)) fun x => ?_
      have key (t t' : T) : π t t' * (√(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x)) =
          √(π t t' * gaussProd (c₀ t) v x) * √(π t t' * gaussProd (c₁ t') v x) := by
        rw [Real.sqrt_mul (hπ0 t t'), Real.sqrt_mul (hπ0 t t')]
        linear_combination (-(√(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x))) *
          Real.mul_self_sqrt (hπ0 t t')
      have h₀ : ∑ p : T × T, π p.1 p.2 * gaussProd (c₀ p.1) v x =
          mixDensity (fun t => μ.real {t}) c₀ v x := by
        rw [Fintype.sum_prod_type, mixDensity]
        exact Finset.sum_congr rfl fun t _ => by
          dsimp only
          rw [← Finset.sum_mul, hπ₁]
      have h₁ : ∑ p : T × T, π p.1 p.2 * gaussProd (c₁ p.2) v x =
          mixDensity (fun t => μ.real {t}) c₁ v x := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, mixDensity]
        exact Finset.sum_congr rfl fun t' _ => by
          dsimp only
          rw [← Finset.sum_mul, hπ₂]
      simp only [key]
      rw [← h₀, ← h₁, ← Fintype.sum_prod_type (f := fun p : T × T =>
        √(π p.1 p.2 * gaussProd (c₀ p.1) v x) * √(π p.1 p.2 * gaussProd (c₁ p.2) v x))]
      exact Real.sum_sqrt_mul_sqrt_le _ (fun p => mul_nonneg (hπ0 _ _) (gaussProd_nonneg _ _ _))
        fun p => mul_nonneg (hπ0 _ _) (gaussProd_nonneg _ _ _)

/-! ### Couplings of finite weights -/

/-- `π` is a coupling of the finite weights `w` with themselves: `π ≥ 0`, and both marginals of
`π` are `w`. With `w t = μ {t}` for a probability measure `μ`, `π` is a law on `T × T` with both
marginals `μ`. -/
structure IsWeightCoupling {ι R : Type*} [Fintype ι] [AddCommMonoid R] [LE R] (w : ι → R)
    (π : ι → ι → R) : Prop where
  /-- The coupling is nonnegative. -/
  nonneg : ∀ t t', 0 ≤ π t t'
  /-- The first marginal is `w`. -/
  sum_right : ∀ t, ∑ t', π t t' = w t
  /-- The second marginal is `w`. -/
  sum_left : ∀ t', ∑ t, π t t' = w t'

theorem isWeightCoupling_iff {ι R : Type*} [Fintype ι] [AddCommMonoid R] [LE R] {w : ι → R}
    {π : ι → ι → R} : IsWeightCoupling w π ↔
      (∀ t t', 0 ≤ π t t') ∧ (∀ t, ∑ t', π t t' = w t) ∧ ∀ t', ∑ t, π t t' = w t' :=
  ⟨fun ⟨h0, h1, h2⟩ => ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ => ⟨h0, h1, h2⟩⟩

instance {ι R : Type*} [Fintype ι] [AddCommMonoid R] [LE R] [DecidableEq R] [DecidableLE R]
    (w : ι → R) (π : ι → ι → R) : Decidable (IsWeightCoupling w π) :=
  decidable_of_iff _ isWeightCoupling_iff.symm

/-- A rational coupling is a real coupling of the cast weights. -/
theorem IsWeightCoupling.ratCast {ι : Type*} [Fintype ι] {w : ι → ℚ} {π : ι → ι → ℚ}
    (hπ : IsWeightCoupling w π) :
    IsWeightCoupling (fun t => (w t : ℝ)) fun t t' => (π t t' : ℝ) :=
  ⟨fun t t' => by exact_mod_cast hπ.nonneg t t', fun t => by exact_mod_cast hπ.sum_right t,
    fun t' => by exact_mod_cast hπ.sum_left t'⟩

/-! ### Every test: the coupling bound -/

/-- **The coupling bound for Gaussian mixtures.** Let `N` independent traces be drawn as follows:
trace `j` under secret `b` is the component mean `M_b j t`, with the index `t` of law `μ`
(fresh per trace, the same under both secrets), plus Gaussian noise of variance `v ≥ σsq > 0` in
every sample. Let `π j` be a coupling of `μ` with itself for every trace `j`. If under every
trace `∑ π j t t' · (1 - exp (-‖M₀ j t - M₁ j t'‖² / (8 σsq))) ≤ h ≤ 1`, every measurable test
on the record distinguishes the secrets with advantage at most `√(1 - (1 - h)^(2N))`. -/
theorem abs_measureReal_pi_gaussianMixture_sub_le_of_coupling (μ : Measure T)
    [IsProbabilityMeasure μ] {M₀ M₁ : Fin N → T → Fin d → ℝ} {σsq h : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v) {π : Fin N → T → T → ℝ}
    (hπ : ∀ j, IsWeightCoupling (fun t => μ.real {t}) (π j))
    (hh : ∀ j, ∑ t, ∑ t', π j t t' *
      (1 - Real.exp (-(∑ k, (M₀ j t k - M₁ j t' k) ^ 2) / (8 * σsq))) ≤ h)
    (hh1 : h ≤ 1) {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (M₀ j) v).real A -
        (Measure.pi fun j => gaussianMixture μ (M₁ j) v).real A| ≤
      √(1 - (1 - h) ^ (2 * N)) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp only [NNReal.coe_zero] at hv
    linarith
  rw [pi_gaussianMixture_eq_withDensity (fun _ => μ) M₀ hv0,
    pi_gaussianMixture_eq_withDensity (fun _ => μ) M₁ hv0,
    volume_pi]
  -- per trace, the affinity is at least `1 - h`
  have hB (j : Fin N) :
      1 - h ≤ ∫ x, √(mixDensity (fun t => μ.real {t}) (M₀ j) v x) *
        √(mixDensity (fun t => μ.real {t}) (M₁ j) v x) := by
    refine le_trans ?_ (sum_coupling_le_integral μ _ _ hv0 (hπ j).nonneg (hπ j).sum_right
      (hπ j).sum_left)
    have hπ1 : ∑ t, ∑ t', π j t t' = 1 := by
      simp only [(hπ j).sum_right, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    have hj := hh j
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hπ1] at hj
    refine (by linarith : 1 - h ≤ _).trans (Finset.sum_le_sum fun t _ =>
      Finset.sum_le_sum fun t' _ => mul_le_mul_of_nonneg_left ?_ ((hπ j).nonneg t t'))
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      (by linarith)
  exact abs_measureReal_pi_withDensity_sub_le_of_affinity
    (q := fun x j => mixDensity (fun t => μ.real {t}) (cond x (M₁ j) (M₀ j)) v)
    (fun _ _ z => mixDensity_nonneg (fun _ => measureReal_nonneg) _ _ z)
    (fun _ _ => integrable_mixDensity _ _ _)
    (fun _ _ => integral_mixDensity (by simp) _ hv0) hh1 hB hA

/-- `1 - exp (-x / c) ≤ min 1 (x / c)`. -/
private theorem one_sub_exp_neg_div_le_min (x c : ℝ) :
    1 - Real.exp (-x / c) ≤ min 1 (x / c) := by
  rw [neg_div]
  exact le_min (by linarith [Real.exp_pos (-(x / c))])
    (by linarith [Real.add_one_le_exp (-(x / c))])

/-- **The coupling bound, relaxed.** In the setting of
`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_coupling`, if under every trace
`∑ π j t t' · min 1 (‖M₀ j t - M₁ j t'‖² / (8 σsq)) ≤ h`, every measurable test on the record has
advantage at most `√(2 N h)`. -/
theorem abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_coupling (μ : Measure T)
    [IsProbabilityMeasure μ] {M₀ M₁ : Fin N → T → Fin d → ℝ} {σsq h : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v) {π : Fin N → T → T → ℝ}
    (hπ : ∀ j, IsWeightCoupling (fun t => μ.real {t}) (π j))
    (hh : ∀ j, ∑ t, ∑ t', π j t t' * min 1 ((∑ k, (M₀ j t k - M₁ j t' k) ^ 2) / (8 * σsq)) ≤ h)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (M₀ j) v).real A -
        (Measure.pi fun j => gaussianMixture μ (M₁ j) v).real A| ≤
      √(2 * N * h) := by
  have hle (j : Fin N) : ∑ t, ∑ t', π j t t' *
      (1 - Real.exp (-(∑ k, (M₀ j t k - M₁ j t' k) ^ 2) / (8 * σsq))) ≤ min h 1 := by
    have hπ1 : ∑ t, ∑ t', π j t t' = 1 := by
      simp only [(hπ j).sum_right, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    have hterm (t t' : T) := one_sub_exp_neg_div_le_min
      (∑ k, (M₀ j t k - M₁ j t' k) ^ 2) (8 * σsq)
    refine le_min ((Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left (hterm t t') ((hπ j).nonneg t t')).trans (hh j)) ?_
    refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left ((hterm t t').trans (min_le_left _ _))
        ((hπ j).nonneg t t')).trans ?_
    simp only [mul_one, hπ1, le_refl]
  refine (abs_measureReal_pi_gaussianMixture_sub_le_of_coupling μ hσ hv hπ hle
    (min_le_right _ _) hA).trans (Real.sqrt_le_sqrt ?_)
  have hb := one_add_mul_le_pow (a := -min h 1) (by linarith [min_le_right h 1]) (2 * N)
  rw [← sub_eq_add_neg] at hb
  push_cast at hb
  have : (2 * N : ℝ) * min h 1 ≤ 2 * N * h :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  linarith

/-- **The relaxed bound with rational data.** Let the weights `w = μ {·}`, the couplings `π j`,
the component means, `σsq` and `h` be rational. In the setting of
`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_coupling`, every measurable
test has advantage at most `√(2 N h)`. The coupling checks `hπ`, the positivity `hσ` and the
per-trace cost bounds `hh` are decidable rational checks; the caller still supplies `hμ`, which
relates the real-valued law `μ` to `w`, the real variance bound `hv`, and the measurability of the
test `hA`. -/
theorem abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_rat (μ : Measure T)
    [IsProbabilityMeasure μ] {w : T → ℚ} (hμ : ∀ t, μ.real {t} = w t) {π : Fin N → T → T → ℚ}
    (hπ : ∀ j, IsWeightCoupling w (π j)) {M₀ M₁ : Fin N → T → Fin d → ℚ} {σsq h : ℚ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : (σsq : ℝ) ≤ v)
    (hh : ∀ j, ∑ t, ∑ t', π j t t' * min 1 ((∑ k, (M₀ j t k - M₁ j t' k) ^ 2) / (8 * σsq)) ≤ h)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (fun t k => (M₀ j t k : ℝ)) v).real A -
        (Measure.pi fun j => gaussianMixture μ (fun t k => (M₁ j t k : ℝ)) v).real A| ≤
      √(2 * N * (h : ℝ)) := by
  have hw : (fun t => μ.real {t}) = fun t => (w t : ℝ) := funext hμ
  exact abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_coupling μ
    (π := fun j t t' => (π j t t' : ℝ)) (by exact_mod_cast hσ) hv
    (fun j => hw ▸ (hπ j).ratCast) (fun j => by exact_mod_cast hh j) hA

/-! ### The diagonal coupling -/

/-- **The diagonal coupling.** In the setting of
`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_coupling`, if under every index
`t` the component means of each trace differ by at most `|a|` in Euclidean norm, every measurable
test has advantage at most `√(1 - exp (-(N a² / (4 σsq))))`, whatever the mixing law. Under the
same hypothesis `Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le` gives
`√(N a² / (4 σsq))`, which is never smaller, since `1 - exp (-x) ≤ x`. -/
theorem abs_measureReal_pi_gaussianMixture_sub_le_of_diag (μ : Measure T) [IsProbabilityMeasure μ]
    {M₀ M₁ : Fin N → T → Fin d → ℝ} {a σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hs : ∀ j t, ∑ k, (M₀ j t k - M₁ j t k) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (M₀ j) v).real A -
        (Measure.pi fun j => gaussianMixture μ (M₁ j) v).real A| ≤
      √(1 - Real.exp (-(N * a ^ 2 / (4 * σsq)))) := by
  classical
  have hdiag : IsWeightCoupling (fun t => μ.real {t})
      fun t t' => if t = t' then μ.real {t} else 0 :=
    ⟨fun t t' => by split_ifs <;> simp [measureReal_nonneg], fun t => by simp,
      fun t' => by simp⟩
  refine (abs_measureReal_pi_gaussianMixture_sub_le_of_coupling μ hσ hv (fun _ => hdiag)
    (h := 1 - Real.exp (-a ^ 2 / (8 * σsq))) (fun j => ?_)
    (by linarith [Real.exp_pos (-a ^ 2 / (8 * σsq))]) hA).trans_eq ?_
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    calc ∑ t, μ.real {t} * (1 - Real.exp (-(∑ k, (M₀ j t k - M₁ j t k) ^ 2) / (8 * σsq)))
        ≤ ∑ t, μ.real {t} * (1 - Real.exp (-a ^ 2 / (8 * σsq))) := by
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          rw [sub_le_sub_iff_left, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (hs j t) (by positivity)
      _ = 1 - Real.exp (-a ^ 2 / (8 * σsq)) := by
          rw [← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ,
            one_mul]
  · rw [sub_sub_cancel, ← Real.exp_natCast_mul]
    congr 3
    push_cast
    field_simp
    ring

/-! ### Additive dither -/

/-- **The `discrete_mixture` bound, relaxed.** Let trace `j` under secret `b` be the mean trace
`m_b j`, plus a dither `D t` with `t` of law `μ`, plus Gaussian noise of variance `v ≥ σsq > 0` in
every sample. If trace `j` has a coupling `π j` of `μ` with itself and
`∑ π j t t' · min 1 (‖m₀ j + D t - m₁ j - D t'‖² / (8 σsq)) ≤ h`, every measurable test on the
record has advantage at most `√(2 N h)`. A corollary of
`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_coupling`. -/
theorem abs_measureReal_pi_ditherMixture_sub_le_sqrt (μ : Measure T) [IsProbabilityMeasure μ]
    (D : T → Fin d → ℝ) {m₀ m₁ : Fin N → Fin d → ℝ} {σsq h : ℝ} {v : ℝ≥0} (hσ : 0 < σsq)
    (hv : σsq ≤ v) {π : Fin N → T → T → ℝ}
    (hπ : ∀ j, IsWeightCoupling (fun t => μ.real {t}) (π j))
    (hh : ∀ j, ∑ t, ∑ t', π j t t' *
      min 1 ((∑ k, (m₀ j k + D t k - (m₁ j k + D t' k)) ^ 2) / (8 * σsq)) ≤ h)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (fun t k => m₀ j k + D t k) v).real A -
        (Measure.pi fun j => gaussianMixture μ (fun t k => m₁ j k + D t k) v).real A| ≤
      √(2 * N * h) :=
  abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_coupling μ hσ hv hπ hh hA

/-- **The diagonal coupling for additive dither.** In the setting of
`Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_sqrt`, if the mean traces differ by at
most `|a|` in Euclidean norm, every measurable test has advantage at most
`√(1 - exp (-(N a² / (4 σsq))))`, whatever the dither law. A corollary of
`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le_of_diag`. -/
theorem abs_measureReal_pi_ditherMixture_sub_le_of_diag (μ : Measure T) [IsProbabilityMeasure μ]
    (D : T → Fin d → ℝ) {m₀ m₁ : Fin N → Fin d → ℝ} {a σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hs : ∀ j, ∑ k, (m₀ j k - m₁ j k) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (fun t k => m₀ j k + D t k) v).real A -
        (Measure.pi fun j => gaussianMixture μ (fun t k => m₁ j k + D t k) v).real A| ≤
      √(1 - Real.exp (-(N * a ^ 2 / (4 * σsq)))) :=
  abs_measureReal_pi_gaussianMixture_sub_le_of_diag μ hσ hv
    (fun j t => by simpa only [add_sub_add_right_eq_sub] using hs j) hA

end Cslib.Probability
