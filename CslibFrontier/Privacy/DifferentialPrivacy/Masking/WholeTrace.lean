/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.ShiftMixture
public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
import CslibFrontier.Privacy.DifferentialPrivacy.Gaussian

/-!
# Whole-trace χ² bounds for masked Gaussian traces

This file bounds the χ² divergence and resulting pairwise closeness of **whole masked Gaussian
traces** at once, with a per-trace cost that depends on the trace geometry only through the
Euclidean radius `R` of the noiseless trace's deviation from its mean.

**Setting.** Under secret `s` the noiseless trace is `L w` with randomness `w` of law `p`
(`p'` under `s'`), and the noise is Gaussian of variance `v ≥ σsq > 0` in every sample, so a trace
has the mixture density `P = ∑ w, p w φ_{L w}` (`Cslib.Probability.mixDensity`). Hypotheses: every
`L w` is within `R` (Euclidean norm) of its mixture's mean `m`, and the means of two secrets are
equal (or, for the residual form, within `ε`).

**The bound.** With `r = R² / σsq`,
`χ²(P ‖ P') = ∫ (P - P')² / P' ≤ 2 exp (r / 2) (cosh r - 1)` (`Cslib.Probability.wholeTraceCost`,
about `r²` for small `r`). The proof:
* Completing the square (`Cslib.Probability.gaussProd_mul_div`),
  `∫ φ_a φ_b / φ_c = exp (⟨a - c, b - c⟩ / v)`, so against the Gaussian `φ_{m'}` at the mean of
  `P'`, `∫ (P - P')² / φ_{m'}` is `E exp t - 2 E' exp t + E'' exp t` over independent pairs of
  centres, `t = ⟨D, D'⟩ / v`.
* Every `|t| ≤ r`, and the chord of `exp` on `[-r, r]` gives `exp t ≤ cosh r + t sinh r / r`;
  since the centres are centred, the linear term averages to zero and each square term is at most
  `cosh r`. The mixed term is at least `1` (`1 + t ≤ exp t`).
* By Jensen's inequality, `P' ≥ exp (-r / 2) φ_{m'}`, which costs the factor `exp (r / 2)`.
  Jensen gives more: `P' ≥ exp (-V / (2 v)) φ_{m'}` for any bound `V` on the variance of the
  centres of `P'` (`R²` is always one), and the cost `Cslib.Probability.residualCostVariance` uses
  `V` in this factor.
With a residual mean leakage `‖m - m'‖ ≤ ε` the first square term is at most
`cosh ρ + (ε² / σsq) exp ρ`, `ρ = (R + ε)² / σsq` (`Cslib.Probability.residualCost`), which is
first order in `ε² / σsq`, as for an unmasked mean difference.

`N` independent traces are then `(N c + log (1 / δ), δ)`-pairwise close
(`Cslib.Privacy.PairwiseClose`) through the Rényi order-2 moment `∫ P² / P' = 1 + χ² ≤ exp χ²`
(`Cslib.Probability.pairwiseClose_pi_gaussianMixture_wholeTrace`,
`Cslib.Probability.pairwiseClose_pi_gaussianMixture_residual`) and
`Cslib.Privacy.withDensity_pi_le_of_lintegral_sq_div_le`.

**Components.** When a trace is a sum of finitely many leakage components whose single marginals
are secret-independent and whose `i`-th component stays within `A i` of its mean, the whole trace
has a secret-independent mean and radius `R = ∑ i, |A i|`
(`Cslib.Probability.pairwiseClose_pi_gaussianMixture_components_wholeTrace`). At fixed total radius
`R`, `wholeTraceCost R σsq` does not depend on the number of components; under per-component bounds
`A i` with `m` equal components of bound `A`, `R = m A` gives `≈ m⁴ A⁴ / σsq²` in the
small-total-SNR regime `m² A² ≪ σsq` (and grows super-exponentially once `m² A² / σsq` is large).
Only the secret-independence of the means is used, so the whole-trace bound also covers views whose
single marginals depend on the secret while the mean trace does not.

The statements and proofs are ours.

## Main definitions

* `Cslib.Probability.mixMean`: the mean of the centres of a finite mixture.
* `Cslib.Probability.wholeTraceCost`, `Cslib.Probability.residualCost`: the per-trace costs.
* `Cslib.Probability.residualCostVariance`: the residual cost with a variance bound in the Jensen
  factor.

## Main results

* `Cslib.Probability.integral_sq_sub_div_mixDensity_le_wholeTraceCost`: one trace, χ².
* `Cslib.Probability.integral_sq_sub_div_mixDensity_le`: one trace with a residual mean leakage.
* `Cslib.Probability.integral_sq_sub_div_mixDensity_le_variance`,
  `Cslib.Probability.abs_measureReal_pi_gaussianMixture_residual_sub_le_variance`,
  `Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le_variance`: the same with
  any bound `V` on the variance of the reference centres in the Jensen factor. The forms without
  `_variance` are the case `V = R²`.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_wholeTrace`,
  `Cslib.Probability.pairwiseClose_pi_gaussianMixture_residual`: `N` traces.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_components_wholeTrace`: finite component
  hypotheses with the whole-trace cost.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_residual_sub_le`: the distinguishing
  advantage of `N` traces, at most `√(exp (N · residualCost R ε σsq) - 1) / 2` (χ² of the record,
  then `Cslib.Privacy.abs_measureReal_sub_le_of_lintegral_sq_le`); every trace may have its own
  mixing law, for example a fixed key with a public input per trace.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le`: the same for leakage
  components that are exact (secret-independent marginals) or quantified (marginals within total
  variation `τ i`), with `R ≥ ∑ i, |A i|` and mean shift `ε ≥ ∑ i, 2 |Z i| τ i`; trace `j` is
  taken under its own secret `s j` against `s' j`.
* `Cslib.Probability.sum_sq_mean_sub_le_of_tv`: the means of a sum of components whose weights
  are within total variation `τ i` differ by at most `∑ i, 2 |Z i| τ i`;
  `Cslib.Probability.sum_sq_mixMean_components_sub_le` is the per-record form.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

/-! ### Three inequalities on finite sums -/

section Sums

/-- **The chord of `exp` on `[-ρ, ρ]`**: `2 ρ exp t ≤ (ρ + t) exp ρ + (ρ - t) exp (-ρ)` for
`|t| ≤ ρ`. -/
theorem two_mul_exp_le {t ρ : ℝ} (ht : |t| ≤ ρ) :
    2 * ρ * exp t ≤ (ρ + t) * exp ρ + (ρ - t) * exp (-ρ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rcases ((abs_nonneg t).trans ht).eq_or_lt with h0 | h0
  · have : t = 0 := by linarith
    subst this
    rw [← h0]
    simp
  have hab : (ρ + t) / (2 * ρ) + (ρ - t) / (2 * ρ) = 1 := by
    rw [← add_div, show ρ + t + (ρ - t) = 2 * ρ by ring, div_self (by positivity)]
  have h := convexOn_exp.2 (Set.mem_univ ρ) (Set.mem_univ (-ρ))
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith)) hab
  rw [show ((ρ + t) / (2 * ρ)) • ρ + ((ρ - t) / (2 * ρ)) • -ρ = t by
    simp only [smul_eq_mul, mul_neg, ← sub_eq_add_neg, div_mul_eq_mul_div, ← sub_div,
      show (ρ + t) * ρ - (ρ - t) * ρ = 2 * ρ * t by ring,
      mul_div_cancel_left₀ t (show 2 * ρ ≠ 0 by positivity)]] at h
  simp only [smul_eq_mul] at h
  have hmul := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * ρ)
  rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by positivity),
    mul_div_cancel₀ _ (by positivity)] at hmul

/-- **Averages of `exp` over a bounded range.** If weights `a` of total mass `1` average `t` to at
most `τ ≥ 0` and every `|t i| ≤ ρ`, the average of `exp t` is at most `cosh ρ + τ exp ρ`: by the
chord bound, and `exp ρ - exp (-ρ) ≤ 2 ρ exp ρ`. -/
private theorem sum_mul_exp_le {κ : Type*} [Fintype κ] {a t : κ → ℝ} {ρ τ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) (ht : ∀ i, |t i| ≤ ρ) (hτ : ∑ i, a i * t i ≤ τ)
    (hτ0 : 0 ≤ τ) :
    ∑ i, a i * exp (t i) ≤ cosh ρ + τ * exp ρ := by
  obtain ⟨i₀, -⟩ : (univ : Finset κ).Nonempty :=
    Finset.ne_empty_iff_nonempty.1 fun h => by simp [h] at h1
  rcases ((abs_nonneg (t i₀)).trans (ht i₀)).eq_or_lt with h0 | h0
  · have ht0 (i : κ) : t i = 0 := abs_nonpos_iff.1 (h0 ▸ ht i)
    simp only [ht0, exp_zero, mul_one, h1, ← h0, cosh_zero]
    linarith
  have hchord : 2 * ρ * ∑ i, a i * exp (t i) ≤ ρ * (exp ρ + exp (-ρ)) +
      (∑ i, a i * t i) * (exp ρ - exp (-ρ)) := by
    rw [mul_sum]
    calc ∑ i, 2 * ρ * (a i * exp (t i))
        ≤ ∑ i, a i * ((ρ + t i) * exp ρ + (ρ - t i) * exp (-ρ)) := sum_le_sum fun i _ => by
          nlinarith [mul_le_mul_of_nonneg_left (two_mul_exp_le (ht i)) (ha i)]
      _ = _ := by
          simp only [mul_add, mul_sub, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib,
            ← sum_mul, ← mul_assoc, h1]
          ring
  have hsub : 0 ≤ exp ρ - exp (-ρ) := by linarith [exp_le_exp.2 (show -ρ ≤ ρ by linarith)]
  have hgap : exp ρ - exp (-ρ) ≤ 2 * ρ * exp ρ := by
    have he : exp (-ρ) = exp (-2 * ρ) * exp ρ := by rw [← exp_add, show -2 * ρ + ρ = -ρ by ring]
    nlinarith [add_one_le_exp (-2 * ρ), exp_pos ρ]
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2 * ρ)
  rw [cosh_eq]
  nlinarith [mul_le_mul_of_nonneg_right hτ hsub, mul_le_mul_of_nonneg_left hgap hτ0]

variable {κ : Type*} [Fintype κ]

/-- The Cauchy–Schwarz inequality with bounds on the squared norms: `|⟨a, b⟩| ≤ A B`. -/
theorem abs_sum_mul_le {a b : κ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ k, a k ^ 2 ≤ A ^ 2) (hb : ∑ k, b k ^ 2 ≤ B ^ 2) : |∑ k, a k * b k| ≤ A * B := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ a b
  have h0b : 0 ≤ ∑ k, b k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le.2 (abs_le_of_sq_le_sq' ?_ (mul_nonneg hA hB))
  calc (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * ∑ k, b k ^ 2 := hcs
    _ ≤ A ^ 2 * B ^ 2 := mul_le_mul ha hb h0b (sq_nonneg A)
    _ = (A * B) ^ 2 := by ring

/-- The triangle inequality with bounds on the squared norms: `‖a + b‖ ≤ A + B`. -/
private theorem sum_sq_add_le {a b : κ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ k, a k ^ 2 ≤ A ^ 2) (hb : ∑ k, b k ^ 2 ≤ B ^ 2) :
    ∑ k, (a k + b k) ^ 2 ≤ (A + B) ^ 2 := by
  have hab := (abs_le.1 (abs_sum_mul_le hA hB ha hb)).2
  have e : ∑ k, (a k + b k) ^ 2 = ∑ k, a k ^ 2 + 2 * ∑ k, a k * b k + ∑ k, b k ^ 2 := by
    simp only [add_sq, sum_add_distrib, mul_sum, mul_assoc]
  rw [e]
  nlinarith

/-- The triangle inequality for finitely many vectors: `‖∑ i, a i‖ ≤ ∑ i, |A i|`. -/
private theorem sum_sq_sum_le {ι : Type*} (s : Finset ι) (a : ι → κ → ℝ) (A : ι → ℝ)
    (ha : ∀ i, ∑ k, a i k ^ 2 ≤ A i ^ 2) :
    ∑ k, (∑ i ∈ s, a i k) ^ 2 ≤ (∑ i ∈ s, |A i|) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact sum_sq_add_le (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      ((ha i).trans_eq (sq_abs _).symm) ih

/-- **Mean shift from per-component total variation.** A vector is a sum of finitely many
components indexed by `ι`, component `i` taking the value `ℓ i u` with weight `ν i u` (or `ν' i u`),
both of total mass `1`. If every `ℓ i u` is within `Z i` (Euclidean norm) of a centre `c i` and the
weights of component `i` are within total variation `τ i` (`∑ u, |ν i u - ν' i u| ≤ 2 τ i`), the
two means are within `∑ i, 2 |Z i| τ i`: centring at `c i` does not change the difference of the
means of component `i`, which is then at most `∑ u, |ν i u - ν' i u| |Z i|`, and the triangle
inequality sums the components. -/
theorem sum_sq_mean_sub_le_of_tv {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, Fintype (U i)]
    {ν ν' : ∀ i, U i → ℝ} {ℓ : ∀ i, U i → κ → ℝ} {c : ι → κ → ℝ} {Z τ : ι → ℝ}
    (hν : ∀ i, ∑ u, ν i u = 1) (hν' : ∀ i, ∑ u, ν' i u = 1)
    (hZ : ∀ i u, ∑ k, (ℓ i u k - c i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ i, ∑ u, |ν i u - ν' i u| ≤ 2 * τ i) :
    ∑ k, (∑ i, ∑ u, ν i u * ℓ i u k - ∑ i, ∑ u, ν' i u * ℓ i u k) ^ 2 ≤
      (∑ i, 2 * |Z i| * τ i) ^ 2 := by
  have hτ0 (i : ι) : 0 ≤ τ i := by
    linarith [hτ i, sum_nonneg fun u (_ : u ∈ univ) => abs_nonneg (ν i u - ν' i u)]
  -- the mean shift of component `i`, centred at `c i`
  have hdiff (k : κ) : ∑ i, ∑ u, ν i u * ℓ i u k - ∑ i, ∑ u, ν' i u * ℓ i u k =
      ∑ i, ∑ u, (ν i u - ν' i u) * (ℓ i u k - c i k) := by
    rw [← sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : ∑ u, ν i u * c i k - ∑ u, ν' i u * c i k = 0 := by
      rw [← sum_mul, ← sum_mul, hν, hν', sub_self]
    simp only [mul_sub, sub_mul, sum_sub_distrib]
    linarith
  simp only [hdiff]
  have hcomp (i : ι) : ∑ k, (∑ u, (ν i u - ν' i u) * (ℓ i u k - c i k)) ^ 2 ≤
      (2 * |Z i| * τ i) ^ 2 := by
    refine (sum_sq_sum_le univ (fun u k => (ν i u - ν' i u) * (ℓ i u k - c i k))
      (fun u => |ν i u - ν' i u| * |Z i|) fun u => ?_).trans ?_
    · calc ∑ k, ((ν i u - ν' i u) * (ℓ i u k - c i k)) ^ 2
          = (ν i u - ν' i u) ^ 2 * ∑ k, (ℓ i u k - c i k) ^ 2 := by
            rw [mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (ν i u - ν' i u) ^ 2 * Z i ^ 2 :=
            mul_le_mul_of_nonneg_left (hZ i u) (sq_nonneg _)
        _ = (|ν i u - ν' i u| * |Z i|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    · refine pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) ?_ 2
      simp only [abs_mul, abs_abs, ← sum_mul]
      nlinarith [hτ i, abs_nonneg (Z i), sum_nonneg fun u (_ : u ∈ univ) =>
        abs_nonneg (ν i u - ν' i u)]
  refine (sum_sq_sum_le univ (fun i k => ∑ u, (ν i u - ν' i u) * (ℓ i u k - c i k))
    (fun i => 2 * |Z i| * τ i) hcomp).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hτ0 i))

end Sums

/-! ### Gaussian mixtures -/

section Mixture

variable {W W' : Type*} [Fintype W] [Fintype W'] {d : ℕ}

/-- The mean `∑ w, p w * L w` of the centres of a mixture (sample `k`). -/
@[expose] noncomputable def mixMean (p : W → ℝ) (L : W → Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ w, p w * L w k

/-- `φ_P φ_{P'} / φ_c` as a mixture of Gaussians, by completing the square in every term. -/
private theorem mixDensity_mul_div_eq {ι : Type*} [Fintype ι] (p : W → ℝ) (q : W' → ℝ)
    (L : W → ι → ℝ) (L' : W' → ι → ℝ) (c : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ι → ℝ) :
    mixDensity p L v y * mixDensity q L' v y / gaussProd c v y =
      ∑ w, ∑ w', p w * q w' * (exp ((∑ k, (L w k - c k) * (L' w' k - c k)) / v) *
        gaussProd (L w + L' w' - c) v y) := by
  rw [mixDensity, mixDensity, sum_mul, sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_sum, sum_div]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [← gaussProd_mul_div _ _ _ hv]
  ring

/-- `φ_P φ_{P'} / φ_c` is integrable (`mixDensity_mul_div_eq`). -/
theorem integrable_mixDensity_mul_div {ι : Type*} [Fintype ι] (p : W → ℝ) (q : W' → ℝ)
    (L : W → ι → ℝ) (L' : W' → ι → ℝ) (c : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable fun y => mixDensity p L v y * mixDensity q L' v y / gaussProd c v y := by
  simp only [mixDensity_mul_div_eq p q L L' c hv]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    ((integrable_gaussProd _ _).const_mul _).const_mul _

/-- **The cross moment of two mixtures** against a Gaussian reference:
`∫ φ_P φ_{P'} / φ_c = E exp (⟨L - c, L' - c⟩ / v)` over independent centres. -/
theorem integral_mixDensity_mul_div {ι : Type*} [Fintype ι] (p : W → ℝ) (q : W' → ℝ)
    (L : W → ι → ℝ) (L' : W' → ι → ℝ) (c : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y, mixDensity p L v y * mixDensity q L' v y / gaussProd c v y =
      ∑ w, ∑ w', p w * q w' * exp ((∑ k, (L w k - c k) * (L' w' k - c k)) / v) := by
  simp only [mixDensity_mul_div_eq p q L L' c hv]
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    ((integrable_gaussProd _ _).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_finsetSum _ fun _ _ => ((integrable_gaussProd _ _).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [integral_const_mul, integral_const_mul, integral_gaussProd _ hv, mul_one]

/-- The weighted mean square distance to a point is the square distance to the mean plus the
weighted variance. -/
theorem sum_mul_sq_sub {p : W → ℝ} (hp1 : ∑ w, p w = 1) (a : W → ℝ) (x : ℝ) :
    ∑ w, p w * (x - a w) ^ 2 =
      (x - ∑ w, p w * a w) ^ 2 + ∑ w, p w * (a w - ∑ w', p w' * a w') ^ 2 := by
  set m := ∑ w, p w * a w
  have h : ∑ w, (p w * (x - a w) ^ 2 - p w * (a w - m) ^ 2) =
      ∑ w, ((x ^ 2 - m ^ 2) * p w - 2 * (x - m) * (p w * a w)) :=
    Finset.sum_congr rfl fun w _ => by ring
  simp only [sum_sub_distrib, ← mul_sum, hp1] at h
  linear_combination h

/-- **The geometric-mean lower bound, variance form.** By Jensen's inequality for `exp`, a
mixture whose centres have weighted mean square distance at most `V` from their mean `m` has
density at least `exp (-V / (2 v)) φ_m`. -/
private theorem le_mixDensity_of_variance {p : W → ℝ} (hp : ∀ w, 0 ≤ p w)
    (hp1 : ∑ w, p w = 1) {L : W → Fin d → ℝ} {V : ℝ}
    (hV : ∑ w, p w * ∑ k, (L w k - mixMean p L k) ^ 2 ≤ V) (v : ℝ≥0) (y : Fin d → ℝ) :
    exp (-V / (2 * v)) * gaussProd (mixMean p L) v y ≤ mixDensity p L v y := by
  set K := (√(2 * π * v))⁻¹ ^ Fintype.card (Fin d)
  set u : W → ℝ := fun w => -(∑ k, (y k - L w k) ^ 2) / (2 * v)
  have hJ := convexOn_exp.map_sum_le (t := univ) (w := p) (p := u) (fun w _ => hp w) hp1
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hsum : ∑ w, p w * ∑ k, (y k - L w k) ^ 2 =
      ∑ k, (y k - mixMean p L k) ^ 2 + ∑ w, p w * ∑ k, (L w k - mixMean p L k) ^ 2 := by
    simp only [mul_sum]
    rw [sum_comm, sum_comm (f := fun w k => p w * (L w k - mixMean p L k) ^ 2),
      ← sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => sum_mul_sq_sub hp1 (fun w => L w k) (y k)
  have hu : -(∑ k, (y k - mixMean p L k) ^ 2 + V) / (2 * v) ≤ ∑ w, p w * u w := by
    rw [show ∑ w, p w * u w = -(∑ w, p w * ∑ k, (y k - L w k) ^ 2) / (2 * v) by
      simp only [u, neg_div, mul_neg, sum_neg_distrib, sum_div, mul_div_assoc], hsum]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  simp only [mixDensity, gaussProd_eq]
  calc exp (-V / (2 * v)) * (K * exp (-(∑ k, (y k - mixMean p L k) ^ 2) / (2 * v)))
      = K * exp (-(∑ k, (y k - mixMean p L k) ^ 2 + V) / (2 * v)) := by
        rw [mul_left_comm, ← exp_add]
        congr 2
        ring
    _ ≤ K * ∑ w, p w * exp (u w) :=
        mul_le_mul_of_nonneg_left ((exp_le_exp.2 hu).trans hJ) (by positivity)
    _ = ∑ w, p w * (K * exp (-(∑ k, (y k - L w k) ^ 2) / (2 * v))) := by
        rw [mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring

/-- Centres within `R` of their mean have weighted mean square distance at most `R²`. -/
private theorem sum_mul_sum_sq_le {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    {L : W → Fin d → ℝ} {R : ℝ} (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2) :
    ∑ w, p w * ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2 :=
  (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR w) (hp w)).trans_eq
    (by rw [← sum_mul, hp1, one_mul])

/-- A mixture with positive variance has strictly positive density
(`le_mixDensity_of_variance` at its own variance). -/
private theorem mixDensity_pos {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (L : W → Fin d → ℝ) {v : ℝ≥0} (hv0 : v ≠ 0) (y : Fin d → ℝ) : 0 < mixDensity p L v y :=
  (mul_pos (exp_pos _) (gaussProd_pos _ hv0 y)).trans_le
    (le_mixDensity_of_variance hp hp1 le_rfl v y)

end Mixture

/-! ### One trace -/

section OneTrace

variable {W W' : Type*} [Fintype W] [Fintype W'] {d : ℕ}

/-- **The per-trace cost with a variance bound**: centres within `R` of their mean, means of two
secrets within `ε` of each other, noise variance at least `σsq`, and a bound `V` on the variance of
the reference mixture's centres (`V = R²` is always available). With `r = R² / σsq` and
`ρ = (R + ε)² / σsq` it is
`exp (V / (2 σsq)) (cosh ρ + (ε² / σsq) exp ρ + cosh r - 2)`; the first factor is the cost of
Jensen's inequality. -/
@[expose] noncomputable def residualCostVariance (R V ε σsq : ℝ) : ℝ :=
  exp (V / (2 * σsq)) * (cosh ((R + ε) ^ 2 / σsq) + ε ^ 2 / σsq * exp ((R + ε) ^ 2 / σsq) +
    cosh (R ^ 2 / σsq) - 2)

/-- **The per-trace cost with a residual mean leakage**: `residualCostVariance` with the variance
bound `V = R²`, that is `exp (r / 2) (cosh ρ + (ε² / σsq) exp ρ + cosh r - 2)` with `r = R² / σsq`
and `ρ = (R + ε)² / σsq`. -/
@[expose] noncomputable def residualCost (R ε σsq : ℝ) : ℝ :=
  residualCostVariance R (R ^ 2) ε σsq

/-- **The whole-trace cost** `2 exp (r / 2) (cosh r - 1)`, `r = R² / σsq`: about `r²` for small
`r`. -/
@[expose] noncomputable def wholeTraceCost (R σsq : ℝ) : ℝ :=
  2 * exp (R ^ 2 / (2 * σsq)) * (cosh (R ^ 2 / σsq) - 1)

/-- Without a residual mean leakage the residual cost is the whole-trace cost. -/
@[simp]
theorem residualCost_zero (R σsq : ℝ) : residualCost R 0 σsq = wholeTraceCost R σsq := by
  simp only [residualCost, residualCostVariance, wholeTraceCost, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul]
  ring

/-- The mean inner product of independent vectors is the inner product of their means. -/
theorem sum_sum_mul_inner {ι : Type*} [Fintype ι] (p : W → ℝ) (q : W' → ℝ)
    (a : W → ι → ℝ) (b : W' → ι → ℝ) (v : ℝ) :
    ∑ w, ∑ w', p w * q w' * ((∑ k, a w k * b w' k) / v) =
      (∑ k, (∑ w, p w * a w k) * ∑ w', q w' * b w' k) / v := by
  have h (w : W) (w' : W') : p w * q w' * ((∑ k, a w k * b w' k) / v) =
      ∑ k, p w * a w k * (q w' * b w' k) / v := by
    rw [mul_div_assoc', mul_sum, sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h]
  simp only [sum_div, sum_mul_sum]
  rw [Finset.sum_comm (β := ℝ) (γ := ι)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm (β := ℝ) (γ := ι)]

/-- Centring at `c` shifts the mean by `c`. -/
private theorem sum_mul_sub_mixMean {p : W → ℝ} (hp1 : ∑ w, p w = 1) (L : W → Fin d → ℝ)
    (c : Fin d → ℝ) (k : Fin d) : ∑ w, p w * (L w k - c k) = mixMean p L k - c k := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, mixMean]

/-- **Bounded cross moments.** For independent vectors `a`, `b` of norms at most `A`, `B` whose
mean inner product (over `v`) is at most `τ ≥ 0`,
`E exp (⟨a, b⟩ / v) ≤ cosh (A B / σsq) + τ exp (A B / σsq)` (`sum_mul_exp_le`). -/
private theorem cross_le {p : W → ℝ} {q : W' → ℝ} (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1) {a : W → Fin d → ℝ} {b : W' → Fin d → ℝ}
    {A B σsq τ : ℝ} {v : ℝ≥0} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ w, ∑ k, a w k ^ 2 ≤ A ^ 2)
    (hb : ∀ w, ∑ k, b w k ^ 2 ≤ B ^ 2) (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hτ : (∑ k, (∑ w, p w * a w k) * ∑ w', q w' * b w' k) / v ≤ τ) (hτ0 : 0 ≤ τ) :
    ∑ w, ∑ w', p w * q w' * exp ((∑ k, a w k * b w' k) / v) ≤
      cosh (A * B / σsq) + τ * exp (A * B / σsq) := by
  have hv0 : (0 : ℝ) < v := hσ.trans_le hv
  have h := sum_mul_exp_le (κ := W × W') (a := fun x => p x.1 * q x.2)
    (t := fun x => (∑ k, a x.1 k * b x.2 k) / v) (ρ := A * B / σsq)
    (fun x => mul_nonneg (hp _) (hq _)) ?_ ?_ ?_ hτ0
  · simpa only [Fintype.sum_prod_type] using h
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hq1, mul_one, hp1]
  · intro x
    rw [abs_div, abs_of_pos hv0]
    calc |∑ k, a x.1 k * b x.2 k| / v ≤ A * B / v :=
          div_le_div_of_nonneg_right (abs_sum_mul_le hA hB (ha _) (hb _)) hv0.le
      _ ≤ A * B / σsq := div_le_div_of_nonneg_left (mul_nonneg hA hB) hσ hv
  · rw [Fintype.sum_prod_type, sum_sum_mul_inner]
    exact hτ

variable {p : W → ℝ} {p' : W' → ℝ} {L : W → Fin d → ℝ} {L' : W' → Fin d → ℝ} {R ε σsq : ℝ}
  {v : ℝ≥0}

/-- **The χ² distance to the Gaussian at the mean of the second mixture.** Expanding the square
gives three cross moments (`integral_mixDensity_mul_div`): those of each mixture with itself are
at most `cosh ρ + (ε² / σsq) exp ρ` and `cosh r` (`cross_le`), and the mixed one is at least `1`
(`1 + t ≤ exp t`, mean zero). -/
private theorem integral_sq_sub_div_gaussProd_le (hp : ∀ w, 0 ≤ p w) (hp' : ∀ w, 0 ≤ p' w)
    (hp1 : ∑ w, p w = 1) (hp1' : ∑ w, p' w = 1) (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε) (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ w, ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ R ^ 2)
    (hε : ∑ k, (mixMean p L k - mixMean p' L' k) ^ 2 ≤ ε ^ 2) :
    Integrable (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      gaussProd (mixMean p' L') v y) ∧
    ∫ y, (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / gaussProd (mixMean p' L') v y ≤
      cosh ((R + ε) ^ 2 / σsq) + ε ^ 2 / σsq * exp ((R + ε) ^ 2 / σsq) +
        cosh (R ^ 2 / σsq) - 2 := by
  set m' := mixMean p' L'
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp (hσ.trans_le hv)).ne'
  have hI := integrable_mixDensity_mul_div p p L L m' hv0
  have hI' := (integrable_mixDensity_mul_div p p' L L' m' hv0).const_mul 2
  have hI'' := integrable_mixDensity_mul_div p' p' L' L' m' hv0
  have e : (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / gaussProd m' v y) =
      fun y => mixDensity p L v y * mixDensity p L v y / gaussProd m' v y -
        2 * (mixDensity p L v y * mixDensity p' L' v y / gaussProd m' v y) +
        mixDensity p' L' v y * mixDensity p' L' v y / gaussProd m' v y := funext fun _ => by ring
  refine ⟨e ▸ (hI.sub hI').add hI'', ?_⟩
  rw [e, integral_add (by exact hI.sub hI') hI'', integral_sub hI hI', integral_const_mul]
  simp only [integral_mixDensity_mul_div _ _ _ _ _ hv0]
  have hnorm (w : W) : ∑ k, (L w k - m' k) ^ 2 ≤ (R + ε) ^ 2 :=
    (Finset.sum_congr rfl fun _ _ => by ring).trans_le (sum_sq_add_le hR0 hε0 (hR w) hε)
  have hss := cross_le hp hp hp1 hp1 (add_nonneg hR0 hε0) (add_nonneg hR0 hε0) hnorm hnorm hσ hv
    (by
      simp only [sum_mul_sub_mixMean hp1, ← sq]
      exact (div_le_div_of_nonneg_right hε (hσ.trans_le hv).le).trans
        (div_le_div_of_nonneg_left (sq_nonneg ε) hσ hv)) (by positivity)
  have hs's' := cross_le hp' hp' hp1' hp1' hR0 hR0 hR' hR' hσ hv
    (by simp [sum_mul_sub_mixMean hp1', m']) le_rfl
  have h0 : ∑ w, ∑ w', p w * p' w' * ((∑ k, (L w k - m' k) * (L' w' k - m' k)) / v) = 0 := by
    rw [sum_sum_mul_inner p p' (fun w k => L w k - m' k) (fun w k => L' w k - m' k)]
    simp [sum_mul_sub_mixMean hp1', m']
  have hss' : 1 ≤ ∑ w, ∑ w', p w * p' w' *
      exp ((∑ k, (L w k - m' k) * (L' w' k - m' k)) / v) := by
    calc (1 : ℝ) = ∑ w, ∑ w', p w * p' w' *
          (1 + (∑ k, (L w k - m' k) * (L' w' k - m' k)) / v) := by
          simp only [mul_add, mul_one, sum_add_distrib, h0, add_zero, ← mul_sum, hp1', hp1]
      _ ≤ _ := sum_le_sum fun w _ => sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left
          (by linarith [add_one_le_exp ((∑ k, (L w k - m' k) * (L' w' k - m' k)) / v)])
          (mul_nonneg (hp w) (hp' w'))
  simp only [← sq, zero_mul, add_zero] at hss hs's'
  linarith

/-- **One masked trace with a residual mean leakage, variance form (χ²).** Under two secrets a
trace is a Gaussian mixture: centre `L w` with weight `p w` (`L' w`, `p' w`), noise of variance
`v ≥ σsq > 0` in every sample. If every centre is within `R` of its own mixture's mean, the two
means are within `ε`, and the centres of the second mixture have variance
`∑ w, p' w ‖L' w - m'‖²` at most `V`, the χ² integrand is integrable and the χ² divergence of the
first trace law from the second is at most `residualCostVariance R V ε σsq`: Jensen's inequality
bounds the second density below by `exp (-V / (2 v)) φ_{m'}`. -/
theorem integral_sq_sub_div_mixDensity_le_variance {V : ℝ} (hp : ∀ w, 0 ≤ p w)
    (hp' : ∀ w, 0 ≤ p' w) (hp1 : ∑ w, p w = 1) (hp1' : ∑ w, p' w = 1) (hR0 : 0 ≤ R)
    (hε0 : 0 ≤ ε) (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ w, ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ R ^ 2)
    (hε : ∑ k, (mixMean p L k - mixMean p' L' k) ^ 2 ≤ ε ^ 2)
    (hV : ∑ w, p' w * ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ V) :
    Integrable (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      mixDensity p' L' v y) ∧
    ∫ y, (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / mixDensity p' L' v y ≤
      residualCostVariance R V ε σsq := by
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp (hσ.trans_le hv)).ne'
  obtain ⟨hI, hX⟩ := integral_sq_sub_div_gaussProd_le hp hp' hp1 hp1' hR0 hε0 hσ hv hR hR' hε
  set Q := gaussProd (mixMean p' L') v
  have hlow := le_mixDensity_of_variance hp' hp1' hV v
  have hpt (y : Fin d → ℝ) : (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      mixDensity p' L' v y ≤ exp (V / (2 * v)) *
        ((mixDensity p L v y - mixDensity p' L' v y) ^ 2 / Q y) := by
    calc _ ≤ (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / (exp (-V / (2 * v)) * Q y) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (exp_pos _) (gaussProd_pos _ hv0 y))
            (hlow y)
      _ = _ := by
          rw [neg_div, exp_neg]
          field_simp [(gaussProd_pos _ hv0 y).ne', (exp_pos (V / (2 * v))).ne']
  have hint : Integrable (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      mixDensity p' L' v y) :=
    (hI.const_mul _).mono' ((((measurable_mixDensity _ _ _).sub
      (measurable_mixDensity _ _ _)).pow_const 2).div
        (measurable_mixDensity _ _ _)).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
        (mixDensity_pos hp' hp1' L' hv0 y).le)]
      exact hpt y)
  refine ⟨hint, (integral_mono hint (hI.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul, residualCostVariance]
  refine mul_le_mul (exp_le_exp.2 ?_) hX (integral_nonneg fun y =>
    div_nonneg (sq_nonneg _) (gaussProd_pos _ hv0 y).le) (exp_pos _).le
  have hV0 : 0 ≤ V :=
    (sum_nonneg fun w _ => mul_nonneg (hp' w) (sum_nonneg fun _ _ => sq_nonneg _)).trans hV
  exact div_le_div_of_nonneg_left hV0 (by positivity) (by linarith)

/-- **One masked trace, with a residual mean leakage (χ²).** Under two secrets a trace is a
Gaussian mixture: centre `L w` with weight `p w` (`L' w`, `p' w`), noise of variance `v ≥ σsq > 0`
in every sample. If every centre is within `R` of its own mixture's mean and the two means are
within `ε`, the χ² integrand is integrable and the χ² divergence of the first trace law from the
second is at most `residualCost R ε σsq` (`integral_sq_sub_div_mixDensity_le_variance` with
`V = R²`). -/
theorem integral_sq_sub_div_mixDensity_le (hp : ∀ w, 0 ≤ p w) (hp' : ∀ w, 0 ≤ p' w)
    (hp1 : ∑ w, p w = 1) (hp1' : ∑ w, p' w = 1) (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε) (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ w, ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ R ^ 2)
    (hε : ∑ k, (mixMean p L k - mixMean p' L' k) ^ 2 ≤ ε ^ 2) :
    Integrable (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      mixDensity p' L' v y) ∧
    ∫ y, (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / mixDensity p' L' v y ≤
      residualCost R ε σsq :=
  integral_sq_sub_div_mixDensity_le_variance hp hp' hp1 hp1' hR0 hε0 hσ hv hR hR' hε
    (sum_mul_sum_sq_le hp' hp1' hR')

/-- **One masked trace (χ²).** Under two secrets a trace is a Gaussian mixture with the same
mean, every centre within `|R|` of it, and noise of variance `v ≥ σsq > 0` in every sample: the χ²
integrand is integrable and the χ² divergence of the trace laws is at most
`wholeTraceCost R σsq = 2 exp (r / 2) (cosh r - 1)`, `r = R² / σsq`, about `r²` for small `r`.
The formula carries no explicit factor for the number of components, shares, or samples, though
under per-component bounds the total radius `R` itself scales with them. -/
theorem integral_sq_sub_div_mixDensity_le_wholeTraceCost (hp : ∀ w, 0 ≤ p w)
    (hp' : ∀ w, 0 ≤ p' w) (hp1 : ∑ w, p w = 1) (hp1' : ∑ w, p' w = 1)
    (hσ : 0 < σsq) (hv : σsq ≤ v) (hm : mixMean p L = mixMean p' L')
    (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ w, ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ R ^ 2) :
    Integrable (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      mixDensity p' L' v y) ∧
    ∫ y, (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / mixDensity p' L' v y ≤
      wholeTraceCost R σsq := by
  have h := integral_sq_sub_div_mixDensity_le hp hp' hp1 hp1' (abs_nonneg R) le_rfl hσ hv
    (fun w => by simpa only [sq_abs] using hR w)
    (fun w => by simpa only [sq_abs] using hR' w) (by simp [hm])
  simpa only [residualCost_zero, wholeTraceCost, sq_abs] using h

/-- The Rényi order-2 moment `∫ P² / P' = 1 + χ²(P ‖ P')` is at most
`exp (residualCostVariance R V ε σsq)`. -/
private theorem lintegral_sq_div_mixDensity_le_variance {V : ℝ} (hp : ∀ w, 0 ≤ p w)
    (hp' : ∀ w, 0 ≤ p' w) (hp1 : ∑ w, p w = 1) (hp1' : ∑ w, p' w = 1) (hR0 : 0 ≤ R)
    (hε0 : 0 ≤ ε) (hσ : 0 < σsq) (hv : σsq ≤ v) (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ w, ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ R ^ 2)
    (hε : ∑ k, (mixMean p L k - mixMean p' L' k) ^ 2 ≤ ε ^ 2)
    (hV : ∑ w, p' w * ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ V) :
    ∫⁻ y, ENNReal.ofReal (mixDensity p L v y ^ 2 / mixDensity p' L' v y) ≤
      ENNReal.ofReal (exp (residualCostVariance R V ε σsq)) := by
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp (hσ.trans_le hv)).ne'
  obtain ⟨hI, hle⟩ :=
    integral_sq_sub_div_mixDensity_le_variance hp hp' hp1 hp1' hR0 hε0 hσ hv hR hR' hε hV
  have hpos (y : Fin d → ℝ) : 0 < mixDensity p' L' v y := mixDensity_pos hp' hp1' L' hv0 y
  have e (y : Fin d → ℝ) : mixDensity p L v y ^ 2 / mixDensity p' L' v y =
      (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / mixDensity p' L' v y +
        2 * mixDensity p L v y - mixDensity p' L' v y := by
    field_simp [(hpos y).ne']
    ring
  have h2I := (integrable_mixDensity p L v).const_mul 2
  have hI' := integrable_mixDensity p' L' v
  rw [lintegral_congr fun y => congrArg ENNReal.ofReal (e y),
    ← ofReal_integral_eq_lintegral_ofReal (by exact (hI.add h2I).sub hI') (ae_of_all _ fun y => by
      rw [← e y]
      exact div_nonneg (sq_nonneg _) (hpos y).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_sub (by exact hI.add h2I) hI', integral_add hI h2I, integral_const_mul,
    integral_mixDensity hp1 _ hv0, integral_mixDensity hp1' _ hv0]
  linarith [add_one_le_exp (residualCostVariance R V ε σsq)]

end OneTrace

/-! ### Records of `N` traces -/

section Traces

variable {S W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] {d : ℕ}

/-- The point masses of a probability measure on a finite set add up to `1`. -/
private theorem sum_real_singleton (ρ : Measure W) [IsProbabilityMeasure ρ] :
    ∑ x, ρ.real {x} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- **Masked Gaussian traces with a residual mean leakage are pairwise close (Rényi order 2).**
Under secret `s` the randomness `w` of a trace has the law `μ s` on a finite set, drawn afresh for
every trace, and trace `j` of `N` is `L s j w` plus Gaussian noise of variance `v ≥ σsq > 0`,
independent across samples and traces. If every `L s j w` is within `R` of its mean over `μ s` and
the means of any two secrets are within `ε` of each other, then for every `0 < δ` the records of
all secrets are `(N c + log (1 / δ), δ)`-pairwise close with `c = residualCost R ε σsq`
(`integral_sq_sub_div_mixDensity_le`, then
`Cslib.Privacy.withDensity_pi_le_of_lintegral_sq_div_le`). -/
theorem pairwiseClose_pi_gaussianMixture_residual (μ : S → Measure W)
    [∀ s, IsProbabilityMeasure (μ s)] {N : ℕ} (L : S → Fin N → W → Fin d → ℝ) {R ε σsq : ℝ}
    {v : ℝ≥0} (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε) (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hR : ∀ s j w, ∑ k, (L s j w k - mixMean (fun x => (μ s).real {x}) (L s j) k) ^ 2 ≤ R ^ 2)
    (hε : ∀ s s' j, ∑ k, (mixMean (fun x => (μ s).real {x}) (L s j) k -
      mixMean (fun x => (μ s').real {x}) (L s' j) k) ^ 2 ≤ ε ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s => Measure.pi fun j => gaussianMixture (μ s) (L s j) v)
      (N * residualCost R ε σsq + log (1 / δ)) (ENNReal.ofReal δ) := by
  intro s s' B _
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp (hσ.trans_le hv)).ne'
  have h1 (s : S) := sum_real_singleton (μ s)
  have hpos (s : S) (j : Fin N) (y : Fin d → ℝ) :
      0 < mixDensity (fun x => (μ s).real {x}) (L s j) v y :=
    mixDensity_pos (fun _ => measureReal_nonneg) (h1 s) (L s j) hv0 y
  dsimp only
  rw [pi_gaussianMixture_eq_withDensity (fun _ => μ s) (L s) hv0,
    pi_gaussianMixture_eq_withDensity (fun _ => μ s') (L s') hv0, volume_pi]
  simpa only [Fintype.card_fin, residualCost] using
    Cslib.Privacy.withDensity_pi_le_of_lintegral_sq_div_le (fun j y => (hpos s j y).le) (hpos s')
      (fun j => measurable_mixDensity _ _ _)
      (fun j => measurable_mixDensity _ _ _)
    (fun j => lintegral_sq_div_mixDensity_le_variance (fun _ => measureReal_nonneg)
      (fun _ => measureReal_nonneg) (h1 s) (h1 s') hR0 hε0 hσ hv (hR s j) (hR s' j)
      (hε s s' j) (sum_mul_sum_sq_le (fun _ => measureReal_nonneg) (h1 s') (hR s' j))) hδ B

/-- **Masked Gaussian traces are pairwise close (Rényi order 2), whole-trace form.** As
`pairwiseClose_pi_gaussianMixture_residual` when the mean `m j` of trace `j` is the same for every
secret and every `L s j w` is within `|R|` of it: the cost per trace is
`wholeTraceCost R σsq = 2 exp (r / 2) (cosh r - 1)`, `r = R² / σsq`. -/
theorem pairwiseClose_pi_gaussianMixture_wholeTrace (μ : S → Measure W)
    [∀ s, IsProbabilityMeasure (μ s)] {N : ℕ} (L : S → Fin N → W → Fin d → ℝ)
    {m : Fin N → Fin d → ℝ} {R σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hm : ∀ s j, mixMean (fun x => (μ s).real {x}) (L s j) = m j)
    (hR : ∀ s j w, ∑ k, (L s j w k - m j k) ^ 2 ≤ R ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s => Measure.pi fun j => gaussianMixture (μ s) (L s j) v)
      (N * wholeTraceCost R σsq + log (1 / δ)) (ENNReal.ofReal δ) := by
  have h := pairwiseClose_pi_gaussianMixture_residual μ L (abs_nonneg R) le_rfl hσ hv
    (fun s j w => by simpa only [hm, sq_abs] using hR s j w) (fun s s' j => by simp [hm]) hδ
  simpa only [residualCost_zero, wholeTraceCost, sq_abs] using h

end Traces

/-! ### Leakage components -/

section Components

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
  [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSingletonClass (U i)]

/-- The single marginals of a probability measure on the views have total mass `1`. -/
private theorem sum_marginal_eq_one {μ : Measure (∀ i, U i)} [IsProbabilityMeasure μ]
    {ν : ∀ i, U i → ℝ} (hμ : ∀ i (h : U i → ℝ), ∑ x, μ.real {x} * h (x i) = ∑ u, ν i u * h u)
    (i : ι) : ∑ u, ν i u = 1 := by
  have h := hμ i fun _ => 1
  simp only [mul_one] at h
  rw [← h, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

omit [∀ i, MeasurableSingletonClass (U i)] in
/-- The mean of a sum of components is the sum of the means of its single marginals. -/
private theorem mixMean_sum_components {μ : Measure (∀ i, U i)} {ν : ∀ i, U i → ℝ}
    (hμ : ∀ i (h : U i → ℝ), ∑ x, μ.real {x} * h (x i) = ∑ u, ν i u * h u) {d : ℕ}
    (ℓ : ∀ i, U i → Fin d → ℝ) (k : Fin d) :
    mixMean (fun x => μ.real {x}) (fun x => ∑ i, ℓ i (x i)) k = ∑ i, ∑ u, ν i u * ℓ i u k := by
  simp only [mixMean, Finset.sum_apply, mul_sum]
  rw [Finset.sum_comm (β := ℝ) (γ := ∀ i, U i)]
  exact Finset.sum_congr rfl fun i _ => hμ i fun u => ℓ i u k

/-- **Mean shift of one record of leakage components.** A record (`d` samples) is
`∑ i, ℓ i (x i)` for views `x i` of joint law `μ s` under secret `s` with single marginals
`ν s i`. If every `ℓ i u` is within `Z i` (Euclidean norm) of a fixed centre `z i` and the
marginals of component `i` under `s` and `s'` are within total variation `τ i`, the means of the
record under `s` and `s'` are within `ε ≥ ∑ i, 2 |Z i| τ i` (`sum_sq_mean_sub_le_of_tv`): the
per-record mean hypothesis of the advantage bounds, as in
`abs_measureReal_pi_gaussianMixture_residual_sub_le`. -/
theorem sum_sq_mixMean_components_sub_le {S : Type*} (μ : S → Measure (∀ i, U i))
    [∀ s, IsProbabilityMeasure (μ s)] (ν : S → ∀ i, U i → ℝ)
    (hμ : ∀ s i (h : U i → ℝ), ∑ x, (μ s).real {x} * h (x i) = ∑ u, ν s i u * h u)
    {d : ℕ} {ℓ : ∀ i, U i → Fin d → ℝ} {Z τ : ι → ℝ} {z : ι → Fin d → ℝ} {ε : ℝ} (s s' : S)
    (hZ : ∀ i u, ∑ k, (ℓ i u k - z i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ i, ∑ u, |ν s i u - ν s' i u| ≤ 2 * τ i) (hε : ∑ i, 2 * |Z i| * τ i ≤ ε) :
    ∑ k, (mixMean (fun x => (μ s).real {x}) (fun x => ∑ i, ℓ i (x i)) k -
      mixMean (fun x => (μ s').real {x}) (fun x => ∑ i, ℓ i (x i)) k) ^ 2 ≤ ε ^ 2 := by
  have hτ0 (i : ι) : 0 ≤ τ i := by
    linarith [hτ i, sum_nonneg fun u (_ : u ∈ univ) => abs_nonneg (ν s i u - ν s' i u)]
  have hε0 : 0 ≤ ∑ i, 2 * |Z i| * τ i :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hτ0 i)
  simp only [mixMean_sum_components (hμ s), mixMean_sum_components (hμ s')]
  exact (sum_sq_mean_sub_le_of_tv (sum_marginal_eq_one (hμ s)) (sum_marginal_eq_one (hμ s'))
    hZ hτ).trans (pow_le_pow_left₀ hε0 hε 2)

end Components

/-- **Leakage components through the whole trace.** A trace has finitely many leakage components
indexed by `ι` whose views `x i` have the joint law `μ s` under secret `s`, with the same single
marginal `ν i` for every secret; sample `k` of trace `j` is `∑ i, ℓ j i (x i) k` plus Gaussian
noise. These make the mean of every trace secret-independent, and if every leakage vector of
component `i` is within `A i` of its mean, every trace is within `R = ∑ i, |A i|` of it
(Minkowski), so the records are pairwise close with the whole-trace cost
`wholeTraceCost (∑ i, |A i|) σsq` (about `m⁴ A⁴ / σsq²` for `m` equal components in the
small-total-SNR regime `m² A² ≪ σsq`). Only the secret-independence of the means is used. -/
theorem pairwiseClose_pi_gaussianMixture_components_wholeTrace {S ι : Type*} [Fintype ι]
    [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSingletonClass (U i)] (μ : S → Measure (∀ i, U i))
    [∀ s, IsProbabilityMeasure (μ s)] (ν : ∀ i, U i → ℝ)
    (hμ : ∀ s i (h : U i → ℝ), ∑ x, (μ s).real {x} * h (x i) = ∑ u, ν i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A : ι → ℝ} {σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose
      (fun s => Measure.pi fun j => gaussianMixture (μ s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * wholeTraceCost (∑ i, |A i|) σsq + log (1 / δ)) (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_wholeTrace μ (fun _ j x => ∑ i, ℓ j i (x i))
    (m := fun j k => ∑ i, ∑ u, ν i u * ℓ j i u k) hσ hv
    (fun s j => funext fun k => mixMean_sum_components (hμ s) (ℓ j) k)
    (fun s j x => by
      simpa only [Finset.sum_apply, sum_sub_distrib] using sum_sq_sum_le univ
        (fun i k => ℓ j i (x i) k - ∑ u, ν i u * ℓ j i u k) A fun i => hA j i (x i)) hδ

/-! ### Distinguishing advantage -/

section Advantage

variable {W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] {d : ℕ}

/-- **Advantage of `N` masked traces with a residual mean leakage, variance form.** Trace `j` of `N`
is a Gaussian mixture as in `pairwiseClose_pi_gaussianMixture_residual`: its randomness has the law
`μ j` on a finite set (against `μ' j`), its centres are `L j w` (against `L' j w`), and the noise
has variance `v ≥ σsq > 0`; the `N` traces are independent. The laws may differ from trace to
trace, for example under a fixed key with a public input per trace. If every centre is within `R`
of the mean of its trace, the two means of every trace are within `ε` of each other, and the
centres of every reference trace `L' j` have variance at most `V`, every test (any set) on the
record of `N` traces has advantage at most `√(exp (N c) - 1) / 2` with
`c = residualCostVariance R V ε σsq`: the record's χ² divergence is at most `exp (N c) - 1`
(`Cslib.Privacy.exists_withDensity_pi_eq_withDensity_lintegral_sq_le`), and total variation is at
most half its square root (`Cslib.Privacy.abs_measureReal_sub_le_of_lintegral_sq_le`). -/
theorem abs_measureReal_pi_gaussianMixture_residual_sub_le_variance {N : ℕ}
    (μ μ' : Fin N → Measure W) [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (μ' j)]
    (L L' : Fin N → W → Fin d → ℝ) {R V ε σsq : ℝ} {v : ℝ≥0} (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε)
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hR : ∀ j w, ∑ k, (L j w k - mixMean (fun x => (μ j).real {x}) (L j) k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ j w, ∑ k, (L' j w k - mixMean (fun x => (μ' j).real {x}) (L' j) k) ^ 2 ≤ R ^ 2)
    (hε : ∀ j, ∑ k, (mixMean (fun x => (μ j).real {x}) (L j) k -
      mixMean (fun x => (μ' j).real {x}) (L' j) k) ^ 2 ≤ ε ^ 2)
    (hV : ∀ j, ∑ w, (μ' j).real {w} *
      ∑ k, (L' j w k - mixMean (fun x => (μ' j).real {x}) (L' j) k) ^ 2 ≤ V)
    (B : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ j) (L j) v).real B -
        (Measure.pi fun j => gaussianMixture (μ' j) (L' j) v).real B| ≤
      √(exp (N * residualCostVariance R V ε σsq) - 1) / 2 := by
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp (hσ.trans_le hv)).ne'
  obtain ⟨f, -, hEq, hD⟩ := Cslib.Privacy.exists_withDensity_pi_eq_withDensity_lintegral_sq_le
    (ρ := volume)
    (fun j y => (mixDensity_pos (fun _ => measureReal_nonneg) (sum_real_singleton (μ j)) (L j)
      hv0 y).le)
    (fun j => mixDensity_pos (fun _ => measureReal_nonneg) (sum_real_singleton (μ' j)) (L' j) hv0)
    (fun j => measurable_mixDensity _ _ _) (fun j => measurable_mixDensity _ _ _)
    (fun j => lintegral_sq_div_mixDensity_le_variance (fun _ => measureReal_nonneg)
      (fun _ => measureReal_nonneg) (sum_real_singleton (μ j)) (sum_real_singleton (μ' j))
      hR0 hε0 hσ hv (hR j) (hR' j) (hε j) (hV j))
  have e := pi_gaussianMixture_eq_withDensity μ L hv0
  have e' := pi_gaussianMixture_eq_withDensity μ' L' hv0
  rw [volume_pi] at e e'
  rw [Fintype.card_fin] at hD
  exact Cslib.Privacy.abs_measureReal_sub_le_of_lintegral_sq_le (by rw [e, e']; exact hEq)
    (by rw [e']; exact hD) B

/-- **Advantage of `N` masked traces with a residual mean leakage.**
`abs_measureReal_pi_gaussianMixture_residual_sub_le_variance` with `V = R²`: if every centre is
within `R` of the mean of its trace and the two means of every trace are within `ε` of each other,
every test (any set) on the record of `N` traces has advantage at most `√(exp (N c) - 1) / 2` with
`c = residualCost R ε σsq`. -/
theorem abs_measureReal_pi_gaussianMixture_residual_sub_le {N : ℕ} (μ μ' : Fin N → Measure W)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (μ' j)]
    (L L' : Fin N → W → Fin d → ℝ) {R ε σsq : ℝ} {v : ℝ≥0} (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε)
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hR : ∀ j w, ∑ k, (L j w k - mixMean (fun x => (μ j).real {x}) (L j) k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ j w, ∑ k, (L' j w k - mixMean (fun x => (μ' j).real {x}) (L' j) k) ^ 2 ≤ R ^ 2)
    (hε : ∀ j, ∑ k, (mixMean (fun x => (μ j).real {x}) (L j) k -
      mixMean (fun x => (μ' j).real {x}) (L' j) k) ^ 2 ≤ ε ^ 2)
    (B : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ j) (L j) v).real B -
        (Measure.pi fun j => gaussianMixture (μ' j) (L' j) v).real B| ≤
      √(exp (N * residualCost R ε σsq) - 1) / 2 :=
  abs_measureReal_pi_gaussianMixture_residual_sub_le_variance μ μ' L L' hR0 hε0 hσ hv hR hR' hε
    (fun j => sum_mul_sum_sq_le (fun _ => measureReal_nonneg) (sum_real_singleton (μ' j)) (hR' j)) B

end Advantage

/-- A sum of components, each within `A i` of its mean, is within `R ≥ ∑ i, |A i|` of the sum of the
means (Minkowski). -/
private theorem sum_sq_components_sub_le {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] {d : ℕ} {ν : ∀ i, U i → ℝ} {ℓ : ∀ i, U i → Fin d → ℝ} {A : ι → ℝ} {R : ℝ}
    (hA : ∀ i u, ∑ k, (ℓ i u k - ∑ u', ν i u' * ℓ i u' k) ^ 2 ≤ A i ^ 2) (hR : ∑ i, |A i| ≤ R)
    (x : ∀ i, U i) :
    ∑ k, (∑ i, ℓ i (x i) k - ∑ i, ∑ u, ν i u * ℓ i u k) ^ 2 ≤ R ^ 2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun i _ => abs_nonneg _) hR 2)
  simpa only [sum_sub_distrib] using sum_sq_sum_le univ
    (fun i k => ℓ i (x i) k - ∑ u, ν i u * ℓ i u k) A fun i => hA i (x i)

/-- **Advantage of masked traces whose components are exact or quantified, variance form.** A trace
has finitely many leakage components indexed by `ι` whose views `x i` have the joint law `μ s`
under secret `s`, with single marginal `ν s i`; sample `k` of trace `j` is `∑ i, ℓ j i (x i) k` plus
Gaussian noise of variance `v ≥ σsq > 0`, and the `N` traces are independent. Trace `j` is taken
under the secret `s j` against `s' j` (one secret for all traces, or for example a fixed key with a
public input per trace). In every trace each component stays within `A i` (Euclidean norm) of its
mean under both secrets and within `Z i` of a fixed centre `z j i`, and its marginals under the two
secrets are within total variation `τ i` (`∑ u, |ν (s j) i u - ν (s' j) i u| ≤ 2 τ i`; an *exact*
component has `τ i = 0`). Then every trace stays within `R ≥ ∑ i, |A i|` of its mean (Minkowski)
and the two means of every trace are within `ε ≥ ∑ i, 2 |Z i| τ i` of each other
(`sum_sq_mixMean_components_sub_le`). If moreover the variance of every trace under its reference
secret `s' j`, the mean over `μ (s' j)` of its squared distance from its mean, is at most `V`,
every test (any set) on the record has advantage at most
`√(exp (N · residualCostVariance R V ε σsq) - 1) / 2`
(`abs_measureReal_pi_gaussianMixture_residual_sub_le_variance`). A component within `a` of a fixed
centre has `A i = 2 a` and `Z i = a`; the mean under any one secret is also a valid centre, with
`Z i = A i`. -/
theorem abs_measureReal_pi_gaussianMixture_components_sub_le_variance {S ι : Type*} [Fintype ι]
    [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSingletonClass (U i)] (μ : S → Measure (∀ i, U i))
    [∀ s, IsProbabilityMeasure (μ s)] (ν : S → ∀ i, U i → ℝ)
    (hμ : ∀ s i (h : U i → ℝ), ∑ x, (μ s).real {x} * h (x i) = ∑ u, ν s i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A τ : ι → ℝ} {R V ε σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v) (s s' : Fin N → S)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν (s j) i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    (hA' : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν (s' j) i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    {Z : ι → ℝ} {z : Fin N → ι → Fin d → ℝ} (hZ : ∀ j i u, ∑ k, (ℓ j i u k - z j i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ j i, ∑ u, |ν (s j) i u - ν (s' j) i u| ≤ 2 * τ i) (hR : ∑ i, |A i| ≤ R)
    (hε : ∑ i, 2 * |Z i| * τ i ≤ ε)
    (hV : ∀ j, ∑ x, (μ (s' j)).real {x} *
      ∑ k, (∑ i, ℓ j i (x i) k - ∑ i, ∑ u, ν (s' j) i u * ℓ j i u k) ^ 2 ≤ V)
    (B : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ (s j)) (fun x => ∑ i, ℓ j i (x i)) v).real B -
        (Measure.pi fun j => gaussianMixture (μ (s' j)) (fun x => ∑ i, ℓ j i (x i)) v).real B| ≤
      √(exp (N * residualCostVariance R V ε σsq) - 1) / 2 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · -- no traces: the two records have the same law
    obtain rfl : s = s' := Subsingleton.elim _ _
    rw [sub_self, abs_zero]
    positivity
  have hτ0 (i : ι) : 0 ≤ τ i := by
    linarith [hτ ⟨0, hN⟩ i, sum_nonneg fun u (_ : u ∈ univ) =>
      abs_nonneg (ν (s ⟨0, hN⟩) i u - ν (s' ⟨0, hN⟩) i u)]
  have hε0 : 0 ≤ ∑ i, 2 * |Z i| * τ i :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hτ0 i)
  refine abs_measureReal_pi_gaussianMixture_residual_sub_le_variance (fun j => μ (s j))
    (fun j => μ (s' j)) (fun j x => ∑ i, ℓ j i (x i)) (fun j x => ∑ i, ℓ j i (x i))
    ((sum_nonneg fun i _ => abs_nonneg _).trans hR) (hε0.trans hε) hσ hv (fun j x => ?_)
    (fun j x => ?_)
    (fun j => sum_sq_mixMean_components_sub_le μ ν hμ (s j) (s' j) (hZ j) (hτ j) hε)
    (fun j => ?_) B
  · simpa only [mixMean_sum_components (hμ (s j)), Finset.sum_apply] using
      sum_sq_components_sub_le (hA j) hR x
  · simpa only [mixMean_sum_components (hμ (s' j)), Finset.sum_apply] using
      sum_sq_components_sub_le (hA' j) hR x
  · simpa only [mixMean_sum_components (hμ (s' j)), Finset.sum_apply] using hV j

/-- **Advantage of masked traces whose components are exact or quantified.**
`abs_measureReal_pi_gaussianMixture_components_sub_le_variance` with `V = R²`, which bounds the
variance of every trace because the trace stays within `R` of its mean: every test (any set) on the
record of `N` traces has advantage at most `√(exp (N · residualCost R ε σsq) - 1) / 2`. -/
theorem abs_measureReal_pi_gaussianMixture_components_sub_le {S ι : Type*} [Fintype ι]
    [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSingletonClass (U i)] (μ : S → Measure (∀ i, U i))
    [∀ s, IsProbabilityMeasure (μ s)] (ν : S → ∀ i, U i → ℝ)
    (hμ : ∀ s i (h : U i → ℝ), ∑ x, (μ s).real {x} * h (x i) = ∑ u, ν s i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A τ : ι → ℝ} {R ε σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v) (s s' : Fin N → S)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν (s j) i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    (hA' : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν (s' j) i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    {Z : ι → ℝ} {z : Fin N → ι → Fin d → ℝ} (hZ : ∀ j i u, ∑ k, (ℓ j i u k - z j i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ j i, ∑ u, |ν (s j) i u - ν (s' j) i u| ≤ 2 * τ i) (hR : ∑ i, |A i| ≤ R)
    (hε : ∑ i, 2 * |Z i| * τ i ≤ ε) (B : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ (s j)) (fun x => ∑ i, ℓ j i (x i)) v).real B -
        (Measure.pi fun j => gaussianMixture (μ (s' j)) (fun x => ∑ i, ℓ j i (x i)) v).real B| ≤
      √(exp (N * residualCost R ε σsq) - 1) / 2 := by
  refine abs_measureReal_pi_gaussianMixture_components_sub_le_variance μ ν hμ hσ hv s s' hA hA' hZ
    hτ hR hε (fun j => ?_) B
  calc _ ≤ ∑ x, (μ (s' j)).real {x} * R ^ 2 := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (sum_sq_components_sub_le (hA' j) hR x) measureReal_nonneg
    _ = R ^ 2 := by rw [← sum_mul, sum_real_singleton, one_mul]

/-! ### A witness: a masked bit as two components -/

/-- The views `(r, xor x r)` of the two Boolean shares. -/
private def bitShares (x r : Bool) : Bool → Bool :=
  fun i => cond i (xor x r) r

/-- The law of the share views of secret `x`: the mask `r` is uniform. -/
private noncomputable def bitViewLaw (x : Bool) : Measure (Bool → Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (bitShares x false) + Measure.dirac (bitShares x true))

/-- Every single share is uniform, whatever the secret. -/
private theorem bitViewLaw_marginal (x i : Bool) (h : Bool → ℝ) :
    ∑ v, (bitViewLaw x).real {v} * h (v i) =
      ∑ u : Bool, (fun _ _ => (1 / 2 : ℝ)) i u * h u := by
  have hreal (v : Bool → Bool) : (bitViewLaw x).real {v} =
      2⁻¹ * ((if v = bitShares x false then 1 else 0) +
        (if v = bitShares x true then 1 else 0)) := by
    have hm : bitViewLaw x {v} = ENNReal.ofReal
        (2⁻¹ * ((if v = bitShares x false then 1 else 0) +
          (if v = bitShares x true then 1 else 0))) := by
      simp only [bitViewLaw, smul_apply, add_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton v), Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply, eq_comm (a := v)]
      have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      split_ifs
      · norm_num
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      · norm_num [hhalf]
      · norm_num [hhalf]
      · norm_num
    rw [measureReal_def, hm, ENNReal.toReal_ofReal (by positivity)]
  simp only [hreal, mul_add, add_mul, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  cases i <;> cases x <;> simp [bitShares, add_comm]

/-- Each share leaks its value in one sample. -/
private def bitLeak {N : ℕ} (_ : Fin N) (_ : Bool) (u : Bool) : Fin 1 → ℝ :=
  fun _ => if u then 1 else 0

private theorem bitLeak_dev {N : ℕ} (j : Fin N) (i u : Bool) :
    ∑ k, (bitLeak j i u k - ∑ u' : Bool, (fun _ _ => (1 / 2 : ℝ)) i u' * bitLeak j i u' k) ^ 2 ≤
      (1 / 2) ^ 2 := by
  cases u <;> norm_num [bitLeak]

/-- A concrete, assumption-free witness: a masked bit as two components, each leaking its share
into one sample over `100` traces with noise variance `100` and `δ = 1 / 2`. The hypotheses of
`pairwiseClose_pi_gaussianMixture_components_wholeTrace` are satisfiable, and the per-trace cost
`wholeTraceCost 1 100` is strictly small (`≤ 1 / 5000`). -/
private example :
    Cslib.Privacy.PairwiseClose
      (fun x => Measure.pi fun j : Fin 100 =>
        gaussianMixture (bitViewLaw x) (fun y => ∑ i, bitLeak j i (y i)) 100)
      ((100 : ℕ) * wholeTraceCost (∑ _i : Bool, |(1 / 2 : ℝ)|) 100 + log (1 / (1 / 2)))
      (ENNReal.ofReal (1 / 2)) ∧
    wholeTraceCost (∑ _i : Bool, |(1 / 2 : ℝ)|) 100 ≤ 1 / 5000 := by
  have : ∀ x, IsProbabilityMeasure (bitViewLaw x) := fun x =>
    ⟨by simp [bitViewLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩
  refine ⟨pairwiseClose_pi_gaussianMixture_components_wholeTrace bitViewLaw
    (fun _ _ => 1 / 2) bitViewLaw_marginal (by norm_num) (by norm_num) bitLeak_dev
    (by norm_num), ?_⟩
  have hr : (∑ _i : Bool, |(1 / 2 : ℝ)|) = 1 := by
    rw [Fintype.sum_bool]
    norm_num
  rw [hr, wholeTraceCost, cosh_eq]
  have h1 : 1 ≤ exp (1 / 100 : ℝ) := one_le_exp (by norm_num)
  have h2 : exp (1 / 100 : ℝ) ≤ 100 / 99 := by
    have hneg := add_one_le_exp (-(1 / 100 : ℝ))
    rw [exp_neg] at hneg
    have hpos := exp_pos (1 / 100 : ℝ)
    nlinarith [mul_inv_cancel₀ hpos.ne']
  have h3 : exp (1 / 200 : ℝ) ≤ 200 / 199 := by
    have hneg := add_one_le_exp (-(1 / 200 : ℝ))
    rw [exp_neg] at hneg
    have hpos := exp_pos (1 / 200 : ℝ)
    nlinarith [mul_inv_cancel₀ hpos.ne']
  have h4 : (exp (1 / 100 : ℝ) + exp (-(1 / 100 : ℝ))) / 2 - 1 =
      (exp (1 / 100 : ℝ) - 1) ^ 2 / (2 * exp (1 / 100 : ℝ)) := by
    rw [exp_neg]
    field_simp [(exp_pos (1 / 100 : ℝ)).ne']
    ring
  have h5 : (exp (1 / 100 : ℝ) - 1) ^ 2 / (2 * exp (1 / 100 : ℝ)) ≤ (1 / 99) ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  norm_num only
  rw [h4]
  nlinarith [exp_pos (1 / 200 : ℝ)]

/-- The record-wise mean shift of the masked bit: both shares are exact components (`τ i = 0`)
within `1` of the centre `0`, so every record has the same mean under both secrets. -/
private example (j : Fin 100) (x x' : Bool) :
    ∑ k, (mixMean (fun y => (bitViewLaw x).real {y}) (fun y => ∑ i, bitLeak j i (y i)) k -
      mixMean (fun y => (bitViewLaw x').real {y}) (fun y => ∑ i, bitLeak j i (y i)) k) ^ 2 ≤
      0 ^ 2 := by
  have : ∀ x, IsProbabilityMeasure (bitViewLaw x) := fun x =>
    ⟨by simp [bitViewLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩
  refine sum_sq_mixMean_components_sub_le bitViewLaw (fun _ _ _ => 1 / 2) bitViewLaw_marginal
    (Z := fun _ => 1) (τ := fun _ => 0) (z := fun _ _ => 0) x x' (fun i u => ?_)
    (fun i => by simp) (by simp)
  cases u <;> norm_num [bitLeak]

end Cslib.Probability
