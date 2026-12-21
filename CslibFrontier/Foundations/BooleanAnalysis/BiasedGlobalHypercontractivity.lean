/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BiasedFourier
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-biased bilinear and `2`-to-`4` global hypercontractivity

This module proves sharp bilinear `2`-to-`4` and `r`-global `2`-to-`4` `p`-biased
hypercontractive inequalities on the Boolean cube `(ι → Bool, μ_p)`, hooking directly onto the
canonical `p`-biased Fourier basis (`Cslib.BitString.biasedBasis`, `Cslib.BitString.biasedChi`,
`Cslib.BitString.biasedFourierCoeff`) and coordinate derivative (`Cslib.BitString.derivative`)
[ODonnell2014]. The companion module
`CslibFrontier.Foundations.BooleanAnalysis.BiasedMultilinearHypercontractivity` extends this
infrastructure to multilinear and `r`-global `2`-to-`2m` inequalities.

## Main definitions

* `Cslib.BitString.biasedSkew`: the skewness `λ_p = (2 p - 1) / √(p (1 - p))` of `biasedBasis p`.
* `Cslib.BitString.biasedMaxAbs`: the extremal basis amplitude
  `M_p = √((1 - min p (1 - p)) / min p (1 - p))`.
* `Cslib.BitString.biasedNoiseOp`: the `p`-biased noise operator
  `(T_ρ f)(x) = ∑_S ρ ^ |S| f̂_p(S) φ_S(x)`.
* `Cslib.BitString.iteratedDiff`: the iterated coordinate difference operator `Δ_S f`.
* `Cslib.BitString.biasedLpNorm`: the `p`-biased `L^k` norm `(𝔼_p[|f| ^ k]) ^ (1 / k)`.
* `Cslib.BitString.IsGlobal`: the `r`-globality condition
  `𝔼_p[(Δ_S f)²] ≤ r ^ (2 |S|) 𝔼_p[f²]` for every `S`.
* `Cslib.BitString.biasedSplitZero`, `Cslib.BitString.biasedSplitOne`: coordinate-`0` `p`-biased
  conditional mean and biased slope decomposition.
* `Cslib.BitString.twoParamGamma`, `Cslib.BitString.twoParamBeta`,
  `Cslib.BitString.zeroSlackBeta`, `Cslib.BitString.optBilinearBeta`: bilinear `2`-to-`4` kernel
  constants.
* `Cslib.BitString.biasedExtremizer`: the tensor-product extremizer attaining equality in the
  zero-slack bilinear `2`-to-`4` inequality.

## Main results

* `Cslib.BitString.biasedTwoPoint_pow_four_eq`: exact one-coordinate fourth moment of an affine
  function of `biasedBasis p`.
* `Cslib.BitString.bernoulliAverage_mul_sq_le`: weighted Cauchy–Schwarz inequality under
  `bernoulliAverage p`.
* `Cslib.BitString.biasedNoiseOp_one`, `Cslib.BitString.biasedNoiseOp_of_isEmpty`,
  `Cslib.BitString.biasedNoiseOp_comp_arrowCongr`, `Cslib.BitString.biasedNoiseOp_cons`:
  identity, empty-cube, coordinate-reindexing, and coordinate-splitting identities for
  `biasedNoiseOp`.
* `Cslib.BitString.bernoulliAverage_sq_eq_biasedSplit`: orthogonal `L²` decomposition of a
  function along coordinate `0`.
* `Cslib.BitString.bernoulliAverage_biasedNoiseOp_pow_four_step`,
  `Cslib.BitString.bernoulliAverage_biasedNoiseOp_pow_four_le_of_twoPoint_mul`,
  `Cslib.BitString.bernoulliAverage_biasedNoiseOp_pow_four_le_of_twoPoint`: general `p`-biased
  `(2, 4)` hypercontractivity tensorization from a one-coordinate bound to any finite cube.
* `Cslib.BitString.pq_pow_mul_bernoulliAverage_iteratedDiff_sq`: spectral identity
  `(p (1 - p)) ^ |T| 𝔼_p[(Δ_T f)²] = ∑_{S ⊇ T} f̂_p(S)²`.
* `Cslib.BitString.two_param_bilinear_two_to_four`: two-parameter bilinear `2`-to-`4` kernel
  inequality for all `ρ` and `t > 0`.
* `Cslib.BitString.zero_slack_bilinear_two_to_four`,
  `Cslib.BitString.zero_slack_bilinear_eq_iteratedDiff_sum`,
  `Cslib.BitString.zero_slack_bilinear_eq_extremizer`: zero-slack bilinear `2`-to-`4` inequality
  for `0 < ρ < 1 / √3` with exact product extremizer.
* `Cslib.BitString.optBilinear_two_to_four`, `Cslib.BitString.optBilinearBeta_minimal`:
  optimal nonnegative bilinear `2`-to-`4` constant `β_*(p, ρ)` and its strict minimality.
* `Cslib.BitString.global_two_to_four_of_quartic`,
  `Cslib.BitString.global_two_to_four_inv_add_sqrt_three`,
  `Cslib.BitString.global_two_to_four_inv_add_sqrt_two`: `r`-global `2`-to-`4` hypercontractivity.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section Moments

variable {p : ℝ}

/-- The skewness `(2 p - 1) / √(p (1 - p))` of `biasedBasis p` under the `p`-biased bit law. -/
@[expose] noncomputable def biasedSkew (p : ℝ) : ℝ :=
  (2 * p - 1) / √(p * (1 - p))

/-- The maximum absolute value `M_p = √((1 - p_*) / p_*)` of `biasedBasis p`, where
`p_* = min p (1 - p)`. -/
@[expose] noncomputable def biasedMaxAbs (p : ℝ) : ℝ :=
  √((1 - min p (1 - p)) / min p (1 - p))

/-- Pointwise quadratic identity for the `p`-biased basis function:
`φ(b)² = 1 + λ_p φ(b)`. -/
theorem biasedBasis_sq_eq (hp : 0 < p) (hp1 : p < 1) (b : Bool) :
    biasedBasis p b ^ 2 = 1 + biasedSkew p * biasedBasis p b := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hne : √(p * (1 - p)) ≠ 0 := (Real.sqrt_pos.2 hpq).ne'
  cases b <;>
    simp only [biasedBasis, biasedSkew, biasedStd, signVal_false, signVal_true] <;>
    field_simp <;>
    grind [Real.sq_sqrt hpq.le]

/-- The third moment of `biasedBasis p` equals `biasedSkew p`. -/
theorem biasedBasis_cube_mean (hp : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedBasis p false ^ 3 + p * biasedBasis p true ^ 3 = biasedSkew p := by
  grind [biasedBasis_mean p, biasedBasis_sq_mean hp hp1,
    biasedBasis_sq_eq hp hp1 false, biasedBasis_sq_eq hp hp1 true]

/-- The fourth moment of `biasedBasis p` equals `1 + biasedSkew p ^ 2`. -/
theorem biasedBasis_pow_four_mean (hp : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedBasis p false ^ 4 + p * biasedBasis p true ^ 4 = 1 + biasedSkew p ^ 2 := by
  grind [biasedBasis_mean p, biasedBasis_sq_mean hp hp1,
    biasedBasis_sq_eq hp hp1 false, biasedBasis_sq_eq hp hp1 true]

/-- Exact one-coordinate fourth moment of an affine function of `biasedBasis p`:
`𝔼_p[(a + b φ_p)⁴] = a⁴ + 6 a² b² + 4 λ_p a b³ + (1 + λ_p²) b⁴`. -/
theorem biasedTwoPoint_pow_four_eq (hp : 0 < p) (hp1 : p < 1) (a b : ℝ) :
    (1 - p) * (a + b * biasedBasis p false) ^ 4 +
      p * (a + b * biasedBasis p true) ^ 4 =
      a ^ 4 + 6 * a ^ 2 * b ^ 2 + 4 * biasedSkew p * a * b ^ 3 +
        (1 + biasedSkew p ^ 2) * b ^ 4 := by
  grind [biasedBasis_mean p, biasedBasis_sq_mean hp hp1,
    biasedBasis_cube_mean hp hp1, biasedBasis_pow_four_mean hp hp1]

/-- The square of `biasedSkew p` multiplied by `p (1 - p)` is `(1 - 2 p)²`. -/
theorem pq_mul_biasedSkew_sq (hp : 0 < p) (hp1 : p < 1) :
    p * (1 - p) * biasedSkew p ^ 2 = (1 - 2 * p) ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  rw [biasedSkew, div_pow, Real.sq_sqrt hpq.le]
  field_simp [hpq.ne']
  ring

/-- `biasedMaxAbs p ≥ 1` for `0 < p < 1`. -/
theorem one_le_biasedMaxAbs (hp : 0 < p) (hp1 : p < 1) : 1 ≤ biasedMaxAbs p := by
  rw [biasedMaxAbs, Real.one_le_sqrt, one_le_div (lt_min hp (by linarith))]
  linarith [min_le_left p (1 - p), min_le_right p (1 - p)]

/-- Pointwise bound `|biasedBasis p b| ≤ biasedMaxAbs p`. -/
theorem abs_biasedBasis_le (hp : 0 < p) (hp1 : p < 1) (b : Bool) :
    |biasedBasis p b| ≤ biasedMaxAbs p := by
  have hq : 0 < 1 - p := by linarith
  have hm : 0 < min p (1 - p) := lt_min hp hq
  rw [biasedMaxAbs]
  cases b
  · rw [biasedBasis_false hp hp1, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (div_le_div₀ (by linarith [min_le_left p (1 - p)])
      (by linarith [min_le_right p (1 - p)]) hm (min_le_right p (1 - p)))
  · rw [biasedBasis_true hp hp1, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (div_le_div₀ (by linarith [min_le_left p (1 - p)])
      (by linarith [min_le_left p (1 - p)]) hm (min_le_left p (1 - p)))

/-- Moment bound `|𝔼[φ^k]| ≤ M_p^(k - 2)` for every integer `k ≥ 2`. -/
theorem abs_biasedBasis_pow_mean_le (hp : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ≤ k) :
    |(1 - p) * biasedBasis p false ^ k + p * biasedBasis p true ^ k| ≤
      biasedMaxAbs p ^ (k - 2) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hb (b : Bool) : |biasedBasis p b ^ k| ≤ biasedBasis p b ^ 2 * biasedMaxAbs p ^ (k - 2) := by
    rw [abs_pow]
    conv_lhs => rw [← Nat.add_sub_cancel' hk]
    rw [pow_add, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_biasedBasis_le hp hp1 b) _) (sq_nonneg _)
  have h1 := abs_add_le ((1 - p) * biasedBasis p false ^ k) (p * biasedBasis p true ^ k)
  rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hp.le] at h1
  have hsum : (1 - p) * (biasedBasis p false ^ 2 * biasedMaxAbs p ^ (k - 2)) +
      p * (biasedBasis p true ^ 2 * biasedMaxAbs p ^ (k - 2)) = biasedMaxAbs p ^ (k - 2) := by
    grind [biasedBasis_sq_mean hp hp1]
  nlinarith [hb false, hb true]

/-- Exact identity `M_p² p (1 - p) = (1 - min p (1 - p))² < 1`. -/
theorem biasedMaxAbs_sq_mul_pq (hp : 0 < p) (hp1 : p < 1) :
    biasedMaxAbs p ^ 2 * (p * (1 - p)) = (1 - min p (1 - p)) ^ 2 := by
  have hm : 0 < min p (1 - p) := lt_min hp (by linarith)
  rw [biasedMaxAbs, Real.sq_sqrt (div_nonneg (by linarith [min_le_left p (1 - p)]) hm.le)]
  rcases min_cases p (1 - p) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · field_simp
  · field_simp [show 1 - p ≠ 0 by linarith]
    ring

/-- Strict bound `M_p² p (1 - p) < 1` for `0 < p < 1`. -/
theorem biasedMaxAbs_sq_mul_pq_lt_one (hp : 0 < p) (hp1 : p < 1) :
    biasedMaxAbs p ^ 2 * (p * (1 - p)) < 1 := by
  rw [biasedMaxAbs_sq_mul_pq hp hp1]
  have hm : 0 < min p (1 - p) := lt_min hp (by linarith)
  nlinarith [min_le_left p (1 - p), min_le_right p (1 - p)]

end Moments

section Operators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of `bernoulliAverage` for nonnegative functions when `0 ≤ p ≤ 1`. -/
theorem bernoulliAverage_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ bernoulliAverage p f := by
  simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp hp1 hf

/-- Weighted Cauchy–Schwarz inequality under `bernoulliAverage p` for `0 ≤ p ≤ 1`. -/
theorem bernoulliAverage_mul_sq_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (u v : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => u x * v x) ^ 2 ≤
      bernoulliAverage p (fun x => u x ^ 2) * bernoulliAverage p (fun x => v x ^ 2) := by
  have hw (x : ι → Bool) : 0 ≤ bernoulliWeight p x :=
    prod_nonneg fun _ _ => by split_ifs <;> linarith
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun x => √(bernoulliWeight p x) * u x) (fun x => √(bernoulliWeight p x) * v x)
  have hsq (w : (ι → Bool) → ℝ) :
      ∑ x, (√(bernoulliWeight p x) * w x) ^ 2 = bernoulliAverage p fun x => w x ^ 2 :=
    sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hw x)]
  have hmul : ∑ x, (√(bernoulliWeight p x) * u x) * (√(bernoulliWeight p x) * v x) =
      bernoulliAverage p fun x => u x * v x :=
    sum_congr rfl fun x _ => by rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw x)]
  simpa only [hsq, hmul] using h

/-- The `p`-biased noise operator `(T_ρ f)(x) = ∑_S ρ ^ |S| f̂_p(S) φ_S(x)`. -/
@[expose] noncomputable def biasedNoiseOp (p ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S, ρ ^ S.card * biasedFourierCoeff p f S * biasedChi p S x

/-- At `p = 1 / 2`, `biasedNoiseOp` coincides with the uniform noise operator `noiseOp`. -/
theorem biasedNoiseOp_one_half (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp (1 / 2) ρ f x = noiseOp ρ f x := by
  rw [biasedNoiseOp, noiseOp_eq_sum]
  exact sum_congr rfl fun S _ => by rw [biasedFourierCoeff_one_half, biasedChi_one_half]

/-- At `ρ = 0`, the `p`-biased noise operator returns the constant `p`-biased expectation. -/
theorem biasedNoiseOp_zero (p : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p 0 f x = bernoulliAverage p f := by
  rw [biasedNoiseOp, sum_eq_single ∅ (fun S _ hS => by simp [hS]) (by simp)]
  simp

/-- At `ρ = 1` and `0 < p < 1`, the `p`-biased noise operator is the identity. -/
theorem biasedNoiseOp_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    biasedNoiseOp p 1 f = f :=
  funext fun x => by
    simp only [biasedNoiseOp, one_pow, one_mul, sum_biasedFourierCoeff_mul_biasedChi hp hp1]

/-- On the cube over no coordinates, the `p`-biased noise operator is the identity. -/
theorem biasedNoiseOp_of_isEmpty [IsEmpty ι] (p ρ : ℝ) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    biasedNoiseOp p ρ f x = f x := by
  have hu : (univ : Finset (Finset ι)) = {∅} := by
    ext S
    simp only [mem_univ, mem_singleton, true_iff, eq_empty_iff_forall_notMem]
    exact IsEmpty.elim ‹IsEmpty ι›
  simp only [biasedNoiseOp, hu, sum_singleton, card_empty, pow_zero, one_mul,
    biasedChi_empty, mul_one, biasedFourierCoeff_empty, bernoulliAverage,
    Fintype.sum_unique, bernoulliWeight, Fintype.prod_empty, one_mul]
  exact congrArg f (Subsingleton.elim _ _)

/-- Extracting the `S`-th biased Fourier coefficient of a linear combination of characters. -/
private theorem biasedFourierCoeff_sum_mul_biasedChi {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (c : Finset ι → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (fun x => ∑ T, c T * biasedChi p T x) S = c S := by
  simp only [biasedFourierCoeff, sum_mul, mul_assoc, bernoulliAverage_sum,
    bernoulliAverage_const_mul, bernoulliAverage_biasedChi_mul_biasedChi hp hp1,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

/-- The `p`-biased Fourier coefficients of `biasedNoiseOp p ρ f` are damped by `ρ ^ |S|`. -/
theorem biasedFourierCoeff_biasedNoiseOp {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (biasedNoiseOp p ρ f) S = ρ ^ S.card * biasedFourierCoeff p f S :=
  biasedFourierCoeff_sum_mul_biasedChi hp hp1 (fun T => ρ ^ T.card * biasedFourierCoeff p f T) S

/-- The `p`-biased `L^k` norm `(𝔼_p[|f| ^ k]) ^ (1 / k)`. -/
@[expose] noncomputable def biasedLpNorm (p : ℝ) (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  (bernoulliAverage p fun x => |f x| ^ k) ^ ((k : ℝ)⁻¹)

/-- The `p`-biased `L^2` norm squared equals `𝔼_p[f²]`. -/
theorem biasedLpNorm_two_sq {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    biasedLpNorm p 2 f ^ 2 = bernoulliAverage p fun x => f x ^ 2 := by
  have hnn : 0 ≤ bernoulliAverage p fun x => f x ^ 2 :=
    bernoulliAverage_nonneg hp hp1 fun x => sq_nonneg (f x)
  simp only [biasedLpNorm, sq_abs]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Nonnegativity of `biasedLpNorm`. -/
theorem biasedLpNorm_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (f : (ι → Bool) → ℝ) :
    0 ≤ biasedLpNorm p k f :=
  Real.rpow_nonneg (bernoulliAverage_nonneg hp hp1 fun _ => pow_nonneg (abs_nonneg _) k) _

/-- Even-moment monotonicity lifts `𝔼_p[g ^ (2 m)] ≤ (𝔼_p[f²]) ^ m` to
`biasedLpNorm p (2 * m) g ≤ biasedLpNorm p 2 f`. -/
theorem biasedLpNorm_even_le_two {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    {f g : (ι → Bool) → ℝ}
    (h : bernoulliAverage p (fun x => g x ^ (2 * m)) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ m) :
    biasedLpNorm p (2 * m) g ≤ biasedLpNorm p 2 f := by
  have hf : 0 ≤ bernoulliAverage p fun x => f x ^ 2 :=
    bernoulliAverage_nonneg hp hp1 fun x => sq_nonneg (f x)
  have hg : 0 ≤ bernoulliAverage p fun x => g x ^ (2 * m) :=
    bernoulliAverage_nonneg hp hp1 fun x => (even_two_mul m).pow_nonneg (g x)
  simp only [biasedLpNorm, (even_two_mul m).pow_abs, sq_abs]
  refine (Real.rpow_le_rpow hg h (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hf]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Iterated discrete coordinate difference `Δ_S f(x) = ∑_{T ⊆ S} (-1)^{|S| - |T|} f(x^{S → T})`,
where `x^{S → T}` sets coordinate `i ∈ S` to `true` iff `i ∈ T`. -/
@[expose] noncomputable def iteratedDiff (S : Finset ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    f fun i => if i ∈ S then decide (i ∈ T) else x i

omit [Fintype ι] in
/-- The empty iterated difference is the function itself. -/
@[simp] theorem iteratedDiff_empty (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff ∅ f x = f x := by
  simp [iteratedDiff]

omit [Fintype ι] in
/-- The singleton iterated difference is `f(x^{i → true}) - f(x^{i → false})`. -/
theorem iteratedDiff_singleton (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff {i} f x = f (update x i true) - f (update x i false) := by
  have hp : ({i} : Finset ι).powerset = {∅, {i}} := by
    ext T
    simp [Finset.subset_singleton_iff]
  have hupd (T : Finset ι) :
      (fun j => if j ∈ ({i} : Finset ι) then decide (j ∈ T) else x j) =
        update x i (decide (i ∈ T)) :=
    funext fun j => by by_cases hj : j = i <;> simp [hj]
  rw [iteratedDiff, hp, sum_pair (Finset.singleton_nonempty i).ne_empty.symm, hupd, hupd]
  simp only [card_singleton, card_empty, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero,
    notMem_empty, mem_singleton, decide_false, decide_true]
  ring

omit [Fintype ι] in
/-- Direct bridge to canonical `Cslib.BitString.derivative`:
`Δ_{i} f(x) = -2 · D_i f(x)`. -/
theorem iteratedDiff_singleton_eq_neg_two_mul_derivative (i : ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    iteratedDiff {i} f x = -2 * derivative i f x := by
  rw [iteratedDiff_singleton, derivative]
  ring

omit [Fintype ι] in
/-- Inserting a fresh coordinate `i ∉ S` composes `iteratedDiff S` with `iteratedDiff {i}`. -/
theorem iteratedDiff_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    iteratedDiff (insert i S) f x = iteratedDiff S (iteratedDiff {i} f) x := by
  rw [iteratedDiff, iteratedDiff, Finset.sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have hiT : i ∉ T := fun h => hi (mem_powerset.1 hT h)
  have hsub1 : (insert i S).card - T.card = S.card - T.card + 1 := by
    have := card_le_card (mem_powerset.1 hT)
    rw [card_insert_of_notMem hi]
    omega
  have hsub2 : (insert i S).card - (insert i T).card = S.card - T.card := by
    rw [card_insert_of_notMem hi, card_insert_of_notMem hiT]
    omega
  have hupd0 : (fun j => if j ∈ insert i S then decide (j ∈ T) else x j) =
      update (fun j => if j ∈ S then decide (j ∈ T) else x j) i false :=
    funext fun j => by by_cases hj : j = i <;> simp [hj, hiT]
  have hupd1 : (fun j => if j ∈ insert i S then decide (j ∈ insert i T) else x j) =
      update (fun j => if j ∈ S then decide (j ∈ T) else x j) i true :=
    funext fun j => by by_cases hj : j = i <;> simp [hj]
  rw [hsub1, hsub2, hupd0, hupd1, pow_succ, iteratedDiff_singleton]
  ring

omit [Fintype ι] in
/-- Linearity of `iteratedDiff` on finite sums. -/
theorem iteratedDiff_sum {κ : Type*} (U : Finset κ) (S : Finset ι)
    (F : κ → (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff S (fun y => ∑ k ∈ U, F k y) x = ∑ k ∈ U, iteratedDiff S (F k) x := by
  simp only [iteratedDiff, mul_sum]
  exact sum_comm

omit [Fintype ι] in
/-- Scalar multiplication commutes with `iteratedDiff`. -/
theorem iteratedDiff_const_mul (S : Finset ι) (c : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff S (fun y => c * f y) x = c * iteratedDiff S f x := by
  sum_ring [iteratedDiff]

omit [Fintype ι] in
/-- Action of a single coordinate difference on a biased character. -/
theorem iteratedDiff_singleton_biasedChi {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (i : ι)
    (S : Finset ι) (x : ι → Bool) :
    iteratedDiff {i} (biasedChi p S) x =
      if i ∈ S then -(√(p * (1 - p)))⁻¹ * biasedChi p (S.erase i) x else 0 := by
  have _ := And.intro hp hp1
  rw [iteratedDiff_singleton]
  by_cases hi : i ∈ S
  · have hprod (b : Bool) : biasedChi p S (update x i b) =
        biasedBasis p b * biasedChi p (S.erase i) x := by
      unfold biasedChi
      rw [← mul_prod_erase S _ hi, update_self]
      exact congrArg (biasedBasis p b * ·)
        (prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
    rw [ite_eq_left hi, hprod, hprod, ← sub_mul]
    congr 1
    simp only [biasedBasis, biasedStd, signVal_true, signVal_false, div_eq_mul_inv, mul_inv]
    ring
  · have hprod (b : Bool) : biasedChi p S (update x i b) = biasedChi p S x :=
      prod_congr rfl fun j hj => by rw [update_of_ne fun (h : j = i) => hi (h ▸ hj)]
    simp only [ite_eq_right hi, hprod, sub_self]

omit [Fintype ι] in
/-- Action of `iteratedDiff T` on a biased character `biasedChi p S`. -/
theorem iteratedDiff_biasedChi {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (T S : Finset ι)
    (x : ι → Bool) :
    iteratedDiff T (biasedChi p S) x =
      if T ⊆ S then (-(√(p * (1 - p)))⁻¹) ^ T.card * biasedChi p (S \ T) x else 0 := by
  induction T using Finset.induction_on generalizing S x with
  | empty => simp
  | @insert i T hi ih =>
    rw [iteratedDiff_insert hi, funext (iteratedDiff_singleton_biasedChi hp hp1 i S)]
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte, iteratedDiff_const_mul, ih, Finset.insert_subset_iff, true_and,
        Finset.subset_erase, hi, not_false_eq_true, and_true, Finset.erase_sdiff_comm,
        ← Finset.sdiff_insert, card_insert_of_notMem hi, pow_succ']
      split_ifs <;> ring
    · have hnot : ¬ insert i T ⊆ S := fun h => hiS (h (mem_insert_self i T))
      simp [hiS, hnot, iteratedDiff]

/-- Spectral expansion of `iteratedDiff T f` in the `p`-biased Fourier basis. -/
theorem iteratedDiff_eq_sum_biasedFourierCoeff {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (T : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff T f x = (-(√(p * (1 - p)))⁻¹) ^ T.card *
      ∑ S with T ⊆ S, biasedFourierCoeff p f S * biasedChi p (S \ T) x := by
  conv_lhs =>
    rw [show f = fun y => ∑ S, biasedFourierCoeff p f S * biasedChi p S y from
      funext fun y => (sum_biasedFourierCoeff_mul_biasedChi hp hp1 f y).symm]
  simp only [iteratedDiff_sum, iteratedDiff_const_mul, iteratedDiff_biasedChi hp hp1,
    mul_ite, mul_zero, sum_ite, sum_const_zero, add_zero, mul_sum, mul_left_comm]

/-- Exact spectral identity for `p`-biased iterated differences:
`(p (1 - p)) ^ |T| 𝔼_p[(Δ_T f)²] = ∑_{S ⊇ T} f̂_p(S)²`. -/
theorem pq_pow_mul_bernoulliAverage_iteratedDiff_sq {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (T : Finset ι) (f : (ι → Bool) → ℝ) :
    (p * (1 - p)) ^ T.card * bernoulliAverage p (fun x => iteratedDiff T f x ^ 2) =
      ∑ S with T ⊆ S, biasedFourierCoeff p f S ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hsq : p ^ T.card * (1 - p) ^ T.card * (-(√(p * (1 - p)))⁻¹) ^ (2 * T.card) = 1 := by
    rw [← mul_pow, pow_mul, neg_sq, inv_pow, Real.sq_sqrt hpq.le, ← mul_pow,
      mul_inv_cancel₀ hpq.ne', one_pow]
  have hmul (S U : Finset ι) (x : ι → Bool) :
      biasedFourierCoeff p f S * biasedChi p (S \ T) x *
          (biasedFourierCoeff p f U * biasedChi p (U \ T) x) =
        (biasedFourierCoeff p f S * biasedFourierCoeff p f U) *
          (biasedChi p (S \ T) x * biasedChi p (U \ T) x) := by ring
  simp_rw [iteratedDiff_eq_sum_biasedFourierCoeff hp hp1, mul_pow, ← pow_mul, mul_comm T.card 2,
    bernoulliAverage_const_mul, ← mul_assoc, hsq, one_mul, sq, Finset.sum_mul_sum, hmul,
    bernoulliAverage_sum, bernoulliAverage_const_mul,
    bernoulliAverage_biasedChi_mul_biasedChi hp hp1, mul_ite, mul_one, mul_zero]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_eq_single S _ (fun h => absurd hS h), ite_eq_left rfl]
  intro U hU hUS
  have hne : S \ T ≠ U \ T := fun h => hUS <| by
    rw [← Finset.sdiff_union_of_subset (mem_filter.1 hS).2,
      ← Finset.sdiff_union_of_subset (mem_filter.1 hU).2, h]
  exact ite_eq_right hne

/-- A function `f` is `r`-global under `μ_p` if `𝔼_p[(Δ_S f)²] ≤ r^(2|S|) 𝔼_p[f²]` for all `S`. -/
@[expose] def IsGlobal (p r : ℝ) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ S : Finset ι,
    bernoulliAverage p (fun x => iteratedDiff S f x ^ 2) ≤
      r ^ (2 * S.card) * bernoulliAverage p (fun x => f x ^ 2)

/-- Equivalent spectral bound for `r`-global functions:
`∑_{S ⊇ T} f̂_p(S)² ≤ (p (1 - p) r²) ^ |T| 𝔼_p[f²]`. -/
theorem sum_biasedFourierCoeff_sq_le_of_isGlobal {p r : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) (T : Finset ι) :
    ∑ S with T ⊆ S, biasedFourierCoeff p f S ^ 2 ≤
      (p * (1 - p) * r ^ 2) ^ T.card * bernoulliAverage p (fun x => f x ^ 2) := by
  rw [← pq_pow_mul_bernoulliAverage_iteratedDiff_sq hp hp1]
  have hpq : 0 ≤ (p * (1 - p)) ^ T.card := pow_nonneg (mul_pos hp (by linarith)).le _
  refine (mul_le_mul_of_nonneg_left (hf T) hpq).trans_eq ?_
  rw [pow_mul, ← mul_assoc, ← mul_pow]

end Operators

section Reindex

/-- Coordinate reindexing identity for biased characters. -/
private theorem biasedChi_reindex {ι κ : Type*}
    (e : ι ≃ κ) (p : ℝ) (S : Finset κ) (x : ι → Bool) :
    biasedChi p (S.map e.symm.toEmbedding) x = biasedChi p S (fun j => x (e.symm j)) := by
  simp [biasedChi]

/-- Coordinate reindexing identity for biased Fourier coefficients. -/
theorem biasedFourierCoeff_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (p : ℝ) (f : (κ → Bool) → ℝ) (S : Finset κ) :
    biasedFourierCoeff p (fun x : ι → Bool => f (fun j => x (e.symm j)))
      (S.map e.symm.toEmbedding) = biasedFourierCoeff p f S := by
  unfold biasedFourierCoeff
  simp_rw [biasedChi_reindex]
  exact bernoulliAverage_reindex e p (fun y => f y * biasedChi p S y)

/-- The `p`-biased noise operator commutes with coordinate reindexing. -/
theorem biasedNoiseOp_comp_arrowCongr {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (p ρ : ℝ) (f : (κ → Bool) → ℝ)
    (x : ι → Bool) :
    biasedNoiseOp p ρ (fun y : ι → Bool => f fun j => y (e.symm j)) x =
      biasedNoiseOp p ρ f fun j => x (e.symm j) := by
  unfold biasedNoiseOp
  rw [← (Equiv.finsetCongr e.symm).sum_comp]
  refine sum_congr rfl fun S _ => ?_
  simp only [Equiv.finsetCongr_apply, card_map, biasedFourierCoeff_reindex, biasedChi_reindex]

end Reindex

section CoordinateSplit

/-- The `0`-th coordinate conditional mean `f₀(x') = (1 - p) f(false, x') + p f(true, x')`. -/
@[expose] def biasedSplitZero {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  (1 - p) * f (Fin.cons false x) + p * f (Fin.cons true x)

/-- The `0`-th coordinate biased slope `f₁(x') = √(p (1 - p)) (f(false, x') - f(true, x'))`. -/
@[expose] noncomputable def biasedSplitOne {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  √(p * (1 - p)) * (f (Fin.cons false x) - f (Fin.cons true x))

/-- Pointwise decomposition `f(b, x') = f₀(x') + φ(b) f₁(x')`. -/
theorem biasedSplit_decomp {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (x : Fin n → Bool) :
    f (Fin.cons b x) = biasedSplitZero p f x + biasedBasis p b * biasedSplitOne p f x := by
  have hne : √(p * (1 - p)) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hp (by linarith))).ne'
  cases b <;>
    simp only [biasedSplitZero, biasedSplitOne, biasedBasis, biasedStd, signVal_false,
      signVal_true] <;>
    field_simp <;>
    ring

/-- Lifting a subset of `Fin n` to `Fin (n + 1)` without coordinate `0`. -/
private def liftSet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.map (Fin.succEmb n)

/-- Lifting a subset of `Fin n` to `Fin (n + 1)` with coordinate `0` inserted. -/
private def consSet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert 0 (liftSet S)

private theorem zero_notMem_liftSet {n : ℕ} (S : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∉ liftSet S := by
  simp [liftSet]

private theorem biasedChi_liftSet {n : ℕ} (p : ℝ) (S : Finset (Fin n)) (b : Bool)
    (x : Fin n → Bool) :
    biasedChi p (liftSet S) (Fin.cons b x) = biasedChi p S x := by
  simp [biasedChi, liftSet]

private theorem biasedChi_consSet {n : ℕ} (p : ℝ) (S : Finset (Fin n)) (b : Bool)
    (x : Fin n → Bool) :
    biasedChi p (consSet S) (Fin.cons b x) = biasedBasis p b * biasedChi p S x := by
  rw [consSet, biasedChi, prod_insert (zero_notMem_liftSet S), Fin.cons_zero]
  exact congrArg (biasedBasis p b * ·) (biasedChi_liftSet p S b x)

/-- Expresses `biasedSplitOne` directly as a `biasedBasis`-weighted combination for every `p`. -/
private theorem biasedSplitOne_eq_biasedBasis_sum {n : ℕ} (p : ℝ)
    (f : (Fin (n + 1) → Bool) → ℝ) (x : Fin n → Bool) :
    biasedSplitOne p f x =
      (1 - p) * biasedBasis p false * f (Fin.cons false x) +
        p * biasedBasis p true * f (Fin.cons true x) := by
  rw [biasedSplitOne, biasedBasis, biasedBasis, biasedStd, signVal_false, signVal_true]
  by_cases h : 0 < p * (1 - p)
  · have hne : √(p * (1 - p)) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    field_simp
    grind [Real.sq_sqrt h.le]
  · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.1 h)]

private theorem biasedFourierCoeff_liftSet {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (S : Finset (Fin n)) :
    biasedFourierCoeff p f (liftSet S) = biasedFourierCoeff p (biasedSplitZero p f) S := by
  simp only [biasedFourierCoeff, bernoulliAverage_cons, biasedChi_liftSet, biasedSplitZero,
    add_mul, bernoulliAverage_add, ← bernoulliAverage_const_mul]
  congr 1 <;> exact congrArg (bernoulliAverage p) (funext fun z => by ring)

private theorem biasedFourierCoeff_consSet {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (S : Finset (Fin n)) :
    biasedFourierCoeff p f (consSet S) = biasedFourierCoeff p (biasedSplitOne p f) S := by
  simp only [biasedFourierCoeff, bernoulliAverage_cons, biasedChi_consSet,
    biasedSplitOne_eq_biasedBasis_sum, add_mul, bernoulliAverage_add,
    ← bernoulliAverage_const_mul]
  congr 1 <;> exact congrArg (bernoulliAverage p) (funext fun z => by ring)

/-- Fourier coefficients of `biasedSplitZero p f` are the coefficients of `f` on subsets
avoiding coordinate `0`. -/
theorem biasedFourierCoeff_biasedSplitZero {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : (Fin (n + 1) → Bool) → ℝ) (S : Finset (Fin n)) :
    biasedFourierCoeff p (biasedSplitZero p f) S =
      biasedFourierCoeff p f (S.map (Fin.succEmb n)) := by
  have _ := And.intro hp hp1
  exact (biasedFourierCoeff_liftSet p f S).symm

/-- Fourier coefficients of `biasedSplitOne p f` are the coefficients of `f` on subsets
containing coordinate `0`. -/
theorem biasedFourierCoeff_biasedSplitOne {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : (Fin (n + 1) → Bool) → ℝ) (S : Finset (Fin n)) :
    biasedFourierCoeff p (biasedSplitOne p f) S =
      biasedFourierCoeff p f (insert 0 (S.map (Fin.succEmb n))) := by
  have _ := And.intro hp hp1
  exact (biasedFourierCoeff_consSet p f S).symm

/-- Splitting a sum over `Finset (Fin (n + 1))` by membership of `0`. -/
private theorem sum_finset_fin_succ {n : ℕ} (F : Finset (Fin (n + 1)) → ℝ) :
    ∑ S : Finset (Fin (n + 1)), F S =
      ∑ S' : Finset (Fin n), F (liftSet S') + ∑ S' : Finset (Fin n), F (consSet S') := by
  have huniv : (univ : Finset (Fin (n + 1))) = insert 0 (liftSet univ) := by
    ext i
    refine Fin.cases (by simp) (fun j => by simp [liftSet]) i
  have hpow : (liftSet (univ : Finset (Fin n))).powerset =
      univ.map (Finset.mapEmbedding (Fin.succEmb n)).toEmbedding := by
    ext S
    simp only [mem_powerset, mem_map, mem_univ, true_and]
    refine ⟨fun hS => ⟨S.preimage Fin.succ (Fin.succ_injective n).injOn, ?_⟩,
      fun ⟨T, hT⟩ => hT ▸ Finset.map_subset_map.2 (subset_univ T)⟩
    ext i
    refine Fin.cases ?_ (fun j => by simp) i
    exact iff_of_false (by simp) fun h0 => zero_notMem_liftSet _ (hS h0)
  rw [← powerset_univ, huniv, Finset.sum_powerset_insert (zero_notMem_liftSet _), hpow,
    sum_map, sum_map]
  rfl

/-- Splitting the `p`-biased noise operator along coordinate `0`:
`(T_ρ f)(b, x) = (T_ρ f₀)(x) + φ_p(b) · ρ (T_ρ f₁)(x)`. -/
theorem biasedNoiseOp_cons {n : ℕ} (p ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (b : Bool) (x : Fin n → Bool) :
    biasedNoiseOp p ρ f (Fin.cons b x) =
      biasedNoiseOp p ρ (biasedSplitZero p f) x +
        biasedBasis p b * (ρ * biasedNoiseOp p ρ (biasedSplitOne p f) x) := by
  unfold biasedNoiseOp
  rw [sum_finset_fin_succ, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun S' _ => ?_
  · rw [biasedChi_liftSet, biasedFourierCoeff_liftSet, liftSet, card_map]
  · rw [biasedChi_consSet, biasedFourierCoeff_consSet, consSet,
      card_insert_of_notMem (zero_notMem_liftSet S'), liftSet, card_map, pow_succ]
    ring

/-- Orthogonal `L²` decomposition of `f` along coordinate `0` into `biasedSplitZero` and
`biasedSplitOne`. -/
theorem bernoulliAverage_sq_eq_biasedSplit {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x ^ 2) =
      bernoulliAverage p (fun x => biasedSplitZero p f x ^ 2) +
        bernoulliAverage p (fun x => biasedSplitOne p f x ^ 2) := by
  rw [bernoulliAverage_cons, ← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul,
    ← bernoulliAverage_add, ← bernoulliAverage_add]
  refine congrArg (bernoulliAverage p) (funext fun x => ?_)
  simp only [biasedSplitZero, biasedSplitOne, mul_pow,
    Real.sq_sqrt (mul_nonneg hp (sub_nonneg.2 hp1))]
  ring

/-- One-coordinate `(2, 4)` tensorization step: given a one-coordinate bound
`𝔼_p[(a + ρ b φ_p)⁴] ≤ C (a² + b²)²` (`C ≥ 0`) and `(2, 4)` bounds on `biasedSplitZero p f` and
`biasedSplitOne p f` with factor `K ≥ 0`, the `(2, 4)` bound lifts to `f` with factor `C * K`. -/
theorem bernoulliAverage_biasedNoiseOp_pow_four_step {n : ℕ} {p ρ C K : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (h1 : ∀ a b : ℝ,
      (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4 ≤ C * (a ^ 2 + b ^ 2) ^ 2)
    {f : (Fin (n + 1) → Bool) → ℝ}
    (h0 : bernoulliAverage p (fun x => biasedNoiseOp p ρ (biasedSplitZero p f) x ^ 4) ≤
      K * bernoulliAverage p (fun x => biasedSplitZero p f x ^ 2) ^ 2)
    (h1' : bernoulliAverage p (fun x => biasedNoiseOp p ρ (biasedSplitOne p f) x ^ 4) ≤
      K * bernoulliAverage p (fun x => biasedSplitOne p f x ^ 2) ^ 2) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      (C * K) * bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  set g₀ := biasedNoiseOp p ρ (biasedSplitZero p f)
  set g₁ := biasedNoiseOp p ρ (biasedSplitOne p f)
  have hstep : bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      C * (bernoulliAverage p (fun y => g₀ y ^ 4) +
        2 * bernoulliAverage p (fun y => g₀ y ^ 2 * g₁ y ^ 2) +
        bernoulliAverage p (fun y => g₁ y ^ 4)) := by
    rw [bernoulliAverage_cons]
    simp_rw [biasedNoiseOp_cons]
    rw [← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul, ← bernoulliAverage_add]
    refine (bernoulliAverage_mono hp hp1 fun y => by
      simpa only [mul_comm (biasedBasis p _), mul_assoc, mul_left_comm ρ] using
        h1 (g₀ y) (g₁ y)).trans_eq ?_
    simp_rw [show ∀ y, C * (g₀ y ^ 2 + g₁ y ^ 2) ^ 2 =
      C * g₀ y ^ 4 + (2 * C * (g₀ y ^ 2 * g₁ y ^ 2) + C * g₁ y ^ 4) from fun _ => by ring,
      bernoulliAverage_add, bernoulliAverage_const_mul]
    ring
  have hcs : bernoulliAverage p (fun y => g₀ y ^ 2 * g₁ y ^ 2) ^ 2 ≤
      bernoulliAverage p (fun y => g₀ y ^ 4) * bernoulliAverage p (fun y => g₁ y ^ 4) := by
    have h4 (u : (Fin n → Bool) → ℝ) :
        (fun y => (u y ^ 2) ^ 2) = fun y => u y ^ 4 := funext fun y => by ring
    have h := bernoulliAverage_mul_sq_le hp hp1 (fun y => g₀ y ^ 2) (fun y => g₁ y ^ 2)
    rwa [h4 g₀, h4 g₁] at h
  have hX := bernoulliAverage_nonneg hp hp1 fun y => sq_nonneg (biasedSplitZero p f y)
  have hY := bernoulliAverage_nonneg hp hp1 fun y => sq_nonneg (biasedSplitOne p f y)
  have hB := bernoulliAverage_nonneg hp hp1 fun y => show 0 ≤ g₁ y ^ 4 by positivity
  have hM : bernoulliAverage p (fun y => g₀ y ^ 2 * g₁ y ^ 2) ≤
      K * (bernoulliAverage p (fun y => biasedSplitZero p f y ^ 2) *
        bernoulliAverage p (fun y => biasedSplitOne p f y ^ 2)) :=
    le_of_sq_le_sq (hcs.trans ((mul_le_mul h0 h1' hB (by positivity)).trans_eq (by ring)))
      (by positivity)
  have hsum : bernoulliAverage p (fun y => g₀ y ^ 4) +
      2 * bernoulliAverage p (fun y => g₀ y ^ 2 * g₁ y ^ 2) +
      bernoulliAverage p (fun y => g₁ y ^ 4) ≤
      K * (bernoulliAverage p (fun y => biasedSplitZero p f y ^ 2) +
        bernoulliAverage p (fun y => biasedSplitOne p f y ^ 2)) ^ 2 := by
    nlinarith [h0, h1', hM]
  rw [bernoulliAverage_sq_eq_biasedSplit hp hp1 f]
  exact hstep.trans <| (mul_le_mul_of_nonneg_left hsum hC).trans_eq (by ring)

/-- Inductive `(2, 4)` tensorization on `Fin n` from a one-coordinate bound with factor `C ≥ 0`. -/
private theorem bernoulliAverage_biasedNoiseOp_pow_four_le_fin {p ρ C : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C)
    (h1 : ∀ a b : ℝ,
      (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4 ≤ C * (a ^ 2 + b ^ 2) ^ 2) :
    ∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
        C ^ n * bernoulliAverage p (fun x => f x ^ 2) ^ 2
  | 0, f => by
    simp only [pow_zero, one_mul, biasedNoiseOp_of_isEmpty, bernoulliAverage,
      Fintype.sum_unique, bernoulliWeight, Fintype.prod_empty, one_mul]
    exact le_of_eq (by ring)
  | n + 1, f => by
    rw [pow_succ']
    exact bernoulliAverage_biasedNoiseOp_pow_four_step hp hp1 hC (pow_nonneg hC n) h1
      (bernoulliAverage_biasedNoiseOp_pow_four_le_fin hp hp1 hC h1 (biasedSplitZero p f))
      (bernoulliAverage_biasedNoiseOp_pow_four_le_fin hp hp1 hC h1 (biasedSplitOne p f))

/-- **General `p`-biased `(2, 4)` hypercontractivity tensorization (with per-coordinate factor)**:
for `0 ≤ p ≤ 1` and `0 ≤ C`, if the one-coordinate inequality
`𝔼_p[(a + ρ b φ_p)⁴] ≤ C (a² + b²)²` holds for all `a, b ∈ ℝ`, then
`𝔼_p[(T_ρ^{(p)} f)⁴] ≤ C ^ |ι| (𝔼_p[f²])²` holds on every finite Boolean cube `ι → Bool`. -/
theorem bernoulliAverage_biasedNoiseOp_pow_four_le_of_twoPoint_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ C : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C)
    (h1 : ∀ a b : ℝ,
      (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4 ≤ C * (a ^ 2 + b ^ 2) ^ 2)
    (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      C ^ Fintype.card ι * bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f' : (Fin (Fintype.card ι) → Bool) → ℝ := fun x => f fun j => x (e.symm j)
  have h := bernoulliAverage_biasedNoiseOp_pow_four_le_fin hp hp1 hC h1 f'
  simp_rw [f', biasedNoiseOp_comp_arrowCongr e] at h
  rwa [bernoulliAverage_reindex e p fun y => biasedNoiseOp p ρ f y ^ 4,
    bernoulliAverage_reindex e p fun y => f y ^ 2] at h

/-- **General `p`-biased `(2, 4)` hypercontractivity tensorization**: for `0 ≤ p ≤ 1`, if the
one-coordinate inequality `𝔼_p[(a + ρ b φ_p)⁴] ≤ (a² + b²)²` holds for all `a, b ∈ ℝ`, then
`𝔼_p[(T_ρ^{(p)} f)⁴] ≤ (𝔼_p[f²])²` holds on every finite Boolean cube `ι → Bool`. -/
theorem bernoulliAverage_biasedNoiseOp_pow_four_le_of_twoPoint
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : ∀ a b : ℝ,
      (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2)
    (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  simpa only [one_pow, one_mul] using
    bernoulliAverage_biasedNoiseOp_pow_four_le_of_twoPoint_mul hp hp1 zero_le_one
      (fun a b => by simpa only [one_mul] using h1 a b) f

end CoordinateSplit

section BilinearTwoToFour

/-- The symmetric-difference weight `γ(ρ, t) = (3 + t⁻¹) ρ²` in the two-parameter bilinear
`2`-to-`4` kernel. -/
@[expose] noncomputable def twoParamGamma (ρ t : ℝ) : ℝ :=
  (3 + t⁻¹) * ρ ^ 2

/-- The intersection weight `β(ρ, p, t) = (1 + (1 + 2 t) λ_p²) ρ⁴` in the two-parameter bilinear
`2`-to-`4` kernel. -/
@[expose] noncomputable def twoParamBeta (p ρ t : ℝ) : ℝ :=
  (1 + (1 + 2 * t) * biasedSkew p ^ 2) * ρ ^ 4

/-- The zero-slack intersection weight `β*(ρ, p) = ρ⁴ (1 + (1 - ρ²) / (1 - 3 ρ²) · λ_p²)`. -/
@[expose] noncomputable def zeroSlackBeta (p ρ : ℝ) : ℝ :=
  ρ ^ 4 * (1 + (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * biasedSkew p ^ 2)

/-- The optimal nonnegative constant
`β_*(p, ρ) = max(0, ρ⁴ (1 - ρ²) / (1 - 3 ρ²) · (1 - 2 p)² - (1 - ρ⁴) p (1 - p))`. -/
@[expose] noncomputable def optBilinearBeta (p ρ : ℝ) : ℝ :=
  max 0 (ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 2 * p) ^ 2 - (1 - ρ ^ 4) * (p * (1 - p)))

/-- The tensor-product extremizer `F_n(x) = ∏_i (1 + c_* φ_i(x))` with
`c_* = (1 - 3 ρ²) / (λ_p ρ³)` attaining exact equality in the zero-slack bilinear inequality. -/
@[expose] noncomputable def biasedExtremizer {ι : Type*} [Fintype ι] (p ρ : ℝ)
    (x : ι → Bool) : ℝ :=
  ∏ i : ι, (1 + (1 - 3 * ρ ^ 2) / (biasedSkew p * ρ ^ 3) * biasedBasis p (x i))

/-- Exact one-coordinate expansion of `𝔼_φ[(A + φ B)² (C + φ D)²]`. -/
private theorem one_coord_fourth_expect {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (A B C D : ℝ) :
    (1 - p) * ((A + biasedBasis p false * B) ^ 2 * (C + biasedBasis p false * D) ^ 2) +
      p * ((A + biasedBasis p true * B) ^ 2 * (C + biasedBasis p true * D) ^ 2) =
      A ^ 2 * C ^ 2 + A ^ 2 * D ^ 2 + B ^ 2 * C ^ 2 + 4 * A * B * C * D +
        2 * biasedSkew p * (A * B * D ^ 2 + B ^ 2 * C * D) +
        (1 + biasedSkew p ^ 2) * B ^ 2 * D ^ 2 := by
  grind [biasedBasis_mean p, biasedBasis_sq_mean hp hp1,
    biasedBasis_cube_mean hp hp1, biasedBasis_pow_four_mean hp hp1]

/-- Elementary three-square bound for a single coordinate in the two-parameter `2`-to-`4` kernel. -/
private theorem one_coord_two_param_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ} (ht : 0 < t)
    (A B C D : ℝ) :
    (1 - p) * ((A + biasedBasis p false * B) ^ 2 * (C + biasedBasis p false * D) ^ 2) +
      p * ((A + biasedBasis p true * B) ^ 2 * (C + biasedBasis p true * D) ^ 2) ≤
      A ^ 2 * C ^ 2 + (3 + t⁻¹) * (A ^ 2 * D ^ 2 + B ^ 2 * C ^ 2) +
        (1 + (1 + 2 * t) * biasedSkew p ^ 2) * B ^ 2 * D ^ 2 := by
  rw [one_coord_fourth_expect hp hp1, ← sub_nonneg]
  refine le_of_le_of_eq (by positivity : 0 ≤ 2 * (A * D - B * C) ^ 2 +
    t⁻¹ * (A * D - t * biasedSkew p * B * D) ^ 2 +
    t⁻¹ * (B * C - t * biasedSkew p * B * D) ^ 2) ?_
  field_simp
  ring

private theorem finset_map_symmDiff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (U V : Finset α) :
    symmDiff (U.map e) (V.map e) = (symmDiff U V).map e := by
  ext b
  simp only [Finset.mem_symmDiff, Finset.mem_map]
  grind [e.injective]

private theorem card_lift_lift {n : ℕ} (U' V' : Finset (Fin n)) :
    (liftSet U' ∩ liftSet V').card = (U' ∩ V').card ∧
    (symmDiff (liftSet U') (liftSet V')).card = (symmDiff U' V').card := by
  rw [liftSet, liftSet, ← Finset.map_inter, finset_map_symmDiff, card_map, card_map]
  exact ⟨rfl, rfl⟩

private theorem card_lift_cons {n : ℕ} (U' V' : Finset (Fin n)) :
    (liftSet U' ∩ consSet V').card = (U' ∩ V').card ∧
    (symmDiff (liftSet U') (consSet V')).card = (symmDiff U' V').card + 1 := by
  have hsd : symmDiff (liftSet U') (consSet V') =
      insert 0 (symmDiff (liftSet U') (liftSet V')) := by
    ext i
    simp only [consSet, Finset.mem_symmDiff, mem_insert]
    grind [zero_notMem_liftSet U', zero_notMem_liftSet V']
  rw [hsd, consSet, Finset.inter_insert_of_notMem (zero_notMem_liftSet U'),
    card_insert_of_notMem (by simp [Finset.mem_symmDiff, zero_notMem_liftSet]),
    (card_lift_lift U' V').1, (card_lift_lift U' V').2]
  exact ⟨rfl, rfl⟩

private theorem card_cons_cons {n : ℕ} (U' V' : Finset (Fin n)) :
    (consSet U' ∩ consSet V').card = (U' ∩ V').card + 1 ∧
    (symmDiff (consSet U') (consSet V')).card = (symmDiff U' V').card := by
  have hsd : symmDiff (consSet U') (consSet V') = symmDiff (liftSet U') (liftSet V') := by
    ext i
    simp only [consSet, Finset.mem_symmDiff, mem_insert]
    grind [zero_notMem_liftSet U', zero_notMem_liftSet V']
  rw [hsd, consSet, consSet, Finset.insert_inter_of_mem (mem_insert_self 0 _),
    Finset.inter_insert_of_notMem (zero_notMem_liftSet U'),
    card_insert_of_notMem fun h => zero_notMem_liftSet U' (mem_inter.1 h).1,
    (card_lift_lift U' V').1, (card_lift_lift U' V').2]
  exact ⟨rfl, rfl⟩

/-- One-coordinate step for the two-parameter bilinear `2`-to-`4` kernel on `Fin (n + 1)`. -/
private theorem two_param_bilinear_step {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {ρ t : ℝ} (ht : 0 < t) (g h : (Fin (n + 1) → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2 * biasedNoiseOp p ρ h x ^ 2) ≤
      bernoulliAverage p (fun x => biasedNoiseOp p ρ (biasedSplitZero p g) x ^ 2 *
        biasedNoiseOp p ρ (biasedSplitZero p h) x ^ 2) +
      twoParamGamma ρ t * bernoulliAverage p (fun x =>
        biasedNoiseOp p ρ (biasedSplitZero p g) x ^ 2 *
        biasedNoiseOp p ρ (biasedSplitOne p h) x ^ 2) +
      twoParamGamma ρ t * bernoulliAverage p (fun x =>
        biasedNoiseOp p ρ (biasedSplitOne p g) x ^ 2 *
        biasedNoiseOp p ρ (biasedSplitZero p h) x ^ 2) +
      twoParamBeta p ρ t * bernoulliAverage p (fun x =>
        biasedNoiseOp p ρ (biasedSplitOne p g) x ^ 2 *
        biasedNoiseOp p ρ (biasedSplitOne p h) x ^ 2) := by
  rw [bernoulliAverage_cons]
  simp_rw [biasedNoiseOp_cons]
  simp only [← bernoulliAverage_const_mul, ← bernoulliAverage_add]
  refine bernoulliAverage_mono hp.le hp1.le fun x => ?_
  refine (one_coord_two_param_bound hp hp1 ht _ _ _ _).trans_eq ?_
  simp only [twoParamGamma, twoParamBeta]
  ring

/-- Splits the bilinear kernel sum on `Fin (n + 1)` into four sub-sums on `Fin n`. -/
private theorem two_param_bilinear_sum_split {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (β γ : ℝ) (g h : (Fin (n + 1) → Bool) → ℝ) :
    ∑ U : Finset (Fin (n + 1)), ∑ V : Finset (Fin (n + 1)),
        β ^ (U ∩ V).card * γ ^ (symmDiff U V).card *
          biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 =
      (∑ U', ∑ V', β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
          biasedFourierCoeff p (biasedSplitZero p g) U' ^ 2 *
          biasedFourierCoeff p (biasedSplitZero p h) V' ^ 2) +
      γ * (∑ U', ∑ V', β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
          biasedFourierCoeff p (biasedSplitZero p g) U' ^ 2 *
          biasedFourierCoeff p (biasedSplitOne p h) V' ^ 2) +
      γ * (∑ U', ∑ V', β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
          biasedFourierCoeff p (biasedSplitOne p g) U' ^ 2 *
          biasedFourierCoeff p (biasedSplitZero p h) V' ^ 2) +
      β * (∑ U', ∑ V', β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
          biasedFourierCoeff p (biasedSplitOne p g) U' ^ 2 *
          biasedFourierCoeff p (biasedSplitOne p h) V' ^ 2) := by
  rw [sum_finset_fin_succ]
  simp_rw [sum_finset_fin_succ]
  rw [sum_add_distrib, sum_add_distrib, ← add_assoc]
  simp only [mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    refine sum_congr rfl fun U' _ => sum_congr rfl fun V' _ => ?_
  · rw [(card_lift_lift U' V').1, (card_lift_lift U' V').2, liftSet, liftSet,
      ← biasedFourierCoeff_biasedSplitZero hp hp1, ← biasedFourierCoeff_biasedSplitZero hp hp1]
  · rw [(card_lift_cons U' V').1, (card_lift_cons U' V').2, pow_succ, consSet, liftSet, liftSet,
      ← biasedFourierCoeff_biasedSplitZero hp hp1, ← biasedFourierCoeff_biasedSplitOne hp hp1]
    ring
  · rw [inter_comm, symmDiff_comm, (card_lift_cons V' U').1, (card_lift_cons V' U').2,
      inter_comm, symmDiff_comm, pow_succ, consSet, liftSet, liftSet,
      ← biasedFourierCoeff_biasedSplitOne hp hp1, ← biasedFourierCoeff_biasedSplitZero hp hp1]
    ring
  · rw [(card_cons_cons U' V').1, (card_cons_cons U' V').2, pow_succ, consSet, consSet,
      liftSet, liftSet, ← biasedFourierCoeff_biasedSplitOne hp hp1,
      ← biasedFourierCoeff_biasedSplitOne hp hp1]
    ring

/-- Induction on `Fin n` for the two-parameter bilinear `2`-to-`4` kernel inequality. -/
private theorem two_param_bilinear_fin {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {ρ t : ℝ} (ht : 0 < t) :
    ∀ (n : ℕ) (g h : (Fin n → Bool) → ℝ),
      bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2 * biasedNoiseOp p ρ h x ^ 2) ≤
        ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
          twoParamBeta p ρ t ^ (U ∩ V).card * twoParamGamma ρ t ^ (symmDiff U V).card *
            biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro g h
    have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    simp [bernoulliAverage, bernoulliWeight, biasedNoiseOp_of_isEmpty, hdef]
  | succ n ih =>
    intro g h
    have hγ : 0 ≤ twoParamGamma ρ t := by
      rw [twoParamGamma]
      positivity
    have hβ : 0 ≤ twoParamBeta p ρ t := by
      rw [twoParamBeta]
      positivity
    refine (two_param_bilinear_step hp hp1 ht g h).trans ?_
    rw [two_param_bilinear_sum_split hp hp1]
    gcongr <;> apply ih

/-- **Two-parameter bilinear `2`-to-`4` `p`-biased kernel inequality**: for every `0 < p < 1`,
`ρ : ℝ`, `t > 0`, and `g, h : (ι → Bool) → ℝ`,
`𝔼_p[(T_ρ g)² (T_ρ h)²] ≤ ∑_{U, V} β(ρ, p, t)^|U ∩ V| γ(ρ, t)^|U Δ V| ĝ_p(U)² ĥ_p(V)²`. -/
theorem two_param_bilinear_two_to_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {ρ t : ℝ} (ht : 0 < t) (g h : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2 * biasedNoiseOp p ρ h x ^ 2) ≤
      ∑ U : Finset ι, ∑ V : Finset ι,
        twoParamBeta p ρ t ^ (U ∩ V).card * twoParamGamma ρ t ^ (symmDiff U V).card *
          biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g' : (Fin (Fintype.card ι) → Bool) → ℝ := fun x => g (fun j => x (e.symm j))
  let h' : (Fin (Fintype.card ι) → Bool) → ℝ := fun x => h (fun j => x (e.symm j))
  rw [← bernoulliAverage_reindex e p]
  simp_rw [← biasedNoiseOp_comp_arrowCongr e]
  refine (two_param_bilinear_fin hp hp1 ht (Fintype.card ι) g' h').trans_eq ?_
  rw [← (Equiv.finsetCongr e.symm).sum_comp]
  refine sum_congr rfl fun U _ => ?_
  rw [← (Equiv.finsetCongr e.symm).sum_comp]
  refine sum_congr rfl fun V _ => ?_
  simp only [Equiv.finsetCongr_apply, ← Finset.map_inter, finset_map_symmDiff, card_map,
    g', h', biasedFourierCoeff_reindex]

/-- **Zero-slack bilinear `2`-to-`4` `p`-biased inequality**: for `0 < p < 1` and
`0 < ρ` with `3 ρ² < 1`,
`𝔼_p[(T_ρ g)² (T_ρ h)²] ≤ ∑_{U, V} β*(ρ, p)^|U ∩ V| ĝ_p(U)² ĥ_p(V)²`. -/
theorem zero_slack_bilinear_two_to_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1)
    (g h : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2 * biasedNoiseOp p ρ h x ^ 2) ≤
      ∑ U : Finset ι, ∑ V : Finset ι,
        zeroSlackBeta p ρ ^ (U ∩ V).card *
          biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 := by
  have h13 : 0 < 1 - 3 * ρ ^ 2 := by linarith
  have ht : 0 < ρ ^ 2 / (1 - 3 * ρ ^ 2) := div_pos (sq_pos_of_pos hρ0) h13
  have hγ : twoParamGamma ρ (ρ ^ 2 / (1 - 3 * ρ ^ 2)) = 1 := by
    rw [twoParamGamma]
    grind
  have hβ : twoParamBeta p ρ (ρ ^ 2 / (1 - 3 * ρ ^ 2)) = zeroSlackBeta p ρ := by
    rw [twoParamBeta, zeroSlackBeta]
    grind
  simpa only [hγ, hβ, one_pow, mul_one] using two_param_bilinear_two_to_four hp hp1 (ρ := ρ) ht g h

/-- Binomial expansion of `(1 + x)^|A|` as an indicator sum over `Finset ι`. -/
private theorem one_add_pow_eq_sum_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ℝ) (A : Finset ι) :
    (1 + x) ^ A.card = ∑ S : Finset ι, (if S ⊆ A then (1 : ℝ) else 0) * x ^ S.card := by
  have hfil : A.powerset = univ.filter (· ⊆ A) := by
    ext S
    simp
  have h := Finset.prod_one_add (s := A) (f := fun _ => x)
  rw [hfil, Finset.sum_filter] at h
  simpa only [Finset.prod_const, ite_mul, one_mul, zero_mul] using h

/-- Bilinear binomial swap
`∑_{U, V} (1 + δ)^|U ∩ V| u_U v_V = ∑_S δ^|S| (∑_{U ⊇ S} u_U)(∑_{V ⊇ S} v_V)`. -/
private theorem sum_one_add_pow_inter_swap_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (u v : Finset ι → ℝ) :
    ∑ U : Finset ι, ∑ V : Finset ι, (1 + δ) ^ (U ∩ V).card * u U * v V =
      ∑ S : Finset ι, δ ^ S.card * (∑ U with S ⊆ U, u U) * (∑ V with S ⊆ V, v V) := by
  have hind (S U V : Finset ι) :
      (if S ⊆ U ∩ V then (1 : ℝ) else 0) =
        (if S ⊆ U then (1 : ℝ) else 0) * (if S ⊆ V then (1 : ℝ) else 0) := by
    simp only [Finset.subset_inter_iff]
    by_cases hU : S ⊆ U <;> by_cases hV : S ⊆ V <;> simp [hU, hV]
  have hfil (f : Finset ι → ℝ) (S : Finset ι) :
      ∑ U with S ⊆ U, f U = ∑ U : Finset ι, (if S ⊆ U then (1 : ℝ) else 0) * f U := by
    simp only [Finset.sum_filter, ite_mul, one_mul, zero_mul]
  simp_rw [one_add_pow_eq_sum_indicator, hind, hfil]
  sum_ring

/-- Exact rewriting of the zero-slack bilinear kernel in terms of iterated coordinate
differences. -/
theorem zero_slack_bilinear_eq_iteratedDiff_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (β : ℝ) (g h : (ι → Bool) → ℝ) :
    ∑ U : Finset ι, ∑ V : Finset ι,
        β ^ (U ∩ V).card * biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 =
      ∑ S : Finset ι, (β - 1) ^ S.card *
        ((p * (1 - p)) ^ S.card * bernoulliAverage p (fun x => iteratedDiff S g x ^ 2)) *
        ((p * (1 - p)) ^ S.card * bernoulliAverage p (fun x => iteratedDiff S h x ^ 2)) := by
  simpa only [add_sub_cancel, pq_pow_mul_bernoulliAverage_iteratedDiff_sq hp hp1] using
    sum_one_add_pow_inter_swap_bilinear (β - 1)
      (fun U => biasedFourierCoeff p g U ^ 2) (fun V => biasedFourierCoeff p h V ^ 2)

/-- Expansion of a product function `∏_i (1 + c φ_i)` in the `p`-biased Fourier basis. -/
private theorem prod_one_add_mul_biasedBasis {ι : Type*} [Fintype ι]
    (p c : ℝ) (x : ι → Bool) :
    (∏ i : ι, (1 + c * biasedBasis p (x i))) = ∑ S : Finset ι, c ^ S.card * biasedChi p S x := by
  rw [Finset.prod_one_add, Finset.powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [biasedChi, Finset.prod_mul_distrib, Finset.prod_const]

/-- Fourier coefficients of the product function `∏_i (1 + c φ_i)`. -/
private theorem biasedFourierCoeff_prod_one_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (c : ℝ) (S : Finset ι) :
    biasedFourierCoeff p (fun x : ι → Bool => ∏ i : ι, (1 + c * biasedBasis p (x i))) S =
      c ^ S.card := by
  simp_rw [prod_one_add_mul_biasedBasis]
  exact biasedFourierCoeff_sum_mul_biasedChi hp hp1 (fun T => c ^ T.card) S

/-- Noise operator applied to the product function `∏_i (1 + c φ_i)`. -/
private theorem biasedNoiseOp_prod_one_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (ρ c : ℝ) (x : ι → Bool) :
    biasedNoiseOp p ρ (fun y : ι → Bool => ∏ i : ι, (1 + c * biasedBasis p (y i))) x =
      ∏ i : ι, (1 + (ρ * c) * biasedBasis p (x i)) := by
  rw [biasedNoiseOp, prod_one_add_mul_biasedBasis]
  refine sum_congr rfl fun S _ => ?_
  rw [biasedFourierCoeff_prod_one_add hp hp1, mul_pow]

/-- Exact factorization of `∑_{U, V ⊆ A} β^|U ∩ V| c^(2|U| + 2|V|)` over a finite set `A`. -/
private theorem sum_powerset_beta_inter {ι : Type*} [DecidableEq ι] (β c : ℝ) (A : Finset ι) :
    ∑ U ∈ A.powerset, ∑ V ∈ A.powerset, β ^ (U ∩ V).card * (c ^ U.card) ^ 2 * (c ^ V.card) ^ 2 =
      (1 + 2 * c ^ 2 + β * c ^ 4) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha, pow_succ', ← ih, mul_sum]
    simp_rw [Finset.sum_powerset_insert ha, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun U hU => sum_congr rfl fun V hV => ?_
    have haU : a ∉ U := fun h => ha (mem_powerset.1 hU h)
    have haV : a ∉ V := fun h => ha (mem_powerset.1 hV h)
    have haUV : a ∉ U ∩ V := fun h => haU (mem_inter.1 h).1
    simp only [Finset.insert_inter_of_mem (mem_insert_self a V),
      Finset.inter_insert_of_notMem haU, Finset.insert_inter_of_notMem haV,
      card_insert_of_notMem haU, card_insert_of_notMem haV, card_insert_of_notMem haUV, pow_succ]
    ring

/-- Single-coordinate equality for the zero-slack bilinear extremizer. -/
private theorem zero_slack_one_coord_extremizer {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hphalf : p ≠ 1 / 2) (hρ : 3 * ρ ^ 2 < 1) :
    let c := (1 - 3 * ρ ^ 2) / (biasedSkew p * ρ ^ 3)
    (1 - p) * (1 + ρ * c * biasedBasis p false) ^ 4 +
      p * (1 + ρ * c * biasedBasis p true) ^ 4 =
      1 + 2 * c ^ 2 + zeroSlackBeta p ρ * c ^ 4 := by
  intro c
  have h13 : 1 - 3 * ρ ^ 2 ≠ 0 := by linarith
  have hlam : biasedSkew p ≠ 0 := div_ne_zero (fun h => hphalf (by linarith))
    (Real.sqrt_pos.2 (mul_pos hp (by linarith))).ne'
  rw [biasedTwoPoint_pow_four_eq hp hp1 1 (ρ * c), zeroSlackBeta]
  grind

/-- **Exact equality on `biasedExtremizer`**: when `0 < p < 1`, `p ≠ 1 / 2`, and `0 < ρ` with
`3 ρ² < 1`, the tensor-product extremizer attains equality in the zero-slack bilinear inequality. -/
theorem zero_slack_bilinear_eq_extremizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hphalf : p ≠ 1 / 2)
    (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1) :
    bernoulliAverage p (fun x : ι → Bool => biasedNoiseOp p ρ (biasedExtremizer p ρ) x ^ 4) =
      ∑ U : Finset ι, ∑ V : Finset ι,
        zeroSlackBeta p ρ ^ (U ∩ V).card *
          biasedFourierCoeff p (biasedExtremizer p ρ) U ^ 2 *
          biasedFourierCoeff p (biasedExtremizer p ρ) V ^ 2 := by
  have _ := hρ0
  unfold biasedExtremizer
  set c := (1 - 3 * ρ ^ 2) / (biasedSkew p * ρ ^ 3)
  have hfn : (fun x : ι → Bool => biasedNoiseOp p ρ
      (fun y : ι → Bool => ∏ i : ι, (1 + c * biasedBasis p (y i))) x ^ 4) =
      fun x : ι → Bool => ∏ i : ι, (1 + ρ * c * biasedBasis p (x i)) ^ 4 :=
    funext fun x => by rw [biasedNoiseOp_prod_one_add hp hp1, Finset.prod_pow]
  rw [hfn, bernoulliAverage_prod p (fun _ b => (1 + ρ * c * biasedBasis p b) ^ 4),
    Finset.prod_const, Finset.card_univ, zero_slack_one_coord_extremizer hp hp1 hphalf hρ,
    ← Finset.card_univ, ← sum_powerset_beta_inter, Finset.powerset_univ]
  simp_rw [biasedFourierCoeff_prod_one_add hp hp1]
  rfl

/-- Exact relation between `zeroSlackBeta p ρ - 1` and the unclamped `optBilinearBeta`. -/
private theorem zeroSlackBeta_sub_one_mul_pq {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hρ : 3 * ρ ^ 2 < 1) :
    (zeroSlackBeta p ρ - 1) * (p * (1 - p)) =
      ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 2 * p) ^ 2 -
        (1 - ρ ^ 4) * (p * (1 - p)) := by
  have h13 : 1 - 3 * ρ ^ 2 ≠ 0 := by linarith
  rw [zeroSlackBeta]
  field_simp
  grind [pq_mul_biasedSkew_sq hp hp1]

/-- Rewrites the zero-slack bilinear kernel in terms of `optBilinearBeta` when the unclamped
expression is nonnegative. -/
private theorem zero_slack_iteratedDiff_sum_eq_opt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 3 * ρ ^ 2 < 1)
    (hraw : 0 ≤ ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 2 * p) ^ 2 -
      (1 - ρ ^ 4) * (p * (1 - p)))
    (f₁ f₂ : (ι → Bool) → ℝ) :
    ∑ U : Finset ι, ∑ V : Finset ι,
        zeroSlackBeta p ρ ^ (U ∩ V).card *
          biasedFourierCoeff p f₁ U ^ 2 * biasedFourierCoeff p f₂ V ^ 2 =
      ∑ S : Finset ι, optBilinearBeta p ρ ^ S.card * (p * (1 - p)) ^ S.card *
        bernoulliAverage p (fun x => iteratedDiff S f₁ x ^ 2) *
        bernoulliAverage p (fun x => iteratedDiff S f₂ x ^ 2) := by
  rw [zero_slack_bilinear_eq_iteratedDiff_sum hp hp1]
  refine sum_congr rfl fun S _ => ?_
  rw [optBilinearBeta, max_eq_right hraw, ← zeroSlackBeta_sub_one_mul_pq hp hp1 hρ,
    mul_pow (zeroSlackBeta p ρ - 1)]
  ring

/-- **Optimal nonnegative bilinear `2`-to-`4` `p`-biased inequality**: for `0 < p < 1`,
`0 < ρ`, `3 ρ² < 1`, and all `f₁, f₂`,
`𝔼_p[(T_ρ f₁)² (T_ρ f₂)²] ≤ ∑_S β_*(p, ρ)^|S| (p(1-p))^|S| 𝔼_p[(Δ_S f₁)²] 𝔼_p[(Δ_S f₂)²]`. -/
theorem optBilinear_two_to_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1)
    (f₁ f₂ : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f₁ x ^ 2 * biasedNoiseOp p ρ f₂ x ^ 2) ≤
      ∑ S : Finset ι, optBilinearBeta p ρ ^ S.card * (p * (1 - p)) ^ S.card *
        bernoulliAverage p (fun x => iteratedDiff S f₁ x ^ 2) *
        bernoulliAverage p (fun x => iteratedDiff S f₂ x ^ 2) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hbase := zero_slack_bilinear_two_to_four hp hp1 hρ0 hρ f₁ f₂
  set raw := ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 2 * p) ^ 2 - (1 - ρ ^ 4) * (p * (1 - p))
  by_cases hraw : 0 ≤ raw
  · exact hbase.trans_eq (zero_slack_iteratedDiff_sum_eq_opt hp hp1 hρ hraw f₁ f₂)
  · push Not at hraw
    have hrel := zeroSlackBeta_sub_one_mul_pq hp hp1 hρ
    have hβle : zeroSlackBeta p ρ ≤ 1 := by nlinarith
    have hβnn : 0 ≤ zeroSlackBeta p ρ := by
      have h13 : 0 < 1 - 3 * ρ ^ 2 := by linarith
      have h12 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
      rw [zeroSlackBeta]
      positivity
    have hle1 : ∑ U : Finset ι, ∑ V : Finset ι,
        zeroSlackBeta p ρ ^ (U ∩ V).card * biasedFourierCoeff p f₁ U ^ 2 *
          biasedFourierCoeff p f₂ V ^ 2 ≤
        bernoulliAverage p (fun x => f₁ x ^ 2) * bernoulliAverage p (fun x => f₂ x ^ 2) := by
      rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1,
        bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1, Finset.sum_mul_sum]
      refine sum_le_sum fun U _ => sum_le_sum fun V _ => ?_
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hβnn hβle)
    refine (hbase.trans hle1).trans_eq ?_
    rw [optBilinearBeta, max_eq_left hraw.le,
      sum_eq_single ∅ (fun S _ hS => by simp [hS]) (by simp)]
    simp

/-- Positivity of the singleton difference energy of `biasedExtremizer`. -/
private theorem extremizer_singleton_diff_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hphalf : p ≠ 1 / 2)
    (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1) (i₀ : ι) :
    0 < (p * (1 - p)) ^ ({i₀} : Finset ι).card *
        bernoulliAverage p (fun x => iteratedDiff {i₀} (biasedExtremizer p ρ) x ^ 2) *
        bernoulliAverage p (fun x => iteratedDiff {i₀} (biasedExtremizer p ρ) x ^ 2) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hc0 : (1 - 3 * ρ ^ 2) / (biasedSkew p * ρ ^ 3) ≠ 0 := by
    have hlam : biasedSkew p ≠ 0 := div_ne_zero (fun h => hphalf (by linarith))
      (Real.sqrt_pos.2 hpq).ne'
    exact div_ne_zero (by linarith) (mul_ne_zero hlam (pow_pos hρ0 3).ne')
  have hdiff_pos : 0 < (p * (1 - p)) ^ ({i₀} : Finset ι).card *
      bernoulliAverage p (fun x => iteratedDiff {i₀} (biasedExtremizer p ρ) x ^ 2) := by
    rw [pq_pow_mul_bernoulliAverage_iteratedDiff_sq hp hp1]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _)
      (mem_filter.2 ⟨mem_univ _, Subset.rfl⟩))
    unfold biasedExtremizer
    rw [biasedFourierCoeff_prod_one_add hp hp1]
    positivity
  have hpp : 0 < (p * (1 - p)) ^ ({i₀} : Finset ι).card := pow_pos hpq _
  nlinarith

/-- **Strict minimality of `optBilinearBeta p ρ`**: on any nonempty coordinate set `ι`, no
nonnegative constant `β < optBilinearBeta p ρ` can satisfy the bilinear `2`-to-`4` inequality. -/
theorem optBilinearBeta_minimal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p ρ β : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1)
    (hβ0 : 0 ≤ β)
    (hvalid : ∀ f₁ f₂ : (ι → Bool) → ℝ,
      bernoulliAverage p (fun x => biasedNoiseOp p ρ f₁ x ^ 2 * biasedNoiseOp p ρ f₂ x ^ 2) ≤
        ∑ S : Finset ι, β ^ S.card * (p * (1 - p)) ^ S.card *
          bernoulliAverage p (fun x => iteratedDiff S f₁ x ^ 2) *
          bernoulliAverage p (fun x => iteratedDiff S f₂ x ^ 2)) :
    optBilinearBeta p ρ ≤ β := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < optBilinearBeta p ρ := hβ0.trans_lt hlt
  set raw := ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 2 * p) ^ 2 - (1 - ρ ^ 4) * (p * (1 - p))
  have hopt_raw : optBilinearBeta p ρ = raw :=
    max_eq_right ((lt_max_iff.1 hpos).resolve_left (lt_irrefl 0)).le
  have hraw_pos : 0 < raw := hopt_raw ▸ hpos
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hphalf : p ≠ 1 / 2 := fun heq => by
    subst heq
    norm_num [raw] at hraw_pos
    nlinarith [sq_nonneg ρ]
  let F : (ι → Bool) → ℝ := biasedExtremizer p ρ
  have heq := zero_slack_bilinear_eq_extremizer (ι := ι) hp hp1 hphalf hρ0 hρ
  rw [zero_slack_iteratedDiff_sum_eq_opt hp hp1 hρ hraw_pos.le] at heq
  have hspec := hvalid F F
  rw [show (fun x => biasedNoiseOp p ρ F x ^ 2 * biasedNoiseOp p ρ F x ^ 2) =
      fun x => biasedNoiseOp p ρ F x ^ 4 from funext fun x => by ring, heq] at hspec
  refine (not_lt.2 hspec) (Finset.sum_lt_sum (fun S _ => ?_) ?_)
  · have hd := bernoulliAverage_nonneg (ι := ι) hp.le hp1.le fun x => sq_nonneg (iteratedDiff S F x)
    have h1 : β ^ S.card ≤ optBilinearBeta p ρ ^ S.card := pow_le_pow_left₀ hβ0 hlt.le _
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨{i₀}, mem_univ _, ?_⟩
    have hprod_pos := extremizer_singleton_diff_pos hp hp1 hphalf hρ0 hρ i₀
    simp only [card_singleton, pow_one] at hprod_pos ⊢
    nlinarith

/-- Rewrites the two-parameter bilinear kernel by factoring `γ^(|U| + |V|) (β / γ²)^|U ∩ V|`. -/
private theorem two_param_kernel_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ t : ℝ} (hρ0 : 0 < ρ) (ht : 0 < t) (f : (ι → Bool) → ℝ) :
    ∑ U : Finset ι, ∑ V : Finset ι,
        twoParamBeta p ρ t ^ (U ∩ V).card * twoParamGamma ρ t ^ (symmDiff U V).card *
          biasedFourierCoeff p f U ^ 2 * biasedFourierCoeff p f V ^ 2 =
      ∑ U : Finset ι, ∑ V : Finset ι,
        (twoParamBeta p ρ t / twoParamGamma ρ t ^ 2) ^ (U ∩ V).card *
          (twoParamGamma ρ t ^ U.card * biasedFourierCoeff p f U ^ 2) *
          (twoParamGamma ρ t ^ V.card * biasedFourierCoeff p f V ^ 2) := by
  set γ := twoParamGamma ρ t
  have hγpos : 0 < γ := by
    rw [show γ = twoParamGamma ρ t from rfl, twoParamGamma]
    positivity
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => ?_
  have hcard : (symmDiff U V).card + 2 * (U ∩ V).card = U.card + V.card := by
    have h2 := Finset.card_sdiff_add_card_inter V U
    rw [Finset.inter_comm] at h2
    rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    linarith [Finset.card_sdiff_add_card_inter U V]
  have hpow : γ ^ (U.card + V.card) = γ ^ (symmDiff U V).card * (γ ^ 2) ^ (U ∩ V).card := by
    rw [← hcard, pow_add, pow_mul]
  rw [div_pow]
  field_simp
  grind [pow_add γ U.card V.card]

/-- Expanding `(1 + δ)^|U ∩ V|` swaps the double sum over `(U, V)` into a sum over `S`. -/
private theorem sum_one_add_pow_inter_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (w : Finset ι → ℝ) :
    ∑ U : Finset ι, ∑ V : Finset ι, (1 + δ) ^ (U ∩ V).card * w U * w V =
      ∑ S : Finset ι, δ ^ S.card * (∑ U with S ⊆ U, w U) ^ 2 := by
  rw [sum_one_add_pow_inter_swap_bilinear]
  exact sum_congr rfl fun S _ => by ring

/-- Global tail bound with a damping factor `γ ∈ (0, 1]`. -/
private theorem sum_pow_mul_biasedFourierCoeff_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r γ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) (S : Finset ι) :
    ∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2 ≤
      (γ * (p * (1 - p) * r ^ 2)) ^ S.card * bernoulliAverage p (fun x => f x ^ 2) := by
  refine (sum_le_sum fun U hU => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hγpos.le hγ1 (card_le_card (mem_filter.1 hU).2)) (sq_nonneg _)).trans ?_
  rw [← mul_sum, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_biasedFourierCoeff_sq_le_of_isGlobal hp hp1 hf S)
    (pow_nonneg hγpos.le _)

/-- Peeling bound for `r`-global functions when `β > γ²`. -/
private theorem global_two_to_four_peel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r γ δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hγpos : 0 < γ) (hγ1 : γ ≤ 1) (hδpos : 0 < δ)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    ∑ S : Finset ι, δ ^ S.card *
        (∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2) ^ 2 ≤
      bernoulliAverage p (fun x => f x ^ 2) *
        ∑ U : Finset ι, (γ * (1 + δ * γ * (p * (1 - p) * r ^ 2))) ^ U.card *
          biasedFourierCoeff p f U ^ 2 := by
  have hle : ∑ S : Finset ι, δ ^ S.card *
        (∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2) ^ 2 ≤
      ∑ S : Finset ι, δ ^ S.card *
        ((γ * (p * (1 - p) * r ^ 2)) ^ S.card * bernoulliAverage p (fun x => f x ^ 2)) *
        ∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2 := by
    refine sum_le_sum fun S _ => ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_pow_mul_biasedFourierCoeff_sq_le hp hp1 hγpos hγ1 hf S)
        (pow_nonneg hδpos.le _))
      (sum_nonneg fun _ _ => by positivity)
  refine hle.trans_eq ?_
  have hfil (S : Finset ι) :
      ∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2 =
        ∑ U : Finset ι, (if S ⊆ U then (1 : ℝ) else 0) *
          (γ ^ U.card * biasedFourierCoeff p f U ^ 2) := by
    simp only [Finset.sum_filter, ite_mul, one_mul, zero_mul]
  simp_rw [hfil, mul_pow γ (1 + _), one_add_pow_eq_sum_indicator, mul_pow (δ * γ), mul_pow δ γ,
    mul_pow γ (p * (1 - p) * r ^ 2)]
  sum_ring

/-- Core `2`-to-`4` reduction for an `r`-global function given any `t > 0` satisfying
`γ(ρ, t) ≤ 1` and `γ(ρ, t) + max(0, β(ρ, p, t) - γ(ρ, t)²) p (1 - p) r² ≤ 1`. -/
private theorem global_two_to_four_of_param {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ r t : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (ht : 0 < t)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f)
    (hγ1 : twoParamGamma ρ t ≤ 1)
    (hcrit : twoParamGamma ρ t +
      max 0 (twoParamBeta p ρ t - twoParamGamma ρ t ^ 2) * (p * (1 - p) * r ^ 2) ≤ 1) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  set γ := twoParamGamma ρ t
  set β := twoParamBeta p ρ t
  have hγpos : 0 < γ := mul_pos (by positivity) (sq_pos_of_pos hρ0)
  have hβpos : 0 < β := mul_pos (by positivity) (pow_pos hρ0 4)
  have hmain := two_param_bilinear_two_to_four hp hp1 (ρ := ρ) ht f f
  rw [show (fun x => biasedNoiseOp p ρ f x ^ 4) =
      fun x => biasedNoiseOp p ρ f x ^ 2 * biasedNoiseOp p ρ f x ^ 2 from funext fun x => by ring]
  refine hmain.trans ((two_param_kernel_factor hρ0 ht f) ▸ ?_)
  by_cases hβγ : β ≤ γ ^ 2
  · conv_rhs => rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1, sq, Finset.sum_mul_sum]
    refine sum_le_sum fun U _ => sum_le_sum fun V _ => ?_
    have h1 : (β / γ ^ 2) ^ (U ∩ V).card ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one (sq_pos_of_pos hγpos)).2 hβγ)
    have h2 : γ ^ U.card ≤ 1 := pow_le_one₀ hγpos.le hγ1
    have h3 : γ ^ V.card ≤ 1 := pow_le_one₀ hγpos.le hγ1
    calc (β / γ ^ 2) ^ (U ∩ V).card * (γ ^ U.card * biasedFourierCoeff p f U ^ 2) *
          (γ ^ V.card * biasedFourierCoeff p f V ^ 2)
        ≤ 1 * (1 * biasedFourierCoeff p f U ^ 2) * (1 * biasedFourierCoeff p f V ^ 2) := by gcongr
      _ = _ := by ring
  · push Not at hβγ
    set δ := β / γ ^ 2 - 1
    have hδpos : 0 < δ := sub_pos.2 ((one_lt_div (sq_pos_of_pos hγpos)).2 hβγ)
    rw [show β / γ ^ 2 = 1 + δ by ring,
      sum_one_add_pow_inter_swap δ (fun U => γ ^ U.card * biasedFourierCoeff p f U ^ 2)]
    refine (global_two_to_four_peel hp hp1 hγpos hγ1 hδpos hf).trans ?_
    have hbase_le : γ * (1 + δ * γ * (p * (1 - p) * r ^ 2)) ≤ 1 := by
      clear hf
      rw [max_eq_right (sub_nonneg.2 hβγ.le)] at hcrit
      grind
    have hbase_nn : 0 ≤ γ * (1 + δ * γ * (p * (1 - p) * r ^ 2)) := by
      have : 0 < 1 - p := by linarith
      positivity
    conv_rhs => rw [sq]
    refine mul_le_mul_of_nonneg_left ?_
      (bernoulliAverage_nonneg (ι := ι) hp.le hp1.le fun x => sq_nonneg (f x))
    rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1]
    exact sum_le_sum fun U _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hbase_nn hbase_le)

/-- Helper for `global_two_to_four_of_quartic` when `p ≠ 1 / 2` and `ρ > 0`. -/
private theorem global_two_to_four_quartic_unbalanced {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hphalf : p ≠ 1 / 2) (hr : 0 < r) (hρ0 : 0 < ρ)
    (hquart : 3 * ρ ^ 2 + 2 * √2 * |1 - 2 * p| * r * ρ ^ 3 +
      (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have ha : 0 < |1 - 2 * p| := abs_pos.2 fun h => hphalf (by linarith)
  set t := (√2 * |1 - 2 * p| * r * ρ)⁻¹
  have ht : 0 < t := by positivity
  have hsum : twoParamGamma ρ t + twoParamBeta p ρ t * (p * (1 - p) * r ^ 2) =
      3 * ρ ^ 2 + 2 * √2 * |1 - 2 * p| * r * ρ ^ 3 +
        (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 := by
    rw [twoParamGamma, twoParamBeta]
    unfold t
    field_simp
    clear hf
    grind [pq_mul_biasedSkew_sq hp hp1, sq_abs (1 - 2 * p),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hβnn : 0 ≤ twoParamBeta p ρ t := by
    rw [twoParamBeta]
    positivity
  have hγ1 : twoParamGamma ρ t ≤ 1 := by
    have : 0 ≤ twoParamBeta p ρ t * (p * (1 - p) * r ^ 2) := by positivity
    linarith
  refine global_two_to_four_of_param hp hp1 hρ0 ht hf hγ1 ?_
  have hmul : max 0 (twoParamBeta p ρ t - twoParamGamma ρ t ^ 2) * (p * (1 - p) * r ^ 2) ≤
      twoParamBeta p ρ t * (p * (1 - p) * r ^ 2) :=
    mul_le_mul_of_nonneg_right (max_le hβnn (sub_le_self _ (sq_nonneg _))) (by positivity)
  linarith

/-- **Quartic criterion for `r`-global `2`-to-`4` `p`-biased hypercontractivity**: if `f` is
`r`-global (`r > 0`) and `ρ ≥ 0` satisfies
`3 ρ² + 2 √2 |1 - 2 p| r ρ³ + (1 - 3 p (1 - p)) r² ρ⁴ ≤ 1`, then
`𝔼_p[(T_ρ f)⁴] ≤ (𝔼_p[f²])²`. -/
theorem global_two_to_four_of_quartic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hquart : 3 * ρ ^ 2 + 2 * √2 * |1 - 2 * p| * r * ρ ^ 3 +
      (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  rcases hρ.eq_or_lt with rfl | hρ0
  · refine bernoulliAverage_biasedNoiseOp_pow_four_le_of_twoPoint hp.le hp1.le (fun a b => ?_) f
    nlinarith [sq_nonneg a, sq_nonneg b]
  · by_cases hphalf : p = 1 / 2
    · subst hphalf
      have h3ρ : 3 * ρ ^ 2 ≤ 1 := by
        norm_num at hquart
        nlinarith [sq_nonneg ρ, sq_nonneg r, sq_nonneg (ρ ^ 2)]
      refine bernoulliAverage_biasedNoiseOp_pow_four_le_of_twoPoint hp.le hp1.le (fun a b => ?_) f
      rw [biasedTwoPoint_pow_four_eq hp hp1 a (ρ * b)]
      have hsk : biasedSkew (1 / 2) = 0 := by norm_num [biasedSkew]
      have hρ4 : ρ ^ 4 ≤ 1 := by nlinarith [sq_nonneg ρ]
      rw [hsk]
      nlinarith [sq_nonneg (a * b), sq_nonneg (b ^ 2)]
    · exact global_two_to_four_quartic_unbalanced hp hp1 hphalf hr hρ0 hquart hf

/-- `L^4`-to-`L^2` norm form of `global_two_to_four_of_quartic`. -/
theorem biasedLpNorm_four_le_of_quartic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hquart : 3 * ρ ^ 2 + 2 * √2 * |1 - 2 * p| * r * ρ ^ 3 +
      (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    biasedLpNorm p 4 (biasedNoiseOp p ρ f) ≤ biasedLpNorm p 2 f :=
  biasedLpNorm_even_le_two hp.le hp1.le (m := 2) (by norm_num)
    (global_two_to_four_of_quartic hp hp1 hr hρ hquart hf)

/-- Shared quartic verification for `ρ = 1 / (√r + c)` (`c > 0`). -/
private theorem global_two_to_four_inv_add_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r c : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hc : 0 < c)
    (hpoly : 3 * (√r + c) ^ 2 + 2 * √2 * √r ^ 2 * (√r + c) + √r ^ 4 ≤ (√r + c) ^ 4)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    biasedLpNorm p 4 (biasedNoiseOp p (1 / (√r + c)) f) ≤ biasedLpNorm p 2 f := by
  set s := √r
  have hden : 0 < s + c := by positivity
  refine biasedLpNorm_four_le_of_quartic hp hp1 hr (by positivity) ?_ hf
  have ha : |1 - 2 * p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hpq : 1 - 3 * (p * (1 - p)) ≤ 1 := by nlinarith [mul_pos hp (by linarith : 0 < 1 - p)]
  calc 3 * (1 / (s + c)) ^ 2 + 2 * √2 * |1 - 2 * p| * r * (1 / (s + c)) ^ 3 +
        (1 - 3 * (p * (1 - p))) * r ^ 2 * (1 / (s + c)) ^ 4
      ≤ 3 * (1 / (s + c)) ^ 2 + 2 * √2 * 1 * r * (1 / (s + c)) ^ 3 +
          1 * r ^ 2 * (1 / (s + c)) ^ 4 := by gcongr
    _ = (3 * (s + c) ^ 2 + 2 * √2 * s ^ 2 * (s + c) + s ^ 4) / (s + c) ^ 4 := by
          rw [← Real.sq_sqrt hr.le]
          field_simp
          ring
    _ ≤ 1 := (div_le_one (pow_pos hden 4)).2 hpoly

/-- **Explicit `r`-global `2`-to-`4` hypercontractivity at `ρ = 1 / (√r + √3)`** for all `r > 0`. -/
theorem global_two_to_four_inv_add_sqrt_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    biasedLpNorm p 4 (biasedNoiseOp p (1 / (√r + √3)) f) ≤ biasedLpNorm p 2 f := by
  refine global_two_to_four_inv_add_const hp hp1 hr (by positivity) ?_ hf
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc1 : 0 ≤ 4 * √3 - 2 * √2 := by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hc2 : 0 ≤ 15 - 2 * √2 * √3 := by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hpoly : (√r + √3) ^ 4 - (3 * (√r + √3) ^ 2 + 2 * √2 * √r ^ 2 * (√r + √3) + √r ^ 4) =
      (4 * √3 - 2 * √2) * √r ^ 3 + (15 - 2 * √2 * √3) * √r ^ 2 + 6 * √3 * √r := by
    linear_combination (6 * √r ^ 2 + 4 * √3 * √r + √3 ^ 2) * h3
  have hpos : 0 ≤ (4 * √3 - 2 * √2) * √r ^ 3 + (15 - 2 * √2 * √3) * √r ^ 2 + 6 * √3 * √r := by
    positivity
  linarith

/-- **Explicit `r`-global `2`-to-`4` hypercontractivity at `ρ = 1 / (√r + √2)`** for all `r ≥ 1`. -/
theorem global_two_to_four_inv_add_sqrt_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 1 ≤ r)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    biasedLpNorm p 4 (biasedNoiseOp p (1 / (√r + √2)) f) ≤ biasedLpNorm p 2 f := by
  refine global_two_to_four_inv_add_const hp hp1 (by linarith) (by positivity) ?_ hf
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have hpoly : (√r + √2) ^ 4 - (3 * (√r + √2) ^ 2 + 2 * √2 * √r ^ 2 * (√r + √2) + √r ^ 4) =
      2 * √2 * √r ^ 3 + 5 * √r ^ 2 + 2 * √2 * √r - 2 := by
    linear_combination (4 * √r ^ 2 + 4 * √2 * √r + √2 ^ 2 - 1) * h2
  nlinarith [pow_nonneg (Real.sqrt_nonneg r) 3, Real.sqrt_nonneg 2]

end BilinearTwoToFour

end Cslib.BitString
