/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Convolution
public import CslibFrontier.Foundations.BooleanAnalysis.Fibers
public import CslibFrontier.Probability.ChiSquare
public import CslibFrontier.Probability.SmallBias
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.Chebyshev

/-!
# Probability densities on the Boolean cube

A distribution `X` on the cube `ι → Bool` has the *density* `φ(y) = 2ⁿ Pr[X = y]` relative to the
uniform distribution (`BitString.density`) [O'Donnell, Definition 1.20][ODonnell2014]. Densities
are exactly the nonnegative functions of mean one (`BitString.exists_density_eq_iff`), and a
distribution is determined by its density (`BitString.density_injective`). Expectations under `X`
are inner products with its density (`BitString.sum_toReal_mul_eq_expect_density_mul`)
[O'Donnell, Fact 1.21][ODonnell2014], so the Fourier coefficients of the density are the biases of
`X` (`BitString.fourierCoeff_density`). In particular the point mass at `a` has density
coefficients `χ_S(a)` [O'Donnell, Exercise 1.1(d)][ODonnell2014], and the point mass at `0` has the
Fourier expansion `φ_{0} = ∑_S χ_S` (`BitString.density_pure_zero`)
[O'Donnell, Fact 1.23][ODonnell2014]. The uniform distribution on a nonempty set `A` has the
density `uniformDensity A`, the function `φ_A` of [O'Donnell, Definition 1.22][ODonnell2014].

Convolving with a density averages translates (`BitString.convolution_density`)
[O'Donnell, Proposition 1.25][ODonnell2014], and the convolution of two densities is the density
of the sum of independent samples (`BitString.convolution_density_density`)
[O'Donnell, Proposition 1.26][ODonnell2014].

Statistical distance, collision probability, `χ²`-divergence and the distance to uniform read off
the density [O'Donnell, Exercise 1.23][ODonnell2014]: `dist X Y = ‖φ - ψ‖₁ / 2`
(`BitString.dist_eq_expect_abs_density_sub`), the collision probability of `X` is `‖φ‖₂² / 2ⁿ`
(`BitString.collisionProbability_eq_expect_density_sq`), the `χ²`-divergence `chiSquare X Y` is
`𝔼_{y ∼ Y}[(φ(y) / ψ(y) - 1)²]` (`BitString.chiSquare_eq_sum_density`) and equals `Var[φ]` when
`Y` is uniform (`BitString.chiSquare_uniformOfFintype`), and `X` is within `√Var[φ] / 2` of
uniform (`BitString.dist_uniform_le_sqrt_variance_density`). A density supported on a set of
relative size `δ` has `‖φ‖₂² ≥ 1 / δ` (`BitString.two_pow_div_card_le_expect_density_sq`), with
equality for the uniform density on the set [O'Donnell, Exercise 1.24][ODonnell2014].

Here `‖φ‖_p` is the uniform-expectation norm `(𝔼_x |φ x|^p)^{1/p}` of the book, written out as an
expectation. Expectations under `X` are written `∑ y, (X y).toReal * g y`, as for
`BitString.bias`.

## Main definitions

* `Cslib.BitString.density`: the density of a distribution on the cube.

## Main results

* `Cslib.BitString.exists_density_eq_iff`: densities are the nonnegative functions of mean one.
* `Cslib.BitString.sum_toReal_mul_eq_expect_density_mul`: expectations under a distribution are
  inner products with its density.
* `Cslib.BitString.fourierCoeff_density`, `Cslib.BitString.sum_bias_mul_chi`: the Fourier
  coefficients of a density are the biases.
* `Cslib.BitString.fourierCoeff_density_pure`, `Cslib.BitString.density_pure_zero`: point masses.
* `Cslib.BitString.convolution_density`: convolving with a density averages translates.
* `Cslib.BitString.convolution_density_density`: the convolution of two densities is the density
  of the sum of independent samples.
* `Cslib.BitString.dist_eq_expect_abs_density_sub`,
  `Cslib.BitString.collisionProbability_eq_expect_density_sq`,
  `Cslib.BitString.chiSquare_eq_sum_density`, `Cslib.BitString.chiSquare_uniformOfFintype`,
  `Cslib.BitString.dist_uniform_le_sqrt_variance_density`: distances through densities.
* `Cslib.BitString.two_pow_div_card_le_expect_density_sq`,
  `Cslib.BitString.expect_density_uniformOfFinset_sq`: densities of small support have large
  `L²` norm.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Cslib.Probability.PMF
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The density of a distribution `X` on the cube relative to the uniform distribution,
`φ(y) = 2ⁿ Pr[X = y]` [O'Donnell, Definition 1.20][ODonnell2014]. -/
noncomputable def density (X : PMF (ι → Bool)) (y : ι → Bool) : ℝ :=
  2 ^ Fintype.card ι * (X y).toReal

omit [DecidableEq ι] in
/-- The density is `2ⁿ` times the probability mass. -/
theorem density_apply (X : PMF (ι → Bool)) (y : ι → Bool) :
    density X y = 2 ^ Fintype.card ι * (X y).toReal := by
  rfl

omit [DecidableEq ι] in
/-- Densities are nonnegative. -/
theorem density_nonneg (X : PMF (ι → Bool)) (y : ι → Bool) : 0 ≤ density X y :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- The uniform expectation on the cube is the sum divided by `2ⁿ`. -/
private theorem expect_cube_eq_sum_div (f : (ι → Bool) → ℝ) :
    𝔼 x, f x = (∑ x, f x) / 2 ^ Fintype.card ι := by
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **Expectations through the density**: the expectation of `g` under `X` is the inner product of
`g` with the density of `X` [O'Donnell, Fact 1.21][ODonnell2014]. -/
theorem sum_toReal_mul_eq_expect_density_mul (X : PMF (ι → Bool)) (g : (ι → Bool) → ℝ) :
    ∑ y, (X y).toReal * g y = 𝔼 x, density X x * g x := by
  rw [expect_cube_eq_sum_div, eq_div_iff (by positivity), sum_mul]
  exact sum_congr rfl fun y _ => by rw [density_apply]; ring

/-- A density has mean one. -/
theorem expect_density (X : PMF (ι → Bool)) : 𝔼 x, density X x = 1 := by
  have h := sum_toReal_mul_eq_expect_density_mul X fun _ => 1
  simp only [mul_one] at h
  rw [← h, Cslib.Probability.PMF.sum_toReal]

omit [DecidableEq ι] in
/-- A distribution on the cube is determined by its density. -/
theorem density_injective : Function.Injective (density (ι := ι)) := fun X Y h => by
  ext y
  have h' := congrFun h y
  rw [density_apply, density_apply, mul_right_inj' (by positivity)] at h'
  exact (ENNReal.toReal_eq_toReal_iff' (X.apply_ne_top y) (Y.apply_ne_top y)).mp h'

/-- **Densities on the cube** are exactly the nonnegative functions of mean one
[O'Donnell, Definition 1.20][ODonnell2014]: a function is the density of some distribution if and
only if it is nonnegative with uniform expectation one. -/
theorem exists_density_eq_iff {φ : (ι → Bool) → ℝ} :
    (∃ X, density X = φ) ↔ (∀ y, 0 ≤ φ y) ∧ 𝔼 y, φ y = 1 := by
  refine ⟨fun ⟨X, hX⟩ => hX ▸ ⟨density_nonneg X, expect_density X⟩, fun ⟨hφ, h1⟩ => ?_⟩
  have hpos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hsum : ∑ y, φ y / 2 ^ Fintype.card ι = 1 := by
    rw [← sum_div, ← expect_cube_eq_sum_div, h1]
  refine ⟨PMF.ofFintype (fun y => ENNReal.ofReal (φ y / 2 ^ Fintype.card ι)) ?_, ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => div_nonneg (hφ y) hpos.le, hsum,
      ENNReal.ofReal_one]
  · funext y
    rw [density_apply, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (hφ y) hpos.le), mul_div_cancel₀ _ hpos.ne']

/-- **The Fourier coefficients of a density are the biases** of its distribution: `φ̂(S)` is the
expectation of `χ_S` under `X`. -/
theorem fourierCoeff_density (X : PMF (ι → Bool)) (S : Finset ι) :
    fourierCoeff (density X) S = bias X S :=
  (sum_toReal_mul_eq_expect_density_mul X (chi ℝ S)).symm

/-- **Fourier expansion of a density**: the density of `X` is `∑_S bias(X, S) χ_S`. -/
theorem sum_bias_mul_chi (X : PMF (ι → Bool)) (y : ι → Bool) :
    ∑ S, bias X S * chi ℝ S y = density X y := by
  simpa only [fourierCoeff_density] using sum_fourierCoeff_mul_chi (density X) y

/-- The density of the point mass at `a` has Fourier coefficients `χ_S(a)`
[O'Donnell, Exercise 1.1(d)][ODonnell2014]. -/
theorem fourierCoeff_density_pure (a : ι → Bool) (S : Finset ι) :
    fourierCoeff (density (PMF.pure a)) S = chi ℝ S a := by
  rw [fourierCoeff_density, bias_pure]

omit [DecidableEq ι] in
/-- **The density of the point mass at `0`** is `φ_{0} = ∑_S χ_S`: every Fourier coefficient is
one [O'Donnell, Fact 1.23][ODonnell2014]. -/
theorem density_pure_zero (y : ι → Bool) :
    density (PMF.pure 0) y = ∑ S : Finset ι, chi ℝ S y := by
  classical
  simp only [← sum_bias_mul_chi, bias_pure, chi_zero, one_mul]

omit [DecidableEq ι] in
/-- The uniform distribution on a nonempty set `A` has the density `uniformDensity A`, the
function `φ_A = 1_A / 𝔼[1_A]` [O'Donnell, Definition 1.22][ODonnell2014]. -/
theorem density_uniformOfFinset (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    density (uniformOfFinset A hA) = uniformDensity A := by
  funext y
  rw [density_apply, uniformDensity, uniformMass, uniformOfFinset_apply]
  split_ifs <;> simp

/-- The uniform distribution has the constant density one. -/
theorem density_uniformOfFintype : density (uniformOfFintype (ι → Bool)) = fun _ => 1 := by
  funext y
  rw [density_apply, uniformOfFintype_apply]
  simp

/-- **Convolution with a density** averages translates: `(φ ∗ g)(x) = 𝔼_{y ∼ φ} g(x + y)`
[O'Donnell, Proposition 1.25][ODonnell2014]. At `x = 0` this is `𝔼_{y ∼ φ} g(y) = (φ ∗ g)(0)`. -/
theorem convolution_density (X : PMF (ι → Bool)) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    convolution (density X) g x = ∑ y, (X y).toReal * g (x + y) := by
  rw [convolution, sum_toReal_mul_eq_expect_density_mul]

/-- **The convolution of two densities** is the density of the sum `y + z` of independent samples
`y ∼ X` and `z ∼ Y`; in particular it is a density [O'Donnell, Proposition 1.26][ODonnell2014]. -/
theorem convolution_density_density (X Y : PMF (ι → Bool)) :
    convolution (density X) (density Y) = density (X.bind fun y => Y.map (y + ·)) := by
  funext x
  rw [convolution_density, density_apply, bind_apply_toReal, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hmap := map_apply_of_injective Y (add_right_injective y) (y + x)
  rw [BitString.add_cancel_left] at hmap
  rw [density_apply, hmap, add_comm x y]
  ring

/-! ### Distances through densities -/

/-- **Statistical distance through densities**: `dist X Y = ‖φ - ψ‖₁ / 2` for the uniform
`L¹` norm [O'Donnell, Exercise 1.23(a)][ODonnell2014]. The library's statistical distance is the
half `ℓ¹` distance of the mass functions, and `dist_eq_sSup_event` identifies it with the largest
difference of event probabilities, the book's definition. -/
theorem dist_eq_expect_abs_density_sub (X Y : PMF (ι → Bool)) :
    dist X Y = (𝔼 x, |density X x - density Y x|) / 2 := by
  rw [dist_eq, expect_cube_eq_sum_div]
  congr 1
  rw [eq_div_iff (by positivity), sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [density_apply, density_apply, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Fintype.card ι), mul_comm]

/-- **Collision probability through the density**: two independent samples of `X` agree with
probability `‖φ‖₂² / 2ⁿ` [O'Donnell, Exercise 1.23(b)][ODonnell2014]. -/
theorem collisionProbability_eq_expect_density_sq (X : PMF (ι → Bool)) :
    collisionProbability X = (𝔼 x, density X x ^ 2) / 2 ^ Fintype.card ι := by
  rw [collisionProbability_eq_sum, expect_cube_eq_sum_div, div_div, eq_div_iff (by positivity),
    sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [density_apply]
  ring

/-- **The `χ²`-divergence through densities**: when `X.support ⊆ Y.support` (in particular when
`Y` has full support), `chiSquare X Y = 𝔼_{y ∼ Y}[(φ(y) / ψ(y) - 1)²]`
[O'Donnell, Exercise 1.23(c)][ODonnell2014]. -/
theorem chiSquare_eq_sum_density {X Y : PMF (ι → Bool)} (h : X.support ⊆ Y.support) :
    chiSquare X Y = ∑ y, (Y y).toReal * (density X y / density Y y - 1) ^ 2 := by
  rw [chiSquare_eq_sum h]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : Y y = 0
  · simp [hy]
  · have hY : (Y y).toReal ≠ 0 := (ENNReal.toReal_pos hy (Y.apply_ne_top y)).ne'
    have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
    rw [density_apply, density_apply, mul_div_mul_left _ _ h2]
    field_simp [hY]

/-- **The `χ²`-distance from uniform is the variance of the density**:
`chiSquare X uniform = Var[φ]` [O'Donnell, Exercise 1.23(c)][ODonnell2014]. -/
theorem chiSquare_uniformOfFintype (X : PMF (ι → Bool)) :
    chiSquare X (uniformOfFintype (ι → Bool)) = 𝔼 x, (density X x - 𝔼 y, density X y) ^ 2 := by
  rw [chiSquare_eq_sum_density (fun x _ => mem_support_uniformOfFintype x),
    sum_toReal_mul_eq_expect_density_mul]
  simp only [density_uniformOfFintype, one_mul, div_one, expect_density]

/-- **Distance to uniform through the variance of the density**: `X` is within `√Var[φ] / 2` of
uniform [O'Donnell, Exercise 1.23(d)][ODonnell2014]. -/
theorem dist_uniform_le_sqrt_variance_density (X : PMF (ι → Bool)) :
    dist X (uniformOfFintype (ι → Bool)) ≤
      Real.sqrt (𝔼 x, (density X x - 𝔼 y, density X y) ^ 2) / 2 := by
  rw [← chiSquare_uniformOfFintype]
  exact dist_le_sqrt_chiSquare_div_two (fun x _ => mem_support_uniformOfFintype x)

/-- **Densities of small support have large `L²` norm**: if `X` is supported on a set `A` of
relative size `δ = |A| / 2ⁿ`, then `‖φ‖₂² ≥ 1 / δ` [O'Donnell, Exercise 1.24][ODonnell2014]. The
uniform distribution on `A` attains equality (`expect_density_uniformOfFinset_sq`). -/
theorem two_pow_div_card_le_expect_density_sq (X : PMF (ι → Bool)) (A : Finset (ι → Bool))
    (hA : ∀ y ∉ A, X y = 0) : 2 ^ Fintype.card ι / #A ≤ 𝔼 x, density X x ^ 2 := by
  have hsum : ∑ y ∈ A, (X y).toReal = 1 := by
    rw [← Cslib.Probability.PMF.sum_toReal X]
    exact sum_subset (subset_univ A) fun y _ hy => by rw [hA y hy, ENNReal.toReal_zero]
  have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun y => (X y).toReal)
  have hA' : ∑ y ∈ A, (X y).toReal ^ 2 = ∑ y, (X y).toReal ^ 2 :=
    sum_subset (subset_univ A) fun y _ hy => by rw [hA y hy, ENNReal.toReal_zero, sq, zero_mul]
  rw [hsum, one_pow, hA', ← collisionProbability_eq_sum,
    collisionProbability_eq_expect_density_sq] at hcs
  have hcard : (0 : ℝ) < #A := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp at hsum
    · exact_mod_cast hne.card_pos
  rw [div_le_iff₀ hcard]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at hcs
  linarith

/-- The uniform density on a nonempty set `A` of relative size `δ = |A| / 2ⁿ` has
`‖φ_A‖₂² = 1 / δ`, the equality case of [O'Donnell, Exercise 1.24][ODonnell2014]. -/
theorem expect_density_uniformOfFinset_sq (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    𝔼 x, density (uniformOfFinset A hA) x ^ 2 = 2 ^ Fintype.card ι / #A := by
  have hcard : (#A : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have h (x : ι → Bool) : density (uniformOfFinset A hA) x ^ 2 =
      if x ∈ A then ((2 : ℝ) ^ Fintype.card ι / #A) ^ 2 else 0 := by
    rw [density_uniformOfFinset, uniformDensity, uniformMass]
    split_ifs <;> simp [div_eq_mul_inv]
  simp only [h, expect_cube_eq_sum_div, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

end Cslib.BitString
