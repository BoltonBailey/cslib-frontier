/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.BitString.Density

/-!
# Collected results: probability densities and convolution on the Boolean cube
-/

register_result "odonnell-cube-densities" where
  title := "Densities on the Boolean cube and expectations through them"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 1.20 and Fact 1.21",
      locator := "arXiv:2105.10386v1, §1.5, printed p. 29" }
  ]
  theorems := [
    Cslib.BitString.exists_density_eq_iff,
    Cslib.BitString.sum_toReal_mul_eq_expect_density_mul
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by agy-results-1219 \
    (under SamuelSchlesinger) at head 5aa4845452 against O'Donnell (arXiv:2105.10386v1): \
    https://github.com/cslib-community/cslib-frontier/pull/18176#issuecomment-7862573423"
  scope := "A distribution X on the cube ι → Bool, for any finite coordinate type ι, has the \
    density φ(y) = 2^n Pr[X = y]. A real function on the cube is such a density if and only if \
    it is nonnegative with uniform expectation one, which is the book's definition of a density; \
    the distribution y ∼ φ with Pr[y] = φ(y)/2^n is the PMF whose density is φ, and \
    density_injective makes it unique. For every real g, E_{y∼X}[g(y)] = E_x[φ(x) g(x)], with \
    the expectation under X written as the sum of Pr[X = y] g(y)."

register_result "odonnell-point-density-fourier" where
  title := "Fourier expansion of a point-mass density"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Fact 1.23 and Exercise 1.1(d)",
      locator := "arXiv:2105.10386v1, §1.5, printed p. 29; §1.7, printed p. 33" }
  ]
  theorems := [
    Cslib.BitString.density_pure_zero,
    Cslib.BitString.fourierCoeff_density_pure
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by agy-results-1219 \
    (under SamuelSchlesinger) at head 5aa4845452 against O'Donnell (arXiv:2105.10386v1): \
    https://github.com/cslib-community/cslib-frontier/pull/18176#issuecomment-7862573423"
  scope := "The density of the point mass at the all-false string 0 (the book's all-zeros \
    string) is the function y ↦ ∑_S χ_S(y), so every Fourier coefficient is 1 (Fact 1.23). More \
    generally the density φ_{a} of the point mass at any a has Fourier coefficients χ_S(a), which \
    gives its Fourier expansion (Exercise 1.1(d)). Both follow from fourierCoeff_density: the \
    Fourier coefficients of any density are the biases of its distribution."

register_result "odonnell-convolution-with-density" where
  title := "Convolving with a density averages translates"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 1.25",
      locator := "arXiv:2105.10386v1, §1.5, printed p. 30" }
  ]
  theorems := [Cslib.BitString.convolution_density]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by agy-results-1219 \
    (under SamuelSchlesinger) at head 5aa4845452 against O'Donnell (arXiv:2105.10386v1): \
    https://github.com/cslib-community/cslib-frontier/pull/18176#issuecomment-7862573423"
  scope := "For the density φ of any distribution X on the cube, every real g and every x, \
    (φ ∗ g)(x) = E_{y∼X}[g(x + y)], where convolution is (f ∗ g)(x) = E_y[f(y) g(x + y)] \
    (Definition 1.24) and + is coordinatewise addition mod 2, so x − y = x + y. Taking x = 0 \
    gives the book's E_{y∼φ}[g(y)] = (φ ∗ g)(0)."

register_result "odonnell-convolution-of-densities" where
  title := "The convolution of two densities is the density of the sum"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 1.26",
      locator := "arXiv:2105.10386v1, §1.5, printed p. 30" }
  ]
  theorems := [Cslib.BitString.convolution_density_density]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by agy-results-1219 \
    (under SamuelSchlesinger) at head 5aa4845452 against O'Donnell (arXiv:2105.10386v1): \
    https://github.com/cslib-community/cslib-frontier/pull/18176#issuecomment-7862573423"
  scope := "For distributions X and Y on the cube with densities φ and ψ, φ ∗ ψ is the density \
    of the distribution of y + z for independent y ∼ X and z ∼ Y, written \
    X.bind (fun y => Y.map (y + ·)); in particular φ ∗ ψ is a density. Every density is the \
    density of some distribution (exists_density_eq_iff), so this covers every pair of \
    densities."

register_result "odonnell-convolution-assoc-comm" where
  title := "Convolution on the Boolean cube is commutative and associative"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.25",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 38" }
  ]
  theorems := [Cslib.BitString.convolution_comm, Cslib.BitString.convolution_assoc]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by agy-results-1219 \
    (under SamuelSchlesinger) at head 5aa4845452 against O'Donnell (arXiv:2105.10386v1): \
    https://github.com/cslib-community/cslib-frontier/pull/18176#issuecomment-7862573423"
  scope := "For all real functions f, g, h on the cube over any finite coordinate type, \
    f ∗ g = g ∗ f and f ∗ (g ∗ h) = (f ∗ g) ∗ h. The exercise asks for proofs directly from \
    the definition; associativity is proved here by comparing Fourier coefficients through the \
    convolution theorem."

register_result "odonnell-density-distances" where
  title := "Distances between distributions through their densities"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.23",
      locator := "arXiv:2105.10386v1, §1.7, printed pp. 37–38" }
  ]
  theorems := [
    Cslib.BitString.dist_eq_expect_abs_density_sub,
    Cslib.BitString.collisionProbability_eq_expect_density_sq,
    Cslib.BitString.chiSquare_eq_sum_density,
    Cslib.BitString.chiSquare_uniformOfFintype,
    Cslib.BitString.dist_uniform_le_sqrt_variance_density
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by agy-results-1219 \
    (under SamuelSchlesinger) at head 5aa4845452 against O'Donnell (arXiv:2105.10386v1): \
    https://github.com/cslib-community/cslib-frontier/pull/18176#issuecomment-7862573423"
  scope := "For distributions X, Y on the cube with densities φ, ψ: (a) the statistical \
    distance is E_x|φ(x) − ψ(x)| / 2; the library defines it as half the ℓ¹ distance of the mass \
    functions, which dist_eq_sSup_event identifies with the book's maximum over events of \
    |Pr_X[A] − Pr_Y[A]|. (b) The collision probability is E_x[φ(x)²] / 2^n. (c) When \
    X.support ⊆ Y.support (in particular when Y has full support), the χ²-divergence \
    chiSquare X Y equals E_{y∼Y}[(φ(y) / ψ(y) − 1)²], and for uniform Y it is Var[φ]. (d) The \
    statistical distance from uniform is at most √Var[φ] / 2. Variances are E_x[(φ(x) − E φ)²]."

register_result "odonnell-density-support-l2" where
  title := "Densities supported on a small set have large L² norm"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.24",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 38" }
  ]
  theorems := [
    Cslib.BitString.two_pow_div_card_le_expect_density_sq,
    Cslib.BitString.expect_density_uniformOfFinset_sq
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by agy-results-1219 \
    (under SamuelSchlesinger) at head 5aa4845452 against O'Donnell (arXiv:2105.10386v1): \
    https://github.com/cslib-community/cslib-frontier/pull/18176#issuecomment-7862573423"
  scope := "If a distribution X on the cube puts no mass outside a finite set A, its density φ \
    satisfies E_x[φ(x)²] ≥ 2^n / |A| = 1/δ for the volume δ = |A| / 2^n = E[1_A]; the uniform \
    distribution on a nonempty A attains equality. The book states the cube as {−1, 1}^n; the \
    statement here is for ι → Bool over any finite ι."
