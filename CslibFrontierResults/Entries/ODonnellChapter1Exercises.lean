/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.Arith.FWHT
import CslibFrontier.Computability.DecisionTree.LinearIdentification
import CslibFrontier.Foundations.BooleanAnalysis.CanonicalForm
import CslibFrontier.Foundations.BooleanAnalysis.DegreeProperties
import CslibFrontier.Foundations.BooleanAnalysis.Dual
import CslibFrontier.Foundations.BooleanAnalysis.SpectrumObstructions
import CslibFrontier.Foundations.BooleanAnalysis.WalshHadamard
import CslibFrontier.Probability.PMF.Variance

/-!
# Collected results: Chapter 1 exercises of O'Donnell's *Analysis of Boolean Functions*
-/

register_result "odonnell-odd-support-fourier-nonzero" where
  title := "Odd-weight 0/1 Boolean functions have all Fourier coefficients nonzero"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.3",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 35" }
  ]
  theorems := [Cslib.BitString.fourierCoeff_bitVal_ne_zero_of_odd_card]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 35): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "For any finite coordinate type ι and f : (ι → Bool) → Bool, if the number of inputs \
    with f(x) = true is odd, then every Fourier coefficient f̂(S) of its 0/1 reading bitVal ∘ f \
    is nonzero (and in particular its support has full size 2^n). The book assumes n > 1, which \
    is not needed."

register_result "odonnell-unique-large-fourier-coeff" where
  title := "At most one Fourier coefficient of a ±1 Boolean function exceeds 1/2 in magnitude"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.5",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 35" }
  ]
  theorems := [
    Cslib.BitString.eq_of_one_half_lt_abs_fourierCoeff_signVal,
    Cslib.BitString.exists_lpNorm_two_eq_one_two_large_fourierCoeff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 35): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "For any ±1-valued Boolean function f : (ι → Bool) → Bool over a finite coordinate \
    type ι, if |f̂(S)| > 1/2 and |f̂(T)| > 1/2 then S = T. In contrast, for any nonempty ι there \
    exists a real-valued function f with ‖f‖₂ = 1 (Parseval sum 1) having two distinct Fourier \
    coefficients strictly exceeding 1/2 (witnessed in the proof by two coefficients of 1/√2), \
    showing that the Boolean codomain cannot be relaxed to ‖f‖₂ = 1."

register_result "odonnell-random-boolean-fourier-moments" where
  title := "Mean and variance of a Fourier coefficient of a uniformly random Boolean function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.7",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 35" }
  ]
  theorems := [
    Cslib.BitString.expect_fourierCoeff_signVal,
    Cslib.BitString.expect_fourierCoeff_signVal_sq,
    Cslib.BitString.variance_fourierCoeff_signVal
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 35): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "Over a uniformly random Boolean function f : (ι → Bool) → Bool on any finite \
    coordinate type ι, every Fourier coefficient f̂(S) of signVal ∘ f has expectation 0 and \
    second moment (hence variance) 2^(-|ι|)."

register_result "odonnell-boolean-dual-odd-even" where
  title := "Boolean dual, odd/even decomposition, and their Fourier spectra"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.8",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 35" }
  ]
  theorems := [
    Cslib.BitString.fourierCoeff_dual,
    Cslib.BitString.fourierCoeff_oddPart,
    Cslib.BitString.fourierCoeff_evenPart,
    Cslib.BitString.oddPart_eq_sum_fourierCoeff,
    Cslib.BitString.evenPart_eq_sum_fourierCoeff,
    Cslib.BitString.oddPart_add_evenPart,
    Cslib.BitString.dual_eq_self_iff_eq_oddPart,
    Cslib.BitString.comp_not_eq_self_iff_eq_evenPart
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 35): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "For a real function f on the cube ι → Bool over any finite coordinate type ι, the \
    dual f†(x) = -f(-x) (written with coordinatewise Boolean negation) has Fourier coefficients \
    (-1)^(|S|+1) f̂(S). Splitting f = f^{odd} + f^{even} with f^{odd} = (f + f†)/2 and \
    f^{even} = (f - f†)/2 restricts the Fourier expansion to odd- and even-sized subsets \
    respectively, characterizing self-dual (odd) and even functions."

register_result "odonnell-zero-one-multilinear-rep" where
  title := "Multilinear 0/1 polynomial representation, Möbius bound, and sign-to-0/1 change"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.9(b)–(d)",
      locator := "arXiv:2105.10386v1, §1.7, printed pp. 35–36" }
  ]
  theorems := [
    Cslib.BitString.monomial_expansion_unique,
    Cslib.BitString.eval_multilinearExtension_eq_sum_subsetMobius,
    Cslib.BitString.abs_subsetMobius_bitVal_le,
    Cslib.BitString.eval_multilinearExtension_bitVal_eq_half_sub
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, pp. 35–36): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "On the 0/1 cube over a finite coordinate type ι: (b) the monomial expansion \
    f(x) = ∑_S c_S ∏_{i ∈ S} x_i is unique, and the multilinear extension equals the subset \
    Möbius expansion ∑_S subsetMobius f S · ∏_{i ∈ S} x_i; (c) for 0/1-valued functions the \
    integer Möbius coefficients satisfy |c_S| ≤ 2^|S| (hence lie in [-2^n, 2^n]); (d) the \
    multilinear 0/1 polynomial q satisfies q(x) = 1/2 - (1/2) p(1 - 2x) where p is the ±1 \
    Fourier polynomial."

register_result "odonnell-fourier-degree-invariance" where
  title := "Invariance of Fourier degree under nonzero affine maps and span characterization"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.10(a)–(b)",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 36" }
  ]
  theorems := [
    Cslib.BitString.totalDegree_const_add_const_mul,
    Cslib.BitString.totalDegree_le_iff_mem_span_dependsOn
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 36): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "Over any finite coordinate type ι: (a) for any function f : (ι → Bool) → F over a \
    field and scalars a, b with b ≠ 0, totalDegree (a + b · f) = totalDegree f unconditionally \
    (using totalDegree 0 = 0, so the book's hypotheses f ≠ 0 and a + b · f ≠ 0 are not needed); \
    (b) for finite ι over any commutative ring R, totalDegree f ≤ k if and only if f lies in \
    the R-linear span of functions depending on at most k coordinates (k-juntas). Part (c) asks \
    which concrete functions from Exercise 1.1 have nontrivial degree."

register_result "odonnell-walsh-hadamard-matrix" where
  title := "Walsh-Hadamard transform via the Sylvester-Hadamard matrix and Fourier inversion"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.12(a), (b), (d)",
      locator := "arXiv:2105.10386v1, §1.7, printed pp. 36–37" }
  ]
  theorems := [
    Cslib.BitString.sylvesterHadamard_apply_equivFin,
    Cslib.BitString.inv_two_pow_mul_sylvesterHadamard_mulVec,
    Cslib.BitString.fourierCoeff_fourierCoeff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, pp. 36–37): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "Connects Fourier coefficients on BitString n to Matrix.sylvesterHadamard n (the \
    2^n × 2^n Sylvester-Hadamard matrix H_{2^n}) via the LSB-first equivalence \
    BitString.equivFin: (a)–(b) the (x, y) entry is χ_y(x) and 2^(-n) H_{2^n} · f gives the \
    Fourier spectrum f̂; (d) Fourier inversion satisfies (f̂)^ = 2^(-n) f. Part (c) is registered \
    separately as odonnell-fast-walsh-hadamard-transform."

register_result "odonnell-fast-walsh-hadamard-transform" where
  title := "Fast Walsh-Hadamard Transform in n 2^n additions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.12(c)",
      locator := "arXiv:2105.10386v1, §1.7, printed pp. 36–37" }
  ]
  theorems := [
    Cslib.Query.eval_fwht,
    Cslib.Query.cost_fwht,
    Cslib.Query.countQueries_fwht
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, pp. 36–37): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "In the exact arithmetic query model FreeM (ArithQuery α), the divide-and-conquer \
    Fast Walsh-Hadamard Transform fwht computes the Sylvester-Hadamard product H_{2^n} · a for \
    any commutative ring α using exactly n · 2^n additions/subtractions and 0 multiplications \
    (cost_fwht and countQueries_fwht)."

register_result "odonnell-sign-variance-identities" where
  title := "Pairwise variance identities for ±1-valued random variables"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.17",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 37" }
  ]
  theorems := [
    Cslib.Probability.PMF.variance_eq_half_expect_sq_sub,
    Cslib.Probability.PMF.variance_eq_two_mul_toOuterMeasure_ne,
    Cslib.Probability.PMF.variance_eq_expect_abs_sub
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 37): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "For any finite distribution D: (a) Var[f] = (1/2) E_{x,y∼D}[(f(x) - f(y))²] for \
    every real f; (b) when f takes values in {-1, 1}, Var[f] = 2 Pr_{x,y∼D}[f(x) ≠ f(y)] for \
    independent x, y ∼ D; (c) Var[f] = E_{x∼D}[|f(x) - E_D[f]|]."

register_result "odonnell-degree-two-four-junta" where
  title := "Every degree-2 Boolean function is a 4-junta, and 4 is sharp"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.19(c)",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 37" }
  ]
  theorems := [
    Cslib.BitString.exists_card_le_four_dependsOn_of_mem_lowDegree_two,
    Cslib.BitString.exists_levelWeight_two_signVal_eq_one_four_relevant
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 37): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "Every Boolean function f : (ι → Bool) → Bool over a finite coordinate type ι with \
    signVal ∘ f ∈ lowDegree ℝ ι 2 (equivalently W^{≤2}[f] = 1) depends on at most 4 coordinates. \
    Conversely, on Fin 4 there exists a Boolean function with W²[f] = 1 (hence W^{≤2}[f] = 1) \
    that depends on all 4 coordinates, showing that the junta size 4 is sharp."

register_result "odonnell-no-two-or-three-sparse-boolean" where
  title := "No ±1 Boolean function has Fourier sparsity 2 or 3"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.21",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 37" }
  ]
  theorems := [
    Cslib.BitString.four_le_card_fourierSupport_signVal
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 37): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "For any Boolean function f : (ι → Bool) → Bool over a finite coordinate type ι, if \
    the Fourier support of signVal ∘ f has cardinality at least 2 then it has cardinality at \
    least 4; in particular, no ±1-valued Boolean function has exactly 2 or exactly 3 nonzero \
    Fourier coefficients."

register_result "odonnell-linear-function-query-complexity" where
  title := "Exact query complexity n for identifying an unknown linear function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.27",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 38" }
  ]
  theorems := [
    Cslib.BitString.eval_linearIdTree_parityOn,
    Cslib.BitString.exists_queryTree_identifies_parityOn_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 38): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "In the deterministic adaptive query-tree model Cslib.QueryTree over any finite \
    coordinate type ι, an unknown linear function χ_S (represented as \
    parityOn S : (ι → Bool) → Bool) can be identified in q queries if and only if |ι| ≤ q: \
    linearIdTree identifies S in |ι| non-adaptive queries at the standard basis vectors, and any \
    depth-q query tree has at most 2^q leaves, which cannot distinguish all 2^|ι| linear \
    functions when q < |ι|."

register_result "odonnell-fourier-canonical-form" where
  title := "Fourier-lexicographic canonical form under coordinate and signed permutations"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.30(b), (c), (e)",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 39" }
  ]
  theorems := [
    Cslib.BitString.canonicalSet_nonempty,
    Cslib.BitString.eq_of_mem_canonicalSet,
    Cslib.BitString.exists_permAct_eq_canonicalForm,
    Cslib.BitString.canonicalForm_eq_of_permAct,
    Cslib.BitString.signedCanonicalSet_nonempty,
    Cslib.BitString.eq_of_mem_signedCanonicalSet,
    Cslib.BitString.exists_signedPermAct_eq_signedCanonicalForm,
    Cslib.BitString.signedCanonicalForm_eq_of_signedPermAct
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by src-comm-18180 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 39): \
    https://github.com/cslib-community/cslib-frontier/pull/18180#issuecomment-7877753003"
  scope := "Over any finite linearly ordered coordinate type ι, iterative lexicographic \
    maximization of degree-k Fourier coefficient vectors (k = 1, …, |ι|) produces a nonempty \
    surviving set P_n on which every symmetry yields the same function (part (b)), defining a \
    canonical form under coordinate permutations (part (c)) and extending parts (b)–(c) to \
    signed coordinate permutations (part (e)). Part (a) for signed permutations and part (d)'s \
    Õ(2^n) runtime bound under distinct degree-1 coefficients are not formalized."
