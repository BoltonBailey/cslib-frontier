/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian

/-!
# Collected results: discrete Gaussian zCDP and sub-Gaussian tails
-/

register_result "cks20-discrete-gaussian-zcdp-tails" where
  title := "Discrete Gaussian mechanism: lattice and integer zCDP bounds, multivariate and \
    scaled-grid variants, and sub-Gaussian moments and tails"
  topic := "differential privacy"
  sources := [
    { paper := CanonneKamathSteinke2020,
      theorem := "Definition 1 (eq. (1)), Theorem 4, Proposition 5 (eq. (2)), Theorem 14, \
        Lemma 16, Corollary 17, §3.1 centered-expectation remark, and §3.3 (eqs. (46)–(47))",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, §§1, 2.1, 2.4, 3, 3.1, 3.3, \
        pp. 3, 6–7, 15, 19–20, 26" }
  ]
  theorems := [
    Cslib.Privacy.renyiDiv_discreteGaussian_le,
    Cslib.Privacy.renyiDiv_discreteGaussian_eq,
    Cslib.Privacy.zeroConcentratedDP_discreteGaussian,
    Cslib.Privacy.renyiDiv_discreteGaussian_int_le,
    Cslib.Privacy.renyiDiv_discreteGaussian_int_eq,
    Cslib.Privacy.zeroConcentratedDP_addNoise_discreteGaussian,
    Cslib.Privacy.zeroConcentratedDP_addNoise_discreteGaussian_div,
    Cslib.Privacy.zeroConcentratedDP_piFintype_discreteGaussian,
    Cslib.Privacy.zeroConcentratedDP_piFintype_discreteGaussian_isotropic,
    Cslib.Privacy.zeroConcentratedDP_discreteGaussianGrid,
    Cslib.Privacy.discreteGaussian_mgf_le,
    Cslib.Privacy.discreteGaussian_mean,
    Cslib.Privacy.discreteGaussian_second_moment_le,
    Cslib.Privacy.discreteGaussian_toOuterMeasure_Ici_le
  ]
  corollaries := [
    Cslib.Privacy.discreteGaussian_apply,
    Cslib.Privacy.discreteGaussianGrid_apply_mul,
    Cslib.Privacy.discreteGaussianGrid_apply_mul_eq_div,
    Cslib.Privacy.renyiDiv_discreteGaussianGrid_le,
    Cslib.Privacy.discreteGaussian_toOuterMeasure_abs_ge_le,
    Cslib.Privacy.addNoise_discreteGaussian_toOuterMeasure_abs_sub_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-20467 on PR #20467 (https://github.com/cslib-community/cslib-frontier/pull/20467) \
    at commit 2117763c63b1 (see PR comment; not human review): SOURCE PASS against \
    CanonneKamathSteinke2020 arXiv:2004.00010v5 (SHA-256 c399f914) and arXiv:2004.00010v6 \
    (SHA-256 cee36ece), §§1, 2.1, 2.4, 3, 3.1, 3.3 (Def. 1 eq. (1), Thm. 4, Prop. 5 eq. (2), \
    Lemma 6 eq. (3), Thm. 14, Lemma 16, Cor. 17, eqs. (46)-(47), pp. 3, 6-7, 15, 19-20, 26); \
    NeurIPS 2020 proceedings copy and MicciancioRegev2007 PDF (cited via \
    ZLattice.gaussianMass_le_gaussianMass_zero) not on disk / not inspected in this pass."
  scope := "Ideal discrete distributions (PMF L, PMF ℤ, PMF (ι → ℤ), PMF ℝ) over arbitrary \
    (D, Adj) generalizing X^n / single-entry adjacency; exact finite-bit sampling algorithms \
    (CKS20 §5) are not modelled here. discreteGaussian (Definition 1, eq. (1)) is defined for \
    arbitrary real location μ : ℝ and σ > 0, with privacy/moment bounds specialized to integer or \
    zero centers. The lattice completing-the-square Rényi divergence bound, equality condition, \
    and zCDP mechanism generalize CKS20 Proposition 5 and Theorem 4 to every discrete ℤ-submodule \
    L of a finite-dimensional real inner product space E without IsZLattice or MeasurableSpace, \
    using ZLattice.gaussianMass_le_gaussianMass_zero (MicciancioRegev2007 Lemma 2.9; 1-D case \
    CKS20 Lemma 6). Proposition 5 is formalized for finite orders 1 < α (matching \
    ZeroConcentratedDP; no α → 1 KL limit). Theorem 14 covers arbitrary finite index types \
    [Fintype ι] with both weighted and isotropic ℓ₂ sensitivity (dropping ε > 0 / Δ > 0). §3.3 \
    eqs. (46)–(47) cover arbitrary positive grid spacing γ > 0 (including dyadic grids 2⁻ᵏ • ℤ); \
    convergence to the continuous Gaussian (Proposition 27) is not formalized here. Lemma 16 and \
    Corollary 17 reuse Cslib.ForMathlib.ZLattice.hasSubgaussianMGF_discreteGaussianInt_zero and \
    ProbabilityTheory.HasSubgaussianMGF, proving E[exp(t X)] ≤ exp(t² σ² / 2), E[X] = 0, \
    Var[X] = E[X²] ≤ σ², and Pr[X ≥ r] ≤ exp (-r² / (2 σ²)) for all r ≥ 0."
