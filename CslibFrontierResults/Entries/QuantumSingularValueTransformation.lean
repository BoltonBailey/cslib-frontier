/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.QSVT.BlockEncoding
import CslibFrontier.Foundations.Quantum.QSVT.QSPPolynomials
import CslibFrontier.Foundations.Quantum.QSVT.QuantumSignalProcessing
import CslibFrontier.Foundations.Quantum.QSVT.SingularValueTransformation
import CslibFrontier.Foundations.Quantum.QSVT.SingularValueRobustness

/-!
# Collected results: Quantum Singular Value Transformation and Block-Encoding Calculus
-/

register_result "gslw-block-encoding" where
  title := "Block-encoding calculus: LCU, products, Halmos dilation, and Chebyshev walk"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Definitions 43–44 and 51, Lemmas 52–54",
      locator := "arXiv:1806.01838v1, §4.1–§4.4, printed pp. 41, 46–48" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.IsBlockEncoding.norm_le,
    Cslib.Quantum.QSVT.IsBlockEncoding.eq_of_exact,
    Cslib.Quantum.QSVT.IsBlockEncoding.trivial,
    Cslib.Quantum.QSVT.IsBlockEncoding.lcu,
    Cslib.Quantum.QSVT.IsBlockEncoding.prod,
    Cslib.Quantum.QSVT.IsBlockEncoding.prod_of_norm_le_right,
    Cslib.Quantum.QSVT.IsBlockEncoding.prod_unitary_reuse,
    Cslib.Quantum.QSVT.halmosUnitary_isBlockEncoding,
    Cslib.Quantum.QSVT.chebyshevWalk_pow_blockExtract,
    Cslib.Quantum.QSVT.l2_opNorm_aeval_chebyshevT_le_one
  ]
  review := .agentReviewed
  reviewNote := "Separate-context same-fleet non-author agent 6-point check (0 human reviews) \
    by up-src-19207 on 2026-12-22 at 7d82cbac3441 \
    (https://github.com/cslib-community/cslib-frontier/pull/19207#issuecomment-7945506414). \
    Checked arXiv:1806.01838v1 (67 pp., PDF SHA-256 \
    0326a3de56b10c9805074031a827b1ac4c5ee526c5ad362096adfbacc261c60d) via rendered PNGs \
    (p. 1 56a2046e, p. 41 cef9f457, p. 46 8a00c421, p. 47 743e823e, p. 48 20536da4); STOC 2019 \
    PDF not inspected locally."
  scope := "Finite-dimensional complex matrix block-encodings IsBlockEncoding U k₀ A α ε over \
    arbitrary Fintype ancilla indices κ (and qubit-typed specialization IsQubitBlockEncoding). \
    Covers operator-norm bounds (IsBlockEncoding.norm_le, §4.1), exact extraction \
    (IsBlockEncoding.eq_of_exact), trivial unitary block-encodings (§4.2, Definition 44), \
    state-preparation pairs (Definition 51) and linear combinations of unitaries \
    (IsBlockEncoding.lcu with U g = 1 off S, 0 ≤ α, 0 ≤ ε₂, proving the sharp α * ε₁ + β * ε₂ \
    bound in place of Lemma 52's printed α ε₁ + α β ε₂), product block-encodings (Lemma 53 via \
    prodBlockUnitary with α * ε + β * δ + δ * ε in IsBlockEncoding.prod, and α * ε + β * δ when \
    ‖B‖ ≤ β in prod_of_norm_le_right), and shared-ancilla product reuse for unitary A, B with \
    α = β = 1 on common (κ, k₀) (Lemma 54 via prod_unitary_reuse with bound δ + ε + 2 * √(δ * ε), \
    pp. 47–48). Library dilation/qubitization companions (not numbered in GSLW §4.1–§4.4): exact \
    (α, Bool, false, 0)-block-encoding of A via Halmos dilation (halmosUnitary_isBlockEncoding \
    for ‖A‖ ≤ α), exact (1, Bool, false, 0)-block-encoding of Chebyshev.T ℂ d (α⁻¹ • A) via \
    chebyshevWalk for Hermitian A with 0 < α and ‖A‖ ≤ α (chebyshevWalk_pow_blockExtract), and \
    ‖Chebyshev.T ℂ d A‖ ≤ 1 for Hermitian contractions ‖A‖ ≤ 1 \
    (l2_opNorm_aeval_chebyshevT_le_one). Does not formalize the Gram-matrix or quantum \
    data-structure constructions of §4.2 (Lemmas 45–50)."

register_result "gslw-qsp-polynomials" where
  title := "Quantum signal processing polynomial characterization (Theorems 4 and 5)"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Theorems 4 and 5, Lemma 6",
      locator := "arXiv:1806.01838v1, §3.1, printed pp. 10–12" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.exists_Q_of_P,
    Cslib.Quantum.QSVT.exists_Q_iff_of_P,
    Cslib.Quantum.QSVT.exists_P_of_Q,
    Cslib.Quantum.QSVT.exists_P_iff_of_Q,
    Cslib.Quantum.QSVT.even_nonneg_eq_sq_add_one_sub_sq,
    Cslib.Quantum.QSVT.exists_complex_qsp_of_real,
    Cslib.Quantum.QSVT.exists_complex_qsp_of_real_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context same-fleet non-author agent 6-point check (0 human reviews) \
    by up-src-19207 on 2026-12-22 at 7d82cbac3441 \
    (https://github.com/cslib-community/cslib-frontier/pull/19207#issuecomment-7945506414). \
    Checked arXiv:1806.01838v1 (67 pp., PDF SHA-256 \
    0326a3de56b10c9805074031a827b1ac4c5ee526c5ad362096adfbacc261c60d) via rendered PNGs \
    (p. 1 56a2046e, p. 10 e8e9d56a, p. 11 263ee575, p. 12 adfcc445); STOC 2019 PDF not \
    inspected locally."
  scope := "Exact algebraic characterizations of QSP polynomial pairs (P, Q) ∈ ℂ[X]² and \
    real-part QSP pairs (P_R, Q_R) ∈ ℝ[X]² over degree bounds ≤ k / < k and parity HasParity \
    for all k : ℕ: iff characterizations completing P to (P, Q) (Theorem 4, exists_Q_iff_of_P), \
    completing Q to (P, Q) (Theorem 4 second part, exists_P_iff_of_Q), nonnegative \
    even-polynomial sum-of-squares decomposition (Lemma 6, even_nonneg_eq_sq_add_one_sub_sq), \
    and lifting real pairs (P_R, Q_R) satisfying P_R(x)² + (1 - x²) Q_R(x)² ≤ 1 on [-1, 1] to \
    complex QSP pairs (Theorem 5, exists_complex_qsp_of_real_iff). Proofs use classical complex \
    root existence (Complex.exists_root); classical root-finding complexity O(poly(d, log(1/ε))) \
    (p. 12) is not formalized."

register_result "gslw-quantum-signal-processing" where
  title := "Quantum signal processing with SU(2) and reflection parameterizations"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Theorem 3, Definition 7, Corollary 8, Lemma 9, and Corollary 10",
      locator := "arXiv:1806.01838v1, §3.1, printed pp. 8–9, 12–14" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.exists_polynomials_of_qspUnitary,
    Cslib.Quantum.QSVT.exists_qspUnitary_of_polynomials,
    Cslib.Quantum.QSVT.qspUnitary_iff_polynomials,
    Cslib.Quantum.QSVT.qspReflect_chebyshev,
    Cslib.Quantum.QSVT.exists_qspReflect_of_P,
    Cslib.Quantum.QSVT.exists_qspReflect_of_real
  ]
  review := .agentReviewed
  reviewNote := "Separate-context same-fleet non-author agent 6-point check (0 human reviews) \
    by up-src-19207 on 2026-12-22 at 7d82cbac3441 \
    (https://github.com/cslib-community/cslib-frontier/pull/19207#issuecomment-7945506414). \
    Checked arXiv:1806.01838v1 (67 pp., PDF SHA-256 \
    0326a3de56b10c9805074031a827b1ac4c5ee526c5ad362096adfbacc261c60d) via rendered PNGs \
    (p. 1 56a2046e, p. 7 d9d7c5b9, p. 8 27dce917, p. 9 cce8c7d3, p. 12 adfcc445, \
    p. 13 45e4e751, p. 14 cfdb5e05); STOC 2019 PDF not inspected locally."
  scope := "Full equivalence between SU(2)-like signal-processing unitaries qspUnitary Φ x \
    and polynomial pairs (P, Q) satisfying Theorem 3 properties (i)–(iii) \
    (qspUnitary_iff_polynomials, pp. 8–9), together with reflection-basis QSP (Definition 7, \
    p. 12) for complex polynomials (Corollary 8 one-way realization, exists_qspReflect_of_P, \
    d ≥ 1, fixing Eq. (16)'s right-factor sign typo on p. 13 and matching boundary formulas at \
    ±1 and 0), real bounded polynomials on [-1, 1] (Corollary 10, exists_qspReflect_of_real, \
    d ≥ 1, returning (P, Φ) with rePoly P = P_R and exact qspReflect realization without \
    re-exposing the three Corollary 8 norm bounds on P), and explicit Chebyshev realization for \
    all d ≥ 0 (Lemma 9, qspReflect_chebyshev, p. 13). Proves existence of Φ ∈ ℝ^d rather than \
    classical runtime bounds (Theorem 3 O(k²) on p. 10, Corollary 10 O(poly(d, log(1/δ))) on \
    p. 14)."

register_result "gslw-singular-value-transformation" where
  title := "Quantum singular value transformation by alternating phase modulation"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Definitions 15–16, Theorem 17, Corollary 18, and Lemma 22 (telescoping step)",
      locator := "arXiv:1806.01838v1, §3.2–§3.3, printed pp. 17–20, 24" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.proj_altPhaseSeq_odd_of_qspReflect,
    Cslib.Quantum.QSVT.proj_altPhaseSeq_even_of_qspReflect,
    Cslib.Quantum.QSVT.exists_altPhaseSeq_odd,
    Cslib.Quantum.QSVT.exists_altPhaseSeq_even,
    Cslib.Quantum.QSVT.exists_altPhaseSeq_of_real,
    Cslib.Quantum.QSVT.blockExtract_altPhaseSeq_odd,
    Cslib.Quantum.QSVT.blockExtract_altPhaseSeq_even,
    Cslib.Quantum.QSVT.svTransformEven_polynomial,
    Cslib.Quantum.QSVT.svTransformOdd_polynomial,
    Cslib.Quantum.QSVT.l2_opNorm_altPhaseSeq_sub_le,
    Cslib.Quantum.QSVT.l2_opNorm_svTransformEven_le,
    Cslib.Quantum.QSVT.l2_opNorm_svTransformOdd_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context same-fleet non-author agent 6-point check (0 human reviews) \
    by up-src-19207 on 2026-12-22 at 7d82cbac3441 \
    (https://github.com/cslib-community/cslib-frontier/pull/19207#issuecomment-7945506414). \
    Checked arXiv:1806.01838v1 (67 pp., PDF SHA-256 \
    0326a3de56b10c9805074031a827b1ac4c5ee526c5ad362096adfbacc261c60d) via rendered PNGs \
    (p. 1 56a2046e, p. 15 32c848a1, p. 16 100d0e02, p. 17 5662b339, p. 18 aab1a204, \
    p. 19 001dfc96, p. 20 888735de, p. 24 9a58ce57); STOC 2019 PDF not inspected locally."
  scope := "Alternating phase modulation sequences altPhaseSeq U P₀ P₁ Φ (Definition 15, p. 17, \
    with P₀ ↔ Π̃ and P₁ ↔ Π) and rectangular even/odd singular value transformations \
    svTransformEven / svTransformOdd (Definition 16, p. 18, over Matrix m n ℂ). Proves \
    Theorem 17 (pp. 18–19) for odd and even (1 ≤ d) Corollary 8 polynomials over projected \
    unitaries with phase factors Φ quantified uniformly before (ι, U, P₀, P₁) \
    (exists_altPhaseSeq_odd, exists_altPhaseSeq_even; in the even case ambient svTransformEven \
    acts as P(0) • 1 on ker P₁, so outer P₁ * · * P₁ zeros ker P₁ matching GSLW Definition \
    11/16 and Theorem 17's restriction to img Π), Corollary 18 (pp. 19–20, 1 ≤ d) for real \
    bounded polynomials via Hadamard-controlled phase sequences qspRealCtrlU \
    (exists_altPhaseSeq_of_real, quantifying Φ uniformly before (ι, U, P₀, P₁)), ancilla \
    block-encoding QSVT extraction for P₀ = P₁ = OrthogonalProj.ancilla k₀ \
    (blockExtract_altPhaseSeq_odd / _even), companion algebraic/norm properties of Definition 16 \
    (svTransformEven_polynomial, svTransformOdd_polynomial, l2_opNorm_svTransformEven_le, \
    l2_opNorm_svTransformOdd_le), and Lemma 22's phase-sequence telescoping bound \
    (l2_opNorm_altPhaseSeq_sub_le, p. 24). Does not formalize Lemma 19 gate counts (p. 20), \
    §3.4–§3.8 applications, Theorem 56 arbitrary-parity eigenvalue transformation (p. 48), or \
    §5.1 Hamiltonian simulation (pp. 49–53)."

register_result "gslw-qsvt-robustness" where
  title := "QSVT perturbation robustness and block-encoding error transfer"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Lemma 22, Theorem 17, and Corollary 18",
      locator := "arXiv:1806.01838v1, §3.2–§3.3, printed pp. 18–20, 23–24" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.l2_opNorm_svTransform_sub_le_sqrt,
    Cslib.Quantum.QSVT.IsBlockEncoding.svTransform_of_qspReflect,
    Cslib.Quantum.QSVT.exists_svTransform_of_real
  ]
  review := .agentReviewed
  reviewNote := "Separate-context same-fleet non-author agent 6-point check (0 human reviews) \
    by up-src-19207 on 2026-12-22 at 7d82cbac3441 \
    (https://github.com/cslib-community/cslib-frontier/pull/19207#issuecomment-7945506414). \
    Checked arXiv:1806.01838v1 (67 pp., PDF SHA-256 \
    0326a3de56b10c9805074031a827b1ac4c5ee526c5ad362096adfbacc261c60d) via rendered PNGs \
    (p. 1 56a2046e, p. 18 aab1a204, p. 19 001dfc96, p. 20 888735de, p. 21 7c59554a, \
    p. 22 34e61b56, p. 23 03ceaceb, p. 24 9a58ce57, p. 25 8a10a656); STOC 2019 PDF not \
    inspected locally."
  scope := "Proves Lemma 22's operator-norm perturbation bound \
    ‖P^{(SV)}(A) - P^{(SV)}(Atilde)‖ ≤ 4 d √‖A - Atilde‖ on rectangular contractions \
    A, Atilde : Matrix m n ℂ with ‖A‖, ‖Atilde‖ ≤ 1 for all d ≥ 0 and Corollary 8 complex \
    polynomials (l2_opNorm_svTransform_sub_le_sqrt), proves deterministic QSVT error transfer \
    from known qspReflect angles Φ under 0 < α and ‖A‖ ≤ α \
    (IsBlockEncoding.svTransform_of_qspReflect), and constructs a uniform \
    (1, Bool × κ, (false, k₀), 4 d √(ε / α))-block-encoding of P_R^{(SV)}(α⁻¹ • A) via \
    qspRealBlockUnitary for 1 ≤ d, P_R.natDegree ≤ d, HasParity P_R d, |P_R| ≤ 1 on [-1, 1], \
    0 < α, and ‖A‖ ≤ α with Φ : Fin d → ℝ quantified uniformly before (κ, ι, U, k₀, A, α, ε) \
    (exists_svTransform_of_real, Corollary 18 + Lemma 22). Does not formalize Lemma 23's \
    improved linear bound (pp. 24–25) or Theorem 20 / Corollary 21 modulus-of-continuity bounds \
    (pp. 21–23) beyond Corollary 8 polynomials."
