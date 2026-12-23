/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KuboAndoMeans

/-!
# Collected results: Matrix parallel sum and weighted geometric mean
-/

register_result "kubo-ando-parallel-sum" where
  title := "Parallel addition of matrices: monotonicity, concavity, and transformer inequalities"
  topic := "matrix analysis"
  sources := [
    { paper := KuboAndo1980,
      theorem := "Parallel addition (Eq. (2.4)), monotonicity (I), invertible congruence (II)₀, \
        and Theorem 3.5 (I')/(II') specialized to parallel addition",
      locator := "§2 (pp. 206–207, Eq. (2.1), (2.4)–(2.5), (I), (II)₀, PDF pp. 3–4); \
        §3 Theorem 3.5 (p. 211, (I')–(II') for parallel addition, PDF p. 8)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.parallelSum_mono,
    Cslib.ForMathlib.Matrix.parallelSum_conj_le,
    Cslib.ForMathlib.Matrix.parallelSum_conj_eq,
    Cslib.ForMathlib.Matrix.parallelSum_superadd,
    Cslib.ForMathlib.Matrix.parallelSum_concave
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.parallelSum_posDef,
    Cslib.ForMathlib.Matrix.parallelSum_eq_sub,
    Cslib.ForMathlib.Matrix.parallelSum_comm,
    Cslib.ForMathlib.Matrix.parallelSum_assoc,
    Cslib.ForMathlib.Matrix.parallelSum_smul,
    Cslib.ForMathlib.Matrix.parallelSum_self,
    Cslib.ForMathlib.Matrix.le_parallelSum_iff,
    Cslib.ForMathlib.Matrix.parallelSum_conj_le_add_smul_one
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against KuboAndo1980 \
    (https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0246/LOG_0041.pdf, Math. Ann. \
    246, 1980, 21 PDF pp. = GDZ cover + printed pp. 205–224, offset -203, SHA-256 \
    09f25962a8979d84c0d65bec637901b83cc09b0420667de7850499bb2d943aea; visually inspected rendered \
    scan pages: §2 (I) printed p. 206 / PDF p. 3, (II)₀ & Eq. (2.4) printed p. 207 / PDF p. 4, §3 \
    Theorem 3.5 (I')–(II') printed p. 211 / PDF p. 8). Checked all five parallelSum theorems in \
    CslibFrontier.Foundations.LinearAlgebra.Matrix.KuboAndoMeans; scope discloses \
    finite-dimensional PosDef domain and omission of semidefinite limit axiom (III)."
  scope := "Finite-dimensional matrix parallel addition parallelSum A B := (A⁻¹ + B⁻¹)⁻¹ on \
    Matrix n n 𝕜 over any [RCLike 𝕜] under the Loewner partial order (MatrixOrder). \
    [KuboAndo1980] §2 defines Eq. (2.4) for invertible operators and cites Anderson–Trapp for \
    (I)–(III); here we prove monotonicity (I), invertible congruence (II)₀ (for arbitrary \
    invertible C), superadditivity Theorem 3.5 (I'), and the rectangular transformer inequality \
    Theorem 3.5 (II') directly on positive definite matrices (requiring A.PosDef, B.PosDef, and \
    (Cᴴ * A * C).PosDef; outside this domain Matrix.inv falls back to 0 on singular inputs, so \
    e.g. (Cᴴ * A * C) : (Cᴴ * B * C) = 0 while Cᴴ * (A : B) * C ≠ 0 for A = B = I₂ and \
    C = diag(1, 0)). Neither the decreasing strong-operator continuity axiom (III) (p. 206) nor \
    the semidefinite limit extension is formalized; instead, parallelSum_conj_le_add_smul_one \
    proves finite-ε (ε > 0) regularization upper bounds for arbitrary (possibly singular) C \
    rather than taking the ε ↓ 0 limit. The Anderson–Duffin identity (parallelSum_eq_sub), \
    2 × 2 block characterization (le_parallelSum_iff), associativity, scaling, and the \
    self-parallel-sum identity parallelSum A A = (1/2) • A (harmonic-mean idempotence) are \
    supporting algebraic/Schur corollaries proved directly here (not numbered theorems in \
    [KuboAndo1980])."

register_result "kubo-ando-geometric-mean" where
  title := "Matrix operator geometric mean, weighted geometric means, and HM–GM–AM inequalities"
  topic := "matrix analysis"
  sources := [
    { paper := KuboAndo1980,
      theorem := "Geometric mean (Eq. (2.6)) and weighted geometric means #_t (Eq. (3.8) on \
        p. 210 with representing functions x^t in §4 p. 213, 0 < t < 1); specializations to \
        # / #_t of Theorem 3.3 (IV'), Theorem 3.5 (I')/(II'), Corollary 4.2 (transpose symmetry of \
        #_t), Eq. (4.1) self-adjointness, Corollary 4.3 (self-duality of #), Theorem 4.5 \
        (HM–GM–AM for symmetric #), and Theorem 4.8 (I'')",
      locator := "§2 (pp. 206–207, Eq. (2.1), (2.5)–(2.6), (I), (II)₀, ! ≤ # ≤ ∇, PDF pp. 3–4); \
        §3 Eq. (3.8) (p. 210, PDF p. 7) and Theorems 3.3 & 3.5 (p. 211, specialized to # / #_t, \
        PDF p. 8); §4 (pp. 213–215, Cor. 4.2, Eq. (4.1)–(4.2), Cor. 4.3, Thms 4.5 & 4.8 and \
        representing functions x^p (0 < p < 1) specialized to # / #_t, PDF pp. 10–12)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.geomMean_comm,
    Cslib.ForMathlib.Matrix.geomMean_inv,
    Cslib.ForMathlib.Matrix.geomMean_mono,
    Cslib.ForMathlib.Matrix.geomMean_conj_le,
    Cslib.ForMathlib.Matrix.geomMean_conj_eq,
    Cslib.ForMathlib.Matrix.geomMean_superadd,
    Cslib.ForMathlib.Matrix.geomMean_concave,
    Cslib.ForMathlib.Matrix.operator_hm_gm_am_ineq,
    Cslib.ForMathlib.Matrix.geomMean_parallelSum_le_parallelSum_geomMean,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_symm,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_inv
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.geomMean_posSemidef,
    Cslib.ForMathlib.Matrix.geomMean_posDef,
    Cslib.ForMathlib.Matrix.geomMean_mul_inv_mul_eq,
    Cslib.ForMathlib.Matrix.eq_geomMean_of_posSemidef_mul_inv_mul_eq,
    Cslib.ForMathlib.Matrix.isGreatest_fromBlocks_geomMean,
    Cslib.ForMathlib.Matrix.geomMean_self,
    Cslib.ForMathlib.Matrix.geomMean_smul_smul,
    Cslib.ForMathlib.Matrix.geomMean_smul,
    Cslib.ForMathlib.Matrix.le_geomMean_add_smul_one_of_posSemidef_fromBlocks,
    Cslib.ForMathlib.Matrix.geomMean_conj_le_add_smul_one,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_posDef,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_zero,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_one,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_half,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_self,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_conj_eq,
    Cslib.ForMathlib.Matrix.operator_weighted_hm_gm_am_ineq
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against KuboAndo1980 \
    (https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0246/LOG_0041.pdf, Math. Ann. \
    246, 1980, 21 PDF pp. = GDZ cover + printed pp. 205–224, offset -203, SHA-256 \
    09f25962a8979d84c0d65bec637901b83cc09b0420667de7850499bb2d943aea; visually inspected rendered \
    scan pages: §2 (I) printed p. 206 / PDF p. 3, (II)₀ & Eq. (2.5)–(2.6) printed p. 207 / PDF p. \
    4, §3 Eq. (3.8) printed p. 210 / PDF p. 7 & Thms. 3.3, 3.5 printed p. 211 / PDF p. 8, §4 Cor. \
    4.2 & Eq. (4.1)–(4.2) printed p. 213 / PDF p. 10, Cor. 4.3 & Thm. 4.5 printed p. 214 / PDF p. \
    11, Thm. 4.8 (I'') printed p. 215 / PDF p. 12). Checked all eleven geomMean and \
    geomMeanWeighted theorems; scope discloses PosDef domain and t = 1/2 bounds."
  scope := "Finite-dimensional operator geometric mean geomMean A B := S * CFC.sqrt (S⁻¹ * B * \
    S⁻¹) * S (S := CFC.sqrt A) and weighted geometric mean geomMeanWeighted t A B := S * \
    CFC.rpow (S⁻¹ * B * S⁻¹) t * S on Matrix n n 𝕜 over [RCLike 𝕜]. Proves symmetry A # B = B # A, \
    idempotence (Theorem 3.3 specialized to # and #_t), bilinear positive scaling, Loewner \
    monotonicity (I), transformer identity (II)₀, and concrete # / #_t specializations of \
    Theorem 3.5 (I')/(II'), Corollary 4.2 weight-reversal symmetry, Eq. (4.1) self-adjointness \
    of #_t and Corollary 4.3 self-duality of #, Theorem 4.5 HM–GM–AM 2 • (A : B) ≤ A # B ≤ \
    (1/2) • (A + B), and Theorem 4.8 (I'') (A : C) # (B : D) ≤ (A # B) : (C # D). \
    [KuboAndo1980] §3 Eq. (3.8) (p. 210) together with §4 (p. 213) defines the self-adjoint \
    weighted geometric means with representing functions x^t for 0 < t < 1 (distinct from the \
    Bhagwat–Subramanian 'power means' mentioned on p. 205, which are not connections, and while \
    noting ! ≤ # ≤ ∇ in §2 from Pusz–Woronowicz and Ando); the finite-matrix formulas for \
    geomMeanWeighted extend cleanly to all t : ℝ. Monotonicity and concavity are proved here only \
    for t = 1/2 (geomMean), so geomMeanWeighted t is not shown to be a connection for general \
    t ∈ (0, 1). The Riccati equation/uniqueness (geomMean_mul_inv_mul_eq, \
    eq_geomMean_of_posSemidef_mul_inv_mul_eq), 2 × 2 block Schur maximality \
    (isGreatest_fromBlocks_geomMean), and weighted HM–GM–AM (operator_weighted_hm_gm_am_ineq for \
    t ∈ [0, 1], proved directly via scalar Young's inequality rather than Theorem 4.5) are \
    supporting algebraic/Schur corollaries not numbered as theorems in [KuboAndo1980]. Does not \
    formalize general operator connections, operator-monotone integral representations (Theorems \
    3.2 and 3.4), decreasing strong-operator continuity axiom (III) (p. 206), uniqueness of # as \
    the sole self-dual connection, or extremality over all symmetric means. Uses finite-matrix \
    hypotheses A.PosDef (and (Cᴴ * A * C).PosDef for exact rectangular transformers) rather than \
    bounded Hilbert-space operators; the ε • 1 lemmas prove finite-ε (ε > 0) upper bounds \
    rather than the ε ↓ 0 limit defining the semidefinite extension."
