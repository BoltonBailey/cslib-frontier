/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.OperatorJensen

/-!
# Collected results: Hansen's inequality and Hansen–Pedersen operator Jensen
-/

register_result "hansen-operator-inequality" where
  title := "Hansen's contraction inequality and Schur-complement resolvent kernel"
  topic := "matrix analysis"
  sources := [
    { paper := Hansen1980,
      theorem := "Theorem (operator monotonicity implies contraction inequality \
        a* f(x) a ≤ f(a* x a))",
      locator := "Math. Ann. 246 (1980), pp. 249–250 (GDZ PPN235181684_0246, PDF pp. 2–3)" },
    { paper := HansenPedersen1982,
      theorem := "Section 2, proof of Theorem 2.5 ((vi) ⇒ (ii): assumes f ≤ 0 throughout and \
        uses f(0) ≤ 0, equivalently (-f)(0) ≥ 0, where Hansen1980 tacitly assumes f(0) = 0)",
      locator := "Math. Ann. 258 (1982), pp. 232–233 (GDZ PPN235181684_0258, PDF pp. 5–6)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.hansen_of_operatorMonotone
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.hansen_of_operatorMonotone_smul,
    Cslib.ForMathlib.Matrix.hansen_div_add,
    Cslib.ForMathlib.Matrix.add_smul_one_inv_le_add_smul_one_inv,
    Cslib.ForMathlib.Matrix.cfc_div_add_le,
    Cslib.ForMathlib.Matrix.cfc_rpow_eq_setIntegral,
    Cslib.ForMathlib.Matrix.cfc_log_eq_setIntegral,
    Cslib.ForMathlib.Matrix.hansen_rpow,
    Cslib.ForMathlib.Matrix.hansen_sqrt,
    Cslib.ForMathlib.Matrix.hansen_log
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source checks (0 human reviews; historical Löwner/Heinz \
    sources outside pass, corollaries accounted in scope): claude-results-1219 at \
    4efbf97e81e700ae89503e6f8b8010bbf2d20b55 (split from #18150, \
    https://github.com/cslib-community/cslib-frontier/pull/18150#issuecomment-7862577183); \
    scan_operator_jensen at ecb7c1955ca7ce5a9ffd1a98e1f4ad18bde45e0c \
    (https://github.com/cslib-community/cslib-frontier/pull/18429#issuecomment-7867419662) \
    reading GDZ PPN235181684_0246/LOG_0049.pdf (pp. 249–250, SHA-256 \
    f82a101d1805603c4d79be8ebffb613e60ed3162e22568af15d8ac7e752a42f7) and \
    PPN235181684_0258/LOG_0043.pdf (pp. 229–233, 239, SHA-256 \
    f836e6038d451718e791db7a996a54522daae68c1bd20c1ca4e5fc3a7f52709b); return verification at \
    8440f1fc7751bd686070616ec1f0355b0c7f9baf \
    (https://github.com/cslib-community/cslib-frontier/pull/18429#issuecomment-7870269344)."
  scope := "Finite-dimensional matrices over any [RCLike 𝕜] scalar field (ℝ and ℂ uniformly). \
    Hansen1980 states the Theorem for bounded Hilbert-space operators x ≥ 0, ‖a‖ ≤ 1, and \
    operator monotone f on [0, ∞) without a condition at 0, but its dilation step tacitly uses \
    f(0) = 0; Theorem 2.5 of HansenPedersen1982 assumes f ≤ 0 on [0, ∞) and uses f(0) ≤ 0 in \
    (vi) ⇒ (ii) (equivalently (-f)(0) ≥ 0, which is necessary: take a = 0 and f = -1). Here \
    hansen_of_operatorMonotone assumes f(0) ≥ 0 and continuity on [0, ∞), \
    hansen_of_operatorMonotone_smul gives the continuity-free bound with f(c • (a* x a)) for \
    c > 1, and hansen_div_add proves the resolvent-kernel case t / (t + s) directly by a 2 × 2 \
    block Schur complement without taking square roots. The corollaries cfc_rpow_eq_setIntegral, \
    cfc_log_eq_setIntegral (using Matrix.Norms.L2Operator and scoped instMatrixNormedAlgebraReal), \
    hansen_rpow (p ∈ [0, 1], using 0 ^ 0 = 1 via Real.rpow_zero at p = 0), hansen_sqrt, and \
    hansen_log (requiring T.PosDef and isometric Vᴴ * V = 1 because, although Lean has \
    Real.log 0 = 0, Real.log is discontinuous at zero and negative on (0, 1), as illustrated \
    by the strict-contraction counterexample in OperatorJensen.lean) are concrete instances \
    derived via resolvent integrals."

register_result "hansen-pedersen-operator-jensen" where
  title := "Hansen–Pedersen operator Jensen characterizations and rectangular lifts"
  topic := "matrix analysis"
  sources := [
    { paper := HansenPedersen1982,
      theorem := "Section 2, Theorem 2.1 (with reflection 2P - 1 adapting the paired unitary \
        conjugations in (i) ⇒ (ii) on printed p. 230; (iv) ⇒ (i) on p. 231 uses a block \
        rotation and the projection inequality) and Theorem 2.5",
      locator := "Math. Ann. 258 (1982), pp. 230–233 (GDZ PPN235181684_0258, PDF pp. 3–6)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.hansenPedersen_concave_tfae,
    Cslib.ForMathlib.Matrix.hansenPedersen_convex_tfae,
    Cslib.ForMathlib.Matrix.hansenPedersen_monotone_iff
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.hansenPedersen_isometry_tfae,
    Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcave,
    Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcaveOn_eq_one,
    Cslib.ForMathlib.Matrix.operatorJensen_rpow,
    Cslib.ForMathlib.Matrix.operatorJensen_sqrt,
    Cslib.ForMathlib.Matrix.operatorJensen_log,
    Cslib.ForMathlib.Matrix.concaveOn_cfc_rpow,
    Cslib.ForMathlib.Matrix.concaveOn_sqrt,
    Cslib.ForMathlib.Matrix.concaveOn_cfc_log,
    Cslib.ForMathlib.Matrix.loewnerHeinz_rpow,
    Cslib.ForMathlib.Matrix.loewnerHeinz_sqrt,
    Cslib.ForMathlib.Matrix.loewnerHeinz_log
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source checks (0 human reviews; historical Löwner/Heinz \
    sources outside pass, corollaries accounted in scope): claude-results-1219 at \
    4efbf97e81e700ae89503e6f8b8010bbf2d20b55 (split from #18150, \
    https://github.com/cslib-community/cslib-frontier/pull/18150#issuecomment-7862577183); \
    scan_operator_jensen at ecb7c1955ca7ce5a9ffd1a98e1f4ad18bde45e0c \
    (https://github.com/cslib-community/cslib-frontier/pull/18429#issuecomment-7867419662) \
    reading GDZ PPN235181684_0258/LOG_0043.pdf (pp. 229–233, 239, SHA-256 \
    f836e6038d451718e791db7a996a54522daae68c1bd20c1ca4e5fc3a7f52709b; also \
    PPN235181684_0246/LOG_0049.pdf pp. 249–250, SHA-256 \
    f82a101d1805603c4d79be8ebffb613e60ed3162e22568af15d8ac7e752a42f7); return verification at \
    8440f1fc7751bd686070616ec1f0355b0c7f9baf \
    (https://github.com/cslib-community/cslib-frontier/pull/18429#issuecomment-7870269344)."
  scope := "Finite-dimensional matrices over any [RCLike 𝕜] scalar field. Theorems 2.1 and 2.5 of \
    HansenPedersen1982 assume continuous functions on an interval [0, α) or [0, ∞), bounded \
    Hilbert-space operators, and a two-term condition (iii). In finite matrix dimensions cfc f T \
    needs no continuity on f, so hansenPedersen_concave_tfae and hansenPedersen_convex_tfae \
    hold for arbitrary f : ℝ → ℝ on any I ⊆ ℝ with 0 ∈ I and finite contraction sums, placing \
    0 ≤ f 0 (resp. f 0 ≤ 0) inside clause 1 matching Theorem 2.1(i). The isometric-weight \
    equivalence hansenPedersen_isometry_tfae (any I ⊆ ℝ, no condition at 0) is not stated in \
    HansenPedersen1982; its reflection unitary 2P - 1 adapts the paired unitary conjugations in \
    (i) ⇒ (ii) (printed p. 230), while the proof of (iv) ⇒ (i) on p. 231 uses a block rotation \
    and the projection inequality. hansenPedersen_monotone_iff states only the two-way \
    equivalence between operator \
    monotonicity and operator concavity ((i) ↔ (vi) of Theorem 2.5 applied to -f, not the other \
    clauses of Theorem 2.5) and retains continuity and nonnegativity on [0, ∞). The rectangular \
    and arbitrary finite-index lifts (operatorJensen_of_operatorConcave and \
    operatorJensen_of_operatorConcaveOn_eq_one) go through block-diagonal stacking of the \
    weights. The concrete instances for t ^ p (p ∈ [0, 1], with 0 ^ 0 = 1 via Real.rpow_zero at \
    p = 0), CFC.sqrt, and Real.log (requiring PosDef and isometric ∑ (A i)ᴴ * A i = 1) are \
    derived from explicit Bochner resolvent integrals (cfc_rpow_eq_setIntegral and \
    cfc_log_eq_setIntegral) rather than Theorem 4.4 in Section 4 (not formalized here); \
    Mathlib's Rpow/Order.lean and ExpLog/Order.lean already establish the corresponding order \
    results for complex [CStarAlgebra A], whereas this entry covers arbitrary [RCLike 𝕜] \
    (including ℝ) without locking order inequalities to a matrix norm."
