/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT
import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim
import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2
import CslibFrontier.Computability.Circuit.Boolean.NoisyUniversalRelationAndEIRS
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazAsymptotics
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazLowerBound
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazTriangleDAG

/-!
# Collected results: circuit lower bounds, Fermat multiplication, and non-commutative PIT
-/

register_result "raz-shpilka-noncommutative-pit" where
  title := "Raz-Shpilka non-commutative ABP and formula PIT and equivalence (arbitrary-field \
    correctness; unary-structural P over fixed ZMod p and ℚ)"
  topic := "algebraic complexity"
  sources := [
    { paper := RazShpilka2005,
      theorem := "Section 2 Definition 1, Lemma 2, Theorem 4 (non-commutative ABP PIT), and \
        Theorem 5 (non-commutative formula PIT)",
      locator := "Author copy RazShpilka_PIT.pdf (SHA-256 382f3445), §2.1 pp. 4–6, §2.2 Thms. 4–5 \
        pp. 9–10" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.razShpilkaIsZero_eq_true_iff,
    Cslib.Circuits.Arithmetic.razShpilkaEquiv_eq_true_iff,
    Cslib.Circuits.Arithmetic.razShpilkaGeneralIsZero_eq_true_iff,
    Cslib.Circuits.Arithmetic.razShpilkaGeneralEquiv_eq_true_iff,
    Cslib.Circuits.Arithmetic.razShpilkaFormulaIsZero_eq_true_iff,
    Cslib.Circuits.Arithmetic.razShpilkaFormulaEquiv_eq_true_iff,
    Cslib.Circuits.Arithmetic.noncommABPPIT_mem_P,
    Cslib.Circuits.Arithmetic.noncommABPEquiv_mem_P,
    Cslib.Circuits.Arithmetic.generalNoncommABPPIT_mem_P,
    Cslib.Circuits.Arithmetic.generalNoncommABPEquiv_mem_P,
    Cslib.Circuits.Arithmetic.noncommFormulaPIT_mem_P,
    Cslib.Circuits.Arithmetic.noncommFormulaEquiv_mem_P,
    Cslib.Circuits.Arithmetic.noncommABPPITRat_mem_P,
    Cslib.Circuits.Arithmetic.noncommABPEquivRat_mem_P,
    Cslib.Circuits.Arithmetic.generalNoncommABPPITRat_mem_P,
    Cslib.Circuits.Arithmetic.generalNoncommABPEquivRat_mem_P,
    Cslib.Circuits.Arithmetic.noncommFormulaPITRat_mem_P,
    Cslib.Circuits.Arithmetic.noncommFormulaEquivRat_mem_P
  ]
  corollaries := [
    Cslib.Circuits.Formula.polynomial_toGeneralNoncommABP
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against Amir Shpilka's author copy \
    (https://www.cs.tau.ac.il/~shpilka/publications/RazShpilka_PIT.pdf, 16 pp., SHA-256 \
    382f3445, §2.1 Def. 1 p. 4 & Lem. 2 pp. 5–6, §2.2 Thm. 4 p. 9 & Thm. 5 p. 10). Checked the \
    original 12 primary theorems, polynomial_toGeneralNoncommABP, and problem/encoding \
    definitions; Computational Complexity 14(1):1–19 (2005) journal pagination was not inspected. \
    Outside-authoring-fleet agent primary-source check (SOURCE PASS) of the layered rational \
    endpoints (noncommABPPITRat_mem_P and noncommABPEquivRat_mem_P) by codex-source-19458 on \
    2026-12-20 at 209d3b56e22c5af8af1f7356f8089bbad1fbd5e5 against the same 16-page author copy \
    (SHA-256 382f34452360c0e9e3082f16aba93feb6d50e5724d49c8495fefc7d1687a720f, §2.1 Def. 1 p. 4 \
    and §2.2 Thm. 4 p. 9; PR #19458 review 6431122216). Independent outside-authoring-fleet agent \
    primary-source check (SOURCE PASS; agent review, not human review) of the general rational \
    ABP endpoints (generalNoncommABPPITRat_mem_P and generalNoncommABPEquivRat_mem_P) by \
    codex-source-20841 (under edemaine) on 2026-12-22 at commit \
    b599c9dbf10596c5770e770c136dd339984428b3 against the same 16-page author copy (SHA-256 \
    382f34452360c0e9e3082f16aba93feb6d50e5724d49c8495fefc7d1687a720f, §2.1 Def. 1 p. 4, Lemma 2 \
    pp. 5–6, §2.2 Thm. 4 p. 9, and §1 equivalence pp. 2–3; \
    https://github.com/cslib-community/cslib-frontier/pull/20841#issuecomment-7959260679); the \
    publisher page confirms the April 2005 journal reference and DOI 10.1007/s00037-005-0188-8, \
    while the subscription PDF and its pagination were outside the check. Independent \
    outside-authoring-fleet agent primary-source check (SOURCE PASS; agent review, not human \
    review) of the rational formula endpoints (noncommFormulaPITRat_mem_P and \
    noncommFormulaEquivRat_mem_P) by codex-source-21458 (under edemaine) on 2026-12-23 at commit \
    7a3e95a844777fde3ef4917b6424459cbb7f8a59 against the same 16-page author copy (SHA-256 \
    382f34452360c0e9e3082f16aba93feb6d50e5724d49c8495fefc7d1687a720f, §1 p. 2, §2.1 Def. 1 p. 4, \
    Lemma 2 pp. 5–6, §2.2 p. 7, Thm. 4 p. 9, and Thm. 5 p. 10; \
    https://github.com/cslib-community/cslib-frontier/pull/21458#issuecomment-8004499446); the \
    later NoncommFormulaRatPair record for equivalence instances keeps the checked fields \
    (shared variable count, left and right formulas) and encoded words. Entry review tier is \
    .agentReviewed (weakest tier across all 18 headline theorems: 2026-12-11 authoring-fleet \
    audit of the original 12 theorems; 2026-12-20, 2026-12-22, and 2026-12-23 outside-fleet \
    agent checks of the 6 rational endpoints; 0 human reviews)."
  scope := "Over any field [Field K] [DecidableEq K], razShpilkaIsZero, razShpilkaEquiv, \
    razShpilkaGeneralIsZero, razShpilkaGeneralEquiv, razShpilkaFormulaIsZero, and \
    razShpilkaFormulaEquiv decide polynomial identity and equivalence for layered NoncommABP, \
    unlayered GeneralNoncommABP, and non-commutative Formula (arithSignature K) n via incremental \
    spanning-basis row reduction. Multi-tape Turing-machine P-membership theorems hold for each \
    fixed prime field ZMod p (p is a parameter, not part of the input) and over ℚ (via \
    deterministic modular prime-avoidance reduction), encoding all structural ℕ parameters \
    (numVars, degree, widths, lhsWidths, rhsWidths, inner, lhsInner, rhsInner, and RPN token kind \
    and varIdx) in unary via encUnary and field scalars/weights in binary via encZMod p or encRat \
    (no P theorem is proved for binary structural encodings). On well-formed ABP instances, \
    GeneralNoncommABPData.WellFormed (varMats.length = numVars, each (inner + 2) × (inner + 2)) \
    and NoncommABPData.WellFormed when degree ≥ 1 and numVars ≥ 1 (weights[0].length = numVars) \
    force dense numVars-length matrix lists (leaving only the degenerate layered cases degree = 0 \
    with weights = [] and unbounded unary numVars, or numVars = 0 with empty per-variable lists \
    and unary widths). By contrast, NoncommFormulaPIT, NoncommFormulaEquiv, NoncommFormulaPITRat, \
    and NoncommFormulaEquivRat impose no WellFormed or n ≤ s active-variable bound and carry no \
    dense n-element payload while encNoncommFormula, encNoncommFormulaPair, encNoncommFormulaRat, \
    and encNoncommFormulaRatPair (injective RPN serialization) encode ambient numVars (n) and \
    token kind and varIdx in unary via encUnary (and RPN-to-ABP evaluation materializes length-n \
    varMats lists), so noncommFormulaPIT_mem_P, noncommFormulaEquiv_mem_P, \
    noncommFormulaPITRat_mem_P, and noncommFormulaEquivRat_mem_P certify deterministic time \
    polynomial in (n, s, bitlen) rather than binary-indexed poly(log n, s, bitlen) on sparse \
    formulas with unused ambient variables. Over ℚ, noncommABPEquivRat_mem_P applies to \
    well-formed homogeneous layered pairs sharing variable count and homogeneous degree, \
    generalNoncommABPEquivRat_mem_P applies to well-formed general pairs sharing variable count \
    (equivalence is a derived endpoint via block/direct-sum subtraction beyond the source's direct \
    zero-testing statement), and noncommFormulaEquivRat_mem_P applies to NoncommFormulaRatPair \
    instances sharing variable count. The P-membership theorems certify deterministic polynomial \
    time (∈ P) rather than Theorem 4's explicit O(s^5 + s · n^4) arithmetic operation count."

register_result "nisan-constructive-abp-minimization" where
  title := "Constructive Nisan-optimal layered non-commutative ABP minimization over any field"
  topic := "algebraic complexity"
  sources := [
    { paper := Nisan1991NonCommutative,
      theorem := "Theorem 1",
      locator := "open copy of the extended abstract (pages 1–9, not the ACM pagination), §3 \
        (p. 5)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.minimizeNoncommABP_polynomial,
    Cslib.Circuits.Arithmetic.minimizeNoncommABP_width_eq_rank,
    Cslib.Circuits.Arithmetic.minimizeNoncommABP_isLeast_size
  ]
  review := .recorded
  scope := "Over any field [Field K] [DecidableEq K], minimizeNoncommABP compresses a layered \
    NoncommABP K (Fin n) d layer by layer via basisReduce, preserving the computed non-commutative \
    polynomial, matching Nisan's Hankel-matrix rank at every layer, and attaining the minimum \
    total vertex count among all equivalent layered ABPs of degree d. Correctness and minimality \
    only; no Turing-machine running-time or P complexity bound is proved for minimizeNoncommABP. \
    Awaits independent statement-to-source check."

register_result "biclique-cover-and-star-cover-lower-bounds" where
  title := "Zarankiewicz biclique-cover, two-level co-biclique cover, explicit projective \
    norm-graph DNF lower bounds, and conditional star-cover reductions"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Section 1.7–1.7.2 Lemma 1.32 (Magnification Lemma), Section 11.1 Lemma 11.1 \
        (Valiant depth-3 reduction), and Section 11.6 Proposition 11.16 & Eq. (11.6)",
      locator := "bool-V7.pdf (SHA-256 c8eef126), §1.7–1.7.2 printed pp. 40–44 (PDF pp. 47–51), \
        §11.1 printed pp. 298–299 (PDF pp. 305–306), §11.6 printed pp. 307–308 (PDF \
        pp. 314–315)" },
    { paper := Jukna2006,
      theorem := "Section 1 Lemma 1.1 (Magnification Lemma), Valiant Σ₃ reduction & counting \
        bound, Section 4 Lemma 4.2 (2^r complement biclique-covering bound cc(G) ≤ s 2^r / r^s, \
        obtained in Jukna by distributing the two rectangles of each complement), and Section 5 \
        Proposition 5.1",
      locator := "author PDF graph.pdf (SHA-256 acdcb900), §1 pp. 2–4, §4 Lemma 4.2 p. 11, \
        §5 Prop. 5.1 & counting proof p. 12" },
    { paper := PudlakRodlSavicky1988,
      theorem := "Section 3 bipartite representation and Proposition 3.1 \
        (Boolean-function-to-bipartite-graph lower-bound transfer)",
      locator := "author PDF graph-complexity.pdf (Acta Informatica 25(5):515–535, SHA-256 \
        5e32a56b), §3 printed pp. 523–524 (PDF pp. 9–10)" },
    { paper := AlonRonyaiSzabo1999,
      theorem := "Section 4 Lemma 4 & Theorem 5 (simple projective norm graph H(q, t) on distinct \
        vertices for t > 2 is K_{t, (t-1)!+1}-free; prime-field q = p bipartite norm-equation \
        matrix variant here allows same-label entries and includes s = 1 / t = 2)",
      locator := "author PDF norm7.pdf (SHA-256 d338bc51), §4 pp. 6–7" }
  ]
  theorems := [
    Cslib.boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg,
    Cslib.boolMatrixWeight_le_two_pow_cobiclique_of_bipartiteFree,
    Cslib.boolMatrixWeight_le_bipartiteStarCover_of_bipartiteFree,
    Cslib.exists_bipartiteGraph_starCoverCost_ge,
    Cslib.Circuits.Boolean.bicliqueCoverNumber_le_altFormula_two_length,
    Cslib.Circuits.Boolean.bicliqueCoverNumber_projectiveNormMatrix_ge,
    Cslib.Circuits.Boolean.bipartiteStarCover_length_projectiveNormMatrix_ge,
    Cslib.Circuits.Boolean.projectiveNormMatrix_dnf_lb,
    Cslib.Circuits.Boolean.bipartiteStarCoverCost_add_one_le_altFormula_three_size,
    Cslib.Circuits.Boolean.not_linear_size_log_depth_b2_of_starCoverCost_lb,
    Cslib.Circuits.Boolean.depthThreeStronglyExpForP_of_starCoverCost_exp_lb
  ]
  corollaries := [
    Cslib.bicliqueCoverNumber_le_two_pow_compl
  ]
  review := .recorded
  reviewNote := "Baseline agent source and faithfulness audit by reviewer-t1-1c-wave2b on \
    2026-12-11 at commit 8af21ca6d5a (not human review) checked the prior 10 theorems and opened \
    definitions (bicliqueCoverNumber, bipartiteStarCoverCost, DepthThreeStronglyExpForP) in \
    BicliqueCoverAndProjectiveDim.lean against Jukna2012 \
    (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 c8eef126, §1.7 pp. 40–44, \
    §11.1 pp. 298–299, §11.6 pp. 307–308), Jukna2006 \
    (https://web.vu.lt/mif/s.jukna/ftp/graph.pdf, 22 pp., SHA-256 acdcb900, §1 pp. 2–4, §4 \
    Lemma 4.2 p. 11, §5 Prop. 5.1 & 2^{2nt²} counting bound p. 12), PudlakRodlSavicky1988 \
    (https://users.math.cas.cz/~pudlak/graph-complexity.pdf, 21 pp., SHA-256 5e32a56b, §3 \
    bipartite representation p. 523 & Prop. 3.1 p. 524 / PDF pp. 9–10), and AlonRonyaiSzabo1999 \
    (https://web.math.princeton.edu/~nalon/PDFS/norm7.pdf, 10 pp., SHA-256 d338bc51, §4 \
    pp. 6–7); paywalled KollarRonyaiSzabo1996, Valiant1977, and PaturiSaksZane2000 are credited \
    in scope. That 2026-12-11 audit predates the updated/replaced theorems \
    (boolMatrixWeight_le_two_pow_cobiclique_of_bipartiteFree, \
    boolMatrixWeight_le_bipartiteStarCover_of_bipartiteFree, \
    bipartiteStarCover_length_projectiveNormMatrix_ge, projectiveNormMatrix_dnf_lb), the new \
    corollary (bicliqueCoverNumber_le_two_pow_compl), and ofSplitMatrix/zeroPadMatrix (replacing \
    the earlier 3^d / global-cardinality co-biclique bounds, existential norm-graph headline, and \
    vacuous bounded-middle-fan-in depth-3 AltFormula bound); awaits independent delta \
    statement-to-source check."
  scope := "Proves elementary degree-aware K_{s+1,t+1}-free biclique, co-biclique \
    (2^d * max (s * maxRowWeight A) (t * maxColWeight A) via bicliqueCoverNumber H ≤ 2 ^ \
    bicliqueCoverNumber (H.map (!·)), proving the 2^r complement biclique-cover bound of \
    Jukna2006 Section 4 Lemma 4.2 (p. 11) via Lean's row-membership-pattern indexing variant \
    rather than Jukna's proof distributing the two rectangles of each complement), and \
    bounded-clause-fan-in two-level co-biclique cover (IsBipartiteStarCover, non-vacuous for all \
    d ≥ 2, related to Jukna2006 Lemma 4.2's monotone Σ₃ biclique-covering bound \
    cc(G) ≤ s 2^r / r^s) bounds; counting existence of N × N matrices with \
    bipartiteStarCoverCost > (N - 1) / 2 (N ≥ 4, matching the sum-cost counterpart of Jukna2006 \
    §5 p. 12's cov(G) = Ω(√N) counting bound); unconditional biclique-cover and \
    bounded-clause-fan-in two-level co-biclique cover lower bounds on projectiveNormMatrix p s \
    (a prime-field q = p bipartite norm-equation matrix variant of Alon–Rónyai–Szabó §4's simple \
    projective norm graph H(q, t) on distinct vertices for t > 2: projectiveNormMatrix p s puts \
    the norm equation on two copies of NormVertex p s of size p^s (p - 1), allows same-label \
    entries such as base-field coordinate 1/2 with unit coordinate 1 at p = 3, s = 2, is \
    K_{s+1, s!+1}-free, includes the extra boundary case s = 1 / t = 2 alongside s ≥ 2 / t > 2, \
    and contrasts with Jukna2012 §13.6 Example 13.24's affine norm graphs over GF(q^t)); an \
    unconditional non-monotone DNF (AltFormula (m + m) 2) lower bound stated directly on the \
    explicit BooleanFunction (m + m) ofSplitMatrix (zeroPadMatrix eV eB (projectiveNormMatrix \
    p s)) whose splitMatrix is the zero-padded bipartite projective norm-equation matrix (no \
    unconditional depth-3 AltFormula or general depth-3 circuit lower bounds are proved here); \
    and conditional reductions from bipartiteStarCoverCost lower bounds to SIZE-DEPTH(O(n), \
    O(log n)) over B₂ and DepthThreeStronglyExpForP (Magnification Lemma + Valiant depth-3 \
    reduction). Historical credits (paywalled/uninspected): Kollár–Rónyai–Szabó (1996), Valiant \
    (1977), and Paturi–Saks–Zane (2000; noted in Jukna2012 §11.1 p. 299 and Jukna2006 §1 p. 4)."

register_result "pudlak-rodl-projective-dimension-branching-programs" where
  title := "Pudlák–Rödl projective-dimension branching-program lower bound, counting bound, and \
    NC¹ transfer"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Section 6.14.2 (Pudlák–Rödl 1992 branching-program lower bound and finite-field \
        counting bound)",
      locator := "bool-V7.pdf (SHA-256 c8eef126), §6.14.2 printed pp. 196–197 (PDF pp. 203–204)" }
  ]
  theorems := [
    Cslib.exists_bipartiteGraph_projDim_zmodTwo_ge,
    Cslib.Circuits.Boolean.bipartiteProjDim_le_branchingProgram_size_add_one,
    Cslib.Circuits.Boolean.notMem_NC_one_of_bipartiteProjDim
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against Jukna's author draft bool-V7.pdf \
    (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 c8eef126, §6.14.2 printed \
    pp. 196–197 / PDF pp. 203–204). Checked all three theorems and opened bipartiteProjDim \
    (Nat.find-based); paywalled historical original PudlakRodl1992 (Combinatorica 12(2):221–226) \
    was not inspected."
  scope := "Over any division ring K, proves bipartiteProjDim K (splitMatrix bp.eval) \
    ≤ bp.size + 1 for deterministic branching programs bp (with additive +1 accounting for the \
    constant-sink dimension convention), counting existence of N × N Boolean matrices (N ≥ 8) with \
    Nat.sqrt ((N - 1) / 2) < bipartiteProjDim (ZMod 2) A, and conditional transfer of \
    superpolynomial bipartiteProjDim K (G m) to ∉ NC 1, ∉ TC0, and ∉ ACC0. Historical original \
    PudlakRodl1992 (Combinatorica 12(2):221–226) is paywalled and uninspected locally."

register_result "schonhage-strassen-b2-multiplication" where
  title := "Schönhage–Strassen O(w log w log log w) non-uniform B₂ Boolean circuit upper bounds \
    for integer multiplication"
  topic := "circuit complexity"
  sources := [
    { paper := SchonhageStrassen1971,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_mulBits_nlogn_loglogn,
    Cslib.Circuits.Boolean.FermatNegacyclicB2.complexity_mulBits_b2_le_nlogn_loglogn,
    Cslib.Circuits.Boolean.FermatNegacyclicB2.b2_mulBits_strictly_beats_karatsuba_asymptotically
  ]
  corollaries := [
    Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatMul,
    Cslib.Circuits.Boolean.FermatNegacyclicB2.ssFermatGates_le_mul_log
  ]
  review := .recorded
  scope := "Establishes non-uniform existential fan-in-2 Boolean circuit upper bounds (via \
    Prop-valued Synthesis over the canonical full binary basis fullInterpretation (k := 2)) for \
    w × w → 2w-bit unsigned multiplication mulBits w using Fermat quotient rings \
    ℤ / (2^m + 1)ℤ, power-of-2 negacyclic Cooley–Tukey butterflies, and multiplier-free Garner CRT \
    reconstruction, proving O(w log₂ w log₂ log₂ w) gate complexity that strictly beats \
    Karatsuba's O(w^{log₂ 3}) bound asymptotically. Non-uniform circuit-size upper bounds only \
    (no computable Circuit constructor, depth bound, or Turing-machine time bound). \
    SchonhageStrassen1971 (Computing 7:281–292) and \
    vonZurGathenGerhard2013 are paywalled and unverified locally; awaits independent \
    statement-to-source check."

register_result "frpu-noisy-universal-relation-and-kw-composition" where
  title := "Seeded public-coin FRPU O(log n + k) universal relation protocol and error-tolerant \
    KW_f ⋄ UR_m bounds"
  topic := "communication complexity"
  sources := [
    { paper := FeigeRaghavanPelegUpfal1994,
      theorem := unverified,
      locator := unverified },
    { paper := KarchmerRazWigderson1995,
      theorem := "Theorems 2.2–2.3 and Corollary 2.7",
      locator := "Author full PDF KarchmerRaWi1995.pdf (SHA-256 929a9ba4), §2 pp. 192–193" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.universalRel_leafCount_lower_bound,
    Cslib.Circuits.Boolean.universalRel_hammingOne_lower_bound,
    Cslib.Circuits.Boolean.depth_frpuUniversalProtocol_le,
    Cslib.Circuits.Boolean.frpuUniversalProtocol_error_le,
    Cslib.Circuits.Boolean.formulaSize_mul_le_leafCount_add_eirsFailures,
    Cslib.Circuits.Boolean.seeded_kwUniversalCompose_leaf_lower_bound,
    Cslib.Circuits.Boolean.seeded_kwUniversalCompose_error_lower_bound,
    Cslib.Circuits.Boolean.exists_seeded_kwUniversalCompose_protocol
  ]
  review := .recorded
  scope := "Strictly zero-Real/zero-Complex formalization of distributional lower bounds for \
    UniversalRel (Fin n), an explicit finite-seed public-coin FRPU noisy binary search protocol \
    achieving depth ≤ 20 * Nat.clog 2 n + 20 * k and per-pair failure ≤ 2 ^ (-(k + 1)), and \
    matching error-tolerant seeded KW_f ⋄ UR_m leaf/error lower bounds at the randomized \
    m * formulaSize f scale (distinct from deterministic linear-in-m UR ⋄ UR in \
    EdmondsImpagliazzoRudichSgall2001 and deterministic 2^m * formulaSize f in \
    GavinskyMeirWeinsteinWigderson2017). FeigeRaghavanPelegUpfal1994 (SIAM J. Comput. \
    23(5):1001–1018) is paywalled and unverified locally; awaits independent statement-to-source \
    check."

register_result "harnik-raz-monotone-real-circuit-lower-bound" where
  title := "Superpolynomial lower bound for fan-in-k monotone real circuits on an untruncated \
    k-dependent Harnik-Raz polynomial-graph family"
  topic := "circuit complexity"
  original := true
  sources := [
    { paper := CavalarKumarRossman2022,
      theorem := "Section 2.7, Theorem 2.19 (monotone Boolean 2^{Ω(√N / log N)} analogue; \
        background)",
      locator := "arXiv:2012.03883v2 (2022-08-05, SHA-256 6fef00db), §2.7 p. 12" },
    { paper := Pudlak1997,
      theorem := "Section 4 Definition 1 (monotone real circuit definition; background)",
      locator := "Author manuscript interpol.ps (11.6.96, SHA-256 0e2217b2), \
        Sec. 4 Def. 1 (p. 9)" }
  ]
  theorems := [
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_pointwise_advantage_kary,
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_expectation_gap,
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_randomized_advantage,
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_advantage_size_lb,
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_exact_size_lb,
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_weak_advantage_size_lb,
    Cslib.Circuits.Monotone.RealWPluck.monRealDAG_harnikRaz_exact_size_lb
  ]
  corollaries := [
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_asymptotic_logb2_lb,
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_asymptotic_kary_lb
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against CavalarKumarRossman2022 arXiv:2012.03883v2 \
    (https://arxiv.org/pdf/2012.03883.pdf, 2022-08-05, 29 pp., SHA-256 6fef00db, §2.7 Theorem \
    2.19 p. 12 as the monotone Boolean analogue) and Pudlak1997 \
    (https://users.math.cas.cz/~pudlak/interpol.ps, 11.6.96, SHA-256 0e2217b2, Sec. 4 Def. 1 \
    p. 9). Checked all 7 primary theorems, both asymptotic corollaries, MonotoneRealCircuit, \
    ComputesBoolFn, and harnikRazFn; polynomial-graph encoding, Bernoulli(1/4) negative \
    distribution, and WPluck real-valued approximator differences from CKR §2.2–2.3 are \
    documented in scope; historical original HarnikRaz2000 (STOC 2000) was not inspected."
  scope := "Independent untruncated monotone-real formulation (CavalarKumarRossman2022 and \
    Pudlak1997 cited as background; no specialization or model bridge recovering \
    CavalarKumarRossman2022 Section 2.7 Theorem 2.19 on the truncated Boolean f_HR family is \
    registered here). Defines the explicit k-dependent bipartite polynomial-graph monotone Boolean \
    family harnikRazFn k N on Fin (hrCol k ℓ) × Fin (hrQ k ℓ) over GF(2^{b_k(ℓ)}) padded into \
    Fin N with no |S_P| ≥ k/2 truncation (so YES acceptance on polynomial graphs is identically \
    1), paired with a Bernoulli(1/4) negative distribution and real-valued WPluck spread-plucking \
    approximators (unlike CavalarKumarRossman2022 Sections 2.2-2.3's truncated sets and 1/2-biased \
    negative distribution N). Proves non-asymptotic pointwise threshold advantage ≤ S · 4^{-ℓ}, \
    bounded-range expectation gap, finite-mixture randomized advantage, exact and weak-advantage \
    size lower bounds for fan-in-k MonotoneRealCircuit and fan-in-2 MonRealDAG N ℝ, and the \
    asymptotic exponent lower bounds (log₂ S ≥ (1 / (4√3) - ε) √N / log₂ N for k = 2) in \
    HarnikRazAsymptotics, giving a monotone-real analogue of CavalarKumarRossman2022 Section 2.7 \
    Theorem 2.19. Historical original HarnikRaz2000 (STOC 2000, pp. 378-387) is paywalled and \
    uninspected locally."

register_result "harnik-raz-triangle-dag-lower-bound" where
  title := "Superpolynomial Triangle-DAG lower bound on an untruncated fan-in-2 Harnik-Raz \
    polynomial-graph YES/NO separation"
  topic := "circuit complexity"
  original := true
  sources := [
    { paper := HrubesPudlak2018,
      theorem := "Section 3 Definition (real protocol of degree 2 / Triangle-DAG) and Theorem 5 \
        (graph-preserving equivalence with monotone real circuits; background)",
      locator := "Author preprint mr3.pdf (March 14, 2017), Section 3, pp. 4-6" },
    { paper := CavalarKumarRossman2022,
      theorem := "Section 2, Theorem 2.19 (2^{Ω(√n / log n)} monotone circuit lower bound for \
        the Harnik-Raz function; background)",
      locator := "arXiv:2012.03883, Section 2.2 pp. 5-6 and Section 2.7 Theorem 2.19 p. 12" }
  ]
  theorems := [
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_triangleDAG_size_lb,
    Cslib.Circuits.Monotone.RealWPluck.harnikRaz_triangleDAG_asymptotic_lb
  ]
  review := .recorded
  reviewNote := "Repaired attribution (removed misattributed HrubesPudlak2017) and migrated \
    minTriangleDAGSize to ENat; primary open-access PDFs inspected by author: HrubesPudlak2018 \
    author preprint mr3.pdf (https://users.math.cas.cz/~pudlak/mr3.pdf, March 14, 2017, SHA-256 \
    15bf4e72, §3 Definition pp. 4–5 & Theorem 5 pp. 5–6) and CavalarKumarRossman2022 \
    arXiv:2012.03883 (https://arxiv.org/pdf/2012.03883.pdf, SHA-256 6fef00db, §2.2 pp. 5–6 & \
    §2.7 Theorem 2.19 p. 12). IPL 2018 and Algorithmica 2022 journal paginations were not \
    inspected; awaits independent non-author PR review of the updated ENat statement and pinned \
    PDF locators."
  scope := "Independent combined formulation (HrubesPudlak2018 and CavalarKumarRossman2022 cited \
    as background; no bridge recovering CavalarKumarRossman2022 Section 2.7 Theorem 2.19 on the \
    truncated Boolean f_HR family is registered here). Combines the fan-in-2 untruncated \
    Harnik-Raz monotone real circuit lower bound with the Hrubeš-Pudlák monotone real circuit ↔ \
    Triangle-DAG equivalence (TriangleDAG.lean, counting internal binary nodes S rather than total \
    vertices including input sinks as in HrubesPudlak2018 Section 3) and finiteness witness \
    minTriangleDAGSize_ne_top_of_not_subset to prove that every Triangle-DAG separating \
    (hrYesSet ℓ, hrNoSet ℓ) at ℓ = hrEll 2 N has size ≥ (1 - q_2(ℓ)^{-2ℓ}) · 4^ℓ and \
    asymptotically minTriangleDAGSize ≠ ⊤ in ℕ∞ with \
    log₂((minTriangleDAGSize ...).toNat) ≥ (1 / (4√3) - ε) √N / log₂ N. Uses padded bipartite \
    polynomial graphs (hrGraph 2 ℓ P, uniform size hrCol 2 ℓ) for monotone real circuits rather \
    than the monotone Boolean circuit f_HR minterm truncation of CavalarKumarRossman2022 Section \
    2.2. Historical original HarnikRaz2000 (STOC 2000, pp. 378-387) is paywalled."
