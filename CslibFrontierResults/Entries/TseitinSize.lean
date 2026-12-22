/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinSeparations

/-! # Collected results: exponential PC and PCR size lower bounds for Tseitin formulas
(characteristic different from two) -/

register_result "tseitin-pc-pcr-size-char-ne-two" where
  title := "Exponential polynomial calculus (PC) and PCR size lower bounds for Tseitin formulas \
    on expanders over fields of characteristic ≠ 2"
  topic := "proof complexity"
  sources := [
    { paper := BussGrigorievImpagliazzoPitassi2001,
      theorem := "Theorem 10 and Corollary 21, with Lemmas 1–2 (linear PC degree lower bound on \
        Tseitin expanders; Theorem 10 assumes vertex expansion for the sign-variable formula, \
        Corollary 21 gives the Boolean Tseitin bound in positive characteristic prime to the \
        modulus 2; §1 already derives exponential PC size on constant-degree Tseitin expanders \
        from the degree bound and the size–degree tradeoff; the graph-level form used here is \
        the Ben-Sasson–Wigderson minBalancedCut form e(G) ≤ 2 d)",
      locator := "Author JCSS final manuscript (journalfinal.pdf), §1 p. 4, §2 pp. 5–6, §3 p. 7, \
        §6 p. 15 (Theorem 10), §7 p. 19 (Corollary 21)" },
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Theorem 5.2 and Corollary 5.3 (the size–degree tradeoff for polynomial \
        calculus)",
      locator := "ECCC TR97-042 (preprint numbering), §5, pp. 9–10" },
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 2.3 (the size–degree tradeoff for PC and PCR, credited there to \
        Impagliazzo–Pudlák–Sgall, generalized to commutative rings)",
      locator := "J. ACM 71(6), Article 37, author PDF GeneralizedMethodPCdegree_JACM.pdf \
        (SHA-256 b9b0468a), §2.2, printed p. 37:8 / PDF p. 8" },
    { paper := AlekhnovichBenSassonRazborovWigderson2002,
      theorem := "§2.1 Definition 2.6 (PCR system and twin-variable encoding)",
      locator := "ECCC TR99-040 (preprint), pp. 6–7" }
  ]
  theorems := [
    Cslib.Logic.PL.Tseitin.exp_le_of_pc_refutableInSize,
    Cslib.Logic.PL.Tseitin.exp_le_of_pcr_refutableInSize
  ]
  corollaries := [
    Cslib.Logic.PL.CNF.exists_tseitin_pc_charTwo_vs_ne_two_exp_separation,
    Cslib.Logic.PL.CNF.exists_tseitin_pcr_charTwo_vs_ne_two_exp_separation
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by \
    codex-edemaine-source-20512: SOURCE PASS at 26bd5ebd69, \
    https://github.com/cslib-community/cslib-frontier/pull/20512#pullrequestreview-6450490626, \
    after a SOURCE BLOCKED at b4701a057e, \
    https://github.com/cslib-community/cslib-frontier/pull/20512#pullrequestreview-6450371661, \
    whose six points the revision addresses. Sources opened: Buss–Grigoriev–Impagliazzo–Pitassi \
    (author JCSS manuscript: §1 p. 4, §§2–3, Theorem 10 p. 15, Corollary 21 p. 19), \
    Impagliazzo–Pudlák–Sgall (ECCC TR97-042 §5, Theorem 5.2 and Corollary 5.3, pp. 9–10), \
    Mikša–Nordström Theorem 2.3 (p. 37:8) and Alekhnovich–Ben-Sasson–Razborov–Wigderson (ECCC \
    TR99-040, Definition 2.6, pp. 6–7). The sources state the degree bound and the size–degree \
    tradeoff separately, and Buss–Grigoriev–Impagliazzo–Pitassi §1 (p. 4) already derives \
    exponential PC size on constant-degree Tseitin expanders from them. The particular formalized \
    results are the balanced-cut form of the degree bound (in the Ben-Sasson–Wigderson expansion \
    measure), the explicit constants 4N and 8N and the threshold, the PCR application, and the \
    family-level constants. Agent review is not human review."
  scope := "Tseitin formulas CNF.tseitinFormula ends χ on a connected multigraph (ends : E → \
    Sym2 V) with at least two vertices, over a field K with 2 ≠ 0. Hypotheses: every vertex has \
    at most k incident edges, card E ≤ N, a natural number b with (b : ℕ∞) ≤ minBalancedCut \
    ends, and max k 2 + 2 ≤ (b + 1) / 2. Conclusion: a PC refutation (PC.RefutableInSize) of \
    size s from the clause polynomials and the Boolean axioms (toBoolPolys ++ boolAxioms E K) \
    satisfies exp((((b + 1) / 2) - max k 2 - 2)² / (4N)) ≤ s, and a PCR refutation from \
    toPCRPolys K satisfies the same with 8N in place of 4N (twice as many literal variables). \
    Size is PC.size, the sum over the proof lines of the numbers of monomials. Proof: every \
    refutation has degree at least (b + 1) / 2 by minBalancedCut ≤ 2 d \
    (Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree and its PCR form), then the \
    size–degree tradeoff PC.IsProof.exp_sq_div_le_size applies. The corollaries give the \
    instance on expanders that exist at each size (Multigraph.exists_expander, a \
    nonconstructive existence): for every n ≥ 8784000, an unsatisfiable CNF on m ≤ 120n \
    variables with at most 2^120 n clauses, each of length at most 120 (PC) or with at most 120 \
    distinct literals (PCR), all of whose PC refutations over any field with 2 ≠ 0 have size at \
    least exp(n / (480 · 72000²)) and all of whose PCR refutations have size at least exp(n / \
    (960 · 72000²)). Those two statements also assert a quadratic-size refutation in \
    characteristic 2 (PC, resp. PCR); that upper bound is not part of this entry's claim. \
    Buss–Grigoriev–Impagliazzo–Pitassi Theorem 10 assumes vertex expansion; the Lean statements \
    are stated directly through a lower bound on the balanced edge cut, with a natural-division \
    degree threshold, over every field with 2 ≠ 0 (this includes characteristic 0). The \
    size–degree theorem PC.IsProof.exp_sq_div_le_size holds over commutative rings, but the \
    registered lower bounds are for fields. The constants are those of this formalization and \
    are large, so the bound exp(Ω(n)) says nothing for small n. The size bound bounds the size \
    of refutations from below; it does not assert that refutations exist. Not claimed: \
    Nullstellensatz, characteristic 2, or any size bound for Tseitin formulas on graphs without \
    a balanced-cut lower bound."
