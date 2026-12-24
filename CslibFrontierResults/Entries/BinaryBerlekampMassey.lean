/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.BinaryBerlekampMassey

/-!
# The Berlekamp–Massey algorithm for binary BCH codes
-/

register_result "binary-berlekamp-massey" where
  title := "For binary BCH codes the Berlekamp–Massey algorithm can skip every second step"
  topic := "coding theory"
  sources := [
    { paper := Berlekamp1968,
      theorem := "Theorem 7.62 (the discrepancies of the odd steps are zero) and Algorithm 7.64",
      locator := "Ch. 7, §7.6, pp. 192-194" },
    { paper := Blahut2003,
      theorem := "The conclusion that the discrepancies of the even iterations are zero, and the \
        combined iteration",
      locator := "Ch. 7, §7.3, p. 193" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.lfsrDiscrepancy_berlekampMasseyLFSR_odd,
    Cslib.Code.BerlekampMasseyBCHForney.binaryBerlekampMasseyRun_eq
  ]
  corollaries := [
    Cslib.Code.BerlekampMasseyBCHForney.binaryBerlekampMasseyRun_eq_locator
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-70 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the three statements at \
    c1a873f5a6c2b91aef5f4a95b9dbac322b5c65d5 on 2026-12-23, and that they are unchanged at \
    4247d057462ddb65ba694880a113232aec4d257a. Read, as page images: Berlekamp, Algebraic Coding \
    Theory, McGraw-Hill 1968, p. 184 (Algorithm 7.4) and pp. 192-194 (Lemma 7.61, Theorems 7.62 \
    and 7.63, Algorithm 7.64); Blahut, Algebraic Codes for Data Transmission, CUP 2003, pp. \
    185-186 (Algorithm 7.2.1) and pp. 191-193 (Theorem 7.3.1 and its proof, Table 7.1, the \
    combined iteration). Library step m, counted from zero, is Berlekamp's step m and Blahut's \
    iteration m + 1. fable-reviewer-68 and fable-reviewer-69 (same model, separate contexts) \
    made the same check on earlier versions. Not checked: a formal equivalence with Algorithm \
    7.64 or with Blahut's combined iteration as printed. See \
    https://github.com/cslib-community/cslib-frontier/pull/21666#issuecomment-8017041281"
  scope := "For a sequence S_1, S_2, ... over a field of characteristic 2 with S_2j = S_j^2 for \
    the terms read, every step of the Berlekamp-Massey algorithm whose newest term is some S_2j \
    has discrepancy zero, so k steps of the algorithm that skips them give the state of the \
    full algorithm after 2k steps. Nothing is assumed about the number of errors. The algorithm \
    is the library's version of Massey's. Berlekamp's Algorithm 7.4 also keeps the evaluator \
    polynomials and has a further rule for a nonzero discrepancy at an odd step, which cannot \
    occur here; of Theorem 7.62 only the claim about the discrepancies is stated, for the \
    library's algorithm, and not the claims about the evaluator polynomials. Algorithm 7.64 \
    tests the degree of the connection polynomial, which Theorem 7.63 (not included) identifies \
    with the length; the library tests the stored length. Blahut derives the conclusion from \
    Theorem 7.3.1, which is about a connection polynomial of degree nu whose recurrence also \
    holds at index nu, with a term S_0 before the start of the sequence; as printed, the sum \
    for the next term S_2nu and the sums in the proof end at n - 1 instead of nu, and the \
    relation is assumed for j up to nu, where j = nu is the conclusion. The proof here does not \
    use that theorem. Blahut's combined iteration puts the skipped step first. As a corollary, \
    for a binary received word at distance at most t from a word whose syndromes S_1, ..., S_2t \
    are zero, t steps give the number of errors and the error locator without using S_2t. An \
    operation count is not included."
