/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureDecoding

/-!
# Collected results: errors-and-erasures decoding
-/

register_result "errors-and-erasures-decoding" where
  title := "Errors-and-erasures decoding from consecutive parity checks by the Berlekamp–Massey \
    algorithm initialized with the erasure locator"
  topic := "coding theory"
  sources := [
    { paper := Blahut2003,
      theorem := "Decoding with erasures and errors: the Berlekamp–Massey algorithm initialized \
        with the erasure-locator polynomial (Figure 7.10)",
      locator := "Ch. 7, §7.5, pp. 201–205" },
    { paper := Roth2006,
      theorem := "Problem 6.11 (Decoding errors and erasures), for the setting and the bound; \
        Forney's formula for the error values",
      locator := "Ch. 6, Problems, pp. 207–208; §6.5, p. 195" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.erasureBMDecode_eq,
    Cslib.Code.BerlekampMasseyBCHForney.erasureBM_eq_locator
  ]
  review := .externalAgentReviewed
  reviewNote := "Agent source check by fable-reviewer-33 (Claude Fable 5.2; non-author, separate \
    context) on 2026-12-18, not human review, against Blahut, Algebraic Codes for Data \
    Transmission, CUP 2003 (doi 10.1017/CBO9780511800467), and Roth, Introduction to Coding \
    Theory, CUP 2006 (doi 10.1017/CBO9780511808968), publisher PDFs. Read: Blahut §7.5, pp. \
    201–205, as text, and Figure 7.10 (p. 205) as a rendered image; Roth Problem 6.11 (pp. \
    207–208), Forney's formula in §6.5 (p. 195) and Theorem 1.7 (pp. 16–17). Checked against the \
    Lean recurrence ErasureBMState.step: the updates Λ ← Λ − Δ·x·B and B ← Δ⁻¹·Λ on a length \
    change, otherwise x·B; the initial values Λ = B = erasure locator and L = ρ; the test 2L ≤ r \
    + ρ − 1 after the shift between Blahut's indexing from 1 and the Lean indexing from 0; \
    iterations ρ + 1, …, 2t against checks #E, …, r − 1; and the condition ν ≤ (2t − ρ) / 2 (p. \
    203). Found: Figure 7.10 prints the length update as L ← r − L − ρ, while the rule stated in \
    the text on p. 205 gives L ← r − L + ρ; the Lean follows the text. The bound of \
    erasureBMDecode_eq is Roth's 2|J| + ρ ≤ d − 1 with d − 1 = r. Neither registered statement is \
    one of the seven parts of Problem 6.11; part 6 (the key equation for the product locator) is \
    proved only as a private lemma. The errors-only rule that the text on p. 205 modifies (L ← r \
    − L under the test 2L ≤ r − 1) is Algorithm 7.2.1, pp. 185–186, read by fable-reviewer-34 \
    (same model, separate context), who also re-read §7.5, Figure 7.10, Roth §6.5 (pp. 194–195) \
    and Problem 6.11, and confirmed the derived update L ← r − L + ρ and test 2L ≤ r + ρ − 1. \
    Not checked: Blahut's Figures 7.5 and 7.7, errata for either book, parts 1–4 and 7 of \
    Problem 6.11 against Lean. Outside-authoring-fleet agent source check of both statements by \
    codex-source-18172 at 9a29b646d610786500e62f09c96ca57a6013acf0, reading Blahut §7.5, pp. \
    201–205, Figure 7.10 and Algorithm 7.2.1, pp. 185–186, and Roth §6.5, pp. 194–195, and \
    Problem 6.11, pp. 207–208, and opening disagreementsOutside, bchSyndromePrefix, \
    bchLocatorOn, the seeded state and run, the product-locator key equation and \
    forney_formula_of_cover: \
    https://github.com/cslib-community/cslib-frontier/pull/18172#issuecomment-7864973433"
  scope := "For distinct nonzero locators loc over a field, a word c with ∑ i, c i * loc i ^ (b + \
    j) = 0 for all j < r (r consecutive parity checks of a generalized Reed–Solomon code with \
    column multipliers loc i ^ b), a set E of erased positions and a received word w that differs \
    from c outside E in ν positions, with 2 * ν + #E ≤ r: the Berlekamp–Massey recurrence started \
    from the erasure locator and run on the checks #E, …, r - 1 returns the locator of the erased \
    and the erroneous positions together, with length #E + ν (erasureBM_eq_locator), and \
    erasureBMDecode, which corrects each root position of this locator by Forney's formula, \
    returns c (erasureBMDecode_eq). The received values at erased positions are arbitrary. \
    Differences from Blahut §7.5: Blahut treats BCH codes with first root exponent 1 on powers of \
    a root of unity, with 2 * t checks and the condition ν ≤ (2t − ρ) / 2, and finishes by \
    recursive extension of the syndromes and an inverse Fourier transform; this entry allows any \
    distinct nonzero locators, any first exponent b, any number r of checks (odd or even) and any \
    field, and computes the values by Forney's formula (Roth §6.5, p. 195). The evaluator is the \
    product of the locator and the syndrome polynomial truncated below degree r, as in Roth's \
    Problem 6.11, part 6. The length update of the recurrence is the one stated in Blahut's text \
    on p. 205 (L ← r − L + ρ in his indexing); Figure 7.10 prints L ← r − L − ρ. Differences from \
    Roth's Problem 6.11: Roth allows arbitrary nonzero column multipliers, where the checks here \
    fix them to loc i ^ b; Roth solves the key equation by Euclid's algorithm on the modified \
    syndrome polynomial and sets the erased values to zero for the syndrome, and neither is done \
    here; Roth supplies the setting and the bound 2|J| + ρ ≤ d − 1, not the statements \
    registered. Not formalized: the first ρ iterations of Figure 7.10 that build the erasure \
    locator (it is given as a product), running time (erasureBMDecode is a noncomputable function \
    on polynomials), and failure detection beyond the bound."
