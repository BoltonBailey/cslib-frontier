/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicDecoding

/-!
# Collected results: decoding polynomial codes with consecutive roots
-/

register_result "cyclic-consecutive-roots-decoding" where
  title := "Decoding polynomial codes whose generator has 2t consecutive roots from t errors, \
    with conventional Reed–Solomon and BCH codes as instances"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Decoding algorithm for GRS codes (Figure 6.2), specialized to conventional \
        Reed–Solomon codes (Example 6.1) and to BCH codes (remark on alternant codes)",
      locator := "Ch. 6, §6.1–6.2, pp. 183–184; §6.6, pp. 195–197; §6.7.1, p. 199; §6.7.5, \
        p. 204" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.bmForneyDecode_eq_of_mem_cyclicCodeOfGen
  ]
  review := .agentReviewed
  reviewNote := "Agent source check by fable-reviewer-10 (Claude Fable 5.2; non-author, separate \
    context) on 2026-12-17, not human review, re-confirmed against the same statement by \
    fable-reviewer-11, against Roth, Introduction to Coding Theory, CUP 2006 (doi \
    10.1017/CBO9780511808968), publisher PDF. Read: the decoding problem for GRS codes with at \
    most (d - 1) / 2 errors (§6.1, pp. 183–184); syndrome computation and Example 6.1 on \
    conventional Reed–Solomon codes (§6.2, p. 184); the summary of the algorithm, Figure 6.2 \
    (§6.6, p. 195) and the remark that an alternant code is decoded by the algorithm for its \
    underlying GRS code (§6.6, p. 197); the Berlekamp–Massey algorithm as a solver of the key \
    equation (§6.7.1, p. 199); conventional Reed–Solomon codes, their roots and generator \
    polynomial, eqs. (5.4)–(5.5) (§5.2, pp. 151–152); BCH codes (§5.6, pp. 162–163, and §8.4, p. \
    250). Opened cyclicCodeOfGen, wordToPolyF, IsAlternantBCHWord, bmForneyDecode, \
    cyclicWordWeight and bmForneyDecode_eq_of_weight_le. With F = E, ι the identity, g the product \
    of the X - α ^ l, order the identity and orderOf α = n, the Lean statement is the correctness \
    of decoding a conventional Reed–Solomon code with t = ⌊(d - 1) / 2⌋, using the first 2 * t of \
    its d - 1 roots. The deviations in the scope are generalizations, with these exceptions: the \
    key equation is solved by Berlekamp–Massey; the decoder returns the corrected word, not the \
    error word; b is a natural number where Roth allows an integer, a restriction that loses \
    nothing because α has finite order; and α of infinite order, which does not occur in Roth's \
    finite fields, is excluded. fable-reviewer-11 and fable-reviewer-12 (same model, separate \
    contexts) also read the statement that the Berlekamp–Massey algorithm can replace Euclid's \
    algorithm in Step 2 of Figure 6.2 (§6.7.5, p. 204) and the output of Figure 6.2 (the error \
    word, p. 195); the corrected-word exception comes from their checks. Not checked: the steps of \
    bmForneyDecode against Roth's Figures 6.2 and 6.5 line by line (the entry claims only that the \
    decoder's output is the codeword); the primary papers."
  scope := "For a polynomial g over a field F that vanishes at α ^ (b + j) for j < 2 * t, with α \
    of finite multiplicative order at least n in a field E receiving F, the library decoder \
    bmForneyDecode with locators α ^ i returns every word c of cyclicCodeOfGen n g (the words of \
    length n whose polynomial is a multiple of g) from c + e whenever the error word e over E has \
    at most t nonzero symbols (cyclicWordWeight). The code is defined by divisibility by g alone \
    and need not be cyclic, since g need not divide X ^ n - 1; conventional Reed–Solomon codes and \
    BCH codes are instances. For a designed distance d, that is d - 1 consecutive roots, the \
    number of errors corrected is ⌊(d - 1) / 2⌋. Roth states the algorithm for generalized \
    Reed–Solomon codes and, in Example 6.1, the syndromes of a conventional Reed–Solomon code with \
    roots α ^ b, …, α ^ (b + d - 2); this entry is that special case with t = ⌊(d - 1) / 2⌋, using \
    the first 2 * t roots, and it differs as follows. The decoder solves the key equation by the \
    Berlekamp–Massey algorithm (Roth §6.7), where Figure 6.2 uses Euclid's algorithm, and returns \
    the corrected word where Figure 6.2 returns the error word. Generalizations: the codeword may \
    lie over a subfield F of the field E of the roots (BCH codes, Roth §5.6); g is any polynomial \
    with these roots and need not be their product nor divide X ^ n - 1; the order of α may exceed \
    n; F and E are arbitrary fields where Roth's are finite; the symbols may be listed in any \
    order (a permutation applied to the word and the locators). Restrictions: b is a natural \
    number where Roth allows an integer (no loss, since α has finite order); α of infinite order \
    is excluded for n > 0, because orderOf α is then 0, although the decoder is also correct \
    there. The statement does not say that the output is a nearest codeword when more than t \
    errors occur, and does not bound the running time."
