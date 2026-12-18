/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.DoublyEven

/-!
# Collected results: doubly-even binary codes
-/

register_result "doubly-even-generator-criterion" where
  title := "A binary code spanned by mutually orthogonal words of weight divisible by four is \
    doubly even"
  topic := "coding theory"
  sources := [
    { paper := MacWilliamsSloane1977,
      theorem := "Problem (38), second claim",
      locator := "Ch. 1, §8, p. 27 (third printing, 1981)" }
  ]
  theorems := [
    Cslib.Code.TietavainenGolay.four_dvd_codeWordWeight_of_mem_span
  ]
  review := .agentReviewed
  reviewNote := "Agent source checks by fable-reviewer-13 to fable-reviewer-18 (Claude Fable 5.2; \
    non-author, separate contexts) on 2026-12-17, not human review, against MacWilliams and \
    Sloane, The Theory of Error-Correcting Codes, North-Holland 1977, in a scan of the third \
    printing (1981). Each read Problem (38) on printed p. 27, in the problems of Ch. 1, §8 (The \
    Dual Code), between Problems (37) and (39): 'If C is a binary w.s.d. code, show that every \
    codeword has even weight. Furthermore, if each row of the generator matrix of C has weight \
    divisible by 4, then so does every codeword'. fable-reviewer-13 and fable-reviewer-18 also \
    read the definition of weakly self dual (w.s.d.) on p. 26: u · v = 0 for every pair of, not \
    necessarily distinct, codewords. Opened codeWordWeight and \
    four_dvd_codeWordWeight_of_mem_span. With S the set of rows of a generator matrix of a \
    w.s.d. code, the rows are mutually orthogonal, so the Lean statement gives the second \
    sentence of the problem. Not checked: the pagination of the 1977 first printing."
  scope := "For a set S of words in Fin m → ZMod 2 such that any two words of S, including each \
    with itself, have dot product 0 and every word of S has Hamming weight (codeWordWeight) \
    divisible by 4, every word of the ZMod 2-span of S has weight divisible by 4. Problem (38) \
    assumes that the whole code is weakly self dual and that the rows of a generator matrix have \
    weight divisible by 4; here orthogonality is assumed only on the generating words (it extends \
    to the span), and the generating set is an arbitrary set of words, possibly linearly \
    dependent or empty. The first claim of the problem, that every codeword of a binary weakly \
    self-dual code has even weight, is not part of this entry."
