/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BCHBound
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots

/-!
# Collected results: the BCH bound in minimum-distance form, and conjugates of roots
-/

register_result "bch-bound-min-distance" where
  title := "BCH bound for the minimum distance of cyclic and polynomial codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 8.7 (BCH bound)",
      locator := "Ch. 8, §8.5, p. 253" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.le_minDist_cyclicCodeOfGen
  ]
  review := .agentReviewed
  reviewNote := "Agent source check by fable-reviewer-6 (Claude Fable 5.2; non-author, separate \
    context) on 2026-12-16, not human review, re-confirmed against the same statement by \
    fable-reviewer-7, against Roth, Introduction to Coding Theory, \
    CUP 2006 (doi 10.1017/CBO9780511808968), publisher PDF. Read: Proposition 8.7 and its proof \
    (§8.5, p. 253); cyclic codes and the word-polynomial convention (§8.1, pp. 242–243); \
    Proposition 8.1, eq. (8.2) and Proposition 8.2 on the generator polynomial (§8.2, \
    pp. 244–246); roots of a cyclic code and the standing assumption gcd(n, q) = 1 (§8.3, \
    pp. 247–248); BCH codes by consecutive roots (§8.4, p. 250); minimum distance (§1.3, p. 6); \
    multiplicative order (§3.1, p. 51). Opened cyclicCodeOfGen, Code.minDist, Mathlib orderOf and \
    eval₂. The Lean statement implies Proposition 8.7 (g the generator polynomial, ι the inclusion \
    of GF(q), c = 1, b reduced modulo n); its hypotheses are the source's, and the deviations in \
    the scope are generalizations. Not checked: the Lean proof route (through the \
    Hartmann–Tzeng bound) against Roth's argument; the 1959/60 primary papers."
  scope := "For a polynomial g over a field F and α of multiplicative order n in a field \
    receiving F, if g vanishes at α ^ (b + i * c) for i < δ - 1 with c coprime to n, the code \
    cyclicCodeOfGen n g of multiples of g has minimum distance (Cslib.Code.minDist) at least δ. \
    Generalizes Roth's statement: step c coprime to n instead of c = 1; no D ≥ 2; F any field \
    instead of GF(q); α in any field receiving F instead of the splitting field of X ^ n - 1; g \
    need not divide X ^ n - 1 (the code is then a polynomial code). Roth's integer b is a natural \
    number, equivalent since α ^ n = 1. Roth's gcd(n, q) = 1 is not assumed; for n > 0 it follows \
    from orderOf α = n. Codes with at most one word (n = 0, or g with no nonzero multiple of \
    degree below n, as for g = 0 or deg g ≥ n) are admitted with minimum distance ⊤, where Roth's \
    [n, k, d] code presupposes at least two words."

register_result "conjugates-of-roots-finite-field" where
  title := "Conjugates of a root of a polynomial over a finite field are roots"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Problem 3.30",
      locator := "Ch. 3, Problems, p. 82" }
  ]
  theorems := [
    Cslib.eval₂_pow_card_pow_eq_zero
  ]
  corollaries := [
    Cslib.eval₂_pow_card_pow,
    Cslib.eval₂_pow_eq_zero_of_modEq
  ]
  review := .agentReviewed
  reviewNote := "Agent source check by fable-reviewer-6 (Claude Fable 5.2; non-author, separate \
    context) on 2026-12-16, not human review, re-confirmed by fable-reviewer-7. Roth, \
    Introduction to Coding Theory, CUP 2006 (doi 10.1017/CBO9780511808968), Problem 3.30, \
    p. 82: for an extension field Φ of F = GF(q), \
    if α ∈ Φ is a root of a(x) over F then so is α ^ (q ^ r) for every r ≥ 0. The Lean statement \
    is this with K any finite field, q = Fintype.card K, and Φ generalized to any commutative \
    ring receiving K. The proof technique is credited in the module documentation to Lidl and \
    Niederreiter, Finite Fields, 2nd ed., proof of Theorem 2.14, p. 52 (f(β ^ q) = f(β) ^ q = 0), \
    which the reviewers also read; that theorem is not a source of this entry."
  scope := "For a polynomial g over a finite field K with q elements and β in any commutative \
    ring R receiving K: eval₂ (β ^ (q ^ j)) g = (eval₂ β g) ^ (q ^ j) (eval₂_pow_card_pow), so \
    the roots of g are closed under the q ^ j-th power map (eval₂_pow_card_pow_eq_zero), and a \
    root α ^ b with α ^ n = 1 certifies α ^ e for every e ≡ b * q ^ r modulo n \
    (eval₂_pow_eq_zero_of_modEq). Generalizes Roth's extension field Φ to any commutative ring."
