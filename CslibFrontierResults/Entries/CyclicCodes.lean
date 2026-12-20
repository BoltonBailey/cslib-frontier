/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.CyclicParityCheck

/-!
# Generator and parity-check matrices of cyclic codes
-/

register_result "cyclic-generator-matrix" where
  title := "Shifted generator rows encode polynomial multiples and give the code dimension"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Equations (8.2) and (8.3)", locator := "Ch. 8, §8.2, p. 245" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.wordToPolyF_vecMul_cyclicGeneratorMatrix,
    Cslib.Code.BerlekampMasseyBCHForney.range_vecMulLinear_cyclicGeneratorMatrix,
    Cslib.Code.BerlekampMasseyBCHForney.rank_cyclicGeneratorMatrix,
    Cslib.Code.BerlekampMasseyBCHForney.finrank_cyclicCodeOfGen
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent codex-source-cyclic-split checked Roth, Introduction to Coding \
    Theory, Cambridge 2006, corrected reprint 2007, printed pp. 245–246. Verified (8.2)–(8.3), \
    the dimension relation, the coefficient order and all four generalized statements. See \
    https://github.com/cslib-community/cslib-frontier/pull/19049#pullrequestreview-6428366955"
  scope := "Multiplication by the shifted rows computes ordinary polynomial multiplication \
    over a semiring. The code of multiples of g is defined over a commutative semiring. \
    Without zero divisors this code equals the row space. Over an integral domain, \
    for nonzero g both the matrix rank and the module rank of the code are n minus \
    deg g, truncated at zero. \
    Roth takes a monic divisor of X^n - 1 and displays the matrix for positive dimension. \
    Without the divisibility condition the polynomial code need not be cyclic."

register_result "cyclic-parity-check-matrix" where
  title := "Parity-check matrix of a cyclic code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 8.3", locator := "Ch. 8, §8.2, p. 246" }
  ]
  theorems := [
    Cslib.Code.parityCheckCode_cyclicParityCheck,
    Cslib.Code.rank_cyclicParityCheck
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent codex-source-cyclic-split checked Roth, Introduction to Coding \
    Theory, Cambridge 2006, corrected reprint 2007, printed pp. 245–246. Verified the shifts, \
    syndrome coefficients, rank and kernel in Proposition 8.3, including (8.4). See \
    https://github.com/cslib-community/cslib-frontier/pull/19114#pullrequestreview-6428367056"
  scope := "Over any field, for every n and g h = X^n - 1, the n - deg h shifted rows \
    of descending coefficients of h have kernel exactly the words divisible by g in \
    ascending coefficient order. At n = 0 both codes contain only the empty word. \
    Roth takes g monic and n positive. Scaling g by a nonzero scalar \
    inversely scales the matrix, preserving its kernel. This includes zero and full codes. \
    The rank formula holds for every nonzero h over an integral domain."

register_result "cyclic-generator" where
  title := "A nonzero cyclic code has a unique monic generator, which divides Xⁿ − 1"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Equation (8.1), Propositions 8.1 and 8.2, Problem 8.1 (cyclicity)",
      locator := "Ch. 8, §§8.1–8.2, pp. 242–246 and p. 256" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.wordToPolyF_cyclicShiftWord,
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.polyToWordF_mul_mem,
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.existsUnique_monic_of_ne_bot,
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.dvd_X_pow_sub_one,
    Cslib.Code.BerlekampMasseyBCHForney.isCyclicSubmodule_iff_existsUnique_monic_gen,
    Cslib.Code.BerlekampMasseyBCHForney.isCyclicSubmodule_cyclicCodeOfGen
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent codex-source-edemaine-19133 checked Roth, Introduction to Coding \
    Theory, Cambridge 2006, corrected reprint 2007, printed \
    pp. 242–247 and p. 256. Verified rotation, polynomial closure, monic uniqueness, \
    divisibility and the cyclicity part of Problem 8.1. See \
    https://github.com/cslib-community/cslib-frontier/pull/19133#pullrequestreview-6428917538"
  scope := "In ascending coefficient order, rotation multiplies by X modulo Xⁿ − 1. \
    Over any field a nonzero cyclic code has exactly one monic membership generator. \
    The rotation identity includes the empty word. Proposition 8.2 states that the monic \
    generator divides Xⁿ − 1. Lean extends this to every polynomial describing the nonzero \
    code by divisibility. At positive length the zero code has Xⁿ − 1 as its canonical \
    monic divisor, as in Roth on p. 245. \
    Unrestricted uniqueness would fail there. Every divisor gives a cyclic code. \
    Only the cyclicity part of Problem 8.1 is claimed."

register_result "cyclic-dual-generator" where
  title := "Dual generator of a cyclic code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Corollary 8.4", locator := "Ch. 8, §8.2, p. 247" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.cyclicDualSubmodule_eq_reciprocal
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent codex-source-edemaine-19133 checked Roth, Introduction to Coding \
    Theory, Cambridge 2006, corrected reprint 2007, printed \
    pp. 242–247. Verified Corollary 8.4 for the ordinary dot-product dual, including \
    the normalization of the reciprocal check polynomial. See \
    https://github.com/cslib-community/cslib-frontier/pull/19133#pullrequestreview-6428917538"
  scope := "In positive length over any field, for monic g dividing Xⁿ − 1, reverse the \
    check polynomial h and divide by h(0). This gives a monic divisor of degree n − deg g \
    that generates the ordinary dot-product dual. The divisor and dimension results give \
    cyclicity and dimension n − k of the dual when the original code has dimension k."
