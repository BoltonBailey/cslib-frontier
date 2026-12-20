/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.RootGenerator
import CslibFrontier.Foundations.Data.Code.RootParityCheck

/-!
# Generators and check matrices from prescribed roots
-/

register_result "cyclic-root-generator" where
  title := "Generator from roots"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Root characterization",
      locator := "Ch. 8, §8.3, pp. 248–250" }
  ]
  theorems := [
    Cslib.Code.rootGenerator_dvd_iff,
    Cslib.Code.aeval_rootGenerator_eq_zero_iff,
    Cslib.Code.rootGenerator_rootSet,
    Cslib.Code.rootGenerator_dvd_X_pow_sub_one,
    Cslib.Code.exists_rootGenerator_eq,
    Cslib.Code.natDegree_rootGenerator,
    Cslib.Code.natDegree_rootGenerator_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-root-checks-source-2 (Codex GPT-6, authoring fleet) \
    checked Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint 2007, \
    §§8.3–8.4, printed pp. 247–253, including Examples 8.6 and 8.7. See \
    https://github.com/cslib-community/cslib-frontier/pull/19182#issuecomment-7884362499"
  scope := "Over any field extension, a polynomial vanishes on the prescribed points \
    iff the product of their distinct minimal polynomials divides it. A transcendental \
    point makes the generator zero. For n-th roots of unity it divides X^n - 1. \
    For integral points its roots in the extension are precisely their conjugates \
    and its degree is the sum of the distinct factor degrees. In an extension of \
    degree m this is at most m times the number of classes. A monic separable \
    polynomial splitting in the extension is recovered from its roots, and one \
    can select roots with distinct minimal polynomials giving the same product."

register_result "cyclic-root-checks" where
  title := "Power checks expanded in a field basis"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Expanded check matrix",
      locator := "Ch. 8, §8.3, pp. 249–250" }
  ]
  theorems := [
    Cslib.Code.syndrome_rootParityCheck,
    Cslib.Code.parityCheckCode_rootParityCheck,
    Cslib.Code.rank_rootParityCheck
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-root-checks-source-2 (Codex GPT-6, authoring fleet) \
    checked Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint 2007, \
    §§8.3–8.4, printed pp. 247–253, including Examples 8.6 and 8.7. See \
    https://github.com/cslib-community/cslib-frontier/pull/19182#issuecomment-7884362499"
  scope := "For a semiring algebra free over a commutative ring, each syndrome \
    block lists basis coordinates of the evaluation of the length-n word in \
    ascending coefficient order. The basis index need not be finite. Over any \
    field extension, the kernel consists precisely of multiples of the generator. \
    For n-th roots of unity, cyclicity follows from the kernel equality, \
    rootGenerator_dvd_X_pow_sub_one and isCyclicSubmodule_cyclicCodeOfGen. For \
    integral points the rank is the lesser of n and the generator degree. Rows \
    may be redundant."
