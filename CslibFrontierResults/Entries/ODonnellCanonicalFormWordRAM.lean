/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Deg1CanonicalForm
import CslibFrontier.Algorithms.WordRAM.CanonicalForm

/-!
# Collected results: `Õ(2^n)` Word-RAM algorithm for Fourier-lexicographic canonical form
-/

register_result "odonnell-deg1-canonical-form" where
  title := "Uniqueness and permutation invariance of the degree-1 Fourier canonical form"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.30(d)",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 39" }
  ]
  theorems := [
    Cslib.BitString.existsUnique_max_deg1_perm,
    Cslib.BitString.deg1CanonicalFun_eq_of_perm
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check PASS by codex-source-edemaine-19117 \
    (under edemaine) at head 43404ba63d against O'Donnell (arXiv:2105.10386v1, §1.7, p. 39), \
    carried forward across the split to Foundations/BooleanAnalysis/Deg1CanonicalForm.lean: \
    https://github.com/cslib-community/cslib-frontier/pull/19117#pullrequestreview-6428441586"
  scope := "Pure Boolean-analysis specification for Exercise 1.30(d): when f : BitString n → Bool \
    has pairwise distinct degree-1 Fourier coefficients (Cslib.BitString.DistinctDeg1 f), for \
    n > 0 step 1 of O'Donnell's iterative lexicographic canonicalization already determines a \
    unique coordinate permutation π = deg1CanonicalPerm f (the unique lexicographic maximizer of \
    the degree-1 Fourier profile, equivalently placing (f^π)^({j}) in strictly decreasing order), \
    so P_1 = {π} = P_n and deg1CanonicalFun f x = f (x ∘ π) is invariant under coordinate \
    permutations (at n = 0, π = 1). Paired with odonnell-canonical-form-wordram for the \
    O((n + 1) 2^n) Word-RAM algorithm."

register_result "odonnell-canonical-form-wordram" where
  title := "Computing the Fourier-lexicographic canonical form in O((n + 1) 2^n) Word-RAM time"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.30(d)",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 39" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.CanonicalForm.exists_canonicalForm_program
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check PASS by codex-source-edemaine-19117 \
    (under edemaine) at head 43404ba63d against O'Donnell (arXiv:2105.10386v1, §1.7, p. 39): \
    https://github.com/cslib-community/cslib-frontier/pull/19117#pullrequestreview-6428441586"
  scope := "Standard-basis Word-RAM realization for Exercise 1.30(d) built over \
    Foundations/BooleanAnalysis/Deg1CanonicalForm.lean (odonnell-deg1-canonical-form). The flat \
    input encoding I.encode = I.n :: truthTable I.f and width predicate I.FitsWidth w are defined \
    on the general Boolean-function instance (n, f), with DistinctDeg1 I.f as a precondition of \
    correctness. A uniform width-blind deterministic standard-basis Word-RAM program computes the \
    truth table I.canonicalTable = truthTable (deg1CanonicalFun I.f) in C * ((n + 1) * 2^n) = \
    Õ(2^n) instructions at every word width w satisfying Fits w (8 * (2^n + n + 16)) (O(n + 1) \
    bits suffice, e.g. w = n + 8, and all larger widths are admitted)."
