/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.PartialSynthesis

register_result "andreev-partial-boolean-circuit-synthesis" where
  title := "Upper bound (1 + ε) |D| / log₂ |D| + O(n) for De Morgan circuits computing arbitrary \
    partial Boolean functions"
  topic := "circuit complexity"
  sources := [
    { paper := Andreev1989,
      theorem := unverified,
      locator := unverified },
    { paper := Jukna2012,
      theorem := "Section 1.4.2, equation (1.7)",
      locator := "printed pp. 26–29 (eq. (1.7) on p. 27; bool-V7.pdf PDF pp. 33–36, p. 34; \
        published chapter1.pdf PDF pp. 24–27, p. 25)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.PartialSynthesis.eventually_complexityOn_le,
    Cslib.Circuits.Boolean.PartialSynthesis.complexityOn_le
  ]
  scope := "For every real ε > 0, eventually_complexityOn_le gives a threshold w₀ uniform in \
    dimension n, support D : Finset (BitString n), and labels u : BooleanFunction n such that \
    w₀ ≤ #D implies complexityOn interpretation D (single u) ≤ (1 + ε) |D| / log₂ |D| + 24 n. \
    complexityOn_le covers all n, D, and u (including empty, singleton, and zero-input supports, \
    where Real.logb 2 0 = Real.logb 2 1 = 0) with additive term C (n + 1) for a uniform C > 0. \
    By complexityOn_congr, complexityOn interpretation D (single u) depends only on the \
    restriction of u to D. All bounds use the unweighted fan-in-at-most-2 De Morgan basis \
    Cslib.Circuits.Boolean.interpretation ({const, not, and, or}), charging every AND, OR, NOT, \
    and constant gate while keeping fan-out and output pointers free. This formalizes the \
    unweighted De Morgan-basis specialization (reduced weight ρ = 1) of Andreev1989 and Jukna2012 \
    §1.4.2 equation (1.7), without general weighted complete bases or the number-of-ones \
    refinement (|f⁻¹(1)| = N₁). Compared to Jukna2012 (§1.2, pp. 13–14; §1.4.1–1.4.2, pp. 22, \
    26–29), which allows free 0/1 constants (and, in tight-negation DeMorgan circuits, uncharged \
    input negations), charging NOT and constant gates strengthens the upper bound for n ≥ 1 and \
    necessitates the + 1 term in C (n + 1) at n = 0. Neither the 1989 Russian paper nor the 1991 \
    English translation of Andreev1989 was inspected directly (recorded as unverified); the \
    Jukna2012 locators were checked against both bool-V7.pdf and published chapter1.pdf."
