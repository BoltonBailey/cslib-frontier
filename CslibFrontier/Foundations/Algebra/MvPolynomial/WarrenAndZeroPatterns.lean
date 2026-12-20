/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.ZeroPatterns
public import CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.RealComponents
public import CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.StrictSignPatterns

/-!
# Diagonal-Monic Common Zeros, Rónyai–Babai–Ganapathy, Milnor–Thom, and Warren Bounds

Umbrella module re-exporting multivariate polynomial zero-pattern, real algebraic
connected-component, and strict sign-pattern upper bounds.

## Main results

* `Cslib.ForMathlib.MvPolynomial.card_commonZeros_diagMonic_le`: tight `D ^ n` common-zero bound
  for diagonal-monic systems `X_j ^ D - r_j` over any field `K`
  (`CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.ZeroPatterns`).
* `Cslib.ForMathlib.MvPolynomial.card_zeroPatterns_mvPoly_le`: all-domain polynomial zero-pattern
  bound `≤ (n + m * d).choose n` after Rónyai–Babai–Ganapathy (*J. Amer. Math. Soc.* 2001)
  (`CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.ZeroPatterns`).
* `Cslib.ForMathlib.MvPolynomial.card_components_mvPolyZero_le`: elementary real algebraic
  connected-component bound `≤ (2 * d + 1) ^ n` after Petrovskii–Oleinik–Milnor–Thom
  (*Proc. AMS* 1964), via Šura-Bura clopen separation and a coercive polynomial penalty reducing to
  `card_commonZeros_diagMonic_le` without Sard
  (`CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.RealComponents`).
* `Cslib.ForMathlib.MvPolynomial.card_strictSignPatterns_mvPoly_le` and
  `Cslib.ForMathlib.MvPolynomial.card_strictSignPatterns_mvPoly_closed_le`: zero-log real
  polynomial strict sign-pattern bounds after H. E. Warren (*Trans. AMS* 1968), via regular
  constant shifts (`MvPolynomial.exists_regular_shift`), finite-graph Mayer–Vietoris double-tube
  wall-splitting, and `card_components_mvPolyZero_le`
  (`CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.StrictSignPatterns`).

## Implementation notes

The development is factored into four submodules under
`CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns`:

* `ZeroPatterns`: purely algebraic field/domain span bounds (`card_commonZeros_diagMonic_le`,
  `card_zeroPatterns_mvPoly_le`).
* `MayerVietoris`: general-topology `CompSeparated`/`CompBound` structures, finite-graph `b₀`
  Mayer–Vietoris, and double-tube wall splitting.
* `RealComponents`: Sard-free Petrovskii–Oleinik–Milnor–Thom component bounds for varieties and
  varieties intersected with closed Euclidean balls.
* `StrictSignPatterns`: compact critical loci, first-order tube descent, Pascal double-tube
  induction, and the two Warren strict sign-pattern theorems.

## Scope

**REFEREE WATCH:** AI-agent assisted formalization, NOT human peer review; human mathematician
referee review REQUIRED before external citation; internal literature locators not verified
offline.
-/
