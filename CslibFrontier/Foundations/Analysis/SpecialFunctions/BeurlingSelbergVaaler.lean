/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.BeurlingSelbergVaaler.Basic
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.BeurlingSelbergVaaler.Interval
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.BeurlingSelbergVaaler.Sawtooth

/-!
# Beurling–Selberg–Vaaler Extremal Trigonometric Polynomials

Public barrel re-exporting the periodic Beurling–Selberg–Vaaler extremal trigonometric polynomials
of degree at most `N` (period `1`) and their sharp interval-indicator and Erdős–Turán
consequences, following [Vaaler1985] (checked firsthand against the published 1985 BAMS PDF; see
`manual/sources.md` for verified locators). Because independent non-author registration in
`CslibFrontierResults/` is not yet recorded, these theorems are presented as unregistered
supporting foundations rather than registered results-inventory entries.

* `CslibFrontier.Foundations.Analysis.SpecialFunctions.BeurlingSelbergVaaler.Basic`: real-valued
  `1`-periodic trigonometric polynomials `RealTrigPoly`, algebraic operations, differentiation,
  integration, multiplicity-`≤ 2` root counting (`RealTrigPoly.sum_root_weights_le`), sign
  alternation (`RealTrigPoly.alternating_of_full_zeros`), Vaaler's kernel weight `vaalerJHat`, and
  the periodic Fejér kernel `periodicFejerKernel` / `fejerPoly`.
* `CslibFrontier.Foundations.Analysis.SpecialFunctions.BeurlingSelbergVaaler.Sawtooth`: the
  normalized `1`-periodic sawtooth `sawtooth`, Vaaler's polynomial `vaalerSawtoothPoly`, extremal
  majorant `sawtoothMajorant`, pointwise error bound `abs_vaalerSawtoothPoly_sub_sawtooth_le`
  ([Vaaler1985], Theorem 18, eq. (7.14)), and `L¹` extremality and uniqueness
  `le_intervalIntegral_of_sawtooth_le` / `sawtooth_majorant_eq_iff` (eq. (7.16), noting the printed
  typo `(2N + 1)⁻¹` for `(2N + 2)⁻¹` on p. 210; eqs. (7.13) and (7.15) are not formalized here).
* `CslibFrontier.Foundations.Analysis.SpecialFunctions.BeurlingSelbergVaaler.Interval`: periodic
  interval indicators `periodicIntervalIndicator`, degree-`≤ N` majorant and minorant
  `intervalMajorant` / `intervalMinorant` for `α ≤ β ≤ α + 1` (omitting the general
  bounded-variation case of Theorem 19), Vaaler's weighted Erdős–Turán discrepancy bound
  `abs_sum_interval_discrepancy_le` (Theorem 20, eq. (8.3)), `erdos_turan_le` (p. 214), and
  `card_le_six_mul_sum_fourierChar_of_dist_ge` (Corollary 21, eq. (8.5)).

## References

* [J. D. Vaaler, *Some extremal functions in Fourier analysis*][Vaaler1985]
-/
