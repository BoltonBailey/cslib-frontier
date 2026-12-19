/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns.AdditiveRamsey
public import CslibFrontier.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns.HalesJewett
public import CslibFrontier.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns.RadoColumns

/-!
# Shelah's Primitive-Recursive Hales–Jewett Theorem and Rado's Columns Condition

Umbrella module re-exporting the self-contained, purely finitary, zero-`Real` / zero-`Complex`
formalization of Shelah's primitive-recursive Hales–Jewett theorem [Shelah1988], its quantitative
additive Ramsey hierarchy, and Rado's complete columns-condition characterization (`iff`) of
partition-regular homogeneous linear systems over the positive integers [Rado1933], split into
three focused public submodules:

1. **`HalesJewett`**: combinatorial lines (`IsCombLine`, `IsCombLine.sum_comp`), Shelah's
   primitive-recursive Hales–Jewett threshold (`shelahSuffixSum`, `shelahHJ`), the combinatorial
   lines theorem (`hales_jewett_combLine`), and exact sharpness at `r = 1` and `k = 2`
   (`hales_jewett_exact_sharpness`).
2. **`AdditiveRamsey`**: van der Waerden's theorem (`shelahVDW`, `van_der_waerden_ap`),
   the Gallai–Witt theorem (`gallai_witt_multidim`), Deuber's `(m, p, c)`-sets theorem
   (`deuberBoundStep`, `deuberBound`, `deuber_mpc_monochromatic`), Brauer's common-difference
   arithmetic progressions (`brauer_common_diff_ap`), and the Folkman–Rado–Sanders / Schur
   theorems with exact sharpness `S(2) = 5` vs. `4` (`folkman_rado_sanders_and_schur`).
3. **`RadoColumns`**: positive-integer partition regularity (`IsNatPosPartitionRegular`), Rado's
   rational columns condition (`SatisfiesRadoColumns`), the computable prime-adic Rado coloring
   (`lastNonzeroBaseDigit`), the single-prime obstruction
   (`exists_prime_radoColoring_no_mono_solution`), and complete matrix and single-equation `iff`
   characterizations (`rado_partitionRegular_iff_columns`, `rado_singleEquation_iff`).

## Main definitions

* `Cslib.Combinatorics.RamseyAdditive.IsCombLine`,
  `Cslib.Combinatorics.RamseyAdditive.shelahSuffixSum`,
  `Cslib.Combinatorics.RamseyAdditive.shelahHJ`: combinatorial lines and Shelah's
  primitive-recursive Hales–Jewett threshold (`shelahHJ k 1 = 1`, `shelahHJ 2 r = r`).
* `Cslib.Combinatorics.RamseyAdditive.shelahVDW`,
  `Cslib.Combinatorics.RamseyAdditive.deuberBoundStep`,
  `Cslib.Combinatorics.RamseyAdditive.deuberBound`: explicit primitive-recursive thresholds for
  van der Waerden's theorem and Deuber's `(m, p, c)`-sets.
* `Cslib.Combinatorics.RamseyAdditive.IsNatPosPartitionRegular`,
  `Cslib.Combinatorics.RamseyAdditive.SatisfiesRadoColumns`,
  `Cslib.Combinatorics.RamseyAdditive.lastNonzeroBaseDigit`: finite positive-integer partition
  regularity, Rado's rational columns condition, and the computable prime-adic Rado coloring.

## Main results

* `Cslib.Combinatorics.RamseyAdditive.IsCombLine.sum_comp`,
  `Cslib.Combinatorics.RamseyAdditive.hales_jewett_combLine`,
  `Cslib.Combinatorics.RamseyAdditive.hales_jewett_exact_sharpness`: linear evaluation along
  combinatorial lines, Shelah's primitive-recursive Hales–Jewett theorem, and exact sharpness at
  `r = 1` and `k = 2`.
* `Cslib.Combinatorics.RamseyAdditive.van_der_waerden_ap`,
  `Cslib.Combinatorics.RamseyAdditive.gallai_witt_multidim`,
  `Cslib.Combinatorics.RamseyAdditive.deuber_mpc_monochromatic`,
  `Cslib.Combinatorics.RamseyAdditive.brauer_common_diff_ap`,
  `Cslib.Combinatorics.RamseyAdditive.folkman_rado_sanders_and_schur`: primitive-recursive additive
  Ramsey hierarchy and exact Schur threshold `S(2) = 5` vs. `4`.
* `Cslib.Combinatorics.RamseyAdditive.exists_prime_radoColoring_no_mono_solution`,
  `Cslib.Combinatorics.RamseyAdditive.rado_partitionRegular_iff_columns`,
  `Cslib.Combinatorics.RamseyAdditive.rado_singleEquation_iff`: single-prime Rado obstruction and
  complete matrix and single-equation `iff` theorems.

## References

* [A. Brauer, *Über Sequenzen von Potenzresten*][Brauer1928]
* [W. Deuber, *Partitionen und lineare Gleichungssysteme*][Deuber1973]
* [A. W. Hales, R. I. Jewett, *Regularity and positional games*][HalesJewett1963]
* [R. Rado, *Studien zur Kombinatorik*][Rado1933]
* [I. Schur, *Über die Kongruenz `x^m + y^m ≡ z^m (mod p)`*][Schur1916]
* [S. Shelah, *Primitive recursive bounds for van der Waerden numbers*][Shelah1988]
* [B. L. van der Waerden, *Beweis einer Baudetschen Vermutung*][VanDerWaerden1927]
* [E. Witt, *Ein kombinatorischer Satz der Elementargeometrie*][Witt1952]
-/

assert_not_exists Real
assert_not_exists Complex
