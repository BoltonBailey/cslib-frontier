/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz.InverseEGZ
public import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz.OlsonDavenport
public import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz.ReiherKemnitz

/-!
# Erdős–Ginzburg–Ziv, Inverse EGZ / Davenport, Reiher–Kemnitz, and Olson's Theorems

Umbrella module re-exporting the strictly zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of classical exact zero-sum
theorems in finite abelian groups, split into three public submodules built privately over
`ZeroSumCore`:

1. **`InverseEGZ`**: Erdős–Ginzburg–Ziv (`2 * n - 1` vs `2 * n - 2`), complete prime and composite
   Inverse EGZ (Peterson–Yuster, 1984; Bialostocki–Dierker, 1992), and Inverse Cyclic Davenport.
2. **`ReiherKemnitz`**: Reiher's (2007) Chevalley–Warning congruences, resolution of Kemnitz's
   conjecture (`4 * n - 3`), asymmetric rank-2 EGZ (`2 * m + 2 * n - 3`), and short zero-sums
   (`3 * n - 2`), each with unit-exact lower bounds.
3. **`OlsonDavenport`**: Olson's (1969) alternating zero-sum congruence and exact Davenport
   constants for finite abelian `p`-groups and rank-2 groups `ZMod m × ZMod n` (`m ∣ n`).

**REFEREE WATCH:** This module is an AI-agent assisted formalization (not human peer review);
independent human mathematician referee review is required before any external citation.

## Main definitions

* `Cslib.Combinatorics.Additive.zeroSumSubsetsOfCard`
* `Cslib.Combinatorics.Additive.IsExactDavenportConst`

## Main results

* `Cslib.Combinatorics.Additive.erdos_ginzburg_ziv`,
  `Cslib.Combinatorics.Additive.erdos_ginzburg_ziv_inverse_iff`,
  `Cslib.Combinatorics.Additive.exists_no_card_zero_sum_zmod`,
  `Cslib.Combinatorics.Additive.inverse_davenport_zmod_iff`
* `Cslib.Combinatorics.Additive.reiher_chevalley_congruence_zero`,
  `Cslib.Combinatorics.Additive.reiher_chevalley_congruence_pred`,
  `Cslib.Combinatorics.Additive.reiher_kemnitz`,
  `Cslib.Combinatorics.Additive.reiher_kemnitz_asymmetric`,
  `Cslib.Combinatorics.Additive.exists_no_asymmetric_kemnitz_zero_sum`,
  `Cslib.Combinatorics.Additive.exists_no_kemnitz_zero_sum`,
  `Cslib.Combinatorics.Additive.short_zero_sum_zmod_prod`,
  `Cslib.Combinatorics.Additive.exists_no_short_zero_sum_zmod_prod`
* `Cslib.Combinatorics.Additive.olson_pGroup_zero_sum_alt_congruence`,
  `Cslib.Combinatorics.Additive.olson_pGroup_davenport_exists`,
  `Cslib.Combinatorics.Additive.olson_pGroup_davenport_sharp`,
  `Cslib.Combinatorics.Additive.isExactDavenportConst_pGroup`,
  `Cslib.Combinatorics.Additive.olson_rankTwo_davenport_exists`,
  `Cslib.Combinatorics.Additive.olson_rankTwo_davenport_sharp`,
  `Cslib.Combinatorics.Additive.isExactDavenportConst_zmod_prod`
-/

assert_not_exists Real
assert_not_exists Complex
