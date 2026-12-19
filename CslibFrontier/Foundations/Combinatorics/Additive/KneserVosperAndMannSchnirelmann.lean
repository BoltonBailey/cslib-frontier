/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.KneserVosperAndMannSchnirelmann.Kneser
public import CslibFrontier.Foundations.Combinatorics.Additive.KneserVosperAndMannSchnirelmann.KneserSharpness
public import CslibFrontier.Foundations.Combinatorics.Additive.KneserVosperAndMannSchnirelmann.MannSchnirelmann
public import CslibFrontier.Foundations.Combinatorics.Additive.KneserVosperAndMannSchnirelmann.Scherk
public import CslibFrontier.Foundations.Combinatorics.Additive.KneserVosperAndMannSchnirelmann.Vosper

/-!
# Kneser's Addition Theorem, Vosper's Theorem, Scherk's Theorem, and Schnirelmann Density

Public umbrella module re-exporting inverse additive combinatorics and sumset density bounds proved
via purely elementary group-theoretic and `ℕ`-combinatorial arguments (with zero `Real` or
`Complex` imports):

## Main definitions

* `Cslib.Combinatorics.Additive.sumsetStabilizer`: computable `Finset` stabilizer
  `{g ∈ S - S | ∀ s ∈ S, g + s ∈ S}` (`KneserVosperAndMannSchnirelmann.Kneser`).
* `Cslib.Combinatorics.Additive.IsFinsetAP`: predicate that `A : Finset G` is an arithmetic
  progression `{a₀ + i • d | i < #A}` (`KneserVosperAndMannSchnirelmann.Vosper`).

## Main results

* `Cslib.Combinatorics.Additive.mem_sumsetStabilizer_iff`,
  `Cslib.Combinatorics.Additive.mem_sumsetStabilizer_iff_mem_addActionStabilizer`,
  `Cslib.Combinatorics.Additive.sumsetStabilizer_add_eq`: stabilizer membership, equivalence with
  `AddAction.stabilizer G S`, invariance, and Lagrange divisibility (`Kneser`).
* `Cslib.Combinatorics.Additive.kneser_add_le`,
  `Cslib.Combinatorics.Additive.kneser_card_add_le`,
  `Cslib.Combinatorics.Additive.two_le_card_sumsetStabilizer_of_lt`,
  `Cslib.Combinatorics.Additive.kneser_sum_finset_le`: binary and `k`-fold Kneser addition theorems
  over every abelian group (`Kneser`).
* `Cslib.Combinatorics.Additive.exists_kneser_coset_ap_eq_zmod`,
  `Cslib.Combinatorics.Additive.exists_nonabelian_twoSided_kneser_failure_perm3`,
  `Cslib.Combinatorics.Additive.exists_nonabelian_left_right_kneser_failure_perm4`: coset-AP
  sharpness in `ZMod (q * d)` and non-abelian `S₃` / `S₄` counterexamples (`KneserSharpness`).
* `Cslib.Combinatorics.Additive.card_add_of_isFinsetAP_zmod`,
  `Cslib.Combinatorics.Additive.vosper_card_add_eq_pred_iff`,
  `Cslib.Combinatorics.Additive.vosper_zmod_iff`,
  `Cslib.Combinatorics.Additive.exists_vosper_pred_non_ap_zmod`: Vosper's complete inverse
  Cauchy–Davenport characterizations and `p ≥ 7` sharpness (`Vosper`).
* `Cslib.Combinatorics.Additive.scherk_card_add_le_of_unique_add`: Scherk's unique-sum bound
  (`Scherk`).
* `Cslib.Combinatorics.Additive.dyson_mann_schnirelmann_unified`,
  `Cslib.Combinatorics.Additive.mann_schnirelmann_density`,
  `Cslib.Combinatorics.Additive.mann_schnirelmann_kFold_and_cover`,
  `Cslib.Combinatorics.Additive.exists_mann_schnirelmann_periodic_exact`: Dyson–Mann and Mann
  Schnirelmann density bounds, finite additive-basis cover, and periodic sharpness
  (`MannSchnirelmann`).

## References

* M. Kneser, *Abschätzung der asymptotischen Dichte von Summenmengen*, Math. Z. 58 (1953),
  459–484, and *Ein Satz über abelsche Gruppen mit Anwendungen auf die Geometrie der Zahlen*,
  Math. Z. 61 (1955), 429–434.
* M. DeVos, *A short proof of Kneser's addition theorem for abelian groups*, in *Combinatorial and
  Additive Number Theory — CANT 2011 and 2012*, Springer Proc. Math. Stat. **101** (2014), 39–41
  (arXiv:1303.3539, DOI `10.1007/978-1-4939-1601-6_3`).
* A. G. Vosper, *The critical pairs of subsets of a group of prime order*, J. London Math. Soc.
  31 (1956), 200–205 (addendum pp. 280–282).
* P. Scherk, *Distinct elements in a set of sums*, Amer. Math. Monthly 62 (1955), 46–47.
* H. B. Mann, *A proof of the fundamental theorem on the density of sums of sets of positive
  integers*, Ann. of Math. (2) 43 (1942), 523–527.
* F. J. Dyson, *A theorem on the densities of sets of integers*, J. London Math. Soc. 20 (1945),
  8–14.
-/

assert_not_exists Real
