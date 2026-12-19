/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.FareySequencesSternBrocotCalkinWilfAndLambekMoser.CalkinWilf
public import CslibFrontier.Foundations.NumberTheory.FareySequencesSternBrocotCalkinWilfAndLambekMoser.Farey
public import CslibFrontier.Foundations.NumberTheory.FareySequencesSternBrocotCalkinWilfAndLambekMoser.LambekMoser
public import CslibFrontier.Foundations.NumberTheory.FareySequencesSternBrocotCalkinWilfAndLambekMoser.SternBrocot

/-!
# Farey Sequences, Ford Circles, Stern–Brocot, Calkin–Wilf, and Lambek–Moser / Beatty / Wythoff

Umbrella re-export module for the strictly computable (`0 noncomputable`), zero-`Real`, and
zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`) Diophantine,
tree-enumeration, and complementary-sequence number theory over `ℕ`, `ℤ`, and `ℚ` (historical
paper years are noted below; exact paper locators not verified offline):

* `Farey`: computable sorted Farey sequence `fareyList n` of order `n ≥ 1`, exact cardinality
  `1 + ∑_{k = 1}^n φ(k)`, A.-L. Cauchy's 1816 proof of J. Farey's 1816 two-way unimodular
  neighbor theorem (`iff`) and consecutive-triple mediant law, L. R. Ford's 1938 zero-`Real`
  horocycle disjointness inequality and unimodular tangency equivalence (`iff`), and P. G. L.
  Dirichlet's 1842 coprime `1 / (N + 1)` rational approximation theorem for `x : ℚ`.
* `SternBrocot`: computable `SL_2(ℕ)` path matrices `sternBrocotMat`, explicit computable bijection
  `sternBrocotEquiv : List Bool ≃ PosRat` of M. A. Stern (1858) and A. Brocot (1861), and its
  exact binary-tree in-order isomorphism.
* `CalkinWilf`: Stern's diatomic `sternFusc` sequence, consecutive coprimality, exact hyperbinary
  representation count `|HyperbinaryRep n| = sternFusc (n + 1)`, N. Calkin and H. S. Wilf's 2000
  computable bijection `calkinWilfEquiv : ℕ ≃ PosRat`, and M. Newman's 2003 one-step closed
  recurrence `q ↦ (2 ⌊q⌋ + 1 - q)⁻¹` enumerating every positive rational without repetition.
* `LambekMoser`: computable Galois adjoints `lambekDual` and `lambekUnboundedDual`, J. Lambek and
  L. Moser's 1954 exact partition, counting, and involution theorems, zero-`Real` Lord Rayleigh
  (1894) and S. Beatty (1926) partitions for every non-square `D ≥ 2` (with explicit
  `(√2, 2 + √2)` and `(√3, (3 + √3) / 2)` theorems), and W. A. Wythoff's 1907 golden pair
  `a_n = (n + Nat.sqrt (5 * n ^ 2)) / 2`, `b_n = a_n + n` with exact disjoint partition and
  minimum-excluded (`mex`) characterization.

## Main results

* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.fareyList_sorted_mem_and_card`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.cauchy_farey_neighbor_iff`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.farey_mediant_law`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.ford_circle_disjoint_and_tangent_iff`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.dirichlet_farey_rational_approx`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotMat_unimodular_and_coprime`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotEquiv_reduced_and_inorder_iff`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternFusc_recurrence_and_coprime`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternFusc_eq_card_hyperbinaryRep`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.calkinWilf_and_newman_next_spec`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambek_moser_unbounded_involution_and_partition`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambek_moser_partition`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beatty_rayleigh_nonsquare_partition`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beatty_rayleigh_sqrt2_and_sqrt3`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.wythoff_golden_pair_partition_and_mex`
-/

public section

assert_not_exists Real
assert_not_exists Complex
