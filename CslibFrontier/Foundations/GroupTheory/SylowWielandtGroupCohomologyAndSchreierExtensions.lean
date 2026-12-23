/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.GroupTheory.SylowWielandtGroupCohomologyAndSchreierExtensions.WielandtSylow
public import CslibFrontier.Foundations.GroupTheory.SylowWielandtGroupCohomologyAndSchreierExtensions.CohomologyH1
public import CslibFrontier.Foundations.GroupTheory.SylowWielandtGroupCohomologyAndSchreierExtensions.SchreierExtensions
public import CslibFrontier.Foundations.GroupTheory.SylowWielandtGroupCohomologyAndSchreierExtensions.CyclicAndSchurH2

/-!
# Wielandt Binomials, Computable Sylow Enumeration, Group Cohomology, and Schreier Extensions

Barrel module re-exporting the zero-`Real`, zero-`Complex`, zero-`CategoryTheory`, and
zero-`noncomputable` development of Wielandt binomials, computable Sylow enumeration, low-degree
group cohomology, and Schreier extensions:

1. `WielandtSylow`: computable `p`-adic valuation (`maxPrimePowExp`,
   `maxPrimePowExp_eq_factorization`), Wielandt's (1959) binomial lemma
   (`wielandt_choose_prime_pow_not_dvd`, `wielandt_choose_prime_pow_not_dvd_prime`), computable
   Sylow enumeration (`IsSubgrpCarrierFinset`, `sylowFinsets`, `sylowCount`,
   `mem_sylowFinsets_iff_exists_sylow`, `sylowCount_eq_card_sylow`,
   `sylowCount_eq_one_iff_normal`), and Burnside–Sylow `p * q` / `p ^ 2 * q` structure
   (`isCyclic_of_card_eq_prime_mul_prime`, `exists_normal_sylow_of_card_pq_or_p2q`,
   `not_isSimpleGroup_of_card_pq_or_p2q`).
2. `CohomologyH1`: `H^0, H^1` on `ρ : G →* AddMonoid.End A` (`gmodInvariants`, `CrossedHom1`,
   `principalDeriv1`, `IsCoboundary1`, `IsCohomologous1`, `H1Vanishes`, `CrossedHom1.map_one`,
   `isCohomologous1_equivalence`) and E. Noether's (1933) multiplicative and all-characteristic
   additive Theorem 90 (`fieldUnitsAction`, `fieldAddAction`, `noether_H1_units_vanishes`,
   `exists_trace_eq_one_of_injective_ringAut`, `noether_H1_additive_vanishes`).
3. `SchreierExtensions`: normalized `2`-cocycles (`TwoCocycle`, `coboundary2`, `IsCoboundary2`,
   `IsCohomologous2`, `H2Vanishes`, `isCohomologous2_equivalence`), O. Schreier's (1926)
   factor-set extensions (`SchreierExt`, `schreierInl`, `schreierProj`, `schreierInl_injective`,
   `schreierProj_surjective`, `ker_schreierProj_eq_range_schreierInl`, `schreierExt_conj_inl`,
   `schreierExt_iso_iff_isCohomologous2`, `exists_schreierExt_iso_of_extension`,
   `isCohomologous2_zero_iff_exists_section`), and Maschke–Schur `|G|`-annihilation and coprime
   vanishing / splitting (`isCoboundary1_card_smul`, `isCoboundary2_card_smul`,
   `h1Vanishes_of_coprime_card`, `h2Vanishes_of_coprime_card`,
   `exists_section_schreierExt_of_coprime_card`).
4. `CyclicAndSchurH2`: explicit cyclic `H^2(ZMod n, A) ≃ A^G / N(A)` (`cyclicStdCocycle`,
   `exists_isCohomologous2_cyclicStdCocycle`, `isCoboundary2_cyclicStdCocycle_iff`) and explicit
   `D_8`/`Q_8` central `2`-cocycles over `V_4` (`schurCocycleD8`, `schurCocycleQ8`,
   `not_isCoboundary2_schurCocycleD8`, `not_isCoboundary2_schurCocycleQ8`,
   `not_isCohomologous2_schurCocycleD8_schurCocycleQ8`, `schurExtD8MulEquiv`,
   `schurExtQ8MulEquiv`, `not_nonempty_mulEquiv_schurExtD8_schurExtQ8`).

## References

* H. Wielandt, *Ein Beweis für die Existenz der Sylowgruppen*, Arch. Math. 10 (1959), 401–402
  (locator not verified offline).
* I. Schur, *Über die Darstellung der endlichen Gruppen durch gebrochene lineare Substitutionen*,
  J. Reine Angew. Math. 127 (1904), 20-50 (§§1-3 Multiplikator and Darstellungsgruppen pp. 24-38;
  §5 Satz XI p. 50 cyclic groups closed; applications to special classes of groups and counting
  non-isomorphic representation groups deferred to a later paper, pp. 23 and 38, third footnote).
* O. Schreier, *Über die Erweiterung von Gruppen I*, Monatsh. Math. Phys. 34 (1926), 165–180
  (locator not verified offline).
* E. Noether, *Der Hauptgeschlechtssatz für relativ-galoissche Zahlkörper*, Math. Ann. 108 (1933),
  411–419 (locator not verified offline).
* S. Eilenberg and S. Mac Lane, *Cohomology theory in abstract groups I*, Ann. of Math. 48 (1947),
  51–78 (locator not verified offline).
-/

assert_not_exists Real
assert_not_exists Complex
