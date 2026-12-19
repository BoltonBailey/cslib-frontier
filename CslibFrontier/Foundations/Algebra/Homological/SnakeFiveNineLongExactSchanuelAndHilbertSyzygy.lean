/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.DiagramChasing
public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.ChainComplex
public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.Schanuel
public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.Koszul
public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.HilbertSyzygy
public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.HilbertSharpness

/-!
# Diagram-Chasing Lemmas, Long Exact Homology, Schanuel, Koszul, and Hilbert's Syzygy Theorem

Barrel module re-exporting zero-`Real`, zero-`Complex`, and zero-`CategoryTheory` module-level
homological algebra over arbitrary rings `R` (including noncommutative rings) and polynomial rings
over arbitrary fields `K`:

1. `DiagramChasing`: short exact sequences (`IsShortExact`), sharp Four Lemmas
   (`four_lemma_injective`, `four_lemma_surjective`), Five Lemma (`five_lemma_bijective`), all
   three directions of the Nine (`3 × 3`) Lemma (`nine_lemma_three_by_three`), and the full 6-term
   Snake Lemma (`snakeKerMap`, `snakeCokerMap`, `snakeDelta`, `snakeDelta_eq_mkQ`,
   `snake_lemma_exact`).
2. `ChainComplex`: nonnegatively graded `R`-module chain complexes (`ModChainComplex`,
   `homologyMod`, `ChainComplexHom`, `homologyMap`), chain homotopy invariance
   (`homologyMap_functorial_and_homotopic`), Long Exact Sequence in Homology (`connectingHom`,
   `connectingHom_mk_eq`, `long_exact_homology_sequence`), and Euler–Poincaré characteristic
   conservation (`euler_poincare_characteristic`).
3. `Schanuel`: short and iterated long Schanuel projective-syzygy invariance (`schanuel_lemma`,
   `FiniteProjSyzygyChain`, `long_schanuel_and_proj_invariance`).
4. `Koszul`: exterior Koszul complex (`KoszulSimplex`, `koszulInsertSign`, `koszulDiff`,
   `koszulDiff_comp_koszulDiff`, `koszulComplex`), degree-`0` homology and ideal annihilation
   (`koszulComplex_rank_and_homology_zero`), and regular-sequence acyclicity
   (`koszul_acyclic_of_isWeaklyRegular`).
5. `HilbertSyzygy`: finite free and projective resolutions (`FiniteFreeResolution`,
   `FiniteProjResolution`) and Hilbert's Syzygy Theorem via Schreyer's module Gröbner syzygy
   theorem (`hilbert_syzygy_theorem`).
6. `HilbertSharpness`: exact `r = n` Koszul–Schanuel sharpness (`hilbert_syzygy_sharpness`).

## References

* D. Hilbert, *Ueber die Theorie der algebraischen Formen*, *Math. Ann.* 36 (1890), 473–534
* J.-L. Koszul, *Homologie et cohomologie des algèbres de Lie*, *Bull. Soc. Math. France* 78
  (1950), 65–127
* H. Cartan, S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956
* S. Mac Lane, *Homology*, Springer, 1963
* I. Kaplansky, *Fields and Rings*, University of Chicago Press, 1969 (Schanuel's Lemma, 1958)
* F.-O. Schreyer, *Die Berechnung von Syzygien mit dem verallgemeinerten Weierstrass'schen
  Divisionssatz*, Diplomarbeit, Universität Hamburg, 1980
-/

assert_not_exists Real
assert_not_exists Complex
