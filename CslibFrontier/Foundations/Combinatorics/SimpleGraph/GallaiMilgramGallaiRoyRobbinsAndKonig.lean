/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.GallaiKonig
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.GallaiMilgram
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.GallaiRoy
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.KonigBirkhoff
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.Robbins

/-!
# Gallai–Milgram Path Covers, Gallai–Roy Orientations, Robbins's Theorem, and Kőnig–Birkhoff

Umbrella module re-exporting five classical pure-combinatorics min-max developments under
`Cslib.Combinatorics.GallaiMilgramRobbins`, strictly without `Real` or `Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) and with all newly introduced public
definitions computable:

* `GallaiMilgram`: Gallai–Milgram directed path-cover theorem
  (`gallai_milgram_exists_subinit_cover`, `gallai_milgram_minDirPathCover_le`), Dilworth's
  transitive equality (`gallai_milgram_dilworth_eq`), and Rédei's tournament Hamiltonian path
  theorem (`redei_hamiltonian_path_of_gallai_milgram`).
* `GallaiRoy`: Gallai–Roy–Hasse–Vitaver chromatic–longest-path min-max theorem
  (`gallai_roy_colorable_maxDirPathVertices`, `gallai_roy_colorable_iff_exists_orientation`).
* `Robbins`: Robbins's strong orientation theorem (`robbins_strong_orientation_iff`).
* `GallaiKonig`: Gallai's twin identities (`gallai_indepNum_add_vertexCoverNum`,
  `gallai_maxMatch_add_minEdgeCoverCard`), Kőnig–Egerváry bipartite duality
  (`konig_egervary_bipartite_duality`), and Kőnig's `Δ`-edge-coloring theorem
  (`konig_bipartite_edgeColorable_and_index`).
* `KonigBirkhoff`: Kőnig–Frobenius–Birkhoff exact `k`-regular `ℕ`-matrix decomposition into
  permutation matrices (`konig_birkhoff_permNatMatrix_sum_iff`).

## References

* T. Gallai and A. N. Milgram, *Verallgemeinerung eines graphentheoretischen Satzes von Rédei*,
  Acta Sci. Math. (Szeged) **21** (1960), 181–186.
* R. P. Dilworth, *A decomposition theorem for partially ordered sets*, Ann. of Math. **51**
  (1950), 161–166.
* L. Rédei, *Ein kombinatorischer Satz*, Acta Litt. Sci. Szeged **7** (1934), 39–43.
* L. M. Vitaver (1962); M. Hasse (1965); B. Roy (1967); T. Gallai (1968), chromatic number and
  longest directed paths in orientations.
* H. E. Robbins, *A theorem on graphs, with an application to a problem of traffic control*,
  Amer. Math. Monthly **46** (1939), 281–283.
* T. Gallai, *Über extreme Punkt- und Kantenmengen*, Ann. Univ. Sci. Budapest. Eötvös Sect. Math.
  **2** (1959), 133–138.
* D. Kőnig (1916, 1931); J. Egerváry (1931); G. Frobenius (1912); G. Birkhoff (1946).
-/

assert_not_exists Real
assert_not_exists Complex
