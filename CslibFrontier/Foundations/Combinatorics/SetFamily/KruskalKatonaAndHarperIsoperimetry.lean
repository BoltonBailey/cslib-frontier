/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry.CubeEdge
public import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry.HarperVertex
public import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry.KruskalKatona
public import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry.LYMSperner

/-!
# LYM–Sperner Equality, Kruskal–Katona Simplicial Shadows, and Harper Cube Isoperimetry

Umbrella module re-exporting the strictly zero-`Real`, zero-`Complex`, zero-`ℚ`, completely
computable (`0 noncomputable` public declarations) development of extremal set-family shadow and
discrete hypercube isoperimetric theorems over `Fin n`:

* `LYMSperner`: division-free factorial Lubell–Yamamoto–Meshalkin inequality
  (`lym_factorial_sum_le`), full-layer equality characterization (`lym_factorial_sum_eq_iff`), and
  Sperner's exact even/odd middle-layer equality characterization
  (`sperner_antichain_card_eq_iff`).
* `KruskalKatona`: computable colex initial segments (`colexInitSeg`), unique `k`-binomial cascades
  (`binomCascade`, `IsBinomCascade`, `existsUnique_isBinomCascade`), exact shadow operators
  (`cascadeShadow`, `cascadeIterShadow`, `shadow_colexInitSeg_eq`), numerical Kruskal–Katona bounds
  (`kruskal_katona_shadow`, `kruskal_katona_shadow_iterate`), Lovász's unrestricted integer-binomial
  bound (`lovasz_choose_le_shadow_iterate`), and fixed-`n` / unbounded-ground-set `f`-vector
  characterizations (`kruskal_katona_fVector_fin_iff`, `kruskal_katona_fVector_exists_iff`).
* `CubeEdge`: Harper–Lindsey–Bernstein–Hart hypercube edge isoperimetry
  (`cubeEdge_handshake_and_binaryCubeSeg`, `harper_cube_edge_isoperimetry`,
  `harper_subcube_edgeBoundary_bound`).
* `HarperVertex`: Harper's discrete hypercube vertex isoperimetry (`HarperLT`, `harperVertexSeg`,
  `harperVertexSeg_card_and_ball1_formula`, `harper_cube_vertex_isoperimetry`,
  `harper_cubeClosedBall_and_hammingBall`).

Scope note: `Mathlib.InformationTheory.Hamming`,
`CslibFrontier/Foundations/Data/BitString/Weight.lean`, and
`CslibFrontier/Foundations/Data/BitString/Flip.lean` transitively import `Real` or `ℚ`, so this
development defines elementary pure-`ℕ` cube primitives (`flipCubeBit`, `cubeWeight`,
`cubeHammingDist`, `natPopcount`) while reusing zero-`Real`/zero-`ℚ` `IsAntichain`, `IsLowerSet`,
`Finset.shadow`, `toColex`, and `Finset.kruskal_katona` directly from Mathlib.
-/

assert_not_exists Real
assert_not_exists Complex
