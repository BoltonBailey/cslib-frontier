/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei.CaroWei
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei.DegreeMajorization
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei.ErdosStoneSimonovits
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei.MoonMoser
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei.WengerGraph

/-!
# Caro–Wei, Erdős degree majorization, Moon–Moser, Erdős–Stone–Simonovits, and Wenger graphs

Umbrella re-export module for strictly zero-`Real`, zero-`Complex`, zero-probability pure-Mathlib
formalizations of five cornerstone results of extremal graph theory:

* `CaroWei`: computable `maxIndepCard` / `maxCliqueCard` bridged to Mathlib's `SimpleGraph.indepNum`
  and `SimpleGraph.cliqueNum`, together with Caro (1979) and Wei's (1981) rational bounds and
  exact equality `iff` characterizations.
* `DegreeMajorization`: P. Erdős's (1970) vertexwise degree-majorization lemma with degree-equality
  rigidity against complete `r`-partite graphs.
* `MoonMoser`: J. W. Moon and L. Moser's (1965) sharp all-`n` `moonMoserBound n` maximal-clique and
  maximal-independent-set bounds (equal to `3 ^ (n / 3)` when `3 ∣ n`, attaining `4` at `n = 4`),
  all-`n` attainment, `n = 3 * k` uniqueness `iff`, and `n = 4` non-uniqueness.
* `ErdosStoneSimonovits`: P. Erdős and A. H. Stone's (1946) quantitative pure-`ℚ` blowup theorem
  with explicit computable threshold `erdosStoneThreshold r t ε` and P. Erdős and M. Simonovits's
  (1966) chromatic Turán density pincer.
* `WengerGraph`: R. Wenger's (1991) explicit algebraic bipartite `q`-regular graph `H₂(F)` of exact
  girth `8` (`|V| = 2 q^3`, `|E| = q^4` over finite fields).

## Main definitions

* `Cslib.SimpleGraph.ErdosStoneMoonMoser.maxIndepCard`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.maxCliqueCard`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.moonMoserBound`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.maximalCliquesFinset`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.maximalIndepFinset`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.moonMoserPart`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.moonMoserExtremalGraph`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.moonMoserIndepGraph`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.erdosStoneMinDegThreshold`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.erdosStoneThreshold`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.wengerC6Graph`.

## Main results

* `Cslib.SimpleGraph.ErdosStoneMoonMoser.maxIndepCard_and_maxCliqueCard_spec`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.maxIndepCard_eq_indepNum`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.maxCliqueCard_eq_cliqueNum`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.caro_wei_le_maxIndepCard`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.caro_wei_le_maxCliqueCard`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.caro_wei_eq_maxIndepCard_iff`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.caro_wei_eq_maxCliqueCard_iff`.
* `Cslib.SimpleGraph.ErdosStoneMoonMoser.erdos_degree_majorization`.
* `Cslib.SimpleGraph.ErdosStoneMoonMoser.mem_maximalCliquesFinset_iff`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.mem_maximalIndepFinset_iff`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.card_maximalCliquesFinset_le`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.card_maximalIndepFinset_le`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.card_maximalCliquesFinset_extremal`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.card_maximalCliquesFinset_eq_iff_iso`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.exists_noniso_moonMoser_four`.
* `Cslib.SimpleGraph.ErdosStoneMoonMoser.one_le_erdosStoneThreshold`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.erdos_stone_quantitative`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.erdos_simonovits_chromatic_pincer`.
* `Cslib.SimpleGraph.ErdosStoneMoonMoser.wengerC6Graph_card_deg_and_edges`,
  `Cslib.SimpleGraph.ErdosStoneMoonMoser.wengerC6Graph_bipartite_and_exact_girth_eight`.

## References

* P. Erdős and A. H. Stone, *On the structure of linear graphs*, Bull. Amer. Math. Soc. 52, 1946.
* J. W. Moon and L. Moser, *On cliques in graphs*, Israel J. Math. 3, 1965.
* P. Erdős and M. Simonovits, *A limit theorem in graph theory*, Studia Sci. Math. Hungar. 1, 1966.
* P. Erdős, *On the graph theorem of Turán*, Mat. Lapok 21, 1970.
* Y. Caro, *New results on the independence number*, Tech. Report, Tel-Aviv Univ., 1979, and
  V. K. Wei, *A lower bound on the stability number of a simple graph*, Bell Labs Tech. Memo., 1981.
* R. Wenger, *Extremal graphs with no `C^4`'s, `C^6`'s, or `C^{10}`'s*, J. Combin. Theory Ser. B
  52:113–116, 1991, and F. Lazebnik, V. A. Ustimenko, and A. J. Woldar, *A new series of dense
  graphs of high girth*, Bull. Amer. Math. Soc. 32:73–79, 1995.
-/

assert_not_exists Real
assert_not_exists Complex
