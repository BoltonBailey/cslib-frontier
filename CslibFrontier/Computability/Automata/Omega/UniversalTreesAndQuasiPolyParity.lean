/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.Basic
public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.JLTree
public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.LowerBound
public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.ValueIter
public import CslibFrontier.Init

/-!
# Universal Trees, Quasipolynomial Value Iteration, and the Tight Universal-Tree Pincer

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the quasipolynomial parity-game breakthrough ([CaludeJainKhoussainovLiStephan2017],
[JurdzinskiLazic2017]) and the matching universal-tree lower bound
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]).

## Module structure

* `CslibFrontier.Computability.Automata.Omega.UniversalTrees.Basic`: uniform-depth ordered rooted
  trees (`OrdTree`, `OrdTree.WellTrimmed`, `OrdTree.leaves`), ordered and unordered embeddings
  (`OrdTree.Embeds`, `OrdTree.UnorderedEmbeds`), `(n, h)`-universality (`IsUniversalTree`,
  `IsUnorderedUniversalTree`), and `leafCount_le_of_unorderedEmbeds`.
* `CslibFrontier.Computability.Automata.Omega.UniversalTrees.JLTree`: Jurdziński–Lazić balanced
  succinct universal tree (`jlTree`), universality (`jlTree_isUniversalTree`), sharp binomial leaf
  bound (`jlTree_leafCount_le_choose`), and quasipolynomial / logarithmic-priority bounds
  (`jlTree_leafCount_quasipoly_and_logPoly`).
* `CslibFrontier.Computability.Automata.Omega.UniversalTrees.LowerBound`: Czerwiński et al.
  recursive lower bound (`universalTreeLB`, `universalTreeLB_le_leafCount`), canonical minimal
  unordered universal tree (`unorderedUnivTree`, `unorderedUnivTree_isUniversal_and_exact`), and
  two-sided binomial pincer and superpolynomial barrier (`universalTree_tight_quasipoly_pincer`).
* `CslibFrontier.Computability.Automata.Omega.UniversalTrees.ValueIter`: universal-tree progress
  measures (`TreeMeasure`, `ParityGame.IsTreeProgressMeasure`), completeness
  (`ParityGame.mem_winEven_iff_treeProgressMeasure`), deterministic value iteration
  (`ParityGame.treeValueIter`, `ParityGame.treeValueIter_correct_and_edgeWork`), and the
  quasipolynomial solver bound (`ParityGame.quasiPoly_solver_bound`).

## Main definitions

* `Cslib.Automata.Omega.OrdTree`, `Cslib.Automata.Omega.OrdTree.leafCount`,
  `Cslib.Automata.Omega.OrdTree.WellTrimmed`, `Cslib.Automata.Omega.OrdTree.leaves`:
  uniform-depth finite ordered rooted trees and their reverse-lex leaf lists.
* `Cslib.Automata.Omega.OrdTree.Embeds`, `Cslib.Automata.Omega.OrdTree.UnorderedEmbeds`,
  `Cslib.Automata.Omega.IsUniversalTree`, `Cslib.Automata.Omega.IsUnorderedUniversalTree`:
  ordered and unordered tree embeddings and `(n, h)`-universality predicates.
* `Cslib.Automata.Omega.TreeMeasure`, `Cslib.Automata.Omega.ParityGame.IsTreeProgressMeasure`,
  `Cslib.Automata.Omega.ParityGame.treeValueIter`: universal-tree progress measures and
  deterministic choice-free monotone value iteration.
* `Cslib.Automata.Omega.jlTree`, `Cslib.Automata.Omega.universalTreeLB`,
  `Cslib.Automata.Omega.unorderedUnivTree`: Jurdziński–Lazić balanced succinct universal trees,
  Czerwiński et al. recursive lower bound, and canonical minimal unordered universal trees.

## Main results

* `Cslib.Automata.Omega.ParityGame.mem_winEven_iff_treeProgressMeasure`: completeness of
  universal-tree progress measures.
* `Cslib.Automata.Omega.ParityGame.treeValueIter_correct_and_edgeWork`: correctness and
  lifted-vertex out-degree sum bound for `ParityGame.treeValueIter`.
* `Cslib.Automata.Omega.jlTree_isUniversalTree`, `Cslib.Automata.Omega.jlTree_leafCount_le_choose`,
  `Cslib.Automata.Omega.jlTree_leafCount_quasipoly_and_logPoly`,
  `Cslib.Automata.Omega.ParityGame.quasiPoly_solver_bound`: Jurdziński–Lazić succinct tree bounds
  and quasipolynomial lift-trace solver bound.
* `Cslib.Automata.Omega.universalTreeLB_le_leafCount`,
  `Cslib.Automata.Omega.unorderedUnivTree_isUniversal_and_exact`,
  `Cslib.Automata.Omega.universalTree_tight_quasipoly_pincer`: Czerwiński et al. matching
  unordered lower bound, sharpness, and superpolynomial barrier.

## References

* [CaludeJainKhoussainovLiStephan2017]
* [JurdzinskiLazic2017]
* [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]
* [Jurdzinski2000]
-/

assert_not_exists Real
assert_not_exists Complex
