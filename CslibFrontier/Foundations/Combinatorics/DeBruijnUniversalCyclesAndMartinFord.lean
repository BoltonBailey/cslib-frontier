/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Basic
public import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Arborescence
public import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.UniversalCycles
public import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.MartinFord

/-!
# De Bruijn Universal Cycles and Martin–Ford's Lex-Smallest Sequence

Umbrella module re-exporting the computable exact integer and natural-number formalization of
Flye Sainte-Marie–de Bruijn digraphs, spanning in-arborescences, universal-cycle counts, and the
Martin–Ford lexicographically smallest cyclic de Bruijn sequence:

* `DeBruijnUniversalCyclesAndMartinFord.Basic`: cyclic windows (`cyclicWindow`), cyclic and
  zero-anchored de Bruijn predicates (`IsCyclicDeBruijnSeq`, `IsZeroAnchoredDeBruijnSeq`) with
  decidability, big-endian base-`k` encoding (`finWordBaseEquiv`, `finWordBaseEquiv_zero`),
  `isCyclicDeBruijnSeq_iff_existsUnique_window`, finite multi-arc digraphs (`FinWordDigraph`,
  `wordOutDeg`, `wordInDeg`), converging in-arborescences (`wordArbParent`,
  `DeBruijnInArborescence`), and `deBruijnDigraph`.
* `DeBruijnUniversalCyclesAndMartinFord.Arborescence`: `k`-regularity (`deBruijnDigraph_regular`),
  adjacency power law `A ^ (n - 1) = J` (`deBruijnDigraph_arcMatrix_pow`), bridge
  `deBruijnInArbEquivMultidigraph` to `Cslib.Multidigraph.IsInArborescence`, and the exact
  spanning in-arborescence count `k ^ (k ^ (n - 1) - n)` (`deBruijnDigraph_inArbCount`,
  `deBruijnDigraph_natCard_isInArborescence`).
* `DeBruijnUniversalCyclesAndMartinFord.UniversalCycles`: Flye Sainte-Marie–de Bruijn exact
  zero-anchored (`card_isZeroAnchoredDeBruijnSeq`) and unanchored (`card_isCyclicDeBruijnSeq`)
  cyclic de Bruijn sequence counts via `Cslib.Multidigraph.natCard_isEulerianCircuit`.
* `DeBruijnUniversalCyclesAndMartinFord.MartinFord`: computable rotor construction
  `martinFordDeBruijn` and its zero-anchoring and strict lexicographic minimality
  (`martinFordDeBruijn_is_lex_smallest`).

## References

* C. Flye Sainte-Marie, *Solution to question nr. 48*, L'Intermédiaire des Mathématiciens 1
  (1894).
* M. H. Martin, *A problem in arrangements*, Bull. Amer. Math. Soc. 40 (1934).
* N. G. de Bruijn, *A combinatorial problem*, Indag. Math. 8 (1946).
* T. van Aardenne-Ehrenfest and N. G. de Bruijn, *Circuits and trees in oriented linear graphs*,
  Simon Stevin 28 (1951).
* L. R. Ford Jr., *A cyclic arrangement of m-tuples*, Report P-922, RAND Corporation (1957).
-/

assert_not_exists Real
assert_not_exists Complex
