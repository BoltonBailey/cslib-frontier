/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Partition.Finpartition

/-!
# Core Definitions for Pure-`ℤ` Matroid Weight Optimality and Finite-Graph Arboricity

Pure-`Foundations` public definitions and basic properties shared across the
`NashWilliamsAndRadoTransversal` development ([Frank1981]; [NashWilliams1961]; [NashWilliams1964];
[Tutte1961]):

* `IsWeightOpt`, `IsCardWeightOpt`, and `maxIndepWeight` (with its three basic characterization
  lemmas `maxIndepWeight_le_iff`, `sum_le_maxIndepWeight`, `maxIndepWeight_eq_of_isWeightOpt`).
* `partitionCrossEdges`, `inducedEdgeFinset`, and `graphArboricity`.

## Main definitions

* `Cslib.Combinatorics.MatroidDuality.IsWeightOpt`,
  `Cslib.Combinatorics.MatroidDuality.IsCardWeightOpt`,
  `Cslib.Combinatorics.MatroidDuality.maxIndepWeight`: `ℤ`-weight optimality predicates and
  maximum independent-set weight.
* `Cslib.Combinatorics.MatroidDuality.partitionCrossEdges`: cross-partition edges of `G`.
* `Cslib.Combinatorics.MatroidDuality.inducedEdgeFinset`: edges of `G` with both endpoints in `S`.
* `Cslib.Combinatorics.MatroidDuality.graphArboricity`: computable exact arboricity of `G`.

## Main results

* `Cslib.Combinatorics.MatroidDuality.maxIndepWeight_le_iff`,
  `Cslib.Combinatorics.MatroidDuality.sum_le_maxIndepWeight`,
  `Cslib.Combinatorics.MatroidDuality.maxIndepWeight_eq_of_isWeightOpt`: basic properties of
  `maxIndepWeight`.

## References

* [A. Frank, *A Weighted Matroid Intersection Algorithm*][Frank1981] (*J. Algorithms* 2(4), 1981,
  pp. 328–336)
* [C. St. J. A. Nash-Williams, *Edge-Disjoint Spanning Trees of Finite Graphs*][NashWilliams1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 445–450)
* [C. St. J. A. Nash-Williams, *Decomposition of Finite Graphs into Forests*][NashWilliams1964]
  (*J. London Math. Soc.* s1-39(1), 1964, p. 12)
* [W. T. Tutte, *On the Problem of Decomposing a Graph into n Connected Factors*][Tutte1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 221–230)
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.MatroidDuality

open scoped BigOperators

universe u

/-! ### Weight optimality predicates and `maxIndepWeight` -/

/-- `I` maximizes `∑ e ∈ J, w e` over all finite `M`-independent subsets `J : Finset E`. -/
@[expose] def IsWeightOpt {E : Type u} (M : Matroid E) (w : E → ℤ) (I : Finset E) : Prop :=
  M.Indep (I : Set E) ∧ ∀ J : Finset E, M.Indep (J : Set E) → ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e

/-- `I` maximizes `∑ e ∈ J, w e` over all `k`-element `M`-independent subsets `J : Finset E`. -/
@[expose] def IsCardWeightOpt {E : Type u} (M : Matroid E) (w : E → ℤ) (k : ℕ)
    (I : Finset E) : Prop :=
  M.Indep (I : Set E) ∧ I.card = k ∧
    ∀ J : Finset E, M.Indep (J : Set E) → J.card = k → ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e

/-- Maximum `w`-weight `max_{J ∈ ℐ(M)} ∑_{e ∈ J} w e` of a finite matroid `M` (attained by at
least `∅`, so `≥ 0`). -/
noncomputable def maxIndepWeight {E : Type u} (M : Matroid E) [M.Finite] (w : E → ℤ) : ℤ :=
  letI : DecidablePred fun J : Finset E => M.Indep (J : Set E) := Classical.decPred _
  (M.ground_finite.toFinset.powerset.filter fun J : Finset E => M.Indep (J : Set E)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      (Finset.coe_empty (α := E)).symm ▸ M.empty_indep⟩⟩
    fun J => ∑ e ∈ J, w e

/-- `maxIndepWeight M w` is at most `c` iff every `M`-independent `Finset` has `w`-weight at most
`c`. -/
theorem maxIndepWeight_le_iff {E : Type u} {M : Matroid E} [M.Finite] {w : E → ℤ} {c : ℤ} :
    maxIndepWeight M w ≤ c ↔ ∀ J : Finset E, M.Indep (J : Set E) → ∑ e ∈ J, w e ≤ c := by
  let _ : DecidablePred fun J : Finset E => M.Indep (J : Set E) := Classical.decPred _
  dsimp only [maxIndepWeight]
  refine Finset.sup'_le_iff _ _ |>.trans ⟨fun h J hJ => ?_, fun h J hJ => ?_⟩
  · exact h J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he =>
      M.ground_finite.mem_toFinset.mpr (hJ.subset_ground he), hJ⟩)
  · exact h J (Finset.mem_filter.mp hJ).2

/-- Every `M`-independent `Finset` has `w`-weight at most `maxIndepWeight M w`. -/
theorem sum_le_maxIndepWeight {E : Type u} {M : Matroid E} [M.Finite] (w : E → ℤ)
    {J : Finset E} (hJ : M.Indep (J : Set E)) :
    ∑ e ∈ J, w e ≤ maxIndepWeight M w :=
  (maxIndepWeight_le_iff.mp le_rfl) J hJ

/-- If `I` is `w`-optimal in `M`, then `maxIndepWeight M w` equals `∑ e ∈ I, w e`. -/
theorem maxIndepWeight_eq_of_isWeightOpt {E : Type u} {M : Matroid E} [M.Finite] {w : E → ℤ}
    {I : Finset E} (hOpt : IsWeightOpt M w I) :
    maxIndepWeight M w = ∑ e ∈ I, w e :=
  le_antisymm (maxIndepWeight_le_iff.mpr hOpt.2) (sum_le_maxIndepWeight w hOpt.1)

/-! ### Finite-graph cross-partition edges, induced edges, and arboricity -/

/-- Edges of `G.edgeFinset` crossing between distinct blocks of a vertex partition
`P : Finpartition (Finset.univ : Finset V)` (not contained in any single block `C ∈ P.parts`). -/
@[expose] def partitionCrossEdges {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ¬ ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C

/-- Edges of `G.edgeFinset` with both endpoints in `S : Finset V`. -/
@[expose] def inducedEdgeFinset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset ∩ S.sym2

/-- Exact **arboricity** of a finite simple graph `G`: the minimum `k : ℕ` for which `G.edgeSet`
can be partitioned into `k` forests, given explicitly by Nash-Williams's computable ceiling
supremum `sup_{S ⊆ V, #S ≥ 2} ⌈#E(G[S]) / (#S - 1)⌉`. -/
@[expose] def graphArboricity {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter fun S => 2 ≤ S.card).sup fun S =>
    ((inducedEdgeFinset G S).card + S.card - 2) / (S.card - 1)

end Cslib.Combinatorics.MatroidDuality
