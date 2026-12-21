/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeCentroid
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Inseparable
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
# Hypergraph `k`-Way Cut-Rank and Treewidth Bag-Decomposition API

Reusable combinatorial and linear-algebraic foundations for hypergraphs, `k`-way vertex
partitions, hypergraph cut-rank over arbitrary fields, and treewidth bag decompositions:

1. **Finite hypergraphs, primal graphs, and supported matrices:** `Hypergraph V E`
   (`edge : E → Finset V`), its primal (Gaifman) graph `Hypergraph.primalGraph`, incidence
   matrix `Hypergraph.incidenceMatrix K`, symmetric co-occurrence matrix
   `Hypergraph.cooccurrenceMatrix K`, and the `Hypergraph.SupportedOn` predicate capturing matrices
   supported on co-occurring vertex pairs.
2. **Hypergraph `k`-way cuts and `k`-way cut-rank:** crossing hyperedges `Crosses H π e`,
   cut size `kWayCutSize H π`, splitting cost `kWaySplitCost H π = ∑ e, (|π(e)| - 1)`,
   crossing incidence rank `crossIncRank H K π`, part-boundary incidence rank
   `partBoundaryIncRank H K π c`, and matrix `k`-way cut-rank `kWayMatrixCutRankMax`. Includes
   linear-algebraic rank factorization bounds
   `(H.cooccurrenceMatrix K).cutRank ≤ partBoundaryIncRank ≤ crossIncRank ≤ kWayCutSize`,
   and the vertex-separator rank ceiling `blockRank_le_of_separator`.
3. **Hypergraph treewidth bag decompositions and balanced/multi-way separators:**
   `Hypergraph.BagDecomposition H ι` (bags covering every vertex and every hyperedge with connected
   vertex fibers), two-way equivalence with `SimpleGraph.TreeDecomposition` of `H.primalGraph` on
   finite trees (`toSimpleGraph`, `ofSimpleGraph`), `Hypergraph.treewidth`, weighted `1/3`–`2/3`
   balanced bag separators (`exists_balanced_bag_separator`, `exists_balanced_treewidth_separator`),
   multi-bag `k`-way component separation (`bagUnion_kWay_cutRank_le`), and dyadic `2^t`-way
   balanced partitions with `kWayMatrixCutRankMax ≤ (2^t - 1) * (H.treewidth + 1)`
   (`exists_dyadic_balanced_treewidth_partition`).

## Main definitions

* `Cslib.HypergraphMultiCut.Hypergraph`: indexed hypergraph (`edge : E → Finset V`).
* `Cslib.HypergraphMultiCut.Hypergraph.primalGraph`,
  `Cslib.HypergraphMultiCut.Hypergraph.incidenceMatrix`,
  `Cslib.HypergraphMultiCut.Hypergraph.cooccurrenceMatrix`,
  `Cslib.HypergraphMultiCut.Hypergraph.SupportedOn`: primal graph and incidence/co-occurrence
  matrices.
* `Cslib.HypergraphMultiCut.Crosses`, `Cslib.HypergraphMultiCut.kWayCutSize`,
  `Cslib.HypergraphMultiCut.kWaySplitCost`: `k`-way hypergraph cut and splitting cost.
* `Cslib.HypergraphMultiCut.crossIncRank`, `Cslib.HypergraphMultiCut.partBoundaryIncRank`,
  `Cslib.HypergraphMultiCut.kWayMatrixCutRankMax`: `k`-way cut-rank functionals over arbitrary
  fields `K`.
* `Cslib.HypergraphMultiCut.Hypergraph.BagDecomposition`,
  `Cslib.HypergraphMultiCut.Hypergraph.treewidth`: hypergraph tree decompositions and primal
  treewidth.

## Main results

* `Cslib.HypergraphMultiCut.crosses_twoWayCut_iff`,
  `Cslib.HypergraphMultiCut.kWayCutSize_le_kWaySplitCost`,
  `Cslib.HypergraphMultiCut.kWaySplitCost_le_mul_kWayCutSize`: crossing and splitting bounds.
* `Cslib.HypergraphMultiCut.cooccurrenceMatrix_cutRank_le_partBoundaryIncRank`,
  `Cslib.HypergraphMultiCut.partBoundaryIncRank_le_crossIncRank`,
  `Cslib.HypergraphMultiCut.crossIncRank_le_kWayCutSize`: `k`-way cut-rank hierarchy over any field.
* `Cslib.HypergraphMultiCut.blockRank_le_of_separator`,
  `Cslib.HypergraphMultiCut.cutRank_le_card_of_separator`: separator cut-rank bounds.
* `Cslib.HypergraphMultiCut.Hypergraph.exists_width_eq_treewidth`,
  `Cslib.HypergraphMultiCut.Hypergraph.rank_sub_one_le_treewidth`: attainment and edge-arity bound.
* `Cslib.HypergraphMultiCut.exists_balanced_bag_separator`,
  `Cslib.HypergraphMultiCut.exists_balanced_treewidth_separator`:
  weighted `1/3`–`2/3` bag separator.
* `Cslib.HypergraphMultiCut.bagUnion_kWay_cutRank_le`,
  `Cslib.HypergraphMultiCut.exists_dyadic_balanced_treewidth_partition`: `k`-way cut-rank bounds
  from treewidth bag decompositions.

## References

* [S. Oum, *Rank-width and vertex-minors*][Oum2005]
* [S. Oum, *Rank-width: Algorithmic and structural results*][OumSurvey2016]
* [N. Robertson and P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986]
* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
* [R. Diestel, *Graph Theory*][Diestel2025]
-/

public section

namespace Cslib.HypergraphMultiCut

open Finset Matrix SimpleGraph
open Cslib.ForMathlib.SimpleGraph (mem_bag_of_mem_treeSide_and_notMem)
open scoped BigOperators

universe uV uE uι uκ

/-! ### Section 1: Finite hypergraphs, primal graph, and matrix support -/

/-- A hypergraph on vertex type `V` with hyperedges indexed by `E`, each a finite subset of `V`. -/
@[ext]
structure Hypergraph (V : Type uV) (E : Type uE) where
  /-- The vertex set of each hyperedge. -/
  edge : E → Finset V

namespace Hypergraph

variable {V : Type uV} {E : Type uE}

/-- The primal (Gaifman) simple graph of `H`: two distinct vertices are adjacent iff they share a
hyperedge. -/
@[expose] def primalGraph (H : Hypergraph V E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, u ∈ H.edge e ∧ v ∈ H.edge e
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨e, hu, hv⟩ := h.2; ⟨e, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every hyperedge induces a clique in `H.primalGraph`. -/
theorem isClique_edge (H : Hypergraph V E) (e : E) :
    H.primalGraph.IsClique (H.edge e : Set V) := by
  intro u hu v hv hne
  exact ⟨hne, e, hu, hv⟩

/-- Maximum hyperedge size (rank / uniformity bound) of a hypergraph with finitely many edges. -/
@[expose] def rank (H : Hypergraph V E) [Fintype E] : ℕ :=
  Finset.univ.sup fun e => (H.edge e).card

/-- Vertex degree in `H`: number of hyperedges containing `v`. -/
@[expose] def degree (H : Hypergraph V E) [Fintype E] [DecidableEq V] (v : V) : ℕ :=
  (Finset.univ.filter fun e : E => v ∈ H.edge e).card

/-- Vertex-hyperedge incidence matrix over `K`: `1` if `v ∈ H.edge e` and `0` otherwise. -/
@[expose] def incidenceMatrix (H : Hypergraph V E) (K : Type*) [Zero K] [One K]
    [DecidableEq V] : Matrix E V K :=
  Matrix.of fun e v => if v ∈ H.edge e then 1 else 0

/-- Entry formula for the vertex-hyperedge incidence matrix. -/
@[simp] theorem incidenceMatrix_apply (H : Hypergraph V E) (K : Type*) [Zero K] [One K]
    [DecidableEq V] (e : E) (v : V) :
    H.incidenceMatrix K e v = if v ∈ H.edge e then 1 else 0 := rfl

/-- Symmetric co-occurrence matrix `(incidenceMatrix K)ᵀ * incidenceMatrix K` over `K`. -/
@[expose] def cooccurrenceMatrix (H : Hypergraph V E) (K : Type*) [Fintype E] [CommSemiring K]
    [DecidableEq V] : Matrix V V K :=
  (H.incidenceMatrix K)ᵀ * H.incidenceMatrix K

/-- Entry `(u, v)` of the co-occurrence matrix counts hyperedges containing both `u` and `v`. -/
theorem cooccurrenceMatrix_apply (H : Hypergraph V E) (K : Type*) [Fintype E] [CommSemiring K]
    [DecidableEq V] (u v : V) :
    H.cooccurrenceMatrix K u v =
      ((Finset.univ.filter fun e : E => u ∈ H.edge e ∧ v ∈ H.edge e).card : K) := by
  simp only [cooccurrenceMatrix, Matrix.mul_apply, Matrix.transpose_apply, incidenceMatrix_apply,
    ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : u ∈ H.edge e <;> by_cases hv : v ∈ H.edge e <;> simp [hu, hv]

/-- Off-diagonal entries of `M` can be nonzero only on vertex pairs contained in a common
hyperedge of `H`. -/
@[expose] def SupportedOn (H : Hypergraph V E) {K : Type*} [Zero K] (M : Matrix V V K) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → M u v ≠ 0 → ∃ e : E, u ∈ H.edge e ∧ v ∈ H.edge e

/-- The co-occurrence matrix of `H` is supported on `H`. -/
theorem cooccurrenceMatrix_supportedOn (H : Hypergraph V E) (K : Type*) [Fintype E]
    [CommSemiring K] [DecidableEq V] :
    H.SupportedOn (H.cooccurrenceMatrix K) := by
  intro u v _ hnz
  rw [H.cooccurrenceMatrix_apply] at hnz
  have hne : (Finset.univ.filter fun e : E => u ∈ H.edge e ∧ v ∈ H.edge e).Nonempty :=
    Finset.ne_empty_iff_nonempty.mp fun hem =>
      hnz (by simp only [hem, Finset.card_empty, Nat.cast_zero])
  obtain ⟨e, he⟩ := hne
  exact ⟨e, (Finset.mem_filter.mp he).2⟩

end Hypergraph

/-! ### Section 2: `k`-way hypergraph cuts, splitting cost, and `k`-way cut-rank -/

section KWayCuts

variable {V : Type uV} {E : Type uE} {k : ℕ}

/-- Two-way partition indicator induced by a vertex subset `S`. -/
@[expose] def twoWayCut [DecidableEq V] (S : Finset V) (v : V) : Fin 2 :=
  if v ∈ S then 0 else 1

/-- The `c`-th part of a `k`-way vertex partition `π : V → Fin k`. -/
@[expose] def part [Fintype V] (π : V → Fin k) (c : Fin k) : Finset V :=
  Finset.univ.filter fun v => π v = c

/-- Membership characterization for `part π c`. -/
@[simp] theorem mem_part [Fintype V] (π : V → Fin k) (c : Fin k) (v : V) :
    v ∈ part π c ↔ π v = c := by
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A hyperedge `e` crosses the `k`-way partition `π` if it contains two vertices in distinct
parts. -/
@[expose] def Crosses (H : Hypergraph V E) (π : V → Fin k) (e : E) : Prop :=
  ∃ u ∈ H.edge e, ∃ v ∈ H.edge e, π u ≠ π v

/-- Decidability of hyperedge crossing for finite hyperedges. -/
instance (H : Hypergraph V E) (π : V → Fin k) (e : E) : Decidable (Crosses H π e) :=
  inferInstanceAs (Decidable (∃ u ∈ H.edge e, ∃ v ∈ H.edge e, π u ≠ π v))

/-- The finset of hyperedges crossing a `k`-way partition `π`. -/
@[expose] def crossEdges (H : Hypergraph V E) [Fintype E] (π : V → Fin k) : Finset E :=
  Finset.univ.filter fun e => Crosses H π e

/-- Membership characterization for `crossEdges H π`. -/
@[simp] theorem mem_crossEdges (H : Hypergraph V E) [Fintype E] (π : V → Fin k) (e : E) :
    e ∈ crossEdges H π ↔ Crosses H π e := by
  simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The `k`-way hypergraph cut size: number of crossing hyperedges. -/
@[expose] def kWayCutSize (H : Hypergraph V E) [Fintype E] (π : V → Fin k) : ℕ :=
  (crossEdges H π).card

/-- The `(λ - 1)` splitting cost of hyperedge `e` across `π`: number of extra parts met by `e`. -/
@[expose] def edgeSplitCount (H : Hypergraph V E) (π : V → Fin k) (e : E) : ℕ :=
  ((H.edge e).image π).card - 1

/-- Total `k`-way splitting cost `∑ e, (|π(e)| - 1)`. -/
@[expose] def kWaySplitCost (H : Hypergraph V E) [Fintype E] (π : V → Fin k) : ℕ :=
  ∑ e : E, edgeSplitCount H π e

private theorem crosses_iff_two_le_card_image (H : Hypergraph V E) (π : V → Fin k) (e : E) :
    Crosses H π e ↔ 2 ≤ ((H.edge e).image π).card := by
  constructor
  · rintro ⟨u, hu, v, hv, hne⟩
    exact Finset.one_lt_card.mpr ⟨π u, Finset.mem_image_of_mem _ hu,
      π v, Finset.mem_image_of_mem _ hv, hne⟩
  · intro h
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc₂
    exact ⟨u, hu, v, hv, hne⟩

private theorem crosses_iff_one_le_edgeSplitCount (H : Hypergraph V E) (π : V → Fin k) (e : E) :
    Crosses H π e ↔ 1 ≤ edgeSplitCount H π e := by
  rw [crosses_iff_two_le_card_image, edgeSplitCount]
  omega

/-- A hyperedge crosses `twoWayCut S` iff it meets both `S` and `Sᶜ`. -/
theorem crosses_twoWayCut_iff [Fintype V] [DecidableEq V] (H : Hypergraph V E)
    (S : Finset V) (e : E) :
    Crosses H (twoWayCut S) e ↔ ¬Disjoint (H.edge e) S ∧ ¬Disjoint (H.edge e) Sᶜ := by
  simp only [Crosses, Finset.not_disjoint_iff, Finset.mem_compl]
  constructor
  · rintro ⟨u, hu, v, hv, hne⟩
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · exact (hne (by simp [twoWayCut, huS, hvS])).elim
    · exact ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩
    · exact ⟨⟨v, hv, hvS⟩, ⟨u, hu, huS⟩⟩
    · exact (hne (by simp [twoWayCut, huS, hvS])).elim
  · rintro ⟨hu, hv⟩
    obtain ⟨u, hu, huS⟩ := hu
    obtain ⟨v, hv, hvS⟩ := hv
    exact ⟨u, hu, v, hv, by simp [twoWayCut, huS, hvS]⟩

private theorem edgeSplitCount_le_pred (H : Hypergraph V E) (π : V → Fin k) (e : E) :
    edgeSplitCount H π e ≤ k - 1 :=
  Nat.sub_le_sub_right ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)) 1

/-- The `k`-way cut size is bounded above by the `k`-way splitting cost. -/
theorem kWayCutSize_le_kWaySplitCost (H : Hypergraph V E) [Fintype E] (π : V → Fin k) :
    kWayCutSize H π ≤ kWaySplitCost H π := by
  calc kWayCutSize H π = ∑ _e ∈ crossEdges H π, 1 := by
        simp only [kWayCutSize, Finset.card_eq_sum_ones]
    _ ≤ ∑ e ∈ crossEdges H π, edgeSplitCount H π e :=
        Finset.sum_le_sum fun e he =>
          (crosses_iff_one_le_edgeSplitCount H π e).mp ((mem_crossEdges H π e).mp he)
    _ ≤ ∑ e : E, edgeSplitCount H π e :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- The `k`-way splitting cost is at most `(k - 1)` times the `k`-way cut size. -/
theorem kWaySplitCost_le_mul_kWayCutSize (H : Hypergraph V E) [Fintype E] (π : V → Fin k) :
    kWaySplitCost H π ≤ (k - 1) * kWayCutSize H π := by
  calc kWaySplitCost H π = ∑ e ∈ crossEdges H π, edgeSplitCount H π e := by
        rw [kWaySplitCost, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E)
          (Crosses H π)]
        have hrest : (∑ e ∈ Finset.univ.filter (fun e => ¬Crosses H π e),
            edgeSplitCount H π e) = 0 :=
          Finset.sum_eq_zero fun e he => by
            have := mt (crosses_iff_one_le_edgeSplitCount H π e).mpr (Finset.mem_filter.mp he).2
            omega
        rw [hrest, add_zero]
        rfl
    _ ≤ ∑ _e ∈ crossEdges H π, (k - 1) :=
        Finset.sum_le_sum fun e _ => edgeSplitCount_le_pred H π e
    _ = (k - 1) * kWayCutSize H π := by
        simp only [Finset.sum_const, smul_eq_mul, kWayCutSize, mul_comm]

end KWayCuts

/-! ### Section 3: Hypergraph `k`-way cut-rank and separator rank bounds -/

section CutRankAPI

variable {V : Type uV} {E : Type uE} {K : Type*} [Field K] {k : ℕ}

/-- Crossing-edge incidence rank of `H` under `k`-way partition `π` over field `K`: the rank of
the incidence matrix restricted to hyperedges crossing `π`. -/
@[expose] noncomputable def crossIncRank [DecidableEq V] (H : Hypergraph V E) (K : Type*)
    [Field K] (π : V → Fin k) : ℕ :=
  (H.incidenceMatrix K).blockRank {e | Crosses H π e} Set.univ

/-- Part-boundary incidence rank of part `c` under `π` over `K`: rank of the incidence block
between hyperedges meeting part `c` and vertices outside part `c`. -/
@[expose] noncomputable def partBoundaryIncRank [DecidableEq V] (H : Hypergraph V E) (K : Type*)
    [Field K] (π : V → Fin k) (c : Fin k) : ℕ :=
  (H.incidenceMatrix K).blockRank {e | ∃ v ∈ H.edge e, π v = c} {v | π v ≠ c}

/-- Maximum matrix cut-rank `sup c, M.cutRank {v | π v = c}` across a `k`-way partition `π`. -/
@[expose] noncomputable def kWayMatrixCutRankMax (M : Matrix V V K) (π : V → Fin k) : ℕ :=
  Finset.univ.sup fun c : Fin k => M.cutRank {v | π v = c}

/-- Dropping rows that vanish identically on columns `T` preserves `blockRank`. -/
private theorem blockRank_eq_of_zero_rows {m n : Type*} [Finite n] (M : Matrix m n K)
    {S₁ S₂ : Set m} {T : Set n} (hS : S₁ ⊆ S₂)
    (h0 : ∀ i ∈ S₂, i ∉ S₁ → ∀ j ∈ T, M i j = 0) :
    M.blockRank S₂ T = M.blockRank S₁ T := by
  refine le_antisymm (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
    (Submodule.finrank_mono (Submodule.span_mono ?_))
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    by_cases hi1 : i ∈ S₁
    · exact Submodule.subset_span ⟨⟨i, hi1⟩, rfl⟩
    · have hz : (M.submatrix ((↑) : S₂ → m) ((↑) : T → n)).row ⟨i, hi⟩ = 0 :=
        funext fun ⟨j, hj⟩ => h0 i hi hi1 j hj
      rw [hz]
      exact Submodule.zero_mem _
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact ⟨⟨i, hS hi⟩, rfl⟩

/-- Only crossing hyperedges contribute nonzero rows to `partBoundaryIncRank`. -/
private theorem partBoundaryIncRank_eq_crossEdges [Finite V] [DecidableEq V] (H : Hypergraph V E)
    (K : Type*) [Field K] (π : V → Fin k) (c : Fin k) :
    partBoundaryIncRank H K π c =
      (H.incidenceMatrix K).blockRank {e | Crosses H π e ∧ ∃ v ∈ H.edge e, π v = c}
        {v | π v ≠ c} := by
  refine blockRank_eq_of_zero_rows _ (fun _ h => h.2) fun e ⟨u, hu, huc⟩ hnc v hv => ?_
  have hv_not : v ∉ H.edge e := by
    intro hve
    exact hnc ⟨⟨u, hu, v, hve, fun heq => hv (huc.symm.trans heq).symm⟩, u, hu, huc⟩
  simp only [Hypergraph.incidenceMatrix_apply, hv_not, ↓reduceIte]

/-- Part-boundary incidence rank is bounded above by crossing-edge incidence rank. -/
theorem partBoundaryIncRank_le_crossIncRank [Finite V] [DecidableEq V] (H : Hypergraph V E)
    (K : Type*) [Field K] (π : V → Fin k) (c : Fin k) :
    partBoundaryIncRank H K π c ≤ crossIncRank H K π := by
  rw [partBoundaryIncRank_eq_crossEdges]
  exact (H.incidenceMatrix K).blockRank_mono (fun _ h => h.1) (fun _ _ => trivial)

/-- Crossing-edge incidence rank is bounded above by the `k`-way cut size. -/
theorem crossIncRank_le_kWayCutSize [Fintype E] [DecidableEq V] (H : Hypergraph V E)
    (K : Type*) [Field K] (π : V → Fin k) :
    crossIncRank H K π ≤ kWayCutSize H π := by
  refine ((H.incidenceMatrix K).blockRank_le_ncard _ _).trans_eq ?_
  rw [kWayCutSize, crossEdges, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]

/-- Co-occurrence cut-rank of any part is bounded above by its part-boundary incidence rank. -/
theorem cooccurrenceMatrix_cutRank_le_partBoundaryIncRank [Finite V] [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (K : Type*) [Field K] (π : V → Fin k) (c : Fin k) :
    (H.cooccurrenceMatrix K).cutRank {v | π v = c} ≤ partBoundaryIncRank H K π c := by
  classical
  have := Fintype.ofFinite V
  let S : Set V := {v | π v = c}
  let F : Finset E := Finset.univ.filter fun e => ∃ v ∈ H.edge e, π v = c
  have := Fintype.ofFinite S
  have := Fintype.ofFinite ↥Sᶜ
  have hES_eq : ({e : E | ∃ v ∈ H.edge e, π v = c} : Set E) = (F : Set E) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Matrix.cutRank_eq_rank, partBoundaryIncRank, hES_eq, Matrix.blockRank_eq_rank]
  let L : Matrix S ↥(F : Set E) K := Matrix.of fun i e => H.incidenceMatrix K e.val i.val
  let R : Matrix ↥(F : Set E) ↥Sᶜ K :=
    (H.incidenceMatrix K).submatrix ((↑) : ↥(F : Set E) → E) ((↑) : ↥Sᶜ → V)
  have hfac : (H.cooccurrenceMatrix K).submatrix ((↑) : S → V) ((↑) : ↥Sᶜ → V) = L * R := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.submatrix_apply, Hypergraph.cooccurrenceMatrix, Matrix.mul_apply,
      Matrix.transpose_apply, L, R, Matrix.of_apply]
    rw [Finset.sum_finset_coe (fun e => H.incidenceMatrix K e i * H.incidenceMatrix K e j) F,
      ← Finset.sum_add_sum_compl F (fun e => H.incidenceMatrix K e i * H.incidenceMatrix K e j)]
    have hzero : (∑ e ∈ Fᶜ, H.incidenceMatrix K e i * H.incidenceMatrix K e j) = 0 :=
      Finset.sum_eq_zero fun e he => by
        have hnot : i ∉ H.edge e := fun hie =>
          (Finset.mem_compl.mp he) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hie, hi⟩)
        simp only [Hypergraph.incidenceMatrix_apply, hnot, ↓reduceIte, zero_mul]
    rw [hzero, add_zero]
  rw [hfac]
  exact Matrix.rank_mul_le_right L R

/-- If `M` is supported on `H` and no hyperedge meets both `S \ B` and `T \ B` for disjoint
`S, T`, then `M.blockRank S T ≤ B.card`. -/
theorem blockRank_le_of_separator [Finite V] {H : Hypergraph V E}
    {M : Matrix V V K} (hM : H.SupportedOn M) {S T : Set V} (hST : Disjoint S T)
    (B : Finset V)
    (hsep : ∀ e : E, ∀ u ∈ H.edge e, ∀ v ∈ H.edge e, u ∈ S \ ↑B → v ∈ T \ ↑B → False) :
    M.blockRank S T ≤ B.card := by
  have hzero : M.blockRank (S \ ↑B) (T \ ↑B) = 0 := by
    have hbot : Submodule.span K (Set.range
        (M.submatrix ((↑) : ↥(S \ ↑B) → V) ((↑) : ↥(T \ ↑B) → V)).row) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      ext ⟨v, hv⟩
      have huv : u ≠ v := fun heq => Set.disjoint_left.mp hST hu.1 (heq ▸ hv.1)
      by_contra hnz
      obtain ⟨e, hue, hve⟩ := hM huv hnz
      exact hsep e u hue v hve hu hv
    rw [Matrix.blockRank, hbot, finrank_bot]
  have h1 : M.blockRank S (T \ ↑B) ≤ M.blockRank (S \ ↑B) (T \ ↑B) + (S ∩ ↑B).ncard := by
    rw [show S ∩ ↑B = S \ (S \ ↑B) by ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto]
    exact M.blockRank_le_add_ncard_sdiff _
  have h2 : M.blockRank S T ≤ M.blockRank S (T \ ↑B) + (T ∩ ↑B).ncard := by
    rw [← M.blockRank_transpose S T, ← M.blockRank_transpose S (T \ ↑B),
      show T ∩ ↑B = T \ (T \ ↑B) by ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto]
    exact Mᵀ.blockRank_le_add_ncard_sdiff _
  have hcard : (S ∩ ↑B).ncard + (T ∩ ↑B).ncard ≤ B.card := by
    rw [← Set.ncard_union_eq (hST.mono Set.inter_subset_left Set.inter_subset_left)
      (B.finite_toSet.subset Set.inter_subset_right)
      (B.finite_toSet.subset Set.inter_subset_right), ← Set.ncard_coe_finset B]
    exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
      B.finite_toSet
  omega

/-- Specialization of `blockRank_le_of_separator` to cut-rank across `(S, Sᶜ)`. -/
theorem cutRank_le_card_of_separator [Finite V] {H : Hypergraph V E}
    {M : Matrix V V K} (hM : H.SupportedOn M) (S : Set V) (B : Finset V)
    (hsep : ∀ e : E, ∀ u ∈ H.edge e, ∀ v ∈ H.edge e, u ∈ S \ ↑B → v ∈ Sᶜ \ ↑B → False) :
    M.cutRank S ≤ B.card :=
  blockRank_le_of_separator hM disjoint_compl_right B hsep

end CutRankAPI

/-! ### Section 4: Hypergraph treewidth bag-decomposition basic API -/

namespace Hypergraph

variable {V : Type uV} {E : Type uE} {ι : Type uι}

/-- A treewidth bag decomposition of a hypergraph `H` indexed by a tree on `ι`: every vertex
lies in some bag, every hyperedge is contained in some bag, and the bags containing each vertex
form a connected subtree. -/
structure BagDecomposition (H : Hypergraph V E) (ι : Type uι) where
  /-- The underlying index tree. -/
  tree : SimpleGraph ι
  /-- Proof that `tree` is a tree. -/
  isTree : tree.IsTree
  /-- The finite vertex bag assigned to each tree node. -/
  bag : ι → Finset V
  /-- Every vertex belongs to at least one bag. -/
  exists_mem_bag (v : V) : ∃ t, v ∈ bag t
  /-- Every hyperedge is contained in at least one bag. -/
  exists_edge_subset_bag (e : E) : ∃ t, H.edge e ⊆ bag t
  /-- The nodes whose bags contain `v` induce a connected subtree. -/
  preconnected_bag (v : V) : (tree.induce {t | v ∈ bag t}).Preconnected

namespace BagDecomposition

variable {H : Hypergraph V E}

/-- Width of a finite bag decomposition: maximum bag size minus one. -/
@[expose] def width [Fintype ι] (D : H.BagDecomposition ι) : ℕ :=
  (Finset.univ.sup fun t => (D.bag t).card) - 1

/-- A bag decomposition has width at most `w` iff every bag has cardinality at most `w + 1`. -/
theorem width_le_iff [Fintype ι] (D : H.BagDecomposition ι) {w : ℕ} :
    D.width ≤ w ↔ ∀ t, (D.bag t).card ≤ w + 1 := by
  rw [width, Nat.sub_le_iff_le_add, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]

/-- Every bag of `D` has cardinality at most `D.width + 1`. -/
theorem card_bag_le [Fintype ι] (D : H.BagDecomposition ι) (t : ι) :
    (D.bag t).card ≤ D.width + 1 :=
  D.width_le_iff.1 le_rfl t

/-- Underlying `SimpleGraph.TreeDecomposition` of `H.primalGraph`. -/
@[expose] def toSimpleGraph (D : H.BagDecomposition ι) :
    H.primalGraph.TreeDecomposition ι where
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  exists_mem_bag := D.exists_mem_bag
  exists_adj_mem_bag _ _ huv :=
    let ⟨e, hu, hv⟩ := huv.2
    let ⟨t, ht⟩ := D.exists_edge_subset_bag e
    ⟨t, ht hu, ht hv⟩
  preconnected_bag := D.preconnected_bag

/-- Converting a bag decomposition to a primal-graph tree decomposition preserves width. -/
@[simp] theorem width_toSimpleGraph [Fintype ι] (D : H.BagDecomposition ι) :
    D.toSimpleGraph.width = D.width :=
  le_antisymm (D.toSimpleGraph.width_le_iff.mpr D.card_bag_le)
    (D.width_le_iff.mpr D.toSimpleGraph.card_bag_le)

/-- Lift any finite `SimpleGraph.TreeDecomposition` of `H.primalGraph` to a hypergraph
bag decomposition using `exists_subset_bag_of_isClique`. -/
@[expose] noncomputable def ofSimpleGraph [Finite ι]
    (D : H.primalGraph.TreeDecomposition ι) : H.BagDecomposition ι where
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  exists_mem_bag := D.exists_mem_bag
  exists_edge_subset_bag e := D.exists_subset_bag_of_isClique (H.isClique_edge e)
  preconnected_bag := D.preconnected_bag

/-- Lifting a primal-graph tree decomposition to a bag decomposition preserves width. -/
@[simp] theorem width_ofSimpleGraph [Fintype ι]
    (D : H.primalGraph.TreeDecomposition ι) :
    (ofSimpleGraph D).width = D.width :=
  le_antisymm ((ofSimpleGraph D).width_le_iff.mpr D.card_bag_le)
    (D.width_le_iff.mpr (ofSimpleGraph D).card_bag_le)

end BagDecomposition

/-- Treewidth of a finite hypergraph `H` (defined as `H.primalGraph.treewidth`). -/
@[expose] noncomputable def treewidth (H : Hypergraph V E) : ℕ :=
  H.primalGraph.treewidth

/-- The treewidth of `H` is bounded above by the width of any bag decomposition of `H`. -/
theorem treewidth_le_width [Finite V] [Fintype ι] {H : Hypergraph V E}
    (D : H.BagDecomposition ι) : H.treewidth ≤ D.width :=
  D.width_toSimpleGraph ▸ H.primalGraph.treewidth_le_width D.toSimpleGraph

/-- Every finite hypergraph admits a finite bag decomposition attaining its treewidth. -/
theorem exists_width_eq_treewidth [Finite V] (H : Hypergraph V E) :
    ∃ n, ∃ D : H.BagDecomposition (Fin n), D.width = H.treewidth := by
  obtain ⟨n, D, hD⟩ := H.primalGraph.exists_width_eq_treewidth
  exact ⟨n, BagDecomposition.ofSimpleGraph D, (BagDecomposition.width_ofSimpleGraph D).trans hD⟩

/-- Every hyperedge has size at most `H.treewidth + 1`. -/
theorem rank_sub_one_le_treewidth [Finite V] [Fintype E] (H : Hypergraph V E) :
    H.rank - 1 ≤ H.treewidth := by
  obtain ⟨n, D, hD⟩ := H.exists_width_eq_treewidth
  have hle : H.rank ≤ D.width + 1 := Finset.sup_le fun e _ => by
    obtain ⟨t, ht⟩ := D.exists_edge_subset_bag e
    exact (Finset.card_le_card ht).trans (D.card_bag_le t)
  omega

end Hypergraph

/-! ### Section 5: Weighted balanced bag separators and `k`-way cut-rank bounds -/

section BagSeparators

variable {V : Type uV} {E : Type uE} {ι : Type uι}

open scoped Classical in
/-- Vertices appearing strictly on the `u`-side of tree node `c` in bag decomposition `D`. -/
private noncomputable def sideVerts [Fintype V] {H : Hypergraph V E}
    (D : H.BagDecomposition ι) (u c : ι) : Finset V :=
  Finset.univ.filter fun v => v ∉ D.bag c ∧ ∃ t ∈ D.isTree.treeSide u c, v ∈ D.bag t

private theorem mem_sideVerts_iff [Fintype V] {H : Hypergraph V E} (D : H.BagDecomposition ι)
    {u c : ι} {v : V} :
    v ∈ sideVerts D u c ↔ v ∉ D.bag c ∧ ∃ t ∈ D.isTree.treeSide u c, v ∈ D.bag t := by
  classical
  simp only [sideVerts, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem disjoint_sideVerts_bag [Fintype V] {H : Hypergraph V E} (D : H.BagDecomposition ι)
    (u c : ι) : Disjoint (sideVerts D u c) (D.bag c) :=
  Finset.disjoint_left.mpr fun _ hv => ((mem_sideVerts_iff D).mp hv).1

private theorem disjoint_sideVerts [Fintype V] {H : Hypergraph V E} (D : H.BagDecomposition ι)
    {c u u' : ι} (hu : D.tree.Adj c u) (hu' : D.tree.Adj c u') (hne : u ≠ u') :
    Disjoint (sideVerts D u c) (sideVerts D u' c) := by
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  obtain ⟨hc, t, ht, hvt⟩ := (mem_sideVerts_iff D).mp hv
  obtain ⟨_, t', ht', hvt'⟩ := (mem_sideVerts_iff D).mp hv'
  have ht'_not : t' ∉ D.isTree.treeSide u c :=
    Set.disjoint_left.mp (D.isTree.disjoint_treeSide_of_adj hu hu' hne).symm ht'
  exact hc (mem_bag_of_mem_treeSide_and_notMem D.toSimpleGraph hu ht ht'_not hvt hvt').1

private theorem mem_treeSide_parent {T : SimpleGraph ι} (hT : T.IsTree) {c t : ι} (hct : c ≠ t) :
    t ∈ hT.treeSide (hT.parent t c) c := by
  have := hT.length_pathTo_parent t hct
  simp only [SimpleGraph.IsTree.treeSide, Set.mem_ofPred_eq]
  omega

private theorem sdiff_bag_eq_biUnion_sideVerts [Fintype V] [Fintype ι] [DecidableEq V]
    {H : Hypergraph V E} (D : H.BagDecomposition ι) [DecidableRel D.tree.Adj] (c : ι) :
    Finset.univ \ D.bag c =
      (D.tree.neighborFinset c).biUnion (fun u => sideVerts D u c) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset, mem_sideVerts_iff]
  refine ⟨fun hv => ?_, fun ⟨_, _, hv, _⟩ => hv⟩
  obtain ⟨t, hvt⟩ := D.exists_mem_bag v
  have hct : c ≠ t := fun heq => hv (heq ▸ hvt)
  exact ⟨D.isTree.parent t c, D.isTree.adj_parent t hct, hv, t,
    mem_treeSide_parent D.isTree hct, hvt⟩

private theorem edge_subset_of_mem_bag_or_treeSide [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    (D : H.BagDecomposition ι) {c u : ι} (e : E)
    {t : ι} (ht_sub : H.edge e ⊆ D.bag t) (ht_side : t ∈ D.isTree.treeSide u c) :
    H.edge e ⊆ sideVerts D u c ∪ D.bag c := by
  intro v hv
  by_cases hvc : v ∈ D.bag c
  · exact Finset.mem_union_right _ hvc
  · exact Finset.mem_union_left _ ((mem_sideVerts_iff D).mpr ⟨hvc, t, ht_side, ht_sub hv⟩)

/-- Partition a finite set of weighted pieces (each `≤ W / 2`, total `≤ W`) into two disjoint
parts each of weight at most `2 W / 3`. -/
private theorem finset_two_thirds_partition {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (W : ℕ) (hf_half : ∀ x ∈ s, 2 * f x ≤ W) (hsum : ∑ x ∈ s, f x ≤ W) :
    ∃ s₁ s₂ : Finset α, Disjoint s₁ s₂ ∧ s₁ ∪ s₂ = s ∧
      3 * (∑ x ∈ s₁, f x) ≤ 2 * W ∧ 3 * (∑ x ∈ s₂, f x) ≤ 2 * W := by
  by_cases hex : ∃ x ∈ s, W ≤ 3 * f x
  · obtain ⟨x, hxs, hx3⟩ := hex
    refine ⟨{x}, s.erase x, Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x s),
      by rw [Finset.singleton_union, Finset.insert_erase hxs], ?_, ?_⟩
    · rw [Finset.sum_singleton]; have := hf_half x hxs; omega
    · have := Finset.add_sum_erase s f hxs; omega
  · push Not at hex
    induction s using Finset.induction with
    | empty =>
      exact ⟨∅, ∅, Finset.disjoint_empty_left _, Finset.empty_union _, by simp, by simp⟩
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha] at hsum
      have ha3 : 3 * f a < W := hex a (Finset.mem_insert_self a s')
      obtain ⟨s₁, s₂, hdisj, hun, h12⟩ := ih
        (fun x hx => hf_half x (Finset.mem_insert_of_mem hx))
        (by omega)
        (fun x hx => hex x (Finset.mem_insert_of_mem hx))
      obtain ⟨h1, h2⟩ := h12
      have ha1 : a ∉ s₁ := fun h => ha (hun ▸ Finset.mem_union_left _ h)
      have ha2 : a ∉ s₂ := fun h => ha (hun ▸ Finset.mem_union_right _ h)
      have htot : (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) = ∑ x ∈ s', f x := by
        rw [← Finset.sum_union hdisj, hun]
      by_cases hle : ∑ x ∈ s₁, f x ≤ ∑ x ∈ s₂, f x
      · refine ⟨insert a s₁, s₂, Finset.disjoint_insert_left.mpr ⟨ha2, hdisj⟩,
          by rw [Finset.insert_union, hun], ?_, h2⟩
        rw [Finset.sum_insert ha1]
        omega
      · refine ⟨s₁, insert a s₂, Finset.disjoint_insert_right.mpr ⟨ha1, hdisj⟩,
          by rw [Finset.union_insert, hun], h1, ?_⟩
        rw [Finset.sum_insert ha2]
        omega

private theorem balanced_bag_edge_cover [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {H : Hypergraph V E} (D : H.BagDecomposition ι) [DecidableRel D.tree.Adj]
    {c : ι} {N₁ N₂ : Finset ι} (hN_union : N₁ ∪ N₂ = D.tree.neighborFinset c) (e : E) :
    H.edge e ⊆ N₁.biUnion (fun u => sideVerts D u c) ∪ D.bag c ∨
      H.edge e ⊆ N₂.biUnion (fun u => sideVerts D u c) ∪ D.bag c := by
  obtain ⟨t, ht⟩ := D.exists_edge_subset_bag e
  by_cases htc : t = c
  · exact Or.inl ((htc ▸ ht).trans Finset.subset_union_right)
  · have hct : c ≠ t := Ne.symm htc
    let u := D.isTree.parent t c
    have hedge := edge_subset_of_mem_bag_or_treeSide D e ht (mem_treeSide_parent D.isTree hct)
    have huN : u ∈ N₁ ∪ N₂ := hN_union.symm ▸
      (SimpleGraph.mem_neighborFinset D.tree c u).mpr (D.isTree.adj_parent t hct)
    exact (Finset.mem_union.mp huN).imp
      (fun hu1 => hedge.trans (Finset.union_subset_union
        (Finset.subset_biUnion_of_mem (fun x => sideVerts D x c) hu1) Finset.Subset.rfl))
      (fun hu2 => hedge.trans (Finset.union_subset_union
        (Finset.subset_biUnion_of_mem (fun x => sideVerts D x c) hu2) Finset.Subset.rfl))

/-- **Weighted `1/3`–`2/3` balanced bag separator:** every finite bag decomposition `D` and vertex
weight `w : V → ℕ` admits a node `c` whose bag `D.bag c` splits `V \ D.bag c` into two parts
`A, B` each of weight at most `2 W / 3`, such that every hyperedge lies inside `A ∪ D.bag c` or
`B ∪ D.bag c`. -/
theorem exists_balanced_bag_separator [Fintype V] [Finite ι] [DecidableEq V]
    {H : Hypergraph V E} (D : H.BagDecomposition ι) (w : V → ℕ) :
    ∃ (c : ι) (A B : Finset V),
      Disjoint A (D.bag c) ∧ Disjoint B (D.bag c) ∧ Disjoint A B ∧
      A ∪ B = Finset.univ \ D.bag c ∧
      3 * (∑ v ∈ A, w v) ≤ 2 * (∑ v : V, w v) ∧
      3 * (∑ v ∈ B, w v) ≤ 2 * (∑ v : V, w v) ∧
      ∀ e : E, H.edge e ⊆ A ∪ D.bag c ∨ H.edge e ⊆ B ∪ D.bag c := by
  classical
  have := Fintype.ofFinite ι
  have := Classical.decEq ι
  have := Classical.decRel D.tree.Adj
  let home : V → ι := fun v => Classical.choose (D.exists_mem_bag v)
  have hhome : ∀ v, v ∈ D.bag (home v) := fun v => Classical.choose_spec (D.exists_mem_bag v)
  let wTree : ι → ℕ := fun t => ∑ v ∈ Finset.univ.filter (fun v => home v = t), w v
  obtain ⟨c, hc⟩ := SimpleGraph.exists_weighted_tree_centroid D.isTree wTree
  have htot : ∑ t : ι, wTree t = ∑ v : V, w v :=
    Finset.sum_fiberwise (Finset.univ : Finset V) home w
  let N := D.tree.neighborFinset c
  let f : ι → ℕ := fun u => ∑ v ∈ sideVerts D u c, w v
  have hf_half : ∀ u ∈ N, 2 * f u ≤ ∑ v : V, w v := fun u hu => by
    have hcu : D.tree.Adj c u := (SimpleGraph.mem_neighborFinset D.tree c u).mp hu
    have hsub : ∀ v ∈ sideVerts D u c, home v ∈ D.isTree.treeSide u c := by
      intro v hv
      obtain ⟨hvc, t, ht, hvt⟩ := (mem_sideVerts_iff D).mp hv
      by_contra hnot
      exact hvc (mem_bag_of_mem_treeSide_and_notMem D.toSimpleGraph hcu ht hnot hvt (hhome v)).1
    have hle : f u ≤ ∑ t ∈ Finset.univ.filter (fun t => t ∈ D.isTree.treeSide u c), wTree t := by
      calc f u ≤ ∑ v ∈ Finset.univ.filter (fun v => home v ∈ D.isTree.treeSide u c), w v :=
            Finset.sum_le_sum_of_subset fun v hv =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsub v hv⟩
        _ = ∑ t ∈ Finset.univ.filter (fun t => t ∈ D.isTree.treeSide u c),
              ∑ v ∈ (Finset.univ.filter (fun v => home v ∈ D.isTree.treeSide u c)).filter
                (fun v => home v = t), w v :=
            (Finset.sum_fiberwise_of_maps_to (g := home)
              (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
              w).symm
        _ = ∑ t ∈ Finset.univ.filter (fun t => t ∈ D.isTree.treeSide u c), wTree t :=
            Finset.sum_congr rfl fun t ht => Finset.sum_congr (by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (Finset.mem_filter.mp ht).2, h⟩⟩)
              fun _ _ => rfl
    have hcent := hc u hcu
    rw [htot] at hcent
    exact (Nat.mul_le_mul_left 2 (by convert hle)).trans (by convert hcent)
  have hdisj_N : (N : Set ι).PairwiseDisjoint (fun u => sideVerts D u c) := fun u hu u' hu' hne =>
    disjoint_sideVerts D ((SimpleGraph.mem_neighborFinset D.tree c u).mp hu)
      ((SimpleGraph.mem_neighborFinset D.tree c u').mp hu') hne
  have hf_sum : ∑ u ∈ N, f u ≤ ∑ v : V, w v := by
    rw [← Finset.sum_biUnion hdisj_N]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  obtain ⟨N₁, N₂, hdisjN, hN_union, hNw⟩ :=
    finset_two_thirds_partition N f (∑ v : V, w v) hf_half hf_sum
  obtain ⟨hN₁, hN₂⟩ := hNw
  have hN₁_sub : N₁ ⊆ N := hN_union ▸ Finset.subset_union_left
  have hN₂_sub : N₂ ⊆ N := hN_union ▸ Finset.subset_union_right
  let A := N₁.biUnion (fun u => sideVerts D u c)
  let B := N₂.biUnion (fun u => sideVerts D u c)
  have hdisj_bag : ∀ M : Finset ι, Disjoint (M.biUnion fun u => sideVerts D u c) (D.bag c) :=
    fun _ => Finset.disjoint_left.mpr fun _ hv hvb =>
      let ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp hv
      Finset.disjoint_left.mp (disjoint_sideVerts_bag D u c) hvu hvb
  refine ⟨c, A, B, hdisj_bag N₁, hdisj_bag N₂, ?_, ?_, ?_, ?_, balanced_bag_edge_cover D hN_union⟩
  · refine Finset.disjoint_left.mpr fun _ hv₁ hv₂ => ?_
    obtain ⟨u₁, hu₁, hvu₁⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨u₂, hu₂, hvu₂⟩ := Finset.mem_biUnion.mp hv₂
    exact Finset.disjoint_left.mp
      (disjoint_sideVerts D ((SimpleGraph.mem_neighborFinset D.tree c u₁).mp (hN₁_sub hu₁))
        ((SimpleGraph.mem_neighborFinset D.tree c u₂).mp (hN₂_sub hu₂))
        fun heq => Finset.disjoint_left.mp hdisjN hu₁ (heq ▸ hu₂)) hvu₁ hvu₂
  · dsimp only [A, B]
    rw [← Finset.union_biUnion, hN_union, ← sdiff_bag_eq_biUnion_sideVerts D c]
  · rwa [Finset.sum_biUnion (hdisj_N.subset hN₁_sub)]
  · rwa [Finset.sum_biUnion (hdisj_N.subset hN₂_sub)]

/-- **Treewidth `1/3`–`2/3` balanced separator:** every finite hypergraph `H` and weight `w` admits
a separator `S` of cardinality at most `H.treewidth + 1` splitting `V \ S` into `A, B` of weight
at most `2 W / 3` each, with every hyperedge confined to `A ∪ S` or `B ∪ S`. -/
theorem exists_balanced_treewidth_separator [Fintype V] [DecidableEq V]
    (H : Hypergraph V E) (w : V → ℕ) :
    ∃ (S A B : Finset V),
      S.card ≤ H.treewidth + 1 ∧
      Disjoint A S ∧ Disjoint B S ∧ Disjoint A B ∧
      A ∪ B = Finset.univ \ S ∧
      3 * (∑ v ∈ A, w v) ≤ 2 * (∑ v : V, w v) ∧
      3 * (∑ v ∈ B, w v) ≤ 2 * (∑ v : V, w v) ∧
      ∀ e : E, H.edge e ⊆ A ∪ S ∨ H.edge e ⊆ B ∪ S := by
  obtain ⟨_, D, hDw⟩ := H.exists_width_eq_treewidth
  obtain ⟨c, A, B, hAS, hrest⟩ := exists_balanced_bag_separator D w
  exact ⟨D.bag c, A, B, hDw ▸ D.card_bag_le c, hAS, hrest⟩

open scoped Classical in
/-- Vertices belonging to a connected component `C` of `D.tree - Q` outside `B = ⋃_{q ∈ Q} D.bag q`.
-/
@[expose] noncomputable def compVerts [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    (D : H.BagDecomposition ι) (Q : Finset ι)
    (C : (D.tree.induce (Q : Set ι)ᶜ).ConnectedComponent) : Finset V :=
  Finset.univ.filter fun v =>
    v ∉ Q.biUnion D.bag ∧ ∃ t : ↥(Q : Set ι)ᶜ, t ∈ C.supp ∧ v ∈ D.bag t.val

/-- Membership characterization for `compVerts D Q C`. -/
theorem mem_compVerts_iff [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    (D : H.BagDecomposition ι) (Q : Finset ι)
    (C : (D.tree.induce (Q : Set ι)ᶜ).ConnectedComponent) {v : V} :
    v ∈ compVerts D Q C ↔
      v ∉ Q.biUnion D.bag ∧ ∃ t : ↥(Q : Set ι)ᶜ, t ∈ C.supp ∧ v ∈ D.bag t.val := by
  classical
  simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem bagUnion_separates_edge [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    (D : H.BagDecomposition ι) (Q : Finset ι) (e : E) :
    H.edge e ⊆ Q.biUnion D.bag ∨
      ∃ C : (D.tree.induce (Q : Set ι)ᶜ).ConnectedComponent,
        H.edge e ⊆ Q.biUnion D.bag ∪ compVerts D Q C := by
  classical
  obtain ⟨t, ht⟩ := D.exists_edge_subset_bag e
  by_cases htQ : t ∈ Q
  · exact Or.inl (ht.trans (Finset.subset_biUnion_of_mem D.bag htQ))
  · let t' : ↥(Q : Set ι)ᶜ := ⟨t, htQ⟩
    let C := (D.tree.induce (Q : Set ι)ᶜ).connectedComponentMk t'
    refine Or.inr ⟨C, fun v hv => ?_⟩
    by_cases hvB : v ∈ Q.biUnion D.bag
    · exact Finset.mem_union_left _ hvB
    · refine Finset.mem_union_right _ ?_
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hvB, t', rfl, ht hv⟩

private theorem crosses_and_kWayMatrixCutRankMax_le_of_separator [Finite V]
    {H : Hypergraph V E} {k : ℕ} (B : Finset V) (π : V → Fin k)
    (hno_cross : ∀ e : E, ∀ u ∈ H.edge e, ∀ v ∈ H.edge e, u ∉ B → v ∉ B → π u = π v) :
    (∀ e : E, Crosses H π e → ¬Disjoint (H.edge e) B) ∧
      ∀ {K : Type*} [Field K] (M : Matrix V V K), H.SupportedOn M →
        kWayMatrixCutRankMax M π ≤ B.card := by
  refine ⟨fun e ⟨u, hu, v, hv, hne⟩ => ?_, fun {K} _ M hM => ?_⟩
  · by_contra hdisj
    exact hne (hno_cross e u hu v hv (Finset.disjoint_left.mp hdisj hu)
      (Finset.disjoint_left.mp hdisj hv))
  · refine Finset.sup_le fun c _ => ?_
    refine cutRank_le_card_of_separator hM {v | π v = c} B fun e u hu v hv huS hvSc => ?_
    exact hvSc.1 ((hno_cross e u hu v hv huS.2 hvSc.2).symm.trans huS.1)

/-- **Multi-bag `k`-way cut-rank ceiling:** any `k`-way partition `π : V → Fin k` that is
constant on every component `compVerts D Q C` outside `B = Q.biUnion D.bag` has all crossing
hyperedges hitting `B` and satisfies `kWayMatrixCutRankMax M π ≤ B.card ≤ Q.card * (D.width + 1)`
over every field `K` and every `M` supported on `H`. -/
theorem bagUnion_kWay_cutRank_le [Fintype V] [Fintype ι] [DecidableEq V]
    {H : Hypergraph V E} (D : H.BagDecomposition ι) (Q : Finset ι)
    {k : ℕ} (π : V → Fin k)
    (hconst : ∀ C : (D.tree.induce (Q : Set ι)ᶜ).ConnectedComponent,
      ∀ u ∈ compVerts D Q C, ∀ v ∈ compVerts D Q C, π u = π v) :
    (∀ e : E, Crosses H π e → ¬Disjoint (H.edge e) (Q.biUnion D.bag)) ∧
      ∀ {K : Type*} [Field K] (M : Matrix V V K), H.SupportedOn M →
        kWayMatrixCutRankMax M π ≤ (Q.biUnion D.bag).card ∧
        (Q.biUnion D.bag).card ≤ Q.card * (D.width + 1) := by
  let B := Q.biUnion D.bag
  have hno_cross : ∀ e : E, ∀ u ∈ H.edge e, ∀ v ∈ H.edge e, u ∉ B → v ∉ B → π u = π v := by
    intro e u hu v hv huB hvB
    rcases bagUnion_separates_edge D Q e with hsub | ⟨C, hsub⟩
    · exact absurd (hsub hu) huB
    · have huC : u ∈ compVerts D Q C :=
        (Finset.mem_union.mp (hsub hu)).resolve_left huB
      have hvC : v ∈ compVerts D Q C :=
        (Finset.mem_union.mp (hsub hv)).resolve_left hvB
      exact hconst C u huC v hvC
  obtain ⟨hcross, hrank⟩ := crosses_and_kWayMatrixCutRankMax_le_of_separator B π hno_cross
  refine ⟨hcross, fun {K} _ M hM => ⟨hrank M hM, ?_⟩⟩
  calc (Q.biUnion D.bag).card ≤ ∑ q ∈ Q, (D.bag q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, (D.width + 1) := Finset.sum_le_sum fun q _ => D.card_bag_le q
    _ = Q.card * (D.width + 1) := by simp only [Finset.sum_const, smul_eq_mul]

private structure DyadicState {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V]
    (H : Hypergraph V E) (w : V → ℕ) (t : ℕ) where
  B : Finset V
  P : Fin (2 ^ t) → Finset V
  card_B : B.card ≤ (2 ^ t - 1) * (H.treewidth + 1)
  disjoint_PB : ∀ i, Disjoint (P i) B
  disjoint_PP : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  union_eq : B ∪ Finset.univ.biUnion P = Finset.univ
  weight_le : ∀ i, 3 ^ t * (∑ v ∈ P i, w v) ≤ 2 ^ t * (∑ v : V, w v)
  edge_covered : ∀ e : E, ∃ i : Fin (2 ^ t), H.edge e ⊆ B ∪ P i

private theorem dyadic_base [Fintype V] [DecidableEq V] (H : Hypergraph V E) (w : V → ℕ) :
    Nonempty (DyadicState H w 0) :=
  ⟨{ B := ∅
     P := fun _ => Finset.univ
     card_B := by simp only [Finset.card_empty, Nat.zero_le]
     disjoint_PB := fun _ => Finset.disjoint_empty_right _
     disjoint_PP := fun i j hne => absurd (Fin.ext (by
       have hi := i.isLt; have hj := j.isLt; simp only [pow_zero] at hi hj; omega)) hne
     union_eq := by
       ext v
       simp only [Finset.empty_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
       exact ⟨⟨0, by decide⟩, trivial⟩
     weight_le := fun _ => by simp only [pow_zero, one_mul, le_refl]
     edge_covered := fun e => ⟨0, by simp only [Finset.empty_union, Finset.subset_univ]⟩ }⟩

private structure BalancedSep {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V]
    (H : Hypergraph V E) (w : V → ℕ) where
  S : Finset V
  A₀ : Finset V
  B₀ : Finset V
  hS : S.card ≤ H.treewidth + 1
  hAS : Disjoint A₀ S
  hBS : Disjoint B₀ S
  hAB : Disjoint A₀ B₀
  hunAB : A₀ ∪ B₀ = Finset.univ \ S
  hwA : 3 * (∑ v ∈ A₀, w v) ≤ 2 * (∑ v : V, w v)
  hwB : 3 * (∑ v ∈ B₀, w v) ≤ 2 * (∑ v : V, w v)
  hedge₀ : ∀ e : E, H.edge e ⊆ A₀ ∪ S ∨ H.edge e ⊆ B₀ ∪ S

private noncomputable def chooseBalancedSep [Fintype V] [DecidableEq V]
    (H : Hypergraph V E) (w : V → ℕ) : BalancedSep H w :=
  Classical.choice <| by
    obtain ⟨S, A₀, B₀, hS, h1⟩ := exists_balanced_treewidth_separator H w
    obtain ⟨hAS, hBS, hAB, hunAB, h2⟩ := h1
    obtain ⟨hwA, hwB, hedge₀⟩ := h2
    exact ⟨⟨S, A₀, B₀, hS, hAS, hBS, hAB, hunAB, hwA, hwB, hedge₀⟩⟩

private def dyadicParent (t : ℕ) (j : Fin (2 ^ (t + 1))) : Fin (2 ^ t) :=
  ⟨j.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact j.isLt)⟩

private theorem dyadicParent_even (t : ℕ) (i : Fin (2 ^ t)) :
    let j : Fin (2 ^ (t + 1)) := ⟨2 * i.val, by rw [Nat.pow_succ, mul_comm]; omega⟩
    dyadicParent t j = i ∧ j.val % 2 = 0 :=
  ⟨Fin.ext (by simp [dyadicParent]), by simp⟩

private theorem dyadicParent_odd (t : ℕ) (i : Fin (2 ^ t)) :
    let j : Fin (2 ^ (t + 1)) := ⟨2 * i.val + 1, by rw [Nat.pow_succ, mul_comm]; omega⟩
    dyadicParent t j = i ∧ j.val % 2 ≠ 0 :=
  ⟨Fin.ext (by dsimp [dyadicParent]; omega), by dsimp; omega⟩

private def dyadicStepB [Fintype V] [DecidableEq V] {H : Hypergraph V E} {w : V → ℕ} {t : ℕ}
    {st : DyadicState H w t}
    (sep : ∀ i : Fin (2 ^ t), BalancedSep H (fun v => if v ∈ st.P i then w v else 0)) : Finset V :=
  st.B ∪ Finset.univ.biUnion fun i => (sep i).S ∩ st.P i

private def dyadicStepP [Fintype V] [DecidableEq V] {H : Hypergraph V E} {w : V → ℕ} {t : ℕ}
    {st : DyadicState H w t}
    (sep : ∀ i : Fin (2 ^ t), BalancedSep H (fun v => if v ∈ st.P i then w v else 0))
    (j : Fin (2 ^ (t + 1))) : Finset V :=
  if j.val % 2 = 0 then st.P (dyadicParent t j) ∩ (sep (dyadicParent t j)).A₀
  else st.P (dyadicParent t j) ∩ (sep (dyadicParent t j)).B₀

private theorem dyadicStep_card_B [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    {w : V → ℕ} {t : ℕ} {st : DyadicState H w t}
    (sep : ∀ i : Fin (2 ^ t), BalancedSep H (fun v => if v ∈ st.P i then w v else 0)) :
    (dyadicStepB sep).card ≤ (2 ^ (t + 1) - 1) * (H.treewidth + 1) := by
  have h2 : (Finset.univ.biUnion fun i => (sep i).S ∩ st.P i).card ≤
      2 ^ t * (H.treewidth + 1) :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun i _ =>
        (Finset.card_le_card Finset.inter_subset_left).trans (sep i).hS).trans
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_refl])
  have h1 := Finset.card_union_le st.B (Finset.univ.biUnion fun i => (sep i).S ∩ st.P i)
  have h3 := st.card_B
  have hp : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have heq : (2 ^ t - 1) * (H.treewidth + 1) + 2 ^ t * (H.treewidth + 1) =
      (2 ^ (t + 1) - 1) * (H.treewidth + 1) := by
    rw [Nat.pow_succ, ← Nat.add_mul]
    congr 1
    omega
  dsimp only [dyadicStepB]
  omega

private theorem dyadicStep_disjoint_PB [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    {w : V → ℕ} {t : ℕ} {st : DyadicState H w t}
    (sep : ∀ i : Fin (2 ^ t), BalancedSep H (fun v => if v ∈ st.P i then w v else 0))
    (j : Fin (2 ^ (t + 1))) : Disjoint (dyadicStepP sep j) (dyadicStepB sep) := by
  refine Finset.disjoint_left.mpr fun v hvP hvB => ?_
  dsimp only [dyadicStepP] at hvP
  have hvPi : v ∈ st.P (dyadicParent t j) := by
    split_ifs at hvP <;> exact (Finset.mem_inter.mp hvP).1
  rcases Finset.mem_union.mp hvB with hvB0 | hvS
  · exact Finset.disjoint_left.mp (st.disjoint_PB _) hvPi hvB0
  · obtain ⟨i', _, hvi'⟩ := Finset.mem_biUnion.mp hvS
    obtain ⟨hvSi', hvPi'⟩ := Finset.mem_inter.mp hvi'
    rcases eq_or_ne (dyadicParent t j) i' with rfl | hne
    · split_ifs at hvP
      · exact Finset.disjoint_left.mp (sep _).hAS (Finset.mem_inter.mp hvP).2 hvSi'
      · exact Finset.disjoint_left.mp (sep _).hBS (Finset.mem_inter.mp hvP).2 hvSi'
    · exact Finset.disjoint_left.mp (st.disjoint_PP _ _ hne) hvPi hvPi'

private theorem dyadicStep_disjoint_PP [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    {w : V → ℕ} {t : ℕ} {st : DyadicState H w t}
    (sep : ∀ i : Fin (2 ^ t), BalancedSep H (fun v => if v ∈ st.P i then w v else 0))
    {j₁ j₂ : Fin (2 ^ (t + 1))} (hne : j₁ ≠ j₂) :
    Disjoint (dyadicStepP sep j₁) (dyadicStepP sep j₂) := by
  dsimp only [dyadicStepP]
  by_cases hi : dyadicParent t j₁ = dyadicParent t j₂
  · have hmod : j₁.val % 2 ≠ j₂.val % 2 := fun hm =>
      hne <| Fin.ext (by have : j₁.val / 2 = j₂.val / 2 := congrArg Fin.val hi; omega)
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hmod
    · exact (sep (dyadicParent t j₁)).hAB.mono Finset.inter_subset_right
        (hi ▸ Finset.inter_subset_right)
    · exact (sep (dyadicParent t j₁)).hAB.symm.mono Finset.inter_subset_right
        (hi ▸ Finset.inter_subset_right)
    · omega
  · exact (st.disjoint_PP _ _ hi).mono (by split_ifs <;> exact Finset.inter_subset_left)
      (by split_ifs <;> exact Finset.inter_subset_left)

private theorem dyadicStep_union_eq [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    {w : V → ℕ} {t : ℕ} {st : DyadicState H w t}
    (sep : ∀ i : Fin (2 ^ t), BalancedSep H (fun v => if v ∈ st.P i then w v else 0)) :
    dyadicStepB sep ∪ Finset.univ.biUnion (dyadicStepP sep) = Finset.univ := by
  refine Finset.eq_univ_of_forall fun v => ?_
  have hv0 : v ∈ st.B ∪ Finset.univ.biUnion st.P := st.union_eq.symm ▸ Finset.mem_univ v
  rcases Finset.mem_union.mp hv0 with hvB | hvP
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvB)
  · obtain ⟨i, _, hvPi⟩ := Finset.mem_biUnion.mp hvP
    by_cases hvSi : v ∈ (sep i).S
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hvSi, hvPi⟩⟩))
    · have hmemAB : v ∈ (sep i).A₀ ∪ (sep i).B₀ :=
        (sep i).hunAB.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvSi⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      rcases Finset.mem_union.mp hmemAB with hvA | hvB₀
      · refine ⟨⟨2 * i.val, by rw [Nat.pow_succ, mul_comm]; omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [dyadicStepP]
        rw [ite_eq_left (dyadicParent_even t i).2, (dyadicParent_even t i).1]
        exact Finset.mem_inter.mpr ⟨hvPi, hvA⟩
      · refine ⟨⟨2 * i.val + 1, by rw [Nat.pow_succ, mul_comm]; omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [dyadicStepP]
        rw [ite_eq_right (dyadicParent_odd t i).2, (dyadicParent_odd t i).1]
        exact Finset.mem_inter.mpr ⟨hvPi, hvB₀⟩

private theorem dyadicStep_weight_le [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    {w : V → ℕ} {t : ℕ} {st : DyadicState H w t}
    (sep : ∀ i : Fin (2 ^ t), BalancedSep H (fun v => if v ∈ st.P i then w v else 0))
    (j : Fin (2 ^ (t + 1))) :
    3 ^ (t + 1) * (∑ v ∈ dyadicStepP sep j, w v) ≤ 2 ^ (t + 1) * (∑ v : V, w v) := by
  set i := dyadicParent t j
  have hsum_inter : ∀ X : Finset V,
      ∑ v ∈ st.P i ∩ X, w v = ∑ v ∈ X, if v ∈ st.P i then w v else 0 := fun X => by
    rw [Finset.inter_comm, ← Finset.sum_filter]
    exact Finset.sum_congr
      (by ext v; simp only [Finset.mem_inter, Finset.mem_filter]) fun _ _ => rfl
  have hPi_sum : (∑ v : V, if v ∈ st.P i then w v else 0) = ∑ v ∈ st.P i, w v := by
    simpa only [Finset.inter_univ] using (hsum_inter Finset.univ).symm
  have hstep : 3 * (∑ v ∈ dyadicStepP sep j, w v) ≤ 2 * (∑ v ∈ st.P i, w v) := by
    dsimp only [dyadicStepP]
    split_ifs
    · rw [hsum_inter, ← hPi_sum]; exact (sep i).hwA
    · rw [hsum_inter, ← hPi_sum]; exact (sep i).hwB
  calc 3 ^ (t + 1) * (∑ v ∈ dyadicStepP sep j, w v)
      = 3 ^ t * (3 * (∑ v ∈ dyadicStepP sep j, w v)) := by rw [pow_succ]; ring
    _ ≤ 3 ^ t * (2 * (∑ v ∈ st.P i, w v)) := Nat.mul_le_mul_left _ hstep
    _ = 2 * (3 ^ t * (∑ v ∈ st.P i, w v)) := by ring
    _ ≤ 2 * (2 ^ t * (∑ v : V, w v)) := Nat.mul_le_mul_left _ (st.weight_le i)
    _ = 2 ^ (t + 1) * (∑ v : V, w v) := by rw [pow_succ]; ring

private theorem dyadicStep_edge_covered [Fintype V] [DecidableEq V] {H : Hypergraph V E}
    {w : V → ℕ} {t : ℕ} {st : DyadicState H w t}
    (sep : ∀ i : Fin (2 ^ t), BalancedSep H (fun v => if v ∈ st.P i then w v else 0)) (e : E) :
    ∃ j : Fin (2 ^ (t + 1)), H.edge e ⊆ dyadicStepB sep ∪ dyadicStepP sep j := by
  obtain ⟨i, hi⟩ := st.edge_covered e
  have hcover : ∀ (X : Finset V) (j : Fin (2 ^ (t + 1))),
      dyadicStepP sep j = st.P i ∩ X → H.edge e ⊆ X ∪ (sep i).S →
      H.edge e ⊆ dyadicStepB sep ∪ dyadicStepP sep j := fun X j hj heX v hv => by
    rcases Finset.mem_union.mp (hi hv) with hvB | hvPi
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvB)
    · rcases Finset.mem_union.mp (heX hv) with hvX | hvS
      · exact Finset.mem_union_right _ (hj.symm ▸ Finset.mem_inter.mpr ⟨hvPi, hvX⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hvS, hvPi⟩⟩))
  rcases (sep i).hedge₀ e with heA | heB
  · exact ⟨⟨2 * i.val, by rw [Nat.pow_succ, mul_comm]; omega⟩,
      hcover (sep i).A₀ _ (by
        dsimp only [dyadicStepP]
        rw [ite_eq_left (dyadicParent_even t i).2, (dyadicParent_even t i).1]) heA⟩
  · exact ⟨⟨2 * i.val + 1, by rw [Nat.pow_succ, mul_comm]; omega⟩,
      hcover (sep i).B₀ _ (by
        dsimp only [dyadicStepP]
        rw [ite_eq_right (dyadicParent_odd t i).2, (dyadicParent_odd t i).1]) heB⟩

private theorem dyadic_step [Fintype V] [DecidableEq V] {H : Hypergraph V E} {w : V → ℕ} {t : ℕ}
    (st : DyadicState H w t) : Nonempty (DyadicState H w (t + 1)) :=
  let sep := fun i => chooseBalancedSep H (fun v => if v ∈ st.P i then w v else 0)
  ⟨{ B := dyadicStepB sep
     P := dyadicStepP sep
     card_B := dyadicStep_card_B sep
     disjoint_PB := dyadicStep_disjoint_PB sep
     disjoint_PP := fun _ _ h => dyadicStep_disjoint_PP sep h
     union_eq := dyadicStep_union_eq sep
     weight_le := dyadicStep_weight_le sep
     edge_covered := dyadicStep_edge_covered sep }⟩

private theorem exists_dyadic_partition_aux [Fintype V] [DecidableEq V]
    (H : Hypergraph V E) (w : V → ℕ) : ∀ t : ℕ, Nonempty (DyadicState H w t)
  | 0 => dyadic_base H w
  | t + 1 => dyadic_step (Classical.choice (exists_dyadic_partition_aux H w t))

/-- **Dyadic `2^t`-way balanced treewidth partition and cut-rank ceiling:** for every finite
hypergraph `H`, weight `w : V → ℕ`, and depth `t`, there exist a separator `B` of size at most
`(2^t - 1) * (H.treewidth + 1)` and a `2^t`-way partition `π : V → Fin (2^t)` whose non-separator
parts each have weight at most `(2/3)^t * W`, such that every crossing hyperedge hits `B` and every
`H`-supported matrix `M` over any field `K` satisfies `kWayMatrixCutRankMax M π ≤ B.card`. -/
theorem exists_dyadic_balanced_treewidth_partition [Fintype V] [DecidableEq V]
    (H : Hypergraph V E) (w : V → ℕ) (t : ℕ) :
    ∃ (B : Finset V) (π : V → Fin (2 ^ t)),
      B.card ≤ (2 ^ t - 1) * (H.treewidth + 1) ∧
      (∀ c : Fin (2 ^ t), 3 ^ t * (∑ v ∈ part π c \ B, w v) ≤ 2 ^ t * (∑ v : V, w v)) ∧
      (∀ e : E, Crosses H π e → ¬Disjoint (H.edge e) B) ∧
      ∀ {K : Type*} [Field K] (M : Matrix V V K), H.SupportedOn M →
        kWayMatrixCutRankMax M π ≤ B.card := by
  classical
  obtain ⟨st⟩ := exists_dyadic_partition_aux H w t
  let zero : Fin (2 ^ t) := ⟨0, pow_pos (by decide) t⟩
  let π : V → Fin (2 ^ t) := fun v =>
    if h : ∃ i, v ∈ st.P i then Classical.choose h else zero
  have hmem_part : ∀ c : Fin (2 ^ t), part π c \ st.B = st.P c := fun c => by
    ext v
    simp only [Finset.mem_sdiff, mem_part]
    refine ⟨fun ⟨hπ, hvB⟩ => ?_, fun hvPc => ?_⟩
    · rcases Finset.mem_union.mp (st.union_eq.symm ▸ Finset.mem_univ v) with h1 | h2
      · exact absurd h1 hvB
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2
        have hex : ∃ i, v ∈ st.P i := ⟨i, hi⟩
        have hπ_eq : π v = Classical.choose hex := dite_eq_left hex
        have hch := Classical.choose_spec hex
        rwa [← hπ_eq, hπ] at hch
    · have hex : ∃ i, v ∈ st.P i := ⟨c, hvPc⟩
      have hch := Classical.choose_spec hex
      have hci : Classical.choose hex = c := by_contra fun hne =>
        Finset.disjoint_left.mp (st.disjoint_PP _ _ hne) hch hvPc
      exact ⟨(dite_eq_left hex).trans hci, Finset.disjoint_left.mp (st.disjoint_PB c) hvPc⟩
  have hno_cross : ∀ e : E, ∀ u ∈ H.edge e, ∀ v ∈ H.edge e,
      u ∉ st.B → v ∉ st.B → π u = π v := fun e u hu v hv huB hvB => by
    obtain ⟨i, hi⟩ := st.edge_covered e
    have huπ := (mem_part π i u).mp (Finset.mem_sdiff.mp
      ((hmem_part i).symm ▸ (Finset.mem_union.mp (hi hu)).resolve_left huB)).1
    have hvπ := (mem_part π i v).mp (Finset.mem_sdiff.mp
      ((hmem_part i).symm ▸ (Finset.mem_union.mp (hi hv)).resolve_left hvB)).1
    exact huπ.trans hvπ.symm
  obtain ⟨hcross, hrank⟩ := crosses_and_kWayMatrixCutRankMax_le_of_separator st.B π hno_cross
  exact ⟨st.B, π, st.card_B, fun c => by rw [hmem_part c]; exact st.weight_le c, hcross, hrank⟩

end BagSeparators

end Cslib.HypergraphMultiCut
