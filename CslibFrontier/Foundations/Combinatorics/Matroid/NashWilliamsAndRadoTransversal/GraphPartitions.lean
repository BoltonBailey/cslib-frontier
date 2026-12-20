/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Matroid.Graphic
public import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Graph Partitions, Cycle-Matroid Bridges, and Arboricity Helpers

Pure-`Foundations` combinatorial lemmas supporting the Nash-Williams–Tutte spanning-tree packing
and Nash-Williams exact graph arboricity theorems ([NashWilliams1961]; [Tutte1961];
[Edmonds1965Lehman]; [NashWilliams1964]):

* Connected-component partitions (`componentFinpartition`) and cycle-matroid rank/component
  bridges for `Cslib.ForMathlib.SimpleGraph.cycleMatroid`.
* Double-counting `2k`-edge-cut lower bounds, `K_n` partition-cross-edge thresholds, and the
  computable ceiling characterization of `graphArboricity`.

## Main definitions

* `Cslib.Combinatorics.MatroidDuality.componentFinpartition`: connected-component `Finpartition` of
  a finite simple graph `H`.

## Main results

* `Cslib.Combinatorics.MatroidDuality.partitionCrossEdges_ge_of_two_mul_edgeCut_le`,
  `Cslib.Combinatorics.MatroidDuality.partitionCrossEdges_completeGraph_iff`: crossing-edge bounds
  for `2k`-edge-connected graphs and complete graphs.
* `Cslib.Combinatorics.MatroidDuality.graphArboricity_le_iff_inducedEdgeFinset`: induced-edge
  characterization of `graphArboricity G ≤ k`.

## References

* [J. Edmonds, *Lehman's Switching Game and a Theorem of Tutte and
  Nash-Williams*][Edmonds1965Lehman] (*J. Res. Nat. Bur. Standards Sect. B* 69B(1–2), 1965,
  pp. 73–77)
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
open Cslib.ForMathlib.SimpleGraph
  (cycleMatroid cycleMatroid_indep_iff cycleMatroid_isBase_iff cycleMatroid_eRk)

universe u

/-! ### Shared finite-graph partition and cycle-matroid helpers -/

/-- Summing `C.card - 1` across the parts of a `Finpartition s` equals `s.card - P.parts.card`. -/
theorem sum_card_parts_sub_one {V : Type u} [DecidableEq V] {s : Finset V} (P : Finpartition s) :
    ∑ C ∈ P.parts, (C.card - 1) = s.card - P.parts.card := by
  rw [Finset.sum_tsub_distrib P.parts fun C hC => Finset.card_pos.mpr (P.nonempty_of_mem_parts hC),
    P.sum_card_parts, Finset.sum_const, smul_eq_mul, mul_one]

section GraphHelpers

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Connected-component `Finpartition` of `Finset.univ` induced by reachability in `H`. -/
def componentFinpartition (H : SimpleGraph V) [DecidableRel H.Adj] :
    Finpartition (Finset.univ : Finset V) :=
  @Finpartition.ofSetoid V _ _ H.reachableSetoid (inferInstanceAs (DecidableRel H.Reachable))

/-- The number of parts in `componentFinpartition H` equals `Fintype.card H.ConnectedComponent`. -/
theorem card_parts_componentFinpartition (H : SimpleGraph V) [DecidableRel H.Adj] :
    (componentFinpartition H).parts.card = Fintype.card H.ConnectedComponent := by
  let _ : DecidableRel H.reachableSetoid.r := inferInstanceAs (DecidableRel H.Reachable)
  let P := Finpartition.ofSetoid H.reachableSetoid
  have hpart_eq (u w : V) : P.part u = P.part w ↔ H.Reachable u w :=
    (P.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ w)).symm.trans
      ((Finpartition.mem_part_ofSetoid_iff_rel (s := H.reachableSetoid)).trans
        ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩)
  change P.parts.card = Fintype.card H.ConnectedComponent
  refine (Finset.card_bij
    (fun c _ =>
      SimpleGraph.ConnectedComponent.lift P.part (fun u w p _ => (hpart_eq u w).mpr ⟨p⟩) c)
    (fun c _ => SimpleGraph.ConnectedComponent.ind (fun v => P.part_mem.mpr (Finset.mem_univ v)) c)
    (fun c₁ _ c₂ _ heq => by
      revert heq
      exact SimpleGraph.ConnectedComponent.ind₂
        (fun u w h => SimpleGraph.ConnectedComponent.sound ((hpart_eq u w).mp h)) c₁ c₂)
    (fun C hC =>
      let ⟨v, hvC⟩ := P.nonempty_of_mem_parts hC
      ⟨H.connectedComponentMk v, Finset.mem_univ _, P.part_eq_of_mem hC hvC⟩)).symm

/-- Cycle-matroid rank of an edge finset `F ⊆ G.edgeSet` in terms of the connected components of
`SimpleGraph.fromEdgeSet F`. -/
theorem cycleMatroid_eRk_finset (G : SimpleGraph V) {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    (cycleMatroid G).eRk (F : Set (Sym2 V)) =
      ((Fintype.card V -
        Fintype.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent : ℕ) :
          ℕ∞) := by
  rw [cycleMatroid_eRk, inf_of_le_left (SimpleGraph.fromEdgeSet_le_of_subset hF),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Adjacent vertices `u, w` in `H` lie in a common connected-component part of
`componentFinpartition H`. -/
theorem exists_part_componentFinpartition_of_adj (H : SimpleGraph V) [DecidableRel H.Adj] {u w : V}
    (hadj : H.Adj u w) :
    ∃ C ∈ (componentFinpartition H).parts, ∀ v ∈ s(u, w), v ∈ C := by
  let _ : DecidableRel H.reachableSetoid.r := inferInstanceAs (DecidableRel H.Reachable)
  let P := Finpartition.ofSetoid H.reachableSetoid
  have hu : u ∈ P.part u := P.mem_part (Finset.mem_univ u)
  have hw : w ∈ P.part u :=
    (Finpartition.mem_part_ofSetoid_iff_rel (s := H.reachableSetoid)).mpr hadj.reachable
  refine ⟨P.part u, P.part_mem.mpr (Finset.mem_univ u), fun v hv => ?_⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

end GraphHelpers

/-! ### Cross-partition edges, cycle-matroid bases, and `2k`-edge-cut / `K_n` bounds -/

/-- Membership characterization for `partitionCrossEdges`. -/
theorem mem_partitionCrossEdges {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} {e : Sym2 V} :
    e ∈ partitionCrossEdges G P ↔ e ∈ G.edgeFinset ∧ ¬ ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C :=
  Finset.mem_filter

/-- Edges crossing `componentFinpartition H` cannot belong to `H.edgeSet`. -/
theorem notMem_edgeSet_of_mem_partitionCrossEdges_componentFinpartition {V : Type u} [Fintype V]
    [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] {e : Sym2 V}
    (he : e ∈ partitionCrossEdges G (componentFinpartition H)) :
    e ∉ H.edgeSet := by
  induction e using Sym2.ind with
  | _ u w =>
    intro heH
    obtain ⟨C, hCP, hall⟩ := exists_part_componentFinpartition_of_adj H heH
    exact (mem_partitionCrossEdges.mp he).2 ⟨C, hCP, hall⟩

/-- For a connected finite graph `G`, `k` pairwise edge-disjoint spanning trees correspond
bijectively to `k` pairwise disjoint bases of `cycleMatroid G`. -/
theorem exists_disjoint_spanningTree_iff_isBase {V : Type u} [Finite V]
    {G : SimpleGraph V} (hGconn : G.Connected) (k : ℕ) :
    (∃ T : Fin k → SimpleGraph V,
        (∀ i : Fin k, T i ≤ G ∧ (T i).IsTree) ∧
        Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
      ∃ B : Fin k → Set (Sym2 V),
        (∀ i : Fin k, (cycleMatroid G).IsBase (B i)) ∧
        Pairwise (Function.onFun Disjoint B) := by
  constructor
  · rintro ⟨T, hT, hDisjT⟩
    exact ⟨fun i => (T i).edgeSet, fun i => (cycleMatroid_isBase_iff hGconn).mpr
      ⟨SimpleGraph.edgeSet_mono (hT i).1,
        by simpa only [SimpleGraph.fromEdgeSet_edgeSet] using (hT i).2⟩, hDisjT⟩
  · rintro ⟨B, hBase, hDisjB⟩
    have hB i := (cycleMatroid_isBase_iff hGconn).mp (hBase i)
    refine ⟨fun i => SimpleGraph.fromEdgeSet (B i),
      fun i => ⟨SimpleGraph.fromEdgeSet_le_of_subset (hB i).1, (hB i).2⟩, fun i j hij => ?_⟩
    dsimp only
    rw [Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hB i).1,
      Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hB j).1]
    exact hDisjB hij

/-- Removing cross-partition edges leaves at least `P.parts.card` connected components. -/
theorem card_parts_le_card_connectedComponent_intra {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V)) :
    P.parts.card ≤
      Fintype.card (SimpleGraph.fromEdgeSet
        ((G.edgeFinset \ partitionCrossEdges G P : Finset (Sym2 V)) :
          Set (Sym2 V))).ConnectedComponent := by
  let H := SimpleGraph.fromEdgeSet
    ((G.edgeFinset \ partitionCrossEdges G P : Finset (Sym2 V)) : Set (Sym2 V))
  have hreach_mem {C : Finset V} (hCP : C ∈ P.parts) {v w : V} (hvC : v ∈ C)
      (hvw : H.Reachable v w) : w ∈ C := by
    rcases hvw with ⟨p⟩
    induction p with
    | nil => exact hvC
    | @cons x z _ hadj _ ih =>
      have hmem := Finset.mem_sdiff.mp ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
      obtain ⟨C', hC'P, hC'e⟩ := by_contra fun hnot =>
        hmem.2 (mem_partitionCrossEdges.mpr ⟨hmem.1, hnot⟩)
      exact ih ((P.eq_of_mem_parts hC'P hCP (hC'e x (Sym2.mem_mk_left x z)) hvC) ▸
        hC'e z (Sym2.mem_mk_right x z))
  let toComp (C : {X // X ∈ P.parts}) : H.ConnectedComponent :=
    H.connectedComponentMk (P.nonempty_of_mem_parts C.property).choose
  have hto_inj : Function.Injective toComp := fun C₁ C₂ heq =>
    Subtype.ext (P.eq_of_mem_parts C₁.property C₂.property
      (hreach_mem C₁.property (P.nonempty_of_mem_parts C₁.property).choose_spec
        (SimpleGraph.ConnectedComponent.exact heq))
      (P.nonempty_of_mem_parts C₂.property).choose_spec)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective toComp hto_inj

/-- If every nontrivial vertex partition of a nonempty finite graph `G` has a crossing edge, then
`G` is connected. -/
theorem connected_of_nonempty_partitionCrossEdges {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpart : ∀ P : Finpartition (Finset.univ : Finset V),
      2 ≤ P.parts.card → (partitionCrossEdges G P).Nonempty) : G.Connected := by
  by_contra hGconn
  have hc_ne1 : Fintype.card G.ConnectedComponent ≠ 1 := fun h =>
    hGconn (SimpleGraph.card_connectedComponent_eq_one_iff.mp (Nat.card_eq_fintype_card.trans h))
  have hc_pos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos
  obtain ⟨_, he⟩ := hpart (componentFinpartition G) (by
    rw [card_parts_componentFinpartition G]
    omega)
  exact notMem_edgeSet_of_mem_partitionCrossEdges_componentFinpartition G G he
    (SimpleGraph.mem_edgeFinset.mp (mem_partitionCrossEdges.mp he).1)

/-- Double-counting bound: if every proper nonempty cut of `G` has at least `2 * k` edges, then
every vertex partition `P` has at least `k * (P.parts.card - 1)` crossing edges. -/
theorem partitionCrossEdges_ge_of_two_mul_edgeCut_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      2 * k ≤ (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ w ∈ Sᶜ, e = s(u, w)).card)
    (P : Finpartition (Finset.univ : Finset V)) :
    k * (P.parts.card - 1) ≤ (partitionCrossEdges G P).card := by
  by_cases hP_le1 : P.parts.card ≤ 1
  · rw [show P.parts.card - 1 = 0 by omega, Nat.mul_zero]
    exact Nat.zero_le _
  · let r (C : Finset V) (e : Sym2 V) : Prop := ∃ u ∈ C, ∃ w ∈ Cᶜ, e = s(u, w)
    have hdbl : P.parts.card • (2 * k) ≤ (partitionCrossEdges G P).card • 2 := by
      refine Finset.card_nsmul_le_card_nsmul (r := r) (fun C hCP => ?_) (fun e _ => ?_)
      · have hproper : C ≠ Finset.univ := fun hC_univ => by
          obtain ⟨C₁, hC₁, C₂, hC₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < P.parts.card)
          obtain ⟨C', hC'P, hC'ne⟩ : ∃ C' ∈ P.parts, C' ≠ C :=
            if h1 : C₁ = C then ⟨C₂, hC₂, fun h2 => hne12 (h1.trans h2.symm)⟩ else ⟨C₁, hC₁, h1⟩
          obtain ⟨x, hxC'⟩ := P.nonempty_of_mem_parts hC'P
          exact Finset.disjoint_left.mp (P.disjoint hC'P hCP hC'ne) hxC'
            (hC_univ ▸ Finset.mem_univ x)
        refine (hcut C (P.nonempty_of_mem_parts hCP) hproper).trans (Finset.card_le_card fun _ he =>
          ?_)
        rcases Finset.mem_filter.mp he with ⟨heG, u, huC, w, hwCc, rfl⟩
        refine Finset.mem_filter.mpr ⟨mem_partitionCrossEdges.mpr ⟨heG, ?_⟩,
          u, huC, w, hwCc, rfl⟩
        rintro ⟨C', hC'P, hall⟩
        exact (Finset.mem_compl.mp hwCc)
          ((P.eq_of_mem_parts hC'P hCP (hall u (Sym2.mem_mk_left u w)) huC) ▸
            hall w (Sym2.mem_mk_right u w))
      · induction e using Sym2.ind with
        | _ u w =>
          refine (Finset.card_le_card (t := {P.part u, P.part w}) fun C hC => ?_).trans
            Finset.card_le_two
          rcases Finset.mem_filter.mp hC with ⟨hCP, x, hxC, _, _, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_insert.mpr (.inl (P.part_eq_of_mem hCP hxC).symm)
          · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
              (P.part_eq_of_mem hCP hxC).symm))
    simp only [smul_eq_mul] at hdbl
    have hmul_le : 2 * (k * (P.parts.card - 1)) ≤ P.parts.card * (2 * k) :=
      (by ring : 2 * (k * (P.parts.card - 1)) = (P.parts.card - 1) * (2 * k)).trans_le
        (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
    omega

/-! ### Induced edges, `K_n` partition threshold, and computable graph arboricity -/

/-- Membership characterization for `inducedEdgeFinset`. -/
theorem mem_inducedEdgeFinset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdgeFinset G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  rw [inducedEdgeFinset, Finset.mem_inter, Finset.mem_sym2_iff]

/-- Twice the number of edges induced by `S` in the complete graph `⊤` equals `|S| * (|S| - 1)`. -/
theorem two_mul_card_inducedEdgeFinset_top {V : Type u} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    2 * (inducedEdgeFinset (⊤ : SimpleGraph V) S).card = S.card * (S.card - 1) := by
  have hcard : (inducedEdgeFinset (⊤ : SimpleGraph V) S).card = S.card.choose 2 := by
    rw [inducedEdgeFinset, ← SimpleGraph.filter_edgeFinset_toFinset_subset,
      SimpleGraph.card_filter_edgeFinset_toFinset_subset]
    have htop := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := (S : Set V))
    rw [← Set.toFinset_card (S : Set V), Finset.toFinset_coe] at htop
    rw [← htop]
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.induce_top]
  rw [hcard, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd

private theorem two_mul_card_partitionCrossEdges_top {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    2 * (partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P).card +
      (∑ C ∈ P.parts, C.card * (C.card - 1)) = n * (n - 1) := by
  let inside := inducedEdgeFinset (⊤ : SimpleGraph (Fin n))
  have h2top : 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) := by
    simpa only [inducedEdgeFinset, Finset.inter_eq_left.mpr fun _ _ =>
        Finset.mem_sym2_iff.mpr fun _ _ => Finset.mem_univ _,
      Finset.card_univ, Fintype.card_fin] using
      two_mul_card_inducedEdgeFinset_top (Finset.univ : Finset (Fin n))
  have hcross_eq : partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P =
      (⊤ : SimpleGraph (Fin n)).edgeFinset \ P.parts.biUnion inside := by
    ext e
    simp only [inside, Finset.mem_sdiff, Finset.mem_biUnion, mem_partitionCrossEdges,
      mem_inducedEdgeFinset]
    exact ⟨fun ⟨hG, h⟩ => ⟨hG, fun ⟨C, hC, _, hall⟩ => h ⟨C, hC, hall⟩⟩,
      fun ⟨hG, h⟩ => ⟨hG, fun ⟨C, hC, hall⟩ => h ⟨C, hC, hG, hall⟩⟩⟩
  have hdisj_in : (P.parts : Set (Finset (Fin n))).PairwiseDisjoint inside :=
    fun _ h₁ _ h₂ hne => Finset.disjoint_left.mpr fun e => by
      induction e using Sym2.ind with
      | _ u w =>
        exact fun he₁ he₂ => Finset.disjoint_left.mp (P.disjoint h₁ h₂ hne)
          ((mem_inducedEdgeFinset.mp he₁).2 u (Sym2.mem_mk_left u w))
          ((mem_inducedEdgeFinset.mp he₂).2 u (Sym2.mem_mk_left u w))
  have hcard : (partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P).card +
      ∑ C ∈ P.parts, (inside C).card = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    rw [hcross_eq, ← Finset.card_biUnion hdisj_in]
    exact Finset.card_sdiff_add_card_eq_card
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
  have h2in : 2 * (∑ C ∈ P.parts, (inside C).card) = ∑ C ∈ P.parts, C.card * (C.card - 1) :=
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun C _ =>
      two_mul_card_inducedEdgeFinset_top C)
  omega

private theorem sum_card_mul_pred_le {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (∑ C ∈ P.parts, C.card * (C.card - 1)) ≤ (n - P.parts.card + 1) * (n - P.parts.card) := by
  have hsum_sub : ∑ C ∈ P.parts, (C.card - 1) = n - P.parts.card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using sum_card_parts_sub_one P
  have hsq : ∑ C ∈ P.parts, (C.card - 1) * (C.card - 1) ≤
      (n - P.parts.card) * (n - P.parts.card) := by
    rw [← hsum_sub, Finset.sum_mul]
    exact Finset.sum_le_sum fun C hC => Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := fun D : Finset (Fin n) => D.card - 1)
        (fun _ _ => Nat.zero_le _) hC)
  have hsplit : ∑ C ∈ P.parts, C.card * (C.card - 1) =
      (∑ C ∈ P.parts, (C.card - 1) * (C.card - 1)) + ∑ C ∈ P.parts, (C.card - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (Finset.card_pos.mpr (P.nonempty_of_mem_parts hC))]
  rw [hsplit, hsum_sub, Nat.add_one_mul]
  omega

/-- The Nash-Williams partition-crossing condition holds for `K_n` (`2 ≤ n`) at parameter `k` if
and only if `k ≤ n / 2`. -/
theorem partitionCrossEdges_completeGraph_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      k * (P.parts.card - 1) ≤ (partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P).card) ↔
      k ≤ n / 2 := by
  constructor
  · intro hpart
    have hbot := two_mul_card_partitionCrossEdges_top (n := n) ⊥
    have hsum0 : ∑ C ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts,
        C.card * (C.card - 1) = 0 :=
      Finset.sum_eq_zero fun C hC => by
        obtain ⟨_, _, rfl⟩ := Finpartition.mem_bot_iff.mp hC
        simp
    have hle := hpart ⊥
    rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin] at hle
    have hmul : 2 * k * (n - 1) ≤ n * (n - 1) := by
      have := Nat.mul_le_mul_left 2 hle
      linarith
    have h2k : 2 * k ≤ n := Nat.le_of_mul_le_mul_right hmul (by omega)
    omega
  · intro hk P
    by_cases hP_le1 : P.parts.card ≤ 1
    · rw [show P.parts.card - 1 = 0 by omega, Nat.mul_zero]
      exact Nat.zero_le _
    · have hP_le_n : P.parts.card ≤ n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using P.card_parts_le_card
      have hedge_split := two_mul_card_partitionCrossEdges_top P
      have hconv := sum_card_mul_pred_le P
      set p := P.parts.card
      have hid_nat : (n - p + 1) * (n - p) + (p - 1) * (2 * n - p) = n * (n - 1) := by
        zify [hP_le_n, show 1 ≤ p by omega, show p ≤ 2 * n by omega, show 1 ≤ n by omega]
        ring
      have hprod_ge : 2 * (k * (p - 1)) ≤ (p - 1) * (2 * n - p) :=
        (by ring : 2 * (k * (p - 1)) = (p - 1) * (2 * k)).trans_le
          (Nat.mul_le_mul_left (p - 1) (by omega))
      omega

/-- Edge-disjoint decompositions of `G` into `k` forests correspond bijectively to partitions of
`G.edgeFinset` into `k` independent sets of `cycleMatroid G`. -/
theorem exists_forest_partition_iff_cycleMatroid {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ F : Fin k → SimpleGraph V,
        (∀ i : Fin k, F i ≤ G ∧ (F i).IsAcyclic) ∧
        (Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (⋃ i : Fin k, (F i).edgeSet) = G.edgeSet) ↔
      ∃ I : Fin k → Finset (Sym2 V),
        (∀ i : Fin k, (cycleMatroid G).Indep (I i : Set (Sym2 V))) ∧
        Pairwise (Function.onFun Disjoint I) ∧
        Finset.univ.biUnion I = G.edgeFinset := by
  constructor
  · rintro ⟨F, hF, hDisjF, hUnionF⟩
    refine ⟨fun i => (Set.toFinite (F i).edgeSet).toFinset, fun i => ?_, fun i j hij => ?_, ?_⟩
    · rw [Set.Finite.coe_toFinset, cycleMatroid_indep_iff, SimpleGraph.fromEdgeSet_edgeSet]
      exact ⟨SimpleGraph.edgeSet_mono (hF i).1, (hF i).2⟩
    · rw [Function.onFun, ← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact hDisjF hij
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
        SimpleGraph.mem_edgeFinset, ← hUnionF, Set.mem_iUnion]
  · rintro ⟨I, hInd, hDisjI, hUnionI⟩
    have hI i := (cycleMatroid_indep_iff G).mp (hInd i)
    refine ⟨fun i => SimpleGraph.fromEdgeSet (I i : Set (Sym2 V)),
      fun i => ⟨SimpleGraph.fromEdgeSet_le_of_subset (hI i).1, (hI i).2⟩, fun i j hij => ?_, ?_⟩
    · dsimp only
      rw [Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hI i).1,
        Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hI j).1]
      exact Finset.disjoint_coe.mpr (hDisjI hij)
    · ext z
      simp only [Set.mem_iUnion,
        Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hI _).1,
        Finset.mem_coe, ← SimpleGraph.mem_edgeFinset, ← hUnionI, Finset.mem_biUnion,
        Finset.mem_univ, true_and]

/-- The graph formed by edges of `G` induced on a nonempty subset `S` has at least
`(|V| - |S|) + 1` connected components. -/
theorem card_connectedComponent_inducedEdgeFinset_ge {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hSne : S.Nonempty) :
    (Fintype.card V - S.card) + 1 ≤
      Fintype.card (SimpleGraph.fromEdgeSet
        (inducedEdgeFinset G S : Set (Sym2 V))).ConnectedComponent := by
  classical
  let H := SimpleGraph.fromEdgeSet (inducedEdgeFinset G S : Set (Sym2 V))
  have houtside_iso : ∀ v ∈ Sᶜ, ∀ w : V, H.Reachable v w → w = v := by
    rintro v hvSc w ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ z _ hadj _ =>
      exact absurd
        ((mem_inducedEdgeFinset.mp ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1).2
          v (Sym2.mem_mk_left v z))
        (Finset.mem_compl.mp hvSc)
  obtain ⟨s₀, hs₀S⟩ := hSne
  have hinj : Set.InjOn H.connectedComponentMk ((insert s₀ Sᶜ : Finset V) : Set V) := by
    intro x hx y hy heq
    have hr := SimpleGraph.ConnectedComponent.exact heq
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxSc
    · exact (Finset.mem_insert.mp (Finset.mem_coe.mp hy)).elim Eq.symm fun hySc =>
        houtside_iso y hySc x hr.symm
    · exact (houtside_iso x hxSc y hr).symm
  calc (Fintype.card V - S.card) + 1 = Sᶜ.card + 1 := by rw [Finset.card_compl]
    _ = (insert s₀ Sᶜ).card :=
        (Finset.card_insert_of_notMem fun h => (Finset.mem_compl.mp h) hs₀S).symm
    _ = ((insert s₀ Sᶜ).image H.connectedComponentMk).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card H.ConnectedComponent := Finset.card_le_univ _

/-- Ceiling-division characterization: `⌈m / d⌉ ≤ k` iff `m ≤ k * d` for `1 ≤ d`. -/
theorem ceilDiv_le_iff {m d k : ℕ} (hd : 1 ≤ d) :
    (m + d - 1) / d ≤ k ↔ m ≤ k * d := by
  have := Nat.mul_comm k d
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  omega

/-- `graphArboricity G ≤ k` iff every vertex subset `S` with `2 ≤ S.card` induces at most
`k * (S.card - 1)` edges in `G`. -/
theorem graphArboricity_le_iff_inducedEdgeFinset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    graphArboricity G ≤ k ↔
      ∀ S : Finset V, 2 ≤ S.card → (inducedEdgeFinset G S).card ≤ k * (S.card - 1) := by
  rw [graphArboricity, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun S => imp_congr_right fun hS2 => ?_
  rw [show (inducedEdgeFinset G S).card + S.card - 2 =
      (inducedEdgeFinset G S).card + (S.card - 1) - 1 by omega]
  exact ceilDiv_le_iff (by omega)

end Cslib.Combinatorics.MatroidDuality
