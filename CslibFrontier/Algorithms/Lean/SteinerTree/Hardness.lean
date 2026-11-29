/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SteinerTree.Graph
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum

/-!
# Combinatorial reduction from Vertex Cover to unit-weight Steiner tree

This module formalizes the standard combinatorial reduction from Vertex Cover to the unit-weight
graph Steiner tree problem (in the tradition of Karp's NP-completeness reduction [Karp1972]).

Given a finite simple graph `G` on `V`, construct the unit-weight graph `vcReductionGraph G` on
`VCVertex G` (isomorphic to `V ⊕ G.edgeFinset ⊕ Unit`):

* `orig v` for each original vertex `v : V`,
* `edge e` for each edge `e ∈ G.edgeFinset`,
* `root`, a single designated root vertex.

The edges of `vcReductionGraph G` connect `root` to `orig v` for every `v : V`, and connect
`edge e` to `orig v` whenever `v ∈ (e : Sym2 V)`. The terminal set consists of `root` and all
edge vertices `edge e`.

## Main results

* `exists_isVertexCover_iff_exists_isSteinerSubgraph`: `G` has a vertex cover of cardinality at
  most `k` if and only if `vcReductionGraph G` has a Steiner subgraph connecting `R` with at most
  `|E(G)| + k` edges.
* `vertexCoverNum_le_iff_graphSteinerOpt_le`: equivalence phrased directly in terms of Mathlib's
  `SimpleGraph.vertexCoverNum` and `SteinerTree.graphSteinerOpt` with unit edge weights.

## Scope and limitations

This module proves the combinatorial equivalence between Vertex Cover and unit-weight Steiner tree
instances. It does not formalize bit-string encodings or a Turing-machine polynomial-time
Karp-reduction certificate (tracked separately within #2904).

## References

* [R. M. Karp, *Reducibility among Combinatorial Problems*][Karp1972]
-/

public section

namespace Cslib.Algorithms.Lean.SteinerTree

open SimpleGraph

section Reduction

variable {V : Type*} [Fintype V]

/-- Vertex set of the unit-weight Steiner tree reduction from Vertex Cover on `G`: original
vertices `orig v`, edge-gadget terminals `edge e`, and a single root terminal `root`. -/
inductive VCVertex (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- An original vertex of `G` (Steiner candidate). -/
  | orig (v : V)
  /-- An edge-subdivision vertex corresponding to an edge of `G` (terminal). -/
  | edge (e : G.edgeFinset)
  /-- The designated root vertex (terminal). -/
  | root
  deriving DecidableEq

/-- Equivalence `VCVertex G ≃ V ⊕ G.edgeFinset ⊕ Unit`. -/
@[expose] def vcVertexEquiv (G : SimpleGraph V) [DecidableRel G.Adj] :
    VCVertex G ≃ V ⊕ G.edgeFinset ⊕ Unit where
  toFun
    | .orig v => Sum.inl v
    | .edge e => Sum.inr (Sum.inl e)
    | .root => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl v => .orig v
    | Sum.inr (Sum.inl e) => .edge e
    | Sum.inr (Sum.inr ()) => .root
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

instance instFintypeVCVertex (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (VCVertex G) :=
  Fintype.ofEquiv _ (vcVertexEquiv G).symm

/-- Adjacency relation of the Vertex Cover → Steiner tree reduction graph `H(G)`: `root` is
adjacent to every `orig v`, and each `edge e` is adjacent to `orig v` for both endpoints
`v ∈ (e : Sym2 V)`. -/
@[expose] def vcReductionAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    VCVertex G → VCVertex G → Prop
  | .root, .orig _ => True
  | .orig _, .root => True
  | .edge e, .orig v => v ∈ (e : Sym2 V)
  | .orig v, .edge e => v ∈ (e : Sym2 V)
  | _, _ => False

instance instDecidableRelVCReductionAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (vcReductionAdj G)
  | .root, .orig _ => isTrue trivial
  | .orig _, .root => isTrue trivial
  | .edge e, .orig v => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | .orig v, .edge e => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | .root, .root | .root, .edge _ | .edge _, .root | .edge _, .edge _ | .orig _, .orig _ =>
    isFalse id

/-- The unit-weight reduction graph `H(G)` for Vertex Cover → Steiner tree. -/
@[expose] def vcReductionGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (VCVertex G) where
  Adj := vcReductionAdj G
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

instance instDecidableRelVCReductionGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (vcReductionGraph G).Adj :=
  instDecidableRelVCReductionAdj G

/-- Predicate characterizing a terminal list `R` enumerating `{root} ∪ {edge e | e ∈ E(G)}`. -/
@[expose] def IsVCTerminalList (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : List (VCVertex G)) : Prop :=
  ∀ w : VCVertex G, w ∈ R ↔ w = .root ∨ ∃ e : G.edgeFinset, w = .edge e

/-- Every finite graph has a terminal list enumerating `{root} ∪ E(G)`. -/
theorem exists_isVCTerminalList (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ R : List (VCVertex G), IsVCTerminalList G R := by
  classical
  refine ⟨.root :: G.edgeFinset.attach.toList.map VCVertex.edge, fun w => ?_⟩
  simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
  constructor
  · rintro (rfl | ⟨e, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, rfl⟩
  · rintro (rfl | ⟨e, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, rfl⟩

/-- `vcReductionGraph G` is preconnected: every `orig v` is adjacent to `root`, and every `edge e`
is adjacent to its endpoints in `V`. -/
theorem vcReductionGraph_preconnected (G : SimpleGraph V) [DecidableRel G.Adj] :
    (vcReductionGraph G).Preconnected := by
  have hroot : ∀ x : VCVertex G, (vcReductionGraph G).Reachable x .root := by
    intro x
    cases x with
    | root => exact .refl _
    | orig v => exact Adj.reachable (show (vcReductionGraph G).Adj (.orig v) .root from trivial)
    | edge e =>
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u w =>
        have h1 : (vcReductionGraph G).Adj (.edge ⟨s(u, w), he⟩) (.orig u) := by
          simp [vcReductionGraph, vcReductionAdj]
        have h2 : (vcReductionGraph G).Adj (.orig u) .root := trivial
        exact h1.reachable.trans h2.reachable
  exact fun x y => (hroot x).trans (hroot y).symm

/-- Forward direction: a vertex cover `S` of `G` produces a Steiner subgraph of `vcReductionGraph G`
of size `|E(G)| + |S|`. -/
theorem exists_isSteinerSubgraph_of_isVertexCover {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : List (VCVertex G)} (hR : IsVCTerminalList G R) {S : Finset V}
    (hS : G.IsVertexCover (↑S : Set V)) :
    ∃ F : Finset (Sym2 (VCVertex G)),
      IsSteinerSubgraph (vcReductionGraph G) R F ∧ F.card ≤ G.edgeFinset.card + S.card := by
  classical
  have hcover : ∀ e : G.edgeFinset, ∃ v ∈ S, v ∈ (e : Sym2 V) := fun ⟨e, he⟩ => by
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.Adj u w := G.mem_edgeFinset.mp he
      rcases hS hadj with hu | hw
      · exact ⟨u, hu, by simp⟩
      · exact ⟨w, hw, by simp⟩
  choose coverV hcoverS hcoverMem using hcover
  let Froot : Finset (Sym2 (VCVertex G)) := S.image fun v => s(.root, .orig v)
  let Fedge : Finset (Sym2 (VCVertex G)) :=
    (Finset.univ : Finset G.edgeFinset).image fun e => s(.edge e, .orig (coverV e))
  let F := Froot ∪ Fedge
  have hF_sub : (↑F : Set (Sym2 (VCVertex G))) ⊆ (vcReductionGraph G).edgeSet := by
    intro x hx
    rcases Finset.mem_union.mp hx with hr | he
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
      exact (vcReductionGraph G).mem_edgeSet.mpr trivial
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he
      exact (vcReductionGraph G).mem_edgeSet.mpr (hcoverMem e)
  have hF_reach : ∀ w ∈ R, (fromEdgeSet (↑F : Set (Sym2 (VCVertex G)))).Reachable .root w := by
    intro w hw
    rcases (hR w).mp hw with rfl | ⟨e, rfl⟩
    · exact .refl _
    · have h1 : (fromEdgeSet (↑F : Set (Sym2 (VCVertex G)))).Adj .root (.orig (coverV e)) :=
        (fromEdgeSet_adj _).mpr ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (hcoverS e)), by simp⟩
      have h2 : (fromEdgeSet (↑F : Set (Sym2 (VCVertex G)))).Adj
          (.orig (coverV e)) (.edge e) :=
        (fromEdgeSet_adj _).mpr ⟨Finset.mem_union_right _
          (by rw [Sym2.eq_swap]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)), by simp⟩
      exact h1.reachable.trans h2.reachable
  have hF_card : F.card ≤ G.edgeFinset.card + S.card := by
    calc F.card ≤ Froot.card + Fedge.card := Finset.card_union_le _ _
      _ ≤ S.card + (Finset.univ : Finset G.edgeFinset).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = G.edgeFinset.card + S.card := by simp [Nat.add_comm]
  exact ⟨F, ⟨hF_sub, fun a ha b hb => (hF_reach a ha).symm.trans (hF_reach b hb)⟩, hF_card⟩

/-- Backward direction: a Steiner subgraph `F` of `vcReductionGraph G` yields a vertex cover `S`
of `G` with `|E(G)| + |S| ≤ |F|`. -/
theorem exists_isVertexCover_of_isSteinerSubgraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : List (VCVertex G)} (hR : IsVCTerminalList G R) {F : Finset (Sym2 (VCVertex G))}
    (hF : IsSteinerSubgraph (vcReductionGraph G) R F) :
    ∃ S : Finset V, G.IsVertexCover (↑S : Set V) ∧ G.edgeFinset.card + S.card ≤ F.card := by
  classical
  set HF : SimpleGraph (VCVertex G) := fromEdgeSet (↑F : Set (Sym2 (VCVertex G)))
  let S : Finset V := Finset.univ.filter fun v => HF.Reachable .root (.orig v)
  have hS_vc : G.IsVertexCover (↑S : Set V) := by
    intro u w hadj
    let e : G.edgeFinset := ⟨s(u, w), G.mem_edgeFinset.mpr hadj⟩
    have hreach : HF.Reachable (.edge e) .root :=
      hF.2 (.edge e) ((hR _).mpr (Or.inr ⟨e, rfl⟩)) .root ((hR _).mpr (Or.inl rfl))
    obtain ⟨p⟩ := hreach
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne (by simp)
    have hstep : HF.Adj (.edge e) p.snd := p.adj_snd hnil
    have hGstep : (vcReductionGraph G).Adj (.edge e) p.snd :=
      (vcReductionGraph G).mem_edgeSet.mp (hF.1 ((fromEdgeSet_adj _).mp hstep).1)
    have hreach_snd : HF.Reachable .root p.snd :=
      (hF.2 .root ((hR _).mpr (Or.inl rfl)) (.edge e) ((hR _).mpr (Or.inr ⟨e, rfl⟩))).trans
        hstep.reachable
    cases hp : p.snd with
    | orig v =>
      rw [hp] at hGstep hreach_snd
      have hv : v = u ∨ v = w := by simpa [e, vcReductionGraph, vcReductionAdj] using hGstep
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hreach_snd⟩
      rcases hv with rfl | rfl
      · exact Or.inl hvS
      · exact Or.inr hvS
    | edge _ => rw [hp] at hGstep; exact False.elim hGstep
    | root => rw [hp] at hGstep; exact False.elim hGstep
  -- Let `W` be the connected component of `root` in `HF`; it contains `root`, all `edge e`,
  -- and all `orig v` for `v ∈ S`.
  let W : Finset (VCVertex G) := Finset.univ.filter fun x => HF.Reachable .root x
  have hW_card : 1 + G.edgeFinset.card + S.card = W.card := by
    let Wroot : Finset (VCVertex G) := {.root}
    let Wedge : Finset (VCVertex G) := Finset.univ.image VCVertex.edge
    let Worig : Finset (VCVertex G) := S.image VCVertex.orig
    have hW_eq : W = Wroot ∪ Wedge ∪ Worig := by
      ext x
      simp only [W, Wroot, Wedge, Worig, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      cases x with
      | root => simp
      | edge e =>
        have hre : HF.Reachable .root (.edge e) :=
          hF.2 .root ((hR _).mpr (Or.inl rfl)) (.edge e) ((hR _).mpr (Or.inr ⟨e, rfl⟩))
        simp [hre]
      | orig v =>
        simp [S]
    have hd1 : Disjoint Wroot Wedge := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_singleton.mp hx1] at hx2
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
      cases h
    have hd2 : Disjoint (Wroot ∪ Wedge) Worig := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx2
      rcases Finset.mem_union.mp hx1 with h | h
      · exact nomatch Finset.mem_singleton.mp h
      · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases h'
    rw [hW_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton, Finset.card_image_of_injective _ (fun _ _ h => VCVertex.edge.inj h),
      Finset.card_image_of_injective _ (fun _ _ h => VCVertex.orig.inj h)]
    simp
  -- The subgraph of `HF` induced on `W` is connected, so it has at least `|W| - 1` edges.
  set HW : SimpleGraph W := HF.induce (↑W : Set (VCVertex G))
  have hHW_conn : HW.Connected := by
    have hrootW : VCVertex.root ∈ W :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩
    have : Nonempty W := ⟨⟨.root, hrootW⟩⟩
    refine ⟨fun a b => ?_⟩
    have hwalk_lift : ∀ {x y : VCVertex G} (p : HF.Walk x y) (hx : x ∈ W),
        HW.Reachable ⟨x, hx⟩ ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hx).2.trans p.reachable⟩⟩ := by
      intro x y p
      induction p with
      | nil => intro hx; exact .refl _
      | @cons u v w huv p ih =>
        intro hu
        have hv : v ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hu).2.trans huv.reachable⟩
        exact (Adj.reachable (show HW.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)).trans (ih hv)
    obtain ⟨pa⟩ := (Finset.mem_filter.mp a.property).2
    obtain ⟨pb⟩ := (Finset.mem_filter.mp b.property).2
    exact (hwalk_lift pa hrootW).symm.trans (hwalk_lift pb hrootW)
  have hcard_le := hHW_conn.card_vert_le_card_edgeSet_add_one
  have hHW_edges_le : Nat.card HW.edgeSet ≤ F.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    let emb : Sym2 W ↪ Sym2 (VCVertex G) :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hsub : HW.edgeFinset.map emb ⊆ F := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : HF.Adj a.val b.val := HW.mem_edgeFinset.mp he
        exact ((fromEdgeSet_adj _).mp hadj).1
    calc HW.edgeFinset.card = (HW.edgeFinset.map emb).card := (Finset.card_map emb).symm
      _ ≤ F.card := Finset.card_le_card hsub
  have hW_natCard : Nat.card W = W.card := by simp
  rw [hW_natCard] at hcard_le
  exact ⟨S, hS_vc, by omega⟩

/-- **Exact combinatorial equivalence for Vertex Cover → unit-weight Steiner tree**:
`G` has a vertex cover of size `≤ k` if and only if `vcReductionGraph G` has a Steiner subgraph
connecting `R = {root} ∪ E(G)` of cardinality `≤ |E(G)| + k`. -/
theorem exists_isVertexCover_iff_exists_isSteinerSubgraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : List (VCVertex G)} (hR : IsVCTerminalList G R) (k : ℕ) :
    (∃ S : Finset V, G.IsVertexCover (↑S : Set V) ∧ S.card ≤ k) ↔
      ∃ F : Finset (Sym2 (VCVertex G)),
        IsSteinerSubgraph (vcReductionGraph G) R F ∧ F.card ≤ G.edgeFinset.card + k := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨F, hF, hFcard⟩ := exists_isSteinerSubgraph_of_isVertexCover hR hS
    exact ⟨F, hF, hFcard.trans (Nat.add_le_add_left hcard _)⟩
  · rintro ⟨F, hF, hFcard⟩
    obtain ⟨S, hS, hScard⟩ := exists_isVertexCover_of_isSteinerSubgraph hR hF
    exact ⟨S, hS, by omega⟩

/-- **Optimum equivalence**: `G.vertexCoverNum ≤ k` if and only if the unit-weight graph Steiner
optimum of `vcReductionGraph G` on `R = {root} ∪ E(G)` is at most `|E(G)| + k`. -/
theorem vertexCoverNum_le_iff_graphSteinerOpt_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : List (VCVertex G)} (hR : IsVCTerminalList G R) (k : ℕ) :
    G.vertexCoverNum ≤ k ↔
      graphSteinerOpt (fun _ => 1) (vcReductionGraph G) R ≤ G.edgeFinset.card + k := by
  classical
  have hunit : ∀ F : Finset (Sym2 (VCVertex G)), F.sum (fun _ => (1 : ℕ)) = F.card := by
    intro F; simp
  constructor
  · intro hvc
    obtain ⟨s, hscard, hs⟩ := G.vertexCoverNum_exists
    have hs_le : s.encard ≤ (k : ℕ∞) := hscard ▸ hvc
    let S : Finset V := s.toFinset
    have hS_coe : (↑S : Set V) = s := Set.coe_toFinset s
    have hScard : S.card ≤ k := by
      have : (S.card : ℕ∞) ≤ k := by rwa [← Set.encard_coe_eq_coe_finsetCard, hS_coe]
      exact_mod_cast this
    obtain ⟨F, hF, hFcard⟩ :=
      (exists_isVertexCover_iff_exists_isSteinerSubgraph hR k).mp ⟨S, hS_coe.symm ▸ hs, hScard⟩
    exact (graphSteinerOpt_le (w := fun _ => 1) hF).trans (by rw [hunit]; exact hFcard)
  · intro hopt
    obtain ⟨F, hF, hFsum⟩ := exists_isSteinerSubgraph_sum_eq_graphSteinerOpt (w := fun _ => 1)
      (fun u v => (vcReductionGraph_preconnected G u v).some) R
    have hFcard : F.card ≤ G.edgeFinset.card + k := by
      rw [← hunit F, hFsum]; exact hopt
    obtain ⟨S, hS, hScard⟩ :=
      (exists_isVertexCover_iff_exists_isSteinerSubgraph hR k).mpr ⟨F, hF, hFcard⟩
    calc G.vertexCoverNum ≤ (↑S : Set V).encard := hS.vertexCoverNum_le
      _ = S.card := Set.encard_coe_eq_coe_finsetCard S
      _ ≤ k := by exact_mod_cast hScard

end Reduction

end Cslib.Algorithms.Lean.SteinerTree
