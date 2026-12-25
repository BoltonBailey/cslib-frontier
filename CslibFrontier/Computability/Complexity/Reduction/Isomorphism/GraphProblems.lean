/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CliqueCover
public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
public import CslibFrontier.Computability.Complexity.Problems.FeedbackArcSet
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.AnyEndpoints
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
import CslibFrontier.Computability.Complexity.Problems.Graph.Decoder
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.NatPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum -- shake: keep
import CslibFrontier.Tactic.PolyTime

/-!
# Paddability of the `NP`-complete graph problems

`Cslib.Complexity.Graph.pad` records a positive number `n` in a graph by one new edge, a loop at the
vertex `G.vertices.sum + n`. This vertex is not declared, because it exceeds the sum of the declared
ones, and `n` is read back by subtracting that sum. The construction serves every graph problem
here:

* a loop does not change the simple graph of an edge list
  (`Cslib.Complexity.Graph.toSimpleGraph_pad`), so the undirected problems are unaffected;
* a loop at an undeclared vertex is not an arc between declared vertices
  (`Cslib.Complexity.Graph.dirAdj_pad`), so the directed problems, in which a loop at a declared
  vertex would be a cycle, are unaffected too.

The padding thus uses that a `Cslib.Complexity.Graph` may list loops and edges at undeclared
vertices, which the problems disregard. All other data of an instance, such as its declared vertices
and its target number, are unchanged.

With the Berman–Hartmanis theorem for paddable languages
(`Cslib.Complexity.NPComplete.polyTimeIsomorphic_SAT_iff_paddable`), each of these `NP`-complete
problems is polynomial-time isomorphic to `SAT`, and hence to every other one.

## Source and adaptations

The isomorphism theorem is [Berman and Hartmanis][BermanHartmanis1975], §III, Theorem 1 combined
with Lemmas 3 and 5. The padding construction is chosen for the instance type
`Cslib.Complexity.Graph` and is not taken from the report.

## Main definitions

* `Cslib.Complexity.Graph.pad`, `Cslib.Complexity.Graph.unpad`: recording a number in a graph, and
  reading it back.

## Main results

* `Cslib.Complexity.Graph.paddable_of_pad_mem_iff`: a language of instances carrying a graph is
  paddable when padding the graph preserves membership.
* Paddability, `Cslib.Complexity.IndependentSet_paddable` and likewise `Clique`, `VertexCover`,
  `DominatingSet`, `KColoring`, `ChromaticNumber`, `CliqueCover`, `SimpleMaxCut`, `HamPath`,
  `HamCycle`, `HamPathAny`, `DirHamPath`, `DirHamCycle`, `DirHamPathAny`, `FeedbackVertexSet` and
  `FeedbackArcSet`.
* Isomorphism with `SAT`, `Cslib.Complexity.polyTimeIsomorphic_SAT_IndependentSet` and likewise for
  the same problems, with `3 ≤ k` for `Cslib.Complexity.polyTimeIsomorphic_SAT_KColoring`.

## References

* [L. Berman, J. Hartmanis, *On isomorphisms and density of NP and other complete
  sets*][BermanHartmanis1975], Cornell TR75-260 (1975), §III, Theorem 1 and Lemmas 3 and 5
* [L. Berman, J. Hartmanis, *On isomorphisms and density of NP and other complete
  sets*][BermanHartmanis1977], journal version (numbering not checked)
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace Graph

/-! ### The padding construction -/

/-- Record the number `n` in a graph: prepend a loop at the vertex `G.vertices.sum + n`, which for
`0 < n` is not a declared vertex. -/
@[expose] def pad (G : Graph) (n : ℕ) : Graph :=
  ⟨G.vertices, (G.vertices.sum + n, G.vertices.sum + n) :: G.edges⟩

/-- Read back the number recorded by `Graph.pad`. -/
@[expose] def unpad (G : Graph) : ℕ := (G.edges.headD (0, 0)).1 - G.vertices.sum

@[simp]
theorem unpad_pad (G : Graph) (n : ℕ) : (G.pad n).unpad = n := Nat.add_sub_cancel_left _ _

@[simp]
theorem vertices_pad (G : Graph) (n : ℕ) : (G.pad n).vertices = G.vertices := rfl

/-- Padding adds a loop, which the simple graph of an edge list omits. -/
@[simp]
theorem toSimpleGraph_pad (G : Graph) (n : ℕ) : (G.pad n).toSimpleGraph = G.toSimpleGraph := by
  ext u v
  simp only [toSimpleGraph_adj, pad, List.mem_cons, Prod.mk.injEq]
  refine and_congr_right fun huv => ?_
  constructor
  · rintro ((⟨rfl, rfl⟩ | h) | (⟨rfl, rfl⟩ | h))
    exacts [absurd rfl huv, .inl h, absurd rfl huv, .inr h]
  · exact Or.imp .inr .inr

/-- Padding adds no arc from a declared vertex. -/
theorem mem_edges_pad {G : Graph} {n u v : ℕ} (hn : 0 < n) (hu : u ∈ G.vertices) :
    (u, v) ∈ (G.pad n).edges ↔ (u, v) ∈ G.edges := by
  simp only [pad, List.mem_cons, Prod.mk.injEq, or_iff_right_iff_imp]
  rintro ⟨rfl, -⟩
  exact absurd (List.le_sum_of_mem hu) (by lia)

/-- Padding preserves the arc relation between declared vertices. -/
theorem dirAdj_pad {G : Graph} {n : ℕ} (hn : 0 < n) : (G.pad n).DirAdj = G.DirAdj := by
  ext u v
  exact and_congr_right fun hu => and_congr_right fun _ => mem_edges_pad hn hu

/-- A list of declared vertices follows the arcs of a padded graph exactly when it follows the arcs
of the graph. -/
theorem isChain_pad {G : Graph} {n : ℕ} {p : List ℕ} (hn : 0 < n)
    (hp : ∀ v ∈ p, v ∈ G.vertices) :
    p.IsChain (fun u v => (u, v) ∈ (G.pad n).edges) ↔
      p.IsChain fun u v => (u, v) ∈ G.edges := by
  simp only [List.isChain_iff_getElem, mem_edges_pad hn (hp _ (List.getElem_mem _))]

/-- Padding a graph is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pad :
    ComputableInPolyTime (fun p : Graph × ℕ => p.1.pad p.2) (encProd encGraph encNat)
      encGraph := by
  unfold pad
  fun_prop

/-- Reading back the padding of a graph is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_unpad : ComputableInPolyTime unpad encGraph encNat := by
  unfold unpad
  fun_prop

/-- A language whose instances carry a graph is paddable when padding the graph preserves
membership. The graph is read by `graph` and replaced by `setGraph`. -/
theorem paddable_of_pad_mem_iff {α : Type} {encA : α ↪ List Bool} {A : Set α} {graph : α → Graph}
    {setGraph : α → Graph → α} (hgraph : ComputableInPolyTime graph encA encGraph)
    (hset : ComputableInPolyTime (fun p : α × Graph => setGraph p.1 p.2) (encProd encA encGraph)
      encA)
    (hget : ∀ a G, graph (setGraph a G) = G)
    (hmem : ∀ a n, 0 < n → (setGraph a ((graph a).pad n) ∈ A ↔ a ∈ A)) : Paddable encA A :=
  .of_nat (pad := fun a n => setGraph a ((graph a).pad n)) (unpad := fun a => (graph a).unpad)
    (by fun_prop) (by fun_prop) (fun a n _ => by rw [hget, unpad_pad]) hmem

end Graph

/-! ### Undirected problems

These depend only on the declared vertices and the simple graph of the edge list. -/

/-- `IndependentSet` is paddable. -/
theorem IndependentSet_paddable : Paddable encIndependentSetInstance IndependentSet :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph)) (setGraph := fun x G => ⟨G, x.m⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun x n _ => by
      simp only [mem_IndependentSet_iff, Graph.vertices_pad, Graph.toSimpleGraph_pad]

/-- `Clique` is paddable. -/
theorem Clique_paddable : Paddable encCliqueInstance Clique :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph)) (setGraph := fun x G => ⟨G, x.m⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun x n _ => by
      simp only [mem_Clique_iff, Graph.vertices_pad, Graph.toSimpleGraph_pad]

/-- `VertexCover` is paddable. -/
theorem VertexCover_paddable : Paddable encVertexCoverInstance VertexCover :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph)) (setGraph := fun x G => ⟨G, x.k⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun x n _ => by
      simp only [mem_VertexCover_iff, Graph.vertices_pad, Graph.toSimpleGraph_pad]

/-- `DominatingSet` is paddable. -/
theorem DominatingSet_paddable : Paddable encDominatingSet DominatingSet :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph)) (setGraph := fun x G => ⟨G, x.bound⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun ⟨G, k⟩ n _ => by
      simp only [mem_DominatingSet_iff, Graph.vertices_pad, Graph.toSimpleGraph_pad]

/-- Padding preserves colorability. -/
private theorem pad_mem_KColoring_iff (G : Graph) (n k : ℕ) :
    G.pad n ∈ KColoring k ↔ G ∈ KColoring k := by
  simp only [mem_KColoring_iff, Graph.vertices_pad, Graph.toSimpleGraph_pad]

/-- `KColoring k` is paddable, for every number `k` of colors. -/
theorem KColoring_paddable (k : ℕ) : Paddable encGraph (KColoring k) :=
  .of_nat Graph.computableInPolyTime_pad Graph.computableInPolyTime_unpad
    (fun G n _ => G.unpad_pad n) fun G n _ => pad_mem_KColoring_iff G n k

/-- `ChromaticNumber` is paddable. -/
theorem ChromaticNumber_paddable : Paddable encChromaticNumber ChromaticNumber :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph)) (setGraph := fun x G => ⟨G, x.colors⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun x n _ =>
      pad_mem_KColoring_iff x.graph n x.colors

private theorem induced_pad (G : Graph) (n : ℕ) : (G.pad n).induced = G.induced :=
  congrArg (SimpleGraph.induce {v | v ∈ G.vertices}) (G.toSimpleGraph_pad n)

/-- `CliqueCover` is paddable. -/
theorem CliqueCover_paddable : Paddable encCliqueCover CliqueCover :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph)) (setGraph := fun x G => ⟨G, x.cliques⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun ⟨G, l⟩ n _ => by
      simp only [mem_CliqueCover_iff, Graph.CoveredByCliques]
      rw [induced_pad]
      rfl

/-- `SimpleMaxCut` is paddable. -/
theorem SimpleMaxCut_paddable : Paddable encSimpleMaxCut SimpleMaxCut :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph)) (setGraph := fun x G => ⟨G, x.bound⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun ⟨G, l⟩ n _ => by
      have hcard (S : Finset {v // v ∈ G.vertices}) {H : SimpleGraph {v // v ∈ G.vertices}}
          {_ : DecidableRel H.Adj} (hH : H = G.induced) :
          (H.interedges S Sᶜ).card = (G.induced.interedges S Sᶜ).card := by
        subst hH
        congr!
      exact exists_congr fun S => iff_of_eq (congrArg (l ≤ ·) (hcard S (induced_pad G n)))

/-- `HamPath` is paddable. -/
theorem HamPath_paddable : Paddable encPathInstance HamPath :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph))
    (setGraph := fun x G => ⟨G, x.source, x.target⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun x n _ => by
      simp only [HamPath, Set.mem_ofPred_eq, Graph.vertices_pad]
      rw [Graph.toSimpleGraph_pad]
      rfl

/-- `HamCycle` is paddable. -/
theorem HamCycle_paddable : Paddable encGraph HamCycle :=
  .of_nat Graph.computableInPolyTime_pad Graph.computableInPolyTime_unpad
    (fun G n _ => G.unpad_pad n) fun G n _ => by
      simp only [HamCycle, Set.mem_ofPred_eq, Graph.vertices_pad]
      rw [Graph.toSimpleGraph_pad]
      rfl

/-- `HamPathAny` is paddable. -/
theorem HamPathAny_paddable : Paddable encGraph HamPathAny :=
  .of_nat Graph.computableInPolyTime_pad Graph.computableInPolyTime_unpad
    (fun G n _ => G.unpad_pad n) fun G n _ => by
      simp only [mem_HamPathAny_iff, Graph.vertices_pad, Graph.toSimpleGraph_pad]

/-! ### Directed problems

These depend only on the arcs between declared vertices, loops included. -/

/-- `DirHamPath` is paddable. -/
theorem DirHamPath_paddable : Paddable encPathInstance DirHamPath :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph))
    (setGraph := fun x G => ⟨G, x.source, x.target⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun x n hn => exists_congr fun p =>
      and_congr_right fun _ => and_congr_right fun hp => and_congr_right fun _ =>
        and_congr_right fun _ => Graph.isChain_pad hn fun v => (hp v).1

/-- `DirHamCycle` is paddable. -/
theorem DirHamCycle_paddable : Paddable encGraph DirHamCycle :=
  .of_nat Graph.computableInPolyTime_pad Graph.computableInPolyTime_unpad
    (fun G n _ => G.unpad_pad n) fun G n hn => exists_congr fun p =>
      and_congr_right fun _ => and_congr_right fun hp => and_congr_right fun hne => by
        obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
        simp only [Cycle.chain_coe_cons]
        exact Graph.isChain_pad hn fun v hv => (hp v).1 (by simpa [or_comm] using hv)

/-- `DirHamPathAny` is paddable. -/
theorem DirHamPathAny_paddable : Paddable encGraph DirHamPathAny :=
  .of_nat Graph.computableInPolyTime_pad Graph.computableInPolyTime_unpad
    (fun G n _ => G.unpad_pad n) fun _ _ hn => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun hp => and_congr_right fun _ =>
        Graph.isChain_pad hn fun v => (hp v).1

/-- `FeedbackVertexSet` is paddable. -/
theorem FeedbackVertexSet_paddable : Paddable encFeedbackVertexSet FeedbackVertexSet :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph)) (setGraph := fun x G => ⟨G, x.bound⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun ⟨G, k⟩ n hn => by
      have hadj (R : Finset ℕ) : ((G.pad n).deleteVerts R).DirAdj = (G.deleteVerts R).DirAdj := by
        ext u v
        simp only [Graph.dirAdj_deleteVerts, Graph.dirAdj_pad hn]
      simp only [mem_FeedbackVertexSet_iff, Graph.isDirAcyclic_iff_acyclic, hadj,
        Graph.vertices_pad]

/-- `FeedbackArcSet` is paddable: a removed padding loop can be kept instead. -/
theorem FeedbackArcSet_paddable : Paddable encFeedbackArcSet FeedbackArcSet :=
  Graph.paddable_of_pad_mem_iff (graph := (·.graph)) (setGraph := fun x G => ⟨G, x.bound⟩)
    (by fun_prop) (by fun_prop) (fun _ _ => rfl) fun ⟨G, k⟩ n hn => by
      simp only [mem_FeedbackArcSet_iff, Graph.isDirAcyclic_iff_acyclic]
      constructor
      · rintro ⟨S, -, hcard, hS⟩
        refine ⟨S.filter (· ∈ G.edges), fun e he => (Finset.mem_filter.1 he).2,
          (Finset.card_filter_le _ _).trans hcard, ?_⟩
        convert hS using 1
        ext u v
        simp only [Graph.dirAdj_deleteArcs, Graph.dirAdj_pad hn, Finset.mem_filter]
        exact and_congr_right fun h => by simp only [h.2.2, and_true]
      · rintro ⟨S, hSG, hcard, hS⟩
        refine ⟨S, fun e he => List.mem_cons_of_mem _ (hSG e he), hcard, ?_⟩
        convert hS using 1
        ext u v
        simp only [Graph.dirAdj_deleteArcs, Graph.dirAdj_pad hn]

/-! ### Isomorphisms with `SAT`

Each combines paddability with `NP`-completeness by the Berman–Hartmanis theorem
([Berman and Hartmanis][BermanHartmanis1975], §III, Theorem 1 combined with Lemmas 3 and 5). -/

/-- The total decoder of an instance encoded as `(Graph, ℕ)`. -/
private def graphNatDecoder {α : Type} {encA : α ↪ List Bool} (mk : Graph → ℕ → α)
    (graph : α → Graph) (num : α → ℕ)
    (hmk : ∀ x, mk (graph x) (num x) = x := by exact fun _ => rfl)
    (henc : ∀ p, encA (mk p.1 p.2) = encProd encGraph encNat p := by exact fun _ => rfl) :
    Decoder encA :=
  (Graph.decoder.pair .nat).map (Function.uncurry mk) (fun x => (graph x, num x)) hmk henc

/-- The total decoder of `encPathInstance`. -/
private def pathDecoder : Decoder encPathInstance :=
  (Graph.decoder.pair (.pair .nat .nat)).map (fun p => ⟨p.1, p.2.1, p.2.2⟩)
    (fun x => (x.graph, x.source, x.target)) (fun _ => rfl) fun _ => rfl

/-- `SAT` and `IndependentSet` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_IndependentSet :
    PolyTimeIsomorphic encCNF encIndependentSetInstance SAT IndependentSet :=
  ((IndependentSet_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (graphNatDecoder (⟨·, ·⟩) (·.graph) (·.m))).2 IndependentSet_paddable).symm

/-- `SAT` and `Clique` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_Clique : PolyTimeIsomorphic encCNF encCliqueInstance SAT Clique :=
  ((Clique_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (graphNatDecoder (⟨·, ·⟩) (·.graph) (·.m))).2 Clique_paddable).symm

/-- `SAT` and `VertexCover` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_VertexCover :
    PolyTimeIsomorphic encCNF encVertexCoverInstance SAT VertexCover :=
  ((VertexCover_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (graphNatDecoder (⟨·, ·⟩) (·.graph) (·.k))).2 VertexCover_paddable).symm

/-- `SAT` and `DominatingSet` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_DominatingSet :
    PolyTimeIsomorphic encCNF encDominatingSet SAT DominatingSet :=
  ((DominatingSet_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (graphNatDecoder (⟨·, ·⟩) (·.graph) (·.bound))).2 DominatingSet_paddable).symm

/-- `SAT` and `KColoring k` are polynomial-time isomorphic, for `3 ≤ k`. -/
theorem polyTimeIsomorphic_SAT_KColoring {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeIsomorphic encCNF encGraph SAT (KColoring k) :=
  (((KColoring_npComplete hk).polyTimeIsomorphic_SAT_iff_paddable
    Graph.decoder).2 (KColoring_paddable k)).symm

/-- `SAT` and `ChromaticNumber` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_ChromaticNumber :
    PolyTimeIsomorphic encCNF encChromaticNumber SAT ChromaticNumber :=
  ((ChromaticNumber_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (graphNatDecoder (⟨·, ·⟩) (·.graph) (·.colors))).2 ChromaticNumber_paddable).symm

/-- `SAT` and `CliqueCover` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_CliqueCover :
    PolyTimeIsomorphic encCNF encCliqueCover SAT CliqueCover :=
  ((CliqueCover_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (graphNatDecoder (⟨·, ·⟩) (·.graph) (·.cliques))).2 CliqueCover_paddable).symm

/-- `SAT` and `SimpleMaxCut` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_SimpleMaxCut :
    PolyTimeIsomorphic encCNF encSimpleMaxCut SAT SimpleMaxCut :=
  ((SimpleMaxCut_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (graphNatDecoder (⟨·, ·⟩) (·.graph) (·.bound))).2 SimpleMaxCut_paddable).symm

/-- `SAT` and `HamPath` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_HamPath : PolyTimeIsomorphic encCNF encPathInstance SAT HamPath :=
  ((HamPath_npComplete.polyTimeIsomorphic_SAT_iff_paddable pathDecoder).2 HamPath_paddable).symm

/-- `SAT` and `HamCycle` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_HamCycle : PolyTimeIsomorphic encCNF encGraph SAT HamCycle :=
  ((HamCycle_npComplete.polyTimeIsomorphic_SAT_iff_paddable Graph.decoder).2 HamCycle_paddable).symm

/-- `SAT` and `HamPathAny` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_HamPathAny : PolyTimeIsomorphic encCNF encGraph SAT HamPathAny :=
  ((HamPathAny_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    Graph.decoder).2 HamPathAny_paddable).symm

/-- `SAT` and `DirHamPath` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_DirHamPath :
    PolyTimeIsomorphic encCNF encPathInstance SAT DirHamPath :=
  ((DirHamPath_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    pathDecoder).2 DirHamPath_paddable).symm

/-- `SAT` and `DirHamCycle` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_DirHamCycle : PolyTimeIsomorphic encCNF encGraph SAT DirHamCycle :=
  ((DirHamCycle_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    Graph.decoder).2 DirHamCycle_paddable).symm

/-- `SAT` and `DirHamPathAny` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_DirHamPathAny :
    PolyTimeIsomorphic encCNF encGraph SAT DirHamPathAny :=
  ((DirHamPathAny_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    Graph.decoder).2 DirHamPathAny_paddable).symm

/-- `SAT` and `FeedbackVertexSet` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_FeedbackVertexSet :
    PolyTimeIsomorphic encCNF encFeedbackVertexSet SAT FeedbackVertexSet :=
  ((FeedbackVertexSet_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (graphNatDecoder (⟨·, ·⟩) (·.graph) (·.bound))).2 FeedbackVertexSet_paddable).symm

/-- `SAT` and `FeedbackArcSet` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_FeedbackArcSet :
    PolyTimeIsomorphic encCNF encFeedbackArcSet SAT FeedbackArcSet :=
  ((FeedbackArcSet_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (graphNatDecoder (⟨·, ·⟩) (·.graph) (·.bound))).2 FeedbackArcSet_paddable).symm

end Cslib.Complexity
