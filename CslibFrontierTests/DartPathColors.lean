/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (indexed path color regression)

import CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.ConnectedPaths
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.CrossingParityColors
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.HananiTutte
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SegmentArrangement
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SeparatingPairOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Subdrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceDartColors
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Forward
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset

/-! Color transport along the subdivided arm of a three-arm graph. -/

set_option linter.privateModule false

namespace CslibFrontierTests.DartPathColors

open Cslib.Complexity Cslib.Complexity.Graph
open Cslib.ForMathlib.SimpleGraph (IsVertexConnected)

private abbrev G : Graph := ⟨[0, 1, 2], [(0, 2), (2, 1), (0, 1), (0, 1)]⟩

private abbrev a₀ : Dart G := (0, false)
private abbrev b₀ : Dart G := (2, false)
private abbrev c₀ : Dart G := (3, false)
private abbrev a₁ : Dart G := (1, true)
private abbrev b₁ : Dart G := (2, true)
private abbrev c₁ : Dart G := (3, true)

private def rotation : RotationSystem G where
  rotate := Equiv.swap a₀ c₀ * Equiv.swap a₀ b₀ *
    Equiv.swap a₁ b₁ * Equiv.swap a₁ c₁ * Equiv.swap (0, true) (1, false)
  sameCycle_iff := by decide

private def label (e : Fin G.edges.length) : Bool := decide (e ≠ 3)

private def color (d : Dart G) : Bool :=
  decide (d = a₀ ∨ d = (1, false) ∨ d = b₁)

private theorem sector (d : Dart G) :
    color d + color (rotation.rotate.symm d) = label d.1 :=
  (by decide : ∀ d : Dart G, color d + color (rotation.rotate.symm d) = label d.1) d

private abbrev path : Fin 2 → Dart G := ![a₀, (1, false)]

-- The selected arm passes through a degree-two vertex on its way from vertex zero to vertex one.
example : color a₀ + color a₁ = true := by
  have h := rotation.color_ends_eq_of_dart_path (n := 1) path color label (fun _ => false)
    (by decide) (by decide) sector
  exact h.trans (by decide)

private def flippedColor (d : Dart G) : Bool := color d ^^ decide (d.vertex = 1)

-- Flipping all colors at vertex one gives one nonzero route contribution on this arm.
example : flippedColor a₀ + flippedColor a₁ = false := by
  have h := rotation.color_ends_eq_of_dart_path (n := 1) path flippedColor label
    (fun e => decide (e ≠ 0)) (by decide) (by decide) (by decide)
  exact h.trans (by decide)

-- Looking toward the unselected arm gives opposite answers at the two ends.
example : rotation.rotate.symm a₀ = c₀ ∧ rotation.rotate.symm a₁ ≠ c₁ := by
  have left := rotation.color_sum_eq_true_iff_inverse_rotate_of_three_darts color label sector
    a₀ b₀ c₀ rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have right := rotation.color_sum_eq_true_iff_inverse_rotate_of_three_darts color label sector
    a₁ b₁ c₁ rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨left.mp (by decide), fun he => (by decide : color a₁ + color c₁ ≠ true) (right.mpr he)⟩

private def armLength : Fin 3 → ℕ := Fin.cases 1 (fun _ => 0)

private def arms (k : Fin 3) : Fin (armLength k + 1) → Dart G :=
  Fin.cases (motive := fun k => Fin (armLength k + 1) → Dart G) path
    (fun k => ![if k = 0 then b₀ else c₀]) k

private noncomputable def startPorts : Fin 3 ≃ {d : Dart G // d.vertex = 0} :=
  Equiv.ofBijective (fun k => ⟨arms k 0, by revert k; decide⟩)
    (by decide)

private noncomputable def finishPorts : Fin 3 ≃ {d : Dart G // d.vertex = 1} :=
  Equiv.ofBijective (fun k => ⟨(arms k (Fin.last (armLength k))).reverse, by revert k; decide⟩)
    (by decide)

private def sameArmCrossing (e f : Fin G.edges.length) : Bool :=
  decide ((e = 0 ∧ f = 1) ∨ (e = 1 ∧ f = 0))

private def internalFlip (d : Dart G) : Bool := color d ^^ decide (d.vertex = 2)

-- The two nonzero contributions within the subdivided arm cancel.
example : rotation.rotate.symm a₀ = c₀ ↔ rotation.rotate.symm a₁ ≠ c₁ := by
  have opposite := rotation.inverse_rotate_iff_not_inverse_rotate_of_three_paths
    arms startPorts finishPorts (fun _ => rfl) (fun _ => rfl) (by decide) (by decide)
    internalFlip label (by decide) (by decide) sameArmCrossing
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact opposite

private theorem crossingParity_of_embedding {K : Graph} {D : PolygonalDrawing K}
    (hD : D.IsEmbedding) {a b : Fin K.edges.length} (hne : a ≠ b) :
    (D.route a).intersectionParity (D.route b) = false := by
  classical
  unfold Cslib.Polygonal.Route.intersectionParity
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨z, hz, hzt⟩ := of_decide_eq_true h
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact hD.segment_interior_disjoint ⟨a, s⟩ ⟨b, t⟩
    (fun he => hne (congrArg PolygonalDrawing.SegmentIndex.edge he).symm) w hw
    (openSegment_subset_segment ℝ _ _ hzt)

private theorem rotation_genus_zero : rotation.NumericalGenusZero := by
  have hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by decide
  have check := RotationCertificate.verifyRotation_ofRotation rotation hG
  have he : RotationCertificate.verifyEuler G (RotationCertificate.ofRotation rotation) =
      true := by decide +kernel
  rw [← RotationCertificate.decode_ofRotation rotation hG]
  exact (RotationCertificate.verifyEuler_eq_true_iff check).mp he

-- In an actual regular embedding, the subdivided arm has its own rank interval when
-- the rotation is cut at the first direct edge.
example : ∃ D : PolygonalDrawing G, D.HasRegularContacts ∧ D.Realizes rotation ∧
    (rotation.rotate.symm a₀ = c₀ ↔ rotation.rotate.symm a₁ ≠ c₁) ∧
    ∃ a b : Dart G, a.vertex = 0 ∧ b.vertex = 0 ∧
      ∀ d : Dart G, d.vertex = 0 → (d = a₀ ↔
        rotation.rotationDistance b₀ a ≤ rotation.rotationDistance b₀ d ∧
          rotation.rotationDistance b₀ d ≤ rotation.rotationDistance b₀ b) := by
  classical
  have hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by decide
  obtain ⟨D, hD, hR⟩ :=
    rotation.exists_polygonalDrawing hG rotation_genus_zero
  have hreg := hD.hasRegularContacts (fun d => RotationSystem.vertex_mem hG d) (by decide)
  refine ⟨D, hreg, hR, ?_, ?_⟩
  · apply hreg.inverse_rotate_iff_not_inverse_rotate_of_three_paths hD.simple hR hG arms
      startPorts finishPorts (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_
    · decide
    · decide
    · intro a b hab i j
      have hne : (arms a i).1 ≠ (arms b j).1 :=
        (by decide : ∀ a b : Fin 3, a ≠ b → ∀ i j, (arms a i).1 ≠ (arms b j).1) a b hab i j
      exact crossingParity_of_embedding hD hne
  · let one : {w : ℕ // w ≠ 0} := ⟨1, by decide⟩
    let K := (G.toSimpleGraph.induce {w | w ≠ 0}).induce {w | w ≠ one}
    let two : {w : {n : ℕ // n ≠ 0} // w ≠ one} := ⟨⟨2, by decide⟩, by decide⟩
    let C := K.connectedComponentMk two
    let S : Set ℕ := Subtype.val '' (Subtype.val '' C.supp)
    have htwo : (2 : ℕ) ∈ S := ⟨two.val, ⟨two, rfl, rfl⟩, rfl⟩
    have hone : (1 : ℕ) ∉ S := by
      rintro ⟨w, ⟨x, _, rfl⟩, hx⟩
      exact x.property (Subtype.ext hx)
    have other : ∀ d : Dart G, d.vertex = 0 → d ≠ a₀ → d.reverse.vertex = 1 := by decide
    have enters (d : Dart G) (hd : d.vertex = 0) : d.reverse.vertex ∈ S ↔ d = a₀ := by
      constructor
      · intro hm
        by_contra he
        exact hone (other d hd he ▸ hm)
      · rintro rfl
        exact htwo
    obtain ⟨a, b, ha, hb, _, _, hinterval⟩ :=
      ClosedPassages.exists_separating_component_rank_interval hR hreg hD.simple
        hD.vertices_injective
        (RotationSystem.vertex_mem hG) (fun _ _ hne _ => crossingParity_of_embedding hD hne)
        one C b₀ a₀ rfl rfl hone htwo (by
          intro d hd hC hd'
          have h := other d hd (fun he => hC ((enters d hd).mpr he))
          exact (show (⟨d.reverse.vertex, hd'⟩ : {w : ℕ // w ≠ 0}) = one from
            Subtype.ext h).symm ▸ SimpleGraph.Reachable.refl one)
    exact ⟨a, b, ha, hb, fun d hd => (enters d hd).symm.trans (hinterval d hd)⟩

private abbrev withSpurs : Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 2), (2, 1), (0, 1), (0, 1), (2, 3), (0, 4)]⟩

private def spurRotation : RotationSystem withSpurs where
  rotate := Equiv.swap (0, false) (5, false) * Equiv.swap (0, false) (3, false) *
    Equiv.swap (0, false) (2, false) * Equiv.swap (1, true) (2, true) *
    Equiv.swap (1, true) (3, true) * Equiv.swap (0, true) (4, false) *
    Equiv.swap (0, true) (1, false)
  sameCycle_iff := by decide

private def spurArms (k : Fin 3) (i : Fin (armLength k + 1)) : Dart withSpurs :=
  ⟨Fin.castLE (by decide) (arms k i).1, (arms k i).2⟩

private abbrev one : {w : ℕ // w ≠ 0} := ⟨1, by decide⟩
private abbrev awayPair := withSpurs.toSimpleGraph.induce {w | w ≠ 0 ∧ w ≠ 1}
private abbrev two : {w : ℕ // w ≠ 0 ∧ w ≠ 1} := ⟨2, by decide⟩
private abbrev armComponent := awayPair.connectedComponentMk two

private theorem two_connected_of_three_pairwise_adjacent (J : Graph)
    (hsize : J.vertices.toFinset.card = 3)
    (hadj : ∀ u v : {w // w ∈ J.vertices}, u ≠ v → J.induced.Adj u v) :
    IsVertexConnected J.induced 2 := by
  have complete : J.induced = SimpleGraph.completeGraph {w // w ∈ J.vertices} := by
    ext u v
    exact ⟨fun h => h.ne, hadj u v⟩
  rw [complete]
  have hn : (2 : ℕ∞) < ENat.card {w // w ∈ J.vertices} := by
    rw [ENat.card_eq_coe_fintype_card, Graph.card_vertexSubtype,
      hsize]
    decide
  refine ⟨hn, fun X hX => ?_⟩
  have : Nonempty ↥(Xᶜ) :=
    (Set.ne_empty_iff_nonempty.mp fun h =>
      lt_irrefl _ ((Set.encard_univ _ ▸ Set.compl_empty_iff.mp h ▸ hX).trans hn)).to_subtype
  rw [SimpleGraph.induce_top]
  exact ⟨SimpleGraph.preconnected_top⟩

private theorem two_connected : IsVertexConnected G.induced 2 :=
  two_connected_of_three_pairwise_adjacent G (by decide) (by decide +kernel)

-- The subdivided arm also forms an interval at terminal 1, cut at a direct edge.
example :
    let K := G.toSimpleGraph.induce {w | w ≠ 0 ∧ w ≠ 1}
    let C := K.connectedComponentMk two
    let edges := G.separatorSideEdges 0 1 (G.separatorComponentVertices 0 1 C)
    ∃ a b : Dart G, a.vertex = 1 ∧ b.vertex = 1 ∧ a.1 ∈ edges ∧ b.1 ∈ edges ∧
      ∀ d : Dart G, d.vertex = 1 → (d.1 ∈ edges ↔
        rotation.rotationDistance b₁ a ≤ rotation.rotationDistance b₁ d ∧
          rotation.rotationDistance b₁ d ≤ rotation.rotationDistance b₁ b) := by
  intro K C edges
  have hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by decide
  obtain ⟨D, hD, hR⟩ := rotation.exists_polygonalDrawing hG rotation_genus_zero
  have hreg := hD.hasRegularContacts (RotationSystem.vertex_mem hG) (by decide)
  have heven : D.EvenCrossings (· = 1) := fun _ _ hne _ => crossingParity_of_embedding hD hne
  have houtside : b₁.1 ∉ edges := by
    intro he
    rcases (mem_separatorSideEdges_component C hG b₁.1).mp he with h | h
    · obtain ⟨x, _, hx⟩ := ((mem_separatorComponentVertices C _).mp h).2
      exact x.property.1 hx
    · obtain ⟨x, _, hx⟩ := ((mem_separatorComponentVertices C _).mp h).2
      exact x.property.2 hx
  have hinside : a₁.1 ∈ edges := by
    apply (mem_separatorSideEdges_component C hG a₁.1).mpr
    left
    exact (mem_separatorComponentVertices C _).mpr ⟨by decide, ⟨two, rfl, rfl⟩⟩
  exact hreg.exists_separatorSide_rank_interval hD.simple hR hD.vertices_injective hG heven
    two_connected (by decide) (by decide) (by decide) (Or.inr rfl) rfl C b₁ a₁ rfl rfl
    houtside hinside

private abbrev parallelSideGraph : Graph :=
  ⟨[0, 1, 2], [(0, 2), (2, 1), (0, 1), (0, 1), (2, 1)]⟩

private abbrev parallelSideCertificate : RotationCertificate :=
  ⟨[4, 2, 8, 7, 6, 9, 0, 5, 1, 3]⟩

private theorem parallel_side_rotation_check :
    RotationCertificate.verifyRotation parallelSideGraph parallelSideCertificate = true := by
  decide

private noncomputable def parallelSideRotation : RotationSystem parallelSideGraph :=
  RotationCertificate.decode _ _ parallel_side_rotation_check

private abbrev parallelSideDrawingGraph : Graph := ⟨[0, 1, 2], [(0, 1), (2, 1), (2, 1)]⟩

-- Both parallel darts survive in the lifted list, with the original order cut at
-- a different outside dart.
example :
    let o : Dart parallelSideGraph := (3, true)
    let K := parallelSideGraph.toSimpleGraph.induce {w | w ≠ 0 ∧ w ≠ 1}
    let C := K.connectedComponentMk two
    let edges := parallelSideGraph.separatorSideEdges 0 1
      (parallelSideGraph.separatorComponentVertices 0 1 C)
    ∃ (A : PolygonalDrawing parallelSideDrawingGraph) (s : RotationSystem parallelSideDrawingGraph)
      (lift : Dart parallelSideDrawingGraph ↪ Dart parallelSideGraph),
      A.Realizes s ∧ lift (1, true) = (1, true) ∧ lift (2, true) = (4, true) ∧
        (s.sourceTail (0, true)).map lift =
          (parallelSideRotation.sourceTail o).filter
            (fun d => decide (d.1 ∈ edges)) := by
  intro o K C edges
  have hG : ∀ v ∈ parallelSideGraph.incidenceVertices, v ∈ parallelSideGraph.vertices := by decide
  have hplanar : parallelSideRotation.NumericalGenusZero :=
    (RotationCertificate.verifyEuler_eq_true_iff parallel_side_rotation_check).mp (by decide)
  obtain ⟨D, hD, hR⟩ := parallelSideRotation.exists_polygonalDrawing hG hplanar
  have hreg := hD.hasRegularContacts (RotationSystem.vertex_mem hG) (by decide)
  have heven : D.EvenCrossings (· = 1) := fun _ _ hne _ => crossingParity_of_embedding hD hne
  have hconn : IsVertexConnected parallelSideGraph.induced 2 :=
    two_connected_of_three_pairwise_adjacent parallelSideGraph (by decide) (by decide +kernel)
  let S := parallelSideGraph.separatorComponentVertices 0 1 C
  have hzero : (0 : ℕ) ∉ S := by
    intro h
    obtain ⟨a, _, ha⟩ := ((mem_separatorComponentVertices C _).mp h).2
    exact a.property.1 ha
  have hone : (1 : ℕ) ∉ S := by
    intro h
    obtain ⟨a, _, ha⟩ := ((mem_separatorComponentVertices C _).mp h).2
    exact a.property.2 ha
  have outside (e : Fin parallelSideGraph.edges.length)
      (ha : Dart.vertex (G := parallelSideGraph) (e, false) = 0)
      (hb : Dart.vertex (G := parallelSideGraph) (e, true) = 1) : e ∉ edges := by
    intro h
    rcases (mem_separatorSideEdges_component C hG e).mp h with h | h
    · exact hzero (ha ▸ h)
    · exact hone (hb ▸ h)
  have htwo : (2 : ℕ) ∈ S :=
    (mem_separatorComponentVertices C _).mpr
      ⟨by decide, ⟨two, rfl, rfl⟩⟩
  have inside (e : Fin parallelSideGraph.edges.length)
      (ha : Dart.vertex (G := parallelSideGraph) (e, false) = 2) : e ∈ edges :=
    (mem_separatorSideEdges_component C hG e).mpr (.inl (ha.symm ▸ htwo))
  let index : Fin parallelSideDrawingGraph.edges.length ↪ Fin parallelSideGraph.edges.length :=
    ⟨![2, 1, 4], by decide⟩
  let lift : Dart parallelSideDrawingGraph ↪ Dart parallelSideGraph :=
    index.prodMap (Function.Embedding.refl Bool)
  have hend : ∀ i b, Dart.vertex (G := parallelSideGraph) (index i, b) =
      Dart.vertex (G := parallelSideDrawingGraph) (i, b) := by decide
  let A := D.subdrawing index id hend
  have hdir (d : Dart parallelSideDrawingGraph) : A.direction d = D.direction (lift d) := rfl
  have hinj (a b : Dart parallelSideDrawingGraph) (hv : a.vertex = b.vertex)
      (h : A.direction a = A.direction b) : a = b :=
    lift.injective (hD.directions_injective _ _ ((hend a.1 a.2).trans
      (hv.trans (hend b.1 b.2).symm)) ((hdir a).symm.trans (h.trans (hdir b))))
  let s := A.rotationOfDirections hinj
  have hA : A.Realizes s := A.realizes_rotationOfDirections
    (fun d => hD.germ_ne_zero (lift d)) hinj
  refine ⟨A, s, lift, hA, rfl, rfl, ?_⟩
  apply hreg.separatorSide_tail_eq hD.simple hR hD.vertices_injective hG heven hconn
    one (by decide) (by decide) C hA lift (fun d => ⟨hend d.1 d.2, hdir d⟩)
    (0, true) o (Or.inr rfl) rfl rfl (outside 3 rfl rfl)
  intro d
  have originalDarts : ∀ a : Dart parallelSideGraph, a.vertex = 1 →
      a = (1, true) ∨ a = (2, true) ∨ a = (3, true) ∨ a = (4, true) := by decide
  have smallerDarts : ∀ a : Dart parallelSideDrawingGraph, a.vertex = 1 → a ≠ (0, true) →
      a = (1, true) ∨ a = (2, true) := by decide
  constructor
  · rintro ⟨hd, hm⟩
    rcases originalDarts d hd with rfl | rfl | rfl | rfl
    · exact ⟨(1, true), rfl, by decide, rfl⟩
    · exact (outside 2 rfl rfl hm).elim
    · exact (outside 3 rfl rfl hm).elim
    · exact ⟨(2, true), rfl, by decide, rfl⟩
  · rintro ⟨a, ha, hne, rfl⟩
    rcases smallerDarts a ha hne with rfl | rfl
    · exact ⟨rfl, inside 1 rfl⟩
    · exact ⟨rfl, inside 4 rfl⟩

-- With the subdivided arm as the reference piece, the two parallel direct pieces
-- occur separately. The blocks in opposite orders give the entire terminal successors.
example :
    let K := G.toSimpleGraph.induce {w | w ≠ 0 ∧ w ≠ 1}
    let C := K.connectedComponentMk two
    let pieces := G.separatorPieces 0 one
    let block (cut : Dart G) (p : ↥pieces) :=
      (rotation.sourceTail cut).filter (fun d => decide (d.1 ∈ G.separatorPieceEdges 0 one p.val))
    let reads (word : List (Dart G)) (z : ℕ) :=
      word.Nodup ∧ ∀ d : Dart G, d.vertex = z → word.formPerm d = rotation.rotate d
    ∃ (ref : ↥pieces) (a b : ↥pieces → Dart G) (order : List ↥pieces),
      ref.val = .inl C ∧ order.Nodup ∧
        Sum.inr 2 ∈ order.map Subtype.val ∧ Sum.inr 3 ∈ order.map Subtype.val ∧
        reads (block b₀ ref ++ order.flatMap (block (a ref))) 0 ∧
        reads (order.reverse.flatMap (block (b ref)) ++ block b₁ ref) 1 := by
  intro K C pieces block reads
  have hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by decide
  obtain ⟨D, hD, hR⟩ := rotation.exists_polygonalDrawing hG rotation_genus_zero
  have hreg := hD.hasRegularContacts (RotationSystem.vertex_mem hG) (by decide)
  have heven : D.EvenCrossings (fun _ => True) :=
    fun _ _ hne _ => crossingParity_of_embedding hD hne
  let ref : ↥pieces := ⟨.inl C, (G.mem_separatorPieces_component 0 one C).mpr
    ⟨two, rfl, by decide⟩⟩
  obtain ⟨a, b, order, _, hn, horder, ha, hb⟩ :=
    hreg.exists_separatorPiece_order hD.simple hR hD.vertices_injective hG heven
      two_connected one (by decide) (by decide) ref
  have direct_mem (e : Fin G.edges.length) (he : .inr e ∈ pieces) :
      Sum.inr e ∈ order.map Subtype.val := by
    let p : ↥pieces := ⟨.inr e, he⟩
    refine List.mem_map.mpr ⟨p, (horder p).mpr ?_, rfl⟩
    intro h
    cases congrArg Subtype.val h
  have edgeTwo : Sum.inr 2 ∈ pieces := (G.mem_separatorPieces_edge 0 one 2).mpr (by decide)
  have outside : (2 : Fin G.edges.length) ∉ G.separatorPieceEdges 0 one ref.val := by
    have hdisj := disjoint_separatorPieceEdges one hG ref.property edgeTwo (by
      intro h
      cases h)
    exact fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_singleton_self 2)
  exact ⟨ref, a, b, order, rfl, hn,
    direct_mem 2 edgeTwo, direct_mem 3 ((G.mem_separatorPieces_edge 0 one 3).mpr (by decide)),
    ha trivial b₀ (by decide) outside, hb trivial b₁ (by decide) outside⟩

private def spurComponents (k : Fin 3) : Option awayPair.ConnectedComponent :=
  if k = 0 then some armComponent else none

-- Taking the subdivided arm as the reference, the two direct pieces have opposite list
-- orders in a realized rotation with extra edges at an interior vertex and a separator.
example :
    let first (k : Fin 3) := spurArms k 0
    let last (k : Fin 3) := (spurArms k (Fin.last (armLength k))).reverse
    let pieces : List (Fin 3) := [1, 2]
    ∃ D : PolygonalDrawing withSpurs, D.HasRegularContacts ∧ D.Realizes spurRotation ∧
      spurRotation.rotate.symm (spurArms 0 0).reverse ≠ spurArms 0 1 ∧
      pieces.mergeSort (fun i j => decide
        (spurRotation.rotationDistance (last 0) (last i) ≤
          spurRotation.rotationDistance (last 0) (last j))) =
        (pieces.mergeSort (fun i j => decide
          (spurRotation.rotationDistance (first 0) (first i) ≤
            spurRotation.rotationDistance (first 0) (first j)))).reverse := by
  classical
  dsimp only
  have hG : ∀ v ∈ withSpurs.incidenceVertices, v ∈ withSpurs.vertices := by decide
  have genus : spurRotation.NumericalGenusZero := by
    have check := RotationCertificate.verifyRotation_ofRotation spurRotation hG
    rw [← RotationCertificate.decode_ofRotation spurRotation hG]
    exact (RotationCertificate.verifyEuler_eq_true_iff check).mp (by decide +kernel)
  obtain ⟨D, hD, hR⟩ := spurRotation.exists_polygonalDrawing hG genus
  have hreg := hD.hasRegularContacts (fun d => RotationSystem.vertex_mem hG d) (by decide)
  refine ⟨D, hreg, hR, by decide, ?_⟩
  let first (k : Fin 3) := spurArms k 0
  let last (k : Fin 3) := (spurArms k (Fin.last (armLength k))).reverse
  have heven : D.EvenCrossings (fun w => w = 0 ∨ w = 1) :=
    fun _ _ hne _ => crossingParity_of_embedding hD hne
  apply hreg.mergeSort_eq_reverse_of_separating_components hD.simple hR hG heven
    (by decide) (Or.inl rfl) (Or.inr rfl) first last (by decide) (by decide) (by decide)
    spurComponents _ _ 0 [1, 2] (by decide)
  · intro i j C hi hj
    have eqZero {k : Fin 3} (h : spurComponents k = some C) : k = 0 := by
      by_contra hne
      simp [spurComponents, hne] at h
    exact (eqZero hi).trans (eqZero hj).symm
  · have hin : (2 : ℕ) ∈ Subtype.val '' armComponent.supp := ⟨two, rfl, rfl⟩
    intro k
    fin_cases k
    · exact ⟨hin, hin⟩
    · rfl
    · rfl

private abbrev wheel : Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)]⟩

private abbrev wheelCertificate : RotationCertificate :=
  ⟨[2, 15, 4, 9, 6, 11, 0, 13, 1, 10, 3, 12, 5, 14, 7, 8]⟩

private theorem wheel_rotation_check :
    RotationCertificate.verifyRotation wheel wheelCertificate = true := by decide

private noncomputable def wheelRotation : RotationSystem wheel :=
  RotationCertificate.decode _ _ wheel_rotation_check

private def wheelShortPath (T : Finset {v // v ∈ wheel.vertices})
    (u v : {v // v ∈ wheel.vertices}) : Prop :=
  u = v ∨ wheel.induced.Adj u v ∨ ∃ w, w ∉ T ∧ wheel.induced.Adj u w ∧ wheel.induced.Adj w v

private instance (T : Finset {v // v ∈ wheel.vertices}) (u v : {v // v ∈ wheel.vertices}) :
    Decidable (wheelShortPath T u v) := by
  unfold wheelShortPath
  infer_instance

-- Removing at most two sites leaves a route of length at most two between survivors.
private theorem wheel_short_paths :
    ∀ (T : Finset {v // v ∈ wheel.vertices}) (u v : {v // v ∈ wheel.vertices}),
      T.card < 3 → u ∉ T → v ∉ T →
      wheelShortPath T u v := by
  decide +kernel

private theorem wheel_connected : IsVertexConnected wheel.induced 3 := by
  apply SimpleGraph.isVertexConnected_iff_forall_isVertexSeparator.mpr
  refine ⟨?_, fun u v _ T hT => ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Graph.card_vertexSubtype,
      show wheel.vertices.toFinset.card = 5 by decide]
    decide
  · by_contra! hcard
    obtain ⟨hu, hv, hnr⟩ := SimpleGraph.isVertexSeparator_iff_not_reachable_induce.mp hT
    have step {a b : {v // v ∈ wheel.vertices}}
        (ha : a ∉ T) (hb : b ∉ T) (hab : wheel.induced.Adj a b) :
        (wheel.induced.induce (↑T : Set {v // v ∈ wheel.vertices})ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
      SimpleGraph.Adj.reachable hab
    apply hnr
    have paths := wheel_short_paths T u v hcard hu hv
    unfold wheelShortPath at paths
    rcases paths with rfl | hadj | ⟨w, hw, huw, hwv⟩
    · exact .rfl
    · exact step hu hv hadj
    · exact (step hu hw huw).trans (step hw hv hwv)

-- With no crossings, the corrected order at the degree-four hub agrees with the original order.
-- Marking every vertex also preserves every successor in the genus-zero rotation.
example :
    let Hub := {d : Dart wheel // d.vertex = 0}
    let anchor : Hub := ⟨(0, false), rfl⟩
    Fintype.card Hub = 4 ∧
      (∃ rank : Hub ≃ Fin (Fintype.card Hub), ∀ a b, rank a < rank b ↔
        wheelRotation.rotationDistance anchor.val a.val <
          wheelRotation.rotationDistance anchor.val b.val) ∧
      ∃ r : RotationSystem wheel, r.NumericalGenusZero ∧
        ∀ d : Dart wheel, r.rotate d = wheelRotation.rotate d := by
  classical
  let anchor : {d : Dart wheel // d.vertex = 0} := ⟨(0, false), rfl⟩
  have hG : ∀ v ∈ wheel.incidenceVertices, v ∈ wheel.vertices := by decide
  have hplanar : wheelRotation.NumericalGenusZero :=
    (RotationCertificate.verifyEuler_eq_true_iff wheel_rotation_check).mp (by decide)
  obtain ⟨D, hD, hR⟩ := wheelRotation.exists_polygonalDrawing hG hplanar
  have hreg := hD.hasRegularContacts (RotationSystem.vertex_mem hG) (by decide)
  have heven (marked : ℕ → Prop) : D.EvenCrossings marked :=
    fun _ _ hne _ => crossingParity_of_embedding hD hne
  have neighbors : ∀ a b : Dart wheel,
      a.vertex = b.vertex → a.reverse.vertex = b.reverse.vertex → a = b := by decide
  have hopposite (v : ℕ) : Function.Injective fun d : {d : Dart wheel // d.vertex = v} =>
      d.val.reverse.vertex := fun a b h =>
    Subtype.ext (neighbors a.val b.val (a.property.trans b.property.symm) h)
  obtain ⟨r, hr, hrotate⟩ := hreg.exists_numericalGenusZero_of_isVertexConnected hR hD.simple
    hD.vertices_injective hG (heven fun _ => True) wheel_connected hopposite
  refine ⟨by decide, ?_, r, hr, fun d => hrotate d trivial⟩
  obtain ⟨rank, hrank⟩ := D.exists_crossingParity_rank_of_isVertexConnected hR hreg hD.simple
    hD.vertices_injective (RotationSystem.vertex_mem hG) (heven fun _ => False) wheel_connected
    (hopposite 0) anchor
  have hindex := Dart.edge_injective_on_vertex (G := wheel) (v := 0) fun d _ =>
    hreg.reverse_vertex_ne d
  refine ⟨rank, fun a b => ?_⟩
  have hzero : D.anchoredCrossingParity anchor.val a.val b.val = false := by
    unfold PolygonalDrawing.anchoredCrossingParity
    split_ifs with h
    · rfl
    · push Not at h
      obtain ⟨hab, hao, hbo⟩ := h
      rw [crossingParity_of_embedding hD (hindex.ne (fun he => hab (congrArg Subtype.val he))),
        crossingParity_of_embedding hD (hindex.ne (fun he => hao (congrArg Subtype.val he.symm))),
        crossingParity_of_embedding hD (hindex.ne (fun he => hbo (congrArg Subtype.val he.symm)))]
      rfl
  simpa [anchor, hzero, Bool.add_eq_xor] using hrank a b

-- The diamond has two components off the separating pair 0, 1, and a direct edge between them.
-- The embedding preserves all four rotations, including the three-dart terminal cycles.
example :
    let diamond : Graph := ⟨[0, 1, 2, 3], [(0, 2), (2, 1), (0, 3), (3, 1), (0, 1)]⟩
    let cert : RotationCertificate := ⟨[8, 2, 1, 7, 0, 6, 5, 9, 4, 3]⟩
    let r := RotationCertificate.decode diamond cert (by decide)
    ∃ (E : PolygonalDrawing diamond) (t : RotationSystem diamond),
      E.IsEmbedding ∧ E.Realizes t ∧ ∀ d, t.rotate d = r.rotate d := by
  intro diamond cert r
  have hG : ∀ v ∈ diamond.incidenceVertices, v ∈ diamond.vertices := by decide
  have hr : r.NumericalGenusZero :=
    (RotationCertificate.verifyEuler_eq_true_iff (by decide :
      RotationCertificate.verifyRotation diamond cert = true)).mp (by decide)
  have simple : ∀ d e : Dart diamond, d.vertex = e.vertex →
      d.reverse.vertex = e.reverse.vertex → d = e := by decide
  obtain ⟨D, hD, hR⟩ := r.exists_polygonalDrawing hG hr
  have hreg := hD.hasRegularContacts (RotationSystem.vertex_mem hG) (by decide)
  have heven : D.EvenCrossings (fun _ => True) :=
    fun _ _ hne _ => crossingParity_of_embedding hD hne
  obtain ⟨E, t, hE, ht, preserve⟩ := hreg.exists_embedding_of_evenCrossings hR hD.simple
    hD.vertices_injective hG (fun _ d e h =>
      Subtype.ext (simple d.val e.val (d.property.trans e.property.symm) h)) heven
  exact ⟨E, t, hE, ht, fun d => preserve d trivial⟩

end CslibFrontierTests.DartPathColors
