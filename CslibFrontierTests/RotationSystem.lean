/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DoubleStar
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Lifting
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerInsertion
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeContractionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
import CslibFrontier.Foundations.GroupTheory.Perm.ListCycles

/-!
# Rotation-system constructions, duality, and surgery regression tests

Kernel-checked regression witnesses for `RotationSystem` basics (empty, bridge, loop, parallel),
stars and double stars, dualization, corner insertion (including toroidal same-vertex insertion),
edge contraction/deletion, disjoint union, transport, vertex join, and
`Cslib.ForMathlib.List.nextInCycles`.
-/

namespace CslibFrontierTests.RotationSystem

section BasicsAndDual

open Cslib Cslib.Complexity Cslib.Complexity.Graph

private abbrev bridge : Graph := ⟨[0, 1], [(0, 1)]⟩
private abbrev loopGraph : Graph := ⟨[0], [(0, 0)]⟩
private abbrev digon : Graph := ⟨[0, 1], [(0, 1), (0, 1)]⟩
private abbrev torusBouquet : Graph := ⟨[0], [(0, 0), (0, 0)]⟩

private def bridgeRotation : RotationSystem bridge where
  rotate := Equiv.refl _
  sameCycle_iff := by decide

private def loopRotation : RotationSystem loopGraph where
  rotate := Dart.reversal loopGraph
  sameCycle_iff := by decide

private def digonRotation : RotationSystem digon where
  rotate := Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool)
  sameCycle_iff := by decide

private def torusRotation : RotationSystem torusBouquet where
  rotate := ((Dart.indexEquiv torusBouquet).trans
    (Equiv.swap (1 : Fin 4) 2 * finRotate 4 * Equiv.swap (1 : Fin 4) 2)).trans
      (Dart.indexEquiv torusBouquet).symm
  sameCycle_iff := by decide

example : bridgeRotation.faceNext (0, false) = (0, true) := by decide
example : ((0, false) : Dart loopGraph) ≠ ((0, true) : Dart loopGraph) := by decide
example : loopRotation.faceNext = Equiv.refl _ := by decide
example : Fintype.card (Dart ⟨[], []⟩) = 0 := by decide

-- Both singleton face orbits survive; a nontrivial-cycle-only representation would lose them.
example : (Quotient.mk _ (0, false) : loopRotation.Face) ≠ Quotient.mk _ (0, true) := by
  intro h
  have hc := Quotient.exact h
  have he : loopRotation.faceNext = Equiv.refl _ := by decide
  rw [he] at hc
  exact Bool.false_ne_true (congrArg Prod.snd (Equiv.Perm.sameCycle_one.mp hc))

-- Duality on bridges, loops, parallel digons, and the torus bouquet.
example : bridgeRotation.dualGraph = ⟨[0], [(0, 0)]⟩ := by decide
example : loopRotation.dualGraph = ⟨[0, 1], [(0, 1)]⟩ := by decide
example : digonRotation.dualGraph.edges = [(0, 1), (1, 0)] := by decide
example : digonRotation.faceId (0, false) = digonRotation.faceId (1, true) ∧
    digonRotation.faceId (0, false) ≠ digonRotation.faceId (1, false) := by decide
example : torusRotation.faceId (0, false) = torusRotation.faceId (1, true) := by decide

example : ¬ torusRotation.NumericalGenusZero := by
  intro h
  have hG : ∀ v ∈ torusBouquet.incidenceVertices, v ∈ torusBouquet.vertices := by decide
  have hd := RotationCertificate.decode_ofRotation torusRotation hG
  have he := (RotationCertificate.verifyEuler_eq_true_iff
    (RotationCertificate.verifyRotation_ofRotation torusRotation hG)).mpr (hd.symm ▸ h)
  have hn : RotationCertificate.verifyEuler torusBouquet
      (RotationCertificate.ofRotation torusRotation) ≠ true := by decide
  exact hn he

end BasicsAndDual

section Stars

open Cslib.Complexity Graph Graph.RotationSystem

example : RotationCertificate.ofRotation (starRotation 0) = ⟨[]⟩ ∧
    RotationCertificate.ofRotation (starRotation 1) = ⟨[0, 1]⟩ ∧
    RotationCertificate.ofRotation (starRotation 5) =
      ⟨[0, 3, 2, 5, 4, 7, 6, 9, 8, 1]⟩ := by decide +kernel

example : doubleStarGraph 0 = ⟨[0, 1], []⟩ := by decide
example : RotationCertificate.ofRotation (doubleStarRotation 0) = ⟨[]⟩ ∧
    RotationCertificate.ofRotation (doubleStarRotation 1) = ⟨[2, 1, 0, 3]⟩ ∧
    RotationCertificate.ofRotation (doubleStarRotation 2) = ⟨[6, 3, 4, 1, 2, 7, 0, 5]⟩ ∧
    RotationCertificate.verifyGenusZero (doubleStarGraph 3)
      (RotationCertificate.ofRotation (doubleStarRotation 3)) = true := by decide +kernel

end Stars

section CornerInsertion

open Cslib.Complexity Graph.RotationSystem

private abbrev edge : Graph := ⟨[0, 1], [(0, 1)]⟩
private def edgeRotation : Graph.RotationSystem edge where
  rotate := Equiv.refl _
  sameCycle_iff := by decide +kernel

example : Graph.RotationCertificate.ofRotation
    (edgeRotation.insertEdge (0, false) (0, false)) = ⟨[3, 1, 0, 2]⟩ ∧
    Graph.RotationCertificate.verifyGenusZero
      (cornerGraph (G := edge) (0, false) (0, false)) ⟨[3, 1, 0, 2]⟩ = true := by decide +kernel

example : Graph.RotationCertificate.ofRotation
    (edgeRotation.insertEdge (0, false) (0, true)) = ⟨[2, 3, 0, 1]⟩ ∧
    Graph.RotationCertificate.verifyGenusZero
      (cornerGraph (G := edge) (0, false) (0, true)) ⟨[2, 3, 0, 1]⟩ = true := by decide +kernel

private abbrev loop : Graph := ⟨[0], [(0, 0)]⟩
private def cornerLoopRotation : Graph.RotationSystem loop where
  rotate := Equiv.swap (0, false) (0, true)
  sameCycle_iff := by decide +kernel

-- Different corners at the same vertex can lie on different faces (toroidal insertion).
example : Graph.RotationCertificate.ofRotation
    (cornerLoopRotation.insertEdge (0, false) (0, true)) = ⟨[2, 3, 1, 0]⟩ ∧
    Graph.RotationCertificate.verifyGenusZero
      (cornerGraph (G := loop) (0, false) (0, true)) ⟨[2, 3, 1, 0]⟩ = false := by decide +kernel

end CornerInsertion

section ContractionAndDeletion

open Cslib.Complexity Graph Graph.RotationSystem

private abbrev residual : Graph := ⟨[0, 1, 9, 99, 99], [(0, 0), (1, 1), (0, 1), (9, 9)]⟩

private def nonbridge : RotationSystem (lastEdgeGraph residual 0 1) where
  rotate :=
    Equiv.swap ((⟨0, by decide⟩, false) : Dart (lastEdgeGraph residual 0 1))
      (⟨0, by decide⟩, true) *
    Equiv.swap ((⟨0, by decide⟩, true) : Dart (lastEdgeGraph residual 0 1))
      (⟨2, by decide⟩, false) *
    Equiv.swap ((⟨2, by decide⟩, false) : Dart (lastEdgeGraph residual 0 1))
      (⟨4, by decide⟩, false) *
    Equiv.swap ((⟨1, by decide⟩, false) : Dart (lastEdgeGraph residual 0 1))
      (⟨1, by decide⟩, true) *
    Equiv.swap ((⟨1, by decide⟩, true) : Dart (lastEdgeGraph residual 0 1))
      (⟨4, by decide⟩, true) *
    Equiv.swap ((⟨4, by decide⟩, true) : Dart (lastEdgeGraph residual 0 1))
      (⟨2, by decide⟩, true) *
    Equiv.swap ((⟨3, by decide⟩, false) : Dart (lastEdgeGraph residual 0 1))
      (⟨3, by decide⟩, true)
  sameCycle_iff := by decide +kernel

-- Nonbridge contraction retains parallel loops, untouched components, and directed word order.
example : RotationCertificate.ofRotation (nonbridge.contractLastEdge (by decide)) =
      ⟨[1, 4, 3, 0, 5, 2, 7, 6]⟩ ∧
    contractLastEdgeGraph residual 0 1 =
      ⟨[1, 1, 9, 99, 99], [(1, 1), (1, 1), (1, 1), (9, 9)]⟩ ∧
    RotationCertificate.verifyGenusZero (contractLastEdgeGraph residual 0 1)
      (RotationCertificate.ofRotation (nonbridge.contractLastEdge (by decide))) = true := by
  decide +kernel

private abbrev mixed : Graph := ⟨[0, 1, 2, 3, 4, 99, 99], [(0, 1), (2, 3), (4, 4)]⟩

private def mixedSource : RotationSystem (lastEdgeGraph mixed 1 2) where
  rotate :=
    Equiv.swap ((⟨0, by decide⟩, true) : Dart (lastEdgeGraph mixed 1 2)) (⟨3, by decide⟩, false) *
    Equiv.swap ((⟨1, by decide⟩, false) : Dart (lastEdgeGraph mixed 1 2)) (⟨3, by decide⟩, true) *
    Equiv.swap ((⟨2, by decide⟩, false) : Dart (lastEdgeGraph mixed 1 2)) (⟨2, by decide⟩, true)
  sameCycle_iff := by decide +kernel

example : RotationCertificate.ofRotation mixedSource.deleteLastEdge = ⟨[0, 1, 2, 3, 5, 4]⟩ ∧
    RotationCertificate.verifyGenusZero mixed
      (RotationCertificate.ofRotation mixedSource.deleteLastEdge) = true ∧
    RotationCertificate.componentBool mixed 0 2 = false ∧
    RotationCertificate.componentBool mixed 0 1 = true := by decide +kernel

end ContractionAndDeletion

section DisjointTransportJoin

open Cslib.Complexity Graph.RotationSystem
open Cslib.ForMathlib.List (nextInCycles)

private abbrev G : Graph := ⟨[1000, 100000, 7, 9, 9], [(1000, 100000), (7, 7)]⟩
private abbrev c : Graph.RotationCertificate := ⟨[0, 1, 3, 2]⟩
private noncomputable def r : Graph.RotationSystem G :=
  Graph.RotationCertificate.decode G c (by decide)

example : (G.disjointUnion G).vertices =
      [2000, 200000, 14, 18, 18, 2001, 200001, 15, 19, 19] ∧
    (G.disjointUnion G).edges =
      [(2000, 200000), (14, 14), (2001, 200001), (15, 15)] := ⟨rfl, rfl⟩

example : Graph.RotationCertificate.ofRotation (r.disjointUnion r) =
      ⟨[0, 1, 3, 2, 4, 5, 7, 6]⟩ ∧
    Graph.RotationCertificate.verifyGenusZero (G.disjointUnion G)
      ⟨[0, 1, 3, 2, 4, 5, 7, 6]⟩ = true := by decide +kernel

private abbrev Gtr : Graph := ⟨[0, 1, 2, 3, 4, 5], [(0, 1), (2, 3), (5, 5)]⟩
private abbrev Htr : Graph :=
  ⟨[100, 200, 300, 400, 500, 600, 999, 999], [(600, 600), (300, 400), (100, 200)]⟩

private def rtr : Graph.RotationSystem Gtr where
  rotate := Equiv.swap (2, false) (2, true)
  sameCycle_iff := by decide +kernel

private def coords : Graph.Dart Gtr ≃ Graph.Dart Htr :=
  Equiv.prodCongr ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ (Equiv.refl Bool)

private theorem vertexFibers : ∀ a b : Graph.Dart Gtr,
    (coords a).vertex = (coords b).vertex ↔ a.vertex = b.vertex := by decide +kernel

example : Graph.RotationCertificate.ofRotation (rtr.transport coords vertexFibers) =
      ⟨[1, 0, 2, 3, 4, 5]⟩ ∧
    Graph.RotationCertificate.verifyGenusZero Htr ⟨[1, 0, 2, 3, 4, 5]⟩ = true := by
  decide +kernel

example : nextInCycles [[], [3], [1, 4, 2], []] 4 = 2 ∧
    nextInCycles [[], [3], [1, 4, 2], []] 2 = 1 ∧
    nextInCycles [[], [3], [1, 4, 2], []] 3 = 3 ∧
    nextInCycles [[], [3], [1, 4, 2], []] 99 = 99 := by decide

end DisjointTransportJoin

end CslibFrontierTests.RotationSystem
