/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLaneLevel
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VariableWidthNetwork

/-!
# Carrying local tensors between numbered binary levels

A physical source-slot identifier determines the new width, and the destination
numbering agrees with the new level's rotation on that same identifier. Transport
therefore carries every local vertex entry as well as every width across a step.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry

/-- A dart is labeled at the source by a base slot and full lane. -/
abbrev Arc (n d r : ℕ) := (Fin n × Fin d) × BitString r

/-- Drop the slot number to obtain the physical position. -/
def site {n d r : ℕ} : Arc n d r → Fin n × BitString r
  | ((v, _), g) => (v, g)

/-- The outgoing slot of a dart at its source position. -/
abbrev Arc.slot {n d r : ℕ} : Arc n d r → Fin d
  | ((_, k), _) => k

/-- Exact variable-width local tensors on the numbered level. -/
abbrev Level.Network {n d r : ℕ} (A : Level n d r) (K : Type*) :=
  WidthNetwork site (site ∘ A.route) K

/-- Numberings of vertices and edges that preserve the two oriented incidences. -/
structure Numbering {V E V' E' : Type*} (src dst : E → V) (src' dst' : E' → V') where
  /-- Numbered vertex coordinates. -/
  nodes : V ≃ V'
  /-- Numbered outgoing edge coordinates. -/
  edges : E ≃ E'
  /-- The source commutes with the numbering. -/
  source_eq : ∀ e, src' (edges e) = nodes (src e)
  /-- The destination commutes with the same edge numbering. -/
  target_eq : ∀ e, dst' (edges e) = nodes (dst e)

namespace Numbering

variable {V E V' E' K : Type*} {src dst : E → V} {src' dst' : E' → V'}
    (I : Numbering src dst src' dst') (N : WidthNetwork src dst K)

/-- Send all vertex entries and widths through one physical numbering. -/
def network : WidthNetwork src' dst' K := N.reindex I.nodes I.edges I.source_eq I.target_eq

/-- The transported tensors contract to their original value. -/
theorem value [Finite V] [Finite V'] [Finite E] [Finite E'] [CommSemiring K] :
    (I.network N).value = N.value :=
  N.value_reindex I.nodes I.edges I.source_eq I.target_eq

/-- All numbered darts are charged at the same physical masses. -/
theorem energy [Fintype E] [Fintype E'] : (I.network N).energy = N.energy :=
  N.energy_reindex I.nodes I.edges I.source_eq I.target_eq

end Numbering

/-- Split the old lane of every dart and every vertex. This transports arbitrary
incoming tensor values on the flat graph to the actual shrinking geometry. -/
def inputNumbering {n d r : ℕ} {T L : Type*} (A : Level n d r) (G : Geometry (Fin n) T L d)
    (read : BitString r ≃ (Fin (2 * d + 1) → Bool) × (Fin d × (T × L)))
    (old : ∀ a g, G.move (a, read g) = (A.base a, read (g + A.shift a))) :
    Numbering site (site ∘ A.route) oldPosition (oldPosition ∘ G.move) where
  nodes := (Equiv.refl _).prodCongr read
  edges := (Equiv.refl _).prodCongr read
  source_eq := fun _ => rfl
  target_eq := by
    rintro ⟨a, g⟩
    change oldPosition (G.move (a, read g)) = _
    rw [old]
    rfl

namespace GeometryNumbering

variable {X T : Type*} {d r out : ℕ} [AddGroup T] [Fintype X] [Fintype T]
    [DecidableEq X] [DecidableEq T] (G : Geometry X T (BitString r) d)
    (commute : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
    (first : Bool) [LinearOrder (G.PaddedSlot first out)] (pad : Equiv.Perm T)
    {n : ℕ} (nodes : (X × T) ≃ Fin n)

/-- Reassociate the packed position and number its base, retaining the suffix. -/
def positions : Position X T (BitString r) ≃ Fin n × BitString r :=
  (Equiv.prodAssoc X T (BitString r)).symm.trans (nodes.prodCongr (Equiv.refl _))

/-- Renumber the tagged base after putting its local slot next to the base. -/
def darts : (((X × T) × Fin out) × BitString r) ≃ Arc n out r :=
  (nodes.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)

/-- Read the outgoing or incoming numbered dart for one regularized identifier. -/
def endpoint (outgoing : Bool) : G.PaddedSlot first out ≃ Arc n out r :=
  (G.relativeSlots commute first outgoing pad).trans (baseCoordinates.trans (darts nodes))

/-- The packed network of any selected joint payload can be used on the actual next
level. Its destination incidence uses the same physical identifier as its source. -/
def outputNumbering (next : Level n out r)
    (route : ∀ b, next.route (darts nodes b) =
      darts nodes (G.inBaseCoordinates commute first pad b)) :
    Numbering (G.paddedEnd (out := out) pad first true) (G.paddedEnd pad first false)
      site (site ∘ next.route) where
  nodes := positions nodes
  edges := endpoint G commute first pad nodes true
  source_eq := fun _ => rfl
  target_eq := by
    intro e
    change site (next.route (darts nodes (baseCoordinates
      (G.relativeSlots commute first true pad e)))) = _
    rw [route, G.inBaseCoordinates_baseCoordinates]
    rfl

end GeometryNumbering

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
