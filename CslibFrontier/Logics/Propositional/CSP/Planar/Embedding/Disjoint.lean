/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Append
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.OccurrenceTransport
public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.VertexFibers

/-!
# Appending actual CSP bodies with disjoint variable supports

The positional occurrence correspondence transports the disjoint graph rotation to the
actual dense incidence names. Variable supports are disjoint; constraint positions occupy
separate blocks. Original row order, directed argument order and source numerical genus
are retained, including closed components and nullary constraints.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL Cslib.Logic.PL.CSP Graph Graph.RotationSystem

variable {Rel V : Type} [DecidableEq V]

/-- Actual disjoint graph darts map to the original argument positions in the appended body. -/
@[expose] noncomputable def appendDartEquiv (F H : CSP Rel V) :
    Dart ((incidenceGraph F).disjointUnion (incidenceGraph H)) ≃ Dart (incidenceGraph (F ++ H)) :=
  (disjointDartEquiv (incidenceGraph F) (incidenceGraph H)).symm.trans
    (((Equiv.sumCongr (incidenceDartEquiv F).symm (incidenceDartEquiv H).symm).trans
      (Equiv.sumProdDistrib F.Occurrence H.Occurrence Bool).symm).trans
      (((appendOccurrenceEquiv F H).prodCongr (Equiv.refl Bool)).trans
        (incidenceDartEquiv (F ++ H))))

/-- Left occurrence/end coordinates are literal through both indexed graph maps. -/
theorem appendDartEquiv_inl (F H : CSP Rel V) (o : F.Occurrence) (side : Bool) :
    appendDartEquiv F H (disjointDartEquiv _ _ (Sum.inl (incidenceDart o side))) =
      incidenceDart (appendOccurrenceEquiv F H (Sum.inl o)) side := by
  change appendDartEquiv F H (disjointDartEquiv _ _ (.inl (incidenceDartEquiv F (o, side)))) =
    incidenceDartEquiv (F ++ H) (_, side)
  simp [appendDartEquiv, -incidenceDartEquiv_apply]

/-- Right occurrence/end coordinates retain the exact right constraint block shift. -/
theorem appendDartEquiv_inr (F H : CSP Rel V) (o : H.Occurrence) (side : Bool) :
    appendDartEquiv F H (disjointDartEquiv _ _ (Sum.inr (incidenceDart o side))) =
      incidenceDart (appendOccurrenceEquiv F H (Sum.inr o)) side := by
  change appendDartEquiv F H (disjointDartEquiv _ _ (.inr (incidenceDartEquiv H (o, side)))) =
    incidenceDartEquiv (F ++ H) (_, side)
  simp [appendDartEquiv, -incidenceDartEquiv_apply]

/-- Endpoint fibers match precisely when the actual occurring variable supports are disjoint.
No condition is placed on repetitions inside either body or on its graph degrees. -/
theorem appendDartEquiv_vertex_eq_iff (F H : CSP Rel V) (hd : List.Disjoint F.vars H.vars)
    (a b : Dart ((incidenceGraph F).disjointUnion (incidenceGraph H))) :
    (appendDartEquiv F H a).vertex = (appendDartEquiv F H b).vertex ↔ a.vertex = b.vertex := by
  obtain ⟨a | a, rfl⟩ := (disjointDartEquiv _ _).surjective a <;>
  obtain ⟨b | b, rfl⟩ := (disjointDartEquiv _ _).surjective b <;>
  obtain ⟨⟨o, s⟩, rfl⟩ := (incidenceDartEquiv _).surjective a <;>
  obtain ⟨⟨p, t⟩, rfl⟩ := (incidenceDartEquiv _).surjective b <;>
  simp only [incidenceDartEquiv_apply, appendDartEquiv_inl, appendDartEquiv_inr,
    vertex_disjointDartEquiv_inl, vertex_disjointDartEquiv_inr,
    Nat.add_right_cancel_iff, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false,
    vertex_incidenceDart_eq_iff, Fin.ext_iff,
    show ∀ q : F.Occurrence, (appendOccurrenceEquiv F H (.inl q)).var = q.var from
      fun q => congrArg OccurrenceRecord.var (record_appendOccurrenceEquiv_inl F H q),
    show ∀ q : H.Occurrence, (appendOccurrenceEquiv F H (.inr q)).var = q.var from
      fun q => congrArg OccurrenceRecord.var (record_appendOccurrenceEquiv_inr F H q),
    show ∀ q : F.Occurrence, (appendOccurrenceEquiv F H (.inl q)).constraint.val = q.constraint.val
      from fun _ => rfl,
    show ∀ q : H.Occurrence, (appendOccurrenceEquiv F H (.inr q)).constraint.val =
      F.length + q.constraint.val from fun _ => rfl,
    Nat.add_left_cancel_iff]
  · grind [o.constraint.isLt, p.var_mem, List.disjoint_left.mp hd o.var_mem]
  · grind [p.constraint.isLt, o.var_mem, List.disjoint_left.mp hd p.var_mem]

/-- Positional concatenation commutes with actual edge reversal. -/
theorem reverse_appendDartEquiv (F H : CSP Rel V)
    (d : Dart ((incidenceGraph F).disjointUnion (incidenceGraph H))) :
    appendDartEquiv F H d.reverse = (appendDartEquiv F H d).reverse := by
  obtain ⟨d | d, rfl⟩ := (disjointDartEquiv _ _).surjective d <;>
    obtain ⟨⟨o, s⟩, rfl⟩ := (incidenceDartEquiv _).surjective d <;>
    rw [← reverse_disjointDartEquiv, incidenceDartEquiv_apply]
  · exact (appendDartEquiv_inl F H o !s).trans (congrArg Dart.reverse (appendDartEquiv_inl ..)).symm
  · exact (appendDartEquiv_inr F H o !s).trans (congrArg Dart.reverse (appendDartEquiv_inr ..)).symm

/-- Append two actual incidence rotations with disjoint occurring variable names. -/
@[expose] noncomputable def appendRotation (F H : CSP Rel V) (hd : List.Disjoint F.vars H.vars)
    (r : RotationSystem (incidenceGraph F)) (s : RotationSystem (incidenceGraph H)) :
    RotationSystem (incidenceGraph (F ++ H)) :=
  (r.disjointUnion s).transport (appendDartEquiv F H) (appendDartEquiv_vertex_eq_iff F H hd)

/-- Target numerical genus follows from the two endpoint-declared source incidences. -/
theorem numericalGenusZero_appendRotation (F H : CSP Rel V) (hd : List.Disjoint F.vars H.vars)
    (r : RotationSystem (incidenceGraph F)) (s : RotationSystem (incidenceGraph H))
    (hr : r.NumericalGenusZero) (hs : s.NumericalGenusZero) :
    (appendRotation F H hd r s).NumericalGenusZero :=
  (r.disjointUnion s).numericalGenusZero_transport _ (appendDartEquiv_vertex_eq_iff F H hd)
    (reverse_appendDartEquiv F H)
    (endpoints_declared_disjointUnion _ _ (incidenceVertices_declared F)
      (incidenceVertices_declared H))
    (incidenceVertices_declared _) (r.numericalGenusZero_disjointUnion s
      (incidenceVertices_declared F) (incidenceVertices_declared H) hr hs)

/-- Appended successors are exactly the two old source rotations in positional coordinates. -/
theorem rotate_appendRotation (F H : CSP Rel V) (hd : List.Disjoint F.vars H.vars)
    (r : RotationSystem (incidenceGraph F)) (s : RotationSystem (incidenceGraph H))
    (d : Dart (incidenceGraph F) ⊕ Dart (incidenceGraph H)) :
    (appendRotation F H hd r s).rotate (appendDartEquiv F H (disjointDartEquiv _ _ d)) =
      appendDartEquiv F H (disjointDartEquiv _ _ (Sum.map r.rotate s.rotate d)) := by
  simp [appendRotation, transport, rotate_disjointUnion]

/-- Original clockwise argument order is inherited on both exact constraint blocks. -/
theorem respectsArgumentOrder_appendRotation (F H : CSP Rel V)
    (hd : List.Disjoint F.vars H.vars) (r : RotationSystem (incidenceGraph F))
    (s : RotationSystem (incidenceGraph H)) (hr : RespectsArgumentOrder r)
    (hs : RespectsArgumentOrder s) : RespectsArgumentOrder (appendRotation F H hd r s) := by
  intro o
  obtain ⟨o | o, rfl⟩ := (appendOccurrenceEquiv F H).surjective o
  · simpa [← appendDartEquiv_inl, rotate_appendRotation,
      argumentSuccessor_appendOccurrenceEquiv] using hr o
  · simpa [← appendDartEquiv_inr, rotate_appendRotation,
      argumentSuccessor_appendOccurrenceEquiv] using hs o

/-- Full checker acceptance for the actual appended body, derived from its source rotations. -/
theorem verifyRotationCertificate_appendRotation (F H : CSP Rel V)
    (hd : List.Disjoint F.vars H.vars) (r : RotationSystem (incidenceGraph F))
    (s : RotationSystem (incidenceGraph H)) (hr : r.NumericalGenusZero)
    (hs : s.NumericalGenusZero) (hor : RespectsArgumentOrder r) (hos : RespectsArgumentOrder s) :
    verifyRotationCertificate (F ++ H) (RotationCertificate.ofRotation
      (appendRotation F H hd r s)) = true :=
  verifyRotationCertificate_ofRotation _ (numericalGenusZero_appendRotation F H hd r s hr hs)
    (respectsArgumentOrder_appendRotation F H hd r s hor hos)

end Cslib.Complexity.CSP
