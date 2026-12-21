/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Boundary
public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.LastArgument
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.EdgeDeletion
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Restriction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateTransport
import CslibFrontier.Logics.Propositional.CSP.Occurrence.AppendLast
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.ArgumentIndices

/-!
# Actual CSP last-argument deletion and the boundary restriction program

The positional incidence transports retain the literal generated table, even when dense
variable and constraint names change. This identifies actual CSP deletion with the existing
bounded boundary scan. Accepted raw certificates supply their own exact clock length.
Target rotation validity, clockwise argument order and componentwise numerical genus are
proved internally. In gadget recipes this structural deletion removes a probe argument;
original-language relation scopes and their semantics are retained separately by the recipe.

## Main results

* `Cslib.Complexity.CSP.OrderedBoundary.ofRotation_deleteLastArgumentRotation`: exact output table.
* `Cslib.Complexity.CSP.OrderedBoundary.verifyRotationCertificate_restrictPrefix_lastArgument`:
  ordered numerical target acceptance from the actual supplied source certificate.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Cslib.Logic.PL Graph Graph.RotationSystem

variable {Rel V : Type} [DecidableEq V]

/-- An accepted source table funds the scan by its actual occurrence count, including
the one final argument being removed. This applies directly to raw supplied certificates. -/
theorem length_accepted_lastArgument_certificate (F : CSP Rel V) (r : Rel)
    (scope : List V) (v : V) (c : RotationCertificate)
    (h : RotationCertificate.verifyRotation
      (incidenceGraph (F ++ [Constraint.mk r (scope ++ [v])])) c = true) :
    c.successor.length = 2 * ((F ++ [Constraint.mk r scope]).occurrences.length + 1) := by
  rw [RotationCertificate.length_of_verifyRotation h, incidenceGraph_edges,
    List.length_map, CSP.occurrences_append_last_argument, List.length_append,
    List.length_singleton]

/-- Actual CSP scope deletion produces exactly the boundary program's table. The equality
accounts for changing dense vertex names through positional dart transport. -/
theorem ofRotation_deleteLastArgumentRotation (F : CSP Rel V) (r : Rel) (scope : List V) (v : V)
    (ρ : RotationSystem (incidenceGraph (F ++ [Constraint.mk r (scope ++ [v])]))) :
    RotationCertificate.ofRotation (deleteLastArgumentRotation F r scope v ρ) =
      restrictPrefix (2 * (F ++ [Constraint.mk r scope]).occurrences.length)
        (RotationCertificate.ofRotation ρ) := by
  rw [deleteLastArgumentRotation, ofRotation_transport _ _ _ fun _ => rfl,
    ← restrictPrefix_ofRotation_deleteLastEdge, lastArgumentSourceRotation,
    ofRotation_graphEqDartEquiv]
  simp [lastArgumentPrefixGraph]

/-- On an accepted raw numerical source certificate, the literal boundary restriction
passes the actual target numerical checker. Dense renaming, repeated variables and
nullary or disconnected constraints are handled internally by positional transport. -/
theorem verifyGenusZero_restrictPrefix_lastArgument (F : CSP Rel V) (r : Rel)
    (scope : List V) (v : V) (c : RotationCertificate)
    (h : RotationCertificate.verifyGenusZero
      (incidenceGraph (F ++ [Constraint.mk r (scope ++ [v])])) c = true) :
    RotationCertificate.verifyGenusZero (incidenceGraph (F ++ [Constraint.mk r scope]))
      (restrictPrefix (2 * (F ++ [Constraint.mk r scope]).occurrences.length) c) = true := by
  obtain ⟨hrot, hgenus⟩ := (RotationCertificate.verifyGenusZero_eq_true_iff _ _).mp h
  rw [← RotationCertificate.ofRotation_decode hrot, ← ofRotation_deleteLastArgumentRotation,
    RotationCertificate.verifyGenusZero_eq_true_iff]
  refine ⟨RotationCertificate.verifyRotation_ofRotation _ (incidenceVertices_declared _), ?_⟩
  rw [RotationCertificate.decode_ofRotation _ (incidenceVertices_declared _)]
  exact numericalGenusZero_deleteLastArgumentRotation F r scope v _ hgenus

/-- An accepted raw source rotation retains its clockwise cyclic argument order under the
actual last-argument restriction program. The source checker supplies the scan clock. -/
theorem verifyArgumentOrder_restrictPrefix_lastArgument (F : CSP Rel V) (r : Rel)
    (scope : List V) (v : V) (c : RotationCertificate)
    (h : RotationCertificate.verifyRotation
      (incidenceGraph (F ++ [Constraint.mk r (scope ++ [v])])) c = true)
    (ho : verifyArgumentOrder (F ++ [Constraint.mk r (scope ++ [v])]) c = true) :
    verifyArgumentOrder (F ++ [Constraint.mk r scope])
      (restrictPrefix (2 * (F ++ [Constraint.mk r scope]).occurrences.length) c) = true := by
  have hc : 2 ≤ c.successor.length := by
    rw [length_accepted_lastArgument_certificate F r scope v c h]
    omega
  have hpre : (F ++ [Constraint.mk r (scope ++ [v])]).occurrences.zipIdx =
      (F ++ [Constraint.mk r scope]).occurrences.zipIdx ++
        [(⟨F.length, scope.length, v⟩, (F ++ [Constraint.mk r scope]).occurrences.length)] := by
    simp [CSP.occurrences_append_last_argument, List.zipIdx_append]
  simp only [verifyArgumentOrder, List.all_eq_true, decide_eq_true_eq] at ho ⊢
  rintro ⟨⟨i, j, w⟩, k⟩ he
  have hsrc := ho _ (hpre ▸ List.mem_append_left _ he)
  obtain ⟨hk, hrec⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
  obtain ⟨o, hrecord⟩ := CSP.mem_occurrences.mp (List.mem_iff_getElem.mpr ⟨k, hk, hrec⟩)
  obtain ⟨rfl, rfl, rfl⟩ : o.constraint.val = i ∧ o.pos.val = j ∧ o.var = w := by
    simpa only [CSP.Occurrence.record, CSP.OccurrenceRecord.mk.injEq] using hrecord
  have hn := argumentNextIndex_lt_occurrences o
  by_cases hlast : o.constraint.val = F.length ∧ o.pos.val + 1 = scope.length
  · rw [argumentNextIndex_append_last_argument, ite_eq_left hlast] at hsrc
    have hwrap := ho _ (hpre ▸ List.mem_append_right _ (List.mem_singleton_self _))
    rw [argumentNextIndex_append_last_argument_wrap F r scope v o hlast.1 hlast.2,
      ← hsrc] at hwrap
    rw [getD_restrictPrefix_two c _ _ (by omega) hc (by omega) (by omega), hwrap]
  · rw [argumentNextIndex_append_last_argument, ite_eq_right hlast] at hsrc
    rw [getD_restrictPrefix_one c _ _ (by omega) (by omega) (by omega), hsrc]

/-- Full ordered numerical acceptance of the computed target certificate on the original
CSP lists. Source acceptance is the only certificate premise: target rotation, argument
order and componentwise numerical genus are all proved internally. -/
theorem verifyRotationCertificate_restrictPrefix_lastArgument (F : CSP Rel V) (r : Rel)
    (scope : List V) (v : V) (c : RotationCertificate)
    (h : verifyRotationCertificate (F ++ [Constraint.mk r (scope ++ [v])]) c = true) :
    verifyRotationCertificate (F ++ [Constraint.mk r scope])
      (restrictPrefix (2 * (F ++ [Constraint.mk r scope]).occurrences.length) c) = true := by
  simp only [verifyRotationCertificate, Bool.and_eq_true] at h ⊢
  exact ⟨verifyGenusZero_restrictPrefix_lastArgument F r scope v c h.1,
    verifyArgumentOrder_restrictPrefix_lastArgument F r scope v c
      ((RotationCertificate.verifyGenusZero_eq_true_iff _ _).mp h.1).1 h.2⟩

end Cslib.Complexity.CSP.OrderedBoundary
