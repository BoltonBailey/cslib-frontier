/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Probe
public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.AppendScopeIndex
public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.VariableCycleWords
import CslibFrontier.Logics.Propositional.CSP.Occurrence.Symbols
import CslibFrontier.Foundations.GroupTheory.Perm.Fin

/-!
# Actual body and marker coordinates in the structural boundary probe

Original body occurrences retain their literal indexed prefix positions. Canonical reversed
probe positions retain their original port labels. Every augmented occurrence is one of these
two kinds, without distinctness, nonempty-boundary or degree assumptions. At distinct ports,
the actual variable-cycle tail is exactly the original body prefix at the selected free label.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Cslib.Logic.PL Graph

variable {Rel V : Type} [DecidableEq V]

/-- The actual reversed-scope probe occurrence belonging to an original boundary position.
This proof-only coordinate map does not supply or search for a rotation. -/
noncomputable def probeOccurrence (F : CSP Rel V) (ports : List V) (i : Fin ports.length) :
    (probeBody F ports).Occurrence :=
  CSP.appendScopeOccurrenceEquiv (F.map fun ⟨r, scope⟩ => ⟨some r, scope⟩) none ports.reverse
    (Sum.inr ⟨ports.length - 1 - i.val, by simp only [List.length_reverse]; omega⟩)

omit [DecidableEq V] in
/-- Every structural marker belongs to the one appended constraint position. -/
theorem probeOccurrence_constraint (F : CSP Rel V) (ports : List V) (i : Fin ports.length) :
    (probeOccurrence F ports i).constraint.val = F.length := by
  change (probeOccurrence F ports i).record.constraint = _
  simp [probeOccurrence, probeBody, CSP.record_appendScopeOccurrenceEquiv_inr]

omit [DecidableEq V] in
/-- The actual probe scope position is exactly the reverse of the original port position. -/
theorem probeOccurrence_argument (F : CSP Rel V) (ports : List V) (i : Fin ports.length) :
    (probeOccurrence F ports i).pos.val = ports.length - 1 - i.val := by
  change (probeOccurrence F ports i).record.pos = _
  simp [probeOccurrence, probeBody, CSP.record_appendScopeOccurrenceEquiv_inr]

omit [DecidableEq V] in
/-- The structural probe scope has exactly the number of original boundary positions. -/
theorem length_scope_probeOccurrence (F : CSP Rel V) (ports : List V) (i : Fin ports.length) :
    (probeOccurrence F ports i).scope.length = ports.length := by
  simp [CSP.Occurrence.scope, probeOccurrence_constraint, probeBody]

omit [DecidableEq V] in
/-- Positive argument succession on the literal reversed probe scope follows the reverse
of the original port cycle. This is a directed equality, with no reflection convention. -/
theorem argumentSuccessor_probeOccurrence_reverse (F : CSP Rel V) (ports : List V)
    (i : Fin ports.length) :
    argumentSuccessor (probeOccurrence F ports (finRotate ports.length i)) =
      probeOccurrence F ports i := by
  refine CSP.Occurrence.eq_of_positions (by simp [probeOccurrence_constraint]) ?_
  grind [argumentSuccessor, val_finRotate, probeOccurrence_argument, probeOccurrence_constraint,
    probeBody]

/-- Probe positions follow the actual body prefix and the literal reversed port word. -/
theorem incidenceEdgeIndex_probeOccurrence (F : CSP Rel V) (ports : List V)
    (i : Fin ports.length) :
    incidenceEdgeIndex (probeOccurrence F ports i) =
      F.occurrences.length + (ports.length - 1 - i.val) := by
  erw [probeOccurrence, incidenceEdgeIndex_appendScopeOccurrenceEquiv_inr,
    CSP.occurrences_mapRelation]

omit [DecidableEq V] in
/-- Probe markers retain distinct indexed positions, even when their port names repeat. -/
theorem probeOccurrence_injective (F : CSP Rel V) (ports : List V) :
    Function.Injective (probeOccurrence F ports) := fun i j he =>
  Fin.ext (by grind [congrArg (·.pos.val) he, probeOccurrence_argument])

omit [DecidableEq V] in
/-- The reversed probe position still carries the original boundary label. -/
theorem var_probeOccurrence (F : CSP Rel V) (ports : List V) (i : Fin ports.length) :
    (probeOccurrence F ports i).var = ports[i.val] := by
  change (probeOccurrence F ports i).record.var = _
  grind [probeOccurrence, probeBody, CSP.record_appendScopeOccurrenceEquiv_inr]

omit [DecidableEq V] in
/-- Retain an actual body occurrence in the probe-augmented body's positional prefix. -/
noncomputable def bodyOccurrence (F : CSP Rel V) (ports : List V) (o : F.Occurrence) :
    (probeBody F ports).Occurrence :=
  (CSP.occurrenceRecordEquiv _).symm ⟨o.record, by
    rw [occurrences_probeBody]
    exact List.mem_append_left _ (CSP.mem_occurrences.mpr ⟨o, rfl⟩)⟩

omit [DecidableEq V] in
/-- Appending the structural probe retains each original record literally. -/
theorem record_bodyOccurrence (F : CSP Rel V) (ports : List V) (o : F.Occurrence) :
    (bodyOccurrence F ports o).record = o.record :=
  CSP.record_occurrenceRecordEquiv_symm _ _

omit [DecidableEq V] in
/-- Appending the probe retains the complete original scope at each indexed body row. -/
theorem scope_bodyOccurrence (F : CSP Rel V) (ports : List V) (o : F.Occurrence) :
    (probeBody F ports)[(bodyOccurrence F ports o).constraint.val].scope =
      F[o.constraint.val].scope := by
  simp [show (bodyOccurrence F ports o).constraint.val = o.constraint.val from
    congrArg (·.constraint) (record_bodyOccurrence F ports o), probeBody, o.constraint.isLt]

omit [DecidableEq V] in
/-- Appending the structural probe retains every original positional occurrence identity. -/
theorem bodyOccurrence_injective (F : CSP Rel V) (ports : List V) :
    Function.Injective (bodyOccurrence F ports) := fun o p he =>
  CSP.Occurrence.record_injective <| by simpa [record_bodyOccurrence] using congrArg (·.record) he

/-- Probe augmentation leaves every original incidence edge index unchanged. -/
theorem incidenceEdgeIndex_bodyOccurrence (F : CSP Rel V) (ports : List V)
    (o : F.Occurrence) : incidenceEdgeIndex (bodyOccurrence F ports o) = incidenceEdgeIndex o := by
  simp [incidenceEdgeIndex, record_bodyOccurrence, occurrences_probeBody,
    List.idxOf_append_of_mem (CSP.mem_occurrences.mpr ⟨o, rfl⟩)]

omit [DecidableEq V] in
/-- Probe augmentation retains the named variable at every original body occurrence. -/
theorem var_bodyOccurrence (F : CSP Rel V) (ports : List V) (o : F.Occurrence) :
    (bodyOccurrence F ports o).var = o.var :=
  congrArg CSP.OccurrenceRecord.var (record_bodyOccurrence F ports o)

omit [DecidableEq V] in
/-- The retained body prefix follows its original positive cyclic argument order after the
probe is appended. The relation-symbol injection and appended marker row preserve all scopes. -/
theorem argumentSuccessor_bodyOccurrence (F : CSP Rel V) (ports : List V) (o : F.Occurrence) :
    argumentSuccessor (bodyOccurrence F ports o) =
      bodyOccurrence F ports (argumentSuccessor o) := by
  have hrow (p : F.Occurrence) : (bodyOccurrence F ports p).constraint.val = p.constraint.val :=
    congrArg (·.constraint) (record_bodyOccurrence F ports p)
  have harg (p : F.Occurrence) : (bodyOccurrence F ports p).pos.val = p.pos.val :=
    congrArg (·.pos) (record_bodyOccurrence F ports p)
  refine CSP.Occurrence.eq_of_positions ((hrow o).trans (hrow (argumentSuccessor o)).symm) ?_
  simp only [argumentSuccessor, val_finRotate, harg, scope_bodyOccurrence]

/-- Every indexed occurrence in the probe's body prefix is exactly an original occurrence. -/
theorem exists_bodyOccurrence_of_prefix (F : CSP Rel V) (ports : List V)
    (p : (probeBody F ports).Occurrence) (hp : incidenceEdgeIndex p < F.occurrences.length) :
    ∃ o : F.Occurrence, bodyOccurrence F ports o = p := by
  obtain ⟨o, ho⟩ := CSP.mem_occurrences.mp
    (((occurrences_probeBody F ports ▸ List.prefix_append _ _).mem_iff_idxOf_lt_length _).mpr hp)
  exact ⟨o, CSP.Occurrence.record_injective ((record_bodyOccurrence F ports o).trans ho)⟩

/-- A body-prefix occurrence with a given variable and edge index is an original-body
occurrence with those same coordinates, in both directions. -/
theorem exists_probe_prefix_occurrence_iff (F : CSP Rel V) (ports : List V)
    (index : ℕ) (v : V) :
    (∃ p : (probeBody F ports).Occurrence, incidenceEdgeIndex p = index ∧
      p.var = v ∧ incidenceEdgeIndex p < F.occurrences.length) ↔
      ∃ o : F.Occurrence, incidenceEdgeIndex o = index ∧ o.var = v :=
  ⟨fun ⟨p, h1, h2, hp⟩ => by
    obtain ⟨o, rfl⟩ := exists_bodyOccurrence_of_prefix F ports p hp
    exact ⟨o, incidenceEdgeIndex_bodyOccurrence F ports o ▸ h1, var_bodyOccurrence F ports o ▸ h2⟩,
   fun ⟨o, h1, h2⟩ => ⟨bodyOccurrence F ports o, (incidenceEdgeIndex_bodyOccurrence ..).trans h1,
    (var_bodyOccurrence ..).trans h2,
    by simpa [incidenceEdgeIndex_bodyOccurrence, incidenceGraph_edges] using
      incidenceEdgeIndex_lt o⟩⟩

omit [DecidableEq V] in
/-- Every actual probe-augmented occurrence is an original body occurrence or one literal
reversed-scope marker. This coordinate decomposition requires no distinctness of ports. -/
theorem exists_bodyOccurrence_or_probeOccurrence (F : CSP Rel V) (ports : List V)
    (p : (probeBody F ports).Occurrence) :
    (∃ o : F.Occurrence, bodyOccurrence F ports o = p) ∨
      ∃ i : Fin ports.length, probeOccurrence F ports i = p := by
  classical
  by_cases hi : incidenceEdgeIndex p < F.occurrences.length
  · exact Or.inl (exists_bodyOccurrence_of_prefix F ports p hi)
  have hc := constraint_of_probe_occurrence F ports p (Nat.le_of_not_gt hi)
  have harg : p.pos.val < ports.length := by simpa [hc, probeBody] using p.pos.isLt
  exact Or.inr ⟨⟨ports.length - 1 - p.pos.val, by omega⟩,
    CSP.Occurrence.eq_of_positions ((probeOccurrence_constraint ..).trans hc.symm)
      (by grind [probeOccurrence_argument])⟩

/-- The local occurrence block read after a probe corner is exactly the actual body prefix
at that free variable. Canonical gadget ports discharge the boundary Nodup premise internally. -/
theorem mem_probe_cycleBlock_iff (F : CSP Rel V) (ports : List V) (hn : ports.Nodup)
    (c : RotationCertificate)
    (hc : RotationCertificate.verifyRotation (incidenceGraph (probeBody F ports)) c = true)
    (p : (probeBody F ports).Occurrence)
    (hp : F.occurrences.length ≤ incidenceEdgeIndex p) (index : ℕ) :
    index ∈ ((RotationCertificate.cycleWord c (incidenceDart p false).index).tail.map
      (fun j => j / 2)) ↔
      ∃ o : (probeBody F ports).Occurrence, incidenceEdgeIndex o = index ∧
        o.var = p.var ∧ incidenceEdgeIndex o < F.occurrences.length := by
  have hcons : (RotationCertificate.cycleWord c (incidenceDart p false).index).map (· / 2) =
      incidenceEdgeIndex p ::
        (RotationCertificate.cycleWord c (incidenceDart p false).index).tail.map (· / 2) := by
    simp [RotationCertificate.cycleWord, Graph.Dart.index, incidenceDart]
  have hnodup := (List.nodup_cons.mp (hcons ▸ nodup_variable_cycleBlock hc p)).1
  have hmem := hcons ▸ mem_variable_cycleBlock_iff hc p index
  refine ⟨fun hm => ?_, fun ⟨o, h1, hv, ho⟩ =>
    (List.mem_cons.mp (hmem.mpr ⟨o, h1, hv⟩)).resolve_left (by omega)⟩
  obtain ⟨o, rfl, hv⟩ := hmem.mp (List.mem_cons_of_mem _ hm)
  exact ⟨o, rfl, hv, Nat.lt_of_not_ge fun ho =>
    hnodup (probe_occurrence_eq_of_var_eq F ports hn o p ho hp hv ▸ hm)⟩

end Cslib.Complexity.CSP.OrderedBoundary
