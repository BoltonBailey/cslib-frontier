/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Boundary
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.LastArgument
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Restriction
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Symbols
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Nullary

/-!
# Removing the structural boundary probe

The probe contributes a suffix of positional occurrences. Its nullary case is a declared
point and leaves the exact supplied body table unchanged. These original structural facts
keep all original-language constraints and their argument orders intact.

## Main results

* `Cslib.Complexity.CSP.OrderedBoundary.bodyCertificate_accepted_of_probe`: actual body acceptance
  extracted internally from a supplied probe certificate, with the explicit `ports.Nodup` guard.
* `Cslib.Complexity.CSP.OrderedBoundary.Witness.ofProbe`: constructs the complete checked witness.
* `Cslib.Complexity.CSP.OrderedBoundary.Witness.forgetHead`: deletes one actual boundary marker.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Cslib.Logic.PL Graph

variable {Rel V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- The probe's reversed scope contributes a literal suffix of indexed argument records. -/
theorem occurrences_probeBody (F : CSP Rel V) (ports : List V) :
    (probeBody F ports).occurrences = F.occurrences ++
      (ports.reverse.zipIdx.map fun (v, j) => ⟨F.length, j, v⟩) := by
  simp [probeBody, CSP.occurrences, CSP.varCNF, Cslib.Logic.PL.occurrences,
    List.zipIdx_append, List.zipIdx_map, List.flatMap_append, List.map_flatMap,
    List.map_map, Function.comp_def, -List.map_reverse]

omit [DecidableEq V] in
/-- Probe edge counts use the actual boundary word, even when names repeat. -/
theorem length_occurrences_probeBody (F : CSP Rel V) (ports : List V) :
    (probeBody F ports).occurrences.length = F.occurrences.length + ports.length := by
  simp only [occurrences_probeBody, List.length_append, List.length_map,
    List.length_zipIdx, List.length_reverse]

/-- A checked boundary table has exactly the body darts followed by the actual probe darts.
This counts boundary positions, including unused names, and retains closed/nullary bodies. -/
theorem Witness.length_certificate {F : CSP Rel V} {ports : List V}
    (w : Witness F ports) :
    w.certificate.successor.length = 2 * (F.occurrences.length + ports.length) := by
  simpa only [incidenceGraph_edges, List.length_map, length_occurrences_probeBody] using
    RotationCertificate.length_of_verifyRotation
      ((verifyRotationCertificate_eq_true_iff _ _).mp w.probe_accepted).choose

/-- A source occurrence belongs to the body prefix exactly when its constraint position
precedes the structural probe center. This concerns positions, not distinct scope records. -/
theorem incidenceEdgeIndex_probeBody_lt_iff (F : CSP Rel V) (ports : List V)
    (o : (probeBody F ports).Occurrence) :
    incidenceEdgeIndex o < F.occurrences.length ↔ o.constraint.val < F.length := by
  have hprefix : F.occurrences <+: (probeBody F ports).occurrences :=
    occurrences_probeBody F ports ▸ List.prefix_append _ _
  rw [incidenceEdgeIndex, ← hprefix.mem_iff_idxOf_lt_length]
  refine ⟨fun hm => ?_, fun hi => (List.mem_append.mp
    (occurrences_probeBody F ports ▸ CSP.mem_occurrences.mpr ⟨o, rfl⟩)).resolve_right fun hm => ?_⟩
  · obtain ⟨p, hp⟩ := CSP.mem_occurrences.mp hm
    exact (show p.constraint.val = o.constraint.val from
      congrArg CSP.OccurrenceRecord.constraint hp) ▸ p.constraint.isLt
  · obtain ⟨_, -, he⟩ := List.mem_map.mp hm
    exact hi.ne' (congrArg CSP.OccurrenceRecord.constraint he)

/-- A deleted probe occurrence lies at the one appended constraint center. -/
theorem constraint_of_probe_occurrence (F : CSP Rel V) (ports : List V)
    (o : (probeBody F ports).Occurrence) (ho : F.occurrences.length ≤ incidenceEdgeIndex o) :
    o.constraint.val = F.length := by
  have hnot := (incidenceEdgeIndex_probeBody_lt_iff F ports o).not.mp (Nat.not_lt.mpr ho)
  have hbound : o.constraint.val < F.length + 1 := by simpa [probeBody] using o.constraint.isLt
  omega

/-- Distinct named boundary ports supply at most one probe occurrence at each variable.
Body occurrences may repeat labels and constraint records arbitrarily. -/
theorem probe_occurrence_eq_of_var_eq (F : CSP Rel V) (ports : List V)
    (hn : ports.Nodup) (o p : (probeBody F ports).Occurrence)
    (ho : F.occurrences.length ≤ incidenceEdgeIndex o)
    (hp : F.occurrences.length ≤ incidenceEdgeIndex p) (hv : o.var = p.var) : o = p := by
  have hoc := constraint_of_probe_occurrence F ports o ho
  have hpc := constraint_of_probe_occurrence F ports p hp
  have hvar (a : (probeBody F ports).Occurrence) (ha : a.constraint.val = F.length) :
      ports.reverse[a.pos.val]'(by simpa [probeBody, ha] using a.pos.isLt) = a.var := by
    simp [CSP.Occurrence.var, probeBody, ha]
  exact CSP.Occurrence.eq_of_positions (hoc.trans hpc.symm)
    ((List.nodup_reverse.mpr hn).getElem_inj_iff.mp
      ((hvar o hoc).trans (hv.trans (hvar p hpc).symm)))

private theorem side_probe_dart_of_body_vertex (F : CSP Rel V) (ports : List V)
    (d a : Dart (incidenceGraph (probeBody F ports)))
    (hd : d.1.val < F.occurrences.length) (ha : F.occurrences.length ≤ a.1.val)
    (hv : a.vertex = d.vertex) : a.2 = false := by
  obtain ⟨o, ho⟩ := exists_incidenceDart d
  obtain ⟨p, hp⟩ := exists_incidenceDart a
  have hoc := (incidenceEdgeIndex_probeBody_lt_iff F ports o).mp (by rwa [← ho] at hd)
  have hpc := constraint_of_probe_occurrence F ports p (by rwa [← hp] at ha)
  have hvo : (probeBody F ports).distinctVars.idxOf o.var < (probeBody F ports).numVars :=
    (probeBody F ports).length_distinctVars ▸
      List.idxOf_lt_length_of_mem (CSP.mem_distinctVars.mpr o.var_mem)
  rw [← ho, ← hp, vertex_incidenceDart, vertex_incidenceDart] at hv
  grind

/-- At a vertex touched by a body dart, distinct boundary names leave at most one probe
dart. Repeated body visits and cutvertices are unrestricted. The probe center is excluded
by its actual constraint position, rather than by an assumed free-port injection. -/
theorem probe_dart_eq_of_body_vertex (F : CSP Rel V) (ports : List V) (hn : ports.Nodup)
    (d a b : Dart (incidenceGraph (probeBody F ports)))
    (hd : d.1.val < F.occurrences.length)
    (ha : F.occurrences.length ≤ a.1.val) (hb : F.occurrences.length ≤ b.1.val)
    (hav : a.vertex = d.vertex) (hbv : b.vertex = d.vertex) : a = b := by
  have hsa := side_probe_dart_of_body_vertex F ports d a hd ha hav
  have hsb := side_probe_dart_of_body_vertex F ports d b hd hb hbv
  obtain ⟨o, ho⟩ := exists_incidenceDart a
  obtain ⟨p, hp⟩ := exists_incidenceDart b
  have hv := hav.trans hbv.symm
  rw [← ho, ← hp, hsa, hsb, vertex_incidenceDart, vertex_incidenceDart] at hv
  have he := probe_occurrence_eq_of_var_eq F ports hn o p (by rwa [← ho] at ha)
    (by rwa [← hp] at hb) ((List.idxOf_inj (CSP.mem_distinctVars.mpr o.var_mem)).mp hv)
  rw [← ho, ← hp, hsa, hsb, he]

/-- A body dart returns to the body within two clockwise rotation steps when the named
boundary word is duplicate-free. No face/genus premise or body-degree bound is needed. -/
theorem rotate_probeBody_short_returns (F : CSP Rel V) (ports : List V) (hn : ports.Nodup)
    (r : RotationSystem (incidenceGraph (probeBody F ports)))
    (d : Dart (incidenceGraph (probeBody F ports))) (hd : d.1.val < F.occurrences.length) :
    (r.rotate d).1.val < F.occurrences.length ∨
      (r.rotate (r.rotate d)).1.val < F.occurrences.length := by
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  have he := probe_dart_eq_of_body_vertex F ports hn d (r.rotate d) (r.rotate (r.rotate d))
    hd h.1 h.2 (r.vertex_rotate d) ((r.vertex_rotate _).trans (r.vertex_rotate d))
  have := congrArg (fun a => a.1.val) (r.rotate.injective he)
  omega

/-- The supplied accepted table has the same two-step first-return property, at its actual
body dart prefix. The length comes from occurrences, not encoded labels or successor entries. -/
theorem probeBody_certificate_short_returns (F : CSP Rel V) (ports : List V)
    (hn : ports.Nodup) (c : RotationCertificate)
    (h : RotationCertificate.verifyRotation (incidenceGraph (probeBody F ports)) c = true) :
    ∀ i < 2 * F.occurrences.length,
      c.successor.getD i 0 < 2 * F.occurrences.length ∨
        c.successor.getD (c.successor.getD i 0) 0 < 2 * F.occurrences.length := by
  intro i hi
  let G := incidenceGraph (probeBody F ports)
  have hb : i < 2 * G.edges.length := by
    rw [incidenceGraph_edges, List.length_map, length_occurrences_probeBody]
    omega
  let d := (Dart.indexEquiv G).symm ⟨i, hb⟩
  have hd : d.index = i := congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨i, hb⟩)
  have hde : d.1.val < F.occurrences.length := by
    simp only [Dart.index] at hd
    omega
  have hidx (a : Dart G) (ha : a.1.val < F.occurrences.length) :
      a.index < 2 * F.occurrences.length := by
    rcases a with ⟨_, _ | _⟩ <;>
      simp only [Dart.index, Bool.toNat_false, Bool.toNat_true] at ha ⊢ <;> omega
  rw [← hd, ← RotationCertificate.index_decode_rotate h,
    ← RotationCertificate.index_decode_rotate h]
  exact (rotate_probeBody_short_returns F ports hn _ d hde).imp (hidx _) (hidx _)

/-- An accepted raw rotation funds restriction to its full table and stays literally equal.
The empty table is included; no source label or table entry supplies an iteration clock. -/
theorem restrictPrefix_eq_self_of_verifyRotation {G : Graph} {c : RotationCertificate}
    (h : RotationCertificate.verifyRotation G c = true) :
    restrictPrefix c.successor.length c = c := by
  refine restrictPrefix_eq_self c fun i hi => ?_
  have hb : i < 2 * G.edges.length := RotationCertificate.length_of_verifyRotation h ▸ hi
  let d := (Dart.indexEquiv G).symm ⟨i, hb⟩
  have hd : d.index = i := congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨i, hb⟩)
  rw [← hd, ← RotationCertificate.index_decode_rotate h d,
    RotationCertificate.length_of_verifyRotation h]
  exact (Dart.indexEquiv G _).isLt

/-- A zero-port probe is only an isolated constraint point. Its raw ordered numerical
certificate is accepted for the literal original-language body without changing the table. -/
theorem verifyRotationCertificate_probeBody_nil (F : CSP Rel V) (c : RotationCertificate) :
    verifyRotationCertificate (probeBody F []) c = verifyRotationCertificate F c := by
  simp only [probeBody, List.reverse_nil, verifyRotationCertificate_append_nullary,
    verifyRotationCertificate_mapRelation]

/-- At zero ports the canonical executable body restriction returns the very same accepted
raw table, including an empty body and arbitrary original nullary constraints. -/
theorem bodyCertificate_eq_of_probe_nil {F : CSP Rel V} {c : RotationCertificate}
    (h : verifyRotationCertificate (probeBody F []) c = true) : bodyCertificate F c = c := by
  obtain ⟨hrot, -, -⟩ := (verifyRotationCertificate_eq_true_iff _ _).mp
    (verifyRotationCertificate_probeBody_nil F c ▸ h)
  have hn : c.successor.length = 2 * F.occurrences.length := by
    rw [RotationCertificate.length_of_verifyRotation hrot, incidenceGraph_edges, List.length_map]
  rw [bodyCertificate, ← hn]
  exact restrictPrefix_eq_self_of_verifyRotation hrot

/-- Deleting the first marker computes an accepted probe for the inherited remaining word.
The body, all original relation scopes and their clockwise argument rotations are retained. -/
theorem verifyRotationCertificate_restrictPrefix_probe_cons (F : CSP Rel V) (p : V)
    (ports : List V) (c : RotationCertificate)
    (h : verifyRotationCertificate (probeBody F (p :: ports)) c = true) :
    verifyRotationCertificate (probeBody F ports)
      (restrictPrefix (2 * (probeBody F ports).occurrences.length) c) = true := by
  simpa only [probeBody] using verifyRotationCertificate_restrictPrefix_lastArgument
    (F.map fun c => Constraint.mk (some c.rel) c.scope) none ports.reverse p c
    (by simpa only [probeBody, List.reverse_cons] using h)

/-- Acceptance of the actual augmented probe table internally supplies acceptance of its
canonical body restriction when the boundary names are distinct. Nullary and disconnected
body constraints are retained, and the empty body needs no nonempty-alphabet premise. -/
theorem bodyCertificate_accepted_of_probe (F : CSP Rel V) (ports : List V)
    (hn : ports.Nodup) (c : RotationCertificate)
    (h : verifyRotationCertificate (probeBody F ports) c = true) :
    verifyRotationCertificate F (bodyCertificate F c) = true := by
  induction ports generalizing c with
  | nil =>
    rw [bodyCertificate_eq_of_probe_nil h]
    rwa [verifyRotationCertificate_probeBody_nil] at h
  | cons p ports ih =>
    have hbody := ih hn.of_cons _
      (verifyRotationCertificate_restrictPrefix_probe_cons F p ports c h)
    obtain ⟨hrot, -, -⟩ := (verifyRotationCertificate_eq_true_iff _ _).mp h
    have hc : 2 ≤ c.successor.length := by
      simp only [RotationCertificate.length_of_verifyRotation hrot, incidenceGraph_edges,
        List.length_map, length_occurrences_probeBody, List.length_cons]
      omega
    have hmn := Nat.mul_le_mul_left 2
      (length_occurrences_probeBody F ports ▸ Nat.le_add_right _ ports.length)
    rwa [bodyCertificate, restrictPrefix_restrictPrefix_of_short_returns c _ _ hmn hc
      (probeBody_certificate_short_returns F (p :: ports) hn c hrot)] at hbody

/-- Construct the full actual-body boundary witness directly from its supplied probe table.
Body acceptance is proved internally; this is not a template-planarity provider premise. -/
@[expose] def Witness.ofProbe {F : CSP Rel V} {ports : List V} (hn : ports.Nodup)
    (c : RotationCertificate) (h : verifyRotationCertificate (probeBody F ports) c = true) :
    Witness F ports where
  certificate := c
  accepted := (verify_eq_true_iff _ _ _).mpr
    ⟨bodyCertificate_accepted_of_probe F ports hn c h, h⟩

/-- Forget the first boundary marker by deleting its actual final probe argument. The
original body is unchanged, including repeated body variables and closed components. -/
@[expose] def Witness.forgetHead {F : CSP Rel V} {p : V} {ports : List V}
    (w : Witness F (p :: ports)) (hn : ports.Nodup) : Witness F ports :=
  Witness.ofProbe hn
    (restrictPrefix (2 * (probeBody F ports).occurrences.length) w.certificate)
    (verifyRotationCertificate_restrictPrefix_probe_cons F p ports w.certificate w.probe_accepted)

/-- First-marker deletion emits exactly the prefix restriction for the original body and
remaining probe positions. The hypotheses are those of the existing constructor. -/
theorem Witness.forgetHead_certificate {F : CSP Rel V} {p : V} {ports : List V}
    (w : Witness F (p :: ports)) (hn : ports.Nodup) :
    (w.forgetHead hn).certificate =
      restrictPrefix (2 * (F.occurrences.length + ports.length)) w.certificate :=
  congrArg (fun n => restrictPrefix (2 * n) w.certificate) (length_occurrences_probeBody F ports)

end Cslib.Complexity.CSP.OrderedBoundary
