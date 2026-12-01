/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Certificate
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.ArgumentPermutation
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.VertexFibers
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder

/-!
# Ordered incidence certificates and continuous disk contacts

A finite ordered incidence certificate exists exactly when the incidence multigraph has a
continuous embedding whose disk contacts follow the listed scope order. The condition uses each
argument occurrence, so repeated variables retain separate ports. Nullary scopes give no ports.
The geometric condition here is local clockwise order at constraint vertices. The comparison
with the original variable-face boundary model is tracked in #3091.

## Main definitions

* `Cslib.Complexity.CSP.RespectsArgumentOrderAtCuts`.

## Main results

* `Cslib.Complexity.CSP.exists_bounded_rotationCertificate_iff_exists_ordered_diskCuts`.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL Graph Graph.RotationSystem

variable {Rel V : Type} [DecidableEq V] {F : CSP Rel V}

/-- No other port is strictly clockwise between an argument and the next listed argument
of its scope. The second endpoint of each incidence edge is its constraint port. -/
@[expose] def RespectsArgumentOrderAtCuts {D : ContinuousDrawing (incidenceGraph F)}
    (cuts : D.DiskCuts) : Prop :=
  ∀ o p : F.Occurrence, o.1 = p.1 → p ≠ o → p ≠ argumentSuccessor o →
    ¬sbtw (cuts.direction (incidenceDart (argumentSuccessor o) true))
      (cuts.direction (incidenceDart p true)) (cuts.direction (incidenceDart o true))

omit [DecidableEq V] in
private theorem same_scope_of_fixed_successor (o : F.Occurrence) (ho : argumentSuccessor o = o)
    {p : F.Occurrence} (hp : o.1 = p.1) : p = o :=
  (((sameCycle_argumentPermutation o p).mpr hp).eq_of_left ho).symm

private theorem respectsArgumentOrder_iff_atCuts {D : ContinuousDrawing (incidenceGraph F)}
    {cuts : D.DiskCuts} {r : RotationSystem (incidenceGraph F)} (hr : cuts.ClockwiseOrder r) :
    RespectsArgumentOrder r ↔ RespectsArgumentOrderAtCuts cuts := by
  constructor
  · intro h o p hop hpo hpn
    let a := incidenceDart o true
    let b := incidenceDart p true
    let c := incidenceDart (argumentSuccessor o) true
    by_cases hs : argumentSuccessor o = o
    · exact (hpo (same_scope_of_fixed_successor o hs hop)).elim
    have hab : a.vertex = b.vertex := by simp [a, b, hop]
    have hac : a.vertex = c.vertex := by simp [a, c]
    have hne := incidenceDart_injective (F := F) true
    intro hbetween
    have hm := (hr a b c hab (hab.symm.trans hac) (hne.ne hpo.symm)
      (hne.ne hpn) (hne.ne (Ne.symm hs))).mp hbetween
    exact (rotate_eq_iff_no_intermediate r a c hac (hne.ne (Ne.symm hs))).mp (h o)
      b hab.symm (hne.ne hpo) (hne.ne hpn) hm
  · intro h o
    let a := incidenceDart o true
    let c := incidenceDart (argumentSuccessor o) true
    have hne := incidenceDart_injective (F := F) true
    by_cases hs : argumentSuccessor o = o
    · obtain ⟨p, hop, hp⟩ := exists_constraint_incidenceDart o (r.rotate a) (r.vertex_rotate a)
      exact hp.symm.trans (congrArg (incidenceDart · true)
        ((same_scope_of_fixed_successor o hs hop).trans hs.symm))
    have hac : a.vertex = c.vertex := by simp [a, c]
    apply (rotate_eq_iff_no_intermediate r a c hac (hne.ne (Ne.symm hs))).mpr
    intro b hb hba hbc
    obtain ⟨p, hop, rfl⟩ := exists_constraint_incidenceDart o b hb
    have hpo : p ≠ o := fun he => hba (congrArg (incidenceDart · true) he)
    have hpn : p ≠ argumentSuccessor o := fun he => hbc (congrArg (incidenceDart · true) he)
    intro hm
    exact h o p hop hpo hpn
      ((hr a _ c hb.symm (hb.trans hac) hba.symm hbc (hne.ne (Ne.symm hs))).mpr hm)

/-- The bounded native certificate exists exactly for continuous embeddings with the prescribed
clockwise order of incidence contacts at each constraint. -/
theorem exists_bounded_rotationCertificate_iff_exists_ordered_diskCuts (F : CSP Rel V) :
    (∃ c : Graph.RotationCertificate,
      (Graph.encRotationCertificate c).length ≤
        10 * ((encGraph (incidenceGraph F)).length + 1) ^ 2 ∧
        verifyRotationCertificate F c = true) ↔
      ∃ (D : ContinuousDrawing (incidenceGraph F)) (_ : D.IsEmbedding) (cuts : D.DiskCuts),
        RespectsArgumentOrderAtCuts cuts := by
  rw [← exists_bounded_rotationCertificate_iff]
  constructor
  · rintro ⟨r, hg, ho⟩
    obtain ⟨D, hD, cuts, hclock⟩ :=
      (r.numericalGenusZero_iff_exists_continuous_diskCuts (incidenceVertices_declared F)).mp hg
    exact ⟨D, hD, cuts, (respectsArgumentOrder_iff_atCuts hclock).mp ho⟩
  · rintro ⟨D, hD, cuts, ho⟩
    obtain ⟨r, hg, hclock⟩ := cuts.exists_rotation hD (incidenceVertices_declared F)
    exact ⟨r, hg, (respectsArgumentOrder_iff_atCuts hclock).mpr ho⟩

end Cslib.Complexity.CSP
