/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Primal.Nullary
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Equality
import CslibFrontier.Foundations.GroupTheory.Perm.ListCycles

/-!
# Recovering incidence rotations from scope faces

On the occurrence-indexed polygon graph, prescribing the forward dart successor of every
scope face forces the two darts of each occurrence to be consecutive at their variable.
Contracting these pairs recovers a rotation of the original incidence graph. This original
inverse construction works without a genus assumption, including repeated arguments,
unary loops, and nullary scopes. Together with polygonal realization, it characterizes
existence of the prescribed drawing on the exact occurrence-indexed graph. A general facial
representation with auxiliary or shared edges requires a separate normalization.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL
open Cslib.ForMathlib.Equiv.Perm (sameCycle_sumCongr_iff)

private theorem exists_doubled {α : Type*} [Finite α] (p : Equiv.Perm (α × Bool))
    (h : ∀ x, p (x, false) = (x, true)) : ∃ a : Equiv.Perm α, p = a.doubled := by
  let f (x : α) := (p (x, true)).1
  have htrue (x : α) : p (x, true) = (f x, false) := by
    rcases he : p (x, true) with ⟨y, b⟩
    cases b with
    | false => simp only [f, he]
    | true =>
      have hxy := p.injective (he.trans (h y).symm)
      exact Bool.noConfusion (congrArg Prod.snd hxy)
  have hinj : Function.Injective f := by
    intro x y hxy
    exact congrArg Prod.fst (p.injective ((htrue x).trans
      ((congrArg (·, false) hxy).trans (htrue y).symm)))
  refine ⟨Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩, Equiv.ext ?_⟩
  rintro ⟨x, b⟩
  cases b
  · exact h x
  · exact htrue x

variable {Rel V : Type} [DecidableEq V] {F : CSP Rel V}

/-- A polygon rotation comes from an ordered incidence rotation exactly when its forward
scope darts have the prescribed face successors. Backward darts carry the unconstrained
faces. The condition is vacuous for a nullary scope. -/
theorem exists_ordered_rotation_polygon_iff (s : Graph.RotationSystem (polygonGraph F)) :
    (∃ r : Graph.RotationSystem (incidenceGraph F),
      RespectsArgumentOrder r ∧ polygonRotation r = s) ↔
    ∀ o : F.Occurrence, s.faceNext (polygonDart o false) =
      polygonDart (argumentPermutation F o) false := by
  constructor
  · rintro ⟨r, _, rfl⟩ o
    exact faceNext_polygonDart_false r o
  · intro hface
    let e := polygonBlockEquiv F
    let p := (e.trans s.rotate).trans e.symm
    have hblockFalse (o : F.Occurrence) : s.rotate (e (o, false)) = e (o, true) := by
      have h := hface ((argumentPermutation F).symm o)
      change s.rotate.symm (polygonDart ((argumentPermutation F).symm o) true) =
        polygonDart (argumentPermutation F ((argumentPermutation F).symm o)) false at h
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_eq] at h
      exact h.symm
    obtain ⟨a, ha⟩ := exists_doubled p fun o => by
      change e.symm (s.rotate (e (o, false))) = (o, true)
      rw [hblockFalse, Equiv.symm_apply_apply]
    have hblock (x : F.Occurrence × Bool) : e (a.doubled x) = s.rotate (e x) := by
      rw [← ha]
      exact e.apply_symm_apply _
    have hcycle (o z : F.Occurrence) : a.SameCycle o z ↔ o.var = z.var := by
      rw [← Equiv.Perm.sameCycle_doubled a (o, false) (z, false),
        ← Equiv.Perm.sameCycle_equiv_iff e _ s.rotate hblock, s.sameCycle_iff,
        vertex_polygonBlockEquiv, vertex_polygonBlockEquiv]
      exact List.idxOf_inj (CSP.mem_distinctVars.mpr o.var_mem)
    let j := (((Equiv.boolProdEquivSum F.Occurrence).symm.trans (Equiv.prodComm _ _)).trans
      (incidenceDartEquiv F))
    have hj₀ (o : F.Occurrence) : j (.inl o) = incidenceDart o false := rfl
    have hj₁ (o : F.Occurrence) : j (.inr o) = incidenceDart o true := rfl
    let g := Equiv.sumCongr a (argumentPermutation F)
    let rwPerm := (j.symm.trans g).trans j
    have hperm (x) : j (g x) = rwPerm (j x) := by simp [rwPerm]
    have hdense (o : F.Occurrence) : F.distinctVars.idxOf o.var < F.numVars := by
      rw [← CSP.length_distinctVars]
      exact List.idxOf_lt_length_of_mem (CSP.mem_distinctVars.mpr o.var_mem)
    let r : Graph.RotationSystem (incidenceGraph F) := ⟨rwPerm, by
      intro d d'
      obtain ⟨x, rfl⟩ := j.surjective d
      obtain ⟨y, rfl⟩ := j.surjective d'
      rw [Equiv.Perm.sameCycle_equiv_iff j _ _ hperm, sameCycle_sumCongr_iff]
      cases x with
      | inl o =>
        cases y with
        | inl z =>
          simpa only [hj₀, vertex_incidenceDart, Bool.false_eq_true, ↓reduceIte,
            List.idxOf_inj (CSP.mem_distinctVars.mpr o.var_mem)] using hcycle o z
        | inr z =>
          simp only [hj₀, hj₁, vertex_incidenceDart, Bool.false_eq_true, ↓reduceIte, false_iff]
          have ho := hdense o
          omega
      | inr o =>
        cases y with
        | inl z =>
          simp only [hj₀, hj₁, vertex_incidenceDart, Bool.false_eq_true, ↓reduceIte, false_iff]
          have hz := hdense z
          omega
        | inr z =>
          simpa only [hj₁, vertex_incidenceDart, ↓reduceIte, Nat.add_right_inj, Fin.val_inj]
            using sameCycle_argumentPermutation o z⟩
    have hvar : variablePermutation r = a := by
      apply Equiv.ext
      intro o
      apply incidenceDart_injective false
      change incidenceDart (variablePermutation r o) false = incidenceDart (a o) false
      rw [← rotate_incidenceDart_false, ← hj₀ o, ← hj₀ (a o)]
      exact (hperm (.inl o)).symm
    refine ⟨r, ?_, Graph.RotationSystem.ext_rotate (Equiv.ext ?_)⟩
    · intro o
      change r.rotate (incidenceDart o true) = incidenceDart (argumentPermutation F o) true
      rw [← hj₁ o, ← hj₁ (argumentPermutation F o)]
      exact (hperm (.inr o)).symm
    · intro d
      obtain ⟨x, rfl⟩ := e.surjective d
      rw [show e = polygonBlockEquiv F from rfl, rotate_polygonBlock, hvar]
      exact hblock x

/-- An ordered genus-zero incidence rotation exists exactly when the occurrence-indexed
polygon graph has a polygonal embedding with the designated scope-face successors.
The successors are read from the drawing, including at repeated occurrences and loops.
Nullary constraints have no designated face. -/
theorem exists_polygonal_scope_faces_iff (F : CSP Rel V) :
    (∃ (D : Graph.PolygonalDrawing (polygonGraph F)) (hD : D.IsEmbedding),
      ∀ o : F.Occurrence, hD.rotation.faceNext (polygonDart o false) =
        polygonDart (argumentPermutation F o) false) ↔
    ∃ r : Graph.RotationSystem (incidenceGraph F),
      r.NumericalGenusZero ∧ RespectsArgumentOrder r := by
  constructor
  · rintro ⟨D, hD, hFaces⟩
    obtain ⟨r, ho, hr⟩ := (exists_ordered_rotation_polygon_iff _).mpr hFaces
    have hz := hD.numericalGenusZero polygon_endpoints_declared hD.realizes_rotation
    exact ⟨r, (numericalGenusZero_polygon_iff r ho).mp (hr.symm ▸ hz), ho⟩
  · rintro ⟨r, hz, ho⟩
    obtain ⟨D, hD, hs⟩ := (polygonRotation r).exists_polygonalDrawing polygon_endpoints_declared
      ((numericalGenusZero_polygon_iff r ho).mpr hz)
    have hr : polygonRotation r = hD.rotation :=
      Graph.RotationSystem.ext_rotate (Equiv.ext (hs.rotate_eq hD.realizes_rotation))
    exact ⟨D, hD, (exists_ordered_rotation_polygon_iff _).mp ⟨r, ho, hr⟩⟩

end Cslib.Complexity.CSP
