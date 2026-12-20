/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGraph
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
public import CslibFrontier.Foundations.GroupTheory.Perm.SelectedOrbits
import CslibFrontier.Foundations.GroupTheory.Perm.ListCycles

/-!
# Rotations and actual components of disjoint listed graphs

The successor is the disjoint sum of the two original rotations in exact edge/end
coordinates. Its components are precisely the original components in their tagged blocks.
All declared points, loops and parallel indexed edges are retained.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

open Equiv RotationCertificate Perm.SelectedOrbits
open Cslib.ForMathlib.Equiv.Perm (sameCycle_sumCongr_iff)

/-- The disjoint sum of source rotations, retaining both original directed cycles. -/
@[expose] def disjointUnion {G H : Graph} (r : RotationSystem G) (s : RotationSystem H) :
    RotationSystem (G.disjointUnion H) where
  rotate := (disjointDartEquiv G H).permCongr (Equiv.sumCongr r.rotate s.rotate)
  sameCycle_iff a b := by
    let e := disjointDartEquiv G H
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    change (e.permCongr (Equiv.sumCongr r.rotate s.rotate)).SameCycle (e a) (e b) ↔ _
    rw [Perm.sameCycle_equiv_iff e (Equiv.sumCongr r.rotate s.rotate) _ (fun d => by
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply])]
    rw [sameCycle_sumCongr_iff]
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change r.rotate.SameCycle a b ↔ _
        rw [r.sameCycle_iff]
        simp only [e, vertex_disjointDartEquiv_inl]
        omega
      | inr b =>
        simp only [e, vertex_disjointDartEquiv_inl, vertex_disjointDartEquiv_inr, false_iff]
        omega
    | inr a =>
      cases b with
      | inl b =>
        simp only [e, vertex_disjointDartEquiv_inr, vertex_disjointDartEquiv_inl, false_iff]
        omega
      | inr b =>
        change s.rotate.SameCycle a b ↔ _
        rw [s.sameCycle_iff]
        simp only [e, vertex_disjointDartEquiv_inr]
        omega

/-- Exact forward successors in disjoint edge/end coordinates. -/
theorem rotate_disjointUnion {G H : Graph} (r : RotationSystem G) (s : RotationSystem H)
    (d : Dart G ⊕ Dart H) :
    (r.disjointUnion s).rotate (disjointDartEquiv G H d) =
      disjointDartEquiv G H (Sum.map r.rotate s.rotate d) := by
  simp only [disjointUnion, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.sumCongr_apply]

/-- The clockwise tail of a left dart is carried into the left block of the disjoint union. -/
theorem sourceTail_disjointUnion_inl {G H : Graph} (r : RotationSystem G) (s : RotationSystem H)
    (d : Dart G) :
    (r.disjointUnion s).sourceTail (disjointDartEquiv G H (.inl d)) =
      (r.sourceTail d).map (fun e => disjointDartEquiv G H (.inl e)) := by
  let e : Dart G ↪ Dart (G.disjointUnion H) :=
    Function.Embedding.inl.trans (disjointDartEquiv G H).toEmbedding
  exact r.sourceTail_eq_map_of_semiconj (r.disjointUnion s) e d
    (fun x _ => (rotate_disjointUnion r s (.inl x)).symm)

/-- The clockwise tail of a right dart is carried into the right block of the disjoint union. -/
theorem sourceTail_disjointUnion_inr {G H : Graph} (r : RotationSystem G) (s : RotationSystem H)
    (d : Dart H) :
    (r.disjointUnion s).sourceTail (disjointDartEquiv G H (.inr d)) =
      (s.sourceTail d).map (fun e => disjointDartEquiv G H (.inr e)) := by
  let e : Dart H ↪ Dart (G.disjointUnion H) :=
    Function.Embedding.inr.trans (disjointDartEquiv G H).toEmbedding
  exact s.sourceTail_eq_map_of_semiconj (r.disjointUnion s) e d
    (fun x _ => (rotate_disjointUnion r s (.inr x)).symm)

/-- The corresponding inverse-rotation face successor has the same source-block chirality. -/
theorem faceNext_disjointUnion {G H : Graph} (r : RotationSystem G) (s : RotationSystem H)
    (d : Dart G ⊕ Dart H) :
    (r.disjointUnion s).faceNext (disjointDartEquiv G H d) =
      disjointDartEquiv G H (Sum.map r.faceNext s.faceNext d) := by
  apply (r.disjointUnion s).rotate.injective
  change (r.disjointUnion s).rotate
    ((r.disjointUnion s).rotate.symm (disjointDartEquiv G H d).reverse) = _
  rw [Equiv.apply_symm_apply, rotate_disjointUnion]
  rcases d with d | d
  · change _ = disjointDartEquiv G H (Sum.inl (r.rotate (r.rotate.symm d.reverse)))
    rw [Equiv.apply_symm_apply]; rfl
  · change _ = disjointDartEquiv G H (Sum.inr (s.rotate (s.rotate.symm d.reverse)))
    rw [Equiv.apply_symm_apply]; rfl

/-- Two actual disjoint-union darts are connected exactly when they come from the same
block and were connected in that source graph. Point components are not represented as darts. -/
theorem sameComponent_disjointUnion_iff {G H : Graph}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices) (a b : Dart G ⊕ Dart H) :
    SameComponent (G.disjointUnion H) (disjointDartEquiv G H a).vertex
      (disjointDartEquiv G H b).vertex ↔
      match a, b with
      | Sum.inl a, Sum.inl b => SameComponent G a.vertex b.vertex
      | Sum.inr a, Sum.inr b => SameComponent H a.vertex b.vertex
      | _, _ => False := by
  let e := disjointDartEquiv G H
  have hT := endpoints_declared_disjointUnion G H hG hH
  let key := Sum.map
    (fun d : Dart G => G.induced.connectedComponentMk ⟨d.vertex, vertex_mem hG d⟩)
    (fun d : Dart H => H.induced.connectedComponentMk ⟨d.vertex, vertex_mem hH d⟩)
  have hv (d f : Dart G ⊕ Dart H) (he : (e d).vertex = (e f).vertex) : key d = key f := by
    rcases d with d | d <;> rcases f with f | f <;>
      simp only [e, vertex_disjointDartEquiv_inl, vertex_disjointDartEquiv_inr] at he
    · exact congrArg Sum.inl (congrArg _ (Subtype.ext (by omega : d.vertex = f.vertex)))
    · omega
    · omega
    · exact congrArg Sum.inr (congrArg _ (Subtype.ext (by omega : d.vertex = f.vertex)))
  refine ⟨fun hc => ?_, ?_⟩
  · have hh := Dart.eq_of_sameComponent (fun d => key (e.symm d))
      (fun d f he => hv _ _ (by simpa only [e.apply_symm_apply] using he))
      (fun d => by
        obtain ⟨d | d, rfl⟩ := e.surjective d <;>
          rw [← reverse_disjointDartEquiv, e.symm_apply_apply, e.symm_apply_apply]
        · exact congrArg Sum.inl
            (SimpleGraph.ConnectedComponent.sound (sameComponent_reverse hG d).2.2)
        · exact congrArg Sum.inr
            (SimpleGraph.ConnectedComponent.sound (sameComponent_reverse hH d).2.2)) hc
    change key (e.symm (e a)) = key (e.symm (e b)) at hh
    simp only [e.symm_apply_apply] at hh
    rcases a with a | a <;> rcases b with b | b
    · exact ⟨vertex_mem hG a, vertex_mem hG b,
        SimpleGraph.ConnectedComponent.exact (Sum.inl.inj hh)⟩
    · cases hh
    · cases hh
    · exact ⟨vertex_mem hH a, vertex_mem hH b,
        SimpleGraph.ConnectedComponent.exact (Sum.inr.inj hh)⟩
  · rcases a with a | a <;> rcases b with b | b
    · exact sameComponent_map_darts (e ∘ Sum.inl)
        (fun _ _ he => by simp only [Function.comp_apply, e, vertex_disjointDartEquiv_inl, he])
        (fun _ => rfl) hT
    · exact False.elim
    · exact False.elim
    · exact sameComponent_map_darts (e ∘ Sum.inr)
        (fun _ _ he => by simp only [Function.comp_apply, e, vertex_disjointDartEquiv_inr, he])
        (fun _ => rfl) hT

end Cslib.Complexity.Graph.RotationSystem
