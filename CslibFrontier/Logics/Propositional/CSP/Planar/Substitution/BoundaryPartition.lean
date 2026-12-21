/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.ProbeOccurrences
public import CslibFrontier.Logics.Propositional.CSP.Planar.Substitution.BoundaryBlocks
import CslibFrontier.Foundations.GroupTheory.Perm.Fin

/-!
# The positional contents of a free boundary block

At a distinct boundary marker, the tail of its rooted variable cycle contains exactly the
actual body occurrences at that variable. No other probe occurrence survives in this tail.
This statement uses indexed occurrences rather than a set of relation tuples or variable
names. Repeated body variables and duplicate constraints retain separate positions.
-/

public section

namespace Cslib.Complexity.CSP.GadgetRotation

open Cslib.Logic.PL Cslib.Logic.PL.CSP OrderedBoundary Graph

variable {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
  {n : ℕ} {R : Set (Fin n → Bool)}

/-- The actual unique probe occurrence for a canonical gadget free port. -/
@[expose] noncomputable def gadgetProbeOccurrence (g : PPGadget arity sem R) (i : Fin n) :
    (probeBody g.body (List.ofFn Sum.inl)).Occurrence :=
  probeOccurrence g.body (List.ofFn Sum.inl) ⟨i.val, by simp⟩

/-- Positive argument succession on the actual gadget probe reverses the original free-port
cycle, with the exact canonical marker coordinates retained. -/
theorem argumentSuccessor_gadgetProbeOccurrence_reverse
    (g : PPGadget arity sem R) (i : Fin n) :
    argumentSuccessor (gadgetProbeOccurrence g (finRotate n i)) = gadgetProbeOccurrence g i :=
  (congrArg (argumentSuccessor ∘ probeOccurrence g.body (List.ofFn Sum.inl))
    (Fin.ext (by simp only [val_finRotate, List.length_ofFn]))).trans
    (argumentSuccessor_probeOccurrence_reverse g.body (List.ofFn Sum.inl) ⟨i.val, by simp⟩)

/-- The canonical marker occupies exactly the numeric slot used by free-block preprocessing. -/
theorem incidenceEdgeIndex_gadgetProbeOccurrence (g : PPGadget arity sem R) (i : Fin n) :
    incidenceEdgeIndex (gadgetProbeOccurrence g i) = g.body.vars.length + (n - 1 - i.val) := by
  simp [gadgetProbeOccurrence, incidenceEdgeIndex_probeOccurrence, ← CSP.map_occurrences]

/-- Canonical marker coordinates retain the named free port, even if it never occurs in
the actual gadget body. -/
theorem var_gadgetProbeOccurrence (g : PPGadget arity sem R) (i : Fin n) :
    (gadgetProbeOccurrence g i).var = Sum.inl i := by
  simp [gadgetProbeOccurrence, var_probeOccurrence]

/-- The raw fixed free-block scan is rooted at the actual reversed-scope probe occurrence. -/
theorem getD_freeBoundaryBlocks (g : PPGadget arity sem R) (w : GadgetWitness g) (i : Fin n) :
    (freeBoundaryBlocks g w).getD i.val [] =
      ((RotationCertificate.cycleWord w.certificate
        (incidenceDart (gadgetProbeOccurrence g i) false).index).tail).map (· / 2) := by
  simp [freeBoundaryBlocks, i.isLt, Graph.Dart.index, incidenceDart,
    incidenceEdgeIndex_gadgetProbeOccurrence]

/-- Free blocks contain exactly the indexed body-prefix occurrences with the selected
free label. Distinctness of canonical ports is proved internally from their `Fin` indices. -/
theorem mem_freeBoundaryBlock_iff (g : PPGadget arity sem R) (w : GadgetWitness g)
    (i : Fin n) (index : ℕ) :
    index ∈ (freeBoundaryBlocks g w).getD i.val [] ↔
      ∃ o : g.body.Occurrence, incidenceEdgeIndex o = index ∧ o.var = Sum.inl i := by
  simpa only [exists_probe_prefix_occurrence_iff, getD_freeBoundaryBlocks,
    var_gadgetProbeOccurrence] using mem_probe_cycleBlock_iff g.body _
    (List.nodup_ofFn.mpr Sum.inl_injective) w.certificate
    ((verifyRotationCertificate_eq_true_iff _ _).mp w.probe_accepted).1
    (gadgetProbeOccurrence g i)
    (by simp [gadgetProbeOccurrence, incidenceEdgeIndex_probeOccurrence]) index

/-- Each free block is a duplicate-free occurrence word, even at unused free ports. -/
theorem nodup_freeBoundaryBlock (g : PPGadget arity sem R) (w : GadgetWitness g) (i : Fin n) :
    ((freeBoundaryBlocks g w).getD i.val []).Nodup := by
  simpa only [getD_freeBoundaryBlocks, List.map_tail] using (nodup_variable_cycleBlock
    ((verifyRotationCertificate_eq_true_iff _ _).mp w.probe_accepted).1
    (gadgetProbeOccurrence g i)).tail

/-- At an occurring auxiliary port, the executed block is the literal accepted body cycle
at its first occurrence. This identifies its cyclic anchoring as well as its members. -/
theorem auxiliaryBoundaryBlock_eq_cycleBlock (g : PPGadget arity sem R)
    (w : GadgetWitness g) (j : Fin g.numAux) (hv : Sum.inr j ∈ g.body.vars) :
    ∃ o : g.body.Occurrence, o.var = Sum.inr j ∧
      (auxiliaryBoundaryBlocks g w).getD j.val [] =
        (RotationCertificate.cycleWord (bodyCertificate g.body w.certificate)
          (incidenceDart o false).index).map (· / 2) := by
  obtain ⟨o, ho, hvar⟩ := exists_occurrence_at_first_index (F := g.body) (Sum.inr j) hv
  exact ⟨o, hvar, by simp [auxiliaryBoundaryBlocks, j.isLt, hv, Graph.Dart.index,
    incidenceDart, ho, List.idxOf, Bool.beq_eq_decide_eq]⟩

/-- Auxiliary blocks contain exactly the indexed occurrences of their original existential
label. Unused auxiliary ports have empty blocks rather than invented darts. -/
theorem mem_auxiliaryBoundaryBlock_iff (g : PPGadget arity sem R) (w : GadgetWitness g)
    (j : Fin g.numAux) (index : ℕ) :
    index ∈ (auxiliaryBoundaryBlocks g w).getD j.val [] ↔
      ∃ o : g.body.Occurrence, incidenceEdgeIndex o = index ∧ o.var = Sum.inr j := by
  by_cases hv : Sum.inr j ∈ g.body.vars
  · obtain ⟨o, hvar, he⟩ := auxiliaryBoundaryBlock_eq_cycleBlock g w j hv
    rw [he, mem_variable_cycleBlock_iff ((verifyRotationCertificate_eq_true_iff _ _).mp
      w.body_accepted).1, hvar]
  · simpa [auxiliaryBoundaryBlocks, j.isLt, hv] using
      fun (o : g.body.Occurrence) (_ : incidenceEdgeIndex o = index) (ho : o.var = Sum.inr j) =>
        hv (ho ▸ o.var_mem)

/-- Every auxiliary cycle is a duplicate-free occurrence word. -/
theorem nodup_auxiliaryBoundaryBlock (g : PPGadget arity sem R) (w : GadgetWitness g)
    (j : Fin g.numAux) : ((auxiliaryBoundaryBlocks g w).getD j.val []).Nodup := by
  by_cases hv : Sum.inr j ∈ g.body.vars
  · obtain ⟨o, _, he⟩ := auxiliaryBoundaryBlock_eq_cycleBlock g w j hv
    exact he ▸ nodup_variable_cycleBlock
      ((verifyRotationCertificate_eq_true_iff _ _).mp w.body_accepted).1 o
  · simp [auxiliaryBoundaryBlocks, j.isLt, hv]

/-- Select the actual occurrence word for any declared canonical gadget variable.
Both free and existential ports retain their empty words when unused. -/
@[expose] def boundaryBlock (g : PPGadget arity sem R) (w : GadgetWitness g) :
    Fin n ⊕ Fin g.numAux → List ℕ :=
  Sum.elim (fun i => (freeBoundaryBlocks g w).getD i.val [])
    (fun j => (auxiliaryBoundaryBlocks g w).getD j.val [])

/-- Every local block is exactly the fiber of its named canonical variable. -/
theorem mem_boundaryBlock_iff (g : PPGadget arity sem R) (w : GadgetWitness g)
    (v : Fin n ⊕ Fin g.numAux) (index : ℕ) :
    index ∈ boundaryBlock g w v ↔
      ∃ o : g.body.Occurrence, incidenceEdgeIndex o = index ∧ o.var = v :=
  v.casesOn (mem_freeBoundaryBlock_iff g w · index) (mem_auxiliaryBoundaryBlock_iff g w · index)

/-- Shifting a local variable word retains the exact copy offset and original occurrence. -/
theorem mem_shiftBlock_boundaryBlock_iff (g : PPGadget arity sem R) (w : GadgetWitness g)
    (offset : ℕ) (v : Fin n ⊕ Fin g.numAux) (index : ℕ) :
    index ∈ shiftBlock offset (boundaryBlock g w v) ↔
      ∃ o : g.body.Occurrence, offset + incidenceEdgeIndex o = index ∧ o.var = v := by
  simp [shiftBlock, mem_boundaryBlock_iff, and_comm]

/-- Every selected word has no repeated occurrence positions. -/
theorem nodup_boundaryBlock (g : PPGadget arity sem R) (w : GadgetWitness g)
    (v : Fin n ⊕ Fin g.numAux) : (boundaryBlock g w v).Nodup :=
  v.casesOn (nodup_freeBoundaryBlock g w) (nodup_auxiliaryBoundaryBlock g w)

/-- Different canonical variables own disjoint occurrence words. Repeated source names
have no role here: canonical free ports remain distinct local variables. -/
theorem disjoint_boundaryBlock (g : PPGadget arity sem R) (w : GadgetWitness g)
    {v u : Fin n ⊕ Fin g.numAux} (hvu : v ≠ u) :
    (boundaryBlock g w v).Disjoint (boundaryBlock g w u) := by
  simp only [List.Disjoint, mem_boundaryBlock_iff]
  rintro _ ⟨o, rfl, rfl⟩ ⟨p, hp, rfl⟩
  exact hvu (congrArg (·.var) (incidenceEdgeIndex_injective hp.symm))

private theorem boundaryBlocks_eq_map (g : PPGadget arity sem R) (w : GadgetWitness g) :
    freeBoundaryBlocks g w ++ auxiliaryBoundaryBlocks g w =
      ((List.finRange n).map Sum.inl ++ (List.finRange g.numAux).map Sum.inr).map
        (boundaryBlock g w) := by
  rw [List.map_append, List.map_map, List.map_map]
  congr 1 <;>
    exact List.ext_getElem (by simp [length_freeBoundaryBlocks, length_auxiliaryBoundaryBlocks])
      fun i hi _ => by simp [boundaryBlock, hi]

/-- The complete free-plus-auxiliary table partitions local occurrence positions without
any duplication, including zero arities and unused ports. -/
theorem nodup_flatten_boundaryBlocks (g : PPGadget arity sem R) (w : GadgetWitness g) :
    (freeBoundaryBlocks g w ++ auxiliaryBoundaryBlocks g w).flatten.Nodup := by
  rw [boundaryBlocks_eq_map, ← List.flatMap, List.nodup_flatMap]
  exact ⟨fun v _ => nodup_boundaryBlock g w v, List.Pairwise.imp (disjoint_boundaryBlock g w ·)
    (show List.Nodup _ by
      simp [List.nodup_append, List.nodup_map_iff, Sum.inl_injective, Sum.inr_injective,
        List.nodup_finRange])⟩

/-- The local partition covers exactly the actual body's bounded occurrence indices.
No interval of variable names, unused port labels, or binary magnitudes is enumerated. -/
theorem mem_flatten_boundaryBlocks_iff (g : PPGadget arity sem R) (w : GadgetWitness g)
    (index : ℕ) :
    index ∈ (freeBoundaryBlocks g w ++ auxiliaryBoundaryBlocks g w).flatten ↔
      index < g.body.occurrences.length := by
  rw [boundaryBlocks_eq_map, ← List.flatMap]
  simp only [List.mem_flatMap, mem_boundaryBlock_iff]
  refine ⟨fun ⟨_, _, o, h, _⟩ => by simpa [← h, incidenceGraph_edges] using incidenceEdgeIndex_lt o,
    fun hi => ?_⟩
  obtain ⟨o, ho⟩ := exists_incidenceEdgeIndex (F := g.body) index (by simpa [incidenceGraph_edges])
  exact ⟨o.var, by cases o.var <;> simp, o, ho, rfl⟩

/-- The local words enumerate each actual body occurrence exactly once, in their stored
cyclic orders. Only the order between fibers differs from the flat occurrence enumeration. -/
theorem flatten_boundaryBlocks_perm_range (g : PPGadget arity sem R) (w : GadgetWitness g) :
    (freeBoundaryBlocks g w ++ auxiliaryBoundaryBlocks g w).flatten.Perm
      (List.range g.body.occurrences.length) :=
  (List.perm_ext_iff_of_nodup (nodup_flatten_boundaryBlocks g w) List.nodup_range).mpr fun _ => by
    rw [mem_flatten_boundaryBlocks_iff, List.mem_range]

end Cslib.Complexity.CSP.GadgetRotation
