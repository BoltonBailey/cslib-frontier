/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Substitution.CopyLabels
public import CslibFrontier.Logics.Propositional.CSP.Planar.Substitution.VariableBlocks
import Mathlib.Data.List.GetD

/-!
# Exact target-name fibers of the executed substitution words

Each source-variable word contains precisely the actual target occurrences at its even name.
Each auxiliary word contains precisely the actual occurrences at that copy's private odd name.
The proofs recover typed local occurrences using the public positional inverse lookup and
retain repeated source names. No target permutation, fiber or genus provider is an input.
-/

public section

namespace Cslib.Complexity.CSP.GadgetRotation

open Cslib.Logic.PL Cslib.Logic.PL.CSP OrderedBoundary Graph

variable {Src Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
  {srcArity : Src → ℕ} {srcSem : Src → List Bool → Bool}

/-- The source's supplied white cycle splices exactly all target occurrences with that
original even name. Local free ports are distinct; source scope names need not be. -/
theorem mem_variableBlock_iff_targetName
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (witnesses : ∀ r, GadgetWitness (gadgets r)) (B : ℕ) (F : CSP Src ℕ)
    (hF : WellFormed srcArity F) (c : RotationCertificate)
    (hc : RotationCertificate.verifyRotation (incidenceGraph F) c = true)
    (v : ℕ) (hv : v ∈ F.vars) (index : ℕ) :
    index ∈ variableBlock (fun r => (gadgets r).template)
      (fun r => freeBoundaryBlocks (gadgets r) (witnesses r)) F c v ↔
      index < (replaceGadgets B (fun r => (gadgets r).template) F).vars.length ∧
        (replaceGadgets B (fun r => (gadgets r).template) F).vars.getD index 0 = 2 * v := by
  rw [mem_variableBlock_iff_occurrence _ _ F c hc v hv]
  refine ⟨fun ⟨s, hs, hm⟩ => by
    simpa [← hs, List.getD_eq_getElem _ _ s.pos.isLt, CSP.Occurrence.var] using
      shifted_boundaryBlock_spec gadgets witnesses B F s.constraint.isLt
        (Sum.inl ⟨s.pos.val, hF _ (List.getElem_mem s.constraint.isLt) ▸ s.pos.isLt⟩) hm, ?_⟩
  rintro ⟨hb, hname⟩
  obtain ⟨i, hi, o, rfl⟩ := exists_gadgetCopy gadgets B F hb
  rw [List.getD_eq_getElem _ _ (copyIndex_lt_gadgetOccurrence gadgets B F hi o),
    getElem_vars_gadgetCopy] at hname
  rcases hlocal : o.var with a | j
  · have harg : a.val < F[i].scope.length := (hF _ (List.getElem_mem hi)).symm ▸ a.isLt
    exact ⟨⟨⟨i, hi⟩, ⟨a.val, harg⟩⟩,
      show F[i].scope[a.val] = v by grind [List.getD_eq_getElem _ 0 harg],
      (mem_shiftBlock_boundaryBlock_iff _ _ _ (Sum.inl a) _).mpr ⟨o, rfl, hlocal⟩⟩
  · grind

/-- A copy's auxiliary word is exactly one private odd-name fiber of the actual target.
The uniform auxiliary bound separates copies even when source rows and names repeat. -/
theorem mem_shifted_auxiliaryBlock_iff_targetName
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (witnesses : ∀ r, GadgetWitness (gadgets r)) (B : ℕ)
    (hB : ∀ r, (gadgets r).numAux ≤ B) (F : CSP Src ℕ)
    {i : ℕ} (hi : i < F.length) (a : Fin (gadgets F[i].rel).numAux) (index : ℕ) :
    index ∈ shiftBlock (occurrencePrefix (fun r => (gadgets r).template) F i)
      ((auxiliaryBoundaryBlocks (gadgets F[i].rel) (witnesses F[i].rel)).getD a.val []) ↔
      index < (replaceGadgets B (fun r => (gadgets r).template) F).vars.length ∧
        (replaceGadgets B (fun r => (gadgets r).template) F).vars.getD index 0 =
          2 * (B * i + a.val) + 1 := by
  refine ⟨fun hm => by simpa only [Sum.elim_inr] using
      shifted_boundaryBlock_spec gadgets witnesses B F hi (Sum.inr a) hm, ?_⟩
  rintro ⟨hb, hname⟩
  obtain ⟨k, hk, o, rfl⟩ := exists_gadgetCopy gadgets B F hb
  rw [List.getD_eq_getElem _ _ (copyIndex_lt_gadgetOccurrence gadgets B F hk o),
    getElem_vars_gadgetCopy] at hname
  rcases hlocal : o.var with b | b
  · grind
  · obtain ⟨rfl, he⟩ := (auxiliaryName_eq_iff (b.isLt.trans_le (hB _))
      (a.isLt.trans_le (hB _))).mp (by simpa [hlocal] using hname)
    exact (mem_shiftBlock_boundaryBlock_iff _ _ _ (Sum.inr a) _).mpr ⟨o, rfl, Fin.ext he ▸ hlocal⟩

end Cslib.Complexity.CSP.GadgetRotation
