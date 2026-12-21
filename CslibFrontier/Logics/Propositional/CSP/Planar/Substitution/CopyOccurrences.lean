/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Substitution.CopyLabels
import CslibFrontier.Computability.Complexity.Problems.CSP.IncidencePrefix
public import CslibFrontier.Foundations.Data.List.FlatMapPositions -- shake: keep
import CslibFrontier.Foundations.GroupTheory.Perm.Fin

/-!
# Actual copied occurrences in the exact replacement body

The positional map follows the existing template renaming, instantiation and flat-map in
`replaceGadgets`. Its edge index is the already proved copy offset. Its constraint and argument
coordinates retain the local body row and scope positions, including duplicate records.
-/

public section

namespace Cslib.Complexity.CSP.GadgetRotation

open Cslib.Logic.PL Cslib.Logic.PL.CSP

variable {Src Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
  {srcArity : Src → ℕ} {srcSem : Src → List Bool → Bool}

private theorem map_scope_length_replaceGadgets
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) :
    (replaceGadgets B (fun r => (gadgets r).template) F).map (fun c => c.scope.length) =
      F.flatMap fun row => (gadgets row.rel).body.map (fun c => c.scope.length) := by
  simp only [replaceGadgets, List.map_flatMap, instantiate, PPGadget.template, CSP.relabel,
    List.map_map, Function.comp_def, Constraint.relabel, List.length_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 F, List.flatMap_map]

private theorem take_template_length
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (F : CSP Src ℕ) (k : ℕ) :
    ((F.take k).flatMap fun row => (gadgets row.rel).template).length =
      ((F.take k).flatMap fun row => (gadgets row.rel).body.map (·.scope.length)).length := by
  simp only [List.length_flatMap, PPGadget.template, CSP.relabel, List.length_map]

private theorem scope_len_replace
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) (i : Fin F.length)
    (o : (gadgets F[i.val].rel).body.Occurrence)
    (hc : ((F.take i.val).flatMap fun row => (gadgets row.rel).template).length + o.constraint.val <
      (replaceGadgets B (fun r => (gadgets r).template) F).length) :
    ((replaceGadgets B (fun r => (gadgets r).template) F)[
      ((F.take i.val).flatMap fun row => (gadgets row.rel).template).length +
        o.constraint.val]'hc).scope.length =
      (gadgets F[i.val].rel).body[o.constraint.val].scope.length := by
  have hlen : ((F.take i.val).flatMap fun row => (gadgets row.rel).template).length +
      o.constraint.val <
      ((replaceGadgets B (fun r => (gadgets r).template) F).map (·.scope.length)).length := by
    simpa only [List.length_map] using hc
  rw [← List.getElem_map (f := fun c : Constraint Rel ℕ => c.scope.length) (h := hlen)]
  refine Option.some.inj ?_
  rw [← List.getElem?_eq_getElem, map_scope_length_replaceGadgets, take_template_length,
    List.getElem?_eq_getElem (List.flatMap_prefix_add_lt F _ i.isLt (by simp)),
    List.getElem_flatMap_prefix_add F _ i.isLt (by simp), List.getElem_map]

/-- Copy an actual local occurrence through the exact original replacement operation. -/
def replacementOccurrence
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) (i : Fin F.length)
    (o : (gadgets F[i.val].rel).body.Occurrence) :
    (replaceGadgets B (fun r => (gadgets r).template) F).Occurrence :=
  ⟨⟨((F.take i.val).flatMap fun row => (gadgets row.rel).template).length + o.constraint.val, by
      rw [← List.length_map (f := fun c : Constraint Rel ℕ => c.scope.length)
          (as := replaceGadgets B (fun r => (gadgets r).template) F),
        map_scope_length_replaceGadgets, take_template_length]
      exact List.flatMap_prefix_add_lt F _ i.isLt (by simp)⟩,
    ⟨o.pos.val, by
      rw [scope_len_replace]
      exact o.pos.isLt⟩⟩

/-- Copied constraints retain their actual local row position after the preceding bodies.
This offset counts rows, independently of their arities or repeated relation records. -/
theorem replacementOccurrence_constraint
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) (i : Fin F.length)
    (o : (gadgets F[i.val].rel).body.Occurrence) :
    (replacementOccurrence gadgets B F i o).constraint.val =
      ((F.take i.val).flatMap fun row => (gadgets row.rel).template).length + o.constraint.val := by
  rfl

/-- Copied argument positions keep exactly their local scope indices. -/
theorem replacementOccurrence_argument
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) (i : Fin F.length)
    (o : (gadgets F[i.val].rel).body.Occurrence) :
    (replacementOccurrence gadgets B F i o).pos.val = o.pos.val := by
  rfl

/-- The copied occurrence's edge index is the literal prefix offset used by the executed
table. This identifies positions, without rank preservation assumptions about dense names. -/
theorem incidenceEdgeIndex_replacementOccurrence
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) (i : Fin F.length)
    (o : (gadgets F[i.val].rel).body.Occurrence) :
    incidenceEdgeIndex (replacementOccurrence gadgets B F i o) =
      occurrencePrefix (fun r => (gadgets r).template) F i.val + incidenceEdgeIndex o := by
  rw [incidenceEdgeIndex_eq_prefix, incidenceEdgeIndex_eq_prefix, replacementOccurrence_argument,
    replacementOccurrence_constraint, CSP.vars, List.length_flatMap, List.map_take,
    map_scope_length_replaceGadgets, take_template_length,
    List.take_flatMap_prefix_add F _ i.isLt (by simp)]
  simp only [List.sum_append, List.flatMap, List.sum_flatten, List.length_flatten, List.map_map,
    Function.comp_def, occurrencePrefix, CSP.vars, List.map_take, PPGadget.template, CSP.relabel,
    Constraint.relabel, List.length_map, Nat.add_assoc]

/-- The actual copied occurrence map preserves the original positive scope successor.
Neither local nor source scope names need to be distinct. -/
theorem argumentSuccessor_replacementOccurrence
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) (i : Fin F.length)
    (o : (gadgets F[i.val].rel).body.Occurrence) :
    argumentSuccessor (replacementOccurrence gadgets B F i o) =
      replacementOccurrence gadgets B F i (argumentSuccessor o) := by
  refine CSP.Occurrence.eq_of_positions rfl ?_
  simp only [argumentSuccessor, val_finRotate, replacementOccurrence, scope_len_replace]

/-- The actual copied occurrence reads its original instantiated free or private name. -/
theorem var_replacementOccurrence
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) (i : Fin F.length)
    (o : (gadgets F[i.val].rel).body.Occurrence) :
    (replacementOccurrence gadgets B F i o).var =
      Sum.elim (fun a => 2 * F[i.val].scope.getD a.val 0)
        (fun j => 2 * (B * i.val + j.val) + 1) o.var := by
  simpa only [← incidenceEdgeIndex_replacementOccurrence gadgets B F i o,
    getElem_vars_incidenceEdgeIndex] using getElem_vars_gadgetCopy gadgets B F i.isLt o

/-- The typed copied occurrences exhaust the actual replacement body's occurrences. The
existing public incidence-index inverse recovers the unique local positional source. -/
theorem exists_replacementOccurrence
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ)
    (o : (replaceGadgets B (fun r => (gadgets r).template) F).Occurrence) :
    ∃ (i : Fin F.length) (p : (gadgets F[i.val].rel).body.Occurrence),
      replacementOccurrence gadgets B F i p = o :=
  let ⟨i, hi, p, hp⟩ := exists_gadgetCopy gadgets B F (incidenceEdgeIndex_lt_vars o)
  ⟨⟨i, hi⟩, p, incidenceEdgeIndex_injective
    ((incidenceEdgeIndex_replacementOccurrence gadgets B F ⟨i, hi⟩ p).trans hp)⟩

/-- Equality of copied constraint positions retains both the source copy and local body
row. Repeated relation records and nullary rows are not identified. -/
theorem replacementOccurrence_constraint_eq_iff
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) (i k : Fin F.length)
    (o : (gadgets F[i.val].rel).body.Occurrence)
    (p : (gadgets F[k.val].rel).body.Occurrence) :
    (replacementOccurrence gadgets B F i o).constraint =
      (replacementOccurrence gadgets B F k p).constraint ↔
        i.val = k.val ∧ o.constraint.val = p.constraint.val := by
  rw [Fin.ext_iff, replacementOccurrence_constraint, replacementOccurrence_constraint]
  exact ⟨List.flatMap_prefix_add_injective F (fun row => (gadgets row.rel).template) i.isLt
      (by simp [PPGadget.template, CSP.relabel]) k.isLt (by simp [PPGadget.template, CSP.relabel]),
    fun ⟨hi, hp⟩ => by rw [hp, hi]⟩

/-- The exact replacement retains every copy/local occurrence identity. In particular
coincident free labels and duplicate source rows never identify their indexed edges. -/
theorem replacementOccurrence_injective
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) :
    Function.Injective (fun p : (i : Fin F.length) × (gadgets F[i.val].rel).body.Occurrence =>
      replacementOccurrence gadgets B F p.1 p.2) := fun ⟨i, o⟩ ⟨k, p⟩ he => by
  obtain ⟨hi, ho⟩ := (replacementOccurrence_constraint_eq_iff _ B F i k o p).mp (congrArg _ he)
  obtain rfl : i = k := Fin.ext hi
  exact congrArg (Sigma.mk i) (CSP.Occurrence.eq_of_positions ho (congrArg (fun q => q.pos.val) he))

/-- Actual target occurrences correspond bijectively to their original copy/local positions.
The inverse is proof-side finite choice; the executed compiler continues to use literal scans. -/
@[expose] noncomputable def replacementOccurrenceEquiv
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) :
    ((i : Fin F.length) × (gadgets F[i.val].rel).body.Occurrence) ≃
      (replaceGadgets B (fun r => (gadgets r).template) F).Occurrence :=
  Equiv.ofBijective (fun p => replacementOccurrence gadgets B F p.1 p.2)
    ⟨replacementOccurrence_injective gadgets B F, fun o =>
      let ⟨i, p, hp⟩ := exists_replacementOccurrence gadgets B F o
      ⟨⟨i, p⟩, hp⟩⟩

/-- The forward copy/local coordinate map is exactly the original positional occurrence map. -/
@[simp] theorem replacementOccurrenceEquiv_apply
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (F : CSP Src ℕ) (i : Fin F.length)
    (o : (gadgets F[i.val].rel).body.Occurrence) :
    replacementOccurrenceEquiv gadgets B F ⟨i, o⟩ = replacementOccurrence gadgets B F i o := rfl

end Cslib.Complexity.CSP.GadgetRotation
