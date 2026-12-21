/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Occurrence
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite size accounting for edge CSPs

Every edge variable has two positional occurrences. Positive-scope constraints are therefore
bounded by twice the number of occurring variables. Nullary constraints are retained in the
instance but excluded from this count, as required for the recursion argument in Corollary 27
of [KazdaKolmogorovRolinek2018], arXiv:1602.03124v6, printed p. 13.
-/

public section

namespace Cslib.Logic.PL.CSP

open Finset

variable {Rel V : Type*} [DecidableEq V] {F : CSP Rel V}

/-- Constraints with positive scope, retaining positional multiplicity. -/
@[expose] def positiveCount (F : CSP Rel V) : ℕ :=
  (F.filter fun c => !c.scope.isEmpty).length

omit [DecidableEq V] in
/-- Summing over occurrences splits by constraint index and scope position. -/
theorem sum_occurrence {M : Type*} [AddCommMonoid M] (g : Occurrence F → M) :
    ∑ o : Occurrence F, g o =
      ∑ i : Fin F.length, ∑ j : Fin F[i.val].scope.length, g ⟨i, j⟩ :=
  (Fintype.sum_equiv ⟨fun o : Occurrence F => ⟨o.constraint, o.pos⟩,
      fun p : (i : Fin F.length) × Fin F[i.val].scope.length => ⟨p.fst, p.snd⟩,
      fun _ => rfl, fun _ => rfl⟩ g (fun p => g ⟨p.fst, p.snd⟩) fun _ => rfl).trans
    (Fintype.sum_sigma _)

omit [DecidableEq V] in
/-- The number of positions is the cardinality of the original dependent occurrence type. -/
theorem card_occurrence (F : CSP Rel V) : Fintype.card (Occurrence F) = F.vars.length := by
  rw [Fintype.card_eq_sum_ones, sum_occurrence]
  simp [vars, List.length_flatMap, ← List.ofFn_getElem_eq_map, List.sum_ofFn]

/-- Counting a variable in the occurrence list counts its actual positional fiber. -/
theorem card_occurrences_var (F : CSP Rel V) (v : V) :
    ((univ : Finset (Occurrence F)).filter fun o => o.var = v).card = F.vars.count v := by
  rw [card_filter, sum_occurrence, vars, List.count_flatMap, Function.comp_def,
    ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  conv_rhs =>
    rw [List.count_eq_countP, ← List.ofFn_getElem (xs := F[i.val].scope), List.countP_ofFn]
  exact congrArg card (filter_congr fun _ _ => by simp [Occurrence.var])

/-- The two endpoints are exactly the finite fiber over an occurring edge variable. -/
theorem EdgeInstance.card_occurrences_var (hF : EdgeInstance F) (v : V)
    (hv : v ∈ F.vars.toFinset) :
    ((univ : Finset (Occurrence F)).filter fun o => o.var = v).card = 2 := by
  obtain ⟨o, rfl⟩ := (exists_occurrence_iff v).mpr (List.mem_toFinset.mp hv)
  rw [← card_pair (hF.partner_ne o)]
  congr 1
  ext p
  grind [hF.eq_or_eq_partner, hF.partner_variable]

/-- Every occurring edge variable appears exactly twice in the original occurrence list. -/
theorem EdgeInstance.count_vars (hF : EdgeInstance F) {v : V} (hv : v ∈ F.vars) :
    F.vars.count v = 2 :=
  (Cslib.Logic.PL.CSP.card_occurrences_var F v).symm.trans
    (hF.card_occurrences_var v (List.mem_toFinset.mpr hv))

omit [DecidableEq V] in
/-- Every actual scope of an edge instance has distinct variable names. -/
theorem EdgeInstance.scope_nodup (hF : EdgeInstance F) (i : Fin F.length) :
    F[i.val].scope.Nodup :=
  List.nodup_iff_injective_get.mpr fun a b he =>
    eq_of_heq (Occurrence.mk.inj (hF.eq_of_constraint_eq (o := ⟨i, a⟩) (p := ⟨i, b⟩) he rfl)).2

/-- Distinct scope names and exactly two occurrences characterize an edge instance.
The count ranges over the actual finite occurrence list, not a declared variable universe. -/
theorem edgeInstance_of_count_vars
    (hs : ∀ i : Fin F.length, F[i.val].scope.Nodup)
    (hc : ∀ v ∈ F.vars, F.vars.count v = 2) : EdgeInstance F := fun o => by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp ((card_occurrences_var F o.var).trans (hc _ o.var_mem))
  have hmem : ∀ p : Occurrence F, p.var = o.var ↔ p = a ∨ p = b := by
    simpa [Finset.ext_iff] using he
  have ⟨p, hpo, hpv, hall⟩ : ∃ p, o ≠ p ∧ o.var = p.var ∧ ∀ q, q.var = o.var → q = o ∨ q = p := by
    rcases (hmem o).mp rfl with rfl | rfl
    · exact ⟨b, hab, by grind, by grind⟩
    · exact ⟨a, hab.symm, by grind, by grind⟩
  refine ⟨p, fun hi => hpo ?_, hpv, hall⟩
  rcases o, p with ⟨⟨i, _⟩, ⟨_, _⟩⟩
  cases hi
  exact congrArg (Occurrence.mk i) ((hs i).injective_get hpv)

/-- Exactly two occurrences per occurring variable, without a finite ambient universe. -/
theorem EdgeInstance.length_vars_eq_two_mul_numVars (hF : EdgeInstance F) :
    F.vars.length = 2 * F.numVars := by
  rw [← card_occurrence, ← card_univ,
    card_eq_sum_card_fiberwise (f := Occurrence.var) (t := F.vars.toFinset)
      fun a _ => List.mem_toFinset.mpr a.var_mem,
    sum_congr rfl hF.card_occurrences_var]
  simp [numVars, mul_comm]

omit [DecidableEq V] in
/-- Every positive-scope constraint spends at least one actual positional occurrence. -/
theorem positiveCount_le_length_vars (F : CSP Rel V) : F.positiveCount ≤ F.vars.length := by
  induction F with
  | nil => simp [positiveCount, vars]
  | cons c F ih =>
    cases h : c.scope <;> grind [positiveCount, vars]

/-- The positive constraint count is bounded even when nullary constraints are present. -/
theorem EdgeInstance.positiveCount_le (hF : EdgeInstance F) : F.positiveCount ≤ 2 * F.numVars :=
  (positiveCount_le_length_vars F).trans_eq hF.length_vars_eq_two_mul_numVars

/-- The finite recursion resource counts occurring variables and positive-scope constraints. -/
@[expose] def contractionMeasure (F : CSP Rel V) : ℕ := 2 * F.numVars - F.positiveCount

end Cslib.Logic.PL.CSP
