/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ExactOne
public import CslibFrontier.Logics.Propositional.Pigeonhole

/-!
# Functional and onto pigeonhole formulas

On the complete grid of `m` pigeons and `n` holes, functionality forbids a pigeon from
occupying two holes, and an onto clause requires a given hole to be occupied. Adjoining
either or both families of clauses to `CNF.pigeonhole` gives the three variants of
[Mikša and Nordström, §3.3, equations (3.7a–d)][MiksaNordstrom2024].
Each pair of holes in a row contributes a single functionality clause.
-/

public section

namespace Cslib.Logic.PL.CNF

/-- The clause asserting that some pigeon occupies hole `j`. -/
@[expose] def ontoClause (m : ℕ) {n : ℕ} (j : Fin n) : Clause (Fin m × Fin n) :=
  (List.finRange m).map fun i => ((i, j), true)

/-- Ordinary PHP with the clauses forbidding any pigeon from occupying two holes. -/
@[expose] def functionalPigeonhole (m n : ℕ) : CNF (Fin m × Fin n) :=
  pigeonhole m n ++ (List.finRange m).flatMap fun i => (pigeonClause n i).atMostOneOccurrences

/-- Ordinary PHP with a positive clause for every hole. -/
@[expose] def ontoPigeonhole (m n : ℕ) : CNF (Fin m × Fin n) :=
  pigeonhole m n ++ (List.finRange n).map (ontoClause m)

/-- Functional PHP with a positive clause for every hole. -/
@[expose] def ontoFunctionalPigeonhole (m n : ℕ) : CNF (Fin m × Fin n) :=
  functionalPigeonhole m n ++ (List.finRange n).map (ontoClause m)

variable {m n : ℕ}

-- For each first hole, the suffix lists every later hole once, in order.
private theorem pigeonClause_pairs (i : Fin m) :
    (pigeonClause n i).atMostOneOccurrences =
      (List.finRange n).flatMap fun j =>
        ((List.finRange n).drop (j.val + 1)).map fun k => [((i, j), false), ((i, k), false)] := by
  have h : (pigeonClause n i).zipIdx =
      (List.finRange n).map fun j => (((i, j), true), j.val) := by
    apply List.ext_getElem
    · simp [pigeonClause]
    · intro t ht ht'
      simp [pigeonClause, List.getElem_zipIdx]
  rw [Clause.atMostOneOccurrences_eq_flatMap, h, List.flatMap_map]
  simp only [pigeonClause, ← List.map_drop, List.map_map, Function.comp_def,
    Std.Internal.Sat.Literal.negate, Bool.not_true]

private theorem mem_drop_finRange {j k : Fin n} :
    k ∈ (List.finRange n).drop (j.val + 1) ↔ j < k := by
  simp only [List.mem_drop_iff_getElem, List.length_finRange, List.getElem_finRange,
    Fin.ext_iff, Fin.val_cast, Fin.lt_def]
  exact ⟨fun ⟨d, _, h⟩ => by omega, fun h => ⟨k.val - (j.val + 1), by omega, by omega⟩⟩

/-- A clause of functional PHP is a pigeon clause, a functionality clause, or a hole clause.
The two indices in each collision clause occur in increasing order. -/
theorem mem_functionalPigeonhole {c : Clause (Fin m × Fin n)} :
    c ∈ functionalPigeonhole m n ↔
      (∃ i, c = pigeonClause n i) ∨
      (∃ i j k, j < k ∧ c = [((i, j), false), ((i, k), false)]) ∨
      ∃ i k j, i < k ∧ c = holeClause i k j := by
  simp only [functionalPigeonhole, List.mem_append, mem_pigeonhole,
    List.mem_flatMap, List.mem_finRange, true_and, pigeonClause_pairs, List.mem_map,
    mem_drop_finRange]
  simp only [eq_comm (a := c), or_assoc]
  exact or_congr Iff.rfl or_comm

/-- A positive hole clause is true exactly when the hole contains a pigeon. -/
@[simp] theorem eval_ontoClause (x : Fin m × Fin n → Bool) (j : Fin n) :
    (ontoClause m j).eval x = true ↔ ∃ i, x (i, j) = true := by
  simp [ontoClause, Clause.eval_eq_true_iff]

private theorem eval_ontoClauses (x : Fin m × Fin n → Bool) :
    CNF.eval x ((List.finRange n).map (ontoClause m)) = true ↔
      ∀ j, ∃ i, x (i, j) = true := by
  simp [CNF.eval_eq_true_iff]

/-- Functional PHP requires each pigeon to occupy at most one hole in a satisfying
assignment of ordinary PHP. -/
theorem eval_functionalPigeonhole_eq_true_iff (x : Fin m × Fin n → Bool) :
    (functionalPigeonhole m n).eval x = true ↔ (pigeonhole m n).eval x = true ∧
      ∀ i j j', x (i, j) = true → x (i, j') = true → j = j' := by
  rw [functionalPigeonhole, eval_append, Bool.and_eq_true, eval_flatMap_eq_true_iff]
  refine and_congr_right fun _ => ?_
  simp only [List.mem_finRange, true_implies, Clause.eval_atMostOneOccurrences,
    pigeonClause, List.countP_map, Function.comp_def, Literal.eval_mk, beq_true]
  refine forall_congr' fun i => ?_
  have h : ((List.finRange n).toFinset.filter fun j => x (i, j) = true).card =
      (List.finRange n).countP fun j => x (i, j) := by
    simpa using (List.nodup_finRange n).card_eq_countP (P := fun j => x (i, j) = true)
  rw [← h, Finset.card_le_one_iff]
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_finRange, true_and]

/-- Onto PHP requires every hole to be occupied in a satisfying assignment of ordinary PHP. -/
theorem eval_ontoPigeonhole_eq_true_iff (x : Fin m × Fin n → Bool) :
    (ontoPigeonhole m n).eval x = true ↔
      (pigeonhole m n).eval x = true ∧ ∀ j, ∃ i, x (i, j) = true := by
  rw [ontoPigeonhole, eval_append, Bool.and_eq_true, eval_ontoClauses]

/-- Onto functional PHP requires every hole to be occupied in a satisfying assignment of
functional PHP. -/
theorem eval_ontoFunctionalPigeonhole_eq_true_iff (x : Fin m × Fin n → Bool) :
    (ontoFunctionalPigeonhole m n).eval x = true ↔
      (functionalPigeonhole m n).eval x = true ∧ ∀ j, ∃ i, x (i, j) = true := by
  rw [ontoFunctionalPigeonhole, eval_append, Bool.and_eq_true, eval_ontoClauses]

end Cslib.Logic.PL.CNF
