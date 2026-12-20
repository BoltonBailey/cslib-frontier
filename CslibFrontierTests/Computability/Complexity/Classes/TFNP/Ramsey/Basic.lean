/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TFNP.Ramsey.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Small

/-!
# Boundary and threshold tests for `SimpleGraph.Ramsey.Small` and `TFNP.Ramsey.Basic`

Exercises exact small Ramsey thresholds (`R(2, l) = l`, `R(3, 3) = 6`, `R(3, 4) = 9`,
`R(3, 5) = 14`, `R(4, 4) = 18`), both sides of the Ramsey satisfiability / tree-like refutability
threshold, edge symmetry/looplessness via `Cslib.BitString.Graph`, holding and failing
`RamseyWitness` instances, and decision-tree-to-refutation compilation.
-/

namespace CslibFrontierTests.TFNP.Ramsey

open Cslib.BitString.Graph Cslib.Complexity.Ramsey SimpleGraph Cslib.ForMathlib.SimpleGraph

/-- `RAMSEY_{5, 3, 3}` is satisfiable (`5 < R(3, 3) = 6`), while `RAMSEY_{6, 3, 3}` has a
tree-like resolution refutation. -/
example :
    (ramseyFormula 5 3 3).Satisfiable ∧
      Nonempty ((ramseyFormula 6 3 3).Derivation []) := by
  rw [ramseyFormula_satisfiable_iff, nonempty_derivation_ramseyFormula_iff,
    ramseyNumber_three_three]
  decide

/-- Exact small Ramsey thresholds `R(2, 5) = 5`, `R(3, 4) = 9`, `R(3, 5) = 14`, `R(4, 4) = 18`, and
both sides of the `R(4, 4)` refutability threshold. -/
example :
    ramseyNumber 2 5 = 5 ∧ ramseyNumber 3 4 = 9 ∧ ramseyNumber 3 5 = 14 ∧
      (ramseyFormula 17 4 4).Satisfiable ∧ Nonempty ((ramseyFormula 18 4 4).Derivation []) := by
  rw [ramseyNumber_two_right, ramseyNumber_three_four, ramseyNumber_three_five,
    ramseyFormula_satisfiable_iff, nonempty_derivation_ramseyFormula_iff, ramseyNumber_four_four]
  decide

/-- `RAMSEY(6, 3, 3)` is solved by a decision tree of depth `≤ 15`, compiling to a DPLL tree and
tree-like refutation of `ramseyFormula 6 3 3`. -/
example :
    ∃ t : Cslib.DecisionTree (Edge 6) (RamseyWitness 6),
      t.depth ≤ 15 ∧
      (t.map RamseyWitness.toClause).FindsFalsifiedClause (ramseyFormula 6 3 3) := by
  obtain ⟨t, ht, hd⟩ := exists_decisionTree_solves_ramseyQueryProblem ramseyNumber_three_three.le
  exact ⟨t, hd, findsFalsifiedClause_of_solves_ramseyQueryProblem ht⟩

/-- Edge symmetry and looplessness boundary on `Fin 3` via `Cslib.BitString.Graph.Edge`. -/
example :
    edge (n := 3) (u := 0) (v := 2) (by decide) = edge (n := 3) (u := 2) (v := 0) (by decide) ∧
      edgeCount 3 = 3 ∧
      ¬ (graphOfColoring (fun _ : Edge 3 => true)).Adj 0 0 := by
  refine ⟨edge_comm _, ?_, fun h => h.1 rfl⟩
  rw [edgeCount_eq_choose]
  decide

/-- Failing witness boundary: on the all-red `K_3`, `{0, 1, 2}` is a red `3`-clique (`isRed = true`)
and NOT a blue `3`-independent set (`isRed = false`). -/
example :
    let x : Edge 3 → Bool := fun _ => true
    ramseyQueryProblem 3 3 3 x ⟨Finset.univ, true⟩ ∧
      ¬ ramseyQueryProblem 3 3 3 x ⟨Finset.univ, false⟩ := by
  refine ⟨Or.inl ⟨rfl, ?_, by decide⟩, ?_⟩
  · intro u _ v _ hne
    exact ⟨hne, rfl⟩
  · rintro (⟨h, _⟩ | ⟨_, hind⟩)
    · cases h
    · exact hind.isIndepSet (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ 1)
        (by decide) ⟨by decide, rfl⟩

end CslibFrontierTests.TFNP.Ramsey
