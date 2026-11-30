/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Sparse.BoundedTruthTable
import CslibFrontier.Computability.Complexity.CookLevin.Completeness

/-!
# Sparse sets hard for `NP` or `coNP` under conjunctive truth-table reductions

If `SAT` or `UNSAT` reduces to a sparse problem by a polynomial-time conjunctive truth-table
reduction, then `P = NP` (`Cslib.Complexity.Conjunctive.P_eq_NP_of_mem_SPARSE`,
`Cslib.Complexity.Conjunctive.P_eq_NP_of_UNSAT_mem_SPARSE`). Both are direct corollaries of
Arvind, Köbler and Mundhenk's bounded truth-table theorem
(`Cslib.Complexity.BTT.SAT_mem_P_of_polyTimeCTTReducible`)
[Arvind, Köbler and Mundhenk, Theorem 3.4][ArvindKoblerMundhenk1992]: `SAT` reduces to `SAT` by
the trivial bounded truth-table reduction and to `UNSAT` by a one-query negated reduction.

## Main results

* `Cslib.Complexity.Conjunctive.SAT_mem_P`, `Cslib.Complexity.Conjunctive.SAT_mem_P_of_UNSAT`: if
  `SAT` or `UNSAT` conjunctively reduces to a sparse problem, `SAT ∈ P`.
* `Cslib.Complexity.Conjunctive.P_eq_NP_of_mem_SPARSE`,
  `Cslib.Complexity.Conjunctive.P_eq_NP_of_UNSAT_mem_SPARSE`: the resulting collapses `P = NP`.

## References

* [V. Arvind, J. Köbler, M. Mundhenk, *On Bounded Truth-Table, Conjunctive, and Randomized
  Reductions to Sparse Sets*][ArvindKoblerMundhenk1992]
-/

public section

namespace Cslib.Complexity.Conjunctive

/-- **If `SAT` conjunctively reduces to a sparse problem, then `SAT` is in `P`**, a corollary of
[Arvind, Köbler and Mundhenk, Theorem 3.4][ArvindKoblerMundhenk1992]. -/
theorem SAT_mem_P {β : Type} {encB : β ↪ List Bool} {S : Set β} (hS : S ∈ SPARSE encB)
    (h : PolyTimeCTTReducible encCNF encB SAT S) : SAT ∈ P encCNF :=
  BTT.SAT_mem_P_of_polyTimeCTTReducible hS h (.refl encCNF SAT)

/-- **If `UNSAT` conjunctively reduces to a sparse problem, then `SAT` is in `P`**: `SAT` reduces
to `UNSAT` by one negated query, so `SAT ∈ R_btt(R_ctt(SPARSE))`
[Arvind, Köbler and Mundhenk, Theorem 3.4][ArvindKoblerMundhenk1992]. -/
theorem SAT_mem_P_of_UNSAT {β : Type} {encB : β ↪ List Bool} {S : Set β} (hS : S ∈ SPARSE encB)
    (h : PolyTimeCTTReducible encCNF encB UNSAT S) : SAT ∈ P encCNF :=
  BTT.SAT_mem_P_of_polyTimeCTTReducible hS h (PolyTimeBTTReducible.refl encCNF SAT).compl_right

/-- **Sparse sets are not hard for `NP` under conjunctive truth-table reductions unless `P = NP`:**
if `SAT` reduces to a sparse problem by a polynomial-time conjunctive truth-table reduction, then
`P = NP`, for every encoding of instances [Arvind, Köbler and Mundhenk, Theorem 3.4]
[ArvindKoblerMundhenk1992]. -/
theorem P_eq_NP_of_mem_SPARSE {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (h : PolyTimeCTTReducible encCNF encB SAT S) (hS : S ∈ SPARSE encB)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P hS h) enc

/-- **Sparse sets are not hard for `coNP` under conjunctive truth-table reductions unless
`P = NP`:** if `UNSAT` reduces to a sparse problem by a polynomial-time conjunctive truth-table
reduction, then `P = NP`, for every encoding of instances
[Arvind, Köbler and Mundhenk, Theorem 3.4][ArvindKoblerMundhenk1992]. -/
theorem P_eq_NP_of_UNSAT_mem_SPARSE {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (h : PolyTimeCTTReducible encCNF encB UNSAT S) (hS : S ∈ SPARSE encB)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P_of_UNSAT hS h) enc

end Cslib.Complexity.Conjunctive
