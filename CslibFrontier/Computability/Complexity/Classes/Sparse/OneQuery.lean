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
# Sparse sets hard for `NP` under one-query reductions

If `SAT` reduces to a sparse problem by a polynomial-time truth-table reduction making at most one
query, then `P = NP` (`Cslib.Complexity.OneQuery.P_eq_NP_of_mem_SPARSE`). This is a direct
corollary of the bounded truth-table theorem (`Cslib.Complexity.BTT.SAT_mem_P`)
[OgiwaraWatanabe1991], [Arvind, Köbler and Mundhenk, Theorem 3.4][ArvindKoblerMundhenk1992],
subsuming both Mahaney's and Fortune's theorems.

## Main results

* `Cslib.Complexity.OneQuery.SAT_mem_P`: if `SAT` reduces to a sparse problem with one query,
  `SAT ∈ P`.
* `Cslib.Complexity.OneQuery.P_eq_NP_of_mem_SPARSE`: the resulting collapse `P = NP`.

## References

* [M. Ogiwara, O. Watanabe, *On polynomial-time bounded truth-table reducibility of NP sets to
  sparse sets*][OgiwaraWatanabe1991]
* [V. Arvind, J. Köbler, M. Mundhenk, *On Bounded Truth-Table, Conjunctive, and Randomized
  Reductions to Sparse Sets*][ArvindKoblerMundhenk1992]
-/

public section

namespace Cslib.Complexity.OneQuery

/-- **If `SAT` reduces to a sparse problem by a one-query truth-table reduction, then `SAT` is in
`P`**, a special case of `Cslib.Complexity.BTT.SAT_mem_P` [OgiwaraWatanabe1991]. -/
theorem SAT_mem_P {β : Type} {encB : β ↪ List Bool} {S : Set β} (hS : S ∈ SPARSE encB)
    (h : PolyTimeKTruthTableReducible 1 encCNF encB SAT S) : SAT ∈ P encCNF :=
  BTT.SAT_mem_P hS h.polyTimeBTTReducible

/-- **Sparse sets are not hard for `NP` under one-query reductions unless `P = NP`:** if `SAT`
reduces to a sparse problem by a polynomial-time truth-table reduction making at most one query,
then `P = NP`, for every encoding of instances [OgiwaraWatanabe1991]. -/
theorem P_eq_NP_of_mem_SPARSE {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (h : PolyTimeKTruthTableReducible 1 encCNF encB SAT S) (hS : S ∈ SPARSE encB)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P hS h) enc

end Cslib.Complexity.OneQuery
