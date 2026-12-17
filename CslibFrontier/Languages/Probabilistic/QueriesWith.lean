/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueriesWith.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# The requests of a deterministic run

Connects `OracleComp.queriesWith` (defined in
`CslibFrontier.Languages.Probabilistic.QueriesWith.Basic`) to query budgets and `supportWith`:
a program with a query budget of `n` makes at most `n` requests along every run
(`OracleComp.IsQueryBounded.length_queriesWith_le`), and the result of a run whose answers are all
possible is a possible result (`OracleComp.interpret_id_mem_supportWith`). Likewise, a run in the
list monad that lists only possible answers lists only possible results
(`OracleComp.interpret_list_mem_supportWith`).

## Main results

* `Cslib.OracleComp.IsQueryBounded.length_queriesWith_le`: a run makes at most the budgeted number
  of requests.
* `Cslib.OracleComp.interpret_id_mem_supportWith`: a run along possible answers has a possible
  result.
* `Cslib.OracleComp.interpret_list_mem_supportWith`: a run that lists possible answers lists only
  possible results.
-/

public section

namespace Cslib

namespace OracleComp

variable {ι α : Type} {spec : OracleSpec.{0, 0} ι}

/-- A program with a query budget of `n` makes at most `n` requests along every run. -/
theorem IsQueryBounded.length_queriesWith_le (answer : (q : ι) → spec q)
    {program : OracleComp spec α} {n : ℕ} (h : program.IsQueryBounded n) :
    (queriesWith answer program).length ≤ n := by
  induction h with
  | pure => exact Nat.zero_le _
  | liftBind _ _ _ _ ih =>
    simpa only [queriesWith_query_bind, List.length_cons] using Nat.add_le_add_right (ih _) 1

/-- A run whose every answer is possible has a possible result. -/
theorem interpret_id_mem_supportWith {possible : (q : ι) → Set (spec q)}
    {answer : (q : ι) → spec q} (h : ∀ q, answer q ∈ possible q) (program : OracleComp spec α) :
    interpret (m := Id) answer program ∈ supportWith possible program := by
  induction program using PFunctor.FreeM.induction with
  | pure a => exact Set.mem_singleton _
  | lift_bind q cont ih =>
    exact Set.mem_biUnion (h q) (ih (answer q))

/-- A run that lists possible answers to every call lists only possible results. -/
theorem interpret_list_mem_supportWith {possible : (q : ι) → Set (spec q)}
    {answer : (q : ι) → List (spec q)} (h : ∀ q, ∀ x ∈ answer q, x ∈ possible q)
    {program : OracleComp spec α} {a : α} (ha : a ∈ interpret answer program) :
    a ∈ supportWith possible program := by
  induction program using PFunctor.FreeM.induction with
  | pure b => exact List.mem_singleton.mp ha
  | lift_bind q cont ih =>
    obtain ⟨x, hx, hax⟩ := List.mem_flatMap.mp ha
    exact Set.mem_biUnion (h q x hx) (ih x hax)

end OracleComp

end Cslib
