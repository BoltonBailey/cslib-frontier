/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Probability.PMF.Support

/-!
# Finite enclosures for a bounded probabilistic loop

A list of successors for each state gives a finite enclosure of the states that a bounded
iteration can reach. If it contains every supported one-step result under a stateful oracle,
the iterated enclosure contains every supported final result under the same oracle. Different
iterations may change the oracle state. The state space and the oracle replies can be infinite.
-/

public section

namespace Cslib.ProbOracleComp

universe u v s

variable {α : Type v}

/-- Enumerate an enclosure of the states after exactly `n` steps. -/
@[expose] def reachableIn (next : α → List α) (initial : α) (n : ℕ) : List α :=
  (List.flatMap next)^[n] [initial]

/-- Extending a path by one arbitrarily selected successor stays in the next enclosure. -/
theorem mem_reachableIn_succ {next : α → List α} {initial middle final : α} {n : ℕ}
    (hmiddle : middle ∈ reachableIn next initial n) (hfinal : final ∈ next middle) :
    final ∈ reachableIn next initial (n + 1) := by
  rw [reachableIn, Function.iterate_succ_apply']
  exact List.mem_flatMap.mpr ⟨middle, hmiddle, hfinal⟩

/-- Enclose the states that occur at any iteration from zero through `n`, inclusively. -/
def reachableThrough (next : α → List α) (initial : α) (n : ℕ) : List α :=
  (List.range (n + 1)).flatMap (reachableIn next initial)

/-- The enclosure through `n` contains every member of an enclosure at an earlier iteration. -/
theorem mem_reachableThrough {next : α → List α} {initial current : α} {i n : ℕ}
    (hi : i ≤ n) (hcurrent : current ∈ reachableIn next initial i) :
    current ∈ reachableThrough next initial n :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hcurrent⟩

/-- A one-step enclosure for all reachable oracle states encloses every supported loop result. -/
theorem mem_reachableIn_of_runWith_iterate {α : Type} {Q : Type u} {spec : Q → Type}
    {σ : Type s} (step : α → ProbOracleComp spec α)
    (next : α → List α) (oracle : (q : Q) → σ → PMF (spec q × σ))
    (hstep : ∀ a b s t, (b, t) ∈ (runWith oracle (step a) s).support → b ∈ next a)
    (initial : α) (n : ℕ) (s : σ) {final : α} {t : σ}
    (hfinal : (final, t) ∈ (runWith oracle (OracleComp.iterate n step initial) s).support) :
    final ∈ reachableIn next initial n := by
  suffices hsupp : ∀ result ∈ (runWith oracle (OracleComp.iterate n step initial) s).support,
      result.1 ∈ reachableIn next initial n from hsupp (final, t) hfinal
  clear hfinal
  induction n with
  | zero =>
      simp [OracleComp.iterate_zero, runWith_pure, reachableIn]
  | succ n ih =>
      rw [OracleComp.iterate_succ, runWith_bind, Probability.PMF.forall_mem_support_bind]
      exact fun middle hm result hr =>
        mem_reachableIn_succ (ih middle hm) (hstep middle.1 result.1 middle.2 result.2 hr)

end Cslib.ProbOracleComp
