/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # The value returned by an unbounded search -/

public section

namespace CslibFrontierTests.UnboundedSearch

open Turing Turing.MultiTapeTM

/-- Stage `0` fails, and stages `1` and `2` succeed with different values. -/
def stage (n t : ℕ) : Option ℕ :=
  if t == 1 || t == 2 then some (n + t) else none

theorem stage_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => stage p.1 p.2) (encPair encUnary encUnary)
      (encOption encUnary) := by
  have hc : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 == 1 || p.2 == 2)
      (encPair encUnary encUnary) encBool := by fun_prop
  have hadd : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
      (encPair encUnary encUnary) encUnary := by fun_prop
  exact hc.ite' ((ComputableInPolyTime.optionSome encUnary).comp hadd) (.const none)

/-- The search returns the value of stage `1`, the first that succeeds, within the certified
bounds, and not the value of stage `2`. -/
example : ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State) (C D : ℕ),
    ∀ n, tm.ComputesInTimeAndSpace (encUnary n) (encUnary (n + 1))
        (C * (n + 2) ^ D) (C * (n + 2) ^ D) ∧
      ¬tm.Computes (encUnary n) (encUnary (n + 2)) := by
  obtain ⟨k, State, hfin, tm, C, D, hval, -⟩ := exists_unboundedSearch stage_polyTime
  refine ⟨k, State, hfin, tm, C, D, fun n => ?_⟩
  have h := hval n 1 (n + 1) (fun s hs => by simp [stage, show s = 0 by omega]) (by simp [stage])
  have hlen : 1 + (encUnary n).length + 1 = n + 2 := by
    rw [encUnary_apply, List.length_replicate]
    omega
  rw [hlen] at h
  exact ⟨h, fun h₂ => by simpa using encUnary.injective (h.1.unique h₂)⟩

end CslibFrontierTests.UnboundedSearch
