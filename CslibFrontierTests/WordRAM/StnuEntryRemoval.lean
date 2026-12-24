/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval
import Mathlib.Tactic.FinCases

/-!
# Tests of the word-RAM program that removes entries from networks with uncertain durations

A network that meets the conditions of `EntryRemoval.Instance`, its code, and what is left of it.
-/

set_option linter.privateModule false

namespace Cslib.Algorithms.WordRAM.EntryRemoval.Tests

open Cslib.Algorithms.TemporalNetworks

/-- A link from `0` to `1` with durations from `1` to `3`. Time-point `2` comes at most `5` after
`1` and at most `10` after `0`. The second deadline is redundant. -/
def twoDeadlines : ExtendedSTNU (Fin 3) (Fin 1) ℤ where
  req := ![![⊤, ⊤, 10], ![⊤, ⊤, 5], ![⊤, ⊤, ⊤]]
  act _ := 0
  tgt _ := 1
  lower _ := 1
  upper _ := 3
  wait _ _ := ⊤

theorem situations {ω : Fin 1 → ℤ} (hω : twoDeadlines.IsSituation ω) :
    ∃ w ∈ [(1 : ℤ), 2, 3], ω = fun _ => w := by
  obtain ⟨h₁, h₂⟩ := hω 0
  refine ⟨ω 0, ?_, funext fun i => by rw [Subsingleton.elim i 0]⟩
  simp only [twoDeadlines] at h₁ h₂
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem good : Good twoDeadlines where
  wellFormed := ⟨⟨by decide, by decide, by decide⟩, by decide⟩
  lower_lt_upper := by decide
  dispatchable ω hω := by
    obtain ⟨w, hw, rfl⟩ := situations hω
    have key : ∀ w ∈ [(1 : ℤ), 2, 3],
        (∀ u v, twoDeadlines.projection (fun _ => w) u v < 0 →
          (![1, 0, 0] : Fin 3 → ℕ) u < (![1, 0, 0] : Fin 3 → ℕ) v) ∧
        ∀ u v x, 0 ≤ twoDeadlines.projection (fun _ => w) u v →
          twoDeadlines.projection (fun _ => w) v x < 0 →
          twoDeadlines.projection (fun _ => w) u x ≤ twoDeadlines.projection (fun _ => w) u v +
            twoDeadlines.projection (fun _ => w) v x ∨ u = x ∧
              0 ≤ twoDeadlines.projection (fun _ => w) u v +
                twoDeadlines.projection (fun _ => w) v x := by
      decide +kernel
    obtain ⟨h₁, h₂⟩ := key w hw
    refine isDispatchable_iff_hasVeePaths.mpr
      (hasVeePaths_of_merge h₁ fun u v x c e hc he h₀ h => ?_)
    have := h₂ u v x (by rw [hc]; exact_mod_cast h₀) (by rw [he]; exact_mod_cast h)
    rw [hc, he] at this
    exact_mod_cast this
  onlyLinksFix ω hω i j hij a := by
    obtain ⟨w, hw, rfl⟩ := situations hω
    have key : ∀ w ∈ [(1 : ℤ), 2, 3], ∀ d ∈ [(0 : ℤ), 1], ∀ u v,
        (((![0, w, w + d] : Fin 3 → ℤ) v : ℤ) : WithTop ℤ) ≤
          (((![0, w, w + d] : Fin 3 → ℤ) u : ℤ) : WithTop ℤ) +
            twoDeadlines.projection (fun _ => w) u v := by decide +kernel
    by_contra! h
    have h₀ := h _ (key w hw 0 (by simp))
    have h₁ := h _ (key w hw 1 (by simp))
    have hlink : twoDeadlines.IsLinked 1 0 := .rel _ _ ⟨0, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> first
      | exact hij (.refl _)
      | exact hij hlink
      | exact hij hlink.symm
      | simp at h₀ h₁; omega

/-- The network as an input of the program. -/
def input : Instance := ⟨3, 1, twoDeadlines, good⟩

/-- The numbers of time-points and links, the requirements, the link, and the waits. -/
example : input.encode = [3, 1, 1, 1, 20, 1, 1, 10, 1, 1, 1, 0, 1, 2, 6, 1, 1, 1] := by
  decide +kernel

/-- Only the redundant deadline goes. -/
example : netWords input.output = [1, 1, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1] := by decide +kernel

end Cslib.Algorithms.WordRAM.EntryRemoval.Tests
