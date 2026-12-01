/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Singleton deterministic counting machines

Embed a native deterministic machine into the shared List-choice core by putting its instruction
in a singleton list. A deterministic transition has exactly one occurrence. A halt has one
terminal trace, independently of the extra clock allowed after its first halting time.

## Main definitions

* `Turing.MultiTapeCTM.ofDeterministic`: the singleton occurrence lift.

## Main results

* `Turing.MultiTapeCTM.runList_ofDeterministic`: the interpreted run is a singleton native run.
* `Turing.MultiTapeCTM.haltsWithin_ofDeterministic_iff`: native and counting halting clocks agree.
* `Turing.MultiTapeCTM.branchCount_ofDeterministic`: a halted run contributes exactly zero or one.

## References

The native deterministic machine and tape plumbing are by Christian Reitwiessner and Samuel
Schlesinger; see `MultiTape.Deterministic` and the upstream files it imports. This singleton
embedding follows the shared machine core and does not use the two-coin probabilistic lift.
-/

@[expose] public section

namespace Turing.MultiTapeCTM

variable {k : ℕ} {Symbol State : Type} {input : List Symbol}

/-- Each deterministic instruction becomes one List occurrence in the common machine core. -/
noncomputable def ofDeterministic (machine : MultiTapeTM k Symbol State) :
    MultiTapeCTM k Symbol State where
  initial := machine.q₀
  tr state symbol work _ := [.step (machine.tr state symbol work) Empty.elim Empty.elim]

/-- The live transition list has exactly the original deterministic action. -/
theorem actions_ofDeterministic (machine : MultiTapeTM k Symbol State)
    (cfg : Cfg k Symbol State input) (state : State) (h : cfg.state = some state) :
    (ofDeterministic machine).actions cfg =
      [machine.tr state cfg.inputSymbol cfg.workTapeSymbols] := by
  simp [actions, ofDeterministic, h, MultiTapeMachine.Action.emptyOracleEquiv]

/-- Interpreting the singleton lift gives one occurrence of the exact native configuration. -/
theorem runList_ofDeterministic (machine : MultiTapeTM k Symbol State) (fuel : ℕ)
    (cfg : Cfg k Symbol State input) :
    (ofDeterministic machine).runList fuel cfg = [machine.runFrom cfg fuel] := by
  induction fuel generalizing cfg with
  | zero => rfl
  | succ fuel ih =>
    cases hs : cfg.state with
    | none =>
      simp [runList_halted _ hs, MultiTapeTM.runFrom,
        Function.iterate_fixed (MultiTapeTM.step_of_halt hs)]
    | some state =>
      rw [runList_succ _ cfg fuel state hs, actions_ofDeterministic machine cfg state hs]
      simp only [List.flatMap_singleton, ih, MultiTapeTM.runFrom, Function.iterate_succ_apply,
        MultiTapeTM.step_of_state hs]

/-- Every local view in the singleton lift has exactly one occurrence. -/
theorem nonblocking_ofDeterministic (machine : MultiTapeTM k Symbol State) :
    (ofDeterministic machine).Nonblocking := by
  exact fun _ _ _ => by simp [ofDeterministic]

/-- Halting clocks agree exactly, without inserting a choice or delay after early halting. -/
theorem haltsWithin_ofDeterministic_iff (machine : MultiTapeTM k Symbol State) (fuel : ℕ)
    (cfg : Cfg k Symbol State input) :
    (ofDeterministic machine).HaltsWithin fuel cfg ↔ (machine.runFrom cfg fuel).Halted := by
  exact ⟨fun h => h.halted_of_mem_runList (by simp [runList_ofDeterministic]), fun h =>
    haltsWithin_of_halted _ (nonblocking_ofDeterministic machine).actions_ne_nil fuel cfg
      (by simpa [runList_ofDeterministic] using h)⟩

/-- A halted deterministic computation contributes one branch exactly when its output passes. -/
theorem branchCount_ofDeterministic (machine : MultiTapeTM k Symbol State)
    (verdict : List Symbol → Bool)
    (fuel : ℕ) (cfg : Cfg k Symbol State input) (h : (machine.runFrom cfg fuel).Halted) :
    (ofDeterministic machine).branchCount verdict fuel cfg =
      if verdict (machine.runFrom cfg fuel).output then 1 else 0 := by
  simp [← countP_runList, runList_ofDeterministic, h]

/-- A valid trace of the singleton lift uses only zero occurrences and reaches the exact
deterministic configuration at that step count. -/
theorem runBranch_ofDeterministic_eq_some (machine : MultiTapeTM k Symbol State)
    (cfg out : Cfg k Symbol State input) (indices : List ℕ)
    (h : (ofDeterministic machine).runBranch cfg indices = some out) :
    indices = List.replicate indices.length 0 ∧ out = machine.runFrom cfg indices.length := by
  induction indices generalizing cfg with
  | nil => exact ⟨rfl, (Option.some.inj h).symm⟩
  | cons i rest ih =>
    have hbind := Option.bind_eq_some_iff.mp h
    obtain ⟨next, hstep, htail⟩ := hbind
    cases hs : cfg.state with
    | none => simp [(ofDeterministic machine).step?_of_halted hs] at hstep
    | some state =>
      cases i with
      | succ i => simp [step?, actions_ofDeterministic machine cfg state hs] at hstep
      | zero =>
        have he : next = machine.step cfg := by
          symm
          simpa [step?, actions_ofDeterministic machine cfg state hs,
            MultiTapeTM.step_of_state hs] using hstep
        obtain ⟨hindices, hout⟩ := ih next htail
        refine ⟨?_, ?_⟩
        · nth_rw 1 [hindices]
          rfl
        · rw [hout, he, List.length_cons]
          exact (Function.iterate_succ_apply machine.step rest.length cfg).symm

/-- The singleton lift has one complete trace under a sufficient clock. Its final configuration
is the deterministic result, including any work tapes retained by a calling machine. -/
theorem existsUnique_runBranch_ofDeterministic (machine : MultiTapeTM k Symbol State)
    (cfg : Cfg k Symbol State input) (fuel : ℕ) (h : (machine.runFrom cfg fuel).Halted) :
    ∃! indices : List ℕ, indices.length ≤ fuel ∧
      (ofDeterministic machine).runBranch cfg indices = some (machine.runFrom cfg fuel) := by
  have hclock := (haltsWithin_ofDeterministic_iff machine fuel cfg).mpr h
  obtain ⟨indices, hi⟩ := hclock.branches_nonempty
  obtain ⟨hlen, out, hrun, hout⟩ := (mem_branches_iff _ _ _ _).mp hi
  obtain ⟨hzero, he⟩ := runBranch_ofDeterministic_eq_some machine cfg out indices hrun
  have he' : machine.runFrom cfg fuel = out := by
    rw [machine.runFrom_eq_of_halt _ hlen (he ▸ hout), ← he]
  refine ⟨indices, ⟨hlen, he'.symm ▸ hrun⟩, ?_⟩
  rintro other ⟨_, hother⟩
  obtain ⟨hotherZero, hotherEnd⟩ := runBranch_ofDeterministic_eq_some machine cfg
    (machine.runFrom cfg fuel) other hother
  have aClock := (haltsWithin_ofDeterministic_iff machine indices.length cfg).mpr (he ▸ hout)
  have bClock := (haltsWithin_ofDeterministic_iff machine other.length cfg).mpr (hotherEnd ▸ h)
  have lengths : other.length = indices.length :=
    le_antisymm (aClock.length_le hother) (bClock.length_le hrun)
  rw [hotherZero, lengths, ← hzero]

end Turing.MultiTapeCTM
