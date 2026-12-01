/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Machines.AuxPDA.Sequential

/-! # Selected traces through a guarded auxiliary pushdown loop -/

set_option linter.privateModule false

namespace CslibFrontierTests.AuxPDASequential

open Turing Turing.CountingAuxPDA

private abbrev TestCfg := AuxPDA.Cfg 0 Bool Unit Unit []

private def popAndReport (result : Bool) : AuxPDA.Action 0 Bool Unit Unit :=
  ⟨⟨0, Fin.elim0, some result, none⟩, .pop⟩

private def chooseResult : CountingAuxPDA 0 Bool Unit Unit where
  q₀ := ()
  tr _ _ _ _ := [popAndReport false, popAndReport true]

private def hasStack (_ : Option Bool) (_ : Fin 0 → Option Bool) (top : Option Unit) : Bool :=
  top.isSome

private def start : TestCfg := ⟨Turing.Cfg.init () [], [()]⟩

private def exit (result : Bool) : TestCfg :=
  ⟨(popAndReport result).tape.apply (Loop.enter chooseResult start).tapes, []⟩

private def selected (out : AuxPDA.Cfg 0 Bool Unit (Option Unit) []) : Bool :=
  out.tapes.output == [true]

private theorem selectedBody {trace : List ℕ} {out : TestCfg}
    (hr : chooseResult.runBranch (Loop.enter chooseResult start) trace = some out)
    (hh : out.Halted) (hs : (Loop.test hasStack out || selected (Loop.finish out)) = true) :
    trace = [1] ∧ out = exit true := by
  cases trace with
  | nil =>
    obtain rfl : Loop.enter chooseResult start = out := Option.some.inj hr
    change some () = none at hh
    cases hh
  | cons i rest =>
    have terminal (i : ℕ) (b : Bool)
        (hi : chooseResult.step? (Loop.enter chooseResult start) i = some (exit b))
        (h : chooseResult.runBranch (Loop.enter chooseResult start) (i :: rest) = some out) :
        rest = [] ∧ out = exit b := by
      rw [runBranch_cons, hi, Option.bind_some,
        chooseResult.runBranch_of_halted (show (exit b).Halted from rfl)] at h
      split at h
      · rename_i he
        exact ⟨he, (Option.some.inj h).symm⟩
      · cases h
    cases i with
    | zero =>
      obtain ⟨_, rfl⟩ := terminal 0 false rfl hr
      change false = true at hs
      cases hs
    | succ i =>
      cases i with
      | zero =>
        obtain ⟨rfl, he⟩ := terminal 1 true rfl hr
        exact ⟨rfl, he⟩
      | succ i =>
        rw [runBranch_cons, show chooseResult.step? (Loop.enter chooseResult start) (i + 2) =
          none from rfl] at hr
        change none = some out at hr
        cases hr

private theorem loopRun (b : Bool) :
    (chooseResult.repeatWhile hasStack).runBranch (Loop.check start) [0, if b then 1 else 0, 0] =
      some (Loop.finish (exit b)) := by
  have h : chooseResult.runBranch (Loop.enter chooseResult start) [if b then 1 else 0] =
      some (exit b) := by cases b <;> rfl
  exact (Loop.runBranch_iteration chooseResult hasStack rfl h rfl [0]).trans
    (Loop.runBranch_done chooseResult hasStack (exit b) rfl)

-- Both transition occurrences halt after one iteration. Only the true report is selected.
example :
    let run := (chooseResult.repeatWhile hasStack).runBranch (Loop.check start)
    run [0, 0, 0] = some (Loop.finish (exit false)) ∧
      run [0, 1, 0] = some (Loop.finish (exit true)) ∧
      (∃! trace, ∃ out, run trace = some out ∧ out.Halted ∧ selected out = true) := by
  refine ⟨loopRun false, loopRun true, ?_⟩
  refine (Loop.existsUnique_selectedTrace chooseResult hasStack selected
    (fun out => out.tapes.output = [true]) (fun cfg rank => cfg = start ∧ rank = 1)
    ?_ ?_ start 1 ⟨rfl, rfl⟩).1
  · rintro _ _ ⟨rfl, _⟩
    rfl
  · rintro _ _ ⟨rfl, rfl⟩
    refine ⟨⟨[1], ⟨exit true, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rintro trace ⟨out, hr, hh, hs⟩
      exact (selectedBody hr hh hs).1
    · intro trace out hr hh hs
      obtain ⟨_, rfl⟩ := selectedBody hr hh hs
      rfl

end CslibFrontierTests.AuxPDASequential
