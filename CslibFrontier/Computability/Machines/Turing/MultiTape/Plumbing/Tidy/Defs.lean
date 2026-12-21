/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Plumbing/Tidy/Defs.lean`; `computesTidily_iff` as stated in
-- crei:crei/tidy-universal @7f7c0696, before the run paths of cslib #1117)

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Tidy computations as runs

A tidy computation (`Turing.MultiTapeTM.ComputesTidilyInTimeAndSpace`) is the run of exactly the
given number of steps from the start with blank work tapes to the halted configuration with blank
work tapes that has emitted the output, together with the space bound. This is
`Turing.MultiTapeTM.computesTidily_iff` as stated in Christian Reitwiessner's branch
`crei/tidy-universal`, from which the vendored modules use it. In particular, it is a run from the
initial configuration that has halted after the given number of steps with the given output.

## Main results

* `Turing.MultiTapeTM.computesTidily_iff_runFrom`: a tidy computation, read on runs.
* `Turing.MultiTapeTM.ComputesTidilyInTimeAndSpace.runFrom_initCfg_eq`: a tidy computation
  restores all work tapes and heads within its stated time bound.
* `Turing.MultiTapeTM.ComputesTidilyInTimeAndSpace.runFrom_initCfg`: a tidy computation halts
  after the given number of steps from the initial configuration with its output.
-/

public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {tm : MultiTapeTM k Symbol State}

/-- A tidy computation is a single run between `Turing.wordsCfg` configurations with
blank work tapes, which emits the output, together with the space bound. -/
theorem computesTidily_iff_runFrom {t s : ℕ} {input output : List Symbol} :
    tm.ComputesTidilyInTimeAndSpace input output t s ↔
      tm.runFrom (wordsCfg input (some tm.q₀) (fun _ => []) []) t =
          wordsCfg input none (fun _ => []) output ∧
        (MultiTapeNTM.RunPath.ofDeterministic tm (wordsCfg input (some tm.q₀) (fun _ => []) [])
          t).space ≤ s := by
  rw [computesTidily_iff, ← exists_runPath_iff_runFrom rfl]

/-- A tidy computation restores all work tapes and heads within its stated time bound. -/
theorem ComputesTidilyInTimeAndSpace.runFrom_initCfg_eq {input output : List Symbol} {t s : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace input output t s) :
    tm.runFrom (tm.initCfg input) t = wordsCfg input none (fun _ => []) output :=
  initCfg_eq_wordsCfg input ▸ (computesTidily_iff_runFrom.mp h).1

/-- A tidy computation halts after the given number of steps from the initial configuration, with
the given output. -/
theorem ComputesTidilyInTimeAndSpace.runFrom_initCfg {input output : List Symbol} {t s : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace input output t s) :
    (tm.runFrom (tm.initCfg input) t).Halted ∧
      (tm.runFrom (tm.initCfg input) t).output = output := by
  rw [h.runFrom_initCfg_eq]
  exact ⟨rfl, rfl⟩

end Turing.MultiTapeTM
