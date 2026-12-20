/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Call -- shake: keep
public import CslibFrontier.Computability.WordRAM.SymbolicExec.Call.Specs
public import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Call.Premises
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Call.Engine

/-!
# Continuing symbolic execution through routine contracts

The tactic `wram_call` consumes a routine specification at the current `WP` or `WP.Exact` goal.
Its continuation receives the returned state and complete postcondition, with the routine's
instruction allowance already added by `WP.seq`. Resume straight-line execution with `wram_exec`.
The routine's definition stays closed: correctness, safety conditions and its charge come from
the contract, not from symbolic execution of its body.

Accepted contract shapes:
* Fixed-time existential specification: `∃ y, ExecWithin w c x y T ∧ P y` (or `Exec` at `WP.Exact`).
* Time-indexed weakest precondition: `WP w c x Q'` (or `WP.Exact w c x Q'` at `WP.Exact`).
* Direct deterministic execution: `ExecWithin w c x y T` or `Exec w c x y T`, optionally paired with
  a postcondition conjunction (`ExecWithin … ∧ P` / `Exec … ∧ P`).

`wram_call` uses **witness-preserving** rules (`WP.of_spec'`, `WP.Exact.of_spec'`, `WP.mono'`,
`WP.Exact.mono'`), keeping a local `ExecWithin` / `Exec` witness in the continuation context so
`regs_frame` and `mem_frame` can automatically follow `he.regs_eq` and `he.mem_eq` across the call.

If the goal starts with a `Code.seq`, `wram_call` first checks whether the contract applies to the
whole sequence and otherwise automatically peels `.seq` via `WP.seq` / `WP.Exact.seq`.

If the contract term is a universally quantified specification (such as an induction hypothesis or
bare theorem name), `wram_call` instantiates its telescope against the goal and automatically
discharges its side premises (`regs_frame`, `wram_simp`, `fits`, `omega`, silent `wram_omega`,
`decide`, local `assumption`, and memory-equality transport along `d.mem = x.mem`). Any remaining
nontrivial premises are left as tagged subgoals after the continuation. Optional `[h₁, h₂, …]`
hints supply extra facts or simp lemmas to the discharger.

The renamed form applies `ExecWithin.rename_post` / `Exec.rename_post` and retains the caller's
outside-register frame. Its injectivity proof `hf : f.Injective` may be omitted when `f` is
provably injective from the local context, standard `Fin` embeddings, `Fin.val` arithmetic, or
`decide`. The word `renamed` is not reserved: importers may still use it as an identifier.

Continuation lemmas live in `Call.Specs` and metaprogramming internals live in `Call.Premises` and
`Call.Engine` (loaded via `public meta import` to keep metaprogramming internals out of non-meta
kernel interfaces).

## Main results

* `WP.of_spec`, `WP.Exact.of_spec`: continue from a fixed-time existential routine contract.
* `WP.of_spec'`, `WP.Exact.of_spec'`: witness-preserving variants retaining `ExecWithin` / `Exec`.
* `WP.mono'`, `WP.Exact.mono'`: witness-preserving weakening of `WP` / `WP.Exact`.
* `WP.of_execWithin_eq`, `WP.Exact.of_exec_eq`, `WP.of_execWithin_wit`, `WP.Exact.of_exec_wit`,
  `WP.of_execWithin_and`, `WP.Exact.of_exec_and`: continuations from direct `ExecWithin` / `Exec`
  contracts.
* `ExecWithin.rename_post_of_exec`, `Exec.rename_post_of_exec`: renamed existential views of direct
  executions.
* `wram_call`: consume a proved routine contract without unfolding its program.
-/

public section

namespace Cslib.WordRAM

/-- Apply a fixed-time, direct, or time-indexed routine contract and expose its continuation.
Only bank-view projections are normalized; the callee program remains closed. -/
syntax (name := wramCall) "wram_call " term:max " with" (ppSpace colGt rintroPat)+ : tactic

/-- Direct `wram_call h` without `with` (for bare `ExecWithin` / `Exec` contracts), optional hint
lemmas `[h₁, …]`, and `renamed` bank forms. -/
tactic_extension wramCall

@[tactic_alt wramCall]
syntax (name := wramCallDirect) (priority := low) "wram_call " term:max
  (ppSpace colGt "[" term,* "]")? : tactic

@[tactic_alt wramCall]
syntax (name := wramCallHints) "wram_call " term:max " [" term,* "]" " with"
  (ppSpace colGt rintroPat)+ : tactic

@[tactic_alt wramCall]
syntax (name := wramCallRenamed) "wram_call " term:max &" renamed"
  ppSpace colGt term:max (ppSpace colGt "[" term,* "]")?
  " with" (ppSpace colGt rintroPat)+ : tactic

@[tactic_alt wramCall]
syntax (name := wramCallRenamedAuto) (priority := high) "wram_call " term:max &" renamed"
  (" [" term,* "]")? " with" (ppSpace colGt rintroPat)+ : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| wram_call $h with $pats*) => WramCall.elabCallWith h pats
  | `(tactic| wram_call $h $[[$hints,*]]?) =>
    WramCall.elabCallAuto false h ((hints.map (·.getElems)).getD #[]) none
      m!"wram_call: the direct contract `{h}` does not apply to the current goal \
        (expected `ExecWithin` or `Exec` matching the goal's program)."
  | `(tactic| wram_call $h [$hints,*] with $pats*) =>
    WramCall.elabCallAuto false h hints.getElems (some pats)
      m!"wram_call: the contract `{h}` does not apply to the current goal."
  | `(tactic| wram_call $h renamed $hf $[[$hints,*]]? with $pats*) =>
    WramCall.elabCallRenamed h hf ((hints.map (·.getElems)).getD #[]) pats
  | `(tactic| wram_call $h renamed $[[$hints,*]]? with $pats*) =>
    WramCall.elabCallAuto true h ((hints.map (·.getElems)).getD #[]) (some pats)
      m!"wram_call: could not apply renamed contract `{h}` (could not match `c.rename f` \
        or prove `f.Injective`)."

end Cslib.WordRAM

end
