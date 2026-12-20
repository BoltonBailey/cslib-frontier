/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.WP
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.SymbolicExec.Init
public import CslibFrontier.Computability.WordRAM.SymbolicExec.WP
public import CslibFrontier.Tactic.Fits
public import CslibFrontier.Tactic.WramOmega
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Engine

/-!
# Symbolic execution of structured word-RAM code

`Cslib.WordRAM.WP w c x Q` states that the structured program `c` leads from `x` to some data `y`
within some number `T` of instructions such that `Q y T`. It is the weakest-precondition form of
`Cslib.WordRAM.ExecWithin`: its rules run backwards through a program, one instruction at a time,
and hand the rest of the program the data in closed form. A goal `∃ y, ExecWithin w c x y T ∧ P y`
is the special case `WP w c x fun y t => t ≤ T ∧ P y` (`Cslib.WordRAM.WP.exists_execWithin`).
`Cslib.WordRAM.WP.Exact` is the same form of `Cslib.WordRAM.Exec`, for specifications that state
the exact instruction count: `∃ y, Exec w c x y T ∧ P y` is `WP.Exact w c x fun y t => t = T ∧ P y`,
and its rules have the same names and premises.

The tactic `wram_exec` applies these rules along the syntax of the program. It is meant for the
straight-line glue of correctness proofs, between loops and calls of subprograms with their own
specifications: it executes data instructions and conditionals, and stops at a loop, at a random
sample and at a program given by name, leaving the goal `WP w c y Q` with the data `y` reached.
A program named among the hints, as in `wram_exec [program, h₁]`, is executed instead; its callees
stay closed.
`Cslib.WordRAM.WP.of_execWithin` then continues from a specification of `c`, and `wram_exec`
resumes on the remaining program; on a `WP.Exact` goal, `Cslib.WordRAM.WP.Exact.of_exec` continues
from an exact specification. At a loop whose condition holds, `Cslib.WordRAM.WP.loop_iter` continues
into its body, leaving at its end the loop again from the data reached, where an induction
hypothesis applies; `Cslib.WordRAM.WP.Exact.loop_iter` is the same rule for exact counts.

The registers and memory cells an instruction reads are simplified as it executes, with the simp
set `wram_simps`. Reads after `Cslib.WordRAM.Data.set` and `Cslib.WordRAM.Data.write` reduce by
the simplification procedures `Cslib.WordRAM.Data.reduceRegs` and `Cslib.WordRAM.Data.reduceMem`.
The first compares register names by evaluation when they are literals, and otherwise by hypotheses
`j ≠ i`, `j ∉ Set.range f`, `Function.Injective f` and instances of `∀ xs, a ≠ b`, such as
`∀ i j, src i ≠ tmp j` for two renamed banks, or by the discharger on their values, as for
`Fin.castAdd` and names `⟨k + 9, _⟩`; the second asks the discharger whether two addresses are
equal. Memory that is not read at an address, such as an argument of a definition, becomes
`Function.update` (`Cslib.WordRAM.Data.reduceWriteMem`). The given simp lemmas rewrite the values,
so facts such as `x.regs zeroP = 0` replace the registers of the initial data. A conditional takes
the branch its simplified condition decides, by `simp` or by the discharger, and otherwise splits
into both alternatives with the hypothesis `hc`; `wram_exec -split` stops there instead, so that
`Cslib.WordRAM.WP.cut` can join the alternatives before the rest of the program. Side conditions
of instructions (`Fits w v`, a subtrahend at most its minuend, a nonzero divisor) are proved by
`simp` or the discharger; the others remain as goals, after the main goals, tagged `hfit`, `hle`
or `hb`.

Every side condition goes through the same steps (`Cslib.WordRAM.WP.Exec.discharge`): a
proposition without free variables, such as a comparison of register names, is decided by
evaluation and is never passed on when it is false; a hypothesis of the same statement proves it;
only then does the discharger run. By default it is `fits` on a word-size bound, which uses the
`Fits` facts in context, and `omega` on anything else. The search for a hypothesis compares
statements syntactically, because unifying arithmetic with every hypothesis of a long proof costs
more than the discharger.

`wram_simp` simplifies the reads in the postcondition left at the end, and `wram_bounded` proves
that the data reached is word-sized; `Cslib.WordRAM.WP.bounded` assumes this instead at the end of
a program.

Weakest-precondition rules live in `CslibFrontier.Computability.WordRAM.SymbolicExec.WP` and the
metaprogramming engine lives in `CslibFrontier.Computability.WordRAM.SymbolicExec.Engine` (loaded
via `public meta import` to keep metaprogramming internals out of non-meta kernel interfaces).

## Main definitions

* `Cslib.WordRAM.WP`: the weakest-precondition form of `ExecWithin`.
* `Cslib.WordRAM.WP.Exact`: the weakest-precondition form of `Exec`, with exact counts.
* `wram_exec`: symbolic execution of the straight-line parts of structured code.
* `wram_simp`: reads of registers and memory after writes, with the simp set of `wram_exec`.
* `wram_bounded`: word-sizedness of data built by writes.
* `Cslib.WordRAM.Data.reduceRegs`, `Cslib.WordRAM.Data.reduceMem`,
  `Cslib.WordRAM.Data.reduceWriteMem`: simplification procedures reading registers and memory
  after writes; `Cslib.WordRAM.Basis.reduceInterp`, evaluating an operation of a basis.

## Main results

* `Cslib.WordRAM.WP.exists_execWithin`, `Cslib.WordRAM.WP.execWithin`: back to `ExecWithin`.
* `Cslib.WordRAM.WP.seq`, `Cslib.WordRAM.WP.branch_lt`, `Cslib.WordRAM.WP.branch_eq`,
  `Cslib.WordRAM.WP.copy`, `Cslib.WordRAM.WP.load`, `Cslib.WordRAM.WP.store`, …: the rules for
  each construct, with the values read given in closed form.
* `Cslib.WordRAM.WP.cut`: an intermediate assertion, to join the alternatives of a conditional
  before the rest of a program.
* `Cslib.WordRAM.WP.bounded`: the data reached from word-sized data is word-sized.
* `Cslib.WordRAM.WP.name`: a name for the data reached, at a stop.
* `Cslib.WordRAM.WP.loop_iter`, `Cslib.WordRAM.WP.Exact.loop_iter`, `Cslib.WordRAM.WP.loop_exit`,
  `Cslib.WordRAM.WP.Exact.loop_exit`: continuing into the body of a loop whose condition holds, or
  exiting when it fails, at a stop.
* `Cslib.WordRAM.WP.loopUntil_iter`, `Cslib.WordRAM.WP.loopUntil_exit`: continue an until
  loop on a failed test or charge one instruction for a successful exit test.
* `Cslib.WordRAM.WP.Exact.exists_exec`, `Cslib.WordRAM.WP.Exact.exec`: back to `Exec`; the rules
  `Cslib.WordRAM.WP.Exact.seq`, `Cslib.WordRAM.WP.Exact.const`, … are those of `WP`, and
  `Cslib.WordRAM.WP.Exact.toWP` weakens an exact count to a bound.
-/

public section

namespace Cslib.WordRAM

namespace Data

open Lean Meta in
/-- `simp` procedure reading a register after `Data.set` and `Data.write`. Register names that
evaluate to literals are compared directly; others by hypotheses `j ≠ i`, `j ∉ Set.range f`,
`Function.Injective f` and instances of `∀ xs, a ≠ b`, or by the discharger on their values. -/
simproc ↓ [wram_simps] reduceRegs (Data.regs _ _) := WP.Exec.reduceRegsStep

open Lean Meta in
/-- `simp` procedure reading memory after `Data.set` and `Data.write`, deciding whether two
addresses are equal with the discharger. -/
simproc [wram_simps] reduceMem (Data.mem _ _) := WP.Exec.reduceMemStep

open Lean Meta in
/-- `simp` procedure rewriting the memory after `Data.write`, when it is not read at an address, to
`Function.update` (`Data.write_mem`), for instance as the argument of a definition. -/
simproc [wram_simps] reduceWriteMem (Data.mem _) := fun e => do
  let_expr Data.mem r d := e | return .continue
  let_expr Data.write _ x a v := d | return .continue
  let proof := mkAppN (mkConst ``Data.write_mem) #[r, x, a, v]
  let some (_, _, rhs) := (← inferType proof).eq? | return .continue
  return .visit { expr := rhs, proof? := proof }

end Data

attribute [wram_simps] Data.set_regs_self Data.set_regs_of_ne Data.set_mem Data.write_regs
  BinOp.eval BinOp.evalExact fits_zero Nat.add_zero Nat.zero_add Nat.add_sub_cancel
  Nat.add_sub_cancel_left Nat.sub_zero Nat.sub_self Nat.lt_irrefl Nat.not_lt_zero Nat.zero_lt_succ
  Nat.add_one_ne_zero not_true_eq_false not_false_eq_true and_self and_true true_and

open Lean Meta in
/-- `simp` procedure evaluating an operation `B.interp w f vals` of a basis given by a definition,
such as `Basis.additive`, when it unfolds to a value `some v` (`WP.alu`). -/
dsimproc ↓ [wram_simps] Basis.reduceInterp (Basis.interp _ _ _ _) := fun e => do
  let_expr Basis.interp _ _ _ _ := e | return .continue
  let e ← whnfD e
  return if e.isAppOfArity ``Option.some 2 then .visit e else .continue

/- The arguments `![i, j]` of a binary operation, for `WP.alu`. -/
attribute [wram_simps] Matrix.cons_val_zero Matrix.cons_val_one

/-- `wram_exec` symbolically executes structured word-RAM code (`Cslib.WordRAM.Code`) on a goal
`∃ y, ExecWithin w c x y T ∧ P y`, `ExecWithin w c x y T` or `Cslib.WordRAM.WP w c x Q`. It runs
the data instructions and conditionals of `c` in order, with the data in closed form, until the
end of the program, where `t ≤ T ∧ P y` (respectively `t ≤ T ∧ y' = y`, or `Q y t`) remains for
the data `y` and instruction count `t` reached; a leading bound `t ≤ T` is closed by `omega` when
it can. It stops at a loop, a random sample or a program given by name, leaving `WP w c' y Q'`:
continue with `refine WP.of_execWithin h ?_` from a specification `h` of `c'`, then `wram_exec`
again. Name a program among the hints to execute it instead.

On the exact-count goals `∃ y, Exec w c x y T ∧ P y`, `Exec w c x y T` and
`Cslib.WordRAM.WP.Exact w c x Q` it works the same way with the rules of `WP.Exact`: the count
`t = T` is closed by `omega` when it can, and `refine WP.Exact.of_exec h ?_` continues from an
exact specification `h` at a stop.

* `wram_exec [h₁, h₂]` adds simp lemmas for the values read, typically the contents of the
  registers of `x`, such as `x.regs zeroP = 0`, and the memory cells it reads. A definition of a
  program among them, as in `wram_exec [program, h₁]`, is unfolded where execution reaches it;
  programs that are not listed stay closed. The hint opens the program in this call only, while
  `unfold program` rewrites the whole goal: a proof in which a later `wram_exec` or `wram_call`
  meets the same program again keeps the `unfold`.
* `wram_exec (disch := tac)` sets the discharger, by default `fits` on a word-size bound and
  `omega` on anything else. It proves side conditions
  (`Fits w v`, `b ≤ a` for an exact subtraction, a nonzero divisor), decides conditions of
  branches, and decides whether two memory addresses are equal. Register names, and side
  conditions without free variables, are decided by evaluation, and a side condition that is a
  hypothesis is proved by it, before `tac` runs. A lemma such as
  `hfit : ∀ v, v ≤ b → Fits w v` among the given lemmas proves fitting conditions with `tac`.

A conditional neither `simp` nor the discharger decides splits into both alternatives, tagged
`pos` and `neg`, with the hypothesis `hc` on the compared values; `wram_exec -split` stops at it
instead, leaving `WP w (.branch …) y Q'`, for instance to join the alternatives with `WP.cut`.
Side conditions that remain are left as goals after the main ones, tagged by the premise they come
from (`hfit`, `hle`, `hb`). -/
syntax (name := wramExec) "wram_exec" Lean.Parser.Tactic.optConfig (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? : tactic

/-- `wram_simp [h₁, h₂]` simplifies reads of registers and memory after `Data.set` and
`Data.write` with the simp set of `wram_exec`, typically in the postcondition `wram_exec` leaves.
`wram_simp (disch := tac)` sets the discharger, by default `fits` on a word-size bound and `omega`
on anything else, and `wram_simp at h` works on hypotheses. -/
syntax (name := wramSimp) "wram_simp" (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic

/-- `wram_bounded` proves `y.Bounded w` for data `y` built by `Data.set` and `Data.write` from data
`x` with a hypothesis `x.Bounded w`. It proves the fitting conditions of values read from `x` and
of those stated by a hypothesis, and leaves those of the other written values as goals. -/
syntax (name := wramBounded) "wram_bounded" : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| wram_bounded) => liftMetaTactic WP.Exec.boundedGoals
  | `(tactic| wram_simp $[$d?:discharger]? $[[$args,*]]? $[$loc?:location]?) => do
    let args := args.map (·.getElems.map (·.raw)) |>.getD #[]
    let autoWram := wram.exec.autoWramOmega.get (← getOptions)
    WP.Exec.withSimpContext (← liftMacroM <| WP.Exec.dischOf d? autoWram) args
      fun ctx simprocs disch =>
        discard <| simpLocation ctx simprocs disch (expandOptLocation (mkOptionalNode loc?))
  | `(tactic| wram_exec $cfg:optConfig $[$d?:discharger]? $[[$args,*]]?) =>
    WP.Exec.runWramExec cfg d? (args.map (·.getElems.map (·.raw)) |>.getD #[])

end Cslib.WordRAM

end
