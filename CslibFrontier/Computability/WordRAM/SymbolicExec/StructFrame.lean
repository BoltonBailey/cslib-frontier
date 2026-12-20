/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.MemoryView
public import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
public import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame.Engine

/-!
# Mixed-record frame transport tactic

Word-RAM proofs routinely package persistent state predicates as a `Prop`-valued `structure`
or conjunction definition mixing register equations, memory equations, `Block.Realizes` /
`Block.HoldsList` views, quantified cell invariants, and state-independent bounds. `struct_frame`
pairs each leaf field of the goal `S … z` 1-to-1 with the matching field of `h : S … y` and closes
register, memory, view, and invariant fields via `regs_frame`, `mem_frame`, `ram_keep`, and
`wram_simp`.

Metaprogramming internals live in `StructFrame.Engine` (loaded via `public meta import` to keep
internals out of non-meta kernel interfaces).

## Main definitions

* `struct_frame`: the tactic (`struct_frame` or `struct_frame h`).
-/

public section

namespace Cslib.WordRAM

/-- `struct_frame` transports a `Prop`-valued `structure` or conjunction predicate from a prior
state hypothesis `h : S … y` to the goal `S … z` by pairing fields 1-to-1:

* unchanged (`isDefEq`) and `rfl` fields (`Nodup`, `Fits`, bounds, self-frames) close immediately;
* register equations transfer through `regs_frame`, `wram_simp`, or `z.regs = y.regs`;
* `Block.Realizes`, `Block.HoldsList`, and `HeapAssertion.holds` transfer through `mem_frame` and
  `ram_keep` against `Data.write` updates, `Modifies`, `Set.EqOn`, or quantified memory frames;
* memory equations and quantified invariants (including transparent wrappers such as `PartialAt`
  and nested reads `s k = some (z.mem a)`) transfer through `mem_frame` (`MemFrame.tryProve`),
  checking arithmetic side conditions with `omega`, `decide`, and silent `@[wram_arith]` unfolding.

With no argument, `struct_frame` uses the most recent hypothesis with the same head constant as
the goal. Any field that cannot be discharged automatically is left as a focused subgoal with a
local `hprev` hypothesis holding the corresponding field of `h`. -/
syntax (name := structFrame) "struct_frame" (ppSpace term:max)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| struct_frame $[$h?]?) => StructFrame.elabStructFrame h?

end Cslib.WordRAM

end
