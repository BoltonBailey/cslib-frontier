/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Symbolic execution of frontier-bounded Word-RAM fragments

`wram_exec bounded [facts]` proves straight-line execution and tracks the address of every load and
store. It accepts both a specified final state and an existential final state with a postcondition.

## Main results

* `Cslib.WordRAM.ExecBounded.exists_of_wp_regOnly`: lift a weakest-precondition proof on a
  register-only program to an existential frontier-bounded execution at an arbitrary address bound
  `L`.
-/

public section

namespace Cslib.WordRAM

/-- Lift a weakest-precondition proof on a register-only program to an existential frontier-bounded
execution at an arbitrary address bound `L`. -/
theorem ExecBounded.exists_of_wp_regOnly {B : Basis} {r w L T : ℕ} {c : Code B r} {x : Data r}
    {P : Data r → Prop} (hc : IsRegOnlyCode c) (h : WP w c x fun y t => t ≤ T ∧ P y) :
    ∃ y : Data r, ExecBounded w L c x y T ∧ P y :=
  let ⟨y, hy, hp⟩ := WP.exists_execWithin h
  ⟨y, ExecBounded.of_execWithin_regOnly hc hy, hp⟩

/-- `wram_exec bounded [...]` executes a straight-line frontier-bounded fragment. Supply register
and memory facts in brackets. Loads and stores produce address bounds. Register-only instructions
use `wram_exec`. A final `simp`, `fits` and `lia` pass reduces the postcondition, cost and any
outstanding bounds. -/
tactic_extension wramExec

@[tactic_alt wramExec]
macro "wram_exec " &"bounded" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    -- For a specified output, make equality with it the postcondition.
    try apply (exists_eq_right (p := Function.swap (ExecBounded _ _ _ _) _)).mp
    eapply Exists.intro
    apply And.intro
    case' left =>
      eapply ExecBounded.mono
      repeat' first | eapply ExecBounded.seq | apply ExecBounded.load | apply ExecBounded.store
                    | exact ExecBoundedExact.skip.within
                    | (apply ExecBounded.of_execWithin_regOnly (by decide)
                       change ExecWithin _ (.op _) _ _ 1
                       wram_exec [$args,*]
                       all_goals try rfl)
    all_goals simp +decide [BinOp.eval, $args,*] <;> first | fits | lia | skip))

end Cslib.WordRAM
