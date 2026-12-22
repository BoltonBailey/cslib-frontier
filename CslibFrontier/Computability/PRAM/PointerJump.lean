/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Block
public import CslibFrontier.Computability.PRAM.Specification
public import Mathlib.Logic.Function.Iterate
import CslibFrontier.Computability.PRAM.BlockWrite
import CslibFrontier.Computability.PRAM.IndexedRead
import CslibFrontier.Computability.PRAM.Loop

/-!
# Pointer jumping in a block

## Main results

`Block.pointerJump_spec` computes a power of any endofunction on a finite
interval in place. Each stage doubles the number of links traversed.
No acyclicity or fixed point hypothesis is needed.
-/

public section

namespace Cslib.PRAM

variable {n M P w : ℕ}

private def jumpStage (block : Block n M) : Program P :=
  .stage (block.write fun i => .readIndexed block.base (.readAt (block.cell i)))

/-- Replace each pointer by its successor in the same snapshot, `k` times. -/
def Block.pointerJump (block : Block n M) (k : ℕ) : Program P :=
  (jumpStage block).repeat k

/-- Each doubling step uses one lane per entry and three local words per lane. -/
@[expose] def pointerJumpLimit (n M k : ℕ) : Usage :=
  ⟨k * 8, k * (1 + n * 7), M + n * 3⟩

/-- After `k` steps, each entry stores the result of following `2 ^ k` original links. -/
theorem Block.pointerJump_spec (block : Block n M) (lanes : n ≤ P)
    (memory : Memory M w) (width : M ≤ 2 ^ w) (parent : Fin n → Fin n)
    (reads : ∀ v, (memory (block.cell v)).val = (parent v).val) (rule : WriteRule) (k : ℕ) :
    (block.pointerJump k : Program P).FramedSpec rule memory (Set.range block.cell)
      (pointerJumpLimit n M k)
      (fun m => ∀ v, (m (block.cell v)).val = (parent^[2 ^ k] v).val) := by
  let State (i : ℕ) (snapshot : Memory M w) :=
    ∀ v, (snapshot (block.cell v)).val = (parent^[2 ^ i] v).val
  have start : State 0 memory := by simpa [State] using reads
  have step (i : ℕ) (snapshot : Memory M w) (state : State i snapshot) :
      (jumpStage block : Program P).FramedSpec rule snapshot (Set.range block.cell)
        ⟨8, 1 + n * 7, M + n * 3⟩ (State (i + 1)) := by
    have read (v : Fin n) := (Evaluates.readAt snapshot (block.cell v)
      (Fin.val_lt_of_le _ width)).readIndexed
      (base := block.base) (addr := block.cell (parent^[2 ^ i] v))
      (congrArg (block.base + ·) (state v).symm) (Fin.val_lt_of_le _ width)
    refine (block.write_spec lanes (fun _ => Fin.val_lt_of_le _ width) read rule).map ?_
    intro after stored v
    rw [pow_succ, Nat.mul_two, Function.iterate_add_apply]
    exact (stored v).trans (state _)
  simpa [pointerJump, pointerJumpLimit, State, max_eq_right (Nat.le_add_right _ _)] using
    Program.FramedSpec.repeat (State := State) start step k

end Cslib.PRAM
