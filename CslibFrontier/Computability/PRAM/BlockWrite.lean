/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Block
public import CslibFrontier.Computability.PRAM.StageSpec

/-!
# Exclusive writes to contiguous blocks

## Main results

`Block.write_spec` bounds a simultaneous assignment from a shared snapshot.
Suppose at least `n` processors are available and each expression takes at most `t` steps
and `r` registers. The stage takes at most `t + 3` steps and `1 + n * (t + 2)` work
with `M + n * (r + 1)` live words.
Only the block changes. Its cells can also occur in the expressions.
-/

public section

namespace Cslib.PRAM

open WordRAM (Fits)

variable {n M w P : ℕ}

/-- Assign one lane to each destination, with excess processors idle.
A smaller pool writes only the first `P` entries. -/
def Block.write (block : Block n M) (value : Fin n → Expr) : Stage P :=
  Stage.prefix P fun i => .store (.literal (block.cell i).val) (value i)

/-- Each lane writes the value of its expression to its own entry. The store
requires a fitting destination address and leaves other cells unchanged.
Computing the address and issuing the store cost two instructions.
The barrier takes one additional step. -/
theorem Block.write_spec (block : Block n M) (lanes : n ≤ P)
    {code : Fin n → Expr} {memory : Memory M w}
    (addresses : ∀ i, Fits w (block.cell i).val)
    {value : Fin n → ℕ} {steps registers : ℕ}
    (eval : ∀ i, Evaluates memory (code i) (value i) steps registers) (rule : WriteRule) :
    (Program.stage (block.write code) : Program P).FramedSpec rule memory (Set.range block.cell)
      ⟨steps + 3, 1 + n * (steps + 2), M + n * (registers + 1)⟩
      (fun m => ∀ i, (m (block.cell i)).val = value i) := by
  choose data read values time live using eval
  let row (i : Fin n) : LocalResult (Option (Write M w)) :=
    ⟨some ⟨block.cell i, (data i).value⟩, 1 + (data i).steps + 1,
      max 1 ((data i).registers + 1)⟩
  have run (i : Fin n) :
      (Lane.store (.literal (block.cell i).val) (code i)).eval memory = some (row i) :=
    Lane.eval_store_of_eval (Expr.eval_literal _ (addresses i)) (read i) (block.cell i).isLt
  have disjoint : Stage.Exclusive row := by
    intro i j a b ha hb eq
    cases ha
    cases hb
    exact block.cell_injective eq
  rw [show steps + 3 = 1 + (steps + 2) by omega]
  unfold Block.write
  refine Stage.prefix_framedSpec lanes row run (fun _ => disjoint) ?_ ?_ ?_ ?_
  · intro i wr h
    cases h
    exact ⟨i, rfl⟩
  · intro i
    change 1 + (data i).steps + 1 ≤ steps + 2
    have := time i
    omega
  · exact fun i => max_le (Nat.succ_pos _) (Nat.succ_le_succ (live i))
  · intro after committed i
    exact (congrArg Subtype.val (committed.written disjoint (p := i) rfl)).trans (values i)

end Cslib.PRAM
