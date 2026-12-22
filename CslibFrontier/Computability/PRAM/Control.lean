/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Specification
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Synchronous control and storage

## Main results

* `Program.FramedSpec.branch` bounds the guard and selected arm.
* `storeWord_spec` gives a four-step write to one control cell.
-/

public section

namespace Cslib.PRAM

open WordRAM (Fits)

namespace Program.FramedSpec

variable {P M w : ℕ} {rule : WriteRule} {p q : Program P} {before : Memory M w}
  {left : Set (Fin M)} {lp : Usage} {post : Memory M w → Prop}

/-- Only the guard and the selected arm contribute to the cost of a branch. -/
theorem branch {condition : Expr} {test : LocalResult (Word w)} {guard : Usage}
    (evaluated : condition.eval before = some test)
    (charged : (guardUsage M test) ≤ guard)
    (arm : (if test.value.val = 0 then q else p).FramedSpec rule before left lp post) :
    (Program.branch condition p q).FramedSpec rule before left (guard.thenDo lp) post := by
  obtain ⟨out, run, frame, cost, hp⟩ := arm
  exact ⟨_, Program.run_branch evaluated run, frame, Usage.thenDo_mono charged cost, hp⟩

end Program.FramedSpec

variable {M w P : ℕ}

/-- Write a constant to one control cell if a processor is available. -/
def storeWord (address : Fin M) (value : ℕ) : Program P :=
  let block : Block 1 M := ⟨address.val, Nat.succ_le_of_lt address.isLt⟩
  Program.stage (block.write fun _ => .literal value)

/-- A fitting literal reaches its cell in four steps, with all other cells unchanged. -/
theorem storeWord_spec (hP : 1 ≤ P) (a : Fin M) (v : ℕ) (mem : Memory M w)
    (address : Fits w a.val) (fit : Fits w v) (rule : WriteRule) :
    (storeWord a v : Program P).FramedSpec rule mem {a} ⟨4, 4, M + 2⟩ (fun m => (m a).val = v) := by
  let block : Block 1 M := ⟨a.val, Nat.succ_le_of_lt a.isLt⟩
  have cell (i : Fin 1) : block.cell i = a := by
    apply Fin.ext
    change a.val + i.val = a.val
    rw [Fin.fin_one_eq_zero i, Fin.val_zero, Nat.add_zero]
  refine (block.write_spec hP (fun i => by rw [cell]; exact address)
    (fun _ => Evaluates.literal mem fit) rule).mono
    ?_ le_rfl ?_
  · rintro _ ⟨i, rfl⟩
    exact cell i
  · intro m stored
    simpa only [cell] using stored 0

end Cslib.PRAM
