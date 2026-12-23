/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrameLoop
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Loop
import CslibFrontier.Computability.WordRAM.TableRows
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Descriptor tables for bit and guess frames

The fixed verifier stores two words per pin in its static region. The bit
frame and the guess frame interpret the pair differently. Both read the tag
first and the argument second.

## Main results

* `BitFrame.Loop.table_iff` characterizes the memory image of a bit-frame table.
* `GuessFrame.Loop.table_iff` does the same for a randomized guess frame.
-/

public section

namespace Cslib.WordRAM

open Block

private theorem pairs_iff {α : Type*} (f g : α → ℕ) (xs : List α) (mem : ℕ → ℕ) (base : ℕ) :
    HoldsList base (xs.flatMap fun p => [f p, g p]) mem ↔
      ∀ i (hi : i < xs.length), mem (base + 2 * i) = f xs[i] ∧
        mem (base + 2 * i + 1) = g xs[i] := by
  rw [holdsList_flatMap_iff (width := 2) (fun _ _ => rfl)]
  simp only [holdsList_cons_iff, holdsList_nil, and_true]

namespace BitFrame.Loop

/-- Serialize the descriptors in the order visited by the loop. -/
@[expose] def tableWords (pins : List Source) : List ℕ :=
  pins.flatMap fun p => [entryTag p, entryArg p]

/-- The next table starts after two words per pin. -/
theorem tableWords_length (pins : List Source) : (tableWords pins).length = 2 * pins.length := by
  rw [Nat.mul_comm]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl

/-- The loop reads precisely the memory image of the serialized pins. -/
theorem table_iff {pins : List Source} {mem : ℕ → ℕ} {base : ℕ} :
    Table mem base pins ↔ HoldsList base (tableWords pins) mem :=
  (pairs_iff entryTag entryArg pins mem base).symm

end BitFrame.Loop

namespace GuessFrame.Loop

/-- Serialize the descriptors in the order visited by the loop. -/
@[expose] def tableWords (pins : List Pin) : List ℕ :=
  pins.flatMap fun p => [pinTag p, pinArg p]

/-- The next table starts after two words per pin. -/
theorem tableWords_length (pins : List Pin) : (tableWords pins).length = 2 * pins.length := by
  rw [Nat.mul_comm]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl

/-- The loop reads precisely the memory image of the serialized pins. -/
theorem table_iff {pins : List Pin} {mem : ℕ → ℕ} {base : ℕ} :
    Table mem base pins ↔ HoldsList base (tableWords pins) mem :=
  (pairs_iff pinTag pinArg pins mem base).symm

end GuessFrame.Loop

/-- The final two tables of the static region can be installed in one contiguous write. -/
theorem frameTables_iff {pins : List BitFrame.Source} {guesses : List GuessFrame.Pin}
    {mem : ℕ → ℕ} {base : ℕ} :
    HoldsList base (BitFrame.Loop.tableWords pins ++ GuessFrame.Loop.tableWords guesses) mem ↔
      BitFrame.Loop.Table mem base pins ∧
        GuessFrame.Loop.Table mem (base + 2 * pins.length) guesses := by
  rw [holdsList_append_iff, BitFrame.Loop.tableWords_length, BitFrame.Loop.table_iff,
    GuessFrame.Loop.table_iff]

end Cslib.WordRAM
