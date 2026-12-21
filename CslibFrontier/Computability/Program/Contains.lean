/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Assemble

/-!
# Instruction lookup in an assembled block

`Cslib.Program.Contains.fetch` reads an instruction by its offset inside a
contained block, without splitting the block into a prefix and suffix.
-/

public section

namespace Cslib.Program.Contains

/-- Lookup at an in-bounds offset agrees with lookup inside the block. -/
theorem fetch {α : Type*} {program block : List α} {pc : ℕ}
    (h : Contains program pc block) (i : ℕ) (hi : i < block.length := by simp) :
    program[pc + i]? = block[i]? := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

end Cslib.Program.Contains
