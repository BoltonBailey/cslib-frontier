/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition
import CslibFrontier.Computability.WordRAM.LayoutCountedPhase

/-!
# Writing a linked decision row

The visit driver stores the remaining depth in register one. Before a linked
write it decrements that register. The graph and workspace cursors advance at
the original depth while the output bank keeps the decremented count.

## Main results

* `write_linked` compiles the row expressions together with the visit transition
  in a shared scratch bank. The output bounds suffice for the decrement.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit

open WordRAM LayoutExpression

private theorem inputs_remaining (s : State) : inputs s 1 = s.remaining := rfl

/-- Compile a linked visit with a row of the given stride. The state `s` describes
the inputs after decrement, so the machine enters with one more visit remaining. -/
theorem write_linked (p j link edges factor stride : ℕ) (js : List ℕ)
    (row : State → Fin stride → ℕ) (forms : Bank inputs row) :
    let next := fun s => inputs (advance p j link edges factor stride js s (s.remaining + 1))
    ∃ need ticks : ℕ, ∀ extra ≥ need, ∃ prog : Code .exact ((14 + extra) + 2),
      ∀ s (x : Data ((14 + extra) + 2)) w,
        (∀ i : Fin 14, x.regs ((i.castAdd extra).castAdd 2) =
          inputs s i + if i = 1 then 1 else 0) →
        x.regs (Fin.natAdd (14 + extra) 1) = 1 →
        (∀ i, Fits w (next s i)) → (∀ i, Fits w (row s i)) → Fits w (s.address + stride) →
        ∃ y, ExecWithin w prog x y ticks ∧
          y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (row s)).getD · 0) s.address stride ∧
          (∀ i : Fin 14, y.regs ((i.castAdd extra).castAdd 2) = next s i) ∧
          ∀ i : Fin 2, y.regs (Fin.natAdd (14 + extra) i) =
            x.regs (Fin.natAdd (14 + extra) i) := by
  intro next
  have depth : Scalar inputs (fun s => s.remaining + 1) :=
    (Scalar.input (env := inputs) 1).add (Scalar.literal 1)
  obtain ⟨need, ticks, run⟩ := forms.write_counted (dst := State.address) (Scalar.input 12) 1 true
    (advanceBank p j link edges factor stride js depth)
  refine ⟨need, ticks, fun extra room => ?_⟩
  obtain ⟨prog, exec⟩ := run extra room
  refine ⟨prog, fun s x w words unit outputs => ?_⟩
  have count : inputs s 1 = next s 1 := by
    unfold next
    rw [inputs_remaining, inputs_remaining]
    rfl
  exact exec s x w words (fun _ => unit) (fun _ => count.symm ▸ outputs 1) outputs

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit
