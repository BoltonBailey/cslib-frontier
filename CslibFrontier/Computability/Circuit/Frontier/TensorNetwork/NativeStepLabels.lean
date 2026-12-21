/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryForbiddenRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeFreeLabel

/-!
# Native labels of a selected shrinking summand

The color sweep writes exactly the masks used by the chosen geometry. Each
tag visit reads a row of forbidden words and returns that geometry's offset,
with the numeric order on binary tags.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open BitString (zmodEquivFin)
open WordRAM ForbiddenRows

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The native base sweep fills the actual mask indices read by the selected placement. -/
theorem nativeColors_exec (slots : Fin (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))) ≃
    (Fin (2 ^ j) ⊕ Fin (2 ^ j))) (arrays : NativeBaseColors.Arrays) {w : ℕ}
    (space : NativeBaseColors.Space arrays n (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))) w)
    (mem : ℕ → ℕ) (table : NativeBaseColors.Holds (incidences A.base) slots arrays mem) :
    let d := Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))
    ∃ y, ExecWithin w (NativeBaseColors.code d) (NativeBaseColors.initial arrays n d mem) y
        (n * (8 * d + (6 * d + 4) * (d + 1) + 12) + 2) ∧
      (∀ v, y.mem (arrays.colors + v.val) = (step.geometry.color v).val) ∧
      ∀ z, (z < arrays.colors ∨ arrays.colors + n ≤ z) →
        (z < arrays.scratch ∨ arrays.scratch + d ≤ z) → y.mem z = mem z := by
  rw [step.canonical]
  exact NativeBaseColors.exec (incidences A.base) slots space mem table

/-- A completed scratch row from the graph and earlier offsets suffices to recover the next
offset. The search may encounter duplicates and does not need the current or later offsets. -/
theorem nativeOffsetVisit_exec {w base : ℕ} {T : Arrays} {mem : ℕ → ℕ}
    (v : Fin n) (x : Data 7) (address : x.regs 0 = base)
    (room : Fits w (base + length (2 ^ j))) (size : Fits w (2 ^ tagBits (2 ^ j)))
    (graph : Graph A T mem)
    (earlier : ∀ u : Fin n, u < v → mem (T.offsets + u.val) =
      (zmodEquivFin _ (step.geometry.offset u)).val)
    (stored : ∀ h : Fin (length (2 ^ j)),
      x.mem (base + h.val) = entryWord T j mem v.val ((numbering _).symm h)) :
    let k := tagBits (2 ^ j)
    let len := length (2 ^ j)
    ∃ y, ExecWithin w (NativeFreeLabel.code (2 ^ k) len) x y ((6 * len + 4) * 2 ^ k + 3) ∧
      y.mem = x.mem ∧
        y.regs NativeFreeLabel.result = (zmodEquivFin k (step.geometry.offset v)).val := by
  intro k len
  have labels : step.geometry.offset = baseOffset A.base A.tagShift (tagBits_capacity _) := by
    rw [step.canonical]
    rfl
  rw [labels] at earlier ⊢
  let := tagWordOrder k
  apply NativeFreeLabel.visit_exec (tagWordOrderIso k) (fun _ => 0)
    (tagForbidden (incidences A.base) (incidenceShift A.base A.tagShift) (localShift A.tagShift))
    (tagForbidden_card _ _ _ (baseOffset_capacity (tagBits_capacity _))) v x address room size
  intro t
  apply (ForbiddenRows.mem_iff _ graph v earlier t).trans
  simp only [← stored, Fin.exists_iff, exists_prop]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
