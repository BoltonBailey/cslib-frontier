/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRecord
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Register expressions for the arc record scan

The query uses the first fifteen words except that the caller supplies
the arc index. The scan adds a count and destination above this window.
All other registers start at zero.

## Main results

* `arcBank` computes all 34 registers, including a variable starting arc.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression

variable {α : Type*} {A : Subsemiring (α → ℕ)}

open ShrinkVertexStep

/-- The lookup and scan registers only need the four graph pointers,
the suffix span and the scan parameters. The starting arc may vary. -/
theorem arcBank (j : ℕ) (mem : α → ℕ → ℕ)
    {T : α → Tables} {r start count base : α → ℕ}
    (colors : Word A fun x => (T x).colors) (offsets : Word A fun x => (T x).offsets)
    (targets : Word A fun x => (T x).targets) (shifts : Word A fun x => (T x).shifts)
    (lanes : Word A fun x => 2 ^ r x) (first : Word A start)
    (hc : Word A count) (hb : Word A base) :
    Columns A fun x => (NativeArc.initial (T x) j (r x) (start x)
      (count x) (base x) (mem x)).regs := by
  have span : Word A fun x => 2 ^ shrinkBits j (r x) := by
    simp only [shrinkBits, pow_add]
    exact (Word.literal _).mul ((Word.literal _).mul ((Word.literal _).mul lanes))
  intro i
  dsimp only [NativeArc.initial]
  by_cases zero : i = 0
  · simpa only [ite_eq_left zero] using first
  by_cases small : i.val < 15
  · simp only [ite_eq_right zero, dite_eq_left small]
    have columns {v : α → Fin 15 → ℕ} (h : Columns A v) :
        Word A (fun x => v x ⟨i.val, small⟩) := h _
    apply columns
    repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons
  simp only [ite_eq_right zero, dite_eq_right small]
  by_cases atCount : i = 15
  · simpa only [ite_eq_left atCount] using hc
  by_cases atBase : i = 16
  · simpa only [ite_eq_right atCount, ite_eq_left atBase] using hb
  simpa only [ite_eq_right atCount, ite_eq_right atBase] using (Word.literal (A := A) 0)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
