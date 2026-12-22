/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory

/-!
# A window of local clock checks on the butterfly

The initial value overrides the predecessor carry at the first active row.
The theorem `checks_iff` recovers the chronological transitions across all lanes.
Rows of the prefix and the padding impose no constraints.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers

variable {h low t : ℕ} {α : Type*}

/-- The public physical address of tick j following the initialization prefix. -/
def position (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (j : Fin t) :
    Fin (2 ^ (h + low)) := ⟨pre + j.val, by omega⟩

/-- Each offset inside the clock checks its current word and the preceding one.
The initial word is fixed even when a nonempty prefix precedes tick zero. -/
def checks (pre : ℕ) (start : α)
    (step : Fin t → α → α → Prop)
    (l : Lane h) (v : Offset low → α) (edge : Option α) : Prop :=
  ∀ o, let i := (Batcher.row l o).val
    if hi : pre ≤ i ∧ i < pre + t then
      step ⟨i - pre, by omega⟩ (if i = pre then start else (Memory.nearby v edge o).getD start)
        (v o)
    else True

/-- The local windows and cross-bucket carries test precisely the chronological
transitions at the prescribed clock, including the empty window. -/
theorem checks_iff (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (start : α)
    (step : Fin t → α → α → Prop)
    (v : Fin (2 ^ (h + low)) → α) :
    (∀ l, checks pre start step l (fun o => v (Batcher.row l o))
      (if 0 < l.val then some (v (Batcher.row (Neighbors.previous l) (Neighbors.last low)))
       else none)) ↔
      ∀ j, step j (if _hj : j.val = 0 then start else v (position pre cap ⟨j.val - 1, by omega⟩))
        (v (position pre cap j)) := by
  have global (i : Fin (2 ^ (h + low))) (hi : pre ≤ i.val ∧ i.val < pre + t) :
      (if i.val = pre then start else (Memory.before v i).getD start) =
        (if hz : i.val - pre = 0 then start else
          v (position pre cap ⟨i.val - pre - 1, by omega⟩)) := by
    by_cases he : i.val = pre
    · simp [he]
    · have hp : 0 < i.val := by omega
      have hn : i.val - pre ≠ 0 := by omega
      simp only [he, hn, Memory.before, hp, ↓reduceIte, ↓reduceDIte, Option.getD_some]
      exact congrArg v (Fin.ext (show i.val - 1 = pre + (i.val - pre - 1) by omega))
  constructor
  · intro all j
    let i := position pre cap j
    let loc := Batcher.coordinates h low i
    have eqrow : Batcher.row loc.1 loc.2 = i := (Batcher.coordinates h low).symm_apply_apply i
    have hi : pre ≤ i.val ∧ i.val < pre + t := by
      dsimp [i, position]
      omega
    have hc := all loc.1 loc.2
    simp only [Memory.nearby_row, eqrow, hi, global i hi] at hc
    simpa [i, position] using hc
  · intro all l o
    dsimp only
    rw [Memory.nearby_row, dite_true_right]
    intro hi
    rw [global _ hi]
    convert all ⟨(Batcher.row l o).val - pre, by omega⟩ using 1
    congr 2
    apply Fin.ext
    change _ = pre + (_ - pre)
    omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
