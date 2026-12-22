/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalRefreshLayout
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmissionForms
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Admission registers at the end of a shrinking history

## Main results

* `terminalAdmissionBank` computes the checker bank of `NativeGraphAdmission.after_shrink`
  from the initial base count, suffix lane count and three public parameters.

The last shrinking arena supplies both input tapes. The checker allocates
its maxima, copy counts and demand table consecutively after them.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression RefreshNumbering TerminalArena

variable {α : Type*} {A : Subsemiring (α → ℕ)}

/-- All 114 registers can be initialized without inspecting the graph, the
candidate array or the intermediate workspaces of the shrinking history. -/
theorem terminalAdmissionBank (p j : ℕ) (js : List ℕ) (B s degree C edges : ℕ)
    (rate : ℚ) (mem : α → ℕ → ℕ) {n r base W raw : α → ℕ}
    (nodes : Word A n) (lanes : Word A fun x => 2 ^ r x) (start : Word A base)
    (limit : Word A W) (payload : Word A raw) :
    let count x := beforeRefresh (j :: js) (n x)
    let T x := (finalArena p (r x) js (n x) j (base x)).refreshArrays
    let copies x := (T x).maxima + count x * 2 ^ r x
    let old x := copies x + count x * 2 ^ r x
    Columns A fun x => (NativeGraphAdmission.initial (T x) (count x) p (r x) B s degree C
      edges (W x) (raw x) (copies x) (old x) rate (mem x)).regs := by
  intro count T copies old
  obtain ⟨h, a⟩ := finalArenaData p j js nodes (nodes.mul lanes) start
  have regions := Word.mul h lanes
  have maxima := Word.add a.routes a.count
  have copyBase := maxima.add regions
  exact admissionBank (T := T) p B s degree C edges rate mem regions lanes
    a.widths a.routes maxima copyBase limit payload (copyBase.add regions)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
