/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkedWorkspace
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalForms

/-!
# Public addresses across a complete block

## Main results

* `linkedData` computes the next base count, refresh addresses, graph
  pointers and first free address after a nonempty shrinking history.

The arithmetic uses the initial base count and the volume in suffix
lanes separately. The suffix lane count itself need not be available.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression TerminalArena ForbiddenRows NativeNextLabels

variable {α : Type*} {A : Subsemiring (α → ℕ)}

/-- The raw tape address is unrestricted because it does not affect the allocation.
The graph starts immediately after the restored routes. -/
theorem linkedData (p j next edges : ℕ) (js : List ℕ) (raw : α → ℕ)
    {n r base : α → ℕ} (nodes : Word A n) (volume : Word A fun x => n x * 2 ^ r x)
    (start : Word A base) :
    let a x := finalArena p (r x) js (n x) j (base x)
    let mid x := beforeRefresh (j :: js) (n x)
    let work x := workspace (a x).widths (a x).routes (mid x) p (r x) (2 ^ next) edges (raw x)
    let count x := mid x * 2 ^ p
    let darts x := count x * 2 ^ next
    let arcs x := darts x * 2 ^ r x
    let graph x := NativeChildGraph.rawGraph ((work x).arrays.routes.route + arcs x) (darts x)
    let labels x := (graph x).inverse + darts x
    Word A count ∧ RefreshData (A := A) work arcs ∧
      GraphData (A := A) (fun x => (output (graph x) (count x) next (labels x)).toTables) ∧
      Word A (fun x => linkedBase p (r x) js (n x) j next edges (base x)) := by
  intro a mid work count darts arcs graph labels
  obtain ⟨middle, arena⟩ := finalArenaData p j js nodes volume start
  have regions : Word A fun x => mid x * 2 ^ r x := by
    have eq : (fun x => mid x * 2 ^ r x) = fun x =>
        n x * 2 ^ r x * beforeRefresh (j :: js) 1 := by
      funext x
      have scale := beforeRefresh_scale (j :: js) (n x) 1
      rw [Nat.mul_one] at scale
      exact (congrArg (· * 2 ^ r x) scale).trans (Nat.mul_right_comm ..)
    rw [eq]
    exact volume.mul (Word.literal _)
  have refreshed := refreshOutputs p (2 ^ next) edges (fun x => (a x).widths) raw
    regions arena.routes
  have size := Word.mul middle (Word.literal (2 ^ p))
  exact ⟨size, refreshed, graphData next size refreshed.frontier⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
