/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWorkspace
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshHandoff
public import CslibFrontier.Computability.WordRAM.LayoutColumns
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Algebra.Ring.Pi

/-!
# Arithmetic closure of refresh addresses and writer registers

The incoming route address and region count determine all allocations.
The indexed writer also reads the two other source addresses and the
number of suffix lanes. Its registers need no access to memory contents.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression RefreshNumbering

variable {α : Type*} {A : Subsemiring (α → ℕ)}

/-- Quantities allocated by the refresh, including the intermediate tapes
needed to initialize the writer. -/
structure RefreshData (work : α → RefreshWorkspace) (arcs : α → ℕ) : Prop where
  /-- Length of each restored tape. -/
  count : Word A arcs
  /-- Start of the width template. -/
  widthTemplate : Word A fun x => (work x).arrays.widths.template
  /-- Start of the route template. -/
  routeTemplate : Word A fun x => (work x).arrays.routes.template
  /-- Scratch array for regional maxima. -/
  maxima : Word A fun x => (work x).maxima
  /-- Regional copy counts. -/
  copies : Word A fun x => (work x).inputs.copies
  /-- Selected headers. -/
  header : Word A fun x => (work x).arrays.widths.header
  /-- Selected payload. -/
  payload : Word A fun x => (work x).arrays.widths.payload
  /-- Restored widths. -/
  width : Word A fun x => (work x).arrays.widths.width
  /-- Restored routes. -/
  route : Word A fun x => (work x).arrays.routes.route
  /-- Base of the following graph. -/
  frontier : Word A fun x => (work x).arrays.routes.route + arcs x

/-- For fixed port, restored degree and edge count, the restored tapes and
first free address depend only on the region count and incoming route address.
Neither the suffix length nor the node count has to be available separately. -/
theorem refreshOutputs
    (p d edges : ℕ) {n suffix routes : α → ℕ} (widths raw : α → ℕ)
    (regions : (fun x => n x * 2 ^ suffix x) ∈ A) (start : routes ∈ A) :
    let work x := workspace (widths x) (routes x) (n x) p (suffix x) d edges (raw x)
    RefreshData (A := A) work (fun x => n x * 2 ^ p * d * 2 ^ suffix x) := by
  intro work
  have literal (k : ℕ) : (fun _ : α => k) ∈ A := natCast_mem A k
  have scaled (k : ℕ) : (fun x => n x * 2 ^ p * k * 2 ^ suffix x) ∈ A := by
    have eq : (fun x => n x * 2 ^ p * k * 2 ^ suffix x) =
        fun x => n x * 2 ^ suffix x * (2 ^ p * k) := by
      funext x
      ac_rfl
    rw [eq]
    exact A.mul_mem regions (literal _)
  have old : (fun x => n x * 2 ^ p * 2 ^ (p + suffix x)) ∈ A := by
    simpa only [pow_add, Nat.mul_assoc] using scaled (2 ^ p)
  have fresh := scaled d
  have wt := A.add_mem start old
  have rt := A.add_mem wt (literal (2 ^ p * d))
  have maxima := A.add_mem rt (literal (2 ^ p * d))
  have copies := A.add_mem maxima regions
  have headers := A.add_mem copies regions
  have payload := A.add_mem headers (A.mul_mem (literal 2) regions)
  have w := A.add_mem payload (A.mul_mem regions (literal (2 ^ p * edges)))
  have r := A.add_mem w fresh
  exact ⟨fresh, wt, rt, maxima, copies, headers, payload, w, r, A.add_mem r fresh⟩

/-- All sixty registers for writing the headers, copying the payload and
restoring the two graph tapes are expressions in the input quantities. -/
theorem indexedWriterBank (p d edges s external : ℕ) (mem : α → ℕ → ℕ)
    {n suffix routes widths raw : α → ℕ}
    (regions : Word A fun x => n x * 2 ^ suffix x) (lanes : Word A fun x => 2 ^ suffix x)
    (width : Word A widths) (start : Word A routes) (indices : Word A raw) :
    let work x := workspace (widths x) (routes x) (n x) p (suffix x) d edges (raw x)
    Columns A fun x => (NativeIndexedPayload.handoffInitial (work x).inputs (work x).arrays
      (n x) p (suffix x) d edges s external (mem x)).regs := by
  obtain ⟨arcs, wt, rt, _, copies, hdr, pay, w, r, _⟩ :=
    refreshOutputs p d edges widths raw regions start
  have size := regions.mul (Word.literal (2 ^ p * edges))
  dsimp only [NativeIndexedPayload.handoffInitial, NativeIndexedPayload.initial,
    NativeSelectedHeaders.initial, NativeHandoff.initial, RefreshNumbering.NativeWidths.initial,
    NativeRoute.initial, Data.banks, workspace]
  refine Columns.append (Columns.append ?_ ?_) (Columns.append ?_ ?_) <;>
    repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
