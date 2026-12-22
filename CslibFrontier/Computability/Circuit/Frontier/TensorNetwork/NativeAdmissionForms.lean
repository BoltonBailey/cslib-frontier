/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshGraphAdmission
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Register expressions for the refresh admission machine

## Main results

* `shapeBank` gives the registers used both to check and to write a refresh.
* `admissionBank` includes demand construction and the indexed decoder.

The region count and the number of suffix lanes suffice. There is no division
to recover the base count and no logarithm to recover the suffix length.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression RefreshNumbering PortRefresh BundlePlan

variable {α : Type*} {A : Subsemiring (α → ℕ)} {T : α → NativeRegionScan.Arrays}
  {n r copies : α → ℕ}

private theorem arcCount (p : ℕ) (regions : Word A fun x => n x * 2 ^ r x) :
    Word A fun x => n x * 2 ^ p * 2 ^ (p + r x) := by
  have eq : (fun x => n x * 2 ^ p * 2 ^ (p + r x)) =
      fun x => n x * 2 ^ r x * (2 ^ p * 2 ^ p) := by
    funext x
    rw [pow_add]
    ac_rfl
  rw [eq]
  exact regions.mul (Word.literal _)

/-- The common shape pass uses the two input arrays and the two scratch arrays. -/
theorem shapeBank (p B s : ℕ) (mem : α → ℕ → ℕ)
    (regions : Word A fun x => n x * 2 ^ r x) (lanes : Word A fun x => 2 ^ r x)
    (width : Word A fun x => (T x).width) (route : Word A fun x => (T x).route)
    (maxima : Word A fun x => (T x).maxima) (copyBase : Word A copies) :
    Columns A fun x => (NativeShape.initial (T x) (copies x) (n x) p (r x) B s (mem x)).regs := by
  have arcs := arcCount p regions
  have stop := maxima.add regions
  dsimp only [NativeShape.initial, Data.banks, ClearExact.input, NativeRegionScan.initial,
    NativeGridCopies.initial]
  refine Columns.append (Columns.append ?_ ?_) ?_ <;>
    repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons

/-- Add the demand table and admission loop. The width cap and addresses
may vary with the input, while the program and its port parameters stay fixed. -/
theorem admissionBank (p B s degree C edges : ℕ) (rate : ℚ) (mem : α → ℕ → ℕ)
    {W raw old : α → ℕ}
    (regions : Word A fun x => n x * 2 ^ r x) (lanes : Word A fun x => 2 ^ r x)
    (width : Word A fun x => (T x).width) (route : Word A fun x => (T x).route)
    (maxima : Word A fun x => (T x).maxima) (copyBase : Word A copies)
    (limit : Word A W) (payload : Word A raw) (demands : Word A old) :
    Columns A fun x => (NativeGraphAdmission.initial (T x) (n x) p (r x) B s degree C edges
      (W x) (raw x) (copies x) (old x) rate (mem x)).regs := by
  have arcs := arcCount p regions
  have entries := (Word.literal 2).mul arcs
  dsimp only [NativeGraphAdmission.initial, Data.banks]
  refine Columns.append (Columns.append
    (shapeBank p B s mem regions lanes width route maxima copyBase) ?_) ?_
  · dsimp only [NativeDemandTable.initial]
    repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons
  · simp only [NativeAdmissionLoop.initial, NativeAdmissionLoop.Layout.row,
      NativeTableAdmission.initial, NativeRegionAdmission.initial, NativeScore.initial,
      NativeRefreshDecoder.layout, Nat.zero_mul, Nat.add_zero]
    repeat' first
      | apply Word.literal
      | assumption
      | apply Columns.constant
      | apply Columns.append
      | apply Columns.cons

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
