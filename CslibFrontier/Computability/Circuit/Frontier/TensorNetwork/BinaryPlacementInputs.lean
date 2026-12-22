/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement

/-!
# Memory occupied by shrinking placement tables

Colors and offsets are indexed by base vertex. Targets and lane shifts are indexed by
outgoing dart, with the base vertex first. The four arrays need only lie below a common
limit for their contents to survive writes at or above that limit.

## Main results

* `Tables.Holds.of_agree` transports the four read equations across a preserved prefix.
* `Tables.Allocated.mono` raises the bound when a later pass uses a larger prefix.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open BitString (zmodEquivFin)

/-- Bases of the four input arrays. Entries in the two arc arrays are indexed in
base-major order with one record per outgoing slot. -/
structure Tables where
  /-- Base vertex colors. -/
  colors : ℕ
  /-- Offsets encoded as binary words. -/
  offsets : ℕ
  /-- Destination base vertices. -/
  targets : ℕ
  /-- Lane displacements encoded as binary words. -/
  shifts : ℕ

namespace Tables

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)

/-- The input arrays occupy memory below the given limit. -/
structure Allocated (T : Tables) (n d limit : ℕ) : Prop where
  /-- The base colors lie below the limit. -/
  colors : T.colors + n ≤ limit
  /-- The offset words lie below the limit. -/
  offsets : T.offsets + n ≤ limit
  /-- The target indices lie below the limit. -/
  targets : T.targets + n * d ≤ limit
  /-- The shift words lie below the limit. -/
  shifts : T.shifts + n * d ≤ limit

-- A contiguous allocation ending exactly at the limit, including empty arrays.
private example (n d : ℕ) :
    Allocated ⟨0, n, n + n, n + n + n * d⟩ n d (n + n + n * d + n * d) := by
  constructor <;> dsimp <;> omega

/-- Increasing the memory limit preserves all four allocation bounds. -/
theorem Allocated.mono {T : Tables} {n d lo hi : ℕ} (h : T.Allocated n d lo)
    (le : lo ≤ hi) : T.Allocated n d hi :=
  ⟨h.colors.trans le, h.offsets.trans le, h.targets.trans le, h.shifts.trans le⟩

/-- Physical contents of the four input arrays for the selected shrinking layout. -/
structure Holds (mem : ℕ → ℕ) : Prop where
  /-- Color chosen for this base vertex. -/
  color (x : Fin n) : mem (T.colors + x.val) = (step.geometry.color x).val
  /-- Packed offset of the vertex. -/
  offset (x : Fin n) : mem (T.offsets + x.val) = (zmodEquivFin _ (step.geometry.offset x)).val
  /-- Base vertex at the other end of the outgoing dart. -/
  target (x : Fin n) (i : Fin (2 ^ j)) :
    mem (T.targets + (x.val * 2 ^ j + i.val)) = (A.base (x, i)).1.val
  /-- Packed lane shift of the outgoing dart. -/
  shift (x : Fin n) (i : Fin (2 ^ j)) :
    mem (T.shifts + (x.val * 2 ^ j + i.val)) = (BitString.equivFin _ (A.shift (x, i))).val

/-- The four tables survive any changes at or beyond their allocation limit. -/
theorem Holds.of_agree {T : Tables} {step : ShrinkVertexStep A B} {limit : ℕ} {mem mem' : ℕ → ℕ}
    (tables : T.Holds step mem) (alloc : T.Allocated n (2 ^ j) limit)
    (agree : ∀ a < limit, mem' a = mem a) : T.Holds step mem' := by
  have arc_lt (x : Fin n) (i : Fin (2 ^ j)) : x.val * 2 ^ j + i.val < n * 2 ^ j := by
    simpa only [Nat.mul_comm (2 ^ j)] using Nat.mul_add_lt_mul_of_lt_of_lt x.isLt i.isLt
  have read {base len i : ℕ} (endAt : base + len ≤ limit) (hi : i < len) :
      mem' (base + i) = mem (base + i) :=
    agree _ ((Nat.add_lt_add_left hi _).trans_le endAt)
  constructor
  · intro x
    exact (read alloc.colors x.isLt).trans (tables.color x)
  · intro x
    exact (read alloc.offsets x.isLt).trans (tables.offset x)
  · intro x i
    exact (read alloc.targets (arc_lt x i)).trans (tables.target x i)
  · intro x i
    exact (read alloc.shifts (arc_lt x i)).trans (tables.shift x i)

/-- All placements out of a numbered parent use its canonical geometry. -/
theorem Holds.of_step {n j r out out' : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {B' : Level (n * 2 ^ tagBits (2 ^ j)) out' r}
    {T : Tables} {source : ShrinkVertexStep A B} {mem : ℕ → ℕ}
    (held : T.Holds source mem) (chosen : ShrinkVertexStep A B') : T.Holds chosen mem := by
  have eq := chosen.canonical.trans source.canonical.symm
  exact ⟨fun x => (eq ▸ held.color x), fun x => (eq ▸ held.offset x), held.target, held.shift⟩

end Tables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
