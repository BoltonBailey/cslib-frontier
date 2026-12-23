/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead

/-!
# Read neighboring sorted payloads from the butterfly ports

The terminal row carries a chronological prefix followed by a sort key and the
memory fields. The first row in a noninitial lane gets its predecessor from
the incoming carry. Only the first global row lacks a predecessor.

## Main definitions

* `layout` uses the chronological address selector over the entire sorted grid.
* `payload` and `previous` select the current and optional preceding memory event.
* `previousRead` selects the current event as a safe fallback for an unconditional read.

## Main results

* `previous_eq` relates the presence flag and the fallback to the optional event.
* `images` locates both payloads in the physical port buffers.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryGeometry

open Layers Clock

/-- Sorted order covers every terminal row, independent of the chronological window. -/
@[expose] def layout {h : ℕ} (v : Position h) (low r k w base : ℕ) :
    Chronological.Layout :=
  let L := Chronological.physical v low r k w base 0 0 0
  { L with start := L.terminal, stop := 2 ^ (h + low) }

/-- A sorted terminal row begins after the chronological prefix of the same physical row. -/
@[expose] noncomputable def terminal {h low r k w : ℕ} (v : Position h)
    (out : Bool → Port h low r k w → Bool) (o : Offset low) : BitString (memoryWidth h low w) :=
  let mask := Neighbors.mask (physicalSchedule h low r k w)
  let exit := Butterfly.selected mask v.1 out
  fun i => exit (.inl (Fin.last ((h + low) * (h + low)), o, Fin.natAdd (tickWidth r k w) i))

/-- The same carry selected by the network supplies the optional preceding sorted row. -/
@[expose] noncomputable def edge {h low r k w : ℕ} (v : Position h)
    (inc : Bool → Port h low r k w → Bool) : Option (BitString (memoryWidth h low w)) :=
  let mask := Neighbors.mask (physicalSchedule h low r k w)
  let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
  (Neighbors.predecessor v.2 enter).map (· ∘ Fin.natAdd (tickWidth r k w))

/-- Count the chronological prefix and the sorting key before the payload fields. -/
@[expose] def skip (h low r k w : ℕ) : ℕ := tickWidth r k w + (w + 1 + (h + low))

/-- The current payload, in the exact bit layout of the sorted-memory predicate. -/
@[expose] noncomputable def payload {h low r k w : ℕ} (v : Position h)
    (out : Bool → Port h low r k w → Bool) (o : Offset low) : BitString (Memory.fields (w + 1) w) :=
  Memory.payload (h + low) (w + 1) w (terminal v out o)

/-- The optional preceding payload in the physical bucket or its incoming carry. -/
@[expose] noncomputable def previous {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Port h low r k w → Bool) (o : Offset low) :
    Option (BitString (Memory.fields (w + 1) w)) :=
  Memory.nearby (payload v out)
    ((edge v inc).map (Memory.payload (h + low) (w + 1) w)) o

/-- A predecessor exists exactly when the lane or its offset is positive. -/
@[expose] def present {h low : ℕ} (v : Position h) (o : Offset low) : Bool :=
  decide (0 < v.2.val ∨ 0 < o.val)

/-- The word selected for the unused preceding-field reader is the current payload. -/
@[expose] noncomputable def previousRead {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Port h low r k w → Bool) (o : Offset low) :
    BitString (Memory.fields (w + 1) w) :=
  (previous v out inc o).getD (payload v out o)

/-- The optional predecessor read agrees with the flag and physical fallback. -/
theorem previous_eq {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Port h low r k w → Bool) (o : Offset low) :
    previous v out inc o = if present v o then some (previousRead v out inc o) else none := by
  unfold previousRead previous present Memory.nearby
  by_cases off : 0 < o.val <;> by_cases lane : 0 < v.2.val <;>
    simp [off, lane, edge, Neighbors.predecessor]

/-- Read the current and preceding payload cells directly from the selected physical ports. -/
theorem images {h low r k w base : ℕ} (v : Position h) (mem : ℕ → ℕ)
    (out inc : Bool → Port h low r k w → Bool) :
    let L := layout v low r k w base
    let P := RelayScan.physical v.1 low L.stride base
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    ∀ o : Offset low,
      (∀ j : Fin (Memory.fields (w + 1) w),
        mem (L.current o.val + skip h low r k w + j.val) = (payload v out o j).toNat) ∧
      (∀ j : Fin (Memory.fields (w + 1) w),
        mem (L.previous o.val + skip h low r k w + j.val) =
          (previousRead v out inc o j).toNat) := by
  intro L P ho hi o
  let C := Chronological.physical v low r k w base 0 0 0
  have cur (s : Offset low) (j : Fin (Memory.fields (w + 1) w)) :
      mem (L.current s.val + skip h low r k w + j.val) = (payload v out s j).toNat := by
    let idx : Fin C.stride := Fin.natAdd (tickWidth r k w)
      (Fin.natAdd (w + 1 + (h + low)) j)
    have h := Chronological.current_read (base := base) v 0 0 0 mem out ho s idx
    simpa only [L, layout, Chronological.Layout.current, C, payload, terminal, Memory.payload,
      Function.comp_apply, idx, skip, Fin.val_natAdd, Nat.add_assoc] using h
  refine ⟨cur o, ?_⟩
  intro j
  by_cases off : 0 < o.val
  · let p : Offset low := ⟨o.val - 1, by have := o.isLt; omega⟩
    have hNonzero : L.origin + o.val ≠ 0 := by omega
    have hBefore : L.previous o.val = L.current p.val := by
      change (if L.origin + o.val = 0 then _ else if o.val = 0 then _ else
        L.current o.val - L.stride) = _
      rw [ite_eq_right hNonzero, ite_eq_right (Nat.ne_of_gt off)]
      have he : o.val = p.val + 1 := by dsimp only [p]; omega
      conv_lhs => rw [Chronological.Layout.current, he, Nat.succ_mul, ← Nat.add_assoc,
        Nat.add_sub_cancel]
      rfl
    rw [hBefore]
    simpa only [previousRead, previous, Memory.nearby, off, dite_eq_left,
      Option.getD_some, p] using cur p j
  · have offZero : o.val = 0 := by omega
    by_cases lane : 0 < v.2.val
    · have hNonzero : L.origin + o.val ≠ 0 := by
        change 2 ^ low * v.2.val + o.val ≠ 0
        exact Nat.ne_of_gt ((Nat.mul_pos (Nat.two_pow_pos low) lane).trans_le (Nat.le_add_right ..))
      have hBefore : L.previous o.val = C.edge := by
        change (if L.origin + o.val = 0 then _ else if o.val = 0 then C.edge else _) = _
        rw [ite_eq_right hNonzero, ite_eq_left offZero]
      let idx : Fin C.stride := Fin.natAdd (tickWidth r k w)
        (Fin.natAdd (w + 1 + (h + low)) j)
      have h := Chronological.edge_read (base := base) v lane 0 0 0 mem inc hi idx
      rw [hBefore]
      simpa only [previousRead, previous, edge, Memory.nearby, Memory.payload, off, lane,
        Neighbors.predecessor, ↓reduceDIte, Option.map_some, Option.getD_some,
        Function.comp_apply, idx, skip, Fin.val_natAdd, Nat.add_assoc] using h
    · have laneZero : v.2.val = 0 := by omega
      have hZero : L.origin + o.val = 0 := by
        change 2 ^ low * v.2.val + o.val = 0
        simp only [laneZero, offZero, Nat.mul_zero, Nat.add_zero]
      have hBefore : L.previous o.val = L.current o.val := by
        change (if L.origin + o.val = 0 then L.terminal else _) =
          L.terminal + o.val * L.stride
        rw [ite_eq_left hZero, offZero, Nat.zero_mul, Nat.add_zero]
      rw [hBefore]
      simpa only [previousRead, previous, edge, Memory.nearby, off, lane,
        Neighbors.predecessor, ↓reduceDIte, Option.map_none, Option.getD_none] using cur o j

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryGeometry
