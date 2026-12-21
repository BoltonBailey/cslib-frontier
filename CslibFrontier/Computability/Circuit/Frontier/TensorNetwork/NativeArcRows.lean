/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRecord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native construction of all shrinking arc records

Arc ordinals include the original incidence slot and the full lane. The loop
visits each once and appends its computed bundle key and ordinal to the input
of the stable sort. The graph arrays remain available for subsequent passes.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeArcRows

open WordRAM ShrinkVertexStep

private abbrev cursor : Fin 34 := 0
private abbrev two : Fin 34 := 12
private abbrev one : Fin 34 := 14
private abbrev count : Fin 34 := 15
private abbrev records : Fin 34 := 16
private abbrev ptr : Fin 34 := 17

private def store : Code .exact 34 :=
  ram_exact[ptr ← two * cursor; ptr ← records + ptr; *ptr ← NativeArc.key;
    ptr ← ptr + one; *ptr ← cursor; cursor ← cursor + one]

private def emit : Code .exact 34 := .seq NativeArc.lookup store

/-- Generate all bundle key/source pairs from a single pass over the original arc numbers. -/
def scan : Code .exact 34 := .loop (.lt cursor count) emit

/-- Registers kept fixed across the complete scan. -/
@[expose] def Layout (T : Tables) (j r src base : ℕ) (x : Data 34) : Prop :=
  ∀ h : Fin 34, 0 < h.val → h.val < 17 →
    x.regs h = (NativeArc.initial T j r 0 src base x.mem).regs h

/-- The installed scan layout supplies the native graph query at the current cursor. -/
theorem ready_of_layout {T : Tables} {j r src base i : ℕ} {x : Data 34} (idx : x.regs 0 = i)
    (cfg : Layout T j r src base x) : NativeArc.Ready T j r i x := by
  intro h bound
  by_cases hz : h = 0
  · subst h
    exact idx
  · have pos : 0 < h.val := Nat.pos_of_ne_zero (fun e => hz (Fin.ext e))
    refine (cfg h pos (by omega)).trans ?_
    simp only [NativeArc.initial, ite_eq_right hz, dite_eq_left bound]

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) {T : Tables}

private theorem emit_exec {w base : ℕ} (x : Data 34) (u : Fin (arcCount n j r))
    (idx : x.regs cursor = u.val) (cfg : Layout T j r (arcCount n j r) base x)
    (alloc : T.Allocated n (2 ^ j) base) (graph : T.Holds step x.mem)
    (room : Fits w (base + 2 * arcCount n j r)) :
    ∃ y, ExecWithin w emit x y 48 ∧ y.regs cursor = u.val + 1 ∧
      Layout T j r (arcCount n j r) base y ∧
      y.mem = Function.update (Function.update x.mem (base + 2 * u.val) (step.arcGroup u).val)
        (base + 2 * u.val + 1) u.val := by
  have src := room.of_le (show arcCount n j r ≤ base + 2 * arcCount n j r by omega)
  obtain ⟨b, lookup, mem, key, _⟩ := NativeArc.lookup_exec step u x (ready_of_layout idx cfg) alloc
    (room.of_le (Nat.le_add_right _ _)) graph src
  have kept (h : Fin 34) (hh : h.val < 18 := by decide) := lookup.regs_eq (NativeArc.preserves h hh)
  have arg (h : Fin 34) (lo : 0 < h.val := by decide) (hi : h.val < 17 := by decide) :=
    (kept h (by omega)).trans (cfg h lo hi)
  have cur : b.regs cursor = u.val := (kept cursor).trans idx
  have twoB : b.regs two = 2 := arg two
  have oneB : b.regs one = 1 := arg one
  have baseB : b.regs records = base := arg records
  have lim := u.isLt
  let p := base + 2 * u.val
  let first := ((b.set ptr (2 * u.val)).set ptr p).write p (step.arcGroup u).val
  let y := (first.set ptr (p + 1)).write (p + 1) u.val
  have save : ExecWithin w store b (y.set cursor (u.val + 1)) 6 := by
    apply WP.execWithin
    wram_exec [store, twoB, cur, baseB, key, oneB, room]
    rfl
  refine ⟨_, lookup.seq save, ?_, ?_, ?_⟩
  · rfl
  · intro h lo hi
    have hc : h ≠ cursor := fun eq => by subst h; contradiction
    have hp : h ≠ ptr := fun eq => by subst h; contradiction
    exact (show (y.set cursor (u.val + 1)).regs h = b.regs h by wram_simp [y, first, hc, hp]).trans
      (arg h lo hi)
  · change Function.update (Function.update b.mem _ _) _ _ = _
    rw [mem]

/-- Exactly the records consumed by the physical bundle sort are written in at
most 50 ticks per old arc and two final ticks. All other memory is preserved. -/
theorem scan_exec {w base : ℕ} (x : Data 34) (start : x.regs 0 = 0)
    (cfg : Layout T j r (arcCount n j r) base x) (alloc : T.Allocated n (2 ^ j) base)
    (graph : T.Holds step x.mem) (room : Fits w (base + 2 * arcCount n j r)) :
    let src := arcCount n j r
    ∃ y, ExecWithin w scan x y (50 * src + 2) ∧ y.regs 0 = src ∧
      Realization.HoldsRecords 2 base (rows step.arcGroup) y.mem ∧
      ∀ z, z < base ∨ base + 2 * src ≤ z → y.mem z = x.mem z := by
  apply scanKeyRows cursor count emit step.arcGroup (Layout T j r (arcCount n j r) base) x
    start cfg (fun _ h => h 15 (by decide) (by decide))
  intro v u idx cfg' frame
  exact emit_exec step v u idx cfg' alloc (graph.of_agree alloc frame) room

/-- The concrete graph descriptor starts the scan at zero with no initialized output rows. -/
theorem initial_layout (T : Tables) (j r src base : ℕ) (mem : ℕ → ℕ) :
    Layout T j r src base (NativeArc.initial T j r 0 src base mem) := fun _ _ _ => rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeArcRows
