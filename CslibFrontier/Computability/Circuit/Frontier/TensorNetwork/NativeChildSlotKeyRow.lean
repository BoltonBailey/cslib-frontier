/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSlotComparison
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotRecord
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Read the actual scratch-row inputs to the compact comparison

Given `Ready`, the stored row prefix and motif descriptors, and word bounds for the
addresses and key, `exec` shows that `code` leaves memory intact and puts the comparison
key in `result` within 28 steps.

A retained slot uses four scratch fields and the CD dart word of its motif's
descriptor. A padding slot uses its source position directly from the scratch
row. The endpoint is supplied by the fixed-stride gather.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSlotKeyRow

open Cslib.WordRAM ShrinkVertexStep Geometry SixPartyLayout

private abbrev low : Fin 16 → Fin 23 := Fin.castAdd 7
private abbrev kind : Fin 23 := 0
private abbrev source : Fin 23 := 1
private abbrev column : Fin 23 := 3
private abbrev index : Fin 23 := 4
private abbrev zero : Fin 23 := 11
private abbrev rowAddr : Fin 23 := 16
private abbrev descAddr : Fin 23 := 17
private abbrev one : Fin 23 := 18
private abbrev two : Fin 23 := 19
private abbrev three : Fin 23 := 20
private abbrev four : Fin 23 := 21
private abbrev ptr : Fin 23 := 22

/-- The compact comparison key in the row reader's register bank. -/
abbrev result : Fin 23 := Fin.castAdd 7 NativeChildSlotComparison.score

private def fields : Code .exact 23 := ram_exact[
  kind ← *rowAddr; ptr ← rowAddr + one; source ← *ptr; ptr ← rowAddr + two; column ← *ptr;
  ptr ← rowAddr + three; index ← *ptr]

private def cdSource : Code .exact 23 := ram_exact[
  if kind = zero then [
    ptr ← source * four; ptr ← ptr + two; ptr ← descAddr + ptr; source ← *ptr
  ] else [source ← source]]

/-- Load one scratch row and compute its normalized key without changing memory. -/
def code : Code .exact 23 := .seq fields
  (.seq cdSource (NativeChildSlotComparison.code.rename low))

/-- The row reader preserves the comparison parameters and descriptor configuration. -/
theorem preserves (k : Fin 23) (hk : 5 ≤ k.val ∧ k.val < 12 ∨ 17 ≤ k.val ∧ k.val < 22) :
    code.Preserves k := by
  have keep : (fields.seq cdSource).Preserves k :=
    Code.preserves_of_preservesAllPred
      (P := fun i => 5 ≤ i.val ∧ i.val < 12 ∨ 17 ≤ i.val ∧ i.val < 22) (by decide) k hk
  refine ⟨keep.1, keep.2, Code.preserves_rename_of_forall ?_⟩
  rintro i rfl
  exact NativeChildSlotComparison.preserves i (by simp only [low, Fin.val_castAdd] at hk; omega)

/-- Register image before following the slot row and its optional CD descriptor. -/
@[expose] def initial (n j r out endpoint row descriptors : ℕ) (mem : ℕ → ℕ) : Data 23 :=
  let comparison := NativeChildSlotComparison.initial n j r out 0 0 endpoint 0 0 mem
  ⟨Fin.append comparison.regs ![row, descriptors, 1, 2, 3, 4, 0], mem⟩

/-- The slot address, descriptor base and selected endpoint are set before the query. -/
@[expose] def Ready (n j r out endpoint row descriptors : ℕ) (x : Data 23) : Prop :=
  ∀ i : Fin 23, i ≠ 0 → i ≠ 1 → i ≠ 3 → i ≠ 4 →
    (i.val < 12 ∨ (16 ≤ i.val ∧ i.val < 22)) →
    x.regs i = (initial n j r out endpoint row descriptors x.mem).regs i

private theorem fields_exec {w n j r out endpoint row descriptors k src c sub : ℕ}
    (x : Data 23) (ready : Ready n j r out endpoint row descriptors x)
    (hKind : x.mem row = k) (hSource : x.mem (row + 1) = src)
    (hSupply : x.mem (row + 2) = c) (hSub : x.mem (row + 3) = sub)
    (hRow : Fits w (row + 3)) :
    ∃ y, ExecWithin w fields x y 7 ∧ y.mem = x.mem ∧ y.regs kind = k ∧
      y.regs source = src ∧ y.regs column = c ∧ y.regs index = sub ∧
      Ready n j r out endpoint row descriptors y := by
  have rowAt : x.regs rowAddr = row := ready rowAddr (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have oneAt : x.regs one = 1 := ready one (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have twoAt : x.regs two = 2 := ready two (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have threeAt : x.regs three = 3 := ready three (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have f1 := hRow.of_le (Nat.add_le_add_left (by decide : 1 ≤ 3) row)
  have f2 := hRow.of_le (Nat.add_le_add_left (by decide : 2 ≤ 3) row)
  obtain ⟨y, run, mem, kAt, srcAt, cAt, subAt⟩ :
      ∃ y, ExecWithin w fields x y 7 ∧ y.mem = x.mem ∧
      y.regs kind = k ∧ y.regs source = src ∧ y.regs column = c ∧ y.regs index = sub := by
    wram_exec [fields, rowAt, oneAt, twoAt, threeAt, hKind, hSource, hSupply, hSub, f1, f2, hRow]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨y, run, mem, kAt, srcAt, cAt, subAt, ?_⟩
  intro q hk hs hc hi hq
  have away : q ≠ ptr := by
    intro same
    have eq : q.val = 22 := congrArg Fin.val same
    omega
  have keep := run.regs_eq (Code.preserves_of_preservesAllPred
    (P := fun a => a ≠ kind ∧ a ≠ source ∧ a ≠ column ∧ a ≠ index ∧ a ≠ ptr)
    (by decide) q ⟨hk, hs, hc, hi, away⟩)
  exact keep.trans (ready q hk hs hc hi hq)

private theorem retained_exec {w n j r out endpoint row descriptors mCount columnWord sub : ℕ}
    (x : Data 23) (ready : Ready n j r out endpoint row descriptors x)
    (i : Fin mCount) (arc : ℕ) (hKind : x.regs kind = 0) (hSource : x.regs source = i.val)
    (hColumn : x.regs column = columnWord) (hSub : x.regs index = sub)
    (read : x.mem (descriptors + i.val * 4 + 2) = arc)
    (room : Fits w (descriptors + mCount * 4)) :
    ∃ y, ExecWithin w cdSource x y 6 ∧ y.mem = x.mem ∧
      NativeChildSlotComparison.Ready n j r out 0 arc endpoint columnWord sub (y.comap low) := by
  have zeroAt : x.regs zero = 0 := ready zero (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have twoAt : x.regs two = 2 := ready two (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have fourAt : x.regs four = 4 := ready four (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have baseAt : x.regs descAddr = descriptors := ready descAddr (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have f0 : Fits w (i.val * 4) := room.of_le (by have := i.isLt; omega)
  have f1 : Fits w (i.val * 4 + 2) := room.of_le (by have := i.isLt; omega)
  have f2 : Fits w (descriptors + (i.val * 4 + 2)) := room.of_le (by have := i.isLt; omega)
  have word : x.mem (descriptors + (i.val * 4 + 2)) = arc := by rw [← Nat.add_assoc, read]
  obtain ⟨y, run, mem, srcAt⟩ : ∃ y, ExecWithin w cdSource x y 6 ∧ y.mem = x.mem ∧
      y.regs source = arc := by
    wram_exec [cdSource, hKind, hSource, zeroAt, twoAt, fourAt, baseAt, f0, f1, f2, word]
    exact ⟨rfl, rfl⟩
  refine ⟨y, run, mem, ?_⟩
  intro q hq
  have keep (a : Fin 23) (h : a ≠ source ∧ a ≠ ptr) : y.regs a = x.regs a :=
    run.regs_eq (Code.preserves_of_preservesAllPred (P := fun a => a ≠ source ∧ a ≠ ptr)
      (by decide) a h)
  fin_cases q <;> norm_num at hq <;> first
    | exact srcAt
    | omega
    | exact (keep _ (by decide)).trans hKind
    | exact (keep _ (by decide)).trans hColumn
    | exact (keep _ (by decide)).trans hSub
    | exact (keep _ (by decide)).trans
        (ready _ (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem padding_exec {w n j r out endpoint row descriptors pos sub : ℕ}
    (x : Data 23) (ready : Ready n j r out endpoint row descriptors x)
    (hKind : x.regs kind = 1) (hSource : x.regs source = pos)
    (hColumn : x.regs column = 0) (hSub : x.regs index = sub) :
    ∃ y, ExecWithin w cdSource x y 6 ∧ y.mem = x.mem ∧
      NativeChildSlotComparison.Ready n j r out 1 pos endpoint 0 sub (y.comap low) := by
  have zeroAt : x.regs zero = 0 := ready zero (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have run : ExecWithin w cdSource x x 6 := by
    wram_exec [cdSource, hKind, zeroAt]
    apply Data.ext
    · exact Function.update_eq_self source _
    · rfl
  refine ⟨x, run, rfl, ?_⟩
  intro q hq
  fin_cases q <;> norm_num at hq <;> first
    | exact hKind
    | exact hSource
    | exact hColumn
    | exact hSub
    | omega
    | exact ready _ (by decide) (by decide) (by decide) (by decide) (by decide)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "G" => ShrinkVertexStep.geometry step

/-- One native query follows the exact scratch row and original CD descriptor. -/
theorem exec {w row desc : ℕ} (outgoing : Bool) (width : (G).Motif → Supply → ℕ)
    (a : (G).PaddedSlot step.layout out) (x : Data 23)
    (ready : Ready n j r out (step.slotGroup outgoing a).val row desc x)
    (stored : ∀ c : Fin 4, x.mem (row + c.val) =
      NativeSlotRecord.fields step width a (Fin.castAdd 2 c))
    (motifs : ∀ i : Fin M, x.mem (desc + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val)
    (hRow : Fits w (row + 3)) (hDesc : Fits w (desc + M * 4))
    (hKey : Fits w (9 * arcCount n j r * out)) :
    ∃ y, ExecWithin w code x y 28 ∧ y.mem = x.mem ∧
      y.regs result = (step.childSlotKey outgoing a).val := by
  cases a with
  | inl a =>
    obtain ⟨e, m, s⟩ := a
    let i := step.motifAt.symm m
    have hKind : x.mem row = 0 := by
      have eq : x.mem (row + 0) = 0 := stored 0
      simpa only [Nat.add_zero] using eq
    obtain ⟨a, load, mem, aKind, aSource, aColumn, aIndex, aReady⟩ :=
      fields_exec x ready hKind (stored 1) (stored 2) (stored 3) hRow
    have cd : a.mem (desc + i.val * 4 + 2) = (relativeArcNumber n j r 0 m.val).val := by
      rw [mem, motifs i, Equiv.apply_symm_apply, relativeArcNumber_zero]
      rfl
    obtain ⟨b, follow, bMem, bReady⟩ :=
      retained_exec a aReady i _ aKind aSource aColumn aIndex cd hDesc
    obtain ⟨y, run, ⟨yMem, yKey⟩, _⟩ := ExecWithin.rename_post (Fin.castAdd_injective 16 7)
      (NativeChildSlotComparison.exec_retained step outgoing e m s (b.comap low)
        hKey bReady)
    exact ⟨y, load.seq (follow.seq run), yMem.trans (bMem.trans mem), yKey⟩
  | inr a =>
    obtain ⟨v, s⟩ := a
    have hKind : x.mem row = 1 := by
      have eq : x.mem (row + 0) = 1 := stored 0
      simpa only [Nat.add_zero] using eq
    obtain ⟨a, load, mem, aKind, aSource, aColumn, aIndex, aReady⟩ :=
      fields_exec x ready hKind (stored 1) (stored 2) (stored 3) hRow
    obtain ⟨b, skip, bMem, bReady⟩ := padding_exec a aReady aKind aSource aColumn aIndex
    obtain ⟨y, run, ⟨yMem, yKey⟩, _⟩ := ExecWithin.rename_post (Fin.castAdd_injective 16 7)
      (NativeChildSlotComparison.exec_pad step outgoing v s (b.comap low)
        hKey bReady)
    exact ⟨y, load.seq (skip.seq run), yMem.trans (bMem.trans mem), yKey⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSlotKeyRow
