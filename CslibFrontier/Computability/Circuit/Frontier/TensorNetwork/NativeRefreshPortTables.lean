/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshHandoff
public import CslibFrontier.Computability.WordRAM.LayoutExpressionRow
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Fixed public port templates for the numbered degree refresh

The actual fixed port rotation, slot numbering and edge numbering determine the
literal words of two sequential programs. Their destinations are supplied as register
parameters. The programs need no term, graph data, or raw indices in memory.

The program `code` starts from `initial`. Theorem `exec` proves `Stored` and a frame
outside both templates within the bound `time`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables

open WordRAM PortRefresh RotationMap

open WordRAM.LayoutExpression

variable {p restored pad edges : ℕ} {D : Type}

private def tableWords {rows : ℕ} (entry : Fin rows → Fin restored → ℕ) : List ℕ :=
  (List.finRange rows).flatMap fun i => List.ofFn (entry i)

private theorem tableWords_length {rows : ℕ} (entry : Fin rows → Fin restored → ℕ) :
    (tableWords entry).length = rows * restored := by
  rw [tableWords, List.flatMap_ofFn_prod, List.length_ofFn]

private theorem tableWords_fits {rows w : ℕ} (entry : Fin rows → Fin restored → ℕ)
    (fit : ∀ port slot, Fits w (entry port slot)) :
    ∀ a ∈ tableWords entry, Fits w a := by
  intro a ha
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
  exact fit i j

private theorem edges_le_slots (slots : Slot D pad ≃ Fin restored) (edgeNumbers : D ≃ Fin edges) :
    edges ≤ restored := by
  let inject : Fin edges → Fin restored := fun i => slots (.inr (.inl (edgeNumbers.symm i)))
  have hi : Function.Injective inject :=
    slots.injective.comp
      (Sum.inr_injective.comp (Sum.inl_injective.comp edgeNumbers.symm.injective))
  simpa using Fintype.card_le_of_injective inject hi

/-- The literal program depends only on the fixed port rotation and the public numberings. -/
def code (ports : RotationMap (Fin (2 ^ p)) D) (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges) : Code .exact 6 :=
  Code.followedBy
    (Row.literals (tableWords (NativeWidths.payloadTag (p := p) slots edgeNumbers)))
    (Row.literals (tableWords (localDestination ports slots)))

/-- Only the reserved destinations enter the initial registers. -/
@[expose] def initial (T : NativeHandoff.Arrays) (mem : ℕ → ℕ) : Data 6 :=
  (Row.initial Fin.elim0 1 T.widths.template mem).banks
    (Row.initial Fin.elim0 1 T.routes.template mem).regs

/-- Both literal tables contain one word per restored port-slot pair. -/
@[expose] def time (p restored : ℕ) : ℕ := 6 * (2 ^ p * restored) + 2

/-- These are the exact fixed inputs read by the width and route handoff. -/
structure Stored (ports : RotationMap (Fin (2 ^ p)) D) (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges) (T : NativeHandoff.Arrays) (mem : ℕ → ℕ) : Prop where
  /-- Tags identifying the selected internal width. -/
  width (port : Fin (2 ^ p)) (slot : Fin restored) :
    mem (T.widths.template + (port.val * restored + slot.val)) =
      NativeWidths.payloadTag slots edgeNumbers port slot
  /-- Destinations in the restored route template. -/
  route (port : Fin (2 ^ p)) (slot : Fin restored) :
    mem (T.routes.template + (port.val * restored + slot.val)) =
      localDestination ports slots port slot

/-- Install both public tables and preserve every address outside these two banks. -/
theorem exec {w : ℕ} (ports : RotationMap (Fin (2 ^ p)) D) (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges) (T : NativeHandoff.Arrays) (mem : ℕ → ℕ)
    (layout : T.widths.template + 2 ^ p * restored ≤ T.routes.template)
    (room : Fits w (T.routes.template + 2 ^ p * restored)) :
    ∃ y, ExecWithin w (code ports slots edgeNumbers) (initial T mem) y (time p restored) ∧
      Stored ports slots edgeNumbers T y.mem ∧
      ∀ a, (a < T.widths.template ∨ T.widths.template + 2 ^ p * restored ≤ a) →
        (a < T.routes.template ∨ T.routes.template + 2 ^ p * restored ≤ a) → y.mem a = mem a := by
  let aWords := tableWords (NativeWidths.payloadTag (p := p) slots edgeNumbers)
  let bWords := tableWords (localDestination ports slots)
  let count := 2 ^ p * restored
  have aLen : aWords.length = count := tableWords_length _
  have bLen : bWords.length = count := tableWords_length _
  have aRoom : Fits w (T.widths.template + aWords.length) := by
    rw [aLen]
    exact room.of_le (layout.trans (Nat.le_add_right ..))
  have wordsRoom := room.of_le (Nat.le_add_left ..)
  have aFit := tableWords_fits (NativeWidths.payloadTag (p := p) slots edgeNumbers)
    (fun v k => wordsRoom.of_le ((NativeWidths.payloadTag_le slots edgeNumbers v k).trans
      (Nat.mul_le_mul_left _ (edges_le_slots slots edgeNumbers))))
  have bFit := tableWords_fits (localDestination ports slots)
    (fun v k => wordsRoom.of_le (localDestination_lt ports slots v k).le)
  obtain ⟨a, putA, memA⟩ :=
    Row.literals_exec aWords T.widths.template mem aRoom aFit
  have bRoom : Fits w (T.routes.template + bWords.length) := by
    rw [bLen]
    exact room
  obtain ⟨b, putB, memB⟩ :=
    Row.literals_exec bWords T.routes.template a.mem bRoom bFit
  obtain ⟨y, run, high⟩ := putA.followedBy putB rfl
  have lastMem : y.mem = b.mem := congrArg Data.mem high
  rw [aLen] at memA
  rw [bLen] at memB
  have row (port : Fin (2 ^ p)) (slot : Fin restored) :
      port.val * restored + slot.val < count := by
    simpa only [Nat.mul_comm restored] using Nat.mul_add_lt_mul_of_lt_of_lt port.isLt slot.isLt
  refine ⟨y, ?_, ⟨?_, ?_⟩, ?_⟩
  · apply run.mono
    rw [aLen, bLen, time]
    omega
  · intro port slot
    have lt := row port slot
    rw [lastMem, memB, ScratchInput.installPrefix_outside
      (.inl ((Nat.add_lt_add_left lt _).trans_le layout)), memA, ScratchInput.installPrefix_read lt]
    exact List.getD_flatMap_ofFn _ 0 port slot
  · intro port slot
    rw [lastMem, memB, ScratchInput.installPrefix_read (row port slot)]
    exact List.getD_flatMap_ofFn _ 0 port slot
  · intro atCell outA outB
    rw [lastMem, memB, ScratchInput.installPrefix_outside outB, memA,
      ScratchInput.installPrefix_outside outA]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables
