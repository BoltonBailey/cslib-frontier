/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWidthTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshSelectedHeaders
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.CopyExact

/-!
# Physical headers and payload words of the selected admitted refresh

The admitted coordinates already form one region-major tape. The producer copies
those exact indices and writes the copy-count and selector-width headers on the
same memory. Its output matches the selected private port template at every region.

## Main definitions

* `Stored` and `Layout` specify the input tables and their separation from the outputs.
* `code`, `initial` and `time` give the program, register banks and execution bound.

## Main results

* `exec` installs the selected headers and payload, preserving memory outside those arrays.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeIndexedPayload

open WordRAM BitString PortRefresh RotationMap

/-- Physical sources of the grid copy counts and the admitted raw payload coordinates. -/
structure Sources where
  /-- Base of the region copy counts. -/
  copies : ℕ
  /-- Base of the admitted payload coordinates. -/
  indices : ℕ

/-- Region numbering before the refresh absorbs the port. -/
@[expose] def regionNumber {n r : ℕ} (v : Fin n) (g : BitString r) : Fin (n * 2 ^ r) :=
  ⟨v.val * 2 ^ r + (equivFin r g).val, by
    simpa only [Nat.mul_comm (2 ^ r)] using
      Nat.mul_add_lt_mul_of_lt_of_lt v.isLt (equivFin r g).isLt⟩

/-- Each admitted edge index lies in the payload of its numbered region. -/
theorem index_lt {n p r edges : ℕ} (v : Fin n) (g : BitString r)
    (port : Fin (2 ^ p)) (edge : Fin edges) :
    (regionNumber v g).val * (2 ^ p * edges) + (port.val * edges + edge.val) <
      (n * 2 ^ r) * (2 ^ p * edges) := by
  have col : port.val * edges + edge.val < 2 ^ p * edges := by
    simpa only [Nat.mul_comm edges] using Nat.mul_add_lt_mul_of_lt_of_lt port.isLt edge.isLt
  simpa only [Nat.mul_comm (2 ^ p * edges)] using
    Nat.mul_add_lt_mul_of_lt_of_lt (regionNumber v g).isLt col

variable {n p r edges : ℕ} {D K : Type} [Fintype D]
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K} {ports : RotationMap (Fin (2 ^ p)) D}
  {term : (plan L N).PortTerm (G := ports) (K := K)} {d₀ B s C : ℕ} {rate : ℚ}

/-- A source coordinate is an admitted numeric payload index of this very port term. -/
structure Stored (indexed : term.IndexedPayload d₀ B s rate C)
    (edgeNumbers : D ≃ Fin edges) (src : Sources) (mem : ℕ → ℕ) : Prop where
  /-- The region has the prescribed grid copy count. -/
  copies (v : Fin n) (g : BitString r) :
    mem (src.copies + (regionNumber v g).val) =
      WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (v, g))) B s
  /-- The stored word is the selected coordinate in port and edge order. -/
  index (v : Fin n) (g : BitString r) (port : Fin (2 ^ p)) (edge : D) :
    mem (src.indices + ((regionNumber v g).val * (2 ^ p * edges) +
      (port.val * edges + (edgeNumbers edge).val))) =
        ((indexed.indices (v, g)).val (port, edge)).val

/-- The two source tapes lie before the fresh headers and payload. -/
structure Layout (src : Sources) (target : NativeWidths.Arrays) (n p r edges : ℕ) : Prop where
  /-- The copy counts precede the header output. -/
  copies : src.copies + n * 2 ^ r ≤ target.header
  /-- The raw payload precedes the header output. -/
  indices : src.indices + (n * 2 ^ r) * (2 ^ p * edges) ≤ target.header
  /-- Both words per header precede the payload output. -/
  headers : target.header + 2 * (n * 2 ^ r) ≤ target.payload

-- Two copy counts and four raw indices, followed by four header words and four payload words.
private example : Layout ⟨0, 2⟩ ⟨14, 22, 6, 10, 26⟩ 2 1 0 1 :=
  ⟨by decide, by decide, by decide⟩

/-- First form the selected headers, then copy the admitted raw coordinates. -/
def code : Code .exact 15 :=
  NativeSelectedHeaders.code.followedBy ArrayCopy.exactProgram

/-- Fixed register banks for header emission and dense payload copy. -/
@[expose] def initial (src : Sources) (target : NativeWidths.Arrays) (n p r edges s : ℕ)
    (mem : ℕ → ℕ) : Data 15 :=
  (NativeSelectedHeaders.initial src.copies target.header (n * 2 ^ r) s mem).banks
    ![src.indices, target.payload, (n * 2 ^ r) * (2 ^ p * edges), 0, 0, 0, 0]

/-- The two writer clocks charge every selected region and each indexed payload cell. -/
@[expose] def time (n p r edges : ℕ) : ℕ :=
  10 * (n * 2 ^ r) + 2 + (7 * ((n * 2 ^ r) * (2 ^ p * edges)) + 4)

/-- Produce the exact selected headers and raw payload on the shared graph memory. -/
theorem exec {w : ℕ} (indexed : term.IndexedPayload d₀ B s rate C) (edgeNumbers : D ≃ Fin edges)
    (src : Sources) (target : NativeWidths.Arrays) (mem : ℕ → ℕ)
    (stored : Stored indexed edgeNumbers src mem) (layout : Layout src target n p r edges)
    (one : Fits w 1) (room : Fits w (target.payload + (n * 2 ^ r) * (2 ^ p * edges))) :
    ∃ y, ExecWithin w code (initial src target n p r edges s mem) y (time n p r edges) ∧
      NativeWidths.Selected term edgeNumbers target y.mem ∧
      ∀ a, (a < target.header ∨ target.header + 2 * (n * 2 ^ r) ≤ a) →
        (a < target.payload ∨ target.payload + (n * 2 ^ r) * (2 ^ p * edges) ≤ a) →
        y.mem a = mem a := by
  let blocks := n * 2 ^ r
  let words := blocks * (2 ^ p * edges)
  change Fits w (target.payload + words) at room
  have hRoom := room.of_le (layout.headers.trans (Nat.le_add_right ..))
  obtain ⟨a, headerRun, headerRows, headerFrame⟩ :=
    NativeSelectedHeaders.exec src.copies target.header blocks s mem layout.copies hRoom
  let regs := ![src.indices, target.payload, words, 0, 0, 0, 0]
  let b := (⟨regs, a.mem⟩ : Data 7)
  have before : src.indices + words ≤ target.payload :=
    layout.indices.trans ((Nat.le_add_right ..).trans layout.headers)
  obtain ⟨z, copyRun, copied, _⟩ := ArrayCopy.exec_exact_with_registers b one
    (room.of_le (before.trans (Nat.le_add_right ..))) room (Or.inl before)
  obtain ⟨y, run, lastMem⟩ :=
    headerRun.followedBy copyRun rfl
  have result : y.mem = ArrayCopy.copyPrefix a.mem src.indices target.payload words :=
    (congrArg Data.mem lastMem).trans copied
  have readHeader (j : ℕ) (hj : j < target.payload) : y.mem j = a.mem j := by
    rw [result, ArrayCopy.copyPrefix_outside (by omega)]
  have readIndex {j : ℕ} (hj : j < words) : y.mem (target.payload + j) = mem (src.indices + j) := by
    rw [result, ArrayCopy.copyPrefix_read hj]
    exact headerFrame _ (.inl ((Nat.add_lt_add_left hj _).trans_le layout.indices))
  refine ⟨y, run, ?_, ?_⟩
  · constructor
    · intro v g
      let i : Fin blocks := regionNumber v g
      obtain ⟨word, _⟩ := headerRows i
      have old : y.mem (target.header + 2 * i.val) = a.mem (target.header + 2 * i.val) :=
        readHeader _ (by have := i.isLt; have := layout.headers; omega)
      exact old.trans (word.trans ((stored.copies v g).trans (indexed.copies_eq (v, g))))
    · intro v g
      let i : Fin blocks := regionNumber v g
      obtain ⟨_, word⟩ := headerRows i
      have old := readHeader (target.header + 2 * i.val + 1)
        (by have := i.isLt; have := layout.headers; omega)
      exact old.trans (word.trans (indexed.header_eq (v, g)))
    · intro v g port edge
      exact (readIndex (index_lt v g port (edgeNumbers edge))).trans
        ((stored.index v g port edge).trans (indexed.payload_eq (v, g) (port, edge)))
  · intro a oldHeader oldPayload
    change a < target.payload ∨ target.payload + words ≤ a at oldPayload
    rw [result, ArrayCopy.copyPrefix_outside (by omega)]
    exact headerFrame _ oldHeader

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeIndexedPayload
