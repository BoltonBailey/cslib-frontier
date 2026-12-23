/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native selection of a chronological predecessor

One selector checks whether the offset belongs to the active interval. At its
first tick the predecessor is the fixed public row. At later bucket boundaries
it is the incoming carry, and inside a bucket it is the preceding terminal row.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological

/-- Geometry for accessing chronological tests in the terminal layer. -/
structure Layout where
  /-- First absolute row of this bucket. -/
  origin : ℕ
  /-- Width of one complete physical row. -/
  stride : ℕ
  /-- First terminal outgoing row. -/
  terminal : ℕ
  /-- Incoming copy of the preceding bucket's terminal row. -/
  edge : ℕ
  /-- Public fixed initial row. -/
  start : ℕ
  /-- First active row of the clock. -/
  first : ℕ
  /-- Exclusive end of the active clock. -/
  stop : ℕ

/-- Address of the current terminal word. -/
@[expose] def Layout.current (L : Layout) (o : ℕ) : ℕ := L.terminal + o * L.stride

/-- Address of the predecessor used by the chronological transition. -/
@[expose] def Layout.previous (L : Layout) (o : ℕ) : ℕ :=
  if L.origin + o = L.first then L.start
  else if o = 0 then L.edge
  else L.current o - L.stride

-- The initial row takes priority over the incoming carry at a bucket boundary.
example :
    let L : Layout := ⟨8, 4, 20, 16, 3, 8, 12⟩
    L.previous 0 = 3 ∧ ({ L with first := 7 } : Layout).previous 0 = 16 := by
  exact ⟨rfl, rfl⟩

private abbrev off : Fin 13 := 0
private abbrev origin : Fin 13 := 1
private abbrev stride : Fin 13 := 2
private abbrev terminal : Fin 13 := 3
private abbrev edge : Fin 13 := 4
private abbrev start : Fin 13 := 5
private abbrev first : Fin 13 := 6
private abbrev stop : Fin 13 := 7
private abbrev zero : Fin 13 := 8
private abbrev absolute : Fin 13 := 9

/-- Bit indicating a row in the active clock window. -/
abbrev active : Fin 13 := 10

/-- The selected current word address. -/
abbrev current : Fin 13 := 11

/-- The selected predecessor word address. -/
abbrev previous : Fin 13 := 12

private def addresses : Code .exact 13 :=
  .seq (ram_exact[current ← off * stride; current ← terminal + current]) <|
    .branch (.eq absolute first) (.op (.copy previous start)) <|
      .branch (.eq off zero) (.op (.copy previous edge))
        (.op (.exactBin .sub previous current stride))

private def idle : Code .exact 13 := ram_exact[active ← #0; current ← #0; previous ← #0]

/-- A fixed read-only selector for one chronological test. Inactive rows return no addresses. -/
def code : Code .exact 13 :=
  .seq (.op (.exactBin .add absolute origin off)) <|
    .branch (.lt absolute first) idle <|
      .branch (.lt absolute stop) (.seq (.op (.const active 1)) addresses) idle

/-- The caller can reuse the offset and layout after selection. -/
theorem preserves_inputs : ∀ i : Fin 13, i.val ≤ 8 → code.Preserves i := by decide

/-- Immutable geometry, the current offset, and an arbitrary common memory. -/
@[expose] def initial (L : Layout) (o : ℕ) (mem : ℕ → ℕ) : Data 13 :=
  ⟨![o, L.origin, L.stride, L.terminal, L.edge, L.start, L.first, L.stop,
    0, 0, 0, 0, 0], mem⟩

/-- The live input registers of the selector. Scratch registers may be dirty. -/
@[expose] def Ready (L : Layout) (o : ℕ) (x : Data 13) : Prop :=
  ∀ j : Fin 13, j.val ≤ 8 → x.regs j = (initial L o x.mem).regs j

private theorem addresses_exec {m o : ℕ} {L : Layout} (x : Data 13) (H : Ready L o x)
    (hAbs : x.regs absolute = L.origin + o) (hCurrent : Fits m (L.current o)) :
    ∃ y, ExecWithin m addresses x y 8 ∧ y.mem = x.mem ∧
      y.regs current = L.current o ∧ y.regs previous = L.previous o := by
  unfold Ready at H
  have hProd := hCurrent.of_le (Nat.le_add_left (o * L.stride) L.terminal)
  have hPrev := hCurrent.of_le (Nat.sub_le (L.current o) L.stride)
  unfold Layout.current at hCurrent hPrev
  have hSub (ho : o ≠ 0) : L.stride ≤ L.terminal + o * L.stride :=
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ho)).trans (Nat.le_add_left ..)
  wram_exec [addresses, H, initial, Matrix.cons_val, off, stride, terminal, edge, start, first,
    zero, hProd, hCurrent, hPrev, hAbs, hSub, Layout.current]
  all_goals
    wram_simp
    clear H
    simp_all [Layout.current, Layout.previous]

/-- Select the chronological addresses within fourteen native ticks, without writing memory. -/
theorem exec_from {m o : ℕ} {L : Layout} (x : Data 13) (H : Ready L o x)
    (hAbs : Fits m (L.origin + o)) (room : L.first ≤ L.origin + o → L.origin + o < L.stop →
      Fits m (L.current o) ∧ Fits m 1) :
    ∃ y, ExecWithin m code x y 14 ∧ y.mem = x.mem ∧ y.regs active ≤ 1 ∧
      (y.regs active = 1 ↔ L.first ≤ L.origin + o ∧ L.origin + o < L.stop) ∧
      (y.regs active = 1 → y.regs current = L.current o ∧ y.regs previous = L.previous o) := by
  let a := x.set absolute (L.origin + o)
  have runA : ExecWithin m (.op (.exactBin .add absolute origin off)) x a 1 :=
    WP.execWithin (by
      wram_exec [a, (H off (by decide) : x.regs off = _),
        (H origin (by decide) : x.regs origin = _), initial, Matrix.cons_val, hAbs]
      rfl)
  have hAbsA : a.regs absolute = L.origin + o := by wram_simp [a]
  have hFirst : a.regs first = L.first := by wram_simp [a, H first (by decide), initial]; rfl
  have hStop : a.regs stop = L.stop := by wram_simp [a, H stop (by decide), initial]; rfl
  obtain ⟨z, runZ, hz, hzv⟩ : ∃ z, ExecWithin m idle a z 3 ∧ z.mem = x.mem ∧
      z.regs active = 0 := by
    wram_exec [idle, fits_zero m]
    wram_simp [a]
  have idleOut (hrun : ExecWithin m code x z 14)
      (hfail : ¬ (L.first ≤ L.origin + o ∧ L.origin + o < L.stop)) :
      ∃ y, ExecWithin m code x y 14 ∧ y.mem = x.mem ∧ y.regs active ≤ 1 ∧
        (y.regs active = 1 ↔ L.first ≤ L.origin + o ∧ L.origin + o < L.stop) ∧
        (y.regs active = 1 → y.regs current = L.current o ∧ y.regs previous = L.previous o) :=
    ⟨z, hrun, hz, by omega, by omega, by omega⟩
  by_cases h : L.origin + o < L.first
  · exact idleOut ((runA.seq (ExecWithin.branch_pos (by simpa [Cond.Holds, hAbsA, hFirst] using h)
      runZ)).mono (by decide)) (by omega)
  · have hc : ¬ (Cond.lt absolute first).Holds a := by simpa [Cond.Holds, hAbsA, hFirst] using h
    by_cases he : L.origin + o < L.stop
    · obtain ⟨hCurrent, hOne⟩ := room (Nat.le_of_not_gt h) he
      let b := a.set active 1
      have bh : Ready L o b := fun j hj => by
        have hja : j ≠ absolute := fun e => absurd (e ▸ hj) (by decide)
        have hjb : j ≠ active := fun e => absurd (e ▸ hj) (by decide)
        simpa only [b, a, Data.set_regs, Data.set_mem, Function.update_of_ne hja,
          Function.update_of_ne hjb] using H j hj
      obtain ⟨y, runY, hm, hyc, hyp⟩ := addresses_exec b bh (by wram_simp [b, hAbsA]) hCurrent
      have hAct : y.regs active = 1 := (runY.regs_eq (by decide)).trans (by wram_simp [b])
      exact ⟨y, (runA.seq (ExecWithin.branch_neg hc (ExecWithin.branch_pos
          (by simpa [Cond.Holds, hAbsA, hStop] using he)
          ((ExecWithin.const hOne).seq runY)))).mono (by decide),
        hm, by omega, by omega, fun _ => ⟨hyc, hyp⟩⟩
    · exact idleOut ((runA.seq (ExecWithin.branch_neg hc (ExecWithin.branch_neg
        (by simpa [Cond.Holds, hAbsA, hStop] using he) runZ))).mono (by decide)) (by omega)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological
