/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.SelectedFieldScatter
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native coordinates for the complete scratch array of child arcs

A retained row divides by the per-motif stride, then walks at most seven earlier supply
columns. Empty columns are skipped. A padding row divides by the number of padding arcs at a
position. Either case is entered only when that kind of row exists.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeSlotDecode

open WordRAM WordRAM.SelectedFieldScatter

private abbrev row : Fin 13 := 0
private abbrev limit : Fin 13 := 1
private abbrev stride : Fin 13 := 2
private abbrev gap : Fin 13 := 3
private abbrev table : Fin 13 := 4
/-- Zero for retained slots, one for padding. -/
abbrev padding : Fin 13 := 5
/-- Motif row for a retained slot, numbered position for a padding slot. -/
abbrev owner : Fin 13 := 6
/-- Selected supply column. -/
abbrev column : Fin 13 := 7
/-- Local subdivision or padding index. -/
abbrev part : Fin 13 := 8
private abbrev len : Fin 13 := 9
private abbrev addr : Fin 13 := 10
private abbrev one : Fin 13 := 11
private abbrev afterPart : Fin 13 := 12

private def start : Code .exact 13 :=
  ram_exact[padding ← #0; owner ← row / stride; part ← row % stride; column ← #0;
    len ← *table; one ← #1; afterPart ← part + one]
private def advance : Code .exact 13 :=
  ram_exact[part ← part - len; afterPart ← part + one; column ← column + one;
    addr ← table + column; len ← *addr]
private def retained : Code .exact 13 := .seq start (.loop (.lt len afterPart) advance)
private def pad : Code .exact 13 :=
  ram_exact[padding ← #1; addr ← row - limit; owner ← addr / gap; part ← addr % gap; column ← #0]

/-- Decode any physical scratch row without an inverse permutation or a list of valid slots. -/
def code : Code .exact 13 := .branch (.lt row limit) retained pad

/-- A retained row returns the exact motif, supply column and subdivision. -/
theorem retained_exec {w m p : ℕ} (cols : Fin 8 → ℕ) (i : Fin m) (c : Fin 8) (s : Fin (cols c))
    (x : Data 13) :
    let per := ∑ a, cols a
    let withinRow := bitOffset cols c.val + s.val
    let key := i.val * per + withinRow
    x.regs 0 = key → x.regs 1 = m * per → x.regs 2 = per → x.regs 4 = p →
    (∀ a : Fin 8, a ≤ c → x.mem (p + a.val) = cols a) →
    Fits w i.val → Fits w (withinRow + 1) → (0 < c.val → Fits w (p + c.val)) →
    ∃ y, ExecWithin w code x y 60 ∧ y.mem = x.mem ∧ y.regs padding = 0 ∧
      y.regs owner = i.val ∧ y.regs column = c.val ∧ y.regs part = s.val := by
  intro per withinRow key keyAt limAt perAt baseAt stored ownerFit inc space
  have endBound := offset_add_width_le cols c
  rw [offset_end] at endBound
  have hs := s.isLt
  have lt : withinRow < per := by dsimp [withinRow, per]; omega
  have pos := Nat.zero_lt_of_lt lt
  have inRange : key < m * per := by
    simpa only [key, Nat.mul_comm per] using Nat.mul_add_lt_mul_of_lt_of_lt i.isLt lt
  have div : key / per = i.val := by
    dsimp [key]
    rw [Nat.mul_comm i.val, Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.add_zero]
  have modEq : key % per = withinRow := by
    dsimp [key]
    rw [Nat.mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  have unit := inc.of_le (Nat.succ_pos withinRow)
  let inv (z : Data 13) := z.mem = x.mem ∧ z.regs padding = 0 ∧ z.regs owner = i.val ∧
    z.regs table = p ∧ z.regs one = 1 ∧ z.regs column ≤ c.val ∧
    (∀ a : Fin 8, a.val = z.regs column → z.regs len = cols a) ∧
    bitOffset cols (z.regs column) + z.regs part = withinRow ∧
    z.regs afterPart = z.regs part + 1
  have initial : ∃ z, ExecWithin w start x z 7 ∧ inv z ∧ z.regs column = 0 := by
    have first := stored 0 (Fin.zero_le _)
    change x.mem (p + 0) = cols 0 at first
    rw [Nat.add_zero] at first
    have small := inc.of_le (Nat.le_succ _)
    wram_exec [start, keyAt, perAt, baseAt, div, modEq, unit, first, small, inc, ownerFit, pos]
    refine ⟨⟨rfl, rfl, rfl, baseAt, rfl, Nat.zero_le _, ?_, ?_, rfl⟩, rfl⟩
    · intro a eq
      rw [show a = 0 from Fin.ext eq]
      rfl
    · change bitOffset cols 0 + withinRow = withinRow
      have h : bitOffset cols 0 = 0 := by simpa using offset_eq cols 0
      rw [h, Nat.zero_add]
  obtain ⟨a, initRun, ready, zero⟩ := initial
  have visit (z : Data 13) (ok : inv z) (more : (Cond.lt len afterPart).Holds z) :
      ∃ y, ExecWithin w advance z y 5 ∧ inv y ∧ c.val - y.regs column < c.val - z.regs column := by
    obtain ⟨mem, kind, own, atBase, unitAt, le, readLen, cursor, afterEq⟩ := ok
    let j : Fin 8 := ⟨z.regs column, le.trans_lt c.isLt⟩
    have lenEq := readLen j rfl
    change z.regs len < z.regs afterPart at more
    have subOk : cols j ≤ z.regs part := by omega
    have before : j.val < c.val := by
      change z.regs column < c.val
      by_contra! h
      have eq : j = c := Fin.ext (le.antisymm h)
      change bitOffset cols j.val + z.regs part = bitOffset cols c.val + s.val at cursor
      rw [eq] at cursor subOk
      omega
    let k : Fin 8 := ⟨z.regs column + 1, Nat.lt_of_le_of_lt before c.isLt⟩
    have val := (congrFun mem _).trans (stored k before)
    have nextOff := bitOffset_next cols j
    change bitOffset cols (z.regs column + 1) = bitOffset cols (z.regs column) + cols j at nextOff
    have addrFit := space (Nat.zero_lt_of_lt before)
    have bound := addrFit.of_le (Nat.add_le_add_left (show k.val ≤ c.val from before) p)
    have indexFit := bound.of_le (Nat.le_add_left k.val p)
    have subFit := inc.of_le (show z.regs part - cols j ≤ withinRow + 1 by omega)
    have deltaFit := inc.of_le (show z.regs part - cols j + 1 ≤ withinRow + 1 by omega)
    wram_exec [advance, lenEq, subOk, unitAt, atBase, val, bound, indexFit, subFit, deltaFit, k]
    refine ⟨⟨mem, kind, own, atBase, unitAt, before, ?_, ?_, rfl⟩, ?_⟩
    · intro b hb
      rw [show b = k from Fin.ext hb]
      rfl
    · change bitOffset cols (z.regs column + 1) + (z.regs part - cols j) = withinRow
      omega
    · change c.val - (z.regs column + 1) < c.val - z.regs column
      change z.regs column < c.val at before
      omega
  obtain ⟨y, scan, ⟨mem, kind, own, _, _, le, readLen, cursor, afterEq⟩, done⟩ :=
    ExecWithin.loop_invariant (cond := .lt len afterPart) inv (fun z => c.val - z.regs column)
      visit ready
  let a' : Fin 8 := ⟨y.regs column, le.trans_lt c.isLt⟩
  have lenEq := readLen a' rfl
  change ¬ y.regs len < y.regs afterPart at done
  have col : y.regs column = c.val := by
    apply Nat.le_antisymm le
    by_contra! early
    have h := bitOffset_mono cols (show a'.val + 1 ≤ c.val from early)
    rw [bitOffset_next cols a'] at h
    change bitOffset cols a'.val + y.regs part = bitOffset cols c.val + s.val at cursor
    omega
  have rest : y.regs part = s.val := by
    rw [col] at cursor
    exact Nat.add_left_cancel cursor
  have yes : (Cond.lt row limit).Holds x := by change x.regs 0 < x.regs 1; rwa [keyAt, limAt]
  have joined := (initRun.seq scan).branch_pos (neg := pad) yes
  refine ⟨y, joined.mono ?_, mem, kind, own, col, rest⟩
  rw [zero, Nat.sub_zero]
  have := c.isLt
  omega

/-- A padding row returns its numbered vertex and its slot within that vertex's padding. -/
theorem padding_exec {w real gapSize : ℕ} (v : ℕ) (s : Fin gapSize) (x : Data 13) :
    let rank := real + v * gapSize + s.val
    x.regs 0 = rank → x.regs 1 = real → x.regs 3 = gapSize →
    Fits w (v * gapSize + s.val) → Fits w 1 →
    ∃ y, ExecWithin w code x y 7 ∧ y.mem = x.mem ∧ y.regs padding = 1 ∧
      y.regs owner = v ∧ y.regs column = 0 ∧ y.regs part = s.val := by
  intro rank rowAt endAt gapAt subFit unit
  have hs := s.isLt
  have sub : rank - real = v * gapSize + s.val := by dsimp [rank]; omega
  have hdiv : (v * gapSize + s.val) / gapSize = v := by
    rw [Nat.mul_comm v, Nat.mul_add_div s.pos, Nat.div_eq_of_lt hs, Nat.add_zero]
  have hmod : (v * gapSize + s.val) % gapSize = s.val := by
    rw [Nat.mul_comm v, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have ownerFit := subFit.of_le (hdiv ▸ Nat.div_le_self _ gapSize)
  have partFit := subFit.of_le (show s.val ≤ _ by omega)
  have low : real ≤ rank := by dsimp [rank]; omega
  have no : ¬ (Cond.lt row limit).Holds x := by
    change ¬ x.regs 0 < x.regs 1
    rw [rowAt, endAt]; omega
  obtain ⟨y, run, post⟩ : ∃ y, ExecWithin w pad x y 5 ∧ y.mem = x.mem ∧ y.regs padding = 1 ∧
      y.regs owner = v ∧ y.regs column = 0 ∧ y.regs part = s.val := by
    wram_exec [pad, rowAt, endAt, gapAt, unit, sub, low, hdiv, hmod, subFit, ownerFit, partFit,
      s.pos]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨y, run.branch_neg no, post⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeSlotDecode
