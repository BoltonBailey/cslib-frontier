/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Foundations.Combinatorics.Packing.BalancedOffsets
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Reading a retained child's width and its cut in the parent supply field

The selected layout and supply column address the public subdivision counts. The motif row and
that same column address the width tape produced by admission. Their quotient and remainder
give the interval belonging to a retained slot of the actual numbered child network.
-/

public section

open Cslib.ForMathlib.Fin

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeSupplyCut

open WordRAM Geometry SixPartyLayout

private abbrev base : Fin 15 := 0
private abbrev motif : Fin 15 := 1
private abbrev column : Fin 15 := 2
private abbrev table : Fin 15 := 3
private abbrev layout : Fin 15 := 4
private abbrev index : Fin 15 := 5
private abbrev temp : Fin 15 := 6
private abbrev ptr : Fin 15 := 7
private abbrev mass : Fin 15 := 8
private abbrev pieces : Fin 15 := 9
private abbrev quota : Fin 15 := 10
private abbrev extra : Fin 15 := 11
private abbrev one : Fin 15 := 12
/-- Offset in the selected motif's original supply field. -/
abbrev offset : Fin 15 := 13
/-- Number of bits on the retained child arc. -/
abbrev width : Fin 15 := 14

/-- Fetch the width and public slot count, then recover the selected balanced interval. -/
def code : Code .exact 15 :=
  ram_exact[temp ← #8; one ← #1; ptr ← motif * temp; ptr ← ptr + column; ptr ← base + ptr;
    mass ← *ptr; ptr ← layout * temp; ptr ← ptr + column; ptr ← table + ptr; pieces ← *ptr;
    quota ← mass / pieces; extra ← mass % pieces; offset ← index * quota;
    if index < extra then [offset ← offset + index; width ← quota + one]
      else [offset ← offset + extra; width ← quota]]

/-- A retained slot of a selected packed term reads its literal width on the output-numbered
network and the sum of the widths of the preceding subdivisions of the same supply edge. -/
theorem exec {K : Type*} [CommSemiring K] {n j r out w wb tb : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (i : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) (c : Fin 8) :
    let e := supplyOrder c
    let count := keptCount (2 ^ j) out step.layout e
    ∀ (s : Fin count) (x : Data 15),
    x.regs 0 = wb → x.regs 1 = i.val → x.regs 2 = c.val → x.regs 3 = tb →
    x.regs 4 = step.layout.toNat → x.regs 5 = s.val →
    x.mem (wb + (i.val * 8 + c.val)) = term.width (step.motifAt i) e →
    x.mem (tb + (step.layout.toNat * 8 + c.val)) = count →
    Fits w (wb + (i.val * 8 + c.val)) → Fits w (tb + (step.layout.toNat * 8 + c.val)) →
    Fits w (term.width (step.motifAt i) e) → Fits w 8 →
    let slot : step.geometry.PaddedSlot step.layout out := .inl ⟨e, step.motifAt i, s⟩
    ∃ y, ExecWithin w code x y 17 ∧ y.mem = x.mem ∧
      y.regs offset = ∑ t : Fin s.val, balancedBlockSize (term.width (step.motifAt i) e)
        count ⟨t.val, t.isLt.trans s.isLt⟩ ∧
      y.regs width = (step.outputNumbering.network term.network).width
        (step.outputNumbering.edges slot) := by
  intro e count s x rb ri rc rt rl rs row allocation rowSpace tableSpace fits eight slot
  let total := term.width (step.motifAt i) e
  let a := total / count
  let b := total % count
  have hi := s.isLt
  have pos : 0 < count := s.pos
  have identity : count * a + b = total := Nat.div_add_mod total count
  have product := Nat.mul_le_mul_right a hi.le
  have mult := fits.of_le (show s.val * a ≤ total by omega)
  have per := fits.of_le (Nat.div_le_self total count)
  have rem := fits.of_le (Nat.mod_le total count)
  have small := eight.of_le (by decide : 1 ≤ 8)
  have ab := rowSpace.of_le (show i.val * 8 + c.val ≤ _ by omega)
  have ai := rowSpace.of_le (show i.val * 8 ≤ _ by omega)
  have cb := tableSpace.of_le (show step.layout.toNat * 8 + c.val ≤ _ by omega)
  have ci := tableSpace.of_le (show step.layout.toNat * 8 ≤ _ by omega)
  have numbered : (step.outputNumbering.network term.network).width
      (step.outputNumbering.edges slot) = balancedBlockSize total count s := by
    change term.network.width
      (step.outputNumbering.edges.symm (step.outputNumbering.edges slot)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [numbered, ← Packing.pieceStart_eq_sum]
  by_cases lt : s.val < b
  · have plus := fits.of_le (show a + 1 ≤ total by have := Nat.le_mul_of_pos_left a pos; omega)
    have off := fits.of_le (show s.val * a + s.val ≤ total by omega)
    apply WP.exists_execWithin
    wram_exec [code, rb, ri, rc, rt, rl, rs, row, allocation, rowSpace, tableSpace, fits,
      eight, small, ab, ai, cb, ci, per, rem, mult, plus, off, lt, total, a, b]
    refine ⟨rfl, ?_, ?_⟩
    · exact congrArg (_ + ·) (min_eq_left lt.le).symm
    · change a + 1 = a + if s.val < b then 1 else 0
      rw [ite_eq_left lt]
  · have off := fits.of_le (show s.val * a + b ≤ total by omega)
    apply WP.exists_execWithin
    wram_exec [code, rb, ri, rc, rt, rl, rs, row, allocation, rowSpace, tableSpace, fits,
      eight, small, ab, ai, cb, ci, per, rem, mult, off, lt, total, a, b]
    refine ⟨rfl, ?_, ?_⟩
    · exact congrArg (_ + ·) (min_eq_right (Nat.le_of_not_gt lt)).symm
    · change a = a + if s.val < b then 1 else 0
      rw [ite_eq_right lt, Nat.add_zero]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeSupplyCut
