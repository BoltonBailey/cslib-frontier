/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.TableRows
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Leaf offsets from successive pairs of subtree widths

The argument and gate windows of a local job both use this descent. A row
contains the two widths for the next split. Passing both widths skips the
whole remaining subtree. The result counts leaves and can equal their number.

## Main definitions

* `offset` gives the accumulated leaf offset, including queries beyond the table.
* `code` traverses the table in memory without writing to it.

## Main results

* `offset_le` bounds the offset by the number of leaves.
* `offset_mono` shows that a later query has at least as large an offset.
* `exec` computes the offset in at most seventeen ticks per row plus ten.
-/

public section

namespace Cslib.WordRAM.FindLeafLoop

/-- Descend left on the first interval and right on the next, skipping half
the remaining leaves on a right turn. At a leaf, zero precedes the leaf. -/
@[expose] def offset : List (ℕ × ℕ) → ℕ → ℕ
  | [], g => if g = 0 then 0 else 1
  | (wL, wR) :: rest, g =>
    if g ≤ wL then offset rest g
    else if g ≤ wL + wR then 2 ^ rest.length + offset rest (g - wL)
    else 2 ^ (rest.length + 1)

/-- The leaf offset is at most the number of leaves, `2 ^ tbl.length`. -/
theorem offset_le (tbl : List (ℕ × ℕ)) (g : ℕ) :
    offset tbl g ≤ 2 ^ tbl.length := by
  induction tbl generalizing g with
  | nil => simp [offset]; split <;> omega
  | cons p rest ih =>
    rcases p with ⟨wL, wR⟩
    have h := ih g
    have h' := ih (g - wL)
    simp only [offset, List.length_cons, pow_succ]
    split_ifs <;> omega

/-- A later query has at least as many leaves before it. -/
theorem offset_mono (tbl : List (ℕ × ℕ)) : Monotone (offset tbl) := by
  intro g₁ g₂ h
  induction tbl generalizing g₁ g₂ with
  | nil => simp only [offset]; split_ifs <;> omega
  | cons p rest ih =>
    rcases p with ⟨wL, wR⟩
    have := offset_le rest g₁
    have := offset_le rest (g₁ - wL)
    have := ih (Nat.sub_le_sub_right h wL)
    simp only [offset, pow_succ]
    split_ifs <;> first | omega | exact ih h

/-- Next pair of subtree widths. -/
abbrev tabPtr : Fin 11 := 0
/-- Number of rows left to read. -/
abbrev rem : Fin 11 := 1
/-- Number of leaves in the current subtree. -/
abbrev pow2 : Fin 11 := 2
/-- Query relative to the current subtree. -/
abbrev gReg : Fin 11 := 3
/-- Number of leaves skipped. -/
abbrev acc : Fin 11 := 4
private abbrev zero : Fin 11 := 5
private abbrev one : Fin 11 := 6
private abbrev two : Fin 11 := 7
private abbrev wL : Fin 11 := 8
private abbrev wR : Fin 11 := 9
private abbrev sumR : Fin 11 := 10

private def init : Code .exact 11 :=
  ram_exact[acc ← #0; zero ← #0; one ← #1; two ← #2]

private def stepPre : Code .exact 11 :=
  ram_exact[pow2 ← pow2 / two; wL ← *tabPtr; tabPtr ← tabPtr + one;
    wR ← *tabPtr; tabPtr ← tabPtr + one; rem ← rem - one]

private def stepRight : Code .exact 11 :=
  .seq (ram_exact[sumR ← wL + wR])
    (.branch (.lt sumR gReg)
      (ram_exact[acc ← acc + pow2; acc ← acc + pow2; rem ← #0; gReg ← #0])
      (ram_exact[acc ← acc + pow2; gReg ← gReg - wL]))

private def stepBody : Code .exact 11 :=
  .seq stepPre (.branch (.lt wL gReg) stepRight (.op (.copy acc acc)))

private def finish : Code .exact 11 :=
  .branch (.lt zero gReg) (ram_exact[acc ← acc + one]) (.op (.copy acc acc))

/-- Read-only `O(d)` loop computing `offset tbl g` into `acc`. -/
def code : Code .exact 11 :=
  .seq init (.seq (.loop (.lt zero rem) stepBody) finish)

/-- Both gate and argument tables give a read-only descent. The contents of
the table may be arbitrary widths whose pairwise sums fit. -/
theorem exec {w : ℕ} (tabBase g0 : ℕ) (tbl : List (ℕ × ℕ)) (x : Data 11)
    (hTab : x.regs tabPtr = tabBase) (hRem : x.regs rem = tbl.length)
    (hPow : x.regs pow2 = 2 ^ tbl.length) (hG : x.regs gReg = g0)
    (image : Block.HoldsList tabBase (Block.pairWords tbl) x.mem)
    (hFitTab : Fits w (tabBase + 2 * tbl.length))
    (hFitPow : Fits w (2 ^ tbl.length))
    (hFitSums : ∀ p ∈ tbl, Fits w (p.1 + p.2))
    (hFit2 : Fits w 2) :
    ∃ y, ExecWithin w code x y (17 * tbl.length + 10) ∧
      y.mem = x.mem ∧ y.regs acc = offset tbl g0 := by
  have hTable := Block.holdsList_pairs_iff.mp image
  have bound : Fits w (offset tbl g0) := hFitPow.of_le (offset_le tbl g0)
  let I (z : Data 11) : Prop :=
    z.mem = x.mem ∧ z.regs rem ≤ tbl.length ∧
      (0 < z.regs rem → z.regs tabPtr = tabBase + 2 * (tbl.length - z.regs rem) ∧
        z.regs pow2 = 2 ^ z.regs rem ∧ z.regs acc + 2 ^ z.regs rem ≤ 2 ^ tbl.length) ∧
      z.regs acc + offset (tbl.drop (tbl.length - z.regs rem)) (z.regs gReg) =
        offset tbl g0
  wram_exec [code, init]
  wram_loop_invariant I measure (·.regs rem) cost 15
    [hTab, hRem, hPow, hG, Nat.sub_self, List.drop_zero, le_rfl]
  · rintro v m ⟨hm, hle, hpos, heq⟩ hlt
    obtain ⟨ht, hp, ha⟩ := hpos hlt
    have hk : tbl.length - v rem < tbl.length := by omega
    obtain ⟨hL, hR⟩ := hTable ⟨tbl.length - v rem, hk⟩
    have hdrop : tbl.drop (tbl.length - v rem) =
        tbl[tbl.length - v rem] :: tbl.drop (tbl.length - v rem + 1) :=
      List.drop_eq_getElem_cons hk
    have hDropLen : (tbl.drop (tbl.length - v rem + 1)).length = v rem - 1 := by
      simp only [List.length_drop]
      omega
    have hPowEq : 2 ^ v rem = 2 ^ (v rem - 1) + 2 ^ (v rem - 1) := by
      simpa [Nat.sub_add_cancel hlt] using (pow_succ 2 (v rem - 1)).trans (Nat.mul_two _)
    have hHalf : 2 ^ v rem / 2 = 2 ^ (v rem - 1) := by omega
    have hSum : Fits w (tbl[tbl.length - v rem].1 + tbl[tbl.length - v rem].2) :=
      hFitSums _ (List.getElem_mem hk)
    wram_exec [stepBody, stepPre, stepRight, hm, ht, hp, hL, hR, hHalf]
    · wram_simp [hdrop, offset, hDropLen, Nat.sub_add_cancel hlt, List.drop_length,
        show ¬v gReg ≤ tbl[tbl.length - v rem].1 by omega,
        show ¬v gReg ≤ tbl[tbl.length - v rem].1 + tbl[tbl.length - v rem].2 by omega] at heq ⊢
      exact ⟨⟨hm, Nat.zero_le _, False.elim, by omega⟩, hlt⟩
    · wram_simp [hdrop, offset, hDropLen,
        show ¬v gReg ≤ tbl[tbl.length - v rem].1 by omega,
        show v gReg ≤ tbl[tbl.length - v rem].1 + tbl[tbl.length - v rem].2 by omega] at heq ⊢
      rw [show tbl.length - (v rem - 1) = tbl.length - v rem + 1 by omega]
      exact ⟨⟨hm, by omega, fun _ => by omega, by omega⟩, by omega⟩
    · wram_simp [hdrop, offset, show v gReg ≤ tbl[tbl.length - v rem].1 by omega] at heq ⊢
      rw [show tbl.length - (v rem - 1) = tbl.length - v rem + 1 by omega]
      exact ⟨⟨hm, by omega, fun _ => by omega, by omega⟩, by omega⟩
  · rintro v m ⟨hm, hle, _, heq⟩ hstop
    have hz : v rem = 0 := by omega
    simp only [hz, Nat.sub_zero, List.drop_length, offset] at heq
    wram_exec [finish]
    · rw [ite_eq_right (by omega)] at heq
      wram_simp [hm, heq]
    · rw [ite_eq_left (by omega), Nat.add_zero] at heq
      wram_simp [hm, heq]
    · exact bound.of_le (by split at heq <;> omega)

end Cslib.WordRAM.FindLeafLoop
