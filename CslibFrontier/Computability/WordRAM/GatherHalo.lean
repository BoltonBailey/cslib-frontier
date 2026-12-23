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
# Gather the halo words of a lane

The local directory stores a table of offsets, masks and strides. A lane
selects one word from each row and writes the words in table order.

## Main definitions

* `address` selects the word of a row by masking the lane with XOR.
* `code` gathers the selected words into a contiguous block.

## Main results

* `exec` gives the output block, its end address and the memory frame.
-/

public section

namespace Cslib.WordRAM.GatherHalo

/-- Address of the next descriptor. -/
abbrev tblPtr : Fin 10 := 0
/-- Base address of the source array. -/
abbrev cBBase : Fin 10 := 1
/-- Lane used to select the source words. -/
abbrev sVal : Fin 10 := 2
/-- Address of the next output cell. -/
abbrev dst : Fin 10 := 3
/-- Number of descriptors still to read. -/
abbrev rem : Fin 10 := 4
private abbrev zero : Fin 10 := 5
private abbrev one : Fin 10 := 6
private abbrev baseR : Fin 10 := 7
private abbrev xRow : Fin 10 := 8
private abbrev strideR : Fin 10 := 9

private def init : Code .exact 10 :=
  ram_exact[zero ← #0; one ← #1]

private def body : Code .exact 10 :=
  ram_exact[baseR ← *tblPtr; tblPtr ← tblPtr + one;
    xRow ← *tblPtr; tblPtr ← tblPtr + one;
    strideR ← *tblPtr; tblPtr ← tblPtr + one;
    xRow ← xRow ^^^ sVal; xRow ← xRow * strideR;
    xRow ← baseR + xRow; xRow ← cBBase + xRow;
    xRow ← *xRow; *dst ← xRow; dst ← dst + one; rem ← rem - one]

/-- Copy `rem` affine-XOR halo entries from `cBBase` into `dst`, advancing `dst` by `rem`. -/
def code : Code .exact 10 :=
  .seq init (.loop (.lt zero rem) body)

/-- Address of the halo word selected by a lane and its affine-XOR descriptor. -/
abbrev address (base lane : ℕ) (entry : ℕ × ℕ × ℕ) : ℕ :=
  let (offset, mask, stride) := entry
  base + (offset + (mask ^^^ lane) * stride)

/-- Gather in at most sixteen ticks per row plus four. Each source word must
survive the earlier stores. The output may start at the descriptor table. -/
theorem exec {w : ℕ} (tblBase cB0 s0 dst0 : ℕ) (entries : List (ℕ × ℕ × ℕ)) (x : Data 10)
    (hTbl : x.regs tblPtr = tblBase) (hCB : x.regs cBBase = cB0)
    (hS : x.regs sVal = s0) (hDst : x.regs dst = dst0) (hRem : x.regs rem = entries.length)
    (image : Block.HoldsList tblBase (Block.tripleWords entries) x.mem)
    (hFitTbl : Fits w (tblBase + 3 * entries.length))
    (hFitDst : Fits w (dst0 + entries.length))
    (hFitXor : ∀ e ∈ entries,
      let (_, mask, _) := e
      Fits w (mask ^^^ s0))
    (hFitAddr : ∀ e ∈ entries, Fits w (address cB0 s0 e))
    (hDisjTbl : tblBase + 3 * entries.length ≤ dst0 ∨ dst0 ≤ tblBase)
    (hDisjCB : ∀ i : Fin entries.length,
      let a := address cB0 s0 entries[i.val]
      a < dst0 ∨ dst0 + i.val ≤ a)
    (hFit1 : Fits w 1) :
    ∃ y, ExecWithin w code x y (16 * entries.length + 4) ∧
      y.regs dst = dst0 + entries.length ∧
      Block.HoldsList dst0 (entries.map fun e => x.mem (address cB0 s0 e)) y.mem ∧
      (∀ a, a < dst0 ∨ dst0 + entries.length ≤ a → y.mem a = x.mem a) := by
  have hEntries := Block.holdsList_triples_iff.mp image
  apply WP.exists_execWithin
  unfold code
  wram_exec [init, hFit1]
  let I (z : Data 10) : Prop :=
    ∃ k ≤ entries.length, z.regs tblPtr = tblBase + 3 * k ∧ z.regs dst = dst0 + k ∧
      z.regs rem = entries.length - k ∧
      (∀ i : Fin entries.length, i.val < k →
        z.mem (dst0 + i.val) = x.mem (address cB0 s0 entries[i.val])) ∧
      (∀ a, a < dst0 ∨ dst0 + k ≤ a → z.mem a = x.mem a)
  wram_loop_invariant I measure (fun z => z.regs rem) cost 14 [hTbl, hCB, hS, hDst, hRem]
  · refine ⟨0, Nat.zero_le _, ?_⟩
    wram_simp
    simp
  · rintro v m ⟨k, hk, ht, hd, hr, hPrev, hFr⟩ hlt
    have hklt : k < entries.length := by omega
    set e := entries[k]
    have heMem : e ∈ entries := List.getElem_mem hklt
    have hTblFr (j : ℕ) (hj : j < 3) : m (tblBase + 3 * k + j) = x.mem (tblBase + 3 * k + j) :=
      hFr _ (by rcases hDisjTbl with h | h <;> omega)
    obtain ⟨offset, mask, stride⟩ := hEntries ⟨k, hklt⟩
    have hE0 : m (tblBase + 3 * k) = e.1 := (Nat.add_zero _ ▸ hTblFr 0 (by omega)).trans offset
    have hE1 : m (tblBase + 3 * k + 1) = e.2.1 := (hTblFr 1 (by omega)).trans mask
    have hE2 : m (tblBase + 3 * k + 2) = e.2.2 := (hTblFr 2 (by omega)).trans stride
    have hCBAt : m (address cB0 s0 e) = x.mem (address cB0 s0 e) :=
      hFr _ (hDisjCB ⟨k, hklt⟩)
    have hFitA := hFitAddr e heMem
    dsimp only [address] at hCBAt hFitA
    have hFitS := hFitA.of_le (Nat.le_add_left ..)
    wram_exec [body, ht, hCB, hS, hd, hr, hE0, hE1, hE2, hCBAt,
      hFitXor e heMem, hFitS.of_le (Nat.le_add_left ..), hFitS, hFitA, hFitTbl, hFitDst]
    wram_simp
    refine ⟨⟨k + 1, by omega, by omega, by omega, by omega, fun i hi => ?_, fun a ha => ?_⟩,
      by omega⟩
    · by_cases hik : i.val = k
      · rw [show entries[i.val] = e by simp only [e, hik], hik]
        wram_simp
      · wram_simp [hPrev i (by omega)]
    · wram_simp [hFr a (by omega)]
  · rintro v m ⟨k, hk, _, hd, hr, hPrev, hFr⟩ hstop
    obtain rfl : k = entries.length := by omega
    refine ⟨by simp [Nat.mul_comm], hd, ?_, hFr⟩
    intro i
    have hi : i.val < entries.length := by simpa using i.isLt
    change m (dst0 + i.val) = (entries.map fun e => x.mem (address cB0 s0 e))[i.val]
    rw [List.getElem_map]
    exact hPrev ⟨i.val, hi⟩ hi

end Cslib.WordRAM.GatherHalo
