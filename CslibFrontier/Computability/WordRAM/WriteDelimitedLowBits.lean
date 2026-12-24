/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Cslib.Computability.Encoding.Delimit
import CslibFrontier.Computability.WordRAM.DelimitedBlock
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.Fits

/-!
# Write the low-order bits of a number, delimited

A local job records the shift of its lane as a run of zeros followed by the bits of a lane index,
least significant first, in delimited form. The writer takes the number of zeros, the number of
bits and the index from registers and stores the code at the output cursor without a staging
buffer: a one and a zero for each leading zero, a one and a digit for each low-order bit of the
number, and a single zero at the end.

## Main definitions

* `code` writes `delimit (List.replicate p false ++ lowBits r v)` at the output cursor.

## Main results

* `exec` identifies the stored block with that code, advances the cursor past it and preserves
  the other memory cells, provided the end of the output fits in a word and, when there is a
  digit, half of the number does.
-/

public section

namespace Cslib.WordRAM.WriteDelimitedLowBits

open Cslib.Encoding Cslib.BitString

/-- Number of leading zeros still to write. -/
abbrev padding : Fin 7 := 0
/-- Number of low-order bits still to write. -/
abbrev width : Fin 7 := 1
/-- The part of the number whose bits are still to write. -/
abbrev value : Fin 7 := 2
/-- Next output address. -/
abbrev dst : Fin 7 := 3
private abbrev zero : Fin 7 := 4
private abbrev one : Fin 7 := 5
private abbrev bit : Fin 7 := 6

private def padBody : Code .exact 7 :=
  ram_exact[*dst ← one; dst ← dst + one; *dst ← zero; dst ← dst + one; padding ← padding - one]

private def bitBody : Code .exact 7 :=
  ram_exact[bit ← value &&& one; value ← value >>> one; *dst ← one; dst ← dst + one;
    *dst ← bit; dst ← dst + one; width ← width - one]

/-- Emit a one and a zero for each leading zero, a one and a digit for each low-order bit, then a
final zero. -/
def code : Code .exact 7 :=
  .seq (ram_exact[zero ← #0; one ← #1])
    (.seq (.loop (.lt zero padding) padBody)
      (.seq (.loop (.lt zero width) bitBody) (ram_exact[*dst ← zero; dst ← dst + one])))

private theorem pad_exec {w d : ℕ} (p : ℕ) (x : Data 7)
    (hp : x.regs padding = p) (hd : x.regs dst = d)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (room : Fits w (d + 2 * p)) :
    ∃ y, ExecWithin w (.loop (.lt zero padding) padBody) x y (7 * p + 2) ∧
      y.regs dst = d + 2 * p ∧
      Block.HoldsList d ((List.replicate p false).flatMap fun b => [1, b.toNat]) y.mem ∧
      ∀ i, i < d ∨ d + 2 * p ≤ i → y.mem i = x.mem i := by
  induction p generalizing d x with
  | zero =>
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hz, hp])).mono (by simp),
      by simpa using hd, Block.holdsList_nil _ _, fun _ _ => rfl⟩
  | succ p ih =>
    obtain ⟨u, run, up, ud, uz, uo, tag, digit, frame⟩ :
        ∃ u, ExecWithin w padBody x u 5 ∧ u.regs padding = p ∧ u.regs dst = d + 2 ∧
          u.regs zero = 0 ∧ u.regs one = 1 ∧ u.mem d = 1 ∧ u.mem (d + 1) = 0 ∧
          ∀ i, i < d ∨ d + 2 ≤ i → u.mem i = x.mem i := by
      have two : Fits w (d + 2) := by fits
      wram_exec [padBody, hp, hd, hz, ho, two]
      wram_simp [hz, ho, Nat.add_assoc]
      intro i hi
      wram_simp
    obtain ⟨y, rest, yd, data, keep⟩ := ih u up ud uz uo (by fits)
    refine ⟨y, (ExecWithin.loop_iter (by simp [Cond.holds_lt, hz, hp]) run rest).mono
      (by omega), by omega,
      data.tagged_cons ((keep d (by omega)).trans tag) ((keep (d + 1) (by omega)).trans digit),
      fun i hi => (keep i (by omega)).trans (frame i (by omega))⟩

private theorem bits_exec {w d : ℕ} (r v : ℕ) (x : Data 7)
    (hr : x.regs width = r) (hv : x.regs value = v) (hd : x.regs dst = d)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (half : 0 < r → Fits w (v / 2)) (room : Fits w (d + 2 * r)) :
    ∃ y, ExecWithin w (.loop (.lt zero width) bitBody) x y (9 * r + 2) ∧
      y.regs dst = d + 2 * r ∧
      Block.HoldsList d ((lowBits r v).flatMap fun b => [1, b.toNat]) y.mem ∧
      ∀ i, i < d ∨ d + 2 * r ≤ i → y.mem i = x.mem i := by
  induction r generalizing v d x with
  | zero =>
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hz, hr])).mono (by simp),
      by simpa using hd, by simpa [lowBits] using Block.holdsList_nil d x.mem, fun _ _ => rfl⟩
  | succ r ih =>
    have low : v &&& 1 = (v.testBit 0).toNat := by rw [Nat.toNat_testBit]; simp
    obtain ⟨u, run, ur, uv, ud, uz, uo, tag, digit, frame⟩ :
        ∃ u, ExecWithin w bitBody x u 7 ∧ u.regs width = r ∧ u.regs value = v / 2 ∧
          u.regs dst = d + 2 ∧ u.regs zero = 0 ∧ u.regs one = 1 ∧ u.mem d = 1 ∧
          u.mem (d + 1) = (v.testBit 0).toNat ∧
          ∀ i, i < d ∨ d + 2 ≤ i → u.mem i = x.mem i := by
      have two : Fits w (d + 2) := by fits
      wram_exec [bitBody, hr, hv, hd, ho, low, Nat.shiftRight_eq_div_pow, pow_one,
        half r.succ_pos, two]
      wram_simp [hz, ho, Nat.add_assoc]
      intro i hi
      wram_simp
    obtain ⟨y, rest, yd, data, keep⟩ := ih (v / 2) u ur uv ud uz uo
      (fun _ => (half r.succ_pos).of_le (Nat.div_le_self ..)) (by fits)
    have bits : lowBits (r + 1) v = v.testBit 0 :: lowBits r (v / 2) := by
      simp [lowBits, List.range_succ_eq_map, Nat.testBit_div_two]
    refine ⟨y, (ExecWithin.loop_iter (by simp [Cond.holds_lt, hz, hr]) run rest).mono
      (by omega), by omega, bits ▸
      data.tagged_cons ((keep d (by omega)).trans tag) ((keep (d + 1) (by omega)).trans digit),
      fun i hi => (keep i (by omega)).trans (frame i (by omega))⟩

/-- Write `delimit (List.replicate p false ++ lowBits r v)` at `d` in `7 * p + 9 * r + 8` steps,
advance the cursor past it and leave the other cells unchanged. The end of the output,
`d + 2 * (p + r) + 1`, must fit in a word. The digits are read off by halving `value`, so when
there is a digit, half of the number must fit in a word as well. -/
theorem exec {w d : ℕ} (p r v : ℕ) (x : Data 7)
    (hp : x.regs padding = p) (hr : x.regs width = r) (hv : x.regs value = v)
    (hd : x.regs dst = d) (half : 0 < r → Fits w (v / 2))
    (room : Fits w (d + (2 * (p + r) + 1))) :
    ∃ y, ExecWithin w code x y (7 * p + 9 * r + 8) ∧
      y.regs dst = d + (delimit (List.replicate p false ++ lowBits r v)).length ∧
      Block.HoldsList d ((delimit (List.replicate p false ++ lowBits r v)).map Bool.toNat)
        y.mem ∧
      ∀ i, i < d ∨ d + (delimit (List.replicate p false ++ lowBits r v)).length ≤ i →
        y.mem i = x.mem i := by
  have oneFit : Fits w 1 := by fits
  wram_exec [code]
  have padRoom : Fits w (d + 2 * p) := by fits
  have bitRoom : Fits w (d + 2 * p + 2 * r) := by fits
  wram_call (pad_exec p _ hp hd rfl rfl padRoom) framed
    with v₁ m₁ ⟨next₁, pad, keep₁⟩
  wram_call (bits_exec r v (d := d + 2 * p) ..) framed [hr, hv, next₁, half, bitRoom]
    with v₂ m₂ ⟨next₂, low, keep₂⟩
  wram_exec [next₂]
  wram_simp [length_delimit, Nat.add_assoc]
  have tagLen (bs : List Bool) : (bs.flatMap fun b => [1, b.toNat]).length = 2 * bs.length := by
    rw [List.length_flatMap_of_forall_length_eq (k := 2) (by intros; rfl), Nat.mul_comm]
  have len : (List.replicate p false ++ lowBits r v).length = p + r := by simp
  refine ⟨by rw [len]; omega, ?_, fun i hi => ?_⟩
  · have tagged := (pad.frame fun i _ hi => keep₂ i (.inl (by simpa [tagLen] using hi))).append
      (by simpa [tagLen] using low)
    rw [← List.flatMap_append] at tagged
    simpa [tagLen, len, Nat.mul_add, Nat.add_assoc] using tagged.delimit
  · rw [len] at hi
    wram_simp [Function.update_of_ne (show i ≠ d + (2 * p + 2 * r) by omega)]
    exact (keep₂ i (by omega)).trans (keep₁ i (by omega))

end Cslib.WordRAM.WriteDelimitedLowBits
