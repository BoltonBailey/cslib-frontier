/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import Cslib.Computability.Encoding.Basic
import CslibFrontier.Computability.WordRAM.DelimitedBlock
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.Nat.Bits.Halving

/-!
# Write a delimited natural number

A local job stores window parameters in binary. The writer takes a number
directly from a register and stores its tagged digits in increasing order
of significance. A single zero marks the end, including for the number zero.

## Main definitions

* `code` writes one natural number at the output cursor.

## Main results

* `exec` identifies the block with the delimited encoding of the number,
  advances the cursor and preserves the other memory cells.
-/

public section

namespace Cslib.WordRAM.WriteDelimitedNat

open Cslib.Encoding

/-- The part of the number still to encode. -/
abbrev value : Fin 5 := 0
/-- Next output address. -/
abbrev dst : Fin 5 := 1
private abbrev zero : Fin 5 := 2
private abbrev one : Fin 5 := 3
private abbrev bit : Fin 5 := 4

private def body : Code .exact 5 :=
  ram_exact[bit ← value &&& one; value ← value >>> one; *dst ← one;
    dst ← dst + one; *dst ← bit; dst ← dst + one]

/-- Emit a one and a digit for each nonzero suffix, then a final zero. -/
def code : Code .exact 5 :=
  .seq (ram_exact[one ← #1; zero ← #0])
    (.seq (.loop (.lt zero value) body) (ram_exact[*dst ← zero; dst ← dst + one]))

private theorem step {w d n : ℕ} (x : Data 5)
    (hv : x.regs value = n) (hd : x.regs dst = d)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (half : Fits w (n / 2)) (room : Fits w (d + 2)) :
    ∃ y, ExecWithin w body x y 6 ∧ y.regs value = n / 2 ∧ y.regs dst = d + 2 ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.mem d = 1 ∧
      y.mem (d + 1) = (decide (n % 2 = 1)).toNat ∧
      ∀ i, i < d ∨ d + 2 ≤ i → y.mem i = x.mem i := by
  have low : Fits w (n % 2) := room.of_le (by omega)
  have digit : n % 2 = (decide (n % 2 = 1)).toNat := by
    rw [Nat.mod_two_of_bodd]
    cases n.bodd <;> rfl
  wram_exec [body, hv, hd, ho, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, pow_one]
  wram_simp [hz, ho, Nat.add_assoc, ← digit]
  intro i hi
  wram_simp

private theorem loop_exec {w d : ℕ} (n : ℕ) (x : Data 5)
    (hv : x.regs value = n) (hd : x.regs dst = d)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (half : Fits w (n / 2)) (room : Fits w (d + 2 * n.bits.length)) :
    ∃ y, ExecWithin w (.loop (.lt zero value) body) x y (8 * n.bits.length + 2) ∧
      y.regs dst = d + 2 * n.bits.length ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      Block.HoldsList d (n.bits.flatMap fun b => [1, b.toNat]) y.mem ∧
      ∀ i, i < d ∨ d + 2 * n.bits.length ≤ i → y.mem i = x.mem i := by
  induction n using Nat.strong_induction_on generalizing d x with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact ⟨x, (ExecWithin.loop_exit (by simp [hz, hv])).mono (by simp),
        by simpa using hd, hz, ho, by simpa using Block.holdsList_nil d x.mem, fun _ _ => rfl⟩
    rw [ForMathlib.Nat.bits_of_pos pos] at room ⊢
    simp only [List.length_cons] at room ⊢
    obtain ⟨u, run, uv, ud, uz, uo, tag, digit, frame⟩ :=
      step x hv hd hz ho half (room.of_le (by omega))
    obtain ⟨y, rest, yd, yz, yo, data, keep⟩ := ih (n / 2) (Nat.div_lt_self pos (by decide))
      u uv ud uz uo (half.of_le (Nat.div_le_self ..)) (room.of_le (by omega))
    refine ⟨y, (ExecWithin.loop_iter (by simp [hz, hv, pos]) run rest).mono
      (by omega), by omega, yz, yo,
      data.tagged_cons ((keep d (by omega)).trans tag) ((keep (d + 1) (by omega)).trans digit),
      fun i hi => (keep i (by omega)).trans (frame i (by omega))⟩

/-- Write `delimit (encNat n)` at `d` in `8 * n.bits.length + 6` ticks, advance the cursor past
it and leave the other cells unchanged. Only the shifted value is written back into the input
register. The cursor bound supplies the constant one even when there are no digits. -/
theorem exec {w d : ℕ} (n : ℕ) (x : Data 5)
    (hv : x.regs value = n) (hd : x.regs dst = d)
    (half : Fits w (n / 2)) (room : Fits w (d + (2 * n.bits.length + 1))) :
    ∃ y, ExecWithin w code x y (8 * n.bits.length + 6) ∧
      y.regs dst = d + (delimit (encNat n)).length ∧
      Block.HoldsList d ((delimit (encNat n)).map Bool.toNat) y.mem ∧
      ∀ i, i < d ∨ d + (delimit (encNat n)).length ≤ i → y.mem i = x.mem i := by
  have oneFit : Fits w 1 := room.of_le (by omega)
  rw [encNat_apply]
  wram_exec [code]
  wram_call (loop_exec n _ hv hd rfl rfl half (room.of_le (by omega)))
    with z ⟨next, hz, ho, data, keep⟩
  wram_exec [next, hz, ho]
  wram_simp [length_delimit, Nat.add_assoc]
  exact ⟨data.delimit, fun i hi => by have eq := keep i (by omega); wram_simp [eq]⟩

end Cslib.WordRAM.WriteDelimitedNat
