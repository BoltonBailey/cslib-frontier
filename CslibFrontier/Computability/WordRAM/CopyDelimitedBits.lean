/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import Cslib.Computability.Encoding.Delimit
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Delimit a block of bits in memory

A local job description embeds a variable-length window. Each bit is
preceded by a one and a single zero ends the field.

## Main definitions

* `code` reads one cell and writes two cells per iteration.

## Main results

* `exec` identifies the encoded output, next cursor and unchanged memory.
-/

public section

namespace Cslib.WordRAM.CopyDelimitedBits

open Cslib.Encoding

/-- Address of the first input bit. -/
abbrev src : Fin 6 := 0
/-- Output cursor, advanced past the terminator. -/
abbrev dst : Fin 6 := 1
/-- Number of input bits. -/
abbrev count : Fin 6 := 2
private abbrev one : Fin 6 := 3
private abbrev zero : Fin 6 := 4
private abbrev tmp : Fin 6 := 5

private def body : Code .exact 6 :=
  ram_exact[tmp ← *src; *dst ← one; dst ← dst + one; *dst ← tmp; dst ← dst + one;
    src ← src + one; count ← count - one]

/-- Copy the source with a tag before each bit, then write the delimiter. -/
def code : Code .exact 6 :=
  .seq (ram_exact[one ← #1; zero ← #0])
    (.seq (.loop (.lt zero count) body) (ram_exact[*dst ← zero; dst ← dst + one]))

private theorem step {w a d n : ℕ} (b : Bool) (x : Data 6)
    (ha : x.regs src = a) (hd : x.regs dst = d) (hr : x.regs count = n + 1)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (head : x.mem a = b.toNat)
    (hn : Fits w n) (hs : Fits w (a + 1)) (ht : Fits w (d + 2)) :
    ∃ y, ExecWithin w body x y 7 ∧ y.regs src = a + 1 ∧ y.regs dst = d + 2 ∧
      y.regs count = n ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      y.mem d = 1 ∧ y.mem (d + 1) = b.toNat ∧
      ∀ i, i < d ∨ d + 2 ≤ i → y.mem i = x.mem i := by
  wram_exec [body, ha, hd, hr, ho, head]
  wram_simp [hz, ho, Nat.add_assoc]
  intro i hi
  wram_simp

private theorem loop_exec {w a d : ℕ} (bs : List Bool) (x : Data 6)
    (ha : x.regs src = a) (hd : x.regs dst = d) (hr : x.regs count = bs.length)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (input : Block.HoldsList a (bs.map Bool.toNat) x.mem)
    (hs : Fits w (a + bs.length)) (ht : Fits w (d + 2 * bs.length))
    (sep : a + bs.length ≤ d ∨ d + bs.length ≤ a + 1) :
    ∃ y, ExecWithin w (.loop (.lt zero count) body) x y (9 * bs.length + 2) ∧
      y.regs dst = d + 2 * bs.length ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      Block.HoldsList d (bs.flatMap fun b => [1, b.toNat]) y.mem ∧
      ∀ i, i < d ∨ d + 2 * bs.length ≤ i → y.mem i = x.mem i := by
  induction bs generalizing a d x with
  | nil =>
    exact ⟨x, ExecWithin.loop_exit (by simp [Cond.holds_lt, hz, hr]), by simpa using hd,
      hz, ho, Block.holdsList_nil _ _, fun _ _ => rfl⟩
  | cons b bs ih =>
    rw [List.map_cons, Block.holdsList_cons_iff] at input
    simp only [List.length_cons] at hs ht sep ⊢
    obtain ⟨u, run, ua, ud, un, uz, uo, tag, bit, frame⟩ :=
      step b x ha hd hr hz ho input.1 (hs.of_le (by omega)) (hs.of_le (by omega))
        (ht.of_le (by omega))
    have tail := input.2.frame (mem' := u.mem) fun i lo hi => frame i (by
      rw [List.length_map] at hi
      omega)
    obtain ⟨y, rest, yd, yz, yo, data, keep⟩ := ih u ua ud un uz uo tail
      (hs.of_le (by omega)) (ht.of_le (by omega)) (by omega)
    refine ⟨y, (ExecWithin.loop_iter (by simp [Cond.holds_lt, hz, hr]) run rest).mono
      (by omega), by omega, yz, yo, ?_,
      fun i hi => (keep i (by omega)).trans (frame i (by omega))⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, Block.holdsList_cons_iff]
    exact ⟨(keep d (by omega)).trans tag, (keep (d + 1) (by omega)).trans bit, data⟩

/-- Copy in either memory order. Earlier writes may overlap cells already read.
In particular the terminator may overlap
the source after the final read. -/
theorem exec {w a d : ℕ} (bs : List Bool) (x : Data 6)
    (ha : x.regs src = a) (hd : x.regs dst = d) (hr : x.regs count = bs.length)
    (input : Block.HoldsList a (bs.map Bool.toNat) x.mem)
    (hs : Fits w (a + bs.length)) (ht : Fits w (d + (2 * bs.length + 1)))
    (sep : a + bs.length ≤ d ∨ d + bs.length ≤ a + 1) :
    ∃ y, ExecWithin w code x y (9 * bs.length + 6) ∧
      y.regs dst = d + (delimit bs).length ∧
      Block.HoldsList d ((delimit bs).map Bool.toNat) y.mem ∧
      ∀ i, i < d ∨ d + (delimit bs).length ≤ i → y.mem i = x.mem i := by
  have oneFit : Fits w 1 := ht.of_le (by omega)
  wram_exec [code]
  wram_call (loop_exec bs _ ha hd hr rfl rfl input hs (ht.of_le (by omega)) sep)
    with z ⟨next, hz, ho, data, keep⟩
  wram_exec [next, hz, ho]
  wram_simp [length_delimit, Nat.add_assoc]
  have len : (bs.flatMap fun b => [1, b.toNat]).length = 2 * bs.length := by
    rw [List.length_flatMap_of_forall_length_eq (k := 2) (by intros; rfl), Nat.mul_comm]
  refine ⟨?_, fun i hi => by have eq := keep i (by omega); wram_simp [eq]⟩
  simpa only [delimit, List.map_append, List.map_flatMap, Function.comp_def, List.map_cons,
    List.map_nil, Bool.toNat_true, Bool.toNat_false, len] using data.append_one 0

end Cslib.WordRAM.CopyDelimitedBits
