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
import CslibFrontier.Computability.WordRAM.WriteDelimitedNat
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.Bits.Halving
import CslibFrontier.Tactic.Fits

/-!
# Write lists of natural numbers

A local job stores lists of numbers with the list code `encList encNat`, which concatenates the
delimited binary codes of the entries, and some of its fields delimit that list code once more.
Three writers emit these fields at an output cursor while reading the entries in order.

`WriteNatList.code` reads the entries from a memory block and writes each one with
`WriteDelimitedNat.code`. The two doubly delimited writers emit `[1, 1, 1, b]` for each digit `b`,
then `[1, 0]` after each entry and a single zero at the end, so no staging buffer holds the inner
list code. They run the same loop and differ only in where an entry comes from: a memory block for
`WriteDelimitedNatList.code`, or the source cursor itself for `WriteDelimitedRange.code`, which
writes the consecutive numbers `List.range' start len`.

## Main definitions

* `WriteNatList.code`: write `encList encNat xs` from a memory block.
* `WriteDelimitedNatList.code`: write `delimit (encList encNat xs)` from a memory block.
* `WriteDelimitedRange.code`: write `delimit (encList encNat (List.range' start len))`.

## Main results

* `WriteNatList.exec`, `WriteDelimitedNatList.exec`, `WriteDelimitedRange.exec`: each program
  stores its code at the output cursor, advances the cursor past it and leaves the other memory
  cells unchanged.
-/

public section

namespace Cslib.WordRAM

open Cslib.Encoding

/-- Each iteration takes the next entry, writes its block and advances both cursors. A memory
source must lie outside the output, since entries are read after earlier blocks are written. -/
private theorem write_list {r w : ℕ} {src dst count zero : Fin r} {body : Code .exact r}
    (indirect : Bool) (P : Data r → Prop) (block : ℕ → List ℕ) (cost : ℕ → ℕ)
    (step : ∀ v n a d (z : Data r), z.regs src = a → z.regs dst = d →
      z.regs count = n + 1 → z.regs zero = 0 → P z →
      (if indirect then z.mem a else a) = v → Fits w (v / 2) → Fits w n → Fits w (a + 1) →
      Fits w (d + (block v).length) →
      ∃ y, ExecWithin w body z y (cost v) ∧ y.regs src = a + 1 ∧
        y.regs dst = d + (block v).length ∧ y.regs count = n ∧ y.regs zero = 0 ∧ P y ∧
        Block.HoldsList d (block v) y.mem ∧
        ∀ i, i < d ∨ d + (block v).length ≤ i → y.mem i = z.mem i)
    (xs : List ℕ) {a d : ℕ} (x : Data r)
    (ha : x.regs src = a) (hd : x.regs dst = d) (hc : x.regs count = xs.length)
    (hz : x.regs zero = 0) (hP : P x)
    (input : ∀ i (hi : i < xs.length), (if indirect then x.mem (a + i) else a + i) = xs[i])
    (half : ∀ v ∈ xs, Fits w (v / 2)) (hs : Fits w (a + xs.length))
    (room : Fits w (d + (xs.flatMap block).length))
    (sep : indirect → a + xs.length ≤ d ∨ d + (xs.flatMap block).length ≤ a) :
    ∃ y, ExecWithin w (.loop (.lt zero count) body) x y
        ((xs.map fun v => cost v + 2).sum + 2) ∧
      y.regs dst = d + (xs.flatMap block).length ∧ y.regs zero = 0 ∧ P y ∧
      Block.HoldsList d (xs.flatMap block) y.mem ∧
      ∀ i, i < d ∨ d + (xs.flatMap block).length ≤ i → y.mem i = x.mem i := by
  induction xs generalizing a d x with
  | nil =>
    exact ⟨x, ExecWithin.loop_exit (by simp [Cond.holds_lt, hz, hc]), by simpa using hd, hz, hP,
      Block.holdsList_nil _ _, fun _ _ => rfl⟩
  | cons v xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at hs room sep ⊢
    have head := input 0 (Nat.succ_pos _)
    rw [Nat.add_zero] at head
    obtain ⟨u, run, ua, ud, uc, uz, uP, data, frame⟩ :=
      step v xs.length a d x ha hd hc hz hP head (half v (by simp)) (by fits)
        (by fits) (by fits)
    have tail (i) (hi : i < xs.length) :
        (if indirect then u.mem (a + 1 + i) else a + 1 + i) = xs[i] := by
      have h := input (i + 1) (by simp only [List.length_cons]; omega)
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      cases indirect <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      · simpa using h
      · rw [frame _ (by have := sep rfl; omega)]
        simpa using h
    obtain ⟨y, rest, yd, yz, yP, data', keep⟩ := ih u ua ud uc uz uP tail
      (fun u hu => half u (List.mem_cons_of_mem _ hu)) (by fits)
      (by fits) (fun h => by have := sep h; omega)
    refine ⟨y, (ExecWithin.loop_iter (by simp [Cond.holds_lt, hz, hc]) run rest).mono
        (by simp only [List.map_cons, List.sum_cons]; omega), by omega, yz, yP,
      (data.frame fun i _ hi => keep i (.inl hi)).append data',
      fun i hi => (keep i (by omega)).trans (frame i (by omega))⟩

namespace WriteNatList

/-- Address of the next entry. -/
abbrev src : Fin 8 := 0
/-- Next output address. -/
abbrev dst : Fin 8 := 1
/-- Number of entries still to write. -/
abbrev count : Fin 8 := 2
private abbrev value : Fin 8 := 3
private abbrev one : Fin 8 := 4
private abbrev zero : Fin 8 := 7

/-- The number writer works on `value` and `dst`, with scratch registers `4`, `5` and `6`. The
constant one is set again in every iteration, since the number writer reuses its register. -/
private def body : Code .exact 8 :=
  .seq (ram_exact[one ← #1; value ← *src; src ← src + one; count ← count - one])
    (WriteDelimitedNat.code.rename ![value, dst, 4, 5, 6])

/-- Write the delimited code of each remaining entry. -/
def code : Code .exact 8 :=
  .seq (ram_exact[zero ← #0]) (.loop (.lt zero count) body)

private theorem step {w : ℕ} (v n a d : ℕ) (x : Data 8)
    (ha : x.regs src = a) (hd : x.regs dst = d) (hc : x.regs count = n + 1)
    (hz : x.regs zero = 0) (head : x.mem a = v) (half : Fits w (v / 2)) (hn : Fits w n)
    (hs : Fits w (a + 1)) (room : Fits w (d + ((delimit (encNat v)).map Bool.toNat).length)) :
    ∃ y, ExecWithin w body x y (8 * v.bits.length + 10) ∧ y.regs src = a + 1 ∧
      y.regs dst = d + ((delimit (encNat v)).map Bool.toNat).length ∧ y.regs count = n ∧
      y.regs zero = 0 ∧ Block.HoldsList d ((delimit (encNat v)).map Bool.toNat) y.mem ∧
      ∀ i, i < d ∨ d + ((delimit (encNat v)).map Bool.toNat).length ≤ i →
        y.mem i = x.mem i := by
  rw [List.length_map, length_delimit, encNat_apply] at room ⊢
  have oneFit : Fits w 1 := by fits
  wram_exec [body, ha, hc, head]
  wram_call (WriteDelimitedNat.exec v) renamed [hd, half, room]
    with y ⟨⟨yd, data, keep⟩, regs⟩
  refine ⟨by omega, ?_⟩
  wram_simp [regs, hz]
  rw [length_delimit] at yd
  exact ⟨yd, data, fun i hi => by
    have eq := keep i (by simpa only [length_delimit, encNat_apply] using hi)
    wram_simp [eq]⟩

/-- Write `encList encNat xs` at `d` from the block at `a` in
`(xs.map fun v => 8 * v.bits.length + 12).sum + 3` ticks, advance the cursor past it and leave
the other cells unchanged. The source block may lie on either side of the output. -/
theorem exec {w a d : ℕ} (xs : List ℕ) (x : Data 8)
    (ha : x.regs src = a) (hd : x.regs dst = d) (hc : x.regs count = xs.length)
    (input : Block.HoldsList a xs x.mem)
    (half : ∀ v ∈ xs, Fits w (v / 2)) (hs : Fits w (a + xs.length))
    (room : Fits w (d + (encList encNat xs).length))
    (sep : a + xs.length ≤ d ∨ d + (encList encNat xs).length ≤ a) :
    ∃ y, ExecWithin w code x y ((xs.map fun v => 8 * v.bits.length + 12).sum + 3) ∧
      y.regs dst = d + (encList encNat xs).length ∧
      Block.HoldsList d ((encList encNat xs).map Bool.toNat) y.mem ∧
      ∀ i, i < d ∨ d + (encList encNat xs).length ≤ i → y.mem i = x.mem i := by
  have blocks : (xs.flatMap fun v => (delimit (encNat v)).map Bool.toNat) =
      (encList encNat xs).map Bool.toNat := (List.map_flatMap ..).symm
  have len := congrArg List.length blocks
  rw [List.length_map] at len
  wram_exec [code]
  wram_call (write_list (a := a) (d := d) true (fun _ => True)
      (fun v => (delimit (encNat v)).map Bool.toNat) (fun v => 8 * v.bits.length + 10)
      (fun v n a d z ha hd hc hz _ head half hn hs room => by
        obtain ⟨y, run, h⟩ := step v n a d z ha hd hc hz head half hn hs room
        exact ⟨y, run, h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial, h.2.2.2.2⟩)
      xs _ (by wram_simp [ha]) (by wram_simp [hd]) (by wram_simp [hc]) (by wram_simp) trivial
      input.get half hs (by rwa [len]) (fun _ => by rwa [len]))
    with y ⟨yd, -, -, data, keep⟩
  rw [len] at yd keep
  rw [blocks] at data
  refine ⟨?_, yd, data, fun i hi => by wram_simp [keep i hi]⟩
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

end WriteNatList

namespace WriteDelimitedNatList

/-- Source cursor: the address of the next entry, or the next entry itself for a range. -/
abbrev src : Fin 7 := 0
/-- Next output address. -/
abbrev dst : Fin 7 := 1
/-- Number of entries still to write. -/
abbrev count : Fin 7 := 2
private abbrev zero : Fin 7 := 3
private abbrev one : Fin 7 := 4
private abbrev value : Fin 7 := 5
private abbrev bit : Fin 7 := 6

/-- Emit the low digit of the value behind three tags and halve the value. -/
private def digit : Code .exact 7 :=
  ram_exact[bit ← value &&& one; value ← value >>> one;
    *dst ← one; dst ← dst + one; *dst ← one; dst ← dst + one;
    *dst ← one; dst ← dst + one; *dst ← bit; dst ← dst + one]

/-- Take the next entry from memory or from the source cursor. -/
private def load (indirect : Bool) : Code .exact 7 :=
  if indirect then ram_exact[value ← *src] else ram_exact[value ← src]

private def entry (indirect : Bool) : Code .exact 7 :=
  .seq (load indirect) <| .seq (ram_exact[src ← src + one; count ← count - one]) <|
    .seq (.loop (.lt zero value) digit)
      (ram_exact[*dst ← one; dst ← dst + one; *dst ← zero; dst ← dst + one])

private def writer (indirect : Bool) : Code .exact 7 :=
  .seq (ram_exact[one ← #1; zero ← #0])
    (.seq (.loop (.lt zero count) (entry indirect)) (ram_exact[*dst ← zero; dst ← dst + one]))

/-- Write the doubly delimited list code of the memory block at the source cursor. -/
def code : Code .exact 7 := writer true

private theorem digit_step {w d n : ℕ} (x : Data 7)
    (hv : x.regs value = n) (hd : x.regs dst = d) (ho : x.regs one = 1)
    (half : Fits w (n / 2)) (room : Fits w (d + 4)) :
    ∃ y, ExecWithin w digit x y 10 ∧ y.regs value = n / 2 ∧ y.regs dst = d + 4 ∧
      y.regs zero = x.regs zero ∧ y.regs one = 1 ∧
      Block.HoldsList d [1, 1, 1, n % 2] y.mem ∧ ∀ i, i < d ∨ d + 4 ≤ i → y.mem i = x.mem i := by
  have low : Fits w (n % 2) := by fits
  wram_exec [digit, hv, hd, ho, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, pow_one]
  wram_simp [ho, Nat.add_assoc]
  refine ⟨?_, fun i hi => by wram_simp⟩
  simp [Block.holdsList_cons_iff, Block.holdsList_nil]

private theorem digits_exec {w d : ℕ} (n : ℕ) (x : Data 7)
    (hv : x.regs value = n) (hd : x.regs dst = d) (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (half : Fits w (n / 2)) (room : Fits w (d + 4 * n.bits.length)) :
    ∃ y, ExecWithin w (.loop (.lt zero value) digit) x y (12 * n.bits.length + 2) ∧
      y.regs dst = d + 4 * n.bits.length ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      Block.HoldsList d (n.bits.flatMap fun b => [1, 1, 1, b.toNat]) y.mem ∧
      ∀ i, i < d ∨ d + 4 * n.bits.length ≤ i → y.mem i = x.mem i := by
  induction n using Nat.strong_induction_on generalizing d x with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact ⟨x, (ExecWithin.loop_exit (by simp [hz, hv])).mono (by simp),
        by simpa using hd, hz, ho, by simpa using Block.holdsList_nil d x.mem, fun _ _ => rfl⟩
    rw [ForMathlib.Nat.bits_of_pos pos] at room ⊢
    simp only [List.length_cons] at room ⊢
    obtain ⟨u, run, uv, ud, uz, uo, tag, frame⟩ := digit_step x hv hd ho half (by fits)
    obtain ⟨y, rest, yd, yz, yo, data, keep⟩ := ih (n / 2) (Nat.div_lt_self pos (by decide))
      u uv ud (uz.trans hz) uo (by fits) (by fits)
    refine ⟨y, (ExecWithin.loop_iter (by simp [hz, hv, pos]) run rest).mono (by omega),
      by omega, yz, yo, ?_, fun i hi => (keep i (by omega)).trans (frame i (by omega))⟩
    have bit : (decide (n % 2 = 1)).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [List.flatMap_cons, bit]
    exact (tag.frame fun i _ hi => keep i (.inl hi)).append data

/-- The cells of one entry of the doubly delimited list code. -/
private theorem tagged_delimit (bs : List Bool) :
    ((delimit bs).flatMap fun b => [1, b.toNat]) =
      bs.flatMap (fun b => [1, 1, 1, b.toNat]) ++ [1, 0] := by
  simp [delimit, List.flatMap_append, List.flatMap_assoc]

private theorem entry_step (indirect : Bool) {w : ℕ} (v n a d : ℕ) (x : Data 7)
    (ha : x.regs src = a) (hd : x.regs dst = d) (hc : x.regs count = n + 1)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (head : (if indirect then x.mem a else a) = v)
    (half : Fits w (v / 2)) (hn : Fits w n) (hs : Fits w (a + 1))
    (room : Fits w (d + ((delimit (encNat v)).flatMap fun b => [1, b.toNat]).length)) :
    ∃ y, ExecWithin w (entry indirect) x y (12 * v.bits.length + 9) ∧ y.regs src = a + 1 ∧
      y.regs dst = d + ((delimit (encNat v)).flatMap fun b => [1, b.toNat]).length ∧
      y.regs count = n ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      Block.HoldsList d ((delimit (encNat v)).flatMap fun b => [1, b.toNat]) y.mem ∧
      ∀ i, i < d ∨ d + ((delimit (encNat v)).flatMap fun b => [1, b.toNat]).length ≤ i →
        y.mem i = x.mem i := by
  have len : (v.bits.flatMap fun b => [1, 1, 1, b.toNat]).length = 4 * v.bits.length := by
    rw [List.length_flatMap_of_forall_length_eq (k := 4) (by intros; rfl), Nat.mul_comm]
  rw [encNat_apply, tagged_delimit, List.length_append, len] at room ⊢
  simp only [List.length_cons, List.length_nil] at room ⊢
  have loaded : ExecWithin w (load indirect) x (x.set value v) 1 := by
    cases indirect <;> simp only [Bool.false_eq_true, ↓reduceIte] at head <;> subst head ha
    exacts [ExecWithin.copy, ExecWithin.load]
  wram_exec [entry]
  refine WP.of_execWithin loaded ?_
  wram_exec [ha, hc, ho]
  wram_call (digits_exec (d := d) v _ rfl (by wram_simp [hd]) (by wram_simp [hz])
      (by wram_simp [ho]) half (by fits))
    with y ⟨yd, yz, yo, data, keep⟩
  wram_exec [yd, yz, yo]
  wram_simp [Nat.add_assoc]
  refine ⟨by regs_frame, by regs_frame, yz, yo,
    by simpa [len, Nat.add_assoc] using (data.append_one 1).append_one 0, fun i hi => ?_⟩
  have eq := keep i (by omega)
  wram_simp [eq]

private theorem writer_exec (indirect : Bool) {w a d : ℕ} (xs : List ℕ) (x : Data 7)
    (ha : x.regs src = a) (hd : x.regs dst = d) (hc : x.regs count = xs.length)
    (input : ∀ i (hi : i < xs.length), (if indirect then x.mem (a + i) else a + i) = xs[i])
    (half : ∀ v ∈ xs, Fits w (v / 2)) (hs : Fits w (a + xs.length))
    (room : Fits w (d + (delimit (encList encNat xs)).length))
    (sep : indirect → a + xs.length ≤ d ∨ d + (delimit (encList encNat xs)).length ≤ a) :
    ∃ y, ExecWithin w (writer indirect) x y
        ((xs.map fun v => 12 * v.bits.length + 11).sum + 6) ∧
      y.regs dst = d + (delimit (encList encNat xs)).length ∧
      Block.HoldsList d ((delimit (encList encNat xs)).map Bool.toNat) y.mem ∧
      ∀ i, i < d ∨ d + (delimit (encList encNat xs)).length ≤ i → y.mem i = x.mem i := by
  have blocks : (xs.flatMap fun v => (delimit (encNat v)).flatMap fun b => [1, b.toNat]) =
      (encList encNat xs).flatMap fun b => [1, b.toNat] := (List.flatMap_assoc ..).symm
  have len : (xs.flatMap fun v => (delimit (encNat v)).flatMap fun b => [1, b.toNat]).length =
      2 * (encList encNat xs).length := by
    rw [blocks, List.length_flatMap_of_forall_length_eq (k := 2) (by intros; rfl), Nat.mul_comm]
  rw [length_delimit] at room sep ⊢
  have oneFit : Fits w 1 := by fits
  wram_exec [writer]
  wram_call (write_list (a := a) (d := d) indirect (fun z => z.regs one = 1)
      (fun v => (delimit (encNat v)).flatMap fun b => [1, b.toNat])
      (fun v => 12 * v.bits.length + 9)
      (fun v n a d z ha hd hc hz ho head half hn hs room =>
        entry_step indirect v n a d z ha hd hc hz ho head half hn hs room)
      xs _ (by wram_simp [ha]) (by wram_simp [hd]) (by wram_simp [hc]) (by wram_simp)
      (by wram_simp) (fun i hi => by wram_simp [input i hi]) half hs
      (by fits) (fun h => by have := sep h; omega))
    with z ⟨next, hz, ho, data, keep⟩
  rw [len] at next keep
  rw [blocks] at data
  wram_exec [next, hz, ho]
  wram_simp [Nat.add_assoc]
  refine ⟨by omega, data.delimit, fun i hi => ?_⟩
  have eq := keep i (by omega)
  wram_simp [eq]

/-- Write `delimit (encList encNat xs)` at `d` from the block at `a` in
`(xs.map fun v => 12 * v.bits.length + 11).sum + 6` ticks, advance the cursor past it and leave
the other cells unchanged. The source block may lie on either side of the output. -/
theorem exec {w a d : ℕ} (xs : List ℕ) (x : Data 7)
    (ha : x.regs src = a) (hd : x.regs dst = d) (hc : x.regs count = xs.length)
    (input : Block.HoldsList a xs x.mem)
    (half : ∀ v ∈ xs, Fits w (v / 2)) (hs : Fits w (a + xs.length))
    (room : Fits w (d + (delimit (encList encNat xs)).length))
    (sep : a + xs.length ≤ d ∨ d + (delimit (encList encNat xs)).length ≤ a) :
    ∃ y, ExecWithin w code x y ((xs.map fun v => 12 * v.bits.length + 11).sum + 6) ∧
      y.regs dst = d + (delimit (encList encNat xs)).length ∧
      Block.HoldsList d ((delimit (encList encNat xs)).map Bool.toNat) y.mem ∧
      ∀ i, i < d ∨ d + (delimit (encList encNat xs)).length ≤ i → y.mem i = x.mem i :=
  writer_exec true xs x ha hd hc input.get half hs room fun _ => sep

end WriteDelimitedNatList

namespace WriteDelimitedRange

/-- Write the doubly delimited list code of the numbers from the source cursor on. -/
def code : Code .exact 7 := WriteDelimitedNatList.writer false

/-- Write `delimit (encList encNat (List.range' start len))` at `d` in
`((List.range' start len).map fun v => 12 * v.bits.length + 11).sum + 6` ticks, advance the
cursor past it and leave the other cells unchanged. The source register holds the next number. -/
theorem exec {w d : ℕ} (start len : ℕ) (x : Data 7)
    (hn : x.regs WriteDelimitedNatList.src = start) (hd : x.regs WriteDelimitedNatList.dst = d)
    (hc : x.regs WriteDelimitedNatList.count = len)
    (hs : Fits w (start + len))
    (room : Fits w (d + (delimit (encList encNat (List.range' start len))).length)) :
    ∃ y, ExecWithin w code x y
        (((List.range' start len).map fun v => 12 * v.bits.length + 11).sum + 6) ∧
      y.regs WriteDelimitedNatList.dst =
        d + (delimit (encList encNat (List.range' start len))).length ∧
      Block.HoldsList d ((delimit (encList encNat (List.range' start len))).map Bool.toNat)
        y.mem ∧
      ∀ i, i < d ∨ d + (delimit (encList encNat (List.range' start len))).length ≤ i →
        y.mem i = x.mem i :=
  WriteDelimitedNatList.writer_exec false _ x hn hd (by simpa using hc) (fun i hi => by simp)
    (fun v hv => hs.of_le ((Nat.div_le_self ..).trans (List.mem_range'_1.mp hv).2.le))
    (by simpa using hs) room nofun

end WriteDelimitedRange

end Cslib.WordRAM
