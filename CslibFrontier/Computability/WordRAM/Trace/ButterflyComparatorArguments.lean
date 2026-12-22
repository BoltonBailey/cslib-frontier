/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBatcher
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Native arguments for a physical Batcher row comparison

The verifier derives the live-stage flag, direction and partner offset
from the layer index, absolute row and local offset. These arguments
depend on scalar geometry and can be computed without a port or row table.

## Main definitions

* `code` computes the comparison flags and partner offset in a 15-register bank.
* `Args` specifies the seven input registers of `initial`, leaving the scratch registers free.

## Main results

* `preserves_inputs` allows callers to reuse the input registers after the computation.
* `exec_from` returns the Batcher offset, active flag, upper bit and direction within 20 steps.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorArguments

open Layers BitonicSort

private abbrev layer : Fin 15 := 0
private abbrev depth : Fin 15 := 1
private abbrev low : Fin 15 := 2
private abbrev row : Fin 15 := 3
private abbrev offset : Fin 15 := 4
private abbrev one : Fin 15 := 5
private abbrev zero : Fin 15 := 6
private abbrev stage : Fin 15 := 7
private abbrev sub : Fin 15 := 8
private abbrev exponent : Fin 15 := 9
/-- Whether the rectangular slot holds a live comparison. -/
abbrev active : Fin 15 := 10
/-- Whether the row is the upper member of a live comparison. -/
abbrev upper : Fin 15 := 11
/-- Direction bit used when the comparison is live. -/
abbrev ascending : Fin 15 := 12
/-- Offset of the actual incoming partner within its bucket. -/
abbrev partner : Fin 15 := 13
private abbrev tmp : Fin 15 := 14

private def phase : Code .exact 15 :=
  .seq (.op (.exactBin .div stage layer depth)) <|
  .seq (.op (.exactBin .mod sub layer depth)) <|
  .branch (.lt stage sub)
    (.seq (.op (.const exponent 0)) (.op (.const active 0)))
    (.seq (.op (.exactBin .sub exponent stage sub)) (.op (.const active 1)))

private def testBits : Code .exact 15 :=
  .seq (.op (.exactBin .shiftRight upper row exponent)) <|
  .seq (.op (.exactBin .and upper upper one)) <|
  .seq (.op (.exactBin .add tmp stage one)) <|
  .seq (.op (.exactBin .shiftRight ascending row tmp)) <|
  .seq (.op (.exactBin .and ascending ascending one))
    (.op (.exactBin .sub ascending one ascending))

private def localPartner : Code .exact 15 :=
  .branch (.eq active zero) (.op (.copy partner offset)) <|
    .branch (.lt exponent low)
      (.seq (.op (.exactBin .shiftLeft tmp one exponent))
        (.op (.exactBin .xor partner offset tmp)))
      (.op (.copy partner offset))

/-- The fixed scalar argument preparation, with no memory access. -/
def code : Code .exact 15 := .seq phase (.seq testBits localPartner)

/-- The arithmetic leaves all seven input registers intact for the next phase. -/
theorem preserves_inputs : ∀ i : Fin 15, i.val ≤ 6 → code.Preserves i := by decide

/-- Fixed and runtime geometry for one local comparison. -/
@[expose] def initial (d l i t o : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  ⟨![t, d, l, i, o, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- The actual direction depends on the next stage bit of the absolute row.
Clearing the switching bit cannot affect this higher bit. -/
private theorem ascending_eq {d s e i : ℕ} (he : e ≤ s) (hi : i < 2 ^ d) :
    dirFn d true (s + 1) (BitonicSort.low e i) = !(i.testBit (s + 1)) := by
  by_cases hd : d ≤ s + 1
  · rw [dirFn, ite_eq_left hd,
      Nat.testBit_lt_two_pow (hi.trans_le (Nat.pow_le_pow_right (by decide) hd))]
    rfl
  · rw [dirFn, ite_eq_right hd, BitonicSort.low]
    split_ifs with hb
    · rw [Nat.testBit_sub_two_pow hb]
      simp [show s + 1 ≠ e by omega]
    · rfl

/-- A local partner only flips the low switching bit when that bit is in the bucket. -/
private theorem partner_eq {d l : ℕ} (t : Fin (d * d)) (o : Offset l) :
    let s := t.val / d
    let j := t.val % d
    let e := s - j
    (Batcher.offsetAt o (Batcher.displacement d t.val).val).val =
      if j ≤ s ∧ e < l then o.val ^^^ (1 <<< e) else o.val := by
  intro s j e
  have hp : 0 < d := Nat.pos_of_ne_zero fun hz => by have := t.isLt; simp [hz] at this
  have hs : s < d := (Nat.div_lt_iff_lt_mul hp).mpr t.isLt
  unfold Batcher.offsetAt Batcher.displacement
  by_cases ha : j ≤ s
  · rw [dite_eq_left ⟨ha, hs⟩]
    change o.val ^^^ (2 ^ e % 2 ^ l) = _
    by_cases hl : e < l
    · rw [ite_eq_left ⟨ha, hl⟩, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hl)]
    · rw [ite_eq_right (fun h => hl h.2),
        Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (Nat.le_of_not_gt hl)), Nat.xor_zero]
  · rw [dite_eq_right (fun ht => ha ht.1), ite_eq_right (fun ht => ha ht.1)]
    simp only [Nat.zero_mod, Nat.xor_zero]

private theorem phase_exec {m d t : ℕ} (x : Data 15)
    (r0 : x.regs layer = t) (r1 : x.regs depth = d)
    (hPos : 0 < d) (hDepth : Fits m d) (hs : t / d < d) :
    ∃ y, ExecWithin m phase x y 8 ∧ y.mem = x.mem ∧
      y.regs stage = t / d ∧ y.regs exponent = t / d - t % d ∧
      y.regs active = (decide (t % d ≤ t / d)).toNat := by
  have fs := hDepth.of_le hs.le
  have fj := hDepth.of_le (Nat.mod_lt t hPos).le
  have hOne := hDepth.of_le hPos
  have fe := fs.of_le (Nat.sub_le _ (t % d))
  wram_exec [phase, r0, r1, hPos, fs, fj, fe, hOne, fits_zero m]
  · wram_simp [Nat.sub_eq_zero_of_le hc.le, Nat.not_le_of_gt hc]
    rfl
  · wram_simp [Nat.le_of_not_gt hc]
    rfl

private theorem testBits_exec {m i e s : ℕ} (x : Data 15)
    (hi : x.regs row = i) (he : x.regs exponent = e) (hs : x.regs stage = s)
    (hone : x.regs one = 1) (fRow : Fits m i) (fStage : Fits m (s + 1))
    (fOne : Fits m 1) :
    ∃ y, ExecWithin m testBits x y 6 ∧ y.mem = x.mem ∧
      y.regs upper = (i.testBit e).toNat ∧
      y.regs ascending = (!(i.testBit (s + 1))).toNat := by
  have hf (j : ℕ) : Fits m (i >>> j) := fRow.of_le (Nat.shiftRight_le ..)
  have hLe (j : ℕ) : (i >>> j) &&& 1 ≤ 1 := by
    rw [Nat.shiftRight_and_one]
    exact Bool.toNat_le _
  have hCap (j : ℕ) : Fits m ((i >>> j) &&& 1) := fOne.of_le (hLe j)
  have hSub : Fits m (1 - ((i >>> (s + 1)) &&& 1)) := fOne.of_le (Nat.sub_le ..)
  wram_exec [testBits, hi, he, hs, hone, hf, fStage, hCap, hLe, hSub]
  wram_simp [Nat.shiftRight_and_one]
  cases i.testBit (s + 1) <;> rfl

private theorem localPartner_exec {m l e o : ℕ} (x : Data 15)
    (run : Bool) (hr : x.regs active = run.toNat) (he : x.regs exponent = e)
    (hl : x.regs low = l) (ho : x.regs offset = o) (hone : x.regs one = 1)
    (hz : x.regs zero = 0) (hoff : o < 2 ^ l) (hFit : 2 ^ l ≤ 2 ^ m) :
    ∃ y, ExecWithin m localPartner x y 6 ∧ y.mem = x.mem ∧
      y.regs partner = if run && decide (e < l) then o ^^^ (1 <<< e) else o := by
  cases run
  · wram_exec [localPartner, hr, hz, ho]
    wram_simp
    rfl
  · by_cases h : e < l
    · have hShift : (1 : ℕ) <<< e < 2 ^ l := by
        simpa only [Nat.shiftLeft_eq, Nat.one_mul] using Nat.pow_lt_pow_right (by decide) h
      wram_exec [localPartner, hr, hz, he, hl, ho, hone, h,
        show Fits m (1 <<< e) from hShift.trans_le hFit,
        show Fits m (o ^^^ (1 <<< e)) from (Nat.xor_lt_two_pow hoff hShift).trans_le hFit]
      wram_simp [h]
      rfl
    · wram_exec [localPartner, hr, hz, he, hl, ho, h]
      wram_simp [h]
      rfl

/-- Live initial arguments. All scratch registers may be dirty. -/
@[expose] def Args (d l i t o : ℕ) (x : Data 15) : Prop :=
  ∀ j : Fin 15, j.val ≤ 6 → x.regs j = (initial d l i t o x.mem).regs j

/-- Checked native Batcher metadata, from the actual stage, row and offset.
The depth and offset width fit the host bit width. Only computed results are range-checked,
so the layer index itself need not fit a host word. -/
theorem exec_from {m d l : ℕ} (t : Fin (d * d)) (i : Fin (2 ^ d)) (o : Offset l)
    (x : Data 15) (args : Args d l i.val t.val o.val x)
    (hdm : d ≤ m) (hlm : l ≤ m) :
    let s := t.val / d
    let j := t.val % d
    let e := s - j
    ∃ y, ExecWithin m code x y 20 ∧ y.mem = x.mem ∧
      y.regs active = (decide (j ≤ s ∧ s < d)).toNat ∧
      y.regs upper = (i.val.testBit e).toNat ∧
      y.regs ascending = (dirFn d true (s + 1) (BitonicSort.low e i.val)).toNat ∧
      y.regs partner = (Batcher.offsetAt o (Batcher.displacement d t.val).val).val := by
  intro s j e
  have harg (q : Fin 15) (h : q.val ≤ 6 := by decide) :
      x.regs q = (initial d l i.val t.val o.val x.mem).regs q := args q h
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by have := t.isLt; simp [h] at this
  have hDepth : Fits m d := hdm.trans_lt Nat.lt_two_pow_self
  have hOne := hDepth.of_le hd
  have hRow : Fits m i.val := i.isLt.trans_le (Nat.pow_le_pow_right (by decide) hdm)
  have hs : s < d := (Nat.div_lt_iff_lt_mul hd).mpr t.isLt
  apply WP.exists_execWithin
  unfold code
  wram_call (phase_exec (d := d) (t := t.val) x (harg layer) (harg depth) hd
      hDepth hs)
    with a ⟨ham, hsa, hea, hva⟩
  wram_call (testBits_exec a (by regs_frame) hea hsa
      (by regs_frame) hRow
      (hDepth.of_le hs) hOne)
    with b ⟨hbm, bh, bd⟩
  wram_call (localPartner_exec b (decide (j ≤ s)) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      o.isLt (Nat.pow_le_pow_right (by decide) hlm))
    with y ⟨hym, hp⟩
  refine ⟨le_rfl, hym.trans (hbm.trans ham), ?_, by regs_frame, ?_, ?_⟩
  · rw [show y.regs active = (decide (j ≤ s)).toNat by regs_frame]
    simp only [hs, and_true]
  · rw [show y.regs ascending = (!(i.val.testBit (s + 1))).toNat by regs_frame,
      ascending_eq (Nat.sub_le ..) i.isLt]
  · rw [partner_eq]
    simp only [hp, Bool.and_eq_true, decide_eq_true_eq]
    rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorArguments
