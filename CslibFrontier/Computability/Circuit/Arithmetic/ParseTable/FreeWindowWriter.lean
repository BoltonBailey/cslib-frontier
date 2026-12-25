/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowRanges
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Cslib.Computability.Encoding.Delimit
import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.WriteDelimitedNat
import CslibFrontier.Computability.WordRAM.WriteNatList

/-!
# Writing the window record of a lane

The local verifier evaluates the literals of one lane of the free diagram from a short record,
`FreeWindowParams`: nine parameters shared by all lanes, the literal window of the lane, the two
advice slices that the window touches and the query words inside it. The verifier passes the
record to its evaluator as the bits `eFreeWindowParamsBin`, which encode the window length in
binary.

`WriteFreeWindow.code` writes these bits on the word RAM. It runs `ComputeWindowRanges.code` to
get the eight range words of the lane, then copies the precomputed bits of the nine shared
parameters and writes each lane field with the writers of `WriteDelimitedNat` and `WriteNatList`.
The advice addresses of a slice are consecutive, so they are written from the slice range, and
the advice values and query words are read from memory.

## Main definitions

* `FreeWindowParams`: the record of one lane, and `eFreeWindowParamsBin` its encoding.
* `freeWindowConstPrefix`: the encoding of the nine parameters shared by all lanes.
* `FreeWindowParams.HasRanges`: the lane fields of a record match eight range words.
* `WriteFreeWindow.code`: compute the range words of a lane, then write its record.

## Main results

* `eFreeWindowParamsBin_eq`: the encoding is the shared prefix followed by the lane fields.
* `WriteFreeWindow.exec`: the program writes `eFreeWindowParamsBin` of the record at the output
  cursor, advances the cursor past it and keeps the memory outside the output and the range
  frame.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.Encoding Turing.MultiTapeTM

/-- The record from which the local verifier evaluates the literals of one lane: nine
parameters shared by all lanes, the literal window `[first, first + count)`, the advice slices
of the links and of the gates, and the query words inside the window. The advice addresses of
a slice are consecutive, but the record keeps them, as the evaluator reads them. -/
structure FreeWindowParams where
  /-- Word-width parameter of the traced program, whose words have `w + 1` bits. -/
  w : ℕ
  /-- Size parameter of the traced program, also the row length of the literal layout. -/
  n : ℕ
  /-- Clock of the trace. -/
  t : ℕ
  /-- Initial program counter. -/
  pc : ℕ
  /-- Observed words of the initial registers. -/
  origStartRow : List ℕ
  /-- Length of the advice. -/
  adviceLen : ℕ
  /-- Number of rows of the literal layout, whose query words start at literal
  `R * (2 * n - 1) * 6 + R * n`. -/
  R : ℕ
  /-- Size parameter of the query counters. -/
  sz : ℕ
  /-- Word width of the verifier, `w + 1` in the diagonal verifier. -/
  wc : ℕ
  /-- First literal of the window. -/
  first : ℕ
  /-- Number of literals of the window. -/
  count : ℕ
  /-- Start of the advice slice of the links. -/
  baseL : ℕ
  /-- Advice addresses of the links. -/
  addrsL : List ℕ
  /-- Advice values of the links. -/
  valsL : List ℕ
  /-- Start of the advice slice of the gates. -/
  baseG : ℕ
  /-- Advice addresses of the gates. -/
  addrsG : List ℕ
  /-- Advice values of the gates. -/
  valsG : List ℕ
  /-- Query words inside the window. -/
  querySlice : List ℕ

/-- Encoding of `FreeWindowParams` with the window length `count` in binary, so the field
`count` of a lane of `2 ^ low` literals costs `O(low)` bits rather than `2 ^ low`. -/
enc_structure eFreeWindowParamsBin : FreeWindowParams where
  w : encUnary, n : encNat, t : encNat, pc : encNat, origStartRow : (encList encNat),
  adviceLen : encNat, R : encNat, sz : encNat, wc : encUnary, first : encNat, count : encNat,
  baseL : encNat, addrsL : (encList encNat), valsL : (encList encNat),
  baseG : encNat, addrsG : (encList encNat), valsG : (encList encNat),
  querySlice : (encList encNat)

/-- The bits of `eFreeWindowParamsBin` for the nine fields that do not depend on the lane:
`w, n, t, pc, origStartRow, adviceLen, R, sz, wc`. -/
@[expose] def freeWindowConstPrefix (w n t pc : ℕ) (origStartRow : List ℕ)
    (adviceLen R sz wc : ℕ) : List Bool :=
  delimit (encUnary w) ++ delimit (encNat n) ++ delimit (encNat t) ++ delimit (encNat pc) ++
    delimit (encList encNat origStartRow) ++ delimit (encNat adviceLen) ++ delimit (encNat R) ++
    delimit (encNat sz) ++ delimit (encUnary wc)

/-- `eFreeWindowParamsBin` is the shared prefix followed by the delimited lane fields, except
the last, `querySlice`, which is not delimited. -/
theorem eFreeWindowParamsBin_eq (win : FreeWindowParams) :
    eFreeWindowParamsBin win =
      freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow win.adviceLen win.R
          win.sz win.wc ++
        delimit (encNat win.first) ++ delimit (encNat win.count) ++
        delimit (encNat win.baseL) ++ delimit (encList encNat win.addrsL) ++
        delimit (encList encNat win.valsL) ++ delimit (encNat win.baseG) ++
        delimit (encList encNat win.addrsG) ++ delimit (encList encNat win.valsG) ++
        encList encNat win.querySlice := by
  cases win
  simp only [freeWindowConstPrefix, List.append_assoc]
  rfl

/-- The lane fields of `win` match the range words `r`: the literal window, both advice slices,
whose addresses are consecutive, and the number of query words. The query offset `r.qOff` is
not a field of `win`. -/
structure FreeWindowParams.HasRanges (win : FreeWindowParams) (r : WindowRanges) : Prop where
  /-- The first literal. -/
  first : win.first = r.first
  /-- The number of literals. -/
  count : win.count = r.count
  /-- The start of the link slice. -/
  baseL : win.baseL = r.baseL
  /-- The link addresses are the link slice. -/
  addrsL : win.addrsL = List.range' r.baseL r.lenL
  /-- One link value per link address. -/
  valsL : win.valsL.length = r.lenL
  /-- The start of the gate slice. -/
  baseG : win.baseG = r.baseG
  /-- The gate addresses are the gate slice. -/
  addrsG : win.addrsG = List.range' r.baseG r.lenG
  /-- One gate value per gate address. -/
  valsG : win.valsG.length = r.lenG
  /-- The number of query words. -/
  query : win.querySlice.length = r.qLen

/-- A block that `WriteFreeWindow.code` reads: `xs` is stored at `a`, outside
`[dst0, dst0 + len)` and the range frame `[out0, out0 + 8)`, and its end fits a word. -/
structure WriteFreeWindow.Source (w out0 dst0 len a : ℕ) (xs : List ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The block holds `xs`. -/
  holds : Block.HoldsList a xs mem
  /-- The block lies outside `[dst0, dst0 + len)`. -/
  apart : a + xs.length ≤ dst0 ∨ dst0 + len ≤ a
  /-- The end of the block fits a word. -/
  fits : Fits w (a + xs.length)
  /-- The block lies outside the range frame. -/
  apartFrame : a + xs.length ≤ out0 ∨ out0 + 8 ≤ a

namespace EmitFreeWindow

open WriteFreeWindow (Source)

/-- Address of the `WindowConfig` header. -/
private abbrev cfgBase : Fin 19 := 0
/-- Address of the eight range words. -/
private abbrev outFrame : Fin 19 := 1
/-- Output cursor. -/
private abbrev dst : Fin 19 := 2
/-- Address of the advice values: the values of a slice starting at `b` are at `inputBase + b`. -/
private abbrev inputBase : Fin 19 := 3
private abbrev tmp : Fin 19 := 4
private abbrev tmp2 : Fin 19 := 5
private abbrev mBase : Fin 19 := 6
private abbrev sub0 : Fin 19 := 8
private abbrev subDst : Fin 19 := 9
private abbrev sub2 : Fin 19 := 10

/-- The writers run in registers `8` to `18`; their source, output cursor and count registers
are `sub0`, `subDst` and `sub2`. -/
private abbrev bank {k : ℕ} (h : k ≤ 11) (i : Fin k) : Fin 19 := Fin.natAdd 8 (Fin.castLE h i)

private theorem bank_injective {k : ℕ} (h : k ≤ 11) : Function.Injective (bank h) :=
  fun _ _ e => Fin.castLE_injective h (Fin.natAdd_injective 11 8 e)

/-- Read the query address `mBase` (header word `19`), then copy the shared prefix, whose
address and length are header words `0` and `1`, to the output. -/
private def stepPrefix : Code .exact 19 :=
  .seq (ram_exact[mBase ← #19; mBase ← cfgBase + mBase; mBase ← *mBase;
      sub0 ← *cfgBase; tmp ← #1; tmp ← cfgBase + tmp; sub2 ← *tmp; subDst ← dst])
    (.seq (ArrayCopy.exactProgram.rename (bank (by decide))) ram_exact[subDst ← subDst + sub2])

/-- Write the number in range word `slot`. -/
private def natStep (slot : ℕ) : Code .exact 19 :=
  .seq (ram_exact[tmp ← #slot; tmp ← outFrame + tmp; sub0 ← *tmp])
    (WriteDelimitedNat.code.rename (bank (by decide)))

/-- Write the advice addresses of the slice in range words `sBase` and `sLen`. -/
private def rangeStep (sBase sLen : ℕ) : Code .exact 19 :=
  .seq (ram_exact[tmp ← #sBase; tmp ← outFrame + tmp; sub0 ← *tmp;
      tmp ← #sLen; tmp ← outFrame + tmp; sub2 ← *tmp])
    (WriteDelimitedRange.code.rename (bank (by decide)))

/-- Write the advice values of the slice in range words `sBase` and `sLen`. -/
private def valsStep (sBase sLen : ℕ) : Code .exact 19 :=
  .seq (ram_exact[tmp ← #sBase; tmp ← outFrame + tmp; sub0 ← *tmp; sub0 ← inputBase + sub0;
      tmp ← #sLen; tmp ← outFrame + tmp; sub2 ← *tmp])
    (WriteDelimitedNatList.code.rename (bank (by decide)))

/-- Write the query words, from `mBase + qOff`, where `qOff` and their number are range
words `6` and `7`. -/
private def queryStep : Code .exact 19 :=
  .seq (ram_exact[tmp2 ← #6; tmp2 ← outFrame + tmp2; tmp2 ← *tmp2; sub0 ← mBase + tmp2;
      tmp ← #7; tmp ← outFrame + tmp; sub2 ← *tmp])
    (WriteNatList.code.rename (bank (by decide)))

/-- Write `eFreeWindowParamsBin` at `dst` from the header at `cfgBase`, the eight range words at
`outFrame` and the advice values at `inputBase`. -/
private def code : Code .exact 19 :=
  .seq stepPrefix <| .seq (natStep 0) <| .seq (natStep 1) <| .seq (natStep 2) <|
    .seq (rangeStep 2 3) <| .seq (valsStep 2 3) <| .seq (natStep 4) <| .seq (rangeStep 4 5) <|
    .seq (valsStep 4 5) <| .seq queryStep ram_exact[dst ← subDst]

/-- The registers that the steps keep, and the bits `acc` written so far at `dst0`. -/
private structure State (cfg0 out0 inp0 q0 dst0 : ℕ) (mem : ℕ → ℕ) (acc : List Bool)
    (z : Data 19) : Prop where
  cfg : z.regs cfgBase = cfg0
  out : z.regs outFrame = out0
  inp : z.regs inputBase = inp0
  query : z.regs mBase = q0
  cur : z.regs subDst = dst0 + acc.length
  bits : Block.HoldsList dst0 (acc.map Bool.toNat) z.mem
  frame : ∀ a, a < dst0 ∨ dst0 + acc.length ≤ a → z.mem a = mem a

/-- A step that writes `s` at the cursor and keeps the other registers extends the state. -/
private theorem State.advance {cfg0 out0 inp0 q0 dst0 : ℕ} {mem : ℕ → ℕ} {acc s : List Bool}
    {z y : Data 19} (h : State cfg0 out0 inp0 q0 dst0 mem acc z)
    (hc : y.regs cfgBase = cfg0) (ho : y.regs outFrame = out0) (hi : y.regs inputBase = inp0)
    (hq : y.regs mBase = q0) (cur : y.regs subDst = dst0 + acc.length + s.length)
    (bits : Block.HoldsList (dst0 + acc.length) (s.map Bool.toNat) y.mem)
    (frame : ∀ a, a < dst0 + acc.length ∨ dst0 + acc.length + s.length ≤ a →
      y.mem a = z.mem a) :
    State cfg0 out0 inp0 q0 dst0 mem (acc ++ s) y where
  cfg := hc
  out := ho
  inp := hi
  query := hq
  cur := by rw [cur, List.length_append, Nat.add_assoc]
  bits := by
    rw [List.map_append]
    exact (h.bits.frame fun a _ ha => frame a (.inl (by simpa using ha))).append
      (by simpa using bits)
  frame a ha := by
    rw [List.length_append] at ha
    exact (frame a (by omega)).trans (h.frame a (by omega))

/-- The range words and the bound on the output that every step uses. -/
private structure Frame (w out0 dst0 L : ℕ) (words : List ℕ) (mem : ℕ → ℕ) : Prop where
  holds : Block.HoldsList out0 words mem
  length : words.length = 8
  apart : out0 + 8 ≤ dst0 ∨ dst0 + L ≤ out0
  fits : Fits w (out0 + 7)
  room : Fits w (dst0 + L)

/-- While less than the output is written, a range word keeps its value, and its address fits. -/
private theorem Frame.read {w cfg0 out0 inp0 q0 dst0 L k v : ℕ} {words : List ℕ}
    {mem : ℕ → ℕ} {acc : List Bool} {z : Data 19} (F : Frame w out0 dst0 L words mem)
    (h : State cfg0 out0 inp0 q0 dst0 mem acc z) (hL : acc.length ≤ L)
    (hk : words[k]? = some v) : z.mem (out0 + k) = v ∧ Fits w (out0 + k) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have := F.length
  exact ⟨(h.frame _ (by have := F.apart; omega)).trans (F.holds.get k hlt),
    by fits [F.fits]⟩

/-- While less than the output is written, a source block keeps its contents. -/
private theorem State.source {w cfg0 out0 inp0 q0 dst0 L a : ℕ} {mem : ℕ → ℕ}
    {acc : List Bool} {xs : List ℕ} {z : Data 19} (h : State cfg0 out0 inp0 q0 dst0 mem acc z)
    (hL : acc.length ≤ L) (src : Source w out0 dst0 L a xs mem) : Block.HoldsList a xs z.mem :=
  src.holds.frame fun b h1 h2 => h.frame b (by rcases src.apart with e | e <;> omega)

/-- Read `mBase`, then copy the shared prefix from `p0` to `dst0`. -/
private theorem stepPrefix_exec {w cfg0 out0 inp0 dst0 p0 q0 : ℕ} {pre : List Bool}
    (x : Data 19) (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hDst : x.regs dst = dst0) (hInp : x.regs inputBase = inp0)
    (hPtr : x.mem cfg0 = p0) (hLen : x.mem (cfg0 + 1) = pre.length)
    (hQ : x.mem (cfg0 + 19) = q0) (hFitCfg : Fits w (cfg0 + 19))
    (hPre : Source w out0 dst0 pre.length p0 (pre.map Bool.toNat) x.mem)
    (hFitD : Fits w (dst0 + pre.length)) :
    ∃ z, ExecWithin w stepPrefix x z (7 * pre.length + 13) ∧
      State cfg0 out0 inp0 q0 dst0 x.mem pre z := by
  obtain ⟨holds, apart, fitP, -⟩ := hPre
  simp only [List.length_map] at apart fitP
  have h1 : Fits w 1 := by fits
  unfold stepPrefix
  wram_exec [hCfg, hDst, hPtr, hLen, hQ, hFitCfg, hFitCfg.of_le (Nat.le_add_left 19 cfg0),
    h1, hFitCfg.of_le (show cfg0 + 1 ≤ cfg0 + 19 by omega)]
  wram_call (ArrayCopy.exec_exact_with_registers (w := w)) renamed (bank_injective _)
    [h1, fitP, hFitD, by omega] with z ⟨⟨img, src, out, len'⟩, regs⟩
  wram_simp [bank] at img
  have out' : z.regs subDst = dst0 := out
  have len'' : z.regs sub2 = pre.length := len'
  wram_exec [out', len'', hFitD]
  have bits : Block.HoldsList dst0 (pre.map Bool.toNat) z.mem := fun i => by
    have hi : i.val < pre.length := by simpa using i.isLt
    change z.mem (dst0 + i.val) = _
    rw [img, ArrayCopy.copyPrefix_read hi]
    exact holds.get i.val i.isLt
  refine ⟨?_, ?_, ?_, ?_, by wram_simp, by wram_simp [bits],
    fun a ha => by wram_simp [img]; exact ArrayCopy.copyPrefix_outside (by omega)⟩ <;>
    wram_simp <;> exact (regs _ (by decide)).trans (by wram_simp [hCfg, hOut, hInp])

/-- Write the number in range word `slot`. -/
private theorem natStep_exec {w cfg0 out0 inp0 q0 dst0 L v : ℕ} {words : List ℕ}
    {mem : ℕ → ℕ} {acc : List Bool} (F : Frame w out0 dst0 L words mem) (slot : ℕ)
    (z : Data 19) (hS : State cfg0 out0 inp0 q0 dst0 mem acc z) (hv : words[slot]? = some v)
    (half : Fits w (v / 2)) (hLe : (acc ++ delimit (encNat v)).length ≤ L) :
    ∃ y, ExecWithin w (natStep slot) z y (8 * v.bits.length + 9) ∧
      State cfg0 out0 inp0 q0 dst0 mem (acc ++ delimit (encNat v)) y := by
  rw [List.length_append, length_delimit, Encoding.encNat_apply] at hLe
  obtain ⟨hv, hFit⟩ := F.read hS (by omega) hv
  have room : Fits w (dst0 + acc.length + (2 * v.bits.length + 1)) := by fits [F.room]
  unfold natStep
  wram_exec [hS.out, hv, hFit, hFit.of_le (Nat.le_add_left slot out0)]
  wram_call (WriteDelimitedNat.exec v) renamed (bank_injective _) [hS.cur, half, room]
    with y ⟨⟨hd, bits, frame⟩, regs⟩
  refine ⟨by omega, hS.advance ?_ ?_ ?_ ?_ hd (by simpa using bits) frame⟩ <;>
    exact (regs _ (by decide)).trans (by wram_simp [hS.cfg, hS.out, hS.inp, hS.query])

/-- Write the consecutive advice addresses `List.range' b n`, read from range words `sBase`
and `sLen`. -/
private theorem rangeStep_exec {w cfg0 out0 inp0 q0 dst0 L b n : ℕ} {words : List ℕ}
    {mem : ℕ → ℕ} {acc : List Bool} (F : Frame w out0 dst0 L words mem) (sBase sLen : ℕ)
    (z : Data 19) (hS : State cfg0 out0 inp0 q0 dst0 mem acc z)
    (hb : words[sBase]? = some b) (hn : words[sLen]? = some n) (hs : Fits w (b + n))
    (hLe : (acc ++ delimit (encList encNat (List.range' b n))).length ≤ L) :
    ∃ y, ExecWithin w (rangeStep sBase sLen) z y
        (((List.range' b n).map fun v => 12 * v.bits.length + 11).sum + 12) ∧
      State cfg0 out0 inp0 q0 dst0 mem (acc ++ delimit (encList encNat (List.range' b n))) y := by
  rw [List.length_append] at hLe
  obtain ⟨hb, hFitB⟩ := F.read hS (by omega) hb
  obtain ⟨hn, hFitN⟩ := F.read hS (by omega) hn
  have room : Fits w (dst0 + acc.length + (delimit (encList encNat (List.range' b n))).length) :=
    by fits [F.room]
  unfold rangeStep
  wram_exec [hS.out, hb, hn, hFitB, hFitN, hFitB.of_le (Nat.le_add_left sBase out0),
    hFitN.of_le (Nat.le_add_left sLen out0)]
  wram_call (WriteDelimitedRange.exec (d := dst0 + acc.length) b n) renamed (bank_injective _)
    [hS.cur, hs, room] with y ⟨⟨hd, bits, frame⟩, regs⟩
  refine ⟨by omega, hS.advance ?_ ?_ ?_ ?_ hd (by simpa using bits) frame⟩ <;>
    exact (regs _ (by decide)).trans (by wram_simp [hS.cfg, hS.out, hS.inp, hS.query])

/-- Write the advice values `xs`, stored at `inp0 + b`, where `b` and the length of `xs` are
range words `sBase` and `sLen`. -/
private theorem valsStep_exec {w cfg0 out0 inp0 q0 dst0 L b : ℕ} {words : List ℕ}
    {mem : ℕ → ℕ} {acc : List Bool} {xs : List ℕ} (F : Frame w out0 dst0 L words mem)
    (sBase sLen : ℕ) (z : Data 19) (hS : State cfg0 out0 inp0 q0 dst0 mem acc z)
    (hb : words[sBase]? = some b) (hn : words[sLen]? = some xs.length)
    (hXs : Source w out0 dst0 L (inp0 + b) xs mem) (half : ∀ v ∈ xs, Fits w (v / 2))
    (hLe : (acc ++ delimit (encList encNat xs)).length ≤ L) :
    ∃ y, ExecWithin w (valsStep sBase sLen) z y
        ((xs.map fun v => 12 * v.bits.length + 11).sum + 13) ∧
      State cfg0 out0 inp0 q0 dst0 mem (acc ++ delimit (encList encNat xs)) y := by
  rw [List.length_append] at hLe
  obtain ⟨hb, hFitB⟩ := F.read hS (by omega) hb
  obtain ⟨hn, hFitN⟩ := F.read hS (by omega) hn
  have sep := hXs.apart
  have room : Fits w (dst0 + acc.length + (delimit (encList encNat xs)).length) :=
    by fits [F.room]
  unfold valsStep
  wram_exec [hS.out, hS.inp, hb, hn, hFitB, hFitN, hFitB.of_le (Nat.le_add_left sBase out0),
    hFitN.of_le (Nat.le_add_left sLen out0), hXs.fits.of_le (Nat.le_add_right _ _)]
  wram_call (WriteDelimitedNatList.exec (a := inp0 + b) (d := dst0 + acc.length) xs)
    renamed (bank_injective _) [hS.cur, hS.source (by omega) hXs, half, hXs.fits,
      room, (by omega : _ ∨ _)] with y ⟨⟨hd, bits, frame⟩, regs⟩
  refine ⟨by omega, hS.advance ?_ ?_ ?_ ?_ hd (by simpa using bits) frame⟩ <;>
    exact (regs _ (by decide)).trans (by wram_simp [hS.cfg, hS.out, hS.inp, hS.query])

/-- Write the query words `xs`, stored at `q0 + qOff`, where `qOff` and the length of `xs` are
range words `6` and `7`. -/
private theorem queryStep_exec {w cfg0 out0 inp0 q0 dst0 L qOff : ℕ} {words : List ℕ}
    {mem : ℕ → ℕ} {acc : List Bool} {xs : List ℕ} (F : Frame w out0 dst0 L words mem)
    (z : Data 19) (hS : State cfg0 out0 inp0 q0 dst0 mem acc z)
    (hOff : words[6]? = some qOff) (hn : words[7]? = some xs.length)
    (hXs : Source w out0 dst0 L (q0 + qOff) xs mem) (half : ∀ v ∈ xs, Fits w (v / 2))
    (hLe : (acc ++ encList encNat xs).length ≤ L) :
    ∃ y, ExecWithin w queryStep z y ((xs.map fun v => 8 * v.bits.length + 12).sum + 10) ∧
      State cfg0 out0 inp0 q0 dst0 mem (acc ++ encList encNat xs) y := by
  rw [List.length_append] at hLe
  obtain ⟨hOff, hFit6⟩ := F.read hS (by omega) hOff
  obtain ⟨hn, hFit7⟩ := F.read hS (by omega) hn
  have sep := hXs.apart
  have room : Fits w (dst0 + acc.length + (encList encNat xs).length) := by fits [F.room]
  unfold queryStep
  wram_exec [hS.out, hS.query, hOff, hn, hFit6, hFit7, hFit6.of_le (Nat.le_add_left 6 out0),
    hFit7.of_le (Nat.le_add_left 7 out0), hXs.fits.of_le (Nat.le_add_right _ _)]
  wram_call (WriteNatList.exec (a := q0 + qOff) (d := dst0 + acc.length) xs)
    renamed (bank_injective _) [hS.cur, hS.source (by omega) hXs, half, hXs.fits,
      room, (by omega : _ ∨ _)] with y ⟨⟨hd, bits, frame⟩, regs⟩
  refine ⟨by omega, hS.advance ?_ ?_ ?_ ?_ hd (by simpa using bits) frame⟩ <;>
    exact (regs _ (by decide)).trans (by wram_simp [hS.cfg, hS.out, hS.inp, hS.query])

/-- `code` writes `eFreeWindowParamsBin win` at `dst0` from range words `r` that match `win`,
leaves `dst` just past it and changes no memory cell outside it. -/
private theorem exec {w cfg0 out0 inp0 dst0 prefPtr mBase : ℕ} {prefBits : List Bool}
    {win : FreeWindowParams} {r : WindowRanges} (x : Data 19)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hDst : x.regs dst = dst0) (hInp : x.regs inputBase = inp0)
    (hPrefEq : prefBits = freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow
      win.adviceLen win.R win.sz win.wc)
    (hPtr : x.mem cfg0 = prefPtr) (hLen : x.mem (cfg0 + 1) = prefBits.length)
    (hMBase : x.mem (cfg0 + 19) = mBase)
    (hRanges : Block.HoldsList out0
      [r.first, r.count, r.baseL, r.lenL, r.baseG, r.lenG, r.qOff, r.qLen] x.mem)
    (hWin : win.HasRanges r)
    (hPref : Source w out0 dst0 prefBits.length prefPtr (prefBits.map Bool.toNat) x.mem)
    (hValsL : Source w out0 dst0 (eFreeWindowParamsBin win).length (inp0 + r.baseL) win.valsL
      x.mem)
    (hValsG : Source w out0 dst0 (eFreeWindowParamsBin win).length (inp0 + r.baseG) win.valsG
      x.mem)
    (hQuery : Source w out0 dst0 (eFreeWindowParamsBin win).length (mBase + r.qOff)
      win.querySlice x.mem)
    (hApart : out0 + 8 ≤ dst0 ∨ dst0 + (eFreeWindowParamsBin win).length ≤ out0)
    (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitFirst : Fits w (r.first / 2)) (hFitCount : Fits w (r.count / 2))
    (half : ∀ v ∈ win.valsL ++ win.valsG ++ win.querySlice, Fits w (v / 2))
    (room : Fits w (dst0 + (eFreeWindowParamsBin win).length)) :
    ∃ y, ExecWithin w code x y (7 * prefBits.length +
        8 * (win.first.bits.length + win.count.bits.length + win.baseL.bits.length +
          win.baseG.bits.length) +
        ((win.addrsL ++ win.valsL ++ win.addrsG ++ win.valsG).map
          fun v => 12 * v.bits.length + 11).sum +
        (win.querySlice.map fun v => 8 * v.bits.length + 12).sum + 110) ∧
      y.regs dst = dst0 + (eFreeWindowParamsBin win).length ∧
      Block.HoldsList dst0 ((eFreeWindowParamsBin win).map Bool.toNat) y.mem ∧
      ∀ a, a < dst0 ∨ dst0 + (eFreeWindowParamsBin win).length ≤ a → y.mem a = x.mem a := by
  have hBin := eFreeWindowParamsBin_eq win
  rw [← hPrefEq, hWin.first, hWin.count, hWin.baseL, hWin.addrsL, hWin.baseG, hWin.addrsG,
    ← hWin.valsL, ← hWin.valsG] at hBin
  rw [← hWin.valsL, ← hWin.valsG, ← hWin.query] at hRanges
  have hTot := congrArg List.length hBin
  simp only [List.length_append] at hTot
  simp only [List.mem_append, or_imp, forall_and] at half
  have F : Frame w out0 dst0 _ _ x.mem := ⟨hRanges, rfl, hApart, by fits [hFitOut], room⟩
  obtain ⟨z0, r0, s0⟩ := stepPrefix_exec x hCfg hOut hDst hInp hPtr hLen hMBase
    (by fits [hFitCfg]) hPref (by fits [room])
  obtain ⟨z1, r1, s1⟩ := natStep_exec F 0 z0 s0 rfl hFitFirst
    (by simp only [List.length_append]; omega)
  obtain ⟨z2, r2, s2⟩ := natStep_exec F 1 z1 s1 rfl hFitCount
    (by simp only [List.length_append]; omega)
  obtain ⟨z3, r3, s3⟩ := natStep_exec F 2 z2 s2 rfl (by fits [hValsL.fits])
    (by simp only [List.length_append]; omega)
  obtain ⟨z4, r4, s4⟩ := rangeStep_exec F 2 3 z3 s3 rfl rfl (by fits [hValsL.fits])
    (by simp only [List.length_append]; omega)
  obtain ⟨z5, r5, s5⟩ := valsStep_exec F 2 3 z4 s4 rfl rfl hValsL half.1.1
    (by simp only [List.length_append]; omega)
  obtain ⟨z6, r6, s6⟩ := natStep_exec F 4 z5 s5 rfl (by fits [hValsG.fits])
    (by simp only [List.length_append]; omega)
  obtain ⟨z7, r7, s7⟩ := rangeStep_exec F 4 5 z6 s6 rfl rfl (by fits [hValsG.fits])
    (by simp only [List.length_append]; omega)
  obtain ⟨z8, r8, s8⟩ := valsStep_exec F 4 5 z7 s7 rfl rfl hValsG half.1.2
    (by simp only [List.length_append]; omega)
  obtain ⟨z9, r9, s9⟩ := queryStep_exec F z8 s8 rfl rfl hQuery half.2
    (by simp only [List.length_append]; omega)
  rw [← hBin] at s9
  refine ⟨_, (r0.seq <| r1.seq <| r2.seq <| r3.seq <| r4.seq <| r5.seq <| r6.seq <| r7.seq <|
    r8.seq <| r9.seq .copy).mono ?_, by wram_simp [s9.cur], by wram_simp [s9.bits],
    fun a ha => by wram_simp [s9.frame a ha]⟩
  rw [hWin.first, hWin.count, hWin.baseL, hWin.baseG, hWin.addrsL, hWin.addrsG, ← hWin.valsL,
    ← hWin.valsG]
  simp only [List.map_append, List.sum_append]
  omega

end EmitFreeWindow

namespace WriteFreeWindow

/-- Address of the `WindowConfig` header. -/
abbrev cfgBase : Fin 23 := 0
/-- Address of the eight-word range frame. -/
abbrev outFrame : Fin 23 := 1
/-- The lane. -/
abbrev ell : Fin 23 := 2
private abbrev inpTmp : Fin 23 := 3
/-- Output cursor. -/
abbrev dstSave : Fin 23 := 21
/-- Address of the advice values: the values of a slice starting at `b` are at
`inpSave + b`. -/
abbrev inpSave : Fin 23 := 22

/-- The first registers, where both programs run. -/
private abbrev low {k : ℕ} (h : k ≤ 23) (i : Fin k) : Fin 23 := Fin.castLE h i

/-- Compute the range words of the lane in `ell` into the frame at `outFrame`, then write
`eFreeWindowParamsBin` at `dstSave` and advance `dstSave` past it. -/
def code : Code .exact 23 :=
  .seq (ComputeWindowRanges.code.rename (low (by decide))) <|
    .seq (ram_exact[ell ← dstSave; inpTmp ← inpSave]) <|
      .seq (EmitFreeWindow.code.rename (low (by decide))) ram_exact[dstSave ← ell]

/-- Steps of `code` for `dSub1` table rows, a shared prefix of `prefLen` bits and record `win`. -/
@[expose] def ticks (dSub1 prefLen : ℕ) (win : FreeWindowParams) : ℕ :=
  68 * dSub1 + 7 * prefLen +
    8 * (win.first.bits.length + win.count.bits.length + win.baseL.bits.length +
      win.baseG.bits.length) +
    ((win.addrsL ++ win.valsL ++ win.addrsG ++ win.valsG).map
      fun v => 12 * v.bits.length + 11).sum +
    (win.querySlice.map fun v => 8 * v.bits.length + 12).sum + 443

/-- `code` writes `eFreeWindowParamsBin win` at `dst0`, for the range words
`r = cfg.ranges argTbl gateTbl ℓ` of lane `ℓ`, in `ticks cfg.dSub1 prefBits.length win` steps,
leaves `dstSave` just past it and changes no memory cell outside it and the range frame at
`out0`. The header, the tables and the range frame are as for `ComputeWindowRanges.exec`; the
header locates the shared prefix `prefBits` and the query words, and the advice values of a
slice starting at `b` are at `inp0 + b`. The prefix, the values and the query words lie outside
the range frame. The prefix lies outside the part of the output it is copied to; the values, the
query words and the range frame lie outside the output. -/
theorem exec {w cfg0 out0 inp0 dst0 ℓ : ℕ} {cfg : WindowConfig}
    {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool} {win : FreeWindowParams}
    (x : Data 23)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0) (hEll : x.regs ell = ℓ)
    (hDst : x.regs dstSave = dst0) (hInp : x.regs inpSave = inp0)
    (hCfgMem : Block.HoldsList cfg0 cfg.toList x.mem)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1) (hNPos : 0 < cfg.nVal)
    (hArgLen : argTbl.length = cfg.dSub1) (hGateLen : gateTbl.length = cfg.dSub1)
    (hArgMem : Block.HoldsList cfg.argTblPtr (Block.pairWords argTbl) x.mem)
    (hGateMem : Block.HoldsList cfg.gateTblPtr (Block.pairWords gateTbl) x.mem)
    (hDisjCfg : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hDisjArg : cfg.argTblPtr + 2 * argTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.argTblPtr)
    (hDisjGate : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.gateTblPtr)
    (hPrefEq : prefBits = freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow
      win.adviceLen win.R win.sz win.wc)
    (hPrefLen : cfg.winConstLen = prefBits.length)
    (hWin : win.HasRanges (cfg.ranges argTbl gateTbl ℓ))
    (hPref : Source w out0 dst0 prefBits.length cfg.winConstPtr (prefBits.map Bool.toNat) x.mem)
    (hValsL : Source w out0 dst0 (eFreeWindowParamsBin win).length
      (inp0 + (cfg.ranges argTbl gateTbl ℓ).baseL) win.valsL x.mem)
    (hValsG : Source w out0 dst0 (eFreeWindowParamsBin win).length
      (inp0 + (cfg.ranges argTbl gateTbl ℓ).baseG) win.valsG x.mem)
    (hQuery : Source w out0 dst0 (eFreeWindowParamsBin win).length
      (cfg.mBase + (cfg.ranges argTbl gateTbl ℓ).qOff) win.querySlice x.mem)
    (hApart : out0 + 8 ≤ dst0 ∨ dst0 + (eFreeWindowParamsBin win).length ≤ out0)
    (hFit : ComputeWindowRanges.FitsSpec w cfg0 out0 ℓ cfg argTbl gateTbl)
    (hFitN : Fits w (cfg.nVal / 24))
    (half : ∀ v ∈ win.valsL ++ win.valsG ++ win.querySlice, Fits w (v / 2))
    (room : Fits w (dst0 + (eFreeWindowParamsBin win).length)) :
    ∃ y, ExecWithin w code x y (ticks cfg.dSub1 prefBits.length win) ∧
      y.regs dstSave = dst0 + (eFreeWindowParamsBin win).length ∧
      Block.HoldsList dst0 ((eFreeWindowParamsBin win).map Bool.toNat) y.mem ∧
      ∀ a, (a < out0 ∨ out0 + 8 ≤ a) →
        (a < dst0 ∨ dst0 + (eFreeWindowParamsBin win).length ≤ a) → y.mem a = x.mem a := by
  set r := cfg.ranges argTbl gateTbl ℓ with hr
  apply WP.exists_execWithin
  unfold code
  wram_call (ComputeWindowRanges.exec (w := w) (cfg := cfg) (argTbl := argTbl)
      (gateTbl := gateTbl)) renamed (Fin.castLE_injective _)
    [hCfg, hOut, hEll, hCfgMem, hTwoPow, hNPos, hArgLen, hGateLen, hArgMem, hGateMem, hDisjCfg,
      hDisjArg, hDisjGate, hFit, hFitN]
    with z1 ⟨⟨hCfg1, hOut1, hO, hFr1⟩, regs1⟩
  have src {a len : ℕ} {xs : List ℕ} (h : Source w out0 dst0 len a xs x.mem) :
      Source w out0 dst0 len a xs z1.mem :=
    ⟨h.holds.frame fun b h1 h2 => hFr1 b (by rcases h.apartFrame with e | e <;> omega), h.apart,
      h.fits, h.apartFrame⟩
  have head (k : ℕ) (hk : k < 20) : z1.mem (cfg0 + k) = cfg.toList[k]'(by simpa
      [WindowConfig.toList] using hk) :=
    (hFr1 _ (by omega)).trans (hCfgMem.get k _)
  wram_exec [regs1, hCfg1, hOut1, hDst, hInp]
  wram_call (EmitFreeWindow.exec (w := w) (prefBits := prefBits) (win := win) (r := r)
      (cfg0 := cfg0) (out0 := out0) (inp0 := inp0) (dst0 := dst0) (prefPtr := cfg.winConstPtr)
      (mBase := cfg.mBase)
      (hFitFirst := hFit.fitLit.of_le (by dsimp only [r, WindowConfig.ranges]; omega))
      (hFitCount := hFit.fitLit.of_le (by dsimp only [r, WindowConfig.ranges]; omega)))
      renamed (Fin.castLE_injective _)
    [hPrefEq, head 0 (by omega), (head 1 (by omega)).trans hPrefLen, head 19 (by omega), hO, hWin,
      src hPref, src hValsL, src hValsG, src hQuery, hApart, hFit.fitCfg, hFit.fitOut, half, room]
    with z3 ⟨⟨hDy3, hBits3, hFr3⟩, regs3⟩
  wram_exec [regs3, hDy3]
  wram_simp [ticks]
  exact ⟨by omega, hDy3, hBits3, fun a haOut haDst => (hFr3 a haDst).trans (hFr1 a haOut)⟩

end WriteFreeWindow

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
