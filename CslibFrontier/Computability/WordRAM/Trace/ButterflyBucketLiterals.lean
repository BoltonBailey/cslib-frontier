/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralSlices
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClock
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Read the compact literal prefix of a physical clock bucket

Only the observed value bits of the dense advice writes are issued to the
private job. The native reader computes the other event bits from the absolute
row and reads the initial register and slot bits from a shared fixed prefix.

## Main results

* `exec_from` reads a bit in at most 17 ticks with arbitrary initial scratch.
* `expected_issued` identifies the result with the corresponding packed clock bit.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals

open Layers Probe

/-- Addresses and dimensions read by the native compact literal accessor. -/
structure Layout where
  /-- Base of the common initial register and slot bits. -/
  start : ℕ
  /-- Number of bits before the chronological event. -/
  fixedBits : ℕ
  /-- Total number of blank physical rows before the first advice write. -/
  pad : ℕ
  /-- First bit of the observed value within a complete chronological word. -/
  valueStart : ℕ
  /-- Width in bits of each observed value. -/
  word : ℕ
  /-- Absolute physical row of the first literal issued to this bucket. -/
  first : ℕ
  /-- Address of the first compact literal value bit. -/
  literals : ℕ

/-- Command bits start immediately after the observed value. -/
@[expose] def Layout.commandStart (L : Layout) : ℕ := L.valueStart + L.word

/-- A literal event is a blank read or the dense write at address `i - pad`.
Only the observed value bits of the write have to be read from its literal slice. -/
@[expose] def expected (L : Layout) (mem : ℕ → ℕ) (i b : ℕ) : ℕ :=
  if b < L.fixedBits then mem (L.start + b)
  else if i < L.pad then 0
  else if b = L.fixedBits then 1
  else if b < L.valueStart then ((i - L.pad).testBit (L.valueStart - (b + 1))).toNat
  else if b < L.commandStart then mem (L.literals + (i - L.first) * L.word + (b - L.valueStart))
  else 0

private abbrev bit : Fin 13 := 0
private abbrev time : Fin 13 := 1
private abbrev start : Fin 13 := 2
private abbrev fixedBits : Fin 13 := 3
private abbrev pad : Fin 13 := 4
private abbrev valueStart : Fin 13 := 5
private abbrev commandStart : Fin 13 := 6
private abbrev first : Fin 13 := 7
private abbrev word : Fin 13 := 8
private abbrev literals : Fin 13 := 9
private abbrev one : Fin 13 := 10
/-- Register carrying the literal bit. -/
abbrev result : Fin 13 := 11
private abbrev temp : Fin 13 := 12

/-- One fixed native branch tree reads a chronological bit at an inactive row. -/
def code : Code .exact 13 :=
  .branch (.lt bit fixedBits) (ram_exact[result ← start + bit; result ← *result]) <|
  .branch (.lt time pad) (.op (.const result 0)) <|
  .branch (.eq bit fixedBits) (.op (.const result 1)) <|
  .branch (.lt bit valueStart)
    (.seq (.op (.exactBin .sub temp valueStart one)) <|
     .seq (.op (.exactBin .sub temp temp bit)) <|
     .seq (.op (.exactBin .sub result time pad)) <|
     .seq (.op (.exactBin .shiftRight result result temp))
       (.op (.exactBin .and result result one))) <|
  .branch (.lt bit commandStart)
    (ram_exact[result ← time - first; result ← result * word; result ← literals + result;
      temp ← bit - valueStart; result ← result + temp; result ← *result])
    (.op (.const result 0))

/-- The caller can reuse the input registers on the next query. -/
theorem preserves_inputs : ∀ i : Fin 13, i.val ≤ 10 → code.Preserves i := by decide

/-- Register image for the accessor at a bucket-local bit query. -/
@[expose] def initial (L : Layout) (i b : ℕ) (mem : ℕ → ℕ) : Data 13 :=
  ⟨![b, i, L.start, L.fixedBits, L.pad, L.valueStart, L.commandStart, L.first, L.word,
    L.literals, 1, 0, 0], mem⟩

/-- The prefix, the compact literal tape and the arithmetic fit the current native words. -/
structure Ready (L : Layout) (i : ℕ) (w : ℕ) : Prop where
  /-- The fixed prefix is addressable. -/
  startEnd : Fits w (L.start + L.fixedBits)
  /-- The exclusive end of the command bits fits in a word. -/
  bitEnd : Fits w (L.commandStart + 3)
  /-- The absolute time is addressable as a number. -/
  time : Fits w i
  /-- A literal address subtracts the first issued row without underflow. -/
  literalFirst : L.pad ≤ i → L.first ≤ i
  /-- Every literal row has its observed value inside the compact tape. -/
  literalEnd : L.pad ≤ i → Fits w (L.literals + (i - L.first + 1) * L.word)

/-- The accessor's immutable and dynamic argument registers. -/
@[expose] def Arguments (L : Layout) (i b : ℕ) (x : Data 13) : Prop :=
  ∀ j : Fin 13, j.val ≤ 10 → x.regs j = (initial L i b x.mem).regs j

/-- The accessor can reuse any scratch image left by previous calls. -/
theorem exec_from {w i b : ℕ} (L : Layout) (ready : Ready L i w) (x : Data 13)
    (args : Arguments L i b x) :
    ∃ y, ExecWithin w code x y 17 ∧ y.mem = x.mem ∧
      y.regs result = expected L x.mem i b := by
  unfold Arguments at args
  have ⟨_, _, _, hFirst, hLit⟩ := ready
  have command : L.commandStart = L.valueStart + L.word := rfl
  have literalFit (j : ℕ) (hi : L.pad ≤ i)
      (hj : j ≤ L.literals + ((i - L.first) * L.word + L.word)) : Fits w j :=
    (hLit hi).of_le (by rwa [Nat.succ_mul])
  have _ := Nat.shiftRight_le (i - L.pad) (L.valueStart - 1 - b)
  have readBit : ((i - L.pad) >>> (L.valueStart - 1 - b)) &&& 1 =
      ((i - L.pad).testBit (L.valueStart - (b + 1))).toNat := by
    rw [show L.valueStart - 1 - b = L.valueStart - (b + 1) by omega,
      Nat.shiftRight_and_one]
  have _ : ((i - L.pad) >>> (L.valueStart - 1 - b)) &&& 1 ≤ 1 := readBit ▸ Bool.toNat_le _
  wram_exec [code, args, initial, Matrix.cons_val, bit, time, start, fixedBits, pad, valueStart,
    commandStart, first, word, literals, one, literalFit, hFirst]
  all_goals
    wram_simp
    clear args
    simp_all only [expected, ↓reduceIte]

/-- A row's chronological bit directly from its fixed start and dense advice value. -/
private theorem expected_emit {w fixed : ℕ} (start pad first tape i : ℕ) (mem : ℕ → ℕ)
    (fixedWord : BitString fixed) (addr : Fin (2 ^ (w + 1))) (val : Fin (2 ^ w))
    (ha : addr.val = i - pad) (hz : i < pad → val.val = 0)
    (hFixed : ∀ j : Fin fixed, mem (start + j.val) = (fixedWord j).toNat)
    (hTape : pad ≤ i → ∀ j : Fin w,
      mem (tape + (i - first) * w + j.val) = (BitString.highBits w val.val j).toNat)
    (j : Fin (fixed + EventOutput.outputWidth w)) :
    let L : Layout := ⟨start, fixed, pad, fixed + 1 + (w + 1), w, first, tape⟩
    expected L mem i j.val =
      (Fin.append fixedWord (Fin.append (probeBits (decide (pad ≤ i)) addr val)
        (fun _ => false)) j).toNat := by
  intro L
  have hCmd : L.commandStart = fixed + 1 + (w + 1) + w := rfl
  refine Fin.addCases (fun j => ?_) (fun z => Fin.addCases
    (fun q => Fin.cases ?_ (fun p => Fin.addCases (fun a => ?_) (fun b => ?_) p) q)
    (fun p => ?_) z) j
  all_goals simp only [expected, L, hCmd, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, probeBits, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
    Fin.val_zero]
  · rw [ite_eq_left j.isLt]
    exact hFixed j
  · dsimp only [EventOutput.probeWidth]
    split_ifs <;> first | rfl | omega
  · split_ifs <;> first | omega | simp [show ¬ pad ≤ i by omega] | simp [show pad ≤ i by omega]
  · have hj := a.isLt
    split_ifs with _ hh
    all_goals try omega
    · rw [BitString.highBits_apply_testBit addr.isLt]
      simp [ha, Nat.sub_eq_zero_of_le hh.le]
    · rw [BitString.highBits_apply_testBit addr.isLt, ha,
        show fixed + 1 + (w + 1) - (fixed + (a.val + 1) + 1) = a.rev.val by
          simp [Fin.val_rev]
          omega]
  · have hj := b.isLt
    split_ifs with _ hh
    all_goals try omega
    · rw [BitString.highBits_apply_testBit val.isLt, hz hh]
      simp
    · rw [show fixed + (w + 1 + b.val + 1) - (fixed + 1 + (w + 1)) = b.val by omega]
      exact hTape (Nat.le_of_not_gt hh) b

/-- The fixed register and zero-slot columns transmitted once per bucket. -/
@[expose] def fixedWord {r k : ℕ} (w : ℕ) (start : PublicWiring.Row r k) :
    BitString ((r + 2) * k + (w + 1)) :=
  Fin.append (RowAdjacency.packedRow start)
    (Fin.append ((BitString.equivFin w).symm 0) (fun _ => false))

/-- The actual dense prefix can be checked from only its clipped literal value bits. -/
theorem expected_issued {h low t r k w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val) (l : Lane h)
    (start : PublicWiring.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (fixed : ∀ b : Fin ((r + 2) * k + (w + 1)),
      mem (fixedAt + b.val) = (fixedWord w start b).toNat)
    (literal : ∀ i : Fin (Clock.bucketAdvice h low t advice l).length, ∀ b : Fin w,
      mem (tape + i.val * w + b.val) =
        (BitString.highBits w ((Clock.bucketAdvice h low t advice l)[i]).2.val b).toNat)
    (o : Offset low) (ho : (Batcher.row l o).val < (Clock.literals h low t advice).length)
    (b : Fin (Clock.tickWidth r k w)) :
    let pad := 2 ^ (h + low) - (advice.length + t)
    let base := l.val * 2 ^ low
    let first := LiteralSlices.cut pad advice.length base
    let plen := (r + 2) * k + (w + 1)
    let L : Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let emit := Clock.issuedLiteral base pad first (Clock.bucketAdvice h low t advice l) o
    expected L mem (Batcher.row l o).val b.val = (Clock.pack start (false, 0) emit b).toNat := by
  intro pad base first plen L emit
  let i := (Batcher.row l o).val
  have hTime : i = base + o.val := (Nat.add_comm ..).trans (congrArg (· + o.val) (Nat.mul_comm ..))
  rw [show (Clock.literals h low t advice).length = pad + advice.length by
    simp [Clock.literals, paddedAdviceRows, pad]] at ho
  by_cases hp : i < pad
  · have he : emit = Fin.append (probeBits false 0 0) (fun _ => false) := by
      dsimp only [emit, Clock.issuedLiteral]
      rw [← hTime, ite_eq_left hp]
    simpa only [he, Clock.pack, fixedWord, show ¬ pad ≤ i from Nat.not_le_of_gt hp, decide_false]
      using expected_emit fixedAt pad (pad + first) tape i mem (fixedWord w start) 0 0
        (Nat.sub_eq_zero_of_le hp.le).symm (fun _ => rfl) fixed
        (fun hh => (Nat.not_le_of_gt hp hh).elim) b
  · have hPad := Nat.le_of_not_gt hp
    let a := i - pad
    have ha : a < advice.length := by omega
    let count := LiteralSlices.count pad advice.length base (2 ^ low)
    have memSlice : first ≤ a ∧ a < first + count := LiteralSlices.mem_slice_iff.mpr
      ⟨ha, by have := o.isLt; omega, by have := o.isLt; omega⟩
    let j : Fin (Clock.bucketAdvice h low t advice l).length :=
      ⟨a - first, (Clock.bucketAdvice_length ..).symm ▸ (by omega : a - first < count)⟩
    have hGet : (Clock.bucketAdvice h low t advice l)[j.val]? = some advice[a] := by
      change ((advice.drop first).take count)[j.val]? = _
      rw [List.getElem?_take_of_lt (by omega : a - first < count), List.getElem?_drop,
        Nat.add_sub_of_le memSlice.1, List.getElem?_eq_getElem ha]
    have hGet' : (Clock.bucketAdvice h low t advice l)[j] = advice[a] :=
      Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans hGet)
    have he : emit = Fin.append (probeBits true advice[a].1 advice[a].2) (fun _ => false) := by
      dsimp only [emit, Clock.issuedLiteral]
      rw [← hTime, ite_eq_right hp]
      change ((Clock.bucketAdvice h low t advice l)[j.val]?).elim _ _ = _
      rw [hGet]
      rfl
    simpa only [he, Clock.pack, fixedWord, hPad, decide_true] using
      expected_emit fixedAt pad (pad + first) tape i mem (fixedWord w start) advice[a].1 advice[a].2
        (dense ⟨a, ha⟩) (fun bad => (hp bad).elim) fixed (fun _ c => by
          simpa only [hGet', show i - (pad + first) = j.val by dsimp only [j, a]; omega] using
            literal j c) b

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals
