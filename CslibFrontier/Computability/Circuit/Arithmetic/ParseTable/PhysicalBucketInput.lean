/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketPacket
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Tactic.EncLen

/-!
# The input layout and request budget of a physical bucket job

The private job of a physical clock bucket at a butterfly position is a raw frame
(`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.rawFrame`): a header, the six
packet references of `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.packetRefs`
and a claim, with the bucket's fixed word and issued values on the public tape. The header has
1936 words, the register image of the bucket verifier of #8623, which has 1936 registers. With no
claim, the expansion is the word-RAM input of the bucket before its program words. This file
gives the addresses of that input. After the input length and the header come the four port
words, each holding one bit per slot in the order
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SlotDirection.ordinalEquiv`, then the fixed word,
then the issued values, high bit first. Every port bit, fixed bit and issued bit is read back from
the loaded memory at its address, and a word width that holds the header and the input length
holds every input word.

The job is issued to a private machine as a request: the word width in unary, the clock allowance
in binary, then the framed descriptor and the private tape. This is the request of
`Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock` for the
frame encoding `Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.framedInput`. Let
`3 ≤ n`. If the word width is below `n`, the clock allowance, the private tape length and the
number of expanded frame words are at most `n ^ 2`, and the header and claim words fit the word
width, then the request length plus the cost of expanding the frame is at most `n ^ 18`, the
preparation budget of that theorem.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputWords`: the expanded
  input words of a bucket job without a claim.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputBase`,
  `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputFixed`,
  `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputClip`: the addresses
  of the first port, the fixed word and the issued values.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputPortSize`: the bit
  count of a port word.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.requestEncoding`: the
  request to the private machine.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputWords_port`,
  `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputWords_fixed`,
  `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputWords_clipped`: the
  port bits, the fixed word and the issued values are at their addresses in the loaded input.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputWords_fits`: a word
  width that holds the header and the input length holds every input word.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputPortSize_le`: a port
  has at most `256 * 2 ^ low * (w + 6) ^ 3` bits once the clock index and the row bus fit the
  word up to one and five bits.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.rawFrame_preparation_le`:
  the request and the frame expansion together cost at most `n ^ 18`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Issuing the jobs” (p. 62)][OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.BitString.TapeField

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket

open Layers Clock Turing.MultiTapeTM
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- The address of the first port word, after the input length and the 1936 header words. The
header is the register image of the bucket verifier of #8623, which has 1936 registers. -/
abbrev inputBase : ℕ := 1936 + 1

/-- The number of bits of a port word: one per slot of an arc of the clock. -/
abbrev inputPortSize (h low r k w : ℕ) : ℕ :=
  (SlotDirection.cells h low + h) * (Clock.tickWidth r k w + Clock.memoryWidth h low w)

/-- A port of a clock whose index `h + low` has at most `w + 1` bits and whose row bus has at most
`w + 5` bits has at most `256 * 2 ^ low * (w + 6) ^ 3` bits. -/
theorem inputPortSize_le {h low k w : ℕ} (hd : h + low ≤ w + 1) (hk : k ≤ w + 5) :
    inputPortSize h low 115 k w ≤ 256 * 2 ^ low * (w + 6) ^ 3 := by
  have hS : 0 < 2 ^ low := Nat.two_pow_pos low
  have hCells : SlotDirection.cells h low + h ≤ 2 * (w + 6) ^ 2 * 2 ^ low := by
    have hh : h ≤ (w + 6) ^ 2 * 2 ^ low :=
      (by nlinarith : h ≤ (w + 6) ^ 2).trans (Nat.le_mul_of_pos_right _ hS)
    have hsq : (h + low) * (h + low) + 1 ≤ (w + 6) ^ 2 := by nlinarith
    calc
      _ ≤ (w + 6) ^ 2 * 2 ^ low + (w + 6) ^ 2 * 2 ^ low :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hsq) hh
      _ = _ := by ring
  have hBits : Clock.tickWidth 115 k w + Clock.memoryWidth h low w ≤ 128 * (w + 6) := by
    simp only [Clock.tickWidth, Clock.memoryWidth, EventOutput.outputWidth,
      EventOutput.probeWidth, Memory.fields]
    omega
  calc
    _ ≤ (2 * (w + 6) ^ 2 * 2 ^ low) * (128 * (w + 6)) := Nat.mul_le_mul hCells hBits
    _ = _ := by ring

/-- The address of the fixed word, after the four port words. -/
abbrev inputFixed (h low r k w : ℕ) : ℕ := inputBase + 4 * inputPortSize h low r k w

/-- The address of the issued values, after the fixed word. -/
abbrev inputClip (h low r k w : ℕ) : ℕ := inputFixed h low r k w + ((r + 2) * k + (w + 1))

/-- The expanded input words of a bucket job without a claim, which precede its program words:
the header, the four arcs at `v` read from the hidden tape of `arcs`, the fixed word of `start`
and the issued values of `slice`. -/
@[expose] def inputWords {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) : List ℕ :=
  frameWords (rawFrame (List.ofFn head)
      (packetRefs (arcRefs (portBits := inputPortSize h low r k w) v arcs covers))
      (publicTape (BucketLiterals.fixedWord w start) slice) [],
    List.ofFn (arcTape arcs bits))

private def portWords {h low r k w : ℕ} (v : Position h)
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 4) : List ℕ :=
  List.ofFn (fun j : Fin (inputPortSize h low r k w) =>
    (bits (packetArc v i) ((SlotDirection.ordinalEquiv h low _).symm j)).toNat)

private theorem portWords_length {h low r k w : ℕ} (v : Position h)
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 4) :
    (portWords v bits i).length = inputPortSize h low r k w := List.length_ofFn

private def fixedWords {r k : ℕ} (w : ℕ) (start : PublicWiring.Row r k) : List ℕ :=
  List.ofFn (fun j => (BucketLiterals.fixedWord w start j).toNat)

private def clipWords {w : ℕ} (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) : List ℕ :=
  List.ofFn (fun z : Fin (slice.length * w) =>
    let (i, j) := finProdFinEquiv.symm z
    (BitString.highBits w (slice[i]).2.val j).toNat)

private theorem inputWords_eq {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) :
    inputWords head v arcs covers start slice bits =
      List.ofFn head ++ portWords v bits 0 ++ portWords v bits 1 ++ portWords v bits 2 ++
        portWords v bits 3 ++ fixedWords w start ++ clipWords slice := by
  rw [inputWords, rawFrame_words, List.append_nil]
  let D := packetRefs (fixedSize := (r + 2) * k + (w + 1)) (clipSize := slice.length * w)
    (arcRefs (portBits := inputPortSize h low r k w) v arcs covers)
  let pub := publicTape (BucketLiterals.fixedWord w start) slice
  let guess := arcTape arcs bits
  have port (i : Fin 4) : List.ofFn (fun j => (FieldRef.read pub guess (D.port i) j).toNat) =
      portWords v bits i :=
    congrArg List.ofFn <| funext fun j =>
      congrArg Bool.toNat (read_arcRefs v arcs covers pub bits i j)
  have fixed : List.ofFn (fun j => (FieldRef.read pub guess D.fixed j).toNat) =
      fixedWords w start := by
    rw [read_packetRefs_fixed (BucketLiterals.fixedWord w start) slice, fixedWords]
  have clip : List.ofFn (fun j => (FieldRef.read pub guess D.clipped j).toNat) =
      clipWords slice := by
    apply congrArg List.ofFn
    funext z
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective z
    have h := read_packetRefs_clipped (BucketLiterals.fixedWord w start) slice
      (arcRefs v arcs covers) guess i j
    simpa only [clipWords, Equiv.symm_apply_apply] using congrArg Bool.toNat h
  change List.ofFn head ++ packetWords D pub guess = _
  simp only [packetWords, port, fixed, clip, List.append_assoc]

/-- The input ends with the issued values: one past its length is the address after the last
issued bit. -/
theorem inputWords_length {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) :
    (inputWords head v arcs covers start slice bits).length + 1 =
      inputClip h low r k w + slice.length * w := by
  rw [inputWords_eq]
  simp only [List.length_append, List.length_ofFn, portWords_length, fixedWords, clipWords]
  dsimp only [inputClip, inputFixed, inputBase]
  omega

/-- A word width that holds the header words and the input length holds every input word: the
other words are bits. -/
theorem inputWords_fits {h low r k w m : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool)
    (hLength : Fits m (inputWords head v arcs covers start slice bits).length)
    (hHead : ∀ i, Fits m (head i)) :
    InputFits m (inputWords head v arcs covers start slice bits) := by
  have hOne : Fits m 1 := hLength.of_le <| by
    have := inputWords_length head v arcs covers start slice bits
    dsimp only [inputClip, inputFixed, inputBase] at this
    omega
  refine ⟨hLength, fun x hx => ?_⟩
  rw [inputWords_eq] at hx
  simp only [List.mem_append, List.mem_ofFn, portWords, fixedWords, clipWords] at hx
  rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx)
  all_goals
    first
    | obtain ⟨i, rfl⟩ := hx; exact hHead i
    | obtain ⟨i, rfl⟩ := hx; exact hOne.of_le (Bool.toNat_le _)

/-- Bit `s` of port `i` is at address `inputBase + i * inputPortSize + SlotDirection.ordinal s`
of the loaded input. -/
theorem inputWords_port {q h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 4) (s : Port h low r k w) :
    (Data.init (inputWords head v arcs covers start slice bits) : Data q).mem
      (inputBase + i.val * inputPortSize h low r k w + SlotDirection.ordinal s) =
      (bits (packetArc v i) s).toNat := by
  rw [inputWords_eq, ← SlotDirection.ordinalEquiv_val s]
  let header := List.ofFn head
  let block := portWords v bits
  let tail := fixedWords w start ++ clipWords slice
  let j := SlotDirection.ordinalEquiv h low _ s
  have read (p a : List ℕ) (b : Fin 4)
      (addr : inputBase + b.val * inputPortSize h low r k w = p.length + 1 := by
        simp only [header, block, List.length_append, List.length_ofFn, portWords_length,
          inputBase]
        omega) :
      (Data.init (p ++ block b ++ a) : Data q).mem
        (inputBase + b.val * inputPortSize h low r k w + j.val) =
        (bits (packetArc v b) s).toNat := by
    rw [addr]
    refine (Data.init_mem_slice _ p (block b) a (i := j.val) (List.append_assoc ..)
      (by simp only [block, portWords_length]; exact j.isLt) rfl).trans ?_
    simp only [block, portWords, List.getElem_ofFn, Fin.eta, j, Equiv.symm_apply_apply]
  fin_cases i
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read header (block 1 ++ block 2 ++ block 3 ++ tail) 0
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read (header ++ block 0) (block 2 ++ block 3 ++ tail) 1
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read (header ++ block 0 ++ block 1) (block 3 ++ tail) 2
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read (header ++ block 0 ++ block 1 ++ block 2) tail 3

/-- Bit `j` of the fixed word of `start` is at address `inputFixed + j` of the loaded input. -/
theorem inputWords_fixed {q h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (j : Fin ((r + 2) * k + (w + 1))) :
    (Data.init (inputWords head v arcs covers start slice bits) : Data q).mem
      (inputFixed h low r k w + j.val) = (BucketLiterals.fixedWord w start j).toNat := by
  let before := List.ofFn head ++ portWords v bits 0 ++ portWords v bits 1 ++
    portWords v bits 2 ++ portWords v bits 3
  have hBefore : before.length + 1 = inputFixed h low r k w := by
    simp only [before, List.length_append, List.length_ofFn, portWords_length]
    dsimp only [inputFixed, inputBase]
    omega
  rw [inputWords_eq, ← hBefore]
  refine (Data.init_mem_slice _ before (fixedWords w start) (clipWords slice) (i := j.val)
    (List.append_assoc ..) (by simp only [fixedWords, List.length_ofFn]; exact j.isLt) rfl).trans ?_
  simp only [fixedWords, List.getElem_ofFn]

/-- Bit `j` of issued value `i`, high bit first, is at address `inputClip + i * w + j` of the
loaded input. -/
theorem inputWords_clipped {q h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (i : Fin slice.length) (j : Fin w) :
    (Data.init (inputWords head v arcs covers start slice bits) : Data q).mem
      (inputClip h low r k w + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat := by
  let before := List.ofFn head ++ portWords v bits 0 ++ portWords v bits 1 ++
    portWords v bits 2 ++ portWords v bits 3 ++ fixedWords w start
  have hBefore : before.length + 1 = inputClip h low r k w := by
    simp only [before, List.length_append, List.length_ofFn, portWords_length, fixedWords]
    dsimp only [inputClip, inputFixed, inputBase]
    omega
  have hIndex : (finProdFinEquiv (i, j)).val = i.val * w + j.val := by
    simp only [finProdFinEquiv_apply_val]
    ac_rfl
  rw [inputWords_eq, ← hBefore, Nat.add_assoc, ← hIndex]
  refine (Data.init_mem_slice _ before (clipWords slice) [] (i := (finProdFinEquiv (i, j)).val)
    ((List.append_nil _).symm.trans (List.append_assoc ..))
    (by simp only [clipWords, List.length_ofFn, Fin.isLt]) rfl).trans ?_
  simp only [clipWords, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

/-- A bucket is issued at most one value per row, so its fixed word and issued values take at
most two port widths. -/
theorem inputClip_add_bucketAdvice_le {h low t r k w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (l : Lane h) :
    inputClip h low r k w + (Clock.bucketAdvice h low t advice l).length * w ≤
      inputBase + 6 * inputPortSize h low r k w := by
  have hSlice : (Clock.bucketAdvice h low t advice l).length ≤ 2 ^ low := by
    rw [Clock.bucketAdvice_length]
    exact LiteralSlices.count_le ..
  let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
  have hPort : 2 ^ low * W ≤ inputPortSize h low r k w :=
    Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_add_right _ _))
  have hFixed : (r + 2) * k + (w + 1) ≤ inputPortSize h low r k w :=
    (show (r + 2) * k + (w + 1) ≤ W by dsimp only [W, Clock.tickWidth]; omega).trans
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)).trans hPort)
  have hClip : (Clock.bucketAdvice h low t advice l).length * w ≤ inputPortSize h low r k w :=
    (Nat.mul_le_mul hSlice (show w ≤ W by dsimp only [W, Clock.tickWidth]; omega)).trans hPort
  dsimp only [inputClip, inputFixed]
  omega

/-- The request to the private machine of a bucket job: the word width in unary, the clock
allowance in binary, then the framed descriptor followed by the private tape. This is the request
of `Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock` for the
frame encoding `Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.framedInput`. -/
noncomputable abbrev requestEncoding : ℕ × ℕ × (RawFrame × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encNat framedInput)

/-- Preparing a bucket job costs at most `n ^ 18`: the request together with the cost of
expanding its frame. This holds once `3 ≤ n`, the word width is below `n`, the clock allowance,
the private tape length and the number of expanded frame words are at most `n ^ 2`, and the
header and claim words fit the word width. The expansion contains the `f + c` words of the fixed
and issued fields, so the public tape is no longer than the word count. `n ^ 18` is the
preparation budget of
`Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock`; the proof
gives the degree-four bound `242120 * n ^ 4`. -/
theorem rawFrame_preparation_le {portBits f c hid m n T : ℕ} (head claim : List ℕ)
    (D : PacketRefs portBits f c (f + c) hid) (pub : BitString (f + c)) (guess : BitString hid)
    (hn : 3 ≤ n) (hm : m < n) (hT : T ≤ n ^ 2) (hHid : hid ≤ n ^ 2)
    (hWords : (frameWords (rawFrame head D pub claim, List.ofFn guess)).length ≤ n ^ 2)
    (hHead : ∀ x ∈ head, Fits m x) (hClaim : ∀ x ∈ claim, Fits m x) :
    let frame := (rawFrame head D pub claim, List.ofFn guess)
    (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 := by
  intro frame
  have hLength : head.length + claim.length + (f + c) ≤ n ^ 2 := by
    rw [rawFrame_words] at hWords
    simp only [packetWords, List.length_append, List.length_ofFn] at hWords
    omega
  have hRequest : (requestEncoding (m, T, frame)).length ≤ 2 * (m + T + (f + c)) + hid +
      2 * ((head.length + claim.length) * (4 * (m + (f + c) + hid) + 2)) +
        364 * (m + (f + c) + hid) + 407 := by
    have hFrame := rawFrame_encoding_length_le head D pub claim guess hHead hClaim
    have hTime : (encNat T).length ≤ T := length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self
    dsimp only [frame]
    enc_len [requestEncoding] at hFrame ⊢
  have hCost : frameCost frame ≤ 120 * ((framedInput frame).length + 1) :=
    rawFrame_cost_le head D pub claim guess
  have hFramed : (framedInput frame).length ≤ (requestEncoding (m, T, frame)).length := by
    enc_len [requestEncoding]
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ (by omega) (by decide)
  have hn4 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hMeta : (head.length + claim.length) * (4 * (m + (f + c) + hid) + 2) ≤
      n ^ 2 * (14 * n ^ 2) := Nat.mul_le_mul (by omega) (by omega)
  have hSquare : n ^ 2 * (14 * n ^ 2) = 14 * n ^ 4 := by rw [Nat.mul_left_comm, ← Nat.pow_add]
  have hBig : 242120 * n ^ 4 ≤ n ^ 18 := calc
    _ ≤ n ^ 14 * n ^ 4 :=
      Nat.mul_le_mul_right _ ((by decide : 242120 ≤ 3 ^ 14).trans (Nat.pow_le_pow_left hn _))
    _ = n ^ 18 := by rw [← Nat.pow_add]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket
