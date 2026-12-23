/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
public import CslibFrontier.Computability.WordRAM.Trace.ButterflySlotDirection
public import CslibFrontier.Foundations.Data.BitString.BinaryOrder
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Fits

/-!
# The packet of a physical bucket job

The private job of a physical clock bucket at a butterfly position reads six fields: the words
of the four arcs at the position (outgoing stay and flip, then incoming stay and flip, in the
order of `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.packetArc`), a fixed public word (the
bucket's fixed row), and the literal values issued to the bucket's lane. This file gives the six
fields as references into two bit tapes. The arc words are guessed on a hidden tape with one
block per entry of an arc list, holding that arc's bits in the physical slot order
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SlotDirection.ordinalEquiv`; each port refers to
the block of its arc. The fixed word followed by the issued values is the public tape. Placed in
the compact motif frame, the six references give the job's raw frame, which the shared cut
assembler `Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.frameWords` expands into the
header, the literal words of the six fields and the claim. With header and claim words of at
most `m` bits, public tape length `ext` and private tape length `hid`, the encoded frame and private
tape take at most `2 * ext + hid + 2 * (head.length + claim.length) * (4 * (m + ext + hid) + 2)`
bits plus a term linear in `m + ext + hid`. The word count is multiplied by `m + ext + hid`
because the encoding gives every number of the frame, word or cut cursor, that common width. The
assembly cost is linear in the encoded input.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.arcTape`: the hidden tape of
  the arc words.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.arcRefs`: the references of the
  four arcs at a position into `arcTape`.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.publicTape`: the fixed word
  followed by the issued values.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.PacketRefs`,
  `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.packetRefs`: the six field
  references, with the two public ones on `publicTape`.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.rawFrame`: the job's raw frame,
  with the cuts `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.PacketRefs.cuts`.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.packetWords`: the literal words
  of the six fields.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.read_arcRefs`: each port
  reference reads the bits of its arc, numbered by the physical slot order.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.rawFrame_encoding_length_le`:
  the encoded frame and private tape are bounded by `2 * ext + hid`, plus twice the header and claim
  word count times `4 * (m + ext + hid) + 2`, plus a term linear in `m + ext + hid`.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.rawFrame_cost_le`: the assembly
  cost is linear in the encoded input.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Issuing the jobs” (p. 62)][OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.BitString.TapeField

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket

open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- The hidden tape of an arc list: one block per entry of `arcs`, holding the bits of that arc
in physical slot order. -/
def arcTape {h low width : ℕ} (arcs : List (Arc h))
    (bits : Arc h → Neighbors.Slot h low width ((h + low) * (h + low)) → Bool) :
    BitString (arcs.length * ((SlotDirection.cells h low + h) * width)) :=
  BitString.blocksEquiv.symm fun i j =>
    bits arcs[i] ((SlotDirection.ordinalEquiv h low width).symm j)

/-- The four arcs at `v` as references into the hidden tape of `arcs`: each reads the block of
the first occurrence of its arc. -/
def arcRefs {h exterior portBits : ℕ} (v : Position h) (arcs : List (Arc h))
    (covers : ∀ i, packetArc v i ∈ arcs) (i : Fin 4) :
    FieldRef exterior (arcs.length * portBits) portBits :=
  .hidden ⟨arcs.idxOf (packetArc v i) * portBits, by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (List.idxOf_lt_length_of_mem (covers i))⟩

/-- Bit `j` of the reference to an arc at the position is the bit of the slot numbered `j` in
that arc's word. -/
theorem read_arcRefs {h low width exterior : ℕ} (v : Position h)
    (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs) (pub : BitString exterior)
    (bits : Arc h → Neighbors.Slot h low width ((h + low) * (h + low)) → Bool)
    (i : Fin 4) (j : Fin ((SlotDirection.cells h low + h) * width)) :
    FieldRef.read pub (arcTape arcs bits) (arcRefs v arcs covers i) j =
      bits (packetArc v i) ((SlotDirection.ordinalEquiv h low width).symm j) := by
  let a := packetArc v i
  let n : Fin arcs.length := ⟨arcs.idxOf a, List.idxOf_lt_length_of_mem (covers i)⟩
  simp only [arcRefs, FieldRef.read]
  rw [BitString.sliceBits_apply_of_lt _ _ ((Nat.add_lt_add_left j.isLt _).trans_le
    ((Nat.succ_mul n.val _).symm ▸ Nat.mul_le_mul_right _ n.isLt))]
  rw [show (⟨arcs.idxOf a * ((SlotDirection.cells h low + h) * width) + j.val, _⟩ :
      Fin (arcs.length * ((SlotDirection.cells h low + h) * width))) =
      finProdFinEquiv (n, j) from
    Fin.ext (by simp [finProdFinEquiv, n, Nat.mul_comm, Nat.add_comm])]
  rw [arcTape, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  exact congrArg (bits · _) (List.getElem_idxOf n.isLt)

/-- The public tape is a fixed word followed by the values of an advice slice, each written
high bit first in `w` bits. -/
@[expose] def publicTape {fixedSize w : ℕ} (fixed : BitString fixedSize)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) : BitString (fixedSize + slice.length * w) :=
  Fin.append fixed (BitString.blocksEquiv.symm fun i => BitString.highBits w (slice[i]).2.val)

/-- The six field references of a bucket packet: four ports, the fixed word and the issued
values. -/
structure PacketRefs (portBits fixedSize clipSize exterior hidden : ℕ) where
  /-- Outgoing stay and flip, followed by incoming stay and flip. -/
  port : Fin 4 → FieldRef exterior hidden portBits
  /-- The fixed public word. -/
  fixed : FieldRef exterior hidden fixedSize
  /-- Literal values of exactly the words issued to this bucket. -/
  clipped : FieldRef exterior hidden clipSize

/-- The packet with the given port references, whose fixed word and issued values are the two
parts of a public tape of `fixedSize + clipSize` bits. -/
@[expose] def packetRefs {portBits fixedSize clipSize hidden : ℕ}
    (port : Fin 4 → FieldRef (fixedSize + clipSize) hidden portBits) :
    PacketRefs portBits fixedSize clipSize (fixedSize + clipSize) hidden where
  port := port
  fixed := .exterior ⟨0, by omega⟩
  clipped := .exterior ⟨fixedSize, le_rfl⟩

/-- The fixed reference reads the fixed word of the public tape. -/
theorem read_packetRefs_fixed {portBits fixedSize hidden w : ℕ} (fixed : BitString fixedSize)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (port : Fin 4 → FieldRef (fixedSize + slice.length * w) hidden portBits)
    (guess : BitString hidden) :
    FieldRef.read (publicTape fixed slice) guess (packetRefs port).fixed = fixed :=
  BitString.sliceBits_append_left ..

/-- The clipped reference reads the slice values, each high bit first. -/
theorem read_packetRefs_clipped {portBits fixedSize hidden w : ℕ} (fixed : BitString fixedSize)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (port : Fin 4 → FieldRef (fixedSize + slice.length * w) hidden portBits)
    (guess : BitString hidden) (i : Fin slice.length) (j : Fin w) :
    FieldRef.read (publicTape fixed slice) guess (packetRefs port).clipped
      (finProdFinEquiv (i, j)) = BitString.highBits w (slice[i]).2.val j := by
  change BitString.sliceBits (publicTape fixed slice) fixedSize (slice.length * w) _ = _
  rw [publicTape, BitString.sliceBits_append_right, BitString.blocksEquiv_symm_apply,
    Equiv.symm_apply_apply]

/-- The nine cuts of the packet's frame: the four ports, the fixed word and the issued values,
each without padding, then three empty cuts. -/
@[expose] def PacketRefs.cuts {portBits f c ext hid : ℕ} (D : PacketRefs portBits f c ext hid)
    (i : Fin 9) : RawCut :=
  if h : i.val < 4 then (D.port ⟨i.val, h⟩).rawCut 0
  else if i.val = 4 then D.fixed.rawCut 0
  else if i.val = 5 then D.clipped.rawCut 0
  else ⟨false, 0, 0, 0⟩

/-- The job's frame: the header words, the packet's cuts, no scratch, the claim words, and the
public tape. -/
@[expose] def rawFrame {portBits f c ext hid : ℕ} (head : List ℕ)
    (D : PacketRefs portBits f c ext hid) (pub : BitString ext) (claim : List ℕ) : RawFrame :=
  ⟨head, D.cuts, 0, claim, List.ofFn pub⟩

/-- The literal words of the six fields, one bit per word. -/
@[expose] def packetWords {portBits f c ext hid : ℕ} (D : PacketRefs portBits f c ext hid)
    (pub : BitString ext) (guess : BitString hid) : List ℕ :=
  let words := fun i => List.ofFn (fun j => (FieldRef.read pub guess (D.port i) j).toNat)
  words 0 ++ words 1 ++ words 2 ++ words 3 ++
    List.ofFn (fun j => (FieldRef.read pub guess D.fixed j).toNat) ++
    List.ofFn (fun j => (FieldRef.read pub guess D.clipped j).toNat)

/-- The cut assembler expands the raw frame into the header, the packet words and the claim. -/
theorem rawFrame_words {portBits f c ext hid : ℕ} (head : List ℕ)
    (D : PacketRefs portBits f c ext hid) (pub : BitString ext) (claim : List ℕ)
    (guess : BitString hid) :
    frameWords (rawFrame head D pub claim, List.ofFn guess) =
      head ++ packetWords D pub guess ++ claim := by
  simp only [frameWords, frameFields, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.flatMap_cons, List.flatMap_nil, RawFrame.cutInput, rawFrame,
    PacketRefs.cuts, readCutInput, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceLT,
    ↓reduceDIte, Nat.reduceEqDiff, ↓reduceIte, readCut_rawCut, List.replicate_zero,
    List.append_nil, List.map_ofFn, List.append_assoc, packetWords, Function.comp_def]
  simp only [readCut, List.take_zero, List.replicate_zero, List.append_nil, List.map_nil]
  rfl

private theorem fieldRef_endpoint {ext hid size : ℕ} (ref : FieldRef ext hid size) :
    (ref.rawCut 0).start + (ref.rawCut 0).length + (ref.rawCut 0).padding ≤ ext + hid := by
  cases ref with
  | exterior s | hidden s =>
    have := s.endpoint
    change s.start + size + 0 ≤ ext + hid
    omega

private theorem cuts_endpoint {portBits f c ext hid : ℕ} (D : PacketRefs portBits f c ext hid)
    (i : Fin 9) : (D.cuts i).start + (D.cuts i).length + (D.cuts i).padding ≤ ext + hid := by
  unfold PacketRefs.cuts
  split_ifs
  · exact fieldRef_endpoint (D.port _)
  · exact fieldRef_endpoint D.fixed
  · exact fieldRef_endpoint D.clipped
  · exact Nat.zero_le _

private theorem cuts_fits {portBits f c ext hid cap : ℕ} (D : PacketRefs portBits f c ext hid)
    (h : ext + hid ≤ cap) (i : Fin 9) :
    Fits cap (D.cuts i).start ∧ Fits cap (D.cuts i).length ∧ Fits cap (D.cuts i).padding := by
  have hi := (cuts_endpoint D i).trans h
  exact ⟨by fits, by fits, by fits⟩

/-- Once the header and claim words fit in `m` bits, the encoded frame followed by the private
tape is at most `2 * ext + hid`, plus `2 * (head.length + claim.length)` times
`4 * (m + ext + hid) + 2`, plus a term linear in `m + ext + hid`. The word count is multiplied
by `m + ext + hid` because the encoding gives every number of the frame that common width: a word
needs at most `m` bits and a cut cursor at most the combined tape length. -/
theorem rawFrame_encoding_length_le {portBits f c ext hid m : ℕ} (head : List ℕ)
    (D : PacketRefs portBits f c ext hid) (pub : BitString ext) (claim : List ℕ)
    (guess : BitString hid) (hHead : ∀ x ∈ head, Fits m x)
    (hClaim : ∀ x ∈ claim, Fits m x) :
    let cap := m + ext + hid
    (framedInput (rawFrame head D pub claim, List.ofFn guess)).length ≤
      2 * ext + hid + 2 * ((head.length + claim.length) * (4 * cap + 2)) +
        364 * cap + 405 := by
  intro cap
  have hm : m ≤ cap := by dsimp only [cap]; omega
  have hDesc := RawFrame.encoding_length (rawFrame head D pub claim)
    (fun n hn => (hHead n hn).mono hm) (fun n hn => (hClaim n hn).mono hm)
    (Nat.two_pow_pos _) (cuts_fits D (by omega))
  enc_len [rawFrame, List.length_ofFn] at hDesc ⊢

/-- The assembly cost of the raw frame is linear in its encoded input. Every cut endpoint is
bounded by the length of its tape. -/
theorem rawFrame_cost_le {portBits f c ext hid : ℕ} (head : List ℕ)
    (D : PacketRefs portBits f c ext hid) (pub : BitString ext) (claim : List ℕ)
    (guess : BitString hid) :
    let F := rawFrame head D pub claim
    frameCost (F, List.ofFn guess) ≤ 120 * ((framedInput (F, List.ofFn guess)).length + 1) := by
  intro F
  have hCost := frameCost_le F (List.ofFn guess) (cuts_fits D le_rfl) (cuts_endpoint D)
  have hExterior := RawFrame.encoding_exterior_length_le F
  enc_len [F, rawFrame, List.length_ofFn] at hCost hExterior ⊢

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket
