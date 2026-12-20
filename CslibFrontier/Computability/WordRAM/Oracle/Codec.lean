/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.WordRAM.MemorySlice
public import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.ToChunks

/-!
# Memory slice and word-array codecs for oracle Word-RAM

Provides contiguous RAM slice writes (`writeSlice`) and address-space guards (`SliceInBounds`)
over `WordRAM.readMemSlice` preserving word bounds (`Data.Bounded`), together with bitstring codecs
built on `List.toChunks`, `Cslib.BitString.lowBits`, and `Cslib.BitString.lsbValue` (`packBits`,
`unpackBitsRaw`, `PackedRepFits`, `FunctionOracleCodec.packed`) used by `WordRAM.Oracle` to mediate
between RAM word slices and `List Bool`-valued oracle channels (`FunctionOracleComp`).

## Request and reply boundary conventions

* `FunctionOracleCodec.packed w` encodes/decodes bitstrings as `[bitLen] ++ packBits w bs`
  (`0 < w`).
* Request decoding (`encodeReq`) is total and truncating on malformed or short headers: an empty
  word slice `[]` yields `[]`, and `bitLen :: words` returns `(unpackBitsRaw w words).take bitLen`
  (length `min bitLen (w * words.length)`). For example, at `w = 2`, request `[3, 1]` yields
  `2` bits `[true, false]` and `[1]` yields `[]`. Excess trailing bits/words are ignored.
* A `bs`-bit reply fits `FunctionOracleCodec.packed w` iff `PackedRepFits w bs.length`, i.e.,
  `0 < w`, the length header fits (`Fits w bs.length`), and the encoded slice
  `[bs.length] ++ packBits w bs` has word length fitting `w`
  (`Fits w (1 + (bs.length + w - 1) / w)`). Thus `w = 2` admits a `3`-bit reply (`1 + 2 = 3 < 4`),
  while `w = 1` admits only the empty `0`-bit reply.

## Main definitions

* `Cslib.WordRAM.writeSlice`, `Cslib.WordRAM.SliceInBounds`: contiguous memory slice updates in
  `Data r` and `w`-bit address-space bounds.
* `Cslib.WordRAM.packBits`, `Cslib.WordRAM.unpackBitsRaw`, `Cslib.WordRAM.PackedRepFits`: packing
  bitstrings into `w`-bit words and exact encoded reply bounds.
* `Cslib.WordRAM.FunctionOracleCodec`: configurable codec translating RAM word slices to/from
  bitstring oracle payloads, with canonical `FunctionOracleCodec.packed`.

## Main results

* `Cslib.WordRAM.sliceInBounds_fits_add`: every cell in an in-bounds slice fits width `w`.
* `Cslib.WordRAM.packBits_cons`, `Cslib.WordRAM.length_packBits`, `Cslib.WordRAM.packBits_fits`,
  `Cslib.WordRAM.unpackBitsRaw_packBits`: one-step recursion, exact length, `w`-bit fit, and
  round-trip unpacking.
* `Cslib.WordRAM.FunctionOracleCodec.packed_fits_iff`: characterization of replies accepted under
  `FunctionOracleCodec.packed`.
-/

public section

namespace Cslib.WordRAM

open Cslib.ForMathlib.List (length_pos_and_le_of_mem_toChunks length_toChunks length_toChunks_le
  toChunks_of_ne_nil)

/-! ## Memory slices -/

theorem mem_readMemSlice_fits {w r : ℕ} {data : Data r} (h : data.Bounded w) (base len : ℕ) :
    ∀ v ∈ readMemSlice data.mem base len, Fits w v := by
  intro v hv
  obtain ⟨_, _, rfl⟩ := mem_readMemSlice_iff.mp hv
  exact h.2 _

/-- Write a list of words sequentially starting at address `base`. -/
@[expose] def writeSlice {r : ℕ} (data : Data r) (base : ℕ) : List ℕ → Data r
  | [] => data
  | v :: vs => writeSlice (data.write base v) (base + 1) vs

@[simp]
theorem writeSlice_nil {r : ℕ} (data : Data r) (base : ℕ) :
    writeSlice data base [] = data := rfl

@[simp]
theorem writeSlice_cons {r : ℕ} (data : Data r) (base v : ℕ) (vs : List ℕ) :
    writeSlice data base (v :: vs) = writeSlice (data.write base v) (base + 1) vs := rfl

@[simp]
theorem writeSlice_regs {r : ℕ} (data : Data r) (base : ℕ) (vals : List ℕ) :
    (writeSlice data base vals).regs = data.regs := by
  induction vals generalizing data base with
  | nil => rfl
  | cons v vs ih => simp [writeSlice_cons, ih]

theorem writeSlice_mem_of_lt {r : ℕ} {data : Data r} {base a : ℕ} (vals : List ℕ) (ha : a < base) :
    (writeSlice data base vals).mem a = data.mem a := by
  induction vals generalizing data base with
  | nil => rfl
  | cons v vs ih =>
    rw [writeSlice_cons, ih (by omega), Data.write_mem, Function.update_of_ne (by omega)]

theorem writeSlice_mem_of_ge {r : ℕ} {data : Data r} {base a : ℕ} (vals : List ℕ)
    (ha : base + vals.length ≤ a) : (writeSlice data base vals).mem a = data.mem a := by
  induction vals generalizing data base with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at ha
    rw [writeSlice_cons, ih (by omega), Data.write_mem, Function.update_of_ne (by omega)]

theorem writeSlice_mem_add {r : ℕ} (data : Data r) (base : ℕ) (vals : List ℕ) {i : ℕ}
    (hi : i < vals.length) : (writeSlice data base vals).mem (base + i) = vals[i] := by
  induction vals generalizing data base i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero =>
      rw [Nat.add_zero, writeSlice_cons, writeSlice_mem_of_lt vs (by omega), Data.write_mem]
      simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      rw [writeSlice_cons, show base + (i + 1) = (base + 1) + i by omega, ih _ _ hi]
      rfl

theorem readMemSlice_writeSlice {r : ℕ} (data : Data r) (base : ℕ) (vals : List ℕ) :
    readMemSlice (writeSlice data base vals).mem base vals.length = vals := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [getElem_readMemSlice]
  exact writeSlice_mem_add data base vals (by simpa using hi)

theorem Data.Bounded.writeSlice {w r : ℕ} {data : Data r} (h : data.Bounded w) (base : ℕ)
    {vals : List ℕ} (hv : ∀ v ∈ vals, Fits w v) :
    (WordRAM.writeSlice data base vals).Bounded w := by
  induction vals generalizing data base with
  | nil => exact h
  | cons v vs ih =>
    exact ih (h.write (hv v (List.mem_cons_self ..))) (base + 1)
      fun u hu => hv u (List.mem_cons_of_mem v hu)

/-- A contiguous slice `[base, base + len)` fits inside the `w`-bit address space
`{0, ..., 2 ^ w - 1}`. This excludes extended or wrap-around addresses such as base `3`, length
`2` (touching address `4`) at width `2`. -/
@[expose] def SliceInBounds (w base len : ℕ) : Prop :=
  base + len ≤ 2 ^ w

instance (w base len : ℕ) : Decidable (SliceInBounds w base len) :=
  inferInstanceAs (Decidable (base + len ≤ 2 ^ w))

/-- Every address accessed inside an in-bounds slice fits in a `w`-bit word. -/
theorem sliceInBounds_fits_add {w base len i : ℕ} (h : SliceInBounds w base len)
    (hi : i < len) : Fits w (base + i) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) h

/-- An empty slice at a fitting base address is always in bounds. -/
theorem sliceInBounds_zero {w base : ℕ} (hb : Fits w base) : SliceInBounds w base 0 :=
  Nat.le_of_lt hb

/-! ## Word-to-bits and bit-packing codecs -/

private theorem take_lowBits_lsbValue {w : ℕ} (bs : List Bool) (hle : bs.length ≤ w) :
    (BitString.lowBits w (BitString.lsbValue bs)).take bs.length = bs := by
  rw [BitString.lowBits, ← List.map_take, List.take_range, min_eq_left hle]
  exact BitString.lowBits_lsbValue bs

/-- Pack a bitstring into a list of `w`-bit words (returning `[]` when `w = 0`). -/
def packBits (w : ℕ) (bs : List Bool) : List ℕ :=
  if w = 0 then [] else (bs.toChunks w).map BitString.lsbValue

/-- Unpack a list of `w`-bit words by concatenating their `w`-bit `BitString.lowBits`
expansions. -/
@[expose] def unpackBitsRaw (w : ℕ) (ws : List ℕ) : List Bool :=
  ws.flatMap (BitString.lowBits w)

@[simp]
theorem unpackBitsRaw_nil (w : ℕ) : unpackBitsRaw w [] = [] := rfl

@[simp]
theorem packBits_zero (bs : List Bool) : packBits 0 bs = [] := by
  simp [packBits]

@[simp]
theorem packBits_nil (w : ℕ) : packBits w [] = [] := by
  unfold packBits
  split_ifs with hw
  · rfl
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    have hlen : (List.toChunks w ([] : List Bool)).length = 0 := by
      simpa [Nat.zero_add, Nat.div_eq_of_lt (by omega : w - 1 < w)] using
        length_toChunks hwpos ([] : List Bool)
    rw [List.eq_nil_of_length_eq_zero hlen, List.map_nil]

/-- One-step recursion equation for `packBits` on non-empty bitstrings when `0 < w`. -/
theorem packBits_cons {w : ℕ} (hw : 0 < w) (b : Bool) (bs : List Bool) :
    packBits w (b :: bs) =
      BitString.lsbValue ((b :: bs).take w) :: packBits w ((b :: bs).drop w) := by
  simp only [packBits, hw.ne', ↓reduceIte, toChunks_of_ne_nil hw (List.cons_ne_nil b bs),
    List.map_cons]

@[simp]
theorem packBits_singleton {w : ℕ} (hw : 0 < w) (b : Bool) :
    packBits w [b] = [b.toNat] := by
  have h1 : ([b] : List Bool).length ≤ w := Nat.succ_le_of_lt hw
  rw [packBits_cons hw, List.take_of_length_le h1, List.drop_eq_nil_of_le h1,
    packBits_nil, BitString.lsbValue_singleton]

/-- Every word emitted by `packBits w bs` fits in `w` bits. -/
theorem packBits_fits (w : ℕ) (bs : List Bool) : ∀ v ∈ packBits w bs, Fits w v := by
  intro v hv
  by_cases hw : w = 0
  · subst hw; simp at hv
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    simp only [packBits, hw, ↓reduceIte, List.mem_map] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    have hcle := (length_pos_and_le_of_mem_toChunks hwpos hc).2
    exact (BitString.lsbValue_lt c).trans_le (Nat.pow_le_pow_right (by decide) hcle)

/-- Exact packed word count `⌈bs.length / w⌉` when `0 < w`. -/
theorem length_packBits {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packBits w bs).length = (bs.length + w - 1) / w := by
  simp [packBits, hw.ne', length_toChunks hw]

/-- Packed word count never exceeds the bit length. -/
theorem length_packBits_le (w : ℕ) (bs : List Bool) : (packBits w bs).length ≤ bs.length := by
  by_cases hw : w = 0
  · subst hw; simp
  · simpa [packBits, hw] using length_toChunks_le (Nat.pos_of_ne_zero hw) bs

/-- Unpacking `packBits w bs` and taking `bs.length` bits recovers `bs` whenever `0 < w`. -/
theorem unpackBitsRaw_packBits {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (unpackBitsRaw w (packBits w bs)).take bs.length = bs := by
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs with
  | _ n ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      subst hlen
      rw [packBits_cons hw]
      have hcat :
          unpackBitsRaw w (BitString.lsbValue ((b :: bs).take w) :: packBits w ((b :: bs).drop w)) =
            BitString.lowBits w (BitString.lsbValue ((b :: bs).take w)) ++
              unpackBitsRaw w (packBits w ((b :: bs).drop w)) := rfl
      rw [hcat]
      by_cases hxw : (b :: bs).length ≤ w
      · have hnil : (b :: bs).drop w = [] := List.drop_eq_nil_of_le hxw
        rw [hnil, packBits_nil, unpackBitsRaw_nil, List.append_nil, List.take_of_length_le hxw]
        exact take_lowBits_lsbValue (b :: bs) hxw
      · have hwle : w ≤ (b :: bs).length := by omega
        have hdrop_lt : ((b :: bs).drop w).length < (b :: bs).length := by simp; omega
        have htail := ih ((b :: bs).drop w).length hdrop_lt ((b :: bs).drop w) rfl
        have hhead :
            BitString.lowBits w (BitString.lsbValue ((b :: bs).take w)) = (b :: bs).take w := by
          have htake := take_lowBits_lsbValue ((b :: bs).take w) (List.length_take_le _ _)
          rwa [List.length_take_of_le hwle, List.take_of_length_le (by simp)] at htake
        rw [hhead, List.take_append, List.take_of_length_le (by simp),
          List.length_take_of_le hwle,
          show (b :: bs).length - w = ((b :: bs).drop w).length by simp,
          htail, List.take_append_drop]

/-- Exact reply-length envelope accepted by `FunctionOracleCodec.packed w`: positive width `w`,
fitting length header `len < 2 ^ w`, and fitting encoded slice length
`1 + (len + w - 1) / w < 2 ^ w`. -/
@[expose] def PackedRepFits (w len : ℕ) : Prop :=
  0 < w ∧ Fits w len ∧ Fits w (1 + (len + w - 1) / w)

/-- Translation codec between Word-RAM word slices and bitstring oracle channels. -/
structure FunctionOracleCodec where
  /-- Encode a RAM request slice of `w`-bit words into a bitstring query payload. -/
  encodeReq : List ℕ → List Bool
  /-- Decode an external bitstring reply into a RAM reply slice (`none` if malformed). -/
  decodeRep : List Bool → Option (List ℕ)

namespace FunctionOracleCodec

/-- Canonical length-prefixed `w`-bit packed codec (`[bitLen] ++ packBits w bs`), returning
`none` from `decodeRep` when `w = 0`. Request decoding `encodeReq` is total and truncating on
malformed or short headers: `[] ↦ []` and `bitLen :: words ↦ (unpackBitsRaw w words).take bitLen`,
yielding `min bitLen (w * words.length)` bits (e.g. `[3, 1]` at `w = 2` yields `[true, false]`,
and `[1]` yields `[]`). -/
def packed (w : ℕ) : FunctionOracleCodec where
  encodeReq
    | [] => []
    | bitLen :: words => (unpackBitsRaw w words).take bitLen
  decodeRep bs := if w = 0 then none else some (bs.length :: packBits w bs)

@[simp]
theorem packed_encodeReq_nil (w : ℕ) : (packed w).encodeReq [] = [] := by
  simp [packed]

@[simp]
theorem packed_encodeReq_cons (w bitLen : ℕ) (words : List ℕ) :
    (packed w).encodeReq (bitLen :: words) = (unpackBitsRaw w words).take bitLen := by
  simp [packed]

@[simp]
theorem packed_decodeRep_zero (bs : List Bool) : (packed 0).decodeRep bs = none := by
  simp [packed]

@[simp]
theorem packed_decodeRep_eq {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packed w).decodeRep bs = some (bs.length :: packBits w bs) := by
  simp [packed, hw.ne']

theorem packed_roundTrip {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packed w).encodeReq (bs.length :: packBits w bs) = bs :=
  unpackBitsRaw_packBits hw bs

/-- Exact characterization of when `FunctionOracleCodec.packed w` produces a word-fitting reply
slice whose total length also fits in `w` bits. -/
theorem packed_fits_iff {w : ℕ} (bs : List Bool) :
    (∃ rep, (packed w).decodeRep bs = some rep ∧ Fits w rep.length ∧ ∀ v ∈ rep, Fits w v) ↔
      PackedRepFits w bs.length := by
  by_cases hw : w = 0
  · subst hw; simp [PackedRepFits]
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    simp only [packed_decodeRep_eq hwpos, Option.some.injEq, exists_eq_left',
      List.length_cons, length_packBits hwpos, List.mem_cons, forall_eq_or_imp,
      PackedRepFits, hwpos, true_and]
    refine ⟨fun ⟨hl, hdr, _⟩ => ⟨hdr, by simpa [Nat.add_comm] using hl⟩,
      fun ⟨hdr, hl⟩ => ⟨by simpa [Nat.add_comm] using hl, hdr, packBits_fits w bs⟩⟩

end FunctionOracleCodec

end Cslib.WordRAM
