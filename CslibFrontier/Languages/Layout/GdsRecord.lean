/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# GDSII stream records

A reader for the record layer of the GDSII stream format (Calma, release 6.0), the file format
of integrated-circuit layouts, from bytes, with no file access: the caller supplies the bytes as
a list (`ByteArray.toList` for a byte array). A stream is a sequence of *records*; each record
is

* a 2-byte big-endian length `n` (counting the whole record, header included, so `n ≥ 4`),
* a 1-byte record type (`BOUNDARY`, `XY`, `SREF`, ...) and a 1-byte data type,
* `n - 4` bytes of data.

`Cslib.Layout.Gds.read` splits a stream into records and rejects it unless the records cover
every byte exactly. It does not interpret record types; the data of the integer records is read
by `Cslib.Layout.Gds.int16s` and `Cslib.Layout.Gds.int32s` (big-endian two's complement), and
the coordinates of an `XY` record by `Cslib.Layout.Gds.points`.

The reader is exact in both directions: what it reads re-encodes to the input bytes
(`Cslib.Layout.Gds.encode_of_read`), and it reads back every list of records whose lengths fit
in the 2-byte field (`Cslib.Layout.Gds.read_encode`). So a reader accepting a file does not
drop, reorder or invent bytes, and every field later read from the records is a field of the
file. The same holds for the integer fields (`Cslib.Layout.Gds.encodeInt32s_of_int32s`,
`Cslib.Layout.Gds.int32s_encodeInt32s`).

## Main definitions

* `Cslib.Layout.Gds.Record`: a record (type, data type, data bytes).
* `Cslib.Layout.Gds.read`: the record reader.
* `Cslib.Layout.Gds.encode`: the record writer.
* `Cslib.Layout.Gds.int16s`, `Cslib.Layout.Gds.int32s`, `Cslib.Layout.Gds.points`: integer
  fields and coordinate lists.

## Main results

* `Cslib.Layout.Gds.encode_of_read`: decoder soundness, `read bs = some rs → encode rs = bs`.
* `Cslib.Layout.Gds.read_encode`: round trip, `read (encode rs) = some rs` for records that fit.
* `Cslib.Layout.Gds.read_eq_some_iff`: the reader accepts exactly the encodings of records that
  fit.
* `Cslib.Layout.Gds.encodeInt32s_of_int32s`, `Cslib.Layout.Gds.int32s_encodeInt32s`: the same
  for 4-byte integers.

## Implementation notes

The reader recurses structurally on a fuel argument (the byte count, more than enough since
every record takes at least 4 bytes) rather than by well-founded recursion, so that the kernel
evaluates it (`decide +kernel`) on concrete streams.
-/

@[expose] public section

namespace Cslib.Layout.Gds

/-! ### Records -/

/-- A record of a GDSII stream: its record type, its data type and its data bytes (the record's
length field is `data.length + 4`). -/
structure Record where
  /-- The record type (`0x08` `BOUNDARY`, `0x10` `XY`, ...). -/
  rtype : UInt8
  /-- The data type (`0x00` none, `0x02` 2-byte integers, `0x03` 4-byte integers, ...). -/
  dtype : UInt8
  /-- The data bytes. -/
  data : List UInt8
  deriving DecidableEq, Repr

/-- A record fits the format when its length, header included, fits in the 2-byte length
field. -/
def Record.Fits (r : Record) : Prop := r.data.length + 4 < 65536

instance (r : Record) : Decidable r.Fits := inferInstanceAs (Decidable (_ < _))

/-- The bytes of a record: the length (big-endian), the record type, the data type, the data. -/
def Record.encode (r : Record) : List UInt8 :=
  UInt8.ofNat ((r.data.length + 4) / 256) :: UInt8.ofNat (r.data.length + 4) ::
    r.rtype :: r.dtype :: r.data

/-- The bytes of a list of records, one after the other. -/
def encode (rs : List Record) : List UInt8 := rs.flatMap Record.encode

/-- The reader with fuel: at most `fuel` records. -/
def readFuel : Nat → List UInt8 → Option (List Record)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, hi :: lo :: t :: d :: rest =>
    let n := hi.toNat * 256 + lo.toNat
    if 4 ≤ n ∧ n - 4 ≤ rest.length then
      (readFuel fuel (rest.drop (n - 4))).map (⟨t, d, rest.take (n - 4)⟩ :: ·)
    else none
  | _ + 1, _ :: _ => none

/-- The records of a stream, if the bytes split into records exactly. -/
def read (bs : List UInt8) : Option (List Record) := readFuel bs.length bs

/-! ### Decoder soundness and round trip -/

private theorem toNat_split (n : Nat) (h : n < 65536) :
    (UInt8.ofNat (n / 256)).toNat * 256 + (UInt8.ofNat n).toNat = n := by
  simp only [UInt8.toNat_ofNat']
  omega

private theorem encode_of_readFuel : ∀ (fuel : Nat) (bs : List UInt8) (rs : List Record),
    readFuel fuel bs = some rs → encode rs = bs
  | _, [], rs, h => by
    simp only [readFuel, Option.some.injEq] at h
    subst h; rfl
  | 0, _ :: _, _, h => by simp [readFuel] at h
  | fuel + 1, hi :: lo :: t :: d :: rest, rs, h => by
    simp only [readFuel] at h
    split_ifs at h with hn
    obtain ⟨rs', h', rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := encode_of_readFuel fuel _ rs' h'
    have hlen : (rest.take (hi.toNat * 256 + lo.toNat - 4)).length + 4 =
        hi.toNat * 256 + lo.toNat := by
      rw [List.length_take]; omega
    have hhi : UInt8.ofNat ((hi.toNat * 256 + lo.toNat) / 256) = hi := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      have := lo.toNat_lt; have := hi.toNat_lt; omega
    have hlo : UInt8.ofNat (hi.toNat * 256 + lo.toNat) = lo := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      have := lo.toNat_lt; omega
    simp only [encode, List.flatMap_cons, Record.encode, hlen, hhi, hlo, List.cons_append]
    rw [show List.flatMap Record.encode rs' = encode rs' from rfl, ih, List.take_append_drop]
  | _ + 1, [_], _, h => by simp [readFuel] at h
  | _ + 1, [_, _], _, h => by simp [readFuel] at h
  | _ + 1, [_, _, _], _, h => by simp [readFuel] at h

/-- **Decoder soundness**: the records the reader returns are exactly the bytes it read. -/
theorem encode_of_read {bs : List UInt8} {rs : List Record} (h : read bs = some rs) :
    encode rs = bs :=
  encode_of_readFuel _ _ _ h

private theorem readFuel_encode : ∀ (rs : List Record) (fuel : Nat), (∀ r ∈ rs, r.Fits) →
    rs.length ≤ fuel → readFuel fuel (encode rs) = some rs
  | [], fuel, _, _ => by cases fuel <;> rfl
  | r :: rs, fuel + 1, hf, hl => by
    have hr : r.Fits := hf r (by simp)
    have ih := readFuel_encode rs fuel (fun r' h' => hf r' (by simp [h']))
      (by simp at hl; omega)
    unfold Record.Fits at hr
    simp only [encode, List.flatMap_cons, Record.encode, List.cons_append, readFuel,
      toNat_split _ hr]
    rw [ite_eq_left (by simp)]
    simp only [Nat.add_sub_cancel, List.take_left' rfl, List.drop_left' rfl]
    rw [show List.flatMap Record.encode rs = encode rs from rfl, ih]
    rfl
  | _ :: _, 0, _, hl => by simp at hl

private theorem length_le_encode (rs : List Record) : 4 * rs.length ≤ (encode rs).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [encode, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    simp only [Record.encode, List.length_cons]
    omega

/-- **Round trip**: the reader reads back every list of records that fit the format. -/
theorem read_encode {rs : List Record} (h : ∀ r ∈ rs, r.Fits) : read (encode rs) = some rs :=
  readFuel_encode rs _ h (by have := length_le_encode rs; omega)

private theorem fits_of_readFuel : ∀ (fuel : Nat) (bs : List UInt8) (rs : List Record),
    readFuel fuel bs = some rs → ∀ r ∈ rs, r.Fits
  | _, [], rs, h => by
    simp only [readFuel, Option.some.injEq] at h
    subst h; simp
  | 0, _ :: _, _, h => by simp [readFuel] at h
  | fuel + 1, hi :: lo :: t :: d :: rest, rs, h => by
    simp only [readFuel] at h
    split_ifs at h with hn
    obtain ⟨rs', h', rfl⟩ := Option.map_eq_some_iff.mp h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [Record.Fits, List.length_take]
      have := lo.toNat_lt; have := hi.toNat_lt; omega
    · exact fits_of_readFuel fuel _ rs' h' r hr
  | _ + 1, [_], _, h => by simp [readFuel] at h
  | _ + 1, [_, _], _, h => by simp [readFuel] at h
  | _ + 1, [_, _, _], _, h => by simp [readFuel] at h

/-- The reader accepts exactly the encodings of records that fit. -/
theorem read_eq_some_iff {bs : List UInt8} {rs : List Record} :
    read bs = some rs ↔ (∀ r ∈ rs, r.Fits) ∧ encode rs = bs :=
  ⟨fun h => ⟨fits_of_readFuel _ _ _ h, encode_of_read h⟩, fun ⟨hf, he⟩ => he ▸ read_encode hf⟩

/-! ### Integer fields

The integer data types of the format are big-endian two's complement: `0x02` (2-byte integers:
layer, data type, path type, ...) and `0x03` (4-byte integers: coordinates, widths, path
extensions). -/

/-- The 2-byte integer with bytes `a b` (most significant first). -/
def int16Of (a b : UInt8) : Int :=
  let n := a.toNat * 256 + b.toNat
  if n < 2 ^ 15 then n else (n : Int) - 2 ^ 16

/-- The 4-byte integer with bytes `a b c d` (most significant first). -/
def int32Of (a b c d : UInt8) : Int :=
  let n := ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat
  if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32

/-- The 2-byte integers of a data field, if its length is even. -/
def int16s : List UInt8 → Option (List Int)
  | [] => some []
  | a :: b :: rest => (int16s rest).map (int16Of a b :: ·)
  | [_] => none

/-- The 4-byte integers of a data field, if its length is a multiple of 4. -/
def int32s : List UInt8 → Option (List Int)
  | [] => some []
  | a :: b :: c :: d :: rest => (int32s rest).map (int32Of a b c d :: ·)
  | [_] => none
  | [_, _] => none
  | [_, _, _] => none

/-- The two bytes of a 2-byte integer. -/
def encodeInt16 (z : Int) : List UInt8 :=
  let n := (z % 2 ^ 16).toNat
  [UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- The four bytes of a 4-byte integer. -/
def encodeInt32 (z : Int) : List UInt8 :=
  let n := (z % 2 ^ 32).toNat
  [UInt8.ofNat (n / 2 ^ 24), UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 8), UInt8.ofNat n]

/-- The bytes of a list of 2-byte integers. -/
def encodeInt16s (zs : List Int) : List UInt8 := zs.flatMap encodeInt16

/-- The bytes of a list of 4-byte integers. -/
def encodeInt32s (zs : List Int) : List UInt8 := zs.flatMap encodeInt32

private theorem encodeInt16_int16Of (a b : UInt8) : encodeInt16 (int16Of a b) = [a, b] := by
  have := a.toNat_lt; have := b.toNat_lt
  have hn : (int16Of a b % 2 ^ 16).toNat = a.toNat * 256 + b.toNat := by
    simp only [int16Of]; split <;> omega
  simp only [encodeInt16, hn, List.cons.injEq, and_true]
  constructor <;> apply UInt8.toNat_inj.mp <;> rw [UInt8.toNat_ofNat'] <;> omega

private theorem encodeInt32_int32Of (a b c d : UInt8) :
    encodeInt32 (int32Of a b c d) = [a, b, c, d] := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  have hn : (int32Of a b c d % 2 ^ 32).toNat =
      ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat := by
    simp only [int32Of]; split <;> omega
  simp only [encodeInt32, hn, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> rw [UInt8.toNat_ofNat'] <;> omega

private theorem int16Of_encodeInt16 {z : Int} (h1 : -2 ^ 15 ≤ z) (h2 : z < 2 ^ 15) :
    int16Of (UInt8.ofNat ((z % 2 ^ 16).toNat / 256)) (UInt8.ofNat (z % 2 ^ 16).toNat) = z := by
  simp only [int16Of, UInt8.toNat_ofNat']
  split <;> omega

private theorem int32Of_encodeInt32 {z : Int} (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) :
    int32Of (UInt8.ofNat ((z % 2 ^ 32).toNat / 2 ^ 24)) (UInt8.ofNat ((z % 2 ^ 32).toNat / 2 ^ 16))
      (UInt8.ofNat ((z % 2 ^ 32).toNat / 2 ^ 8)) (UInt8.ofNat (z % 2 ^ 32).toNat) = z := by
  simp only [int32Of, UInt8.toNat_ofNat']
  split <;> omega

/-- Decoder soundness for 2-byte integers. -/
theorem encodeInt16s_of_int16s : ∀ {bs : List UInt8} {zs : List Int},
    int16s bs = some zs → encodeInt16s zs = bs
  | [], zs, h => by simp only [int16s, Option.some.injEq] at h; subst h; rfl
  | a :: b :: rest, zs, h => by
    simp only [int16s] at h
    obtain ⟨zs', h', rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [encodeInt16s, List.flatMap_cons, encodeInt16_int16Of, List.cons_append,
      List.nil_append]
    rw [show List.flatMap encodeInt16 zs' = encodeInt16s zs' from rfl,
      encodeInt16s_of_int16s h']
  | [_], _, h => by simp [int16s] at h

/-- Decoder soundness for 4-byte integers. -/
theorem encodeInt32s_of_int32s : ∀ {bs : List UInt8} {zs : List Int},
    int32s bs = some zs → encodeInt32s zs = bs
  | [], zs, h => by simp only [int32s, Option.some.injEq] at h; subst h; rfl
  | a :: b :: c :: d :: rest, zs, h => by
    simp only [int32s] at h
    obtain ⟨zs', h', rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [encodeInt32s, List.flatMap_cons, encodeInt32_int32Of, List.cons_append,
      List.nil_append]
    rw [show List.flatMap encodeInt32 zs' = encodeInt32s zs' from rfl,
      encodeInt32s_of_int32s h']
  | [_], _, h => by simp [int32s] at h
  | [_, _], _, h => by simp [int32s] at h
  | [_, _, _], _, h => by simp [int32s] at h

/-- Round trip for 2-byte integers in range. -/
theorem int16s_encodeInt16s : ∀ {zs : List Int}, (∀ z ∈ zs, -2 ^ 15 ≤ z ∧ z < 2 ^ 15) →
    int16s (encodeInt16s zs) = some zs
  | [], _ => rfl
  | z :: zs, h => by
    have hz := h z (by simp)
    have ih := int16s_encodeInt16s (zs := zs) (fun w hw => h w (by simp [hw]))
    simp only [encodeInt16s, List.flatMap_cons, encodeInt16, List.cons_append, List.nil_append,
      int16s]
    rw [show List.flatMap encodeInt16 zs = encodeInt16s zs from rfl, ih,
      int16Of_encodeInt16 hz.1 hz.2]
    rfl

/-- Round trip for 4-byte integers in range. -/
theorem int32s_encodeInt32s : ∀ {zs : List Int}, (∀ z ∈ zs, -2 ^ 31 ≤ z ∧ z < 2 ^ 31) →
    int32s (encodeInt32s zs) = some zs
  | [], _ => rfl
  | z :: zs, h => by
    have hz := h z (by simp)
    have ih := int32s_encodeInt32s (zs := zs) (fun w hw => h w (by simp [hw]))
    simp only [encodeInt32s, List.flatMap_cons, encodeInt32, List.cons_append, List.nil_append,
      int32s]
    rw [show List.flatMap encodeInt32 zs = encodeInt32s zs from rfl, ih,
      int32Of_encodeInt32 hz.1 hz.2]
    rfl

/-- Consecutive pairs of a list of even length. -/
def pairsOf : List Int → Option (List (Int × Int))
  | [] => some []
  | x :: y :: rest => (pairsOf rest).map ((x, y) :: ·)
  | [_] => none

/-- The points of an `XY` record's data: pairs `x, y` of 4-byte integers. -/
def points (bs : List UInt8) : Option (List (Int × Int)) := (int32s bs).bind pairsOf

/-- The coordinates of a list of points, `x` then `y` for each. -/
def unpair (ps : List (Int × Int)) : List Int := ps.flatMap fun p => [p.1, p.2]

/-- Soundness of `pairsOf`: the pairs are the list, two by two. -/
theorem unpair_of_pairsOf : ∀ {zs : List Int} {ps : List (Int × Int)},
    pairsOf zs = some ps → unpair ps = zs
  | [], ps, h => by simp only [pairsOf, Option.some.injEq] at h; subst h; rfl
  | x :: y :: rest, ps, h => by
    simp only [pairsOf] at h
    obtain ⟨ps', h', rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [unpair, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [show List.flatMap (fun p : Int × Int => [p.1, p.2]) ps' = unpair ps' from rfl,
      unpair_of_pairsOf h']
  | [_], _, h => by simp [pairsOf] at h

/-- Round trip of `pairsOf`. -/
theorem pairsOf_unpair : ∀ ps : List (Int × Int), pairsOf (unpair ps) = some ps
  | [] => rfl
  | (x, y) :: ps => by
    simp only [unpair, List.flatMap_cons, List.cons_append, List.nil_append, pairsOf]
    rw [show List.flatMap (fun p : Int × Int => [p.1, p.2]) ps = unpair ps from rfl,
      pairsOf_unpair ps]
    rfl

/-- **Soundness of `points`**: the points re-encode to exactly the bytes of the field. -/
theorem encodeInt32s_unpair_of_points {bs : List UInt8} {ps : List (Int × Int)}
    (h : points bs = some ps) : encodeInt32s (unpair ps) = bs := by
  obtain ⟨zs, hz, hp⟩ := Option.bind_eq_some_iff.mp h
  rw [unpair_of_pairsOf hp, encodeInt32s_of_int32s hz]

/-- Round trip of `points` for coordinates in the 4-byte range. -/
theorem points_encodeInt32s_unpair {ps : List (Int × Int)}
    (h : ∀ z ∈ unpair ps, -2 ^ 31 ≤ z ∧ z < 2 ^ 31) :
    points (encodeInt32s (unpair ps)) = some ps := by
  simp only [points, int32s_encodeInt32s h, Option.bind_some, pairsOf_unpair]

/-! ### Examples -/

/-- `HEADER` (version 600) and `ENDLIB`. -/
private example :
    read [0, 6, 0, 2, 2, 0x58, 0, 4, 4, 0] =
      some [⟨0, 2, [2, 0x58]⟩, ⟨4, 0, []⟩] := by decide +kernel

private example : int16s [2, 0x58, 0xff, 0xfe] = some [600, -2] := by decide +kernel

/-- An `XY` record of two points; the length field `20` covers the 4-byte header. -/
private example :
    (read [0, 20, 0x10, 3, 0, 0, 0, 1, 0xff, 0xff, 0xff, 0xff, 0, 0, 1, 0, 0, 0, 0, 0]).bind
        (fun rs => rs.head?.bind fun r => points r.data) =
      some [(1, -1), (256, 0)] := by decide +kernel

/-- A length field shorter than the header is rejected, and so is a record cut short. -/
private example : read [0, 2, 0, 0] = none ∧ read [0, 8, 0x10, 3, 0, 0] = none := by
  decide +kernel

end Cslib.Layout.Gds
