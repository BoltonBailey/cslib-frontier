/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Raw encoding, decoders, and polynomial-time lowerings for `BitVec`

A fixed-width bit vector `BitVec n` is encoded as its raw `n` bits in least-significant-bit-first
(LSB-first) order, without framing: index `i < n` stores `x.getLsbD i`. This agrees definitionally
with `Turing.MultiTapeTM.encBitString n` through `Cslib.BitString.equivBitVec`.

This module supplies the `BitVec` side of the executable-to-Turing-machine bridge for
polynomial-time efficiency witnesses on cryptographic reductions and byte-oriented protocols
(#5293, #18171). It provides exact length and round-trip equations (`@[simp, scoped grind =]`),
both a total polynomial-time decoder (`Turing.MultiTapeTM.Decoder.bitVec`, for `dec_structure` and
`dec_enc%`) and a strict optional decoder (`Turing.MultiTapeTM.decBitVec`), and compositional
`ComputableInPolyTime` certificates registered with `@[fun_prop]` and `@[program_certificate]` for
bitwise, structural, slicing, and modular arithmetic operations on `BitVec`.

## Main definitions

* `Turing.MultiTapeTM.encBitVec`: raw LSB-first `n`-bit encoding of `BitVec n`.
* `Turing.MultiTapeTM.decBitVec`: strict optional decoder inverting `encBitVec n` on length-`n`
  words.
* `Turing.MultiTapeTM.Decoder.bitVec`: total polynomial-time decoder for `encBitVec n`.

## Main results

* `Turing.MultiTapeTM.length_encBitVec`: `(encBitVec n x).length = n`.
* `Turing.MultiTapeTM.decBitVec_encBitVec`, `Turing.MultiTapeTM.decBitVec_eq_some_iff`,
  `Turing.MultiTapeTM.decBitVec_eq_none_iff`, `Turing.MultiTapeTM.decBitVec_isSome_iff`: exact
  round-trip and length characterizations of `decBitVec`.
* `Turing.MultiTapeTM.encBitVec_equivBitVec`: compatibility with `encBitString` under
  `Cslib.BitString.equivBitVec`.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_not'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_xor'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_and'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_or'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_append'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_extractLsb''`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_extractLsb'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_setWidth'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_getLsbD'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_toNat'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_ofNat'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_add'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitVec_sub'`: polynomial-time lowerings for `BitVec`
  operations.
-/

public section

namespace Turing.MultiTapeTM

/-! ### Raw LSB-first encoding and round-trip equations -/

/-- Encode a fixed-width bit vector `BitVec n` as its raw `n` bits in least-significant-bit-first
(LSB-first) order, without framing (matching `encBitString n` via `Cslib.BitString.equivBitVec`). -/
@[expose] def encBitVec (n : ℕ) : BitVec n ↪ List Bool :=
  ⟨fun x => List.ofFn fun i : Fin n => x.getLsbD i.val, fun x y h =>
    BitVec.eq_of_getLsbD_eq fun i hi => by
      have hfn := congrFun (List.ofFn_injective h) ⟨i, hi⟩
      exact hfn⟩

/-- Unfold `encBitVec n x` to its explicit LSB-first bit list. -/
theorem encBitVec_apply (n : ℕ) (x : BitVec n) :
    encBitVec n x = List.ofFn fun i : Fin n => x.getLsbD i.val := rfl

/-- `encBitVec n` has exact bit length `n`. -/
@[simp, scoped grind =]
theorem length_encBitVec (n : ℕ) (x : BitVec n) : (encBitVec n x).length = n := by
  simp only [encBitVec_apply, List.length_ofFn]

/-- Defaulted bit lookup into `encBitVec n x` returns `x.getLsbD i` for every index `i : ℕ`. -/
@[scoped grind =]
theorem getD_encBitVec (n : ℕ) (x : BitVec n) (i : ℕ) :
    (encBitVec n x).getD i false = x.getLsbD i := by
  by_cases hi : i < n
  · simp only [encBitVec_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
      Option.getD_some]
  · simp only [encBitVec_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
      Option.getD_none, BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt hi)]

/-- Indexing `encBitVec n x` at `i < n` returns `x.getLsbD i`. -/
@[simp, scoped grind =]
theorem getElem_encBitVec (n : ℕ) (x : BitVec n) (i : ℕ) (hi : i < (encBitVec n x).length) :
    (encBitVec n x)[i] = x.getLsbD i := by
  simp only [encBitVec_apply, List.getElem_ofFn]

/-- `encBitVec n x` agrees definitionally with `encBitString n` via `equivBitVec.symm`. -/
theorem encBitVec_eq_encBitString (n : ℕ) (x : BitVec n) :
    encBitVec n x = encBitString n (Cslib.BitString.equivBitVec.symm x) := rfl

/-- `encBitVec n` on `equivBitVec x` equals `encBitString n x`. -/
@[scoped grind =]
theorem encBitVec_equivBitVec (n : ℕ) (x : Cslib.BitString n) :
    encBitVec n (Cslib.BitString.equivBitVec x) = encBitString n x := by
  rw [encBitVec_eq_encBitString, Equiv.symm_apply_apply]

/-! ### Strict optional decoder and total `Decoder` -/

/-- Strict optional decoder for `encBitVec n`: accepts words of exact length `n` in LSB-first order
and returns `none` on any other length. -/
@[expose] def decBitVec (n : ℕ) (w : List Bool) : Option (BitVec n) :=
  if w.length = n then some (Cslib.BitString.equivBitVec (Cslib.BitString.ofList n w)) else none

/-- Decoding an encoded `BitVec n` recovers it exactly. -/
@[simp, scoped grind =]
theorem decBitVec_encBitVec (n : ℕ) (x : BitVec n) :
    decBitVec n (encBitVec n x) = some x := by
  simp only [decBitVec, length_encBitVec, ↓reduceIte]
  simp only [encBitVec_eq_encBitString, encBitString_apply, Cslib.BitString.ofList_ofFn,
    Equiv.apply_symm_apply]

/-- `decBitVec n w = some x` holds if and only if `w = encBitVec n x`. -/
@[simp, scoped grind =]
theorem decBitVec_eq_some_iff (n : ℕ) (w : List Bool) (x : BitVec n) :
    decBitVec n w = some x ↔ w = encBitVec n x := by
  constructor
  · intro h
    simp only [decBitVec] at h
    split_ifs at h with hlen
    cases Option.some.inj h
    rw [encBitVec_equivBitVec, encBitString_apply, Cslib.BitString.ofFn_ofList hlen]
  · rintro rfl
    exact decBitVec_encBitVec n x

/-- `decBitVec n w` fails if and only if `w.length ≠ n`. -/
@[simp, scoped grind =]
theorem decBitVec_eq_none_iff (n : ℕ) (w : List Bool) :
    decBitVec n w = none ↔ w.length ≠ n := by
  simp only [decBitVec, ite_eq_right_iff, reduceCtorEq, imp_false]

/-- `decBitVec n w` succeeds if and only if `w.length = n`. -/
@[simp, scoped grind =]
theorem decBitVec_isSome_iff (n : ℕ) (w : List Bool) :
    (decBitVec n w).isSome ↔ w.length = n := by
  simp only [Option.isSome_iff_ne_none, ne_eq, decBitVec_eq_none_iff, not_not]

/-- Total polynomial-time decoder for `encBitVec n`, reading the first `n` LSB-first bits and
padding short words with `false`. Compatible with `dec_structure` and `dec_enc%`. -/
@[expose] def Decoder.bitVec (n : ℕ) : Decoder (encBitVec n) :=
  (Decoder.bitString n).map Cslib.BitString.equivBitVec Cslib.BitString.equivBitVec.symm
    Cslib.BitString.equivBitVec.apply_symm_apply fun _ => encBitVec_equivBitVec n _

/-- Decoding an encoded `BitVec n` with `Decoder.bitVec n` recovers it. -/
@[simp, scoped grind =]
theorem Decoder.bitVec_decode_enc (n : ℕ) (x : BitVec n) :
    (Decoder.bitVec n).decode (encBitVec n x) = x :=
  (Decoder.bitVec n).decode_enc x

/-! ### Bit-level equations for `BitVec` operations -/

/-- `0#n` encodes as `n` `false` bits. -/
@[scoped grind =]
theorem encBitVec_zero (n : ℕ) : encBitVec n 0#n = List.replicate n false := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [getElem_encBitVec, BitVec.getLsbD_zero, List.getElem_replicate]

/-- `BitVec.allOnes n` encodes as `n` `true` bits. -/
@[scoped grind =]
theorem encBitVec_allOnes (n : ℕ) : encBitVec n (BitVec.allOnes n) = List.replicate n true := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [length_encBitVec] at hi
  simp only [getElem_encBitVec, BitVec.getLsbD_allOnes, hi, decide_true, List.getElem_replicate]

/-- Bitwise complement `~~~x` negates every bit of `encBitVec n x`. -/
@[scoped grind =]
theorem encBitVec_not (n : ℕ) (x : BitVec n) :
    encBitVec n (~~~x) = (encBitVec n x).map (!·) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [length_encBitVec] at hi
  simp only [getElem_encBitVec, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
    List.getElem_map]

/-- Bitwise XOR `x ^^^ y` zips `encBitVec n x` and `encBitVec n y` with `Bool.xor`. -/
@[scoped grind =]
theorem encBitVec_xor (n : ℕ) (x y : BitVec n) :
    encBitVec n (x ^^^ y) = (encBitVec n x).zipWith Bool.xor (encBitVec n y) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [getElem_encBitVec, BitVec.getLsbD_xor, List.getElem_zipWith]

/-- Bitwise AND `x &&& y` zips `encBitVec n x` and `encBitVec n y` with `Bool.and`. -/
@[scoped grind =]
theorem encBitVec_and (n : ℕ) (x y : BitVec n) :
    encBitVec n (x &&& y) = (encBitVec n x).zipWith Bool.and (encBitVec n y) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [getElem_encBitVec, BitVec.getLsbD_and, List.getElem_zipWith]

/-- Bitwise OR `x ||| y` zips `encBitVec n x` and `encBitVec n y` with `Bool.or`. -/
@[scoped grind =]
theorem encBitVec_or (n : ℕ) (x y : BitVec n) :
    encBitVec n (x ||| y) = (encBitVec n x).zipWith Bool.or (encBitVec n y) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [getElem_encBitVec, BitVec.getLsbD_or, List.getElem_zipWith]

/-- MSB-first `BitVec` concatenation `x ++ y` places `y` in the low `m` bits and `x` in the high
`n` bits, so in LSB-first order `encBitVec (n + m) (x ++ y) = encBitVec m y ++ encBitVec n x`. -/
@[scoped grind =]
theorem encBitVec_append {n m : ℕ} (x : BitVec n) (y : BitVec m) :
    encBitVec (n + m) (x ++ y) = encBitVec m y ++ encBitVec n x := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp only [getElem_encBitVec, BitVec.getLsbD_append, List.getElem_append, length_encBitVec]
  by_cases hm : i < m
  · simp only [hm, ↓reduceIte, ↓reduceDIte]
  · simp only [hm, ↓reduceIte, ↓reduceDIte]

/-- Bit-field extraction `x.extractLsb' start len` drops `start` low bits, pads with `false` past
the width `n`, and takes `len` bits. -/
@[scoped grind =]
theorem encBitVec_extractLsb' {n : ℕ} (x : BitVec n) (start len : ℕ) :
    encBitVec len (x.extractLsb' start len) =
      ((encBitVec n x).drop start ++ List.replicate len false).take len := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [length_encBitVec] at hi
  simp only [getElem_encBitVec, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    List.getElem_take, List.getElem_append, List.length_drop, length_encBitVec, List.getElem_drop,
    List.getElem_replicate]
  split_ifs with h
  · rfl
  · exact BitVec.getLsbD_of_ge x (start + i) (by omega)

/-- Width conversion `x.setWidth m` (covering both `BitVec.truncate` and `BitVec.zeroExtend`)
pads with `false` or truncates `encBitVec n x` to `m` bits. -/
@[scoped grind =]
theorem encBitVec_setWidth {n : ℕ} (m : ℕ) (x : BitVec n) :
    encBitVec m (x.setWidth m) = (encBitVec n x ++ List.replicate m false).take m := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [length_encBitVec] at hi
  simp only [getElem_encBitVec, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    List.getElem_take, List.getElem_append, length_encBitVec, List.getElem_replicate]
  split_ifs with h
  · rfl
  · exact BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt h)

/-- Casting the width along an equality preserves the encoded bit list. -/
@[simp, scoped grind =]
theorem encBitVec_cast {n m : ℕ} (h : n = m) (x : BitVec n) :
    encBitVec m (x.cast h) = encBitVec n x := by
  subst h
  rfl

/-- `BitVec.ofNat n k` encodes as `Cslib.BitString.lowBits n k`. -/
@[scoped grind =]
theorem encBitVec_ofNat (n k : ℕ) :
    encBitVec n (BitVec.ofNat n k) = Cslib.BitString.lowBits n k := by
  rw [Cslib.BitString.lowBits_eq_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [length_encBitVec] at hi
  simp only [getElem_encBitVec, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    List.getElem_ofFn]

/-- Reading `encBitVec n x` as a little-endian binary natural via `ofBits` recovers `x.toNat`. -/
@[simp, scoped grind =]
theorem ofBits_encBitVec (n : ℕ) (x : BitVec n) : ofBits (encBitVec n x) = x.toNat := by
  have hbits : encBitVec n x = Cslib.BitString.lowBits n x.toNat := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using encBitVec_ofNat n x.toNat
  rw [hbits, ← Cslib.BitString.binaryWord_reverse_eq_lowBits x.isLt, ofBits_reverse,
    Cslib.BitString.binaryValue_binaryWord]

/-! ### Polynomial-time certificates -/

namespace ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Strict optional decoding `decBitVec n` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem decBitVec (n : ℕ) :
    ComputableInPolyTime (Turing.MultiTapeTM.decBitVec n) encBits
      (encSilentOption (encBitVec n)) := by
  have htotal : ComputableInPolyTime
      (fun w : List Bool => Cslib.BitString.equivBitVec (Cslib.BitString.ofList n w))
      encBits (encBitVec n) :=
    (Decoder.bitVec n).computableInPolyTime
  have hcond : ComputableInPolyTime (fun w : List Bool => decide (w.length = n))
      encBits encBool :=
    decide_eq' length_bits (const n)
  exact (ite_decide hcond ((optionSome (encBitVec n)).comp htotal) (const none)).of_enc_eq fun w =>
    by simp only [Turing.MultiTapeTM.decBitVec, Function.comp_apply]

/-- Converting `BitVec n` to `Cslib.BitString n` via `equivBitVec.symm` is polynomial-time. -/
@[fun_prop]
theorem bitVecToBitString (n : ℕ) :
    ComputableInPolyTime (Cslib.BitString.equivBitVec (w := n)).symm
      (encBitVec n) (encBitString n) :=
  of_eq fun _ => rfl

/-- Converting `Cslib.BitString n` to `BitVec n` via `equivBitVec` is polynomial-time. -/
@[fun_prop]
theorem bitStringToBitVec (n : ℕ) :
    ComputableInPolyTime (Cslib.BitString.equivBitVec (w := n))
      (encBitString n) (encBitVec n) :=
  of_eq fun x => encBitVec_equivBitVec n x

/-- Bitwise complement `~~~(x a)` on `BitVec n` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_not' {n : ℕ} {x : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n)) :
    ComputableInPolyTime (fun a => ~~~x a) input (encBitVec n) :=
  (bitsMapWithInput (f := fun _ b => !b) (encoding_comp hx)
    (bool_not.comp (snd input encBool))).of_enc_eq fun a => encBitVec_not n (x a)

/-- Bitwise XOR `x a ^^^ y a` on `BitVec n` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_xor' {n : ℕ} {x y : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n))
    (hy : ComputableInPolyTime y input (encBitVec n)) :
    ComputableInPolyTime (fun a => x a ^^^ y a) input (encBitVec n) :=
  (bitsZipWithInput Bool.xor (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encBitVec_xor n (x a) (y a)

/-- Bitwise AND `x a &&& y a` on `BitVec n` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_and' {n : ℕ} {x y : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n))
    (hy : ComputableInPolyTime y input (encBitVec n)) :
    ComputableInPolyTime (fun a => x a &&& y a) input (encBitVec n) :=
  (bitsZipWithInput Bool.and (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encBitVec_and n (x a) (y a)

/-- Bitwise OR `x a ||| y a` on `BitVec n` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_or' {n : ℕ} {x y : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n))
    (hy : ComputableInPolyTime y input (encBitVec n)) :
    ComputableInPolyTime (fun a => x a ||| y a) input (encBitVec n) :=
  (bitsZipWithInput Bool.or (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encBitVec_or n (x a) (y a)

/-- `BitVec` concatenation `x a ++ y a` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_append' {n m : ℕ} {x : α → BitVec n} {y : α → BitVec m}
    (hx : ComputableInPolyTime x input (encBitVec n))
    (hy : ComputableInPolyTime y input (encBitVec m)) :
    ComputableInPolyTime (fun a => x a ++ y a) input (encBitVec (n + m)) :=
  (bitsAppend (encoding_comp hy) (encoding_comp hx)).of_enc_eq fun a =>
    encBitVec_append (x a) (y a)

/-- Bit-field extraction `(x a).extractLsb' (start a) len` at a unary offset is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_extractLsb'' {n len : ℕ} {x : α → BitVec n} {start : α → ℕ}
    (hx : ComputableInPolyTime x input (encBitVec n))
    (hstart : ComputableInPolyTime start input encUnary) :
    ComputableInPolyTime (fun a => (x a).extractLsb' (start a) len) input (encBitVec len) :=
  (bitsTakeWithInput
    (bitsAppend (bitsDropWithInput (encoding_comp hx) hstart) (const (List.replicate len false)))
    (const len)).of_enc_eq fun a => encBitVec_extractLsb' (x a) (start a) len

/-- Fixed-range bit-field extraction `(x a).extractLsb hi lo` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_extractLsb' {n : ℕ} (hi lo : ℕ) {x : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n)) :
    ComputableInPolyTime (fun a => (x a).extractLsb hi lo) input (encBitVec (hi - lo + 1)) :=
  bitVec_extractLsb'' hx (const lo)

/-- Width conversion `(x a).setWidth m` (covering `BitVec.truncate` and `BitVec.zeroExtend`) is
polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_setWidth' {n : ℕ} (m : ℕ) {x : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n)) :
    ComputableInPolyTime (fun a => (x a).setWidth m) input (encBitVec m) :=
  (bitsTakeWithInput (bitsAppend (encoding_comp hx) (const (List.replicate m false)))
    (const m)).of_enc_eq fun a => encBitVec_setWidth m (x a)

/-- Width cast `(x a).cast h` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_cast' {n m : ℕ} (h : n = m) {x : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n)) :
    ComputableInPolyTime (fun a => (x a).cast h) input (encBitVec m) :=
  hx.of_enc_eq fun a => encBitVec_cast h (x a)

/-- Bit lookup `(x a).getLsbD (i a)` at a computed unary index is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_getLsbD' {n : ℕ} {x : α → BitVec n} {i : α → ℕ}
    (hx : ComputableInPolyTime x input (encBitVec n))
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => (x a).getLsbD (i a)) input encBool :=
  (bitsGetDWithInput (encoding_comp hx) hi false).of_enc_eq fun a => by
    simp only [getD_encBitVec]

/-- Converting `(x a).toNat` to a binary natural (`encNat`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_toNat' {n : ℕ} {x : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n)) :
    ComputableInPolyTime (fun a => (x a).toNat) input encNat :=
  (bitsToNat.comp (encoding_comp hx)).of_enc_eq fun a => by
    simp only [Function.comp_apply, ofBits_encBitVec]

/-- Constructing `BitVec.ofNat n (k a)` from a binary natural (`encNat`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_ofNat' (n : ℕ) {k : α → ℕ} (hk : ComputableInPolyTime k input encNat) :
    ComputableInPolyTime (fun a => BitVec.ofNat n (k a)) input (encBitVec n) :=
  (bitsLow (const n) hk).of_enc_eq fun a => encBitVec_ofNat n (k a)

/-- Modular addition `x a + y a` on `BitVec n` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_add' {n : ℕ} {x y : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n))
    (hy : ComputableInPolyTime y input (encBitVec n)) :
    ComputableInPolyTime (fun a => x a + y a) input (encBitVec n) :=
  (bitVec_ofNat' n (binary_add' (bitVec_toNat' hx) (bitVec_toNat' hy))).of_enc_eq fun _ => rfl

/-- Modular subtraction `x a - y a` on `BitVec n` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_sub' {n : ℕ} {x y : α → BitVec n}
    (hx : ComputableInPolyTime x input (encBitVec n))
    (hy : ComputableInPolyTime y input (encBitVec n)) :
    ComputableInPolyTime (fun a => x a - y a) input (encBitVec n) :=
  (bitVec_ofNat' n (binary_add' (binary_sub' (const (2 ^ n)) (bitVec_toNat' hy))
    (bitVec_toNat' hx))).of_enc_eq fun _ => rfl

end ComputableInPolyTime

end Turing.MultiTapeTM
