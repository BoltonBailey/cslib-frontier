/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Init

/-!
# BLAKE2b (RFC 7693) and Argon2 Variable-Length Hash `H'` (RFC 9106 Section 3.3)

This module provides an executable specification of the 64-bit BLAKE2b cryptographic hash and MAC
function from [SaarinenAumasson2015] (RFC 7693, Sections 2–3) together with the variable-length
hash function `H'` built on BLAKE2b in [BiryukovDinuKhovratovich2021] (RFC 9106, Section 3.3).

All 64-bit mixing arithmetic uses exact modulo-`2^64` `Nat` arithmetic in an unrolled compression
engine so that RFC 7693 and RFC 9106 test vectors evaluate cleanly inside Lean's kernel under
`decide +kernel`. Byte strings follow `Cslib.Crypto.Byte` (`Fin (2 ^ 8)`), with explicit unrolled
`List Byte` little-endian codecs (`le32Bytes`, `le64Bytes`, `takeLE64Nat`) matching RFC 7693
Section 2.4 and RFC 9106 Section 2 rather than
`CslibFrontier.Crypto.Primitives.ByteString.LittleEndian` so that kernel reduction and `List.append`
composition avoid intermediate array/vector conversions.

## Main definitions

* `Cslib.Crypto.Protocols.Argon2.le32Bytes`, `le64Bytes`, `takeLE64Nat`, `takeBlock16Nat`:
  explicit little-endian 32-bit, 64-bit, and 128-byte block codecs.
* `Cslib.Crypto.Protocols.Argon2.NatQuad`, `NatState8`, `NatBlock16`, `NatWork16`:
  unrolled 64-bit word tuples for BLAKE2b state and message blocks.
* `Cslib.Crypto.Protocols.Argon2.blake2bG`, `blake2bRound`, `blake2bCompress`, `blake2b`:
  RFC 7693 Section 3.1–3.3 mixing function, 12-round compression function, and full keyed/unkeyed
  BLAKE2b hash.
* `Cslib.Crypto.Protocols.Argon2.hPrime`: RFC 9106 Section 3.3 variable-length hash `H'`.

## Main results

* `Cslib.Crypto.Protocols.Argon2.blake2b_length`: `blake2b` outputs `outLen` bytes when
  `outLen ≤ 64`.
* `Cslib.Crypto.Protocols.Argon2.hPrime_length`: `hPrime outLen input` always outputs exactly
  `outLen` bytes.

## References

* [M-J. Saarinen and J-P. Aumasson, *The BLAKE2 Cryptographic Hash and Message Authentication Code
  (MAC)*, RFC 7693, November 2015][SaarinenAumasson2015], Sections 2.1–2.7 and 3.1–3.3.
* [A. Biryukov, D. Dinu, D. Khovratovich, and S. Josefsson, *Argon2 Memory-Hard Function for
  Password Hashing and Proof-of-Work Applications*, RFC 9106, September 2021]
  [BiryukovDinuKhovratovich2021], Section 3.3.
-/

public section

namespace Cslib.Crypto.Protocols.Argon2

open Cslib.Crypto

/-- Construct a `Byte` from the low 8 bits of a natural number. -/
@[expose] def byteOfNat (n : ℕ) : Byte :=
  ⟨n % 256, Nat.mod_lt n (by decide)⟩

/-- Encode the low 32 bits of `x` as 4 little-endian bytes (`LE32(x)`, RFC 9106 Section 2). -/
@[expose] def le32Bytes (x : ℕ) : List Byte :=
  [ byteOfNat x,
    byteOfNat (x / 0x100),
    byteOfNat (x / 0x10000),
    byteOfNat (x / 0x1000000) ]

/-- Encode the low 64 bits of `x` as 8 little-endian bytes (`LE64(x)`, RFC 9106 Section 2). -/
@[expose] def le64Bytes (x : ℕ) : List Byte :=
  [ byteOfNat x,
    byteOfNat (x / 0x100),
    byteOfNat (x / 0x10000),
    byteOfNat (x / 0x1000000),
    byteOfNat (x / 0x100000000),
    byteOfNat (x / 0x10000000000),
    byteOfNat (x / 0x1000000000000),
    byteOfNat (x / 0x100000000000000) ]

/-- Accumulator helper for decoding fewer than 8 trailing little-endian bytes. -/
@[expose] def takeLE64NatLoop (acc shift : ℕ) : List Byte → ℕ
  | [] => acc
  | b :: tl => takeLE64NatLoop (Nat.add acc (Nat.mul b.val shift)) (Nat.mul shift 0x100) tl

/-- Decode the first 8 bytes of a list as a little-endian 64-bit natural number, zero-padding any
missing bytes, and return the remaining tail of the list. -/
@[expose] def takeLE64Nat : List Byte → ℕ × List Byte
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let w :=
        Nat.add b0.val
          (Nat.add (Nat.mul b1.val 0x100)
            (Nat.add (Nat.mul b2.val 0x10000)
              (Nat.add (Nat.mul b3.val 0x1000000)
                (Nat.add (Nat.mul b4.val 0x100000000)
                  (Nat.add (Nat.mul b5.val 0x10000000000)
                    (Nat.add (Nat.mul b6.val 0x1000000000000)
                      (Nat.mul b7.val 0x100000000000000)))))))
      (w, rest)
  | bs => (takeLE64NatLoop 0 1 bs, [])

/-- `le32Bytes` always produces 4 bytes. -/
@[simp, scoped grind =]
theorem le32Bytes_length (x : ℕ) : (le32Bytes x).length = 4 := rfl

/-- `le64Bytes` always produces 8 bytes. -/
@[simp, scoped grind =]
theorem le64Bytes_length (x : ℕ) : (le64Bytes x).length = 8 := rfl

/-! ### Mixing function `G` and 12-round compression kernel (RFC 7693 Sections 3.1–3.2) -/

/-- Four 64-bit values held as raw `Nat`s (reduced modulo `2^64`) for fast kernel reduction. -/
structure NatQuad where
  /-- First lane word. -/
  a : ℕ
  /-- Second lane word. -/
  b : ℕ
  /-- Third lane word. -/
  c : ℕ
  /-- Fourth lane word. -/
  d : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Eight 64-bit state words held as raw `Nat`s for fast kernel reduction across multi-block
BLAKE2b updates. -/
structure NatState8 where
  /-- Word 0. -/
  h0 : ℕ
  /-- Word 1. -/
  h1 : ℕ
  /-- Word 2. -/
  h2 : ℕ
  /-- Word 3. -/
  h3 : ℕ
  /-- Word 4. -/
  h4 : ℕ
  /-- Word 5. -/
  h5 : ℕ
  /-- Word 6. -/
  h6 : ℕ
  /-- Word 7. -/
  h7 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Sixteen 64-bit message words held as raw `Nat`s. -/
structure NatBlock16 where
  /-- Word 0. -/
  m0 : ℕ
  /-- Word 1. -/
  m1 : ℕ
  /-- Word 2. -/
  m2 : ℕ
  /-- Word 3. -/
  m3 : ℕ
  /-- Word 4. -/
  m4 : ℕ
  /-- Word 5. -/
  m5 : ℕ
  /-- Word 6. -/
  m6 : ℕ
  /-- Word 7. -/
  m7 : ℕ
  /-- Word 8. -/
  m8 : ℕ
  /-- Word 9. -/
  m9 : ℕ
  /-- Word 10. -/
  m10 : ℕ
  /-- Word 11. -/
  m11 : ℕ
  /-- Word 12. -/
  m12 : ℕ
  /-- Word 13. -/
  m13 : ℕ
  /-- Word 14. -/
  m14 : ℕ
  /-- Word 15. -/
  m15 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Sixteen 64-bit working vector words `v[0..15]` held as raw `Nat`s. -/
structure NatWork16 where
  /-- Working word `v[0]`. -/
  v0 : ℕ
  /-- Working word `v[1]`. -/
  v1 : ℕ
  /-- Working word `v[2]`. -/
  v2 : ℕ
  /-- Working word `v[3]`. -/
  v3 : ℕ
  /-- Working word `v[4]`. -/
  v4 : ℕ
  /-- Working word `v[5]`. -/
  v5 : ℕ
  /-- Working word `v[6]`. -/
  v6 : ℕ
  /-- Working word `v[7]`. -/
  v7 : ℕ
  /-- Working word `v[8]`. -/
  v8 : ℕ
  /-- Working word `v[9]`. -/
  v9 : ℕ
  /-- Working word `v[10]`. -/
  v10 : ℕ
  /-- Working word `v[11]`. -/
  v11 : ℕ
  /-- Working word `v[12]`. -/
  v12 : ℕ
  /-- Working word `v[13]`. -/
  v13 : ℕ
  /-- Working word `v[14]`. -/
  v14 : ℕ
  /-- Working word `v[15]`. -/
  v15 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- BLAKE2b mixing function `G` (RFC 7693 Section 3.1) on raw 64-bit `Nat` values using rotation
constants `(32, 24, 16, 63)`. -/
@[expose] def blake2bG (a b c d x y : ℕ) : NatQuad :=
  let m64 := 0x10000000000000000
  let a := Nat.mod (Nat.add (Nat.add a b) x) m64
  let d1 := Nat.xor d a
  let d := Nat.add (Nat.div d1 0x100000000) (Nat.mul (Nat.mod d1 0x100000000) 0x100000000)
  let c := Nat.mod (Nat.add c d) m64
  let b1 := Nat.xor b c
  let b := Nat.add (Nat.div b1 0x1000000) (Nat.mul (Nat.mod b1 0x1000000) 0x10000000000)
  let a := Nat.mod (Nat.add (Nat.add a b) y) m64
  let d1 := Nat.xor d a
  let d := Nat.add (Nat.div d1 0x10000) (Nat.mul (Nat.mod d1 0x10000) 0x1000000000000)
  let c := Nat.mod (Nat.add c d) m64
  let b1 := Nat.xor b c
  let b := Nat.add (Nat.div b1 0x8000000000000000) (Nat.mul (Nat.mod b1 0x8000000000000000) 2)
  ⟨a, b, c, d⟩

/-- One full BLAKE2b round (4 column steps followed by 4 diagonal steps) given the 16 permuted
message words `s0..s15` for the round. -/
@[expose] def blake2bRound (v : NatWork16)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : ℕ) : NatWork16 :=
  let q0 := blake2bG v.v0 v.v4 v.v8 v.v12 s0 s1
  let q1 := blake2bG v.v1 v.v5 v.v9 v.v13 s2 s3
  let q2 := blake2bG v.v2 v.v6 v.v10 v.v14 s4 s5
  let q3 := blake2bG v.v3 v.v7 v.v11 v.v15 s6 s7
  let d0 := blake2bG q0.a q1.b q2.c q3.d s8 s9
  let d1 := blake2bG q1.a q2.b q3.c q0.d s10 s11
  let d2 := blake2bG q2.a q3.b q0.c q1.d s12 s13
  let d3 := blake2bG q3.a q0.b q1.c q2.d s14 s15
  ⟨d0.a, d1.a, d2.a, d3.a, d3.b, d0.b, d1.b, d2.b,
   d2.c, d3.c, d0.c, d1.c, d1.d, d2.d, d3.d, d0.d⟩

/-- 12-round BLAKE2b compression function `F` (RFC 7693 Section 3.2) using the RFC 7693 Section 2.6
IV and Section 2.7 `SIGMA` permutation schedule on 64-bit `Nat` state/block structures. -/
@[expose] def blake2bCompress (h : NatState8) (m : NatBlock16) (t : ℕ) (isLast : Bool) :
    NatState8 :=
  let tLow := Nat.mod t 0x10000000000000000
  let tHigh := Nat.mod (Nat.div t 0x10000000000000000) 0x10000000000000000
  let v12 := Nat.xor 0x510e527fade682d1 tLow
  let v13 := Nat.xor 0x9b05688c2b3e6c1f tHigh
  let v14 := if isLast then Nat.xor 0x1f83d9abfb41bd6b 0xffffffffffffffff else 0x1f83d9abfb41bd6b
  let v : NatWork16 :=
    ⟨h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7,
     0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
     v12, v13, v14, 0x5be0cd19137e2179⟩
  let v := blake2bRound v m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
                          m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15
  let v := blake2bRound v m.m14 m.m10 m.m4 m.m8 m.m9 m.m15 m.m13 m.m6
                          m.m1 m.m12 m.m0 m.m2 m.m11 m.m7 m.m5 m.m3
  let v := blake2bRound v m.m11 m.m8 m.m12 m.m0 m.m5 m.m2 m.m15 m.m13
                          m.m10 m.m14 m.m3 m.m6 m.m7 m.m1 m.m9 m.m4
  let v := blake2bRound v m.m7 m.m9 m.m3 m.m1 m.m13 m.m12 m.m11 m.m14
                          m.m2 m.m6 m.m5 m.m10 m.m4 m.m0 m.m15 m.m8
  let v := blake2bRound v m.m9 m.m0 m.m5 m.m7 m.m2 m.m4 m.m10 m.m15
                          m.m14 m.m1 m.m11 m.m12 m.m6 m.m8 m.m3 m.m13
  let v := blake2bRound v m.m2 m.m12 m.m6 m.m10 m.m0 m.m11 m.m8 m.m3
                          m.m4 m.m13 m.m7 m.m5 m.m15 m.m14 m.m1 m.m9
  let v := blake2bRound v m.m12 m.m5 m.m1 m.m15 m.m14 m.m13 m.m4 m.m10
                          m.m0 m.m7 m.m6 m.m3 m.m9 m.m2 m.m8 m.m11
  let v := blake2bRound v m.m13 m.m11 m.m7 m.m14 m.m12 m.m1 m.m3 m.m9
                          m.m5 m.m0 m.m15 m.m4 m.m8 m.m6 m.m2 m.m10
  let v := blake2bRound v m.m6 m.m15 m.m14 m.m9 m.m11 m.m3 m.m0 m.m8
                          m.m12 m.m2 m.m13 m.m7 m.m1 m.m4 m.m10 m.m5
  let v := blake2bRound v m.m10 m.m2 m.m8 m.m4 m.m7 m.m6 m.m1 m.m5
                          m.m15 m.m11 m.m9 m.m14 m.m3 m.m12 m.m13 m.m0
  let v := blake2bRound v m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
                          m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15
  let v := blake2bRound v m.m14 m.m10 m.m4 m.m8 m.m9 m.m15 m.m13 m.m6
                          m.m1 m.m12 m.m0 m.m2 m.m11 m.m7 m.m5 m.m3
  ⟨Nat.xor h.h0 (Nat.xor v.v0 v.v8),
   Nat.xor h.h1 (Nat.xor v.v1 v.v9),
   Nat.xor h.h2 (Nat.xor v.v2 v.v10),
   Nat.xor h.h3 (Nat.xor v.v3 v.v11),
   Nat.xor h.h4 (Nat.xor v.v4 v.v12),
   Nat.xor h.h5 (Nat.xor v.v5 v.v13),
   Nat.xor h.h6 (Nat.xor v.v6 v.v14),
   Nat.xor h.h7 (Nat.xor v.v7 v.v15)⟩

/-- Parse up to 128 bytes (zero-padded on the right) into a 16-word `NatBlock16` and return the
unconsumed tail of the byte list. -/
@[expose] def takeBlock16Nat (bs : List Byte) : NatBlock16 × List Byte :=
  let (m0, bs) := takeLE64Nat bs
  let (m1, bs) := takeLE64Nat bs
  let (m2, bs) := takeLE64Nat bs
  let (m3, bs) := takeLE64Nat bs
  let (m4, bs) := takeLE64Nat bs
  let (m5, bs) := takeLE64Nat bs
  let (m6, bs) := takeLE64Nat bs
  let (m7, bs) := takeLE64Nat bs
  let (m8, bs) := takeLE64Nat bs
  let (m9, bs) := takeLE64Nat bs
  let (m10, bs) := takeLE64Nat bs
  let (m11, bs) := takeLE64Nat bs
  let (m12, bs) := takeLE64Nat bs
  let (m13, bs) := takeLE64Nat bs
  let (m14, bs) := takeLE64Nat bs
  let (m15, bs) := takeLE64Nat bs
  (⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩, bs)

/-- Serialize a `NatState8` to 64 little-endian bytes. -/
@[expose] def NatState8.toBytes (s : NatState8) : List Byte :=
  le64Bytes s.h0 ++ le64Bytes s.h1 ++ le64Bytes s.h2 ++ le64Bytes s.h3 ++
  le64Bytes s.h4 ++ le64Bytes s.h5 ++ le64Bytes s.h6 ++ le64Bytes s.h7

/-- `NatState8.toBytes` always produces 64 bytes. -/
@[simp, scoped grind =]
theorem NatState8.toBytes_length (s : NatState8) : s.toBytes.length = 64 := by
  simp [NatState8.toBytes]

/-- Process the remaining nonempty message bytes in 128-byte blocks, compressing non-final blocks
with `isLast = false` and the final (zero-padded) block with `isLast = true`. -/
@[expose] def blake2bProcessBlocks (fuel : ℕ) (h : NatState8) (offset : ℕ) (rest : List Byte) :
    NatState8 :=
  match fuel with
  | 0 => blake2bCompress h (takeBlock16Nat rest).1 (Nat.add offset rest.length) true
  | fuel + 1 =>
      let (blk, tail) := takeBlock16Nat rest
      match tail with
      | [] => blake2bCompress h blk (Nat.add offset rest.length) true
      | _ :: _ =>
          let nextOffset := Nat.add offset 128
          let h' := blake2bCompress h blk nextOffset false
          blake2bProcessBlocks fuel h' nextOffset tail

/-- Compute the final BLAKE2b chaining state for digest length `outLen`, optional `key`, and
`input` per RFC 7693 Section 3.3. Standard inputs satisfy `1 ≤ outLen ≤ 64` and
`key.length ≤ 64`. -/
@[expose] def blake2bFinalState (outLen : ℕ) (key input : List Byte) : NatState8 :=
  let kk := key.length
  let param0 := Nat.xor 0x01010000 (Nat.xor (Nat.mul kk 256) outLen)
  let hInit : NatState8 :=
    ⟨Nat.xor 0x6a09e667f3bcc908 param0,
     0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
     0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩
  match key, input with
  | [], [] =>
      blake2bCompress hInit (takeBlock16Nat []).1 0 true
  | _ :: _, [] =>
      blake2bCompress hInit (takeBlock16Nat key).1 128 true
  | [], _ :: _ =>
      blake2bProcessBlocks (Nat.div input.length 128) hInit 0 input
  | _ :: _, _ :: _ =>
      let hKey := blake2bCompress hInit (takeBlock16Nat key).1 128 false
      blake2bProcessBlocks (Nat.div input.length 128) hKey 128 input

/-- RFC 7693 BLAKE2b hash / MAC producing `outLen` bytes (valid domain: `1 ≤ outLen ≤ 64`,
`key.length ≤ 64`). -/
@[expose] def blake2b (outLen : ℕ) (key input : List Byte) : List Byte :=
  (blake2bFinalState outLen key input).toBytes.take outLen

/-- For any `outLen ≤ 64`, `blake2b` outputs exactly `outLen` bytes. -/
@[simp, scoped grind =]
theorem blake2b_length {outLen : ℕ} (h : outLen ≤ 64) (key input : List Byte) :
    (blake2b outLen key input).length = outLen := by
  simp [blake2b, h]

/-! ### Argon2 Variable-Length Hash Function `H'` (RFC 9106 Section 3.3) -/

/-- Iterative chaining tail for RFC 9106 Section 3.3 `H'` when `T > 64`: given `steps` remaining
64-byte intermediate blocks after `prev`, emit
`W_1 || … || W_{steps+1} || H^{tailLen}(V_{steps+1})`. -/
@[expose] def hPrimeChain : ℕ → ℕ → List Byte → List Byte
  | 0, tailLen, prev => prev.take 32 ++ blake2b tailLen [] prev
  | steps + 1, tailLen, prev =>
      prev.take 32 ++ hPrimeChain steps tailLen (blake2b 64 [] prev)

/-- Length of `hPrimeChain` when `prev.length = 64` and `tailLen ≤ 64`. -/
private theorem hPrimeChain_length (steps : ℕ) {tailLen : ℕ} (htail : tailLen ≤ 64)
    {prev : List Byte} (hprev : prev.length = 64) :
    (hPrimeChain steps tailLen prev).length = 32 * (steps + 1) + tailLen := by
  induction steps generalizing prev with
  | zero =>
    simp only [hPrimeChain, List.length_append, List.length_take, hprev,
      blake2b_length htail]
    omega
  | succ steps ih =>
    simp only [hPrimeChain, List.length_append, List.length_take, hprev,
      ih (blake2b_length (by decide) [] prev)]
    omega

/-- RFC 9106 Section 3.3 variable-length hash function `H'^outLen(input)`:
* for `outLen ≤ 64`: `H^outLen(LE32(outLen) || input)`,
* for `outLen > 64`: with `r = ceil(outLen / 32) - 2`,
  `V_1 = H^64(LE32(outLen) || input)`, `V_{i+1} = H^64(V_i)` (`1 ≤ i < r`),
  `V_{r+1} = H^{outLen - 32*r}(V_r)`, and output `W_1 || … || W_r || V_{r+1}` where `W_i` is the
  first 32 bytes of `V_i`. -/
@[expose] def hPrime (outLen : ℕ) (input : List Byte) : List Byte :=
  let prefixed := le32Bytes outLen ++ input
  if outLen ≤ 64 then
    blake2b outLen [] prefixed
  else
    let r := (outLen + 31) / 32 - 2
    let v1 := blake2b 64 [] prefixed
    hPrimeChain (r - 1) (outLen - 32 * r) v1

/-- For `outLen ≤ 64`, `H'` simplifies to a single unkeyed BLAKE2b call on
`LE32(outLen) || input`. -/
@[simp, scoped grind =]
theorem hPrime_le64_eq {outLen : ℕ} (h : outLen ≤ 64) (input : List Byte) :
    hPrime outLen input = blake2b outLen [] (le32Bytes outLen ++ input) := by
  simp [hPrime, h]

/-- For every requested byte length `outLen`, `hPrime outLen input` has length `outLen`. -/
@[simp, scoped grind =]
theorem hPrime_length (outLen : ℕ) (input : List Byte) :
    (hPrime outLen input).length = outLen := by
  by_cases h : outLen ≤ 64
  · simp [hPrime_le64_eq h, blake2b_length h]
  · simp only [hPrime, h, ↓reduceIte]
    have htail : outLen - 32 * ((outLen + 31) / 32 - 2) ≤ 64 := by omega
    have hr : 1 ≤ (outLen + 31) / 32 - 2 := by omega
    rw [hPrimeChain_length _ htail (blake2b_length (by decide) [] _)]
    omega

end Cslib.Crypto.Protocols.Argon2
