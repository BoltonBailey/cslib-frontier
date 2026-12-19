/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Argon2.BLAKE2b

/-!
# RFC 9106 Argon2 Specification (`Argon2d`, `Argon2i`, `Argon2id`)

This module provides a complete, executable specification of all three variants of Argon2 version
`0x13` from [BiryukovDinuKhovratovich2021] (RFC 9106, Sections 3.1–3.6):

* `Argon2d` (`y = 0`): data-dependent memory addressing from `B[i][j - 1]`.
* `Argon2i` (`y = 1`): data-independent memory addressing from `G(0, G(0, Z))`.
* `Argon2id` (`y = 2`): hybrid addressing acting as `Argon2i` for the first half of pass `0`
  (`pass = 0`, `slice ∈ {0, 1}`) and as `Argon2d` for the remainder of pass `0` and all later
  passes.

It implements the 1024-byte `Block` representation (8 rows × 16 64-bit words), the `fBlaMka`
multiplication-augmented mixing primitive `GB`, the 16-word permutation `P`, the rowwise-then-
columnwise compression function `G(X, Y) = R ⊕ Z`, initial hashing `H_0`, initial lane blocks
`B[i][0]` and `B[i][1]` via `H'_{1024}`, slicewise multi-lane memory filling with pass-`r > 0`
XOR overwrite, and finalization `H'_T(B[0][q-1] ⊕ … ⊕ B[p-1][q-1])`.

## Main definitions

* `Cslib.Crypto.Protocols.Argon2.Argon2Type`, `Argon2Params`, `Argon2Params.Valid`, `Argon2Input`:
  RFC 9106 Section 3.1 variant tags, parameter records, validity bounds, and inputs.
* `Cslib.Crypto.Protocols.Argon2.Row16`, `Block`, `blockXor`, `fBlaMka`, `gb`, `blake2bRoundP`,
  `compressG`: RFC 9106 Sections 3.5–3.6 1024-byte blocks and compression function `G`.
* `Cslib.Crypto.Protocols.Argon2.initialHash`, `initialBlock`: RFC 9106 Section 3.2 `H_0` and
  starting lane blocks `B[i][0]`, `B[i][1]`.
* `Cslib.Crypto.Protocols.Argon2.RefTarget`, `isDataIndependent`, `nextAddresses`,
  `dataIndependentRefTarget`, `dataDependentRefTarget`, `stepRefTarget`, `mapIndices`: RFC 9106
  Section 3.4 reference block indexing.
* `Cslib.Crypto.Protocols.Argon2.argon2`, `argon2AccessTrace`, `argon2DataIndependentTrace`:
  full Argon2 tag computation and memory-access reference trace.

## Main results

* `Cslib.Crypto.Protocols.Argon2.argon2_length`: the output tag always has length `params.tagLen`.
* `Cslib.Crypto.Protocols.Argon2.fillMemory_eq_trace`: the address-cached filling loop `fillMemory`
  computes the exact same final memory matrix as the traced specification loop `tracePassesLoop`.
* `Cslib.Crypto.Protocols.Argon2.argon2i_access_data_independent`: the full memory-access trace of
  `Argon2i` depends solely on `params` and is invariant across all inputs `(P, S, K, X)`.
* `Cslib.Crypto.Protocols.Argon2.argon2id_hybrid_firstHalf_eq_argon2i`: during pass `0`, slices
  `0` and `1`, `Argon2id` selects reference blocks using the pure data-independent schedule
  (invariant across all inputs).
* `Cslib.Crypto.Protocols.Argon2.argon2id_hybrid_secondHalf_dataDependent`: during pass `0`, slices
  `2` and `3`, and all passes `r ≥ 1`, `Argon2id` selects reference blocks using `Argon2d`'s
  data-dependent function of `B[i][prev]`.
* `Cslib.Crypto.Protocols.Argon2.mapIndices_bounds`, `mapIndices_causal`: RFC 9106 reference
  indices always stay within `[0, p) × [0, q)` and strictly precede the current block in
  slicewise topological order.

## References

* [A. Biryukov, D. Dinu, D. Khovratovich, and S. Josefsson, *Argon2 Memory-Hard Function for
  Password Hashing and Proof-of-Work Applications*, RFC 9106, September 2021]
  [BiryukovDinuKhovratovich2021], Sections 3.1–3.6.
-/

public section

namespace Cslib.Crypto.Protocols.Argon2

open Cslib.Crypto

/-! ### Argon2 variants, parameters, and inputs (RFC 9106 Section 3.1) -/

/-- The three Argon2 variants defined in RFC 9106 Section 3.1. -/
inductive Argon2Type where
  /-- Data-dependent memory access (`y = 0`). -/
  | argon2d
  /-- Data-independent memory access (`y = 1`). -/
  | argon2i
  /-- Hybrid memory access (`y = 2`): data-independent for pass 0 slices 0–1,
  then data-dependent. -/
  | argon2id
  deriving DecidableEq, Repr, Inhabited

/-- RFC 9106 Section 3.1 numeric type identifier `y ∈ {0, 1, 2}` as a natural number. -/
@[expose] def Argon2Type.toNat : Argon2Type → ℕ
  | .argon2d => 0
  | .argon2i => 1
  | .argon2id => 2

/-- `Argon2Type.argon2d.toNat = 0`. -/
@[simp, scoped grind =]
theorem Argon2Type.toNat_argon2d : Argon2Type.argon2d.toNat = 0 := rfl

/-- `Argon2Type.argon2i.toNat = 1`. -/
@[simp, scoped grind =]
theorem Argon2Type.toNat_argon2i : Argon2Type.argon2i.toNat = 1 := rfl

/-- `Argon2Type.argon2id.toNat = 2`. -/
@[simp, scoped grind =]
theorem Argon2Type.toNat_argon2id : Argon2Type.argon2id.toNat = 2 := rfl

/-- Number of synchronization slices (`SL = 4`, RFC 9106 Section 3.4). -/
@[expose] def syncPoints : ℕ := 4

/-- RFC 9106 Section 3.1 Argon2 configuration parameters. -/
structure Argon2Params where
  /-- Degree of parallelism `p` (number of lanes, `1 ≤ p < 2^24`). -/
  lanes : ℕ
  /-- Output tag length `T` in bytes (`4 ≤ T < 2^32`). -/
  tagLen : ℕ
  /-- Memory size `m` in KiB (`8 * p ≤ m < 2^32`). -/
  memKiB : ℕ
  /-- Number of passes `t` over memory (`1 ≤ t < 2^32`). -/
  passes : ℕ
  /-- Argon2 version number `v` (RFC 9106 fixes `v = 0x13`). -/
  version : ℕ := 0x13
  /-- Argon2 variant (`argon2d`, `argon2i`, or `argon2id`). -/
  variant : Argon2Type
  deriving DecidableEq, Repr, Inhabited

/-- RFC 9106 Section 3.1 parameter validity bounds. -/
@[expose] def Argon2Params.Valid (P : Argon2Params) : Prop :=
  1 ≤ P.lanes ∧ P.lanes < 2 ^ 24 ∧
  4 ≤ P.tagLen ∧ P.tagLen < 2 ^ 32 ∧
  8 * P.lanes ≤ P.memKiB ∧ P.memKiB < 2 ^ 32 ∧
  1 ≤ P.passes ∧ P.passes < 2 ^ 32 ∧
  P.version = 0x13

instance (P : Argon2Params) : Decidable P.Valid := by
  unfold Argon2Params.Valid
  infer_instance

/-- Total allocated memory blocks `m' = 4 * p * ⌊m / (4 * p)⌋` (RFC 9106 Section 3.2, Figure 2). -/
@[expose] def Argon2Params.memoryBlocks (P : Argon2Params) : ℕ :=
  4 * P.lanes * (P.memKiB / (4 * P.lanes))

/-- Number of blocks per lane `q = m' / p` (RFC 9106 Section 3.2). -/
@[expose] def Argon2Params.laneLength (P : Argon2Params) : ℕ :=
  P.memoryBlocks / P.lanes

/-- Number of blocks per segment `q / 4` (RFC 9106 Section 3.4). -/
@[expose] def Argon2Params.segmentLength (P : Argon2Params) : ℕ :=
  P.laneLength / syncPoints

/-- For positive `lanes`, `laneLength = 4 * (memKiB / (4 * lanes))`. -/
@[scoped grind =]
theorem Argon2Params.laneLength_eq (P : Argon2Params) (hp : 0 < P.lanes) :
    P.laneLength = 4 * (P.memKiB / (4 * P.lanes)) := by
  unfold Argon2Params.laneLength Argon2Params.memoryBlocks
  rw [show 4 * P.lanes * (P.memKiB / (4 * P.lanes)) =
      P.lanes * (4 * (P.memKiB / (4 * P.lanes))) by
    rw [Nat.mul_assoc, Nat.mul_left_comm 4 P.lanes]]
  exact Nat.mul_div_right _ hp

/-- For positive `lanes`, `segmentLength = memKiB / (4 * lanes)`. -/
@[scoped grind =]
theorem Argon2Params.segmentLength_eq (P : Argon2Params) (hp : 0 < P.lanes) :
    P.segmentLength = P.memKiB / (4 * P.lanes) := by
  rw [Argon2Params.segmentLength, syncPoints, P.laneLength_eq hp]
  exact Nat.mul_div_right _ (by decide)

/-- For positive `lanes`, `laneLength = 4 * segmentLength`. -/
@[scoped grind =]
theorem Argon2Params.laneLength_eq_four_mul_segmentLength (P : Argon2Params) (hp : 0 < P.lanes) :
    P.laneLength = 4 * P.segmentLength := by
  rw [P.laneLength_eq hp, P.segmentLength_eq hp]

/-- For positive `lanes`, `memoryBlocks = lanes * laneLength`. -/
@[scoped grind =]
theorem Argon2Params.memoryBlocks_eq_lanes_mul_laneLength (P : Argon2Params) (hp : 0 < P.lanes) :
    P.memoryBlocks = P.lanes * P.laneLength := by
  rw [Argon2Params.memoryBlocks, P.laneLength_eq hp, Nat.mul_assoc, Nat.mul_left_comm 4 P.lanes]

/-- Valid parameters have at least 1 lane. -/
theorem Argon2Params.Valid.lanes_pos {P : Argon2Params} (h : P.Valid) : 0 < P.lanes := by
  have := h.1; omega

/-- Valid parameters have at least 1 pass. -/
theorem Argon2Params.Valid.passes_pos {P : Argon2Params} (h : P.Valid) : 0 < P.passes := by
  have := h.2.2.2.2.2.2.1; omega

/-- Valid parameters have `2 ≤ segmentLength` (since `8 * p ≤ m`). -/
theorem Argon2Params.Valid.two_le_segmentLength {P : Argon2Params} (h : P.Valid) :
    2 ≤ P.segmentLength := by
  have hp : 0 < P.lanes := h.lanes_pos
  rw [P.segmentLength_eq hp]
  have hm : 2 * (4 * P.lanes) ≤ P.memKiB := by
    have := h.2.2.2.2.1; omega
  exact (Nat.le_div_iff_mul_le (by omega)).2 hm

/-- Valid parameters have `8 ≤ laneLength`. -/
theorem Argon2Params.Valid.eight_le_laneLength {P : Argon2Params} (h : P.Valid) :
    8 ≤ P.laneLength := by
  rw [P.laneLength_eq_four_mul_segmentLength h.lanes_pos]
  have := h.two_le_segmentLength
  omega

scoped grind_pattern Argon2Params.Valid.lanes_pos => P.Valid
scoped grind_pattern Argon2Params.Valid.passes_pos => P.Valid
scoped grind_pattern Argon2Params.Valid.two_le_segmentLength => P.Valid
scoped grind_pattern Argon2Params.Valid.eight_le_laneLength => P.Valid

/-- Input byte strings to Argon2 (RFC 9106 Section 3.1): password `P`, salt `S`, optional secret
key `K`, and optional associated data `X`. -/
structure Argon2Input where
  /-- Password / message `P`. -/
  password : List Byte
  /-- Nonce / salt `S`. -/
  salt : List Byte
  /-- Optional secret value `K`. -/
  secret : List Byte := []
  /-- Optional associated data `X`. -/
  associatedData : List Byte := []
  deriving DecidableEq, Repr, Inhabited

/-! ### 1024-byte blocks and compression function `G` (RFC 9106 Sections 3.5–3.6) -/

/-- Sixteen 64-bit words forming one 128-byte row (or column) of an Argon2 1024-byte block.
Words are stored as `Nat` values (reduced modulo `2^64` by block operations) for fast kernel
reduction. -/
structure Row16 where
  /-- Word 0. -/
  w0 : ℕ
  /-- Word 1. -/
  w1 : ℕ
  /-- Word 2. -/
  w2 : ℕ
  /-- Word 3. -/
  w3 : ℕ
  /-- Word 4. -/
  w4 : ℕ
  /-- Word 5. -/
  w5 : ℕ
  /-- Word 6. -/
  w6 : ℕ
  /-- Word 7. -/
  w7 : ℕ
  /-- Word 8. -/
  w8 : ℕ
  /-- Word 9. -/
  w9 : ℕ
  /-- Word 10. -/
  w10 : ℕ
  /-- Word 11. -/
  w11 : ℕ
  /-- Word 12. -/
  w12 : ℕ
  /-- Word 13. -/
  w13 : ℕ
  /-- Word 14. -/
  w14 : ℕ
  /-- Word 15. -/
  w15 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- All-zero 16-word row. -/
@[expose] def Row16.zero : Row16 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Bitwise XOR of two 16-word rows. -/
@[expose] def Row16.xor (x y : Row16) : Row16 :=
  ⟨Nat.xor x.w0 y.w0, Nat.xor x.w1 y.w1, Nat.xor x.w2 y.w2, Nat.xor x.w3 y.w3,
   Nat.xor x.w4 y.w4, Nat.xor x.w5 y.w5, Nat.xor x.w6 y.w6, Nat.xor x.w7 y.w7,
   Nat.xor x.w8 y.w8, Nat.xor x.w9 y.w9, Nat.xor x.w10 y.w10, Nat.xor x.w11 y.w11,
   Nat.xor x.w12 y.w12, Nat.xor x.w13 y.w13, Nat.xor x.w14 y.w14, Nat.xor x.w15 y.w15⟩

/-- Read word `i` (`0 ≤ i < 16`) from a `Row16` as a `Nat`. -/
@[expose] def Row16.getWordNat (r : Row16) : ℕ → ℕ
  | 0 => r.w0
  | 1 => r.w1
  | 2 => r.w2
  | 3 => r.w3
  | 4 => r.w4
  | 5 => r.w5
  | 6 => r.w6
  | 7 => r.w7
  | 8 => r.w8
  | 9 => r.w9
  | 10 => r.w10
  | 11 => r.w11
  | 12 => r.w12
  | 13 => r.w13
  | 14 => r.w14
  | _ => r.w15

/-- Serialize a `Row16` to 128 little-endian bytes. -/
@[expose] def Row16.toBytes (r : Row16) : List Byte :=
  le64Bytes r.w0 ++ le64Bytes r.w1 ++ le64Bytes r.w2 ++ le64Bytes r.w3 ++
  le64Bytes r.w4 ++ le64Bytes r.w5 ++ le64Bytes r.w6 ++ le64Bytes r.w7 ++
  le64Bytes r.w8 ++ le64Bytes r.w9 ++ le64Bytes r.w10 ++ le64Bytes r.w11 ++
  le64Bytes r.w12 ++ le64Bytes r.w13 ++ le64Bytes r.w14 ++ le64Bytes r.w15

/-- `Row16.toBytes` always produces 128 bytes. -/
@[simp, scoped grind =]
theorem Row16.toBytes_length (r : Row16) : r.toBytes.length = 128 := by
  simp [Row16.toBytes]

/-- Parse up to 128 bytes (zero-padded on the right) into a `Row16` and return the remaining
bytes. -/
@[expose] def takeRow16 (bs : List Byte) : Row16 × List Byte :=
  let (b, rest) := takeBlock16Nat bs
  (⟨b.m0, b.m1, b.m2, b.m3, b.m4, b.m5, b.m6, b.m7,
    b.m8, b.m9, b.m10, b.m11, b.m12, b.m13, b.m14, b.m15⟩, rest)

/-- One 1024-byte Argon2 memory block organized as 8 rows of 16 64-bit words (equivalently an
8×8 matrix of 16-byte registers `R_0, …, R_63`, RFC 9106 Section 3.5). -/
structure Block where
  /-- Row 0 (words 0..15). -/
  r0 : Row16
  /-- Row 1 (words 16..31). -/
  r1 : Row16
  /-- Row 2 (words 32..47). -/
  r2 : Row16
  /-- Row 3 (words 48..63). -/
  r3 : Row16
  /-- Row 4 (words 64..79). -/
  r4 : Row16
  /-- Row 5 (words 80..95). -/
  r5 : Row16
  /-- Row 6 (words 96..111). -/
  r6 : Row16
  /-- Row 7 (words 112..127). -/
  r7 : Row16
  deriving DecidableEq, Repr, Inhabited

/-- All-zero 1024-byte block (`ZERO(1024)`). -/
@[expose] def Block.zero : Block :=
  ⟨Row16.zero, Row16.zero, Row16.zero, Row16.zero,
   Row16.zero, Row16.zero, Row16.zero, Row16.zero⟩

/-- Bitwise XOR of two 1024-byte Argon2 blocks. -/
@[expose] def blockXor (x y : Block) : Block :=
  ⟨x.r0.xor y.r0, x.r1.xor y.r1, x.r2.xor y.r2, x.r3.xor y.r3,
   x.r4.xor y.r4, x.r5.xor y.r5, x.r6.xor y.r6, x.r7.xor y.r7⟩

/-- Read word `i` (`0 ≤ i < 128`) of a `Block` as a `Nat`. -/
@[expose] def Block.getWordNat (b : Block) (i : ℕ) : ℕ :=
  let lo := Nat.mod i 16
  match Nat.div i 16 with
  | 0 => b.r0.getWordNat lo
  | 1 => b.r1.getWordNat lo
  | 2 => b.r2.getWordNat lo
  | 3 => b.r3.getWordNat lo
  | 4 => b.r4.getWordNat lo
  | 5 => b.r5.getWordNat lo
  | 6 => b.r6.getWordNat lo
  | _ => b.r7.getWordNat lo

/-- Serialize a 1024-byte `Block` to 1024 little-endian bytes. -/
@[expose] def Block.toBytes (b : Block) : List Byte :=
  b.r0.toBytes ++ b.r1.toBytes ++ b.r2.toBytes ++ b.r3.toBytes ++
  b.r4.toBytes ++ b.r5.toBytes ++ b.r6.toBytes ++ b.r7.toBytes

/-- `Block.toBytes` always produces 1024 bytes. -/
@[simp, scoped grind =]
theorem Block.toBytes_length (b : Block) : b.toBytes.length = 1024 := by
  simp [Block.toBytes]

/-- Parse a 1024-byte list (zero-padded if shorter) into a `Block`. -/
@[expose] def Block.ofBytes (bs : List Byte) : Block :=
  let (r0, bs) := takeRow16 bs
  let (r1, bs) := takeRow16 bs
  let (r2, bs) := takeRow16 bs
  let (r3, bs) := takeRow16 bs
  let (r4, bs) := takeRow16 bs
  let (r5, bs) := takeRow16 bs
  let (r6, bs) := takeRow16 bs
  let (r7, _) := takeRow16 bs
  ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩

/-- Argon2 multiplication-augmented addition `fBlaMka(x, y) = x + y + 2 * trunc32(x) * trunc32(y)`
modulo `2^64` (RFC 9106 Section 3.6, Figure 19). -/
@[expose] def fBlaMka (x y : ℕ) : ℕ :=
  Nat.mod (Nat.add (Nat.add x y)
    (Nat.mul 2 (Nat.mul (Nat.mod x 0x100000000) (Nat.mod y 0x100000000))))
    0x10000000000000000

/-- Argon2 mixing function `GB(a, b, c, d)` (RFC 9106 Section 3.6, Figure 19) using `fBlaMka` and
64-bit right rotations `(32, 24, 16, 63)`. -/
@[expose] def gb (a b c d : ℕ) : NatQuad :=
  let a := fBlaMka a b
  let d1 := Nat.xor d a
  let d := Nat.add (Nat.div d1 0x100000000) (Nat.mul (Nat.mod d1 0x100000000) 0x100000000)
  let c := fBlaMka c d
  let b1 := Nat.xor b c
  let b := Nat.add (Nat.div b1 0x1000000) (Nat.mul (Nat.mod b1 0x1000000) 0x10000000000)
  let a := fBlaMka a b
  let d1 := Nat.xor d a
  let d := Nat.add (Nat.div d1 0x10000) (Nat.mul (Nat.mod d1 0x10000) 0x1000000000000)
  let c := fBlaMka c d
  let b1 := Nat.xor b c
  let b := Nat.add (Nat.div b1 0x8000000000000000) (Nat.mul (Nat.mod b1 0x8000000000000000) 2)
  ⟨a, b, c, d⟩

/-- Argon2 BLAKE2b-based permutation `P` on 16 64-bit words (8 16-byte registers, RFC 9106
Section 3.6, Figure 18). -/
@[expose] def blake2bRoundP (r : Row16) : Row16 :=
  let q0 := gb r.w0 r.w4 r.w8 r.w12
  let q1 := gb r.w1 r.w5 r.w9 r.w13
  let q2 := gb r.w2 r.w6 r.w10 r.w14
  let q3 := gb r.w3 r.w7 r.w11 r.w15
  let d0 := gb q0.a q1.b q2.c q3.d
  let d1 := gb q1.a q2.b q3.c q0.d
  let d2 := gb q2.a q3.b q0.c q1.d
  let d3 := gb q3.a q0.b q1.c q2.d
  ⟨d0.a, d1.a, d2.a, d3.a, d3.b, d0.b, d1.b, d2.b,
   d2.c, d3.c, d0.c, d1.c, d1.d, d2.d, d3.d, d0.d⟩

/-- Argon2 compression function `G(X, Y) = R ⊕ Z` (RFC 9106 Section 3.5, Figures 15–16):
computes `R = X ⊕ Y`, applies `P` to all 8 rows to get `Q`, applies `P` to all 8 columns of
16-byte registers to get `Z`, and returns `Z ⊕ R`. -/
@[expose] def compressG (x y : Block) : Block :=
  let r := blockXor x y
  let q0 := blake2bRoundP r.r0
  let q1 := blake2bRoundP r.r1
  let q2 := blake2bRoundP r.r2
  let q3 := blake2bRoundP r.r3
  let q4 := blake2bRoundP r.r4
  let q5 := blake2bRoundP r.r5
  let q6 := blake2bRoundP r.r6
  let q7 := blake2bRoundP r.r7
  let c0 := blake2bRoundP
    ⟨q0.w0, q0.w1, q1.w0, q1.w1, q2.w0, q2.w1, q3.w0, q3.w1,
     q4.w0, q4.w1, q5.w0, q5.w1, q6.w0, q6.w1, q7.w0, q7.w1⟩
  let c1 := blake2bRoundP
    ⟨q0.w2, q0.w3, q1.w2, q1.w3, q2.w2, q2.w3, q3.w2, q3.w3,
     q4.w2, q4.w3, q5.w2, q5.w3, q6.w2, q6.w3, q7.w2, q7.w3⟩
  let c2 := blake2bRoundP
    ⟨q0.w4, q0.w5, q1.w4, q1.w5, q2.w4, q2.w5, q3.w4, q3.w5,
     q4.w4, q4.w5, q5.w4, q5.w5, q6.w4, q6.w5, q7.w4, q7.w5⟩
  let c3 := blake2bRoundP
    ⟨q0.w6, q0.w7, q1.w6, q1.w7, q2.w6, q2.w7, q3.w6, q3.w7,
     q4.w6, q4.w7, q5.w6, q5.w7, q6.w6, q6.w7, q7.w6, q7.w7⟩
  let c4 := blake2bRoundP
    ⟨q0.w8, q0.w9, q1.w8, q1.w9, q2.w8, q2.w9, q3.w8, q3.w9,
     q4.w8, q4.w9, q5.w8, q5.w9, q6.w8, q6.w9, q7.w8, q7.w9⟩
  let c5 := blake2bRoundP
    ⟨q0.w10, q0.w11, q1.w10, q1.w11, q2.w10, q2.w11, q3.w10, q3.w11,
     q4.w10, q4.w11, q5.w10, q5.w11, q6.w10, q6.w11, q7.w10, q7.w11⟩
  let c6 := blake2bRoundP
    ⟨q0.w12, q0.w13, q1.w12, q1.w13, q2.w12, q2.w13, q3.w12, q3.w13,
     q4.w12, q4.w13, q5.w12, q5.w13, q6.w12, q6.w13, q7.w12, q7.w13⟩
  let c7 := blake2bRoundP
    ⟨q0.w14, q0.w15, q1.w14, q1.w15, q2.w14, q2.w15, q3.w14, q3.w15,
     q4.w14, q4.w15, q5.w14, q5.w15, q6.w14, q6.w15, q7.w14, q7.w15⟩
  let z : Block :=
    ⟨⟨c0.w0, c0.w1, c1.w0, c1.w1, c2.w0, c2.w1, c3.w0, c3.w1,
      c4.w0, c4.w1, c5.w0, c5.w1, c6.w0, c6.w1, c7.w0, c7.w1⟩,
     ⟨c0.w2, c0.w3, c1.w2, c1.w3, c2.w2, c2.w3, c3.w2, c3.w3,
      c4.w2, c4.w3, c5.w2, c5.w3, c6.w2, c6.w3, c7.w2, c7.w3⟩,
     ⟨c0.w4, c0.w5, c1.w4, c1.w5, c2.w4, c2.w5, c3.w4, c3.w5,
      c4.w4, c4.w5, c5.w4, c5.w5, c6.w4, c6.w5, c7.w4, c7.w5⟩,
     ⟨c0.w6, c0.w7, c1.w6, c1.w7, c2.w6, c2.w7, c3.w6, c3.w7,
      c4.w6, c4.w7, c5.w6, c5.w7, c6.w6, c6.w7, c7.w6, c7.w7⟩,
     ⟨c0.w8, c0.w9, c1.w8, c1.w9, c2.w8, c2.w9, c3.w8, c3.w9,
      c4.w8, c4.w9, c5.w8, c5.w9, c6.w8, c6.w9, c7.w8, c7.w9⟩,
     ⟨c0.w10, c0.w11, c1.w10, c1.w11, c2.w10, c2.w11, c3.w10, c3.w11,
      c4.w10, c4.w11, c5.w10, c5.w11, c6.w10, c6.w11, c7.w10, c7.w11⟩,
     ⟨c0.w12, c0.w13, c1.w12, c1.w13, c2.w12, c2.w13, c3.w12, c3.w13,
      c4.w12, c4.w13, c5.w12, c5.w13, c6.w12, c6.w13, c7.w12, c7.w13⟩,
     ⟨c0.w14, c0.w15, c1.w14, c1.w15, c2.w14, c2.w15, c3.w14, c3.w15,
      c4.w14, c4.w15, c5.w14, c5.w15, c6.w14, c6.w15, c7.w14, c7.w15⟩⟩
  blockXor z r

/-! ### Initial hash `H_0` and lane starting blocks (RFC 9106 Section 3.2) -/

/-- RFC 9106 Section 3.2 Step 1 (Figure 1) 64-byte initial pre-hashing digest `H_0`. -/
@[expose] def initialHash (params : Argon2Params) (input : Argon2Input) : List Byte :=
  let msg :=
    le32Bytes params.lanes ++
    le32Bytes params.tagLen ++
    le32Bytes params.memKiB ++
    le32Bytes params.passes ++
    le32Bytes params.version ++
    le32Bytes params.variant.toNat ++
    le32Bytes input.password.length ++ input.password ++
    le32Bytes input.salt.length ++ input.salt ++
    le32Bytes input.secret.length ++ input.secret ++
    le32Bytes input.associatedData.length ++ input.associatedData
  blake2b 64 [] msg

/-- `initialHash` always produces a 64-byte digest. -/
@[simp, scoped grind =]
theorem initialHash_length (params : Argon2Params) (input : Argon2Input) :
    (initialHash params input).length = 64 :=
  blake2b_length (by decide) [] _

/-- Initial lane block `B[lane][blockIdx] = H'^{1024}(H_0 || LE32(blockIdx) || LE32(lane))`
(RFC 9106 Section 3.2, Figures 3–4, used for `blockIdx ∈ {0, 1}`). -/
@[expose] def initialBlock (h0 : List Byte) (lane blockIdx : ℕ) : Block :=
  Block.ofBytes (hPrime 1024 (h0 ++ le32Bytes blockIdx ++ le32Bytes lane))

/-! ### Reference block indexing (RFC 9106 Section 3.4) -/

/-- A reference block coordinates pair `(lane, col)` in the Argon2 memory matrix `B[lane][col]`. -/
structure RefTarget where
  /-- Referenced lane index `l ∈ [0, p)`. -/
  lane : ℕ
  /-- Referenced column index `z ∈ [0, q)`. -/
  col : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- RFC 9106 Section 3.4.1.3 selector: returns `true` iff segment `(pass, slice)` uses
data-independent addressing (`Argon2i` everywhere, or `Argon2id` on pass `0`,
slices `0` and `1`). -/
@[expose] def isDataIndependent (variant : Argon2Type) (pass slice : ℕ) : Bool :=
  variant == .argon2i || (variant == .argon2id && pass == 0 && slice < 2)

/-- `Argon2i` uses data-independent addressing in every pass and slice. -/
@[simp, scoped grind =]
theorem isDataIndependent_argon2i (pass slice : ℕ) :
    isDataIndependent .argon2i pass slice = true := rfl

/-- `Argon2d` never uses data-independent addressing. -/
@[simp, scoped grind =]
theorem isDataIndependent_argon2d (pass slice : ℕ) :
    isDataIndependent .argon2d pass slice = false := rfl

/-- `Argon2id` uses data-independent addressing on pass `0`, slices `0` and `1`. -/
@[simp, scoped grind =]
theorem isDataIndependent_argon2id_firstHalf {slice : ℕ} (hs : slice < 2) :
    isDataIndependent .argon2id 0 slice = true := by
  simp [isDataIndependent, hs]

/-- `Argon2id` uses data-dependent addressing on pass `0` for `slice ≥ 2` and on all
passes `≥ 1`. -/
@[simp, scoped grind =]
theorem isDataIndependent_argon2id_secondHalf {pass slice : ℕ} (h : 0 < pass ∨ 2 ≤ slice) :
    isDataIndependent .argon2id pass slice = false := by
  rcases h with hp | hs
  · have hp0 : (pass == 0) = false := beq_false_of_ne (by omega)
    simp [isDataIndependent, hp0]
  · have hs2 : decide (slice < 2) = false := decide_eq_false (by omega)
    simp [isDataIndependent, hs2]

/-- Reference area size `|W|` from RFC 9106 Section 3.4.2. -/
@[expose] def refAreaSize (params : Argon2Params) (pass slice : ℕ) (sameLane : Bool)
    (idx : ℕ) : ℕ :=
  let q := params.laneLength
  let seg := params.segmentLength
  if pass == 0 then
    if slice == 0 then
      idx - 1
    else if sameLane then
      slice * seg + idx - 1
    else
      slice * seg - (if idx == 0 then 1 else 0)
  else
    if sameLane then
      q - seg + idx - 1
    else
      q - seg - (if idx == 0 then 1 else 0)

/-- Starting column index in lane `l` of the oldest eligible finished segment (RFC 9106 Section
3.4.2). -/
@[expose] def refStartPos (params : Argon2Params) (pass slice : ℕ) : ℕ :=
  if pass == 0 then 0
  else if slice == 3 then 0
  else (slice + 1) * params.segmentLength

/-- Map the 32-bit pseudorandom pair `(J_1, J_2)` to reference block coordinates `[l][z]` per
RFC 9106 Section 3.4.2 (Figures 12–13). -/
@[expose] def mapIndices (params : Argon2Params) (pass slice lane idx j1 j2 : ℕ) : RefTarget :=
  let refLane := if pass == 0 && slice == 0 then lane else j2 % params.lanes
  let sameLane := refLane == lane
  let areaSize := refAreaSize params pass slice sameLane idx
  let x := (j1 * j1) / 0x100000000
  let y := (areaSize * x) / 0x100000000
  let zz := areaSize - 1 - y
  let startPos := refStartPos params pass slice
  let z := (startPos + zz) % params.laneLength
  ⟨refLane, z⟩

/-- Input block `Z || LE64(counter) || ZERO(968)` for data-independent address generation (RFC 9106
Section 3.4.1.2, Figure 11). -/
@[expose] def addressInputBlock (params : Argon2Params) (pass lane slice counter : ℕ) : Block :=
  let r0 : Row16 :=
    ⟨pass, lane, slice, params.memoryBlocks, params.passes, params.variant.toNat, counter,
     0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  ⟨r0, Row16.zero, Row16.zero, Row16.zero, Row16.zero, Row16.zero, Row16.zero, Row16.zero⟩

/-- Data-independent address block `G(ZERO(1024), G(ZERO(1024), Z || LE64(counter) || ZERO(968)))`
(RFC 9106 Section 3.4.1.2). -/
@[expose] def nextAddresses (params : Argon2Params) (pass lane slice counter : ℕ) : Block :=
  compressG Block.zero (compressG Block.zero (addressInputBlock params pass lane slice counter))

/-- The 64-bit word `X = X_1 || X_2` generated by `Argon2i` addressing for `(pass, slice, lane,
idx)` (RFC 9106 Section 3.4.1.2). -/
@[expose] def dataIndependentWord (params : Argon2Params) (pass slice lane idx : ℕ) : ℕ :=
  (nextAddresses params pass lane slice (idx / 128 + 1)).getWordNat (idx % 128)

/-- Pure data-independent reference block target `(l, z)` for `(pass, slice, lane, idx)`
(RFC 9106 Sections 3.4.1.2 & 3.4.2). Depends solely on `params` and the step coordinates. -/
@[expose] def dataIndependentRefTarget (params : Argon2Params) (pass slice lane idx : ℕ) :
    RefTarget :=
  let w := dataIndependentWord params pass slice lane idx
  mapIndices params pass slice lane idx (w % 0x100000000) (w / 0x100000000)

/-- Data-dependent reference block target `(l, z)` extracted from `B[lane][prev]` (RFC 9106
Sections 3.4.1.1 & 3.4.2). -/
@[expose] def dataDependentRefTarget (params : Argon2Params) (pass slice lane idx : ℕ)
    (prevBlock : Block) : RefTarget :=
  let w := prevBlock.r0.w0
  mapIndices params pass slice lane idx (w % 0x100000000) (w / 0x100000000)

/-- Unified reference block target selector at step `(pass, slice, lane, idx)` given `prevBlock`. -/
@[expose] def stepRefTarget (params : Argon2Params) (pass slice lane idx : ℕ)
    (prevBlock : Block) : RefTarget :=
  if isDataIndependent params.variant pass slice then
    dataIndependentRefTarget params pass slice lane idx
  else
    dataDependentRefTarget params pass slice lane idx prevBlock

/-- Whenever `isDataIndependent` holds, `stepRefTarget` ignores `prevBlock` and reduces to
`dataIndependentRefTarget`. -/
@[simp, scoped grind =]
theorem stepRefTarget_of_isDataIndependent {params : Argon2Params} {pass slice lane idx : ℕ}
    (h : isDataIndependent params.variant pass slice = true) (prevBlock : Block) :
    stepRefTarget params pass slice lane idx prevBlock =
      dataIndependentRefTarget params pass slice lane idx := by
  simp [stepRefTarget, h]

/-- Whenever `isDataIndependent` is false, `stepRefTarget` reduces to `dataDependentRefTarget`. -/
@[simp, scoped grind =]
theorem stepRefTarget_of_not_isDataIndependent {params : Argon2Params} {pass slice lane idx : ℕ}
    (h : isDataIndependent params.variant pass slice = false) (prevBlock : Block) :
    stepRefTarget params pass slice lane idx prevBlock =
      dataDependentRefTarget params pass slice lane idx prevBlock := by
  simp [stepRefTarget, h]

/-- Starting `idx` within a segment: `2` on `(pass = 0, slice = 0)` (since `B[i][0]` and `B[i][1]`
are pre-filled by `H'_{1024}`), and `0` on all other segments. -/
@[expose] def segmentStartIdx (pass slice : ℕ) : ℕ :=
  if pass == 0 && slice == 0 then 2 else 0

/-- Previous column index in the same lane (`(j - 1) mod q`). -/
@[expose] def prevCol (laneLen j : ℕ) : ℕ :=
  if j == 0 then laneLen - 1 else j - 1

/-! ### Causality and bounds of RFC 9106 reference block indexing -/

/-- Under valid parameters, `refAreaSize` is strictly positive and stays strictly within the
eligible causal window. -/
private theorem refAreaSize_pos_and_le {params : Argon2Params} (hval : params.Valid)
    {pass slice idx : ℕ} (hstart : segmentStartIdx pass slice ≤ idx) (sameLane : Bool)
    (h0 : pass = 0 → slice = 0 → sameLane = true) :
    1 ≤ refAreaSize params pass slice sameLane idx ∧
    (pass = 0 →
      (if sameLane then
        refAreaSize params pass slice sameLane idx ≤ slice * params.segmentLength + idx
       else
        refAreaSize params pass slice sameLane idx ≤ slice * params.segmentLength)) ∧
    (0 < pass →
      (if sameLane then
        refAreaSize params pass slice sameLane idx ≤ 3 * params.segmentLength + idx
       else
        refAreaSize params pass slice sameLane idx ≤ 3 * params.segmentLength)) := by
  have hp := hval.lanes_pos
  have hseg := hval.two_le_segmentLength
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hp
  unfold refAreaSize segmentStartIdx at *
  by_cases hp0 : pass = 0
  · subst hp0
    by_cases hs0 : slice = 0
    · subst hs0
      have hsl : sameLane = true := h0 rfl rfl
      subst hsl
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hstart ⊢
      omega
    · have hmul : params.segmentLength ≤ slice * params.segmentLength := by
        simpa using Nat.mul_le_mul_right params.segmentLength (show 1 ≤ slice by omega)
      simp only [beq_self_eq_true, beq_iff_eq, hs0, ↓reduceIte] at hstart ⊢
      cases sameLane
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · simp only [↓reduceIte]
        omega
  · simp only [beq_iff_eq, hp0, ↓reduceIte, hq]
    refine ⟨?_, False.elim, fun _ => ?_⟩
    · cases sameLane <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · split_ifs <;> omega
      · omega
    · cases sameLane <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · split_ifs <;> omega
      · omega

/-- The non-uniform mapping `zz` stays strictly below `areaSize` whenever `1 ≤ areaSize`. -/
private theorem zz_lt_areaSize {areaSize j1 : ℕ} (hpos : 1 ≤ areaSize) :
    areaSize - 1 - (areaSize * ((j1 * j1) / 0x100000000)) / 0x100000000 < areaSize := by
  omega

/-- Every reference block produced by `mapIndices` lies within `[0, p) × [0, q)`. -/
theorem mapIndices_bounds {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx j1 j2 : ℕ} (hl : lane < params.lanes) :
    (mapIndices params pass slice lane idx j1 j2).lane < params.lanes ∧
    (mapIndices params pass slice lane idx j1 j2).col < params.laneLength := by
  have hp := hval.lanes_pos
  have hq : 0 < params.laneLength := by have := hval.eight_le_laneLength; omega
  unfold mapIndices
  constructor
  · split_ifs
    · exact hl
    · exact Nat.mod_lt j2 hp
  · exact Nat.mod_lt _ hq

/-- Pass-0 causality of `mapIndices`: every reference block lies in an earlier slice, or in the
same lane and current slice at a strictly earlier offset. -/
theorem mapIndices_causal_pass0 {params : Argon2Params} (hval : params.Valid)
    {slice lane idx j1 j2 : ℕ} (hs : slice < 4)
    (hidx : idx < params.segmentLength) (hstart : segmentStartIdx 0 slice ≤ idx) :
    let tgt := mapIndices params 0 slice lane idx j1 j2
    tgt.col / params.segmentLength < slice ∨
      (tgt.col / params.segmentLength = slice ∧ tgt.lane = lane ∧
        tgt.col % params.segmentLength < idx) := by
  have hp := hval.lanes_pos
  have hseg : 0 < params.segmentLength :=
    Nat.lt_of_lt_of_le (by decide) hval.two_le_segmentLength
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hp
  have hs3 : slice * params.segmentLength ≤ 3 * params.segmentLength :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [mapIndices]
  set refLane := if (0 == 0 && slice == 0) then lane else j2 % params.lanes
  set sameLane := (refLane == lane)
  set areaSize := refAreaSize params 0 slice sameLane idx
  set zz := areaSize - 1 - (areaSize * ((j1 * j1) / 0x100000000)) / 0x100000000
  have harea := refAreaSize_pos_and_le hval hstart sameLane (by
    intro _ hs0; subst hs0; simp [sameLane, refLane])
  have hzz : zz < areaSize := zz_lt_areaSize harea.1
  have hsp : refStartPos params 0 slice = 0 := rfl
  rw [hsp, Nat.zero_add]
  have hbound := harea.2.1 rfl
  cases hsl : sameLane with
  | true =>
    have hrl : refLane = lane := by simpa [sameLane] using hsl
    simp only [hsl, ↓reduceIte] at hbound
    have hlt_j : zz < slice * params.segmentLength + idx := by
      have h1 : areaSize ≤ slice * params.segmentLength + idx := by
        simpa [areaSize, hsl] using hbound
      omega
    have hlt_q : zz < params.laneLength := by omega
    rw [Nat.mod_eq_of_lt hlt_q]
    have hdiv : zz / params.segmentLength ≤ slice := by
      have : zz < (slice + 1) * params.segmentLength := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hseg).2 (by simpa [Nat.mul_comm] using this))
    rcases lt_or_eq_of_le hdiv with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, hrl, ?_⟩
      have hdm := Nat.div_add_mod zz params.segmentLength
      rw [heq, Nat.mul_comm] at hdm
      omega
  | false =>
    simp only [hsl, Bool.false_eq_true, ↓reduceIte] at hbound
    have hlt_s : zz < slice * params.segmentLength := by
      have h1 : areaSize ≤ slice * params.segmentLength := by simpa [areaSize, hsl] using hbound
      omega
    have hlt_q : zz < params.laneLength := by omega
    rw [Nat.mod_eq_of_lt hlt_q]
    exact Or.inl ((Nat.div_lt_iff_lt_mul hseg).2 (by simpa [Nat.mul_comm] using hlt_s))

/-- Helper: if `((slice + 1) * seg + zz) % (4 * seg)` lands in `slice < 3` with `zz < 4 * seg`,
the modular reduction must wrap around `4 * seg` once. -/
private theorem wrap_mod_eq_sub_of_div_eq {seg slice zz : ℕ} (hseg : 0 < seg)
    (hs : slice < 3) (hzz : zz < 4 * seg)
    (hdiv : ((slice + 1) * seg + zz) % (4 * seg) / seg = slice) :
    4 * seg ≤ (slice + 1) * seg + zz ∧
      ((slice + 1) * seg + zz) % (4 * seg) = (slice + 1) * seg + zz - 4 * seg := by
  have hsp_le : (slice + 1) * seg ≤ 3 * seg := Nat.mul_le_mul_right _ (by omega)
  by_cases hwrap : (slice + 1) * seg + zz < 4 * seg
  · rw [Nat.mod_eq_of_lt hwrap] at hdiv
    have hge : slice + 1 ≤ ((slice + 1) * seg + zz) / seg :=
      (Nat.le_div_iff_mul_le hseg).2 (by omega)
    omega
  · exact ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩

/-- Later-pass (`pass > 0`) causality of `mapIndices`: whenever a reference block lands in the
current slice, it must lie in the same lane at a strictly earlier offset. -/
theorem mapIndices_causal_pass_pos {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx j1 j2 : ℕ} (hppos : 0 < pass) (hs : slice < 4)
    (hidx : idx < params.segmentLength) :
    let tgt := mapIndices params pass slice lane idx j1 j2
    tgt.col / params.segmentLength = slice →
      tgt.lane = lane ∧ tgt.col % params.segmentLength < idx := by
  have hseg : 0 < params.segmentLength :=
    Nat.lt_of_lt_of_le (by decide) hval.two_le_segmentLength
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hp0 : (pass == 0) = false := beq_false_of_ne (by omega)
  dsimp only [mapIndices]
  set refLane := if (pass == 0 && slice == 0) then lane else j2 % params.lanes
  set sameLane := (refLane == lane)
  set areaSize := refAreaSize params pass slice sameLane idx
  set zz := areaSize - 1 - (areaSize * ((j1 * j1) / 0x100000000)) / 0x100000000
  have harea := refAreaSize_pos_and_le hval (pass := pass) (slice := slice) (idx := idx)
    (by simp [segmentStartIdx, hp0]) sameLane (fun hp0' => by omega)
  have hzz : zz < areaSize := zz_lt_areaSize harea.1
  have hbound := harea.2.2 hppos
  have hsp : refStartPos params pass slice =
      if slice = 3 then 0 else (slice + 1) * params.segmentLength := by
    simp [refStartPos, hp0]
  have hadd : (slice + 1) * params.segmentLength =
      slice * params.segmentLength + params.segmentLength := by
    rw [Nat.add_mul, Nat.one_mul]
  intro heqSlice
  rw [hsp] at heqSlice ⊢
  cases hsl : sameLane with
  | true =>
    have hrl : refLane = lane := by simpa [sameLane] using hsl
    simp only [hsl, ↓reduceIte] at hbound
    have hzz_lt : zz < 3 * params.segmentLength + idx :=
      Nat.lt_of_lt_of_le hzz (by simpa [areaSize, hsl] using hbound)
    refine ⟨hrl, ?_⟩
    split_ifs at heqSlice ⊢ with hs3eq
    · subst hs3eq
      rw [Nat.zero_add, Nat.mod_eq_of_lt (show zz < params.laneLength by omega)] at heqSlice ⊢
      have hdm := Nat.div_add_mod zz params.segmentLength
      rw [heqSlice, Nat.mul_comm] at hdm
      omega
    · obtain ⟨hge4, hmod⟩ := wrap_mod_eq_sub_of_div_eq hseg (by omega) (by omega) (hq ▸ heqSlice)
      rw [hq, hmod] at heqSlice ⊢
      have hdm := Nat.div_add_mod
        ((slice + 1) * params.segmentLength + zz - 4 * params.segmentLength) params.segmentLength
      rw [heqSlice, Nat.mul_comm] at hdm
      omega
  | false =>
    simp only [hsl, Bool.false_eq_true, ↓reduceIte] at hbound
    have hzz_lt : zz < 3 * params.segmentLength :=
      Nat.lt_of_lt_of_le hzz (by simpa [areaSize, hsl] using hbound)
    exfalso
    split_ifs at heqSlice with hs3eq
    · subst hs3eq
      rw [Nat.zero_add, Nat.mod_eq_of_lt (show zz < params.laneLength by omega)] at heqSlice
      have hlt3 : zz / params.segmentLength < 3 :=
        (Nat.div_lt_iff_lt_mul hseg).2 (by simpa [Nat.mul_comm] using hzz_lt)
      omega
    · obtain ⟨hge4, hmod⟩ := wrap_mod_eq_sub_of_div_eq hseg (by omega) (by omega) (hq ▸ heqSlice)
      rw [hq, hmod] at heqSlice
      have hlt_s : (slice + 1) * params.segmentLength + zz - 4 * params.segmentLength <
          slice * params.segmentLength := by omega
      have hdiv_lt : ((slice + 1) * params.segmentLength + zz - 4 * params.segmentLength) /
          params.segmentLength < slice :=
        (Nat.div_lt_iff_lt_mul hseg).2 (by simpa [Nat.mul_comm] using hlt_s)
      omega

/-- RFC 9106 reference causality: every reference block produced by `mapIndices` strictly precedes
`(pass, slice, lane, idx)` in slicewise topological order. -/
theorem mapIndices_causal {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx j1 j2 : ℕ} (hs : slice < 4)
    (hidx : idx < params.segmentLength) (hstart : segmentStartIdx pass slice ≤ idx) :
    let tgt := mapIndices params pass slice lane idx j1 j2
    (pass = 0 →
      tgt.col / params.segmentLength < slice ∨
        (tgt.col / params.segmentLength = slice ∧ tgt.lane = lane ∧
          tgt.col % params.segmentLength < idx)) ∧
    (0 < pass →
      tgt.col / params.segmentLength = slice →
        tgt.lane = lane ∧ tgt.col % params.segmentLength < idx) :=
  ⟨fun hp0 => hp0 ▸ mapIndices_causal_pass0 hval hs hidx (hp0 ▸ hstart),
   fun hppos => mapIndices_causal_pass_pos hval hppos hs hidx⟩

/-! ### Memory-filling pass loop and finalization (RFC 9106 Section 3.2) -/

/-- Argon2 memory matrix `B[lane][col]` stored as a list of `p` lanes, each a list of `q` blocks. -/
abbrev Memory := List (List Block)

/-- Read `B[lane][col]` from `mem` (defaulting to `Block.zero` out of bounds). -/
@[expose] def getBlock (mem : Memory) (lane col : ℕ) : Block :=
  (mem.getD lane []).getD col Block.zero

/-- Update `B[lane][col] := blk` in `mem`. -/
@[expose] def setBlock (mem : Memory) (lane col : ℕ) (blk : Block) : Memory :=
  mem.set lane ((mem.getD lane []).set col blk)

/-- Initialize the `p × q` memory matrix with `B[i][0]` and `B[i][1]` filled by `H'^{1024}`
(RFC 9106 Section 3.2, Steps 2–4). -/
@[expose] def initMemory (params : Argon2Params) (input : Argon2Input) : Memory :=
  let h0 := initialHash params input
  let q := params.laneLength
  List.ofFn (n := params.lanes) fun i =>
    let b0 := initialBlock h0 i.val 0
    let b1 := initialBlock h0 i.val 1
    b0 :: b1 :: List.replicate (q - 2) Block.zero

/-- Cached data-independent address state carried across a segment to compute each 128-word
address block once per 128 indices rather than once per index. -/
structure AddrCache where
  /-- Current 1-indexed counter (`0` means uninitialized). -/
  counter : ℕ
  /-- Cached address block for `counter`. -/
  block : Block
  deriving DecidableEq, Repr, Inhabited

/-- Step through `rem` indices starting from `idx` in segment `(pass, slice, lane)`. -/
@[expose] def fillSegmentLoop (params : Argon2Params) (pass slice lane : ℕ) :
    ℕ → ℕ → Memory → AddrCache → Memory
  | 0, _, mem, _ => mem
  | rem + 1, idx, mem, cache =>
      let j := slice * params.segmentLength + idx
      let pCol := prevCol params.laneLength j
      let prevBlk := getBlock mem lane pCol
      let (tgt, nextCache) :=
        if isDataIndependent params.variant pass slice then
          let need := idx / 128 + 1
          let (c', blk') :=
            if cache.counter == need then (cache.counter, cache.block)
            else (need, nextAddresses params pass lane slice need)
          let w := blk'.getWordNat (idx % 128)
          (mapIndices params pass slice lane idx (w % 0x100000000) (w / 0x100000000), ⟨c', blk'⟩)
        else
          (dataDependentRefTarget params pass slice lane idx prevBlk, cache)
      let refBlk := getBlock mem tgt.lane tgt.col
      let compressed := compressG prevBlk refBlk
      let newBlk := if pass == 0 then compressed else blockXor (getBlock mem lane j) compressed
      fillSegmentLoop params pass slice lane rem (idx + 1) (setBlock mem lane j newBlk) nextCache

/-- Fill one segment `(pass, slice, lane)` of memory (RFC 9106 Section 3.2 Steps 5–6). -/
@[expose] def fillSegment (params : Argon2Params) (pass slice lane : ℕ) (mem : Memory) : Memory :=
  let startIdx := segmentStartIdx pass slice
  let count := params.segmentLength - startIdx
  fillSegmentLoop params pass slice lane count startIdx mem ⟨0, Block.zero⟩

/-- Fill all `p` lanes of slice `slice` in pass `pass`. -/
@[expose] def fillSliceLoop (params : Argon2Params) (pass slice : ℕ) :
    ℕ → ℕ → Memory → Memory
  | 0, _, mem => mem
  | rem + 1, lane, mem =>
      fillSliceLoop params pass slice rem (lane + 1) (fillSegment params pass slice lane mem)

/-- Execute all 4 slices of pass `pass`. -/
@[expose] def fillPass (params : Argon2Params) (pass : ℕ) (mem : Memory) : Memory :=
  let mem := fillSliceLoop params pass 0 params.lanes 0 mem
  let mem := fillSliceLoop params pass 1 params.lanes 0 mem
  let mem := fillSliceLoop params pass 2 params.lanes 0 mem
  fillSliceLoop params pass 3 params.lanes 0 mem

/-- Execute all `t` passes over memory starting from `initMemory`. -/
@[expose] def fillPassesLoop (params : Argon2Params) : ℕ → ℕ → Memory → Memory
  | 0, _, mem => mem
  | rem + 1, pass, mem =>
      fillPassesLoop params rem (pass + 1) (fillPass params pass mem)

/-- Compute the final memory matrix after all `params.passes` passes. -/
@[expose] def fillMemory (params : Argon2Params) (input : Argon2Input) : Memory :=
  fillPassesLoop params params.passes 0 (initMemory params input)

/-- Accumulate the XOR of the last column `B[lane][lastCol]` across `rem` remaining lanes. -/
@[expose] def finalBlockLoop (mem : Memory) (lastCol : ℕ) : ℕ → ℕ → Block → Block
  | 0, _, acc => acc
  | rem + 1, lane, acc =>
      finalBlockLoop mem lastCol rem (lane + 1) (blockXor acc (getBlock mem lane lastCol))

/-- Compute finalization block `C = B[0][q-1] ⊕ … ⊕ B[p-1][q-1]` (RFC 9106 Section 3.2 Step 7,
Figure 7). -/
@[expose] def finalBlock (params : Argon2Params) (mem : Memory) : Block :=
  finalBlockLoop mem (params.laneLength - 1) params.lanes 0 Block.zero

/-- Complete RFC 9106 Argon2 function (`Argon2d`, `Argon2i`, `Argon2id`) returning the `tagLen`-byte
tag `H'^T(C)` (RFC 9106 Section 3.2, Steps 1–8). -/
@[expose] def argon2 (params : Argon2Params) (input : Argon2Input) : List Byte :=
  let mem := fillMemory params input
  let c := finalBlock params mem
  hPrime params.tagLen c.toBytes

/-- The Argon2 output tag always has exact length `params.tagLen`. -/
@[simp, scoped grind =]
theorem argon2_length (params : Argon2Params) (input : Argon2Input) :
    (argon2 params input).length = params.tagLen :=
  hPrime_length params.tagLen _

/-! ### Memory-access traces and data-independence / hybrid theorems -/

/-- One recorded memory-access reference event during Argon2 filling. -/
structure AccessEvent where
  /-- Pass index `r`. -/
  pass : ℕ
  /-- Slice index `sl ∈ {0, 1, 2, 3}`. -/
  slice : ℕ
  /-- Current lane index `i`. -/
  lane : ℕ
  /-- Offset within the current segment `idx`. -/
  idx : ℕ
  /-- Referenced block coordinates `(l, z)`. -/
  target : RefTarget
  deriving DecidableEq, Repr, Inhabited

/-- Segment loop returning both updated memory and the exact list of `AccessEvent`s performed. -/
@[expose] def traceSegmentLoop (params : Argon2Params) (pass slice lane : ℕ) :
    ℕ → ℕ → Memory → Memory × List AccessEvent
  | 0, _, mem => (mem, [])
  | rem + 1, idx, mem =>
      let j := slice * params.segmentLength + idx
      let pCol := prevCol params.laneLength j
      let prevBlk := getBlock mem lane pCol
      let tgt := stepRefTarget params pass slice lane idx prevBlk
      let refBlk := getBlock mem tgt.lane tgt.col
      let compressed := compressG prevBlk refBlk
      let newBlk := if pass == 0 then compressed else blockXor (getBlock mem lane j) compressed
      let (mem', evs) := traceSegmentLoop params pass slice lane rem (idx + 1)
        (setBlock mem lane j newBlk)
      (mem', ⟨pass, slice, lane, idx, tgt⟩ :: evs)

/-- Pure parameter-only segment access trace using `dataIndependentRefTarget`. -/
@[expose] def dataIndependentSegmentTrace (params : Argon2Params) (pass slice lane : ℕ) :
    ℕ → ℕ → List AccessEvent
  | 0, _ => []
  | rem + 1, idx =>
      ⟨pass, slice, lane, idx, dataIndependentRefTarget params pass slice lane idx⟩ ::
        dataIndependentSegmentTrace params pass slice lane rem (idx + 1)

/-- Trace one segment `(pass, slice, lane)`. -/
@[expose] def traceSegment (params : Argon2Params) (pass slice lane : ℕ) (mem : Memory) :
    Memory × List AccessEvent :=
  let startIdx := segmentStartIdx pass slice
  traceSegmentLoop params pass slice lane (params.segmentLength - startIdx) startIdx mem

/-- Trace all lanes in one slice. -/
@[expose] def traceSliceLoop (params : Argon2Params) (pass slice : ℕ) :
    ℕ → ℕ → Memory → Memory × List AccessEvent
  | 0, _, mem => (mem, [])
  | rem + 1, lane, mem =>
      let (mem1, evs1) := traceSegment params pass slice lane mem
      let (mem2, evs2) := traceSliceLoop params pass slice rem (lane + 1) mem1
      (mem2, evs1 ++ evs2)

/-- Pure parameter-only slice access trace. -/
@[expose] def dataIndependentSliceTrace (params : Argon2Params) (pass slice : ℕ) :
    ℕ → ℕ → List AccessEvent
  | 0, _ => []
  | rem + 1, lane =>
      let startIdx := segmentStartIdx pass slice
      dataIndependentSegmentTrace params pass slice lane
          (params.segmentLength - startIdx) startIdx ++
        dataIndependentSliceTrace params pass slice rem (lane + 1)

/-- Trace all 4 slices of one pass. -/
@[expose] def tracePass (params : Argon2Params) (pass : ℕ) (mem : Memory) :
    Memory × List AccessEvent :=
  let (mem, e0) := traceSliceLoop params pass 0 params.lanes 0 mem
  let (mem, e1) := traceSliceLoop params pass 1 params.lanes 0 mem
  let (mem, e2) := traceSliceLoop params pass 2 params.lanes 0 mem
  let (mem, e3) := traceSliceLoop params pass 3 params.lanes 0 mem
  (mem, e0 ++ e1 ++ e2 ++ e3)

/-- Pure parameter-only pass access trace. -/
@[expose] def dataIndependentPassTrace (params : Argon2Params) (pass : ℕ) : List AccessEvent :=
  dataIndependentSliceTrace params pass 0 params.lanes 0 ++
  dataIndependentSliceTrace params pass 1 params.lanes 0 ++
  dataIndependentSliceTrace params pass 2 params.lanes 0 ++
  dataIndependentSliceTrace params pass 3 params.lanes 0

/-- Trace `rem` passes starting at `pass`. -/
@[expose] def tracePassesLoop (params : Argon2Params) :
    ℕ → ℕ → Memory → Memory × List AccessEvent
  | 0, _, mem => (mem, [])
  | rem + 1, pass, mem =>
      let (mem1, e1) := tracePass params pass mem
      let (mem2, e2) := tracePassesLoop params rem (pass + 1) mem1
      (mem2, e1 ++ e2)

/-- Pure parameter-only trace across `rem` passes starting at `pass`. -/
@[expose] def dataIndependentPassesTrace (params : Argon2Params) : ℕ → ℕ → List AccessEvent
  | 0, _ => []
  | rem + 1, pass =>
      dataIndependentPassTrace params pass ++ dataIndependentPassesTrace params rem (pass + 1)

/-- The complete sequence of memory-access reference events performed during
`argon2 params input`. -/
@[expose] def argon2AccessTrace (params : Argon2Params) (input : Argon2Input) :
    List AccessEvent :=
  (tracePassesLoop params params.passes 0 (initMemory params input)).2

/-- Pure parameter-only data-independent memory-access trace for `params`. -/
@[expose] def argon2DataIndependentTrace (params : Argon2Params) : List AccessEvent :=
  dataIndependentPassesTrace params params.passes 0

/-- The cached segment loop `fillSegmentLoop` computes the exact same final memory state as the
specification loop `traceSegmentLoop`. -/
private theorem fillSegmentLoop_eq_traceSegmentLoop (params : Argon2Params) (pass slice lane : ℕ)
    (rem idx : ℕ) (mem : Memory) (cache : AddrCache)
    (hcache : cache.counter = 0 ∨
      cache.block = nextAddresses params pass lane slice cache.counter) :
    fillSegmentLoop params pass slice lane rem idx mem cache =
      (traceSegmentLoop params pass slice lane rem idx mem).1 := by
  induction rem generalizing idx mem cache with
  | zero => rfl
  | succ rem ih =>
    unfold fillSegmentLoop traceSegmentLoop
    by_cases hind : isDataIndependent params.variant pass slice = true
    · simp only [hind, ↓reduceIte, stepRefTarget]
      by_cases hhit : cache.counter = idx / 128 + 1
      · have hne0 : cache.counter ≠ 0 := by omega
        have hblk : cache.block = nextAddresses params pass lane slice (idx / 128 + 1) := by
          rcases hcache with h0 | hb
          · exact absurd h0 hne0
          · rwa [hhit] at hb
        simp only [hhit, beq_self_eq_true, ↓reduceIte, hblk]
        exact ih (idx + 1) _ ⟨idx / 128 + 1, nextAddresses params pass lane slice (idx / 128 + 1)⟩
          (Or.inr rfl)
      · simp only [beq_iff_eq, hhit, ↓reduceIte]
        exact ih (idx + 1) _ ⟨idx / 128 + 1, nextAddresses params pass lane slice (idx / 128 + 1)⟩
          (Or.inr rfl)
    · have hf : isDataIndependent params.variant pass slice = false :=
        Bool.eq_false_iff.2 hind
      simp only [hf, Bool.false_eq_true, ↓reduceIte, stepRefTarget]
      exact ih (idx + 1) _ cache hcache

/-- `fillSegment` computes the exact same memory state as `traceSegment`. -/
private theorem fillSegment_eq_traceSegment (params : Argon2Params) (pass slice lane : ℕ)
    (mem : Memory) :
    fillSegment params pass slice lane mem = (traceSegment params pass slice lane mem).1 :=
  fillSegmentLoop_eq_traceSegmentLoop params pass slice lane _ _ mem ⟨0, Block.zero⟩ (Or.inl rfl)

private theorem fillSliceLoop_eq_traceSliceLoop (params : Argon2Params) (pass slice : ℕ)
    (rem lane : ℕ) (mem : Memory) :
    fillSliceLoop params pass slice rem lane mem =
      (traceSliceLoop params pass slice rem lane mem).1 := by
  induction rem generalizing lane mem with
  | zero => rfl
  | succ rem ih =>
    simp only [fillSliceLoop, traceSliceLoop, fillSegment_eq_traceSegment]
    exact ih (lane + 1) _

private theorem fillPass_eq_tracePass (params : Argon2Params) (pass : ℕ) (mem : Memory) :
    fillPass params pass mem = (tracePass params pass mem).1 := by
  simp only [fillPass, tracePass, fillSliceLoop_eq_traceSliceLoop]

private theorem fillPassesLoop_eq_tracePassesLoop (params : Argon2Params)
    (rem pass : ℕ) (mem : Memory) :
    fillPassesLoop params rem pass mem = (tracePassesLoop params rem pass mem).1 := by
  induction rem generalizing pass mem with
  | zero => rfl
  | succ rem ih =>
    simp only [fillPassesLoop, tracePassesLoop, fillPass_eq_tracePass]
    exact ih (pass + 1) _

/-- `fillMemory` computes the exact same final memory matrix as the traced execution. -/
theorem fillMemory_eq_trace (params : Argon2Params) (input : Argon2Input) :
    fillMemory params input =
      (tracePassesLoop params params.passes 0 (initMemory params input)).1 :=
  fillPassesLoop_eq_tracePassesLoop params params.passes 0 (initMemory params input)

/-- Whenever a segment uses data-independent addressing, its emitted access trace equals the pure
parameter-only `dataIndependentSegmentTrace` regardless of the memory contents `mem`. -/
private theorem traceSegmentLoop_snd_of_isDataIndependent {params : Argon2Params}
    {pass slice lane : ℕ} (h : isDataIndependent params.variant pass slice = true)
    (rem idx : ℕ) (mem : Memory) :
    (traceSegmentLoop params pass slice lane rem idx mem).2 =
      dataIndependentSegmentTrace params pass slice lane rem idx := by
  induction rem generalizing idx mem with
  | zero => rfl
  | succ rem ih =>
    simp only [traceSegmentLoop, dataIndependentSegmentTrace,
      stepRefTarget_of_isDataIndependent h, ih]

/-- Whenever a slice uses data-independent addressing, its emitted access trace equals the pure
parameter-only `dataIndependentSliceTrace` regardless of the memory contents `mem`. -/
private theorem traceSliceLoop_snd_of_isDataIndependent {params : Argon2Params} {pass slice : ℕ}
    (h : isDataIndependent params.variant pass slice = true)
    (rem lane : ℕ) (mem : Memory) :
    (traceSliceLoop params pass slice rem lane mem).2 =
      dataIndependentSliceTrace params pass slice rem lane := by
  induction rem generalizing lane mem with
  | zero => rfl
  | succ rem ih =>
    simp only [traceSliceLoop, traceSegment, dataIndependentSliceTrace,
      traceSegmentLoop_snd_of_isDataIndependent h, ih]

/-- For `Argon2i`, the access trace of any pass equals `dataIndependentPassTrace`, independent of
memory contents. -/
private theorem tracePass_snd_argon2i {params : Argon2Params} (hv : params.variant = .argon2i)
    (pass : ℕ) (mem : Memory) :
    (tracePass params pass mem).2 = dataIndependentPassTrace params pass := by
  have hind : ∀ s, isDataIndependent params.variant pass s = true := by
    intro s; rw [hv]; rfl
  simp only [tracePass, dataIndependentPassTrace,
    traceSliceLoop_snd_of_isDataIndependent (hind 0),
    traceSliceLoop_snd_of_isDataIndependent (hind 1),
    traceSliceLoop_snd_of_isDataIndependent (hind 2),
    traceSliceLoop_snd_of_isDataIndependent (hind 3)]

private theorem tracePassesLoop_snd_argon2i {params : Argon2Params} (hv : params.variant = .argon2i)
    (rem pass : ℕ) (mem : Memory) :
    (tracePassesLoop params rem pass mem).2 = dataIndependentPassesTrace params rem pass := by
  induction rem generalizing pass mem with
  | zero => rfl
  | succ rem ih =>
    simp only [tracePassesLoop, dataIndependentPassesTrace, tracePass_snd_argon2i hv, ih]

/-- **Argon2i Data-Independent Addressing Theorem (RFC 9106 Section 3.4.1.2):**
For `Argon2i`, the complete sequence of memory-access reference pairs `(refLane, refIndex)` across
all passes, slices, lanes, and indices equals the pure parameter-only function
`argon2DataIndependentTrace params`, and is therefore completely independent of the secret password,
salt, secret key, and associated data. -/
theorem argon2i_access_data_independent {params : Argon2Params} (hv : params.variant = .argon2i)
    (input : Argon2Input) :
    argon2AccessTrace params input = argon2DataIndependentTrace params :=
  tracePassesLoop_snd_argon2i hv params.passes 0 (initMemory params input)

/-- Corollary: any two inputs `(P₁, S₁, K₁, X₁)` and `(P₂, S₂, K₂, X₂)` produce identical
memory-access patterns under `Argon2i`. -/
theorem argon2i_accessTrace_eq_of_inputs {params : Argon2Params} (hv : params.variant = .argon2i)
    (inp₁ inp₂ : Argon2Input) :
    argon2AccessTrace params inp₁ = argon2AccessTrace params inp₂ := by
  rw [argon2i_access_data_independent hv inp₁, argon2i_access_data_independent hv inp₂]

/-- **Argon2id Hybrid First-Half Theorem (RFC 9106 Section 3.4.1.3):**
During pass `0`, slices `0` and `1` of `Argon2id`, every memory-access target equals the pure
data-independent `Argon2i` addressing formula (using `params`, with `y = 2`), and the full slice-0
and slice-1 access traces are completely independent of `mem` and of all secret inputs. -/
theorem argon2id_hybrid_firstHalf_eq_argon2i {params : Argon2Params}
    (hv : params.variant = .argon2id) {slice : ℕ} (hs : slice < 2)
    (lane idx : ℕ) (prevBlock : Block) (mem : Memory) :
    stepRefTarget params 0 slice lane idx prevBlock =
      dataIndependentRefTarget params 0 slice lane idx ∧
    (traceSliceLoop params 0 slice params.lanes 0 mem).2 =
      dataIndependentSliceTrace params 0 slice params.lanes 0 := by
  have hind : isDataIndependent params.variant 0 slice = true := by
    rw [hv]; exact isDataIndependent_argon2id_firstHalf hs
  exact ⟨stepRefTarget_of_isDataIndependent hind prevBlock,
    traceSliceLoop_snd_of_isDataIndependent hind params.lanes 0 mem⟩

/-- **Argon2id Hybrid Second-Half Theorem (RFC 9106 Section 3.4.1.3):**
During pass `0`, slices `2` and `3`, and during all subsequent passes `pass ≥ 1`, `Argon2id`
switches to `Argon2d`'s data-dependent addressing formula reading `(J_1, J_2)` from `prevBlock`. -/
theorem argon2id_hybrid_secondHalf_dataDependent {params : Argon2Params}
    (hv : params.variant = .argon2id) {pass slice : ℕ} (h : 0 < pass ∨ 2 ≤ slice)
    (lane idx : ℕ) (prevBlock : Block) :
    stepRefTarget params pass slice lane idx prevBlock =
      dataDependentRefTarget params pass slice lane idx prevBlock := by
  have hdep : isDataIndependent params.variant pass slice = false := by
    rw [hv]; exact isDataIndependent_argon2id_secondHalf h
  exact stepRefTarget_of_not_isDataIndependent hdep prevBlock

end Cslib.Crypto.Protocols.Argon2
