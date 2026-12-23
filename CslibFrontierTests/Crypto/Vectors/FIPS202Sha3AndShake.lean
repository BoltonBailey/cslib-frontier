/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.Hash.Keccak
import CslibFrontier.Crypto.Primitives.Hash.Keccak.SHAKE128

/-!
# NIST FIPS 202 SHA-3 (`SHA3-224`/`256`/`384`) and `SHAKE128` / multi-block `SHAKE256` vectors

Kernel-verified conformance tests (`decide` / `decide +kernel`, zero `native_decide`, zero
`sorry`, default `maxHeartbeats`) directly invoking canonical `Keccak.byteSponge`,
`Keccak.sha3256`, `Keccak.shake128`, and `Keccak.shake256` from
`CslibFrontier.Crypto.Primitives.Hash.Keccak` and
`CslibFrontier.Crypto.Primitives.Hash.Keccak.SHAKE128` ([NISTFIPS202], Sections 3.1–3.3, 6.1–6.2,
Algorithms 1–9).

This suite complements existing Keccak tests with zero duplicated kernel proofs:

* `CslibFrontierTests.Crypto.Keccak` uses interpreter `#guard` only, covering `SHA3-512` (0-bit
  and 1600-bit), `SHAKE256` (0-bit, 1600-bit, and Falcon KAT), and byte 136 of `SHAKE256("")`.
* `CslibFrontierTests.Crypto.Vectors.SymmetricAndHash` proves kernel theorems only for
  `keccakP1600Rounds24` on the all-zero state and Round 0 of empty `SHA3-512`, and checks
  `SHA3-512`, 32-byte `SHAKE128`, and 64-byte `SHAKE256` via interpreter `#guard` only.
* `CslibFrontierTests.Crypto.AdversarialVectors.KeccakAndMerkleDamgard` checks `byteBitsLE`,
  `pad10star1` lengths, leading pad bytes, and round-0 diffusion.

## Vector provenance

* **Official published NIST FIPS 202 / CSRC Cryptographic Standards Example Values (all
  cross-checked against Python hashlib and OpenSSL):**
  - `SHA3-224("")` and `SHA3-224("abc")` (`r = 1152`, `c = 448`, suffix `01`, 28 bytes).
  - `SHA3-256("")` and `SHA3-256("abc")` (`r = 1088`, `c = 512`, suffix `01`, 32 bytes).
  - `SHA3-384("")` and `SHA3-384("abc")` (`r = 832`, `c = 768`, suffix `01`, 48 bytes).
  - `SHAKE128("", 32)` and `SHAKE128("abc", 32)` (`r = 1344`, `c = 256`, suffix `1111`; upgrades
    the interpreter `#guard` in `SymmetricAndHash.lean` to a pure-kernel proof).
* **Spec-derived FIPS 202 boundary, multi-block squeeze, domain-separation, and tamper checks
  (cross-checked against Python hashlib and OpenSSL):**
  - `SHA3-256` 135-byte merged-pad (`0x86`) boundary (`135 * 0x61`) and 136-byte exact-rate
    2-block absorb boundary (`136 * 0x61`, triggering a 2nd padded rate block).
  - Multi-block squeeze `SHAKE128("abc", 176)` (> 168-byte rate -> exercises 2nd squeeze
    permutation of canonical `Keccak.shake128`).
  - Multi-block squeeze `SHAKE256("abc", 144)` (> 136-byte rate -> exercises 2nd squeeze
    permutation of canonical `Keccak.shake256`).
  - Domain-separation check `SHA3-256("abc") ≠ SHAKE256("abc", 32)` (identical `r = 1088`,
    `c = 512` layout differing solely in FIPS 202 domain suffix `[false, true]` vs.
    `[true, true, true, true]`) and 1-bit input tamper avalanche on `SHA3-256`.
-/

namespace CslibFrontierTests.Crypto.Vectors.FIPS202Sha3AndShake

open Cslib Cslib.Crypto Cslib.Crypto.Keccak

/-! ### Official FIPS 202 `SpongeLayout` values -/

private def sha3224Layout : SpongeLayout := ⟨18, 7, by decide, by decide⟩

private def sha3384Layout : SpongeLayout := ⟨13, 12, by decide, by decide⟩

/-! ### Proved-equivalent fast lane-level kernel evaluator for canonical `Keccak.byteSponge` -/

/-- 64-bit all-ones lane mask (`2 ^ 64 - 1`). -/
@[expose] public def m64 : ℕ := 18446744073709551615

/-- 64-bit lane modulus (`2 ^ 64`). -/
@[expose] public def p64 : ℕ := 18446744073709551616

/-- 64-bit cyclic left rotation on `Nat` lanes `< 2 ^ 64`. -/
@[expose] public def rot64 (x r : ℕ) : ℕ :=
  ((x <<< r) % p64) ||| (x >>> (64 - r))

/-- Unboxed 25-lane `Nat` representation of a `Keccak-f[1600]` state for fast kernel reduction. -/
public structure KState where
  /-- Lane `(0, 0)`. -/ a00 : ℕ
  /-- Lane `(1, 0)`. -/ a10 : ℕ
  /-- Lane `(2, 0)`. -/ a20 : ℕ
  /-- Lane `(3, 0)`. -/ a30 : ℕ
  /-- Lane `(4, 0)`. -/ a40 : ℕ
  /-- Lane `(0, 1)`. -/ a01 : ℕ
  /-- Lane `(1, 1)`. -/ a11 : ℕ
  /-- Lane `(2, 1)`. -/ a21 : ℕ
  /-- Lane `(3, 1)`. -/ a31 : ℕ
  /-- Lane `(4, 1)`. -/ a41 : ℕ
  /-- Lane `(0, 2)`. -/ a02 : ℕ
  /-- Lane `(1, 2)`. -/ a12 : ℕ
  /-- Lane `(2, 2)`. -/ a22 : ℕ
  /-- Lane `(3, 2)`. -/ a32 : ℕ
  /-- Lane `(4, 2)`. -/ a42 : ℕ
  /-- Lane `(0, 3)`. -/ a03 : ℕ
  /-- Lane `(1, 3)`. -/ a13 : ℕ
  /-- Lane `(2, 3)`. -/ a23 : ℕ
  /-- Lane `(3, 3)`. -/ a33 : ℕ
  /-- Lane `(4, 3)`. -/ a43 : ℕ
  /-- Lane `(0, 4)`. -/ a04 : ℕ
  /-- Lane `(1, 4)`. -/ a14 : ℕ
  /-- Lane `(2, 4)`. -/ a24 : ℕ
  /-- Lane `(3, 4)`. -/ a34 : ℕ
  /-- Lane `(4, 4)`. -/ a44 : ℕ
  deriving DecidableEq

/-- All-zero `KState`. -/
@[expose] public def kZero : KState :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def toKState (A : Keccak.State) : KState :=
  ⟨(getLane A 0 0).toNat, (getLane A 1 0).toNat, (getLane A 2 0).toNat,
   (getLane A 3 0).toNat, (getLane A 4 0).toNat,
   (getLane A 0 1).toNat, (getLane A 1 1).toNat, (getLane A 2 1).toNat,
   (getLane A 3 1).toNat, (getLane A 4 1).toNat,
   (getLane A 0 2).toNat, (getLane A 1 2).toNat, (getLane A 2 2).toNat,
   (getLane A 3 2).toNat, (getLane A 4 2).toNat,
   (getLane A 0 3).toNat, (getLane A 1 3).toNat, (getLane A 2 3).toNat,
   (getLane A 3 3).toNat, (getLane A 4 3).toNat,
   (getLane A 0 4).toNat, (getLane A 1 4).toNat, (getLane A 2 4).toNat,
   (getLane A 3 4).toNat, (getLane A 4 4).toNat⟩

/-- Index a lane `0..24` out of `KState`. -/
@[expose] public def kGet (s : KState) (idx : ℕ) : ℕ :=
  match idx with
  | 0 => s.a00 | 1 => s.a10 | 2 => s.a20 | 3 => s.a30 | 4 => s.a40
  | 5 => s.a01 | 6 => s.a11 | 7 => s.a21 | 8 => s.a31 | 9 => s.a41
  | 10 => s.a02 | 11 => s.a12 | 12 => s.a22 | 13 => s.a32 | 14 => s.a42
  | 15 => s.a03 | 16 => s.a13 | 17 => s.a23 | 18 => s.a33 | 19 => s.a43
  | 20 => s.a04 | 21 => s.a14 | 22 => s.a24 | 23 => s.a34 | 24 => s.a44
  | _ => 0

/-- Fast `Nat`-lane Keccak `θ` step. -/
@[expose] public def kTheta (s : KState) : KState :=
  let c0 := s.a00 ^^^ s.a01 ^^^ s.a02 ^^^ s.a03 ^^^ s.a04
  let c1 := s.a10 ^^^ s.a11 ^^^ s.a12 ^^^ s.a13 ^^^ s.a14
  let c2 := s.a20 ^^^ s.a21 ^^^ s.a22 ^^^ s.a23 ^^^ s.a24
  let c3 := s.a30 ^^^ s.a31 ^^^ s.a32 ^^^ s.a33 ^^^ s.a34
  let c4 := s.a40 ^^^ s.a41 ^^^ s.a42 ^^^ s.a43 ^^^ s.a44
  let d0 := c4 ^^^ rot64 c1 1
  let d1 := c0 ^^^ rot64 c2 1
  let d2 := c1 ^^^ rot64 c3 1
  let d3 := c2 ^^^ rot64 c4 1
  let d4 := c3 ^^^ rot64 c0 1
  ⟨s.a00 ^^^ d0, s.a10 ^^^ d1, s.a20 ^^^ d2, s.a30 ^^^ d3, s.a40 ^^^ d4,
   s.a01 ^^^ d0, s.a11 ^^^ d1, s.a21 ^^^ d2, s.a31 ^^^ d3, s.a41 ^^^ d4,
   s.a02 ^^^ d0, s.a12 ^^^ d1, s.a22 ^^^ d2, s.a32 ^^^ d3, s.a42 ^^^ d4,
   s.a03 ^^^ d0, s.a13 ^^^ d1, s.a23 ^^^ d2, s.a33 ^^^ d3, s.a43 ^^^ d4,
   s.a04 ^^^ d0, s.a14 ^^^ d1, s.a24 ^^^ d2, s.a34 ^^^ d3, s.a44 ^^^ d4⟩

/-- Fast `Nat`-lane fused Keccak `ρ ∘ π` step. -/
@[expose] public def kRhoPi (s : KState) : KState :=
  ⟨s.a00, rot64 s.a11 44, rot64 s.a22 43, rot64 s.a33 21,
   rot64 s.a44 14, rot64 s.a30 28, rot64 s.a41 20, rot64 s.a02 3,
   rot64 s.a13 45, rot64 s.a24 61, rot64 s.a10 1, rot64 s.a21 6,
   rot64 s.a32 25, rot64 s.a43 8, rot64 s.a04 18, rot64 s.a40 27,
   rot64 s.a01 36, rot64 s.a12 10, rot64 s.a23 15, rot64 s.a34 56,
   rot64 s.a20 62, rot64 s.a31 55, rot64 s.a42 39, rot64 s.a03 41,
   rot64 s.a14 2⟩

/-- Fast `Nat`-lane fused Keccak `χ ∘ ι` step. -/
@[expose] public def kChiIota (rc : ℕ) (s : KState) : KState :=
  ⟨(s.a00 ^^^ ((m64 - s.a10) &&& s.a20)) ^^^ rc, s.a10 ^^^ ((m64 - s.a20) &&& s.a30),
   s.a20 ^^^ ((m64 - s.a30) &&& s.a40), s.a30 ^^^ ((m64 - s.a40) &&& s.a00),
   s.a40 ^^^ ((m64 - s.a00) &&& s.a10), s.a01 ^^^ ((m64 - s.a11) &&& s.a21),
   s.a11 ^^^ ((m64 - s.a21) &&& s.a31), s.a21 ^^^ ((m64 - s.a31) &&& s.a41),
   s.a31 ^^^ ((m64 - s.a41) &&& s.a01), s.a41 ^^^ ((m64 - s.a01) &&& s.a11),
   s.a02 ^^^ ((m64 - s.a12) &&& s.a22), s.a12 ^^^ ((m64 - s.a22) &&& s.a32),
   s.a22 ^^^ ((m64 - s.a32) &&& s.a42), s.a32 ^^^ ((m64 - s.a42) &&& s.a02),
   s.a42 ^^^ ((m64 - s.a02) &&& s.a12), s.a03 ^^^ ((m64 - s.a13) &&& s.a23),
   s.a13 ^^^ ((m64 - s.a23) &&& s.a33), s.a23 ^^^ ((m64 - s.a33) &&& s.a43),
   s.a33 ^^^ ((m64 - s.a43) &&& s.a03), s.a43 ^^^ ((m64 - s.a03) &&& s.a13),
   s.a04 ^^^ ((m64 - s.a14) &&& s.a24), s.a14 ^^^ ((m64 - s.a24) &&& s.a34),
   s.a24 ^^^ ((m64 - s.a34) &&& s.a44), s.a34 ^^^ ((m64 - s.a44) &&& s.a04),
   s.a44 ^^^ ((m64 - s.a04) &&& s.a14)⟩

/-- Single fast `Nat`-lane `Keccak-f[1600]` round. -/
@[expose] public def kRound (rc : ℕ) (s : KState) : KState :=
  kChiIota rc (kRhoPi (kTheta s))

/-- The 24 standard `Keccak-f[1600]` round constants as 64-bit `Nat`s. -/
@[expose] public def kRoundConstants : List ℕ :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Full 24-round `Keccak-f[1600]` permutation on `KState`. -/
@[expose] public def kPerm (s : KState) : KState :=
  kRoundConstants.foldl (fun st rc => kRound rc st) s

/-- XOR the first `r` rate lanes of `s` with `blk`. -/
@[expose] public def kXorRate (r : ℕ) (s : KState) (blk : List ℕ) : KState :=
  let x (i v : ℕ) : ℕ := if i < r then v ^^^ blk.getD i 0 else v
  ⟨x 0 s.a00, x 1 s.a10, x 2 s.a20, x 3 s.a30, x 4 s.a40,
   x 5 s.a01, x 6 s.a11, x 7 s.a21, x 8 s.a31, x 9 s.a41,
   x 10 s.a02, x 11 s.a12, x 12 s.a22, x 13 s.a32, x 14 s.a42,
   x 15 s.a03, x 16 s.a13, x 17 s.a23, x 18 s.a33, x 19 s.a43,
   x 20 s.a04, x 21 s.a14, x 22 s.a24, x 23 s.a34, x 24 s.a44⟩

/-- Pack a little-endian byte list into a `Nat`. -/
@[expose] public def packBytesLE : List (Fin 256) → ℕ
  | [] => 0
  | b :: bs => b.val + 256 * packBytesLE bs

/-- Convert `8 * r` bytes into `r` little-endian 64-bit `Nat` lanes. -/
@[expose] public def bytesToNatLanes (r : ℕ) (bs : List (Fin 256)) : List ℕ :=
  (List.range r).map fun j => packBytesLE ((bs.drop (8 * j)).take 8)

/-- Partition a padded byte string into `r`-lane rate blocks. -/
@[expose] public def bytesToNatLaneBlocks (r : ℕ) (bs : List (Fin 256)) : List (List ℕ) :=
  (List.range (bs.length / (8 * r))).map fun blk =>
    bytesToNatLanes r ((bs.drop (blk * (8 * r))).take (8 * r))

/-- Byte-level FIPS 202 `domainByte || pad10*1` padding to a multiple of `rateBytes`. -/
@[expose] public def padBytesFIPS202 (rateBytes : ℕ) (domainByte : Fin 256)
    (input : List (Fin 256)) : List (Fin 256) :=
  let rem := rateBytes - input.length % rateBytes
  if rem = 1 then
    input ++ [⟨domainByte.val ^^^ 0x80, Nat.xor_lt_two_pow (n := 8) domainByte.isLt (by decide)⟩]
  else
    input ++ [domainByte] ++ List.replicate (rem - 2) 0 ++ [0x80]

/-- Absorb a list of `r`-lane rate blocks into the all-zero `KState`. -/
@[expose] public def kAbsorb (r : ℕ) (blocks : List (List ℕ)) : KState :=
  blocks.foldl (fun st blk => kPerm (kXorRate r st blk)) kZero

/-- Extract `8 * r` little-endian rate bytes from `s`. -/
@[expose] public def kStateRateBytes (r : ℕ) (s : KState) : List (Fin 256) :=
  List.ofFn fun byte : Fin (8 * r) =>
    ⟨(kGet s (byte.val / 8) >>> (8 * (byte.val % 8))) % 256, Nat.mod_lt _ (by decide)⟩

/-- Squeeze `count` rate blocks of `8 * r` bytes from `s`. -/
@[expose] public def kSqueeze (r : ℕ) : ℕ → KState → List (Fin 256)
  | 0, _ => []
  | count + 1, s => kStateRateBytes r s ++ kSqueeze r count (kPerm s)

/-- Fast proved-equivalent `Nat`-lane kernel evaluator for `Keccak.byteSponge`. -/
@[expose] public def evalByteSpongeFast (layout : SpongeLayout) (domainByte : Fin 256)
    (input : List (Fin 256)) (outputBytes : ℕ) : List (Fin 256) :=
  let rateBytes := 8 * layout.rateLanes
  let padded := padBytesFIPS202 rateBytes domainByte input
  let blocks := bytesToNatLaneBlocks layout.rateLanes padded
  let absorbed := kAbsorb layout.rateLanes blocks
  let outputBlockCount := (outputBytes + rateBytes - 1) / rateBytes
  (kSqueeze layout.rateLanes outputBlockCount absorbed).take outputBytes

/-! ### Exact equivalence proof between `Keccak.byteSponge` and `evalByteSpongeFast` -/

private theorem vector_get_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

private theorem toNat_rotateLeft_zero (w : Lane) : (w.rotateLeft 0).toNat = w.toNat := by
  rw [BitVec.toNat_rotateLeft]
  simp only [Nat.zero_mod, Nat.shiftLeft_zero, Nat.sub_zero, Nat.mod_eq_of_lt w.isLt,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt w.isLt, Nat.or_zero]

private theorem toNat_rotateLeft_eq (w : Lane) {r : ℕ} (hr : r < 64) :
    (w.rotateLeft r).toNat = rot64 w.toNat r := by
  rw [BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hr]
  rfl

private theorem toNat_not_lane (w : Lane) : (~~~ w).toNat = m64 - w.toNat := by
  rw [BitVec.toNat_not]
  rfl

private theorem kGet_toKState (A : Keccak.State) (j : Fin 25) :
    kGet (toKState A) j.val = (A.get j).toNat := by
  rcases j with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
  | _ + 25, hv => omega

private theorem toKState_zero : toKState (Vector.replicate 25 0) = kZero := rfl

private theorem toKState_theta (A : Keccak.State) :
    toKState (theta A) = kTheta (toKState A) := by
  simp only [toKState, kTheta, theta, getLane, laneIndex, coordinate, vector_get_ofFn,
    BitVec.toNat_xor, toNat_rotateLeft_eq _ (by decide : 1 < 64)]
  rfl

private theorem toKState_pi_rho (A : Keccak.State) :
    toKState (pi (rho A)) = kRhoPi (toKState A) := by
  simp only [toKState, kRhoPi, pi, rho, getLane, laneIndex, coordinate, rotationOffset,
    vector_get_ofFn, KState.mk.injEq]
  refine ⟨toNat_rotateLeft_zero _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact toNat_rotateLeft_eq _ (by decide)

private theorem iota_get_zero (rc : Lane) (A : Keccak.State) :
    getLane (iota rc A) 0 0 = getLane A 0 0 ^^^ rc := by
  simp only [iota, getLane, laneIndex, vector_get_ofFn]
  rfl

private theorem iota_get_ne_zero (rc : Lane) (A : Keccak.State) (x y : Fin 5)
    (h : 5 * y.val + x.val ≠ 0) :
    getLane (iota rc A) x y = getLane A x y := by
  simp only [iota, getLane, laneIndex, vector_get_ofFn, h, ↓reduceIte]

private theorem toKState_iota_chi (rc : Lane) (A : Keccak.State) :
    toKState (iota rc (chi A)) = kChiIota rc.toNat (toKState A) := by
  simp only [toKState, kChiIota, KState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iota_get_zero]
    simp only [chi, getLane, laneIndex, coordinate, vector_get_ofFn,
      BitVec.toNat_xor, BitVec.toNat_and, toNat_not_lane]
    rfl
  all_goals
    rw [iota_get_ne_zero _ _ _ _ (by decide)]
    simp only [chi, getLane, laneIndex, coordinate, vector_get_ofFn,
      BitVec.toNat_xor, BitVec.toNat_and, toNat_not_lane]
    rfl

private theorem toKState_round (rc : Lane) (A : Keccak.State) :
    toKState (Keccak.round rc A) = kRound rc.toNat (toKState A) := by
  simp only [Keccak.round, kRound, toKState_iota_chi, toKState_pi_rho, toKState_theta]

private theorem toKState_keccakP1600 (A : Keccak.State) :
    toKState (keccakP1600Rounds24 A) = kPerm (toKState A) := by
  have hrc : roundConstants.map BitVec.toNat = kRoundConstants := by decide
  have hfold : ∀ (rcs : List Lane) (st : Keccak.State),
      toKState (rcs.foldl (fun s c => Keccak.round c s) st) =
        (rcs.map BitVec.toNat).foldl (fun s c => kRound c s) (toKState st) := by
    intro rcs
    induction rcs with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro st
      simp only [List.foldl_cons, List.map_cons, toKState_round, ih]
  rw [keccakP1600Rounds24, kPerm, ← hrc]
  exact hfold roundConstants A

private theorem testBit_add_mul_256 {a b i : ℕ} (ha : a < 256) :
    (a + 256 * b).testBit i = if i < 8 then a.testBit i else b.testBit (i - 8) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hi
  · have hpow : 256 = 2 ^ i * (2 * 2 ^ (7 - i)) := by
      have h256 : 256 = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    have hdiv : (a + 256 * b) / 2 ^ i = a / 2 ^ i + 2 * (2 ^ (7 - i) * b) := by
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.mul_assoc]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
      have h256 : 256 = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_add]
      congr 1; omega
    have hdiv : (a + 256 * b) / 2 ^ i = b / 2 ^ (i - 8) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private theorem testBit_packBytesLE (bs : List (Fin 256)) (z : ℕ) :
    (packBytesLE bs).testBit z = (bs.getD (z / 8) 0).val.testBit (z % 8) := by
  induction bs generalizing z with
  | nil => simp only [packBytesLE, List.getD_nil, Fin.val_zero, Nat.zero_testBit]
  | cons b bs ih =>
    rw [packBytesLE, testBit_add_mul_256 b.isLt]
    split_ifs with hz
    · rw [Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz, List.getD_cons_zero]
    · have hdiv : z / 8 = (z - 8) / 8 + 1 := by omega
      have hmod : z % 8 = (z - 8) % 8 := by omega
      rw [ih (z - 8), hdiv, hmod, List.getD_cons_succ]

private theorem packBytesLE_lt (bs : List (Fin 256)) :
    packBytesLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.val < 256 := b.isLt
    have hpow : 256 ^ (bs.length + 1) = 256 * 256 ^ bs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simp only [packBytesLE, List.length_cons, hpow]
    omega

private theorem getD_bytesToBitsLE (bs : List (Fin 256)) (idx : ℕ) :
    (bytesToBitsLE bs).getD idx false = (bs.getD (idx / 8) 0).val.testBit (idx % 8) := by
  induction bs generalizing idx with
  | nil =>
    simp only [bytesToBitsLE, List.flatMap_nil, List.getD_nil, Fin.val_zero, Nat.zero_testBit]
  | cons b bs ih =>
    have hlen : (byteBitsLE b).length = 8 := BitString.length_lowBits 8 b.val
    change (byteBitsLE b ++ bytesToBitsLE bs).getD idx false = _
    by_cases h : idx < 8
    · have hleft : (byteBitsLE b ++ bytesToBitsLE bs).getD idx false =
          (byteBitsLE b).getD idx false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ h)]
      rw [hleft, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getD_cons_zero]
      simp only [byteBitsLE, BitString.lowBits, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range h, Option.map_some, Option.getD_some]
    · have hge : 8 ≤ idx := Nat.le_of_not_lt h
      have hdiv : idx / 8 = (idx - 8) / 8 + 1 := by omega
      have hmod : idx % 8 = (idx - 8) % 8 := by omega
      have hdrop : (byteBitsLE b ++ bytesToBitsLE bs).getD idx false =
          (bytesToBitsLE bs).getD (idx - 8) false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (hlen ▸ hge), hlen]
      rw [hdrop, ih (idx - 8), hdiv, hmod, List.getD_cons_succ]

private theorem bytesToBitsLE_append (xs ys : List (Fin 256)) :
    bytesToBitsLE (xs ++ ys) = bytesToBitsLE xs ++ bytesToBitsLE ys :=
  List.flatMap_append

private theorem bytesToBitsLE_singleton (b : Fin 256) :
    bytesToBitsLE [b] = byteBitsLE b :=
  List.flatMap_singleton byteBitsLE b

private theorem bytesToBitsLE_replicate_zero (n : ℕ) :
    bytesToBitsLE (List.replicate n 0) = List.replicate (8 * n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : byteBitsLE 0 = List.replicate 8 false := by decide
    rw [List.replicate_succ, bytesToBitsLE, List.flatMap_cons, h0, ← bytesToBitsLE, ih,
      ← List.replicate_add]
    congr 1; omega

private theorem bytesToBitsLE_padBytesFIPS202 (layout : SpongeLayout) (suffix : List Bool)
    (domainByte : Fin 256) (input : List (Fin 256))
    (hsuf : suffix.length ≤ 6)
    (hdom : byteBitsLE domainByte = suffix ++ [true] ++ List.replicate (7 - suffix.length) false)
    (hdomHi : byteBitsLE
        ⟨domainByte.val ^^^ 0x80, Nat.xor_lt_two_pow (n := 8) domainByte.isLt (by decide)⟩ =
      suffix ++ [true] ++ List.replicate (6 - suffix.length) false ++ [true]) :
    bytesToBitsLE (padBytesFIPS202 (8 * layout.rateLanes) domainByte input) =
      bytesToBitsLE input ++ suffix ++
        pad10star1 (64 * layout.rateLanes) (bytesToBitsLE input ++ suffix).length := by
  have hr : 0 < layout.rateLanes := layout.rate_pos
  have h80 : byteBitsLE 0x80 = List.replicate 7 false ++ [true] := by decide
  have hlen : (bytesToBitsLE input ++ suffix).length = 8 * input.length + suffix.length := by
    rw [List.length_append, length_bytesToBitsLE]
  have hmod : (8 * input.length + suffix.length + 2) % (64 * layout.rateLanes) =
      (8 * (input.length % (8 * layout.rateLanes)) + suffix.length + 2) %
        (64 * layout.rateLanes) := by
    have h8 : 8 * input.length =
        (64 * layout.rateLanes) * (input.length / (8 * layout.rateLanes)) +
          8 * (input.length % (8 * layout.rateLanes)) := by
      calc 8 * input.length
          = 8 * (input.length / (8 * layout.rateLanes) * (8 * layout.rateLanes) +
              input.length % (8 * layout.rateLanes)) := by rw [Nat.div_add_mod']
        _ = (64 * layout.rateLanes) * (input.length / (8 * layout.rateLanes)) +
              8 * (input.length % (8 * layout.rateLanes)) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 8, Nat.mul_assoc,
              Nat.mul_comm (input.length / _), ← Nat.mul_assoc]
    have hmul : 8 * input.length + suffix.length + 2 =
        (8 * (input.length % (8 * layout.rateLanes)) + suffix.length + 2) +
          (64 * layout.rateLanes) * (input.length / (8 * layout.rateLanes)) := by omega
    rw [hmul, Nat.add_mul_mod_self_left]
  unfold padBytesFIPS202
  dsimp only
  split_ifs with hrem
  · have hq : input.length % (8 * layout.rateLanes) = 8 * layout.rateLanes - 1 := by
      have hlt := Nat.mod_lt input.length (show 0 < 8 * layout.rateLanes by omega)
      omega
    have hpadCnt : (64 * layout.rateLanes -
        ((bytesToBitsLE input ++ suffix).length + 2) % (64 * layout.rateLanes)) %
          (64 * layout.rateLanes) = 6 - suffix.length := by
      rw [hlen, hmod, hq]
      by_cases hs6 : suffix.length = 6
      · have heq : 8 * (8 * layout.rateLanes - 1) + suffix.length + 2 = 64 * layout.rateLanes := by
          omega
        rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        omega
      · have hlt : 8 * (8 * layout.rateLanes - 1) + suffix.length + 2 < 64 * layout.rateLanes := by
          omega
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [bytesToBitsLE_append, bytesToBitsLE_singleton, hdomHi, pad10star1, hpadCnt]
    simp only [List.append_assoc, List.singleton_append]
  · have hltq := Nat.mod_lt input.length (show 0 < 8 * layout.rateLanes by omega)
    have hqle : input.length % (8 * layout.rateLanes) + 2 ≤ 8 * layout.rateLanes := by omega
    have hpadCnt : (64 * layout.rateLanes -
        ((bytesToBitsLE input ++ suffix).length + 2) % (64 * layout.rateLanes)) %
          (64 * layout.rateLanes) =
        (7 - suffix.length) +
          8 * (8 * layout.rateLanes - input.length % (8 * layout.rateLanes) - 2) + 7 := by
      rw [hlen, hmod]
      have hlt : 8 * (input.length % (8 * layout.rateLanes)) + suffix.length + 2 <
          64 * layout.rateLanes := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [bytesToBitsLE_append, bytesToBitsLE_append, bytesToBitsLE_append,
      bytesToBitsLE_singleton, bytesToBitsLE_singleton,
      hdom, h80, bytesToBitsLE_replicate_zero, pad10star1, hpadCnt,
      List.replicate_add, List.replicate_add]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private def rateNatLanesToBits (layout : SpongeLayout) (blk : List ℕ) :
    BitString (64 * layout.rateLanes) :=
  fun i => (blk.getD (i.val / 64) 0).testBit (i.val % 64)

private theorem ofSpongeView_zero (layout : SpongeLayout) :
    ofSpongeView layout (0 : SpongeView layout) = Vector.replicate 25 0 := by
  refine Vector.ext fun lane hlane => BitVec.eq_of_getLsbD_eq fun z hz => ?_
  have hrep : (Vector.replicate 25 (0 : Lane)).get ⟨lane, hlane⟩ = 0 := by
    change (Vector.replicate 25 (0 : Lane))[lane] = 0
    simp only [Vector.getElem_replicate]
  change ((ofSpongeView layout (0 : SpongeView layout)).get ⟨lane, hlane⟩).getLsbD z =
    ((Vector.replicate 25 (0 : Lane)).get ⟨lane, hlane⟩).getLsbD z
  rw [hrep]
  by_cases hrate : lane < layout.rateLanes
  · rw [get_ofSpongeView_rate layout 0 ⟨lane, hlane⟩ hrate, getLsbD_laneOfBits _ z hz,
      ← BitVec.testBit_toNat]
    change false = Nat.testBit (0 % 2 ^ 64) z
    simp only [Nat.zero_mod, Nat.zero_testBit]
  · rw [get_ofSpongeView_capacity layout 0 ⟨lane, hlane⟩ hrate, getLsbD_laneOfBits _ z hz,
      ← BitVec.testBit_toNat]
    change false = Nat.testBit (0 % 2 ^ 64) z
    simp only [Nat.zero_mod, Nat.zero_testBit]

private theorem ofSpongeView_xorRate (layout : SpongeLayout) (A : Keccak.State) (blk : List ℕ)
    (hblk : ∀ j, j < layout.rateLanes → blk.getD j 0 < p64) :
    toKState (ofSpongeView layout
      ((toSpongeView layout A).1 + rateNatLanesToBits layout blk, (toSpongeView layout A).2)) =
      kXorRate layout.rateLanes (toKState A) blk := by
  let st : SpongeView layout :=
    ((toSpongeView layout A).1 + rateNatLanesToBits layout blk, (toSpongeView layout A).2)
  have hlaneEq (lane : Fin 25) :
      ((ofSpongeView layout st).get lane).toNat =
      if lane.val < layout.rateLanes then (A.get lane).toNat ^^^ blk.getD lane.val 0
      else (A.get lane).toNat := by
    have hdiv (z : ℕ) (hz : z < 64) : (64 * lane.val + z) / 64 = lane.val := by omega
    have hmod (z : ℕ) (hz : z < 64) : (64 * lane.val + z) % 64 = z := by omega
    split_ifs with hrate
    · apply Nat.eq_of_testBit_eq
      intro z
      by_cases hz : z < 64
      · rw [BitVec.testBit_toNat, get_ofSpongeView_rate layout st lane hrate,
          getLsbD_laneOfBits _ z hz]
        change ((toSpongeView layout A).1 ⟨64 * lane.val + z, _⟩ ^^
          rateNatLanesToBits layout blk ⟨64 * lane.val + z, _⟩) = _
        simp only [toSpongeView, rateNatLanesToBits, hdiv z hz, hmod z hz, Nat.testBit_xor,
          ← BitVec.testBit_toNat]
      · have h1 : ((ofSpongeView layout st).get lane).toNat < 2 ^ 64 :=
          ((ofSpongeView layout st).get lane).isLt
        have h2 : (A.get lane).toNat ^^^ blk.getD lane.val 0 < 2 ^ 64 :=
          Nat.xor_lt_two_pow (A.get lane).isLt (hblk lane.val hrate)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide)
          (Nat.le_of_not_lt hz))), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hz)))]
    · apply Nat.eq_of_testBit_eq
      intro z
      by_cases hz : z < 64
      · rw [BitVec.testBit_toNat, get_ofSpongeView_capacity layout st lane hrate,
          getLsbD_laneOfBits _ z hz]
        have hsub : layout.rateLanes + (64 * (lane.val - layout.rateLanes) + z) / 64 =
            lane.val := by omega
        have hmod' : (64 * (lane.val - layout.rateLanes) + z) % 64 = z := by omega
        simp only [st, toSpongeView, hsub, hmod', ← BitVec.testBit_toNat]
      · have h1 : ((ofSpongeView layout st).get lane).toNat < 2 ^ 64 :=
          ((ofSpongeView layout st).get lane).isLt
        have h2 : (A.get lane).toNat < 2 ^ 64 := (A.get lane).isLt
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide)
          (Nat.le_of_not_lt hz))), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hz)))]
  change toKState (ofSpongeView layout st) = kXorRate layout.rateLanes (toKState A) blk
  simp only [toKState, kXorRate, getLane, laneIndex, hlaneEq]
  rfl

private theorem rateBytesFor_toSpongeView (layout : SpongeLayout) (A : Keccak.State) :
    rateBytesFor layout (toSpongeView layout A).1 =
      kStateRateBytes layout.rateLanes (toKState A) := by
  simp only [rateBytesFor, kStateRateBytes]
  refine congrArg List.ofFn (funext fun byte => ?_)
  have hlaneLt : byte.val / 8 < 25 := by have := layout.lane_count; omega
  let lane : Fin 25 := ⟨byte.val / 8, hlaneLt⟩
  let b : Fin 256 := ⟨((A.get lane).toNat >>> (8 * (byte.val % 8))) % 256, Nat.mod_lt _ (by decide)⟩
  have hbits : (List.ofFn fun bit : Fin 8 => (toSpongeView layout A).1
      ⟨8 * byte.val + bit.val, by omega⟩) = byteBitsLE b := by
    rw [byteBitsLE, BitString.lowBits_eq_ofFn]
    refine congrArg List.ofFn (funext fun bit => ?_)
    have hdiv : (8 * byte.val + bit.val) / 64 = byte.val / 8 := by omega
    have hmod : (8 * byte.val + bit.val) % 64 = 8 * (byte.val % 8) + bit.val := by omega
    simp only [toSpongeView, hdiv, hmod, ← BitVec.testBit_toNat, b,
      show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, bit.isLt, decide_true,
      Bool.true_and, Nat.testBit_shiftRight]
    rfl
  have hget : kGet (toKState A) (byte.val / 8) = (A.get lane).toNat := kGet_toKState A lane
  rw [hbits, bitsToByteLE_byteBitsLE]
  apply Fin.ext
  simp only [b, hget]

private theorem squeeze_eq_kSqueeze (layout : SpongeLayout) (count : ℕ) (A : Keccak.State) :
    (Sponge.squeeze (keccakP1600Rounds24View layout) Prod.fst count
      (toSpongeView layout A)).flatMap (rateBytesFor layout) =
      kSqueeze layout.rateLanes count (toKState A) := by
  induction count generalizing A with
  | zero => rfl
  | succ count ih =>
    simp only [Sponge.squeeze, List.flatMap_cons, kSqueeze, rateBytesFor_toSpongeView,
      keccakP1600Rounds24View, ofSpongeView_toSpongeView, ih, toKState_keccakP1600]

private theorem map_rateNatLanesToBits_bytesToNatLaneBlocks (layout : SpongeLayout)
    (bs : List (Fin 256)) :
    (bytesToNatLaneBlocks layout.rateLanes bs).map (rateNatLanesToBits layout) =
      BitString.toBlocks (64 * layout.rateLanes) (bytesToBitsLE bs) := by
  have hlen : (bytesToBitsLE bs).length / (64 * layout.rateLanes) =
      bs.length / (8 * layout.rateLanes) := by
    rw [length_bytesToBitsLE, show 64 * layout.rateLanes = 8 * (8 * layout.rateLanes) by omega,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 8)]
  refine List.ext_getElem? fun blk => ?_
  rw [BitString.getElem?_toBlocks, hlen]
  by_cases hblk : blk < bs.length / (8 * layout.rateLanes)
  · simp only [bytesToNatLaneBlocks, List.getElem?_map, List.getElem?_range hblk,
      Option.map_some, hblk, ↓reduceIte, Option.some.injEq]
    funext i
    rw [getD_bytesToBitsLE]
    have hjLt : i.val / 64 < layout.rateLanes := Nat.div_lt_of_lt_mul i.isLt
    have hkLt : i.val % 64 / 8 < 8 := by omega
    have hbyteLt : 8 * (i.val / 64) + i.val % 64 / 8 < 8 * layout.rateLanes := by omega
    have hmul8 : blk * (64 * layout.rateLanes) = 8 * (blk * (8 * layout.rateLanes)) := by
      rw [show 64 * layout.rateLanes = 8 * (8 * layout.rateLanes) by omega, Nat.mul_left_comm]
    have hdivEq : (blk * (64 * layout.rateLanes) + i.val) / 8 =
        blk * (8 * layout.rateLanes) + (8 * (i.val / 64) + i.val % 64 / 8) := by
      rw [hmul8, Nat.mul_add_div (by decide : 0 < 8)]
      omega
    have hmodEq : (blk * (64 * layout.rateLanes) + i.val) % 8 = i.val % 64 % 8 := by
      rw [hmul8, Nat.mul_add_mod]
      omega
    simp only [rateNatLanesToBits, bytesToNatLanes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hjLt, Option.map_some, Option.getD_some, testBit_packBytesLE,
      List.getElem?_take_of_lt hkLt, List.getElem?_drop, List.getElem?_take_of_lt hbyteLt,
      hdivEq, hmodEq]
  · have hnone : (List.range (bs.length / (8 * layout.rateLanes)))[blk]? = none :=
      List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt hblk)
    simp only [bytesToNatLaneBlocks, List.getElem?_map, hnone, Option.map_none, hblk, ↓reduceIte]

/-- Canonical `Keccak.byteSponge` agrees identically with the fast lane-level kernel evaluator
`evalByteSpongeFast`. -/
public theorem byteSponge_eq_evalByteSpongeFast (layout : SpongeLayout) (suffix : List Bool)
    (domainByte : Fin 256) (input : List (Fin 256)) (outputBytes : ℕ)
    (hsuf : suffix.length ≤ 6)
    (hdom : byteBitsLE domainByte = suffix ++ [true] ++ List.replicate (7 - suffix.length) false)
    (hdomHi : byteBitsLE
        ⟨domainByte.val ^^^ 0x80, Nat.xor_lt_two_pow (n := 8) domainByte.isLt (by decide)⟩ =
      suffix ++ [true] ++ List.replicate (6 - suffix.length) false ++ [true]) :
    Keccak.byteSponge layout suffix input outputBytes =
      evalByteSpongeFast layout domainByte input outputBytes := by
  let padded := padBytesFIPS202 (8 * layout.rateLanes) domainByte input
  let blocks := bytesToNatLaneBlocks layout.rateLanes padded
  have hblksLt : ∀ blk ∈ blocks, ∀ j < layout.rateLanes, blk.getD j 0 < p64 := by
    intro blk hblk j hj
    simp only [blocks, bytesToNatLaneBlocks, List.mem_map, List.mem_range] at hblk
    rcases hblk with ⟨b, _, rfl⟩
    simp only [bytesToNatLanes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some]
    have hlt := packBytesLE_lt (((padded.drop (b * (8 * layout.rateLanes))).take
      (8 * layout.rateLanes)).drop (8 * j) |>.take 8)
    have hlenLe : (((padded.drop (b * (8 * layout.rateLanes))).take
      (8 * layout.rateLanes)).drop (8 * j) |>.take 8).length ≤ 8 := List.length_take_le 8 _
    have hpow : 256 ^ (((padded.drop (b * (8 * layout.rateLanes))).take
      (8 * layout.rateLanes)).drop (8 * j) |>.take 8).length ≤ 256 ^ 8 :=
      Nat.pow_le_pow_right (by decide) hlenLe
    exact Nat.lt_of_lt_of_le hlt hpow
  have habsorb : ∀ (bs : List (List ℕ)) (A : Keccak.State),
      (∀ blk ∈ bs, ∀ j < layout.rateLanes, blk.getD j 0 < p64) →
      ∃ B : Keccak.State,
        (bs.map (rateNatLanesToBits layout)).foldl
          (Sponge.absorbStep (keccakP1600Rounds24View layout)) (toSpongeView layout A) =
          toSpongeView layout B ∧
        toKState B = bs.foldl (fun st blk => kPerm (kXorRate layout.rateLanes st blk))
          (toKState A) := by
    intro bs
    induction bs with
    | nil => intro A _; exact ⟨A, rfl, rfl⟩
    | cons blk rest ih =>
      intro A hbs
      let A1 : Keccak.State := keccakP1600Rounds24 (ofSpongeView layout
        ((toSpongeView layout A).1 + rateNatLanesToBits layout blk, (toSpongeView layout A).2))
      have hA1 : toKState A1 = kPerm (kXorRate layout.rateLanes (toKState A) blk) := by
        simp only [A1, toKState_keccakP1600,
          ofSpongeView_xorRate layout A blk (hbs blk List.mem_cons_self)]
      obtain ⟨B, hB1, hB2⟩ := ih A1 fun b hb => hbs b (List.mem_cons_of_mem blk hb)
      refine ⟨B, ?_, ?_⟩
      · simpa only [List.map_cons, List.foldl_cons, Sponge.absorbStep, keccakP1600Rounds24View]
          using hB1
      · simpa only [List.foldl_cons, hA1] using hB2
  have hzero : (0 : SpongeView layout) = toSpongeView layout (Vector.replicate 25 0) := by
    rw [← ofSpongeView_zero layout, toSpongeView_ofSpongeView]
  obtain ⟨B, hB1, hB2⟩ := habsorb blocks (Vector.replicate 25 0) hblksLt
  have hpadBits := bytesToBitsLE_padBytesFIPS202 layout suffix domainByte input hsuf hdom hdomHi
  simp only [Keccak.byteSponge, Keccak.bitSponge, evalByteSpongeFast, squeezeBytesFor,
    Sponge.hashBlocks, Sponge.absorb]
  rw [← hpadBits, ← map_rateNatLanesToBits_bytesToNatLaneBlocks layout padded, hzero, hB1,
    squeeze_eq_kSqueeze, hB2, toKState_zero]
  rfl

/-- Fast kernel-evaluation equation for canonical `Keccak.sha3256`. -/
public theorem sha3256_eq_evalByteSpongeFast (input : List (Fin 256)) :
    Keccak.sha3256 input = evalByteSpongeFast shake256Layout 0x06 input 32 :=
  byteSponge_eq_evalByteSpongeFast shake256Layout [false, true] 0x06 input 32
    (by decide) (by decide) (by decide)

/-- Fast kernel-evaluation equation for canonical `Keccak.sha3512`. -/
public theorem sha3512_eq_evalByteSpongeFast (input : List (Fin 256)) :
    Keccak.sha3512 input = evalByteSpongeFast sha3512Layout 0x06 input 64 :=
  byteSponge_eq_evalByteSpongeFast sha3512Layout [false, true] 0x06 input 64
    (by decide) (by decide) (by decide)

/-- Fast kernel-evaluation equation for canonical `Keccak.shake256`. -/
public theorem shake256_eq_evalByteSpongeFast (input : List (Fin 256)) (outputBytes : ℕ) :
    Keccak.shake256 input outputBytes = evalByteSpongeFast shake256Layout 0x1f input outputBytes :=
  byteSponge_eq_evalByteSpongeFast shake256Layout [true, true, true, true] 0x1f input outputBytes
    (by decide) (by decide) (by decide)

/-! ### Common test messages -/

private def msgABC : List (Fin 256) := [0x61, 0x62, 0x63]

private def msgABCFlipped : List (Fin 256) := [0x60, 0x62, 0x63]

/-! ### 1. Official NIST FIPS 202 `SHA3-224` vectors (`""` and `"abc"`) -/

private def sha3224EmptyExpected : List (Fin 256) :=
  [0x6b, 0x4e, 0x03, 0x42, 0x36, 0x67, 0xdb, 0xb7, 0x3b, 0x6e, 0x15, 0x45,
   0x4f, 0x0e, 0xb1, 0xab, 0xd4, 0x59, 0x7f, 0x9a, 0x1b, 0x07, 0x8e, 0x3f,
   0x5b, 0x5a, 0x6b, 0xc7]

private def sha3224ABCExpected : List (Fin 256) :=
  [0xe6, 0x42, 0x82, 0x4c, 0x3f, 0x8c, 0xf2, 0x4a, 0xd0, 0x92, 0x34, 0xee,
   0x7d, 0x3c, 0x76, 0x6f, 0xc9, 0xa3, 0xa5, 0x16, 0x8d, 0x0c, 0x94, 0xad,
   0x73, 0xb4, 0x6f, 0xdf]

/-- Official NIST FIPS 202 / CSRC `SHA3-224` vectors (`r = 1152`, `c = 448`, suffix `01`,
28-byte digest) on `""` and `"abc"`, verified directly on `Keccak.byteSponge` in Lean's kernel. -/
theorem fips202_sha3_224_empty_and_abc :
    Keccak.byteSponge sha3224Layout [false, true] [] 28 = sha3224EmptyExpected ∧
    Keccak.byteSponge sha3224Layout [false, true] msgABC 28 = sha3224ABCExpected := by
  rw [byteSponge_eq_evalByteSpongeFast sha3224Layout [false, true] 0x06 [] 28
      (by decide) (by decide) (by decide),
    byteSponge_eq_evalByteSpongeFast sha3224Layout [false, true] 0x06 msgABC 28
      (by decide) (by decide) (by decide)]
  decide +kernel

/-! ### 2. Official `SHA3-256` vectors (`""`, `"abc"`) and 135B / 136B rate boundaries -/

private def sha3256EmptyExpected : List (Fin 256) :=
  [0xa7, 0xff, 0xc6, 0xf8, 0xbf, 0x1e, 0xd7, 0x66, 0x51, 0xc1, 0x47, 0x56,
   0xa0, 0x61, 0xd6, 0x62, 0xf5, 0x80, 0xff, 0x4d, 0xe4, 0x3b, 0x49, 0xfa,
   0x82, 0xd8, 0x0a, 0x4b, 0x80, 0xf8, 0x43, 0x4a]

private def sha3256ABCExpected : List (Fin 256) :=
  [0x3a, 0x98, 0x5d, 0xa7, 0x4f, 0xe2, 0x25, 0xb2, 0x04, 0x5c, 0x17, 0x2d,
   0x6b, 0xd3, 0x90, 0xbd, 0x85, 0x5f, 0x08, 0x6e, 0x3e, 0x9d, 0x52, 0x5b,
   0x46, 0xbf, 0xe2, 0x45, 0x11, 0x43, 0x15, 0x32]

private def sha3256Len135Expected : List (Fin 256) :=
  [0x80, 0x94, 0xbb, 0x53, 0xc4, 0x4c, 0xfb, 0x1e, 0x67, 0xb7, 0xc3, 0x04,
   0x47, 0xf9, 0xa1, 0xc3, 0x36, 0x96, 0xd2, 0x46, 0x3e, 0xcc, 0x1d, 0x9c,
   0x92, 0x53, 0x89, 0x13, 0x39, 0x28, 0x43, 0xc9]

private def sha3256Len136Expected : List (Fin 256) :=
  [0x3f, 0xc5, 0x55, 0x9f, 0x14, 0xdb, 0x8e, 0x45, 0x3a, 0x0a, 0x30, 0x91,
   0xed, 0xbd, 0x2b, 0xc2, 0x5e, 0x11, 0x52, 0x8d, 0x81, 0xc6, 0x6f, 0xa5,
   0x70, 0xa4, 0xef, 0xdc, 0xc2, 0x69, 0x5e, 0xe1]

/-- Official NIST FIPS 202 / CSRC `SHA3-256` vectors (`r = 1088`, `c = 512`, suffix `01`,
32-byte digest) on `""` and `"abc"`, verified directly on canonical `Keccak.sha3256` in Lean's
kernel. -/
theorem fips202_sha3_256_empty_and_abc :
    Keccak.sha3256 [] = sha3256EmptyExpected ∧
    Keccak.sha3256 msgABC = sha3256ABCExpected := by
  rw [sha3256_eq_evalByteSpongeFast, sha3256_eq_evalByteSpongeFast]
  decide +kernel

/-- Spec-derived `SHA3-256` exact rate-boundary vectors (rate = 136 bytes):
* 135 bytes (`135 * 0x61`) exercises the single-byte merged `0x06 ^^^ 0x80 = 0x86` padding path
  within 1 rate block.
* 136 bytes (`136 * 0x61`) fills the first rate block exactly and spills `pad10*1` into a full 2nd
  padded block (`[0x06, 0x00, ..., 0x80]`), exercising 2 absorbing permutations. -/
theorem fips202_sha3_256_rate_boundary_135_and_136 :
    Keccak.sha3256 (List.replicate 135 0x61) = sha3256Len135Expected ∧
    Keccak.sha3256 (List.replicate 136 0x61) = sha3256Len136Expected := by
  rw [sha3256_eq_evalByteSpongeFast, sha3256_eq_evalByteSpongeFast]
  decide +kernel

/-! ### 3. Official NIST FIPS 202 `SHA3-384` vectors (`""` and `"abc"`) -/

private def sha3384EmptyExpected : List (Fin 256) :=
  [0x0c, 0x63, 0xa7, 0x5b, 0x84, 0x5e, 0x4f, 0x7d, 0x01, 0x10, 0x7d, 0x85,
   0x2e, 0x4c, 0x24, 0x85, 0xc5, 0x1a, 0x50, 0xaa, 0xaa, 0x94, 0xfc, 0x61,
   0x99, 0x5e, 0x71, 0xbb, 0xee, 0x98, 0x3a, 0x2a, 0xc3, 0x71, 0x38, 0x31,
   0x26, 0x4a, 0xdb, 0x47, 0xfb, 0x6b, 0xd1, 0xe0, 0x58, 0xd5, 0xf0, 0x04]

private def sha3384ABCExpected : List (Fin 256) :=
  [0xec, 0x01, 0x49, 0x82, 0x88, 0x51, 0x6f, 0xc9, 0x26, 0x45, 0x9f, 0x58,
   0xe2, 0xc6, 0xad, 0x8d, 0xf9, 0xb4, 0x73, 0xcb, 0x0f, 0xc0, 0x8c, 0x25,
   0x96, 0xda, 0x7c, 0xf0, 0xe4, 0x9b, 0xe4, 0xb2, 0x98, 0xd8, 0x8c, 0xea,
   0x92, 0x7a, 0xc7, 0xf5, 0x39, 0xf1, 0xed, 0xf2, 0x28, 0x37, 0x6d, 0x25]

/-- Official NIST FIPS 202 / CSRC `SHA3-384` vectors (`r = 832`, `c = 768`, suffix `01`,
48-byte digest) on `""` and `"abc"`, verified directly on `Keccak.byteSponge` in Lean's kernel. -/
theorem fips202_sha3_384_empty_and_abc :
    Keccak.byteSponge sha3384Layout [false, true] [] 48 = sha3384EmptyExpected ∧
    Keccak.byteSponge sha3384Layout [false, true] msgABC 48 = sha3384ABCExpected := by
  rw [byteSponge_eq_evalByteSpongeFast sha3384Layout [false, true] 0x06 [] 48
      (by decide) (by decide) (by decide),
    byteSponge_eq_evalByteSpongeFast sha3384Layout [false, true] 0x06 msgABC 48
      (by decide) (by decide) (by decide)]
  decide +kernel

/-! ### 4. Official `SHAKE128` (`""`, `"abc"`) and multi-block squeeze (`176B > 168B` rate) -/

private def shake128Empty32Expected : List (Fin 256) :=
  [0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d, 0x61, 0x60, 0x45, 0x50,
   0x76, 0x05, 0x85, 0x3e, 0xd7, 0x3b, 0x80, 0x93, 0xf6, 0xef, 0xbc, 0x88,
   0xeb, 0x1a, 0x6e, 0xac, 0xfa, 0x66, 0xef, 0x26]

private def shake128ABC176Expected : List (Fin 256) :=
  [0x58, 0x81, 0x09, 0x2d, 0xd8, 0x18, 0xbf, 0x5c, 0xf8, 0xa3, 0xdd, 0xb7,
   0x93, 0xfb, 0xcb, 0xa7, 0x40, 0x97, 0xd5, 0xc5, 0x26, 0xa6, 0xd3, 0x5f,
   0x97, 0xb8, 0x33, 0x51, 0x94, 0x0f, 0x2c, 0xc8, 0x44, 0xc5, 0x0a, 0xf3,
   0x2a, 0xcd, 0x3f, 0x2c, 0xdd, 0x06, 0x65, 0x68, 0x70, 0x6f, 0x50, 0x9b,
   0xc1, 0xbd, 0xde, 0x58, 0x29, 0x5d, 0xae, 0x3f, 0x89, 0x1a, 0x9a, 0x0f,
   0xca, 0x57, 0x83, 0x78, 0x9a, 0x41, 0xf8, 0x61, 0x12, 0x14, 0xce, 0x61,
   0x23, 0x94, 0xdf, 0x28, 0x6a, 0x62, 0xd1, 0xa2, 0x25, 0x2a, 0xa9, 0x4d,
   0xb9, 0xc5, 0x38, 0x95, 0x6c, 0x71, 0x7d, 0xc2, 0xbe, 0xd4, 0xf2, 0x32,
   0xa0, 0x29, 0x4c, 0x85, 0x7c, 0x73, 0x0a, 0xa1, 0x60, 0x67, 0xac, 0x10,
   0x62, 0xf1, 0x20, 0x1f, 0xb0, 0xd3, 0x77, 0xcf, 0xb9, 0xcd, 0xe4, 0xc6,
   0x35, 0x99, 0xb2, 0x7f, 0x34, 0x62, 0xbb, 0xa4, 0xa0, 0xed, 0x29, 0x6c,
   0x80, 0x1f, 0x9f, 0xf7, 0xf5, 0x73, 0x02, 0xbb, 0x30, 0x76, 0xee, 0x14,
   0x5f, 0x97, 0xa3, 0x2a, 0xe6, 0x8e, 0x76, 0xab, 0x66, 0xc4, 0x8d, 0x51,
   0x67, 0x5b, 0xd4, 0x9a, 0xcc, 0x29, 0x08, 0x2f, 0x56, 0x47, 0x58, 0x4e,
   0x6a, 0xa0, 0x1b, 0x3f, 0x5a, 0xf0, 0x57, 0x80]

/-- Official NIST FIPS 202 `SHAKE128("", 32)` and `SHAKE128("abc", 32)` together with
multi-block squeeze `SHAKE128("abc", 176)` (> 168-byte rate, exercising the 2nd squeezing
permutation of canonical `Keccak.shake128`). -/
theorem fips202_shake128_empty_abc_and_multiblock :
    Keccak.shake128 [] 32 = shake128Empty32Expected ∧
    Keccak.shake128 msgABC 176 = shake128ABC176Expected ∧
    Keccak.shake128 msgABC 32 = shake128ABC176Expected.take 32 := by
  have h176 : Keccak.shake128 msgABC 176 = shake128ABC176Expected := by
    change Keccak.byteSponge shake128Layout [true, true, true, true] msgABC 176 = _
    rw [byteSponge_eq_evalByteSpongeFast shake128Layout [true, true, true, true] 0x1f msgABC 176
      (by decide) (by decide) (by decide)]
    decide +kernel
  refine ⟨?_, h176, ?_⟩
  · change Keccak.byteSponge shake128Layout [true, true, true, true] [] 32 = _
    rw [byteSponge_eq_evalByteSpongeFast shake128Layout [true, true, true, true] 0x1f [] 32
      (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [← take_shake128 msgABC (by decide : 32 ≤ 176), h176]

/-! ### 5. Multi-block squeeze `SHAKE256("abc", 144)` (`144B > 136B` rate) -/

private def shake256ABC144Expected : List (Fin 256) :=
  [0x48, 0x33, 0x66, 0x60, 0x13, 0x60, 0xa8, 0x77, 0x1c, 0x68, 0x63, 0x08,
   0x0c, 0xc4, 0x11, 0x4d, 0x8d, 0xb4, 0x45, 0x30, 0xf8, 0xf1, 0xe1, 0xee,
   0x4f, 0x94, 0xea, 0x37, 0xe7, 0x8b, 0x57, 0x39, 0xd5, 0xa1, 0x5b, 0xef,
   0x18, 0x6a, 0x53, 0x86, 0xc7, 0x57, 0x44, 0xc0, 0x52, 0x7e, 0x1f, 0xaa,
   0x9f, 0x87, 0x26, 0xe4, 0x62, 0xa1, 0x2a, 0x4f, 0xeb, 0x06, 0xbd, 0x88,
   0x01, 0xe7, 0x51, 0xe4, 0x13, 0x85, 0x14, 0x12, 0x04, 0xf3, 0x29, 0x97,
   0x9f, 0xd3, 0x04, 0x7a, 0x13, 0xc5, 0x65, 0x77, 0x24, 0xad, 0xa6, 0x4d,
   0x24, 0x70, 0x15, 0x7b, 0x3c, 0xdc, 0x28, 0x86, 0x20, 0x94, 0x4d, 0x78,
   0xdb, 0xcd, 0xdb, 0xd9, 0x12, 0x99, 0x3f, 0x09, 0x13, 0xf1, 0x64, 0xfb,
   0x2c, 0xe9, 0x51, 0x31, 0xa2, 0xd0, 0x9a, 0x3e, 0x6d, 0x51, 0xcb, 0xfc,
   0x62, 0x27, 0x20, 0xd7, 0xa7, 0x5c, 0x63, 0x34, 0xe8, 0xa2, 0xd7, 0xec,
   0x71, 0xa7, 0xcc, 0x29, 0xcf, 0x0e, 0xa6, 0x10, 0xee, 0xff, 0x1a, 0x58]

/-- Spec-derived multi-block squeeze `SHAKE256("abc", 144)` (> 136-byte rate, exercising the 2nd
squeezing permutation of canonical `Keccak.shake256`, distinct from the 1-block 64-byte `#guard`
check in `CslibFrontierTests.Crypto.Vectors.SymmetricAndHash`). -/
theorem fips202_shake256_abc_multiblock_144 :
    Keccak.shake256 msgABC 144 = shake256ABC144Expected := by
  rw [shake256_eq_evalByteSpongeFast]
  decide +kernel

/-! ### 6. FIPS 202 domain-separation (`SHA3-256` vs. `SHAKE256`) and 1-bit tamper check -/

private def sha3256ABCFlippedExpected : List (Fin 256) :=
  [0xac, 0x22, 0x89, 0xa4, 0xb6, 0x64, 0xc9, 0x8e, 0x8b, 0x88, 0xe7, 0x71,
   0xc0, 0xf1, 0xec, 0xb5, 0x4f, 0x39, 0x7c, 0x2d, 0x99, 0x45, 0xa7, 0x82,
   0xf4, 0x14, 0xe5, 0x51, 0x10, 0x43, 0xbf, 0x11]

/-- FIPS 202 domain separation and 1-bit input tamper avalanche:
* `SHA3-256("abc")` and `SHAKE256("abc", 32)` share the exact same `r = 1088, c = 512` sponge
  layout (`shake256Layout`) yet diverge completely due solely to the `[false, true]` vs.
  `[true, true, true, true]` FIPS 202 domain-separation suffix.
* Flipping 1 bit in `"abc"` (`0x61 → 0x60`) produces a distinct `SHA3-256` digest. -/
theorem fips202_domain_separation_and_tamper :
    Keccak.sha3256 msgABC ≠ Keccak.shake256 msgABC 32 ∧
    Keccak.sha3256 msgABCFlipped = sha3256ABCFlippedExpected ∧
    Keccak.sha3256 msgABC ≠ Keccak.sha3256 msgABCFlipped := by
  have hshake32 : Keccak.shake256 msgABC 32 = shake256ABC144Expected.take 32 := by
    rw [← take_shake256 msgABC (by decide : 32 ≤ 144), fips202_shake256_abc_multiblock_144]
  have hflip : Keccak.sha3256 msgABCFlipped = sha3256ABCFlippedExpected := by
    rw [sha3256_eq_evalByteSpongeFast]
    decide +kernel
  refine ⟨?_, hflip, ?_⟩
  · rw [fips202_sha3_256_empty_and_abc.2, hshake32]
    decide
  · rw [fips202_sha3_256_empty_and_abc.2, hflip]
    decide

end CslibFrontierTests.Crypto.Vectors.FIPS202Sha3AndShake
