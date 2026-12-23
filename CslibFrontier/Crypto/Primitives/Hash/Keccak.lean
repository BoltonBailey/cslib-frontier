/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import CslibFrontier.Foundations.Data.BitString.Binary
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.ToChunks

/-!
# Keccak-p[1600, 24], SHA3-256, SHA3-512 and byte-aligned SHAKE

This module implements the concrete permutation and byte-aligned extendable-output function from
[NIST FIPS 202][NISTFIPS202]. The state is a `5 × 5` array of 64-bit lanes. Lane bit `z` is the
standard's `A[x, y, z]`, and a flat state bit at position `64 * (5 * y + x) + z` maps to that
coordinate (Sections 3.1.2--3.1.3). The five round steps follow Algorithms 1--7 and Tables 1--2
in Sections 3.2--3.3; `keccakP1600Rounds24` is Algorithm 8's underlying function as specified in
Section 4.

`byteSponge` implements Algorithms 8--9 for byte-aligned messages at any lane-aligned
Keccak-p[1600] rate/capacity split and explicit domain-separation suffix. Bytes are expanded least
significant bit first, matching NIST's official example state dumps; the suffix and `pad10*1` are
appended; rate blocks are processed by the existing `Cslib.Crypto.Sponge.hashBlocks`; and output
bytes are assembled in the same convention. `sha3256` uses the 1088-bit rate (`shake256Layout`),
suffix `01`, and a 32-byte output; `sha3512` uses the 576-bit rate, suffix `01`, and a 64-byte
output. `shake256` uses the 1088-bit rate and suffix `1111`; SHAKE128 specializes the same
machinery in `CslibFrontier.Crypto.Primitives.Hash.Keccak.SHAKE128`.

This is a checked executable specification, not a constant-time or efficient implementation, a
cryptographic security proof, or a claim of validation under FIPS 202. It maps to the published
August 2015 standard and does not claim agreement with a future revision or with FN-DSA / FIPS 206.

## Main definitions

* `Cslib.Crypto.Keccak.State`: a `5 × 5` array of 64-bit lanes.
* `Cslib.Crypto.Keccak.SpongeLayout`, `SpongeView`: a lane-aligned rate/capacity split.
* `Cslib.Crypto.Keccak.theta`, `rho`, `pi`, `chi`, `iota`: the five FIPS 202 round steps.
* `Cslib.Crypto.Keccak.keccakP1600Rounds24`: the 24-round state transformation.
* `Cslib.Crypto.Keccak.keccakP1600Rounds24View`: the transformation on a selected sponge split.
* `Cslib.Crypto.Keccak.byteBitsLE`, `bytesToBitsLE`, `bitsToByteLE`: the explicit FIPS 202
  least-significant-bit-first byte boundary.
* `Cslib.Crypto.Keccak.rateBytesFor`, `squeezeBytesFor`, `byteSponge`: shared byte-aligned sponge
  machinery parameterized by the layout and domain-separation suffix.
* `Cslib.Crypto.Keccak.sha3256`: byte-aligned SHA3-256.
* `Cslib.Crypto.Keccak.sha3512`: byte-aligned SHA3-512.
* `Cslib.Crypto.Keccak.shake256`: byte-aligned SHAKE256 with an output length in bytes.

## Main results

* `Cslib.Crypto.Keccak.bitsToByteLE_byteBitsLE`, `byteBitsLE_bitsToByteLE`: the byte boundary
  round trips.
* `Cslib.Crypto.Keccak.toSpongeView_ofSpongeView`, `ofSpongeView_toSpongeView`: the selected state
  views are inverse.
* `Cslib.Crypto.Keccak.length_byteSponge`, `take_byteSponge`: the shared sponge has the requested
  length and preserves prefixes for a fixed suffix.
* `Cslib.Crypto.Keccak.length_sha3256`: SHA3-256 returns exactly 32 bytes.
* `Cslib.Crypto.Keccak.length_sha3512`: SHA3-512 returns exactly 64 bytes.
* `Cslib.Crypto.Keccak.length_shake256`, `take_shake256`: SHAKE256 returns exactly the requested
  byte count, and longer requests preserve the preceding XOF bytes.

## Implementation notes

* **Materialized lane vector**: `State` is `Vector Lane 25` in FIPS 202 flat order `5 * y + x`,
  materializing all 25 lanes once per round so 24-round evaluation avoids exponential thunk
  duplication.
* **Parameterized lane-aligned adapter**: `SpongeLayout` and `SpongeView` expose any rate/capacity
  split along 64-bit lane boundaries (`ofSpongeView`, `toSpongeView`), allowing SHA3-256, SHA3-512,
  SHAKE256, and SHAKE128 to share a single byte-sponge core (`bitSponge`, `byteSponge`, `byteXof`).
* **Explicit LSB-first byte boundary**: `byteBitsLE`, `bitsToByteLE`, and `fixedBytesEquivBitsLE`
  convert bytes least-significant bit first, matching FIPS 202 and NIST reference state dumps.

## References

* [National Institute of Standards and Technology, *SHA-3 Standard: Permutation-Based Hash and
  Extendable-Output Functions*, FIPS PUB 202, August 2015][NISTFIPS202], Sections 3.1.2--3.3,
  Algorithms 1--9, Tables 1--2 and Sections 6.1--6.2.
* NIST, [official SHAKE256 examples for the 0-bit and 1600-bit
  messages](https://csrc.nist.gov/projects/cryptographic-standards-and-guidelines/example-values).
-/

public section

namespace Cslib.Crypto.Keccak

open Cslib
open Cslib.ForMathlib.List (length_toChunks toChunks_of_ne_nil)

/-- A 64-bit lane in the Keccak-p[1600] state. Bit-vector position zero is coordinate `z = 0`. -/
abbrev Lane := BitVec 64

/-- The 25 lanes of a Keccak-p[1600] state in FIPS 202's flat order `5 * y + x`.

The vector representation makes each round materialize all lanes once. This avoids the exponential
recomputation that would result from composing 24 rounds as nested state functions. -/
abbrev State := Vector Lane 25

/-- A lane-aligned rate/capacity split of the 25-lane Keccak-p[1600] state. -/
structure SpongeLayout where
  /-- The number of 64-bit lanes exposed by the rate. -/
  rateLanes : ℕ
  /-- The number of 64-bit lanes retained as capacity. -/
  capacityLanes : ℕ
  /-- A byte XOF has a nonempty rate. -/
  rate_pos : 0 < rateLanes
  /-- Rate and capacity together fill the Keccak-p[1600] state. -/
  lane_count : rateLanes + capacityLanes = 25
  deriving DecidableEq

/-- The rate and capacity bit-string views selected by a lane-aligned sponge layout. -/
abbrev SpongeView (layout : SpongeLayout) :=
  BitString (64 * layout.rateLanes) × BitString (64 * layout.capacityLanes)

/-- The SHA3-512 layout: nine rate lanes and sixteen capacity lanes. -/
@[expose] def sha3512Layout : SpongeLayout := ⟨9, 16, by decide, by decide⟩

/-- The SHAKE256 layout: 17 rate lanes and eight capacity lanes. -/
@[expose] def shake256Layout : SpongeLayout := ⟨17, 8, by decide, by decide⟩

/-- The sponge rate and capacity views used by SHAKE256. -/
abbrev SpongeState := SpongeView shake256Layout

/-- Reduce a natural-number state coordinate modulo five. -/
@[expose] def coordinate (n : ℕ) : Fin 5 :=
  ⟨n % 5, Nat.mod_lt _ (by decide)⟩

/-- The flat FIPS 202 lane index corresponding to state coordinates `(x, y)`. -/
@[expose] def laneIndex (x y : Fin 5) : Fin 25 :=
  ⟨5 * y.val + x.val, by omega⟩

/-- Read the Keccak state lane `A[x, y]`. -/
@[expose] def getLane (A : State) (x y : Fin 5) : Lane :=
  A.get (laneIndex x y)

/-- The rotation offset for lane `(x, y)`, from FIPS 202 Table 2, reduced modulo 64. -/
@[expose] def rotationOffset (x y : Fin 5) : ℕ :=
  [0, 1, 62, 28, 27,
    36, 44, 6, 55, 20,
    3, 10, 43, 25, 39,
    41, 45, 15, 21, 8,
    18, 2, 61, 56, 14].getD (5 * y.val + x.val) 0

/-- The 24 round constants for Keccak-f[1600], in round order. -/
@[expose] def roundConstants : List Lane :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808A,
    0x8000000080008000, 0x000000000000808B, 0x0000000080000001,
    0x8000000080008081, 0x8000000000008009, 0x000000000000008A,
    0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800A, 0x800000008000000A, 0x8000000080008081,
    0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- FIPS 202 Algorithm 1, the column-parity step `θ`. -/
@[expose] def theta (A : State) : State :=
  let column : Vector Lane 5 := Vector.ofFn fun x =>
    getLane A x 0 ^^^ getLane A x 1 ^^^ getLane A x 2 ^^^ getLane A x 3 ^^^ getLane A x 4
  let delta : Vector Lane 5 := Vector.ofFn fun x =>
    column.get (coordinate (x.val + 4)) ^^^
      (column.get (coordinate (x.val + 1))).rotateLeft 1
  Vector.ofFn fun lane =>
    A.get lane ^^^ delta.get (coordinate lane.val)

/-- FIPS 202 Algorithm 2, the lane-rotation step `ρ`. -/
@[expose] def rho (A : State) : State :=
  Vector.ofFn fun lane =>
    let x := coordinate lane.val
    let y : Fin 5 := ⟨lane.val / 5, by omega⟩
    (A.get lane).rotateLeft (rotationOffset x y)

/-- FIPS 202 Algorithm 3, the lane-permutation step `π`. -/
@[expose] def pi (A : State) : State :=
  Vector.ofFn fun lane =>
    let x := coordinate lane.val
    let y : Fin 5 := ⟨lane.val / 5, by omega⟩
    getLane A (coordinate (x.val + 3 * y.val)) x

/-- FIPS 202 Algorithm 4, the nonlinear row step `χ`. -/
@[expose] def chi (A : State) : State :=
  Vector.ofFn fun lane =>
    let x := coordinate lane.val
    let y : Fin 5 := ⟨lane.val / 5, by omega⟩
    getLane A x y ^^^
      ((~~~ getLane A (coordinate (x.val + 1)) y) &&&
        getLane A (coordinate (x.val + 2)) y)

/-- FIPS 202 Algorithm 6, the round-constant step `ι`. -/
@[expose] def iota (constant : Lane) (A : State) : State :=
  Vector.ofFn fun lane =>
    if lane.val = 0 then A.get lane ^^^ constant else A.get lane

/-- One FIPS 202 round: `ι ∘ χ ∘ π ∘ ρ ∘ θ`. -/
@[expose] def round (constant : Lane) (A : State) : State :=
  iota constant (chi (pi (rho (theta A))))

/-- FIPS 202 `KECCAK-p[1600, 24]`, equivalently `KECCAK-f[1600]`, on lane arrays. -/
@[expose] def keccakP1600Rounds24 (A : State) : State :=
  roundConstants.foldl (fun state constant => round constant state) A

/-- Pack 64 least-significant-bit-first coordinates into a lane. -/
@[expose] def laneOfBits (bits : BitString 64) : Lane :=
  BitVec.ofFin (BitString.equivFin 64 bits)

/-- Reading an in-range coordinate of `laneOfBits` returns the corresponding input bit. -/
theorem getLsbD_laneOfBits (bits : BitString 64) (i : ℕ) (hi : i < 64) :
    (laneOfBits bits).getLsbD i = bits ⟨i, hi⟩ := by
  rw [laneOfBits, BitVec.getLsbD_ofFin]
  exact BitString.testBit_equivFin bits ⟨i, hi⟩

/-! ### Shared lane-aligned sponge adapter -/

/-- Convert a lane-aligned rate/capacity split into the FIPS 202 lane array. -/
@[expose] def ofSpongeView (layout : SpongeLayout) (state : SpongeView layout) : State :=
  Vector.ofFn fun lane =>
    if hlane : lane.val < layout.rateLanes then
      laneOfBits fun z => state.1 ⟨64 * lane.val + z.val, by omega⟩
    else
      laneOfBits fun z => state.2 ⟨64 * (lane.val - layout.rateLanes) + z.val, by
        have hlaneVal := lane.isLt
        have hlayout := layout.lane_count
        omega⟩

/-- Convert the FIPS 202 lane array into a selected rate/capacity split. -/
@[expose] def toSpongeView (layout : SpongeLayout) (A : State) : SpongeView layout :=
  (fun i =>
      (A.get ⟨i.val / 64, by
        have hi := i.isLt
        have hlayout := layout.lane_count
        omega⟩).getLsbD (i.val % 64),
    fun i =>
      (A.get ⟨layout.rateLanes + i.val / 64, by
        have hi := i.isLt
        have hlayout := layout.lane_count
        omega⟩).getLsbD (i.val % 64))

section SpongeViewTheorems

variable (layout : SpongeLayout) (state : SpongeView layout)

/-- A rate lane reads the corresponding 64 rate coordinates. -/
theorem get_ofSpongeView_rate (lane : Fin 25) (h : lane.val < layout.rateLanes) :
    (ofSpongeView layout state).get lane =
      laneOfBits fun z => state.1 ⟨64 * lane.val + z.val, by omega⟩ := by
  change (ofSpongeView layout state)[lane.val] = _
  simp [ofSpongeView, h]

/-- A capacity lane reads the corresponding 64 capacity coordinates. -/
theorem get_ofSpongeView_capacity (lane : Fin 25) (h : ¬lane.val < layout.rateLanes) :
    (ofSpongeView layout state).get lane =
      laneOfBits fun z => state.2 ⟨64 * (lane.val - layout.rateLanes) + z.val, by
        have hlayout := layout.lane_count
        omega⟩ := by
  change (ofSpongeView layout state)[lane.val] = _
  simp [ofSpongeView, h]

/-- Converting a selected sponge view to lanes and back preserves every state bit. -/
theorem toSpongeView_ofSpongeView :
    toSpongeView layout (ofSpongeView layout state) = state := by
  ext i
  · simp only [toSpongeView]
    rw [get_ofSpongeView_rate layout state _ (Nat.div_lt_of_lt_mul i.isLt),
      getLsbD_laneOfBits _ _ (Nat.mod_lt _ (by decide))]
    exact congrArg state.1 (Fin.ext (Nat.div_add_mod i.val 64))
  · simp only [toSpongeView]
    rw [get_ofSpongeView_capacity layout state _ (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      getLsbD_laneOfBits _ _ (Nat.mod_lt _ (by decide))]
    exact congrArg state.2 (Fin.ext (by
      simpa [Nat.add_sub_cancel_left] using Nat.div_add_mod i.val 64))

/-- Converting a lane state to a selected sponge view and back preserves every lane. -/
theorem ofSpongeView_toSpongeView (A : State) :
    ofSpongeView layout (toSpongeView layout A) = A := by
  refine Vector.ext fun lane hlane => BitVec.eq_of_getLsbD_eq fun z hz => ?_
  change ((ofSpongeView layout (toSpongeView layout A)).get ⟨lane, hlane⟩).getLsbD z =
    (A.get ⟨lane, hlane⟩).getLsbD z
  have hmod (m : ℕ) : (64 * m + z) % 64 = z := by omega
  have hdiv (m : ℕ) : (64 * m + z) / 64 = m := by omega
  by_cases hrate : lane < layout.rateLanes
  · rw [get_ofSpongeView_rate layout _ _ hrate, getLsbD_laneOfBits _ z hz]
    simp [toSpongeView, hmod, hdiv]
  · rw [get_ofSpongeView_capacity layout _ _ hrate, getLsbD_laneOfBits _ z hz]
    simp [toSpongeView, hmod, hdiv, Nat.add_sub_of_le (Nat.le_of_not_lt hrate)]

end SpongeViewTheorems

/-- Keccak-p[1600, 24] on a lane-aligned sponge view. -/
@[expose] def keccakP1600Rounds24View (layout : SpongeLayout) (state : SpongeView layout) :
    SpongeView layout :=
  toSpongeView layout (keccakP1600Rounds24 (ofSpongeView layout state))

/-! ### Shared byte-aligned sponge machinery -/

/-- Expand a byte into FIPS 202 bit-string order, least significant bit first. -/
@[expose] def byteBitsLE (byte : Fin 256) : List Bool :=
  BitString.lowBits 8 byte.val

/-- Expand a byte string into FIPS 202 bit-string order. -/
@[expose] def bytesToBitsLE (bytes : List (Fin 256)) : List Bool :=
  bytes.flatMap byteBitsLE

/-- Each serialized FIPS 202 byte contributes exactly eight bits. -/
theorem length_bytesToBitsLE (bytes : List (Fin 256)) :
    (bytesToBitsLE bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b tail ih =>
    change (byteBitsLE b ++ bytesToBitsLE tail).length = _
    simp only [List.length_append, byteBitsLE, BitString.length_lowBits, ih, List.length_cons]
    lia

/-- FIPS 202 Algorithm 9, `pad10*1(x, m)`. -/
@[expose] def pad10star1 (x m : ℕ) : List Bool :=
  true :: List.replicate ((x - (m + 2) % x) % x) false ++ [true]

/-- Pack the first eight least-significant-bit-first coordinates into a byte. -/
@[expose] def bitsToByteLE (bits : List Bool) : Fin 256 :=
  ⟨BitString.lsbValue (bits.take 8), by
    exact Nat.lt_of_lt_of_le (BitString.lsbValue_lt (bits.take 8))
      (Nat.pow_le_pow_right (by decide) (List.length_take_le 8 bits))⟩

/-- Expanding one byte least-significant bit first and reading it back recovers the byte. -/
@[simp] theorem bitsToByteLE_byteBitsLE (byte : Fin 256) :
    bitsToByteLE (byteBitsLE byte) = byte := by
  apply Fin.ext
  change BitString.lsbValue ((BitString.lowBits 8 byte.val).take 8) = byte.val
  rw [List.take_of_length_le (by simp)]
  exact BitString.lsbValue_lowBits (by simp)

/-- Reading an eight-bit word as a byte and expanding it recovers the word. -/
@[simp] theorem byteBitsLE_bitsToByteLE (bits : List Bool) (h : bits.length = 8) :
    byteBitsLE (bitsToByteLE bits) = bits := by
  change BitString.lowBits 8 (BitString.lsbValue (bits.take 8)) = bits
  rw [List.take_of_length_le (by omega)]
  simpa [h] using BitString.lowBits_lsbValue bits

/-- Packing an aligned bit string eight bits at a time and expanding recovers the string. -/
theorem bytesToBitsLE_toChunks {bits : List Bool} (h : 8 ∣ bits.length) :
    bytesToBitsLE ((bits.toChunks 8).map bitsToByteLE) = bits := by
  induction hn : bits.length using Nat.strong_induction_on generalizing bits with
  | _ n ih =>
    obtain rfl | hne := eq_or_ne bits []
    · have hnil : ([] : List Bool).toChunks 8 = [] :=
        List.eq_nil_of_length_eq_zero ((length_toChunks (by decide) []).trans rfl)
      simp only [hnil, List.map_nil, bytesToBitsLE, List.flatMap_nil]
    · have hle : 8 ≤ bits.length := Nat.le_of_dvd (List.length_pos_iff.mpr hne) h
      rw [toChunks_of_ne_nil (by decide) hne, List.map_cons, bytesToBitsLE, List.flatMap_cons,
        byteBitsLE_bitsToByteLE _ (by simp [hle])]
      change bits.take 8 ++ bytesToBitsLE (((bits.drop 8).toChunks 8).map bitsToByteLE) = bits
      rw [ih _ (List.length_drop ▸ hn ▸ Nat.sub_lt (List.length_pos_iff.mpr hne) (by decide))
        (List.length_drop ▸ Nat.dvd_sub h (dvd_refl 8)) rfl, List.take_append_drop]

/-- Little-endian expansion preserves all the information in a byte string. -/
theorem bytesToBitsLE_injective : Function.Injective bytesToBitsLE := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => exact Eq.symm (by simpa [length_bytesToBitsLE] using congrArg List.length h)
  | cons a xs ih =>
    cases ys with
    | nil => simpa [length_bytesToBitsLE] using congrArg List.length h
    | cons b ys =>
      change byteBitsLE a ++ bytesToBitsLE xs = byteBitsLE b ++ bytesToBitsLE ys at h
      obtain ⟨head, tail⟩ := List.append_inj h (by simp [byteBitsLE])
      have hab : a = b := by simpa using congrArg bitsToByteLE head
      rw [hab, ih tail]

private theorem listRow_bytesToBitsLE {d : ℕ} (D : FixedBytes d) (i : Fin d) :
    BitString.listRow 8 i.val (bytesToBitsLE D.toList) = byteBitsLE (D i) := by
  simpa only [List.append_nil, bytesToBitsLE, FixedBytes.toList, List.getElem_ofFn, Fin.eta] using
    BitString.listRow_flatMap_append (width := 8) byteBitsLE D.toList
      (fun _ _ => by simp [byteBitsLE]) [] i.val ((FixedBytes.length_toList D).symm ▸ i.isLt)

/-- The FIPS 202 little-endian bijection between a fixed byte string and its bit register. -/
def fixedBytesEquivBitsLE (d : ℕ) : FixedBytes d ≃ BitString (8 * d) where
  toFun D := BitString.ofList _ (bytesToBitsLE D.toList)
  invFun bits i :=
    bitsToByteLE (List.ofFn fun bit : Fin 8 => bits ⟨8 * i.val + bit.val, by omega⟩)
  left_inv D := by
    funext i
    dsimp only
    rw [← bitsToByteLE_byteBitsLE (D i), ← listRow_bytesToBitsLE D i]
    congr 1
    refine List.ext_getElem (by simp) fun b hb _ => ?_
    rw [List.getElem_ofFn, BitString.getElem_listRow (by simpa only [List.length_ofFn] using hb)]
    simp only [BitString.ofList, Nat.mul_comm]
  right_inv bits := by
    funext idx
    have hr : idx.val % 8 < 8 := Nat.mod_lt _ (by decide)
    let bytes : FixedBytes d := fun i =>
      bitsToByteLE (List.ofFn fun bit : Fin 8 => bits ⟨8 * i.val + bit.val, by omega⟩)
    have hb := congrArg (fun l => l.getD (idx.val % 8) false)
      (listRow_bytesToBitsLE bytes ⟨idx.val / 8, by omega⟩)
    rw [BitString.getD_listRow hr] at hb
    -- Split `idx` into its byte index `idx / 8` and intra-byte bit offset `idx % 8`.
    change (bytesToBitsLE bytes.toList).getD idx.val false = bits idx
    rw [← Nat.div_add_mod' idx.val 8, hb, byteBitsLE_bitsToByteLE _ (by simp)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr, ↓reduceDIte, Option.getD_some]
    exact congrArg bits (Fin.ext (Nat.div_add_mod idx.val 8))

/-- The register has precisely the bits that the underlying SHAKE byte stream returns. -/
theorem ofFn_fixedBytesEquivBitsLE {d : ℕ} (D : FixedBytes d) :
    List.ofFn (fixedBytesEquivBitsLE d D) = bytesToBitsLE D.toList :=
  BitString.ofFn_ofList (by rw [length_bytesToBitsLE, FixedBytes.length_toList])

/-- The first `n` bytes expand to the first `8 * n` bits, including truncated inputs. -/
theorem bytesToBitsLE_take (xs : List (Fin 256)) (n : ℕ) :
    bytesToBitsLE (xs.take n) = (bytesToBitsLE xs).take (8 * n) :=
  (List.take_flatMap_of_forall_length_eq n (fun _ _ => BitString.length_lowBits 8 _)).symm

/-- Read the rate selected by `layout` as consecutive little-endian bytes. -/
@[expose] def rateBytesFor (layout : SpongeLayout) (rate : BitString (64 * layout.rateLanes)) :
    List (Fin 256) :=
  List.ofFn fun byte : Fin (8 * layout.rateLanes) =>
    bitsToByteLE (List.ofFn fun bit : Fin 8 => rate ⟨8 * byte.val + bit.val, by omega⟩)

/-- A lane-aligned rate exposes eight bytes per lane. -/
@[simp] theorem length_rateBytesFor (layout : SpongeLayout)
    (rate : BitString (64 * layout.rateLanes)) :
    (rateBytesFor layout rate).length = 8 * layout.rateLanes := by
  simp only [rateBytesFor, List.length_ofFn]

/-- Absorb padded blocks and expose `count` squeezed rate states as bytes. -/
@[expose] def squeezeBytesFor (layout : SpongeLayout)
    (blocks : List (BitString (64 * layout.rateLanes))) (count : ℕ) : List (Fin 256) :=
  (Sponge.hashBlocks (keccakP1600Rounds24View layout) Prod.fst count blocks).flatMap
    (rateBytesFor layout)

/-- `count` squeezing blocks contain `8 * rateLanes * count` bytes. -/
@[simp] theorem length_squeezeBytesFor (layout : SpongeLayout)
    (blocks : List (BitString (64 * layout.rateLanes))) (count : ℕ) :
    (squeezeBytesFor layout blocks count).length = (8 * layout.rateLanes) * count := by
  rw [squeezeBytesFor, List.length_flatMap_of_forall_length_eq (fun b _ =>
    length_rateBytesFor layout b), Sponge.hashBlocks, Sponge.length_squeeze, Nat.mul_comm]

/-- Requesting more squeezing blocks preserves every byte of the earlier blocks. -/
theorem take_squeezeBytesFor (layout : SpongeLayout)
    (blocks : List (BitString (64 * layout.rateLanes))) {m n : ℕ} (h : m ≤ n) :
    (squeezeBytesFor layout blocks n).take ((8 * layout.rateLanes) * m) =
      squeezeBytesFor layout blocks m := by
  rw [squeezeBytesFor,
    List.take_flatMap_of_forall_length_eq m (fun state _ => length_rateBytesFor layout state),
    Sponge.take_hashBlocks _ _ h, squeezeBytesFor]

/-- Absorb an arbitrary bit string with a distinguished suffix and FIPS 202 padding, then
squeeze the requested number of little-endian bytes. -/
@[expose] def bitSponge (layout : SpongeLayout) (suffix : List Bool)
    (input : List Bool) (outputBytes : ℕ) :
    List (Fin 256) :=
  let suffixed := input ++ suffix
  let padded := suffixed ++ pad10star1 (64 * layout.rateLanes) suffixed.length
  let blocks := BitString.toBlocks (64 * layout.rateLanes) padded
  let rateBytes := 8 * layout.rateLanes
  let outputBlockCount := outputBytes ⌈/⌉ rateBytes
  (squeezeBytesFor layout blocks outputBlockCount).take outputBytes

/-- Byte-aligned Keccak sponge with the rate and capacity selected by `layout` and the supplied
domain-separation suffix, whose bits are listed in FIPS 202 bit-string order.

The output length is measured in bytes. The input bytes and output bytes are little-endian at the
bit boundary, and FIPS 202's `pad10*1` follows the suffix. -/
@[expose] def byteSponge (layout : SpongeLayout) (suffix : List Bool)
    (input : List (Fin 256)) (outputBytes : ℕ) :
    List (Fin 256) :=
  bitSponge layout suffix (bytesToBitsLE input) outputBytes

section ByteSpongeTheorems

variable (layout : SpongeLayout) (suffix : List Bool)

/-- An arbitrary bit-string input produces exactly the requested number of output bytes. -/
@[simp] theorem length_bitSponge (input : List Bool) (outputBytes : ℕ) :
    (bitSponge layout suffix input outputBytes).length = outputBytes := by
  rw [bitSponge, List.length_take, length_squeezeBytesFor, Nat.min_eq_left]
  exact le_smul_ceilDiv (Nat.mul_pos (by decide) layout.rate_pos)

/-- A byte-aligned sponge returns exactly the requested byte count. -/
@[simp] theorem length_byteSponge (input : List (Fin 256)) (outputBytes : ℕ) :
    (byteSponge layout suffix input outputBytes).length = outputBytes :=
  length_bitSponge layout suffix (bytesToBitsLE input) outputBytes

/-- On arbitrary bit-string inputs, shorter sponge outputs are prefixes of longer ones. -/
theorem take_bitSponge (input : List Bool) {m n : ℕ} (h : m ≤ n) :
    (bitSponge layout suffix input n).take m = bitSponge layout suffix input m := by
  rw [bitSponge, List.take_take, Nat.min_eq_left h, bitSponge]
  -- Truncating `n`'s squeezed blocks to `m`'s block count preserves the first `m` bytes.
  have hrate : 0 < 8 * layout.rateLanes := Nat.mul_pos (by decide) layout.rate_pos
  have hk := (gc_smul_ceilDiv hrate).monotone_l h
  have hm : m ≤ (8 * layout.rateLanes) * (m ⌈/⌉ (8 * layout.rateLanes)) :=
    le_smul_ceilDiv hrate
  calc
    (squeezeBytesFor layout _ (n ⌈/⌉ (8 * layout.rateLanes))).take m =
        ((squeezeBytesFor layout _ (n ⌈/⌉ (8 * layout.rateLanes))).take
          ((8 * layout.rateLanes) * (m ⌈/⌉ (8 * layout.rateLanes)))).take m := by
      rw [List.take_take, Nat.min_eq_left hm]
    _ = (squeezeBytesFor layout _ (m ⌈/⌉ (8 * layout.rateLanes))).take m := by
      rw [take_squeezeBytesFor _ _ hk]

/-- For a fixed suffix, byte-aligned sponge output is prefix-consistent across requested lengths. -/
theorem take_byteSponge (input : List (Fin 256)) {m n : ℕ} (h : m ≤ n) :
    (byteSponge layout suffix input n).take m = byteSponge layout suffix input m :=
  take_bitSponge layout suffix (bytesToBitsLE input) h

end ByteSpongeTheorems

/-- Byte-aligned SHAKE with the rate and capacity selected by `layout`.

The output length is measured in bytes. Every specialization uses the SHAKE suffix `1111` and
FIPS 202's `pad10*1`; `layout` changes only the rate/capacity split. -/
@[expose] def byteXof (layout : SpongeLayout) (input : List (Fin 256)) (outputBytes : ℕ) :
    List (Fin 256) :=
  byteSponge layout [true, true, true, true] input outputBytes

/-- A byte-aligned XOF returns exactly the requested byte count. -/
@[simp] theorem length_byteXof (layout : SpongeLayout) (input : List (Fin 256))
    (outputBytes : ℕ) : (byteXof layout input outputBytes).length = outputBytes := by
  simp [byteXof]

/-- Byte-aligned XOF output is prefix-consistent across requested lengths. -/
theorem take_byteXof (layout : SpongeLayout) (input : List (Fin 256)) {m n : ℕ} (h : m ≤ n) :
    (byteXof layout input n).take m = byteXof layout input m := by
  simpa [byteXof] using take_byteSponge layout [true, true, true, true] input h

/-! ### SHA3-256 specialization -/

/-- Byte-aligned SHA3-256 from FIPS 202 Section 6.1.

The input bytes use the explicit little-endian bit convention of `bytesToBitsLE`. The sponge uses
the 1088-bit rate and 512-bit capacity of `shake256Layout`, the SHA-3 domain separator `01`
(`[false, true]`) in FIPS bit-string order, and a 32-byte digest. -/
@[expose] def sha3256 (input : List (Fin 256)) : List (Fin 256) :=
  byteSponge shake256Layout [false, true] input 32

/-- SHA3-256 returns exactly 32 bytes. -/
@[simp, scoped grind =] theorem length_sha3256 (input : List (Fin 256)) :
    (sha3256 input).length = 32 := by
  simp [sha3256]

/-! ### SHA3-512 specialization -/

/-- Byte-aligned SHA3-512 from FIPS 202 Section 6.1.

The input bytes use the explicit little-endian bit convention of `bytesToBitsLE`. The suffix is
the SHA-3 domain separator `01` in FIPS bit-string order, and the digest is 64 bytes. -/
@[expose] def sha3512 (input : List (Fin 256)) : List (Fin 256) :=
  byteSponge sha3512Layout [false, true] input 64

/-- SHA3-512 returns exactly 64 bytes. -/
@[simp] theorem length_sha3512 (input : List (Fin 256)) : (sha3512 input).length = 64 := by
  simp [sha3512]

/-! ### SHAKE256 specialization -/

/-- Convert the SHAKE256 rate/capacity split into the FIPS 202 lane array. -/
@[expose] def ofSpongeState (state : SpongeState) : State :=
  ofSpongeView shake256Layout state

/-- A SHAKE256 rate lane reads the corresponding 64 rate coordinates. -/
theorem get_ofSpongeState_rate (state : SpongeState) (lane : Fin 25) (h : lane.val < 17) :
    (ofSpongeState state).get lane =
      laneOfBits fun z => state.1 ⟨64 * lane.val + z.val, by
        change 64 * lane.val + z.val < 1088
        omega⟩ := by
  simpa [ofSpongeState, shake256Layout] using
    get_ofSpongeView_rate shake256Layout state lane h

/-- A SHAKE256 capacity lane reads the corresponding 64 capacity coordinates. -/
theorem get_ofSpongeState_capacity (state : SpongeState) (lane : Fin 25) (h : ¬lane.val < 17) :
    (ofSpongeState state).get lane =
      laneOfBits fun z => state.2 ⟨64 * (lane.val - 17) + z.val, by
        change 64 * (lane.val - 17) + z.val < 512
        omega⟩ := by
  simpa [ofSpongeState, shake256Layout] using
    get_ofSpongeView_capacity shake256Layout state lane h

/-- Convert the FIPS 202 lane array into SHAKE256's 1088-bit rate and 512-bit capacity split. -/
@[expose] def toSpongeState (A : State) : SpongeState :=
  toSpongeView shake256Layout A

/-- Converting a SHAKE256 sponge split to lanes and back preserves every state bit. -/
theorem toSpongeState_ofSpongeState (state : SpongeState) :
    toSpongeState (ofSpongeState state) = state := by
  simpa [toSpongeState, ofSpongeState] using toSpongeView_ofSpongeView shake256Layout state

/-- Converting a lane state to the SHAKE256 split and back preserves every lane. -/
theorem ofSpongeState_toSpongeState (A : State) :
    ofSpongeState (toSpongeState A) = A := by
  simpa [toSpongeState, ofSpongeState] using ofSpongeView_toSpongeView shake256Layout A

/-- FIPS 202 `KECCAK-p[1600, 24]` on SHAKE256's rate/capacity split. -/
@[expose] def keccakP1600Rounds24Sponge (state : SpongeState) : SpongeState :=
  keccakP1600Rounds24View shake256Layout state

/-- Read the 1088-bit SHAKE256 rate as 136 consecutive little-endian bytes. -/
@[expose] def rateBytes (rate : BitString 1088) : List (Fin 256) :=
  rateBytesFor shake256Layout rate

/-- One SHAKE256 rate block contains exactly 136 output bytes. -/
@[simp] theorem length_rateBytes (rate : BitString 1088) : (rateBytes rate).length = 136 := by
  simp [rateBytes, shake256Layout]

/-- Squeeze SHAKE256 rate states as bytes. -/
@[expose] def squeezeBytes (blocks : List (BitString 1088)) (count : ℕ) : List (Fin 256) :=
  squeezeBytesFor shake256Layout blocks count

/-- `count` SHAKE256 squeezing blocks contain exactly `136 * count` bytes. -/
@[simp] theorem length_squeezeBytes (blocks : List (BitString 1088)) (count : ℕ) :
    (squeezeBytes blocks count).length = 136 * count := by
  simp [squeezeBytes, shake256Layout]

/-- Requesting more SHAKE256 squeezing blocks preserves every byte of the earlier blocks. -/
theorem take_squeezeBytes (blocks : List (BitString 1088)) {m n : ℕ} (h : m ≤ n) :
    (squeezeBytes blocks n).take (136 * m) = squeezeBytes blocks m := by
  simpa [squeezeBytes, shake256Layout] using take_squeezeBytesFor shake256Layout blocks h

/-- Byte-aligned SHAKE256 from FIPS 202 Section 6.2. -/
@[expose] def shake256 (input : List (Fin 256)) (outputBytes : ℕ) : List (Fin 256) :=
  byteXof shake256Layout input outputBytes

/-- SHAKE256 returns exactly the requested number of bytes. -/
@[simp] theorem length_shake256 (input : List (Fin 256)) (outputBytes : ℕ) :
    (shake256 input outputBytes).length = outputBytes := by
  simp [shake256]

/-- SHAKE256 is prefix-consistent: requesting more output never changes preceding bytes. -/
theorem take_shake256 (input : List (Fin 256)) {m n : ℕ} (h : m ≤ n) :
    (shake256 input n).take m = shake256 input m := by
  simpa [shake256] using take_byteXof shake256Layout input h

end Cslib.Crypto.Keccak
