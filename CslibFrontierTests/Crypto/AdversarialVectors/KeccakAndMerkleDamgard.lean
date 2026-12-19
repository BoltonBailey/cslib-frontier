/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MerkleDamgard.LengthStrengthened
import CslibFrontier.Crypto.Primitives.Hash.Keccak

/-!
# Adversarial edge-case vectors: Keccak-p[1600] and length-strengthened Merkle–Damgård

Kernel-checked adversarial edge-case theorems for FIPS 202 `Keccak` primitives (`byteBitsLE`,
`bitsToByteLE`, `pad10star1`, `theta`, `rho`, `pi`, `chi`, `round`) and `n = 8` / 4-bit
length-strengthened Merkle–Damgård (`mdLengthPad`, `mdLengthBlocks`, `lengthStrengthenedMD`),
covering non-duplicated cases beyond `CslibFrontierTests/Crypto/{Keccak,MerkleDamgard}.lean` and
`CslibFrontierTests/Crypto/Vectors/SymmetricAndHash.lean`:

* LSB-first vs. big-endian byte-bit ordering (`byteBitsLE` vs. `byteBitsBE`) at `0x00`/`0x01`/
  `0x80`/`0xff`.
* `pad10star1` rate-boundary wraparound spill (`x - 2` vs. `x - 1`) at rates `16`, `576`, `1088`,
  and `1344`, plus leading pad bytes `0x06` (SHA-3) vs. `0x1f` (SHAKE) evaluated directly on
  `pad10star1`.
* All-zero Keccak state fixed by `theta`/`rho`/`pi`/`chi` until `iota` breaks symmetry, 1-bit
  round-0 avalanche, and non-origin `(1, 0)` `rho`/`pi` lane diffusion.
* Length-strengthened Merkle–Damgård `n = 8` block-spill boundaries (`3` vs. `4` bits),
  suffix-freeness against length extension, 1-bit delimiter/tamper separation, and concrete 1-bit
  message/key tamper on `lengthStrengthenedMD`.
-/

-- This test module exercises exported Keccak and Merkle–Damgård APIs and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AdversarialVectors.KeccakAndMerkleDamgard

open Cslib Cslib.Crypto Cslib.Crypto.Keccak

/-! ### Keccak-p[1600] bit order, pad10*1 spill, domain bytes, and round diffusion -/

/-- FIPS 202 LSB-first byte expansion handles `0x00` and `0xff`, reverses bit order relative to
big-endian `byteBitsBE` (`0x01` vs. `0x80`), and responds to 1-bit flips. -/
theorem keccak_byteBitsLE_edges_and_bitOrder :
    byteBitsLE 0x00 = List.replicate 8 false ∧
      byteBitsLE 0xff = List.replicate 8 true ∧
      byteBitsLE 0x01 ≠ byteBitsBE 0x01 ∧
      byteBitsLE 0x01 = byteBitsBE 0x80 ∧
      bitsToByteLE (byteBitsLE 0x00) ≠ bitsToByteLE (byteBitsLE 0x01) := by
  decide

/-- FIPS 202 `pad10*1(x, m)` boundary spill: at `m = x - 2` padding is the minimal 2-bit word
`[true, true]`, while at `m = x - 1` (one bit past) padding wraps into an entire extra `x`-bit
block (`x + 1` bits total). -/
theorem keccak_pad10star1_boundary_spill :
    pad10star1 16 14 = [true, true] ∧
      (pad10star1 16 15).length = 17 ∧
      (pad10star1 1344 1342).length = 2 ∧
      (pad10star1 1344 1343).length = 1345 ∧
      (pad10star1 1088 1086).length = 2 ∧
      (pad10star1 1088 1087).length = 1089 ∧
      (pad10star1 576 574).length = 2 ∧
      (pad10star1 576 575).length = 577 := by
  simp only [pad10star1, List.cons_append, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil]
  decide

/-- Reading the first byte of `pre ++ List.replicate n false ++ tail` only inspects the first
`8 - pre.length` zeros once `8 ≤ pre.length + n`. -/
private theorem bitsToByteLE_prefix_replicate_false (pre tail : List Bool) (k n : ℕ)
    (hpre : pre.length + k = 8) (hkn : k ≤ n) :
    bitsToByteLE (pre ++ List.replicate n false ++ tail) =
      bitsToByteLE (pre ++ List.replicate k false) := by
  have hsplit : List.replicate n false =
      List.replicate k false ++ List.replicate (n - k) false := by
    rw [← List.replicate_add, Nat.add_sub_of_le hkn]
  have hlen : (pre ++ List.replicate k false).length = 8 := by simp [hpre]
  have htake : (pre ++ List.replicate n false ++ tail).take 8 = pre ++ List.replicate k false := by
    rw [hsplit, ← List.append_assoc pre, List.append_assoc (pre ++ List.replicate k false)]
    exact List.take_left' hlen
  simp only [bitsToByteLE, htake, List.take_of_length_le hlen.le]

/-- Evaluating `pad10star1` directly with the SHA-3 (`01`) and SHAKE (`1111`) domain-separation
suffixes produces the distinct leading pad bytes `0x06` and `0x1f` on the empty message. -/
theorem keccak_domainSeparation_suffix_bytes :
    bitsToByteLE ([false, true] ++ pad10star1 576 2) = 0x06 ∧
      bitsToByteLE ([true, true, true, true] ++ pad10star1 1088 4) = 0x1f := by
  constructor
  · have h : [false, true] ++ pad10star1 576 2 =
        [false, true, true] ++ List.replicate 572 false ++ [true] := by
      simp only [pad10star1, show (576 - (2 + 2) % 576) % 576 = 572 by decide,
        List.cons_append, List.nil_append]
    rw [h, bitsToByteLE_prefix_replicate_false [false, true, true] [true] 5 572 rfl (by decide)]
    decide
  · have h : [true, true, true, true] ++ pad10star1 1088 4 =
        [true, true, true, true, true] ++ List.replicate 1082 false ++ [true] := by
      simp only [pad10star1, show (1088 - (4 + 2) % 1088) % 1088 = 1082 by decide,
        List.cons_append, List.nil_append]
    rw [h, bitsToByteLE_prefix_replicate_false [true, true, true, true, true] [true] 3 1082 rfl
      (by decide)]
    decide

/-- All-zero 25-lane Keccak-p[1600] state. -/
private def zeroKeccakState : Keccak.State := Vector.replicate 25 0

/-- Keccak-p[1600] state with a single bit set in lane `(0, 0)`. -/
private def oneBitKeccakState : Keccak.State :=
  Vector.ofFn fun lane => if lane.val = 0 then (1 : Keccak.Lane) else 0

/-- Zero-state symmetry and round-constant breaking: `theta`, `rho`, `pi`, and `chi` each fix the
all-zero Keccak state, while `iota` (round 0 constant `0x01`) breaks the zero fixed point. -/
theorem keccak_zeroState_fixed_until_iota :
    theta zeroKeccakState = zeroKeccakState ∧
      rho zeroKeccakState = zeroKeccakState ∧
      pi zeroKeccakState = zeroKeccakState ∧
      chi zeroKeccakState = zeroKeccakState ∧
      getLane (Keccak.round (roundConstants.getD 0 0) zeroKeccakState) 0 0 = 1 := by
  decide +kernel

/-- Single-bit tamper avalanche in Keccak-p[1600] round 0: flipping bit 0 of lane `(0, 0)` changes
the column-parity diffusion `theta` and the full round output. -/
theorem keccak_singleBit_tamper_round_avalanche :
    theta oneBitKeccakState ≠ theta zeroKeccakState ∧
      Keccak.round (roundConstants.getD 0 0) oneBitKeccakState ≠
        Keccak.round (roundConstants.getD 0 0) zeroKeccakState := by
  decide +kernel

/-- Keccak-p[1600] `rho` rotation and `pi` lane-permutation diffusion on non-origin lane `(1, 0)`:
`rotationOffset 1 0 = 1` rotates bit `0` to bit `1`, and `pi` relocates lane `(1, 0)` to `(0, 2)`.
-/
theorem keccak_rho_pi_nonOrigin_diffusion :
    let st : Keccak.State := Vector.ofFn fun lane => if lane.val = 1 then (1 : Keccak.Lane) else 0
    getLane (rho st) 1 0 = 2 ∧
      getLane (pi (rho st)) 0 2 = 2 ∧
      getLane (pi (rho st)) 1 0 = 0 := by
  decide +kernel

/-! ### Merkle–Damgård `n = 8` padding boundaries, suffix-freeness, and tamper -/

/-- Off-by-one block boundaries of `mdLengthPad` at block size `n = 8` (4-bit length field): empty
and 3-bit inputs fit in 1 block (`8` bits), 4-bit inputs spill to 2 blocks (`16` bits), and
all-ones inputs stay separated from all-zero inputs of equal length. -/
theorem mdLengthPad_block_boundaries_n8 :
    mdLengthBlockCount 8 [] = 1 ∧
      (mdLengthPad 8 []).length = 8 ∧
      mdLengthBlockCount 8 [false, false, false] = 1 ∧
      (mdLengthPad 8 [false, false, false]).length = 8 ∧
      mdLengthBlockCount 8 [false, false, false, false] = 2 ∧
      (mdLengthPad 8 [false, false, false, false]).length = 16 ∧
      mdLengthBlockCount 8 (List.replicate 3 true) = 1 ∧
      mdLengthBlockCount 8 (List.replicate 4 true) = 2 ∧
      mdLengthBlocks 8 (List.replicate 3 true) ≠ mdLengthBlocks 8 (List.replicate 3 false) := by
  decide

/-- Suffix-freeness, single-bit tamper, trailing-zero extension, and `1`-delimiter injection
separation in `mdLengthBlocks 8` within the valid block-count domain (`< 16` blocks). -/
theorem mdLengthBlocks_lengthExtension_suffix_and_tamper_n8 :
    ¬ (mdLengthBlocks 8 [true] <:+ mdLengthBlocks 8 [false, true]) ∧
      ¬ (mdLengthBlocks 8 [true] <:+ mdLengthBlocks 8 [true, false]) ∧
      mdLengthBlocks 8 [] ≠ mdLengthBlocks 8 [true] ∧
      mdLengthBlocks 8 [false] ≠ mdLengthBlocks 8 [true] ∧
      mdLengthBlocks 8 [true] ≠ mdLengthBlocks 8 [true, false] := by
  decide

/-- Toy 4-bit keyed compression function XORing key, chaining state, and rotated message block for
concrete `lengthStrengthenedMD` single-bit tamper checks. -/
private def toyCompress4 (k x : List Bool) : List Bool :=
  let c := x.take 4
  let m := x.drop 4
  let mRot := m.drop 1 ++ m.take 1
  List.zipWith Bool.xor k (List.zipWith Bool.xor c mRot)

/-- Flipping a single message bit or key bit changes the `lengthStrengthenedMD` digest under
`toyCompress4`. -/
theorem lengthStrengthenedMD_singleBit_tamper :
    let k : List Bool := [true, false, true, false]
    let k' : List Bool := [false, false, true, false]
    lengthStrengthenedMD toyCompress4 k [false] ≠ lengthStrengthenedMD toyCompress4 k [true] ∧
      lengthStrengthenedMD toyCompress4 k [true] ≠ lengthStrengthenedMD toyCompress4 k' [true] := by
  decide

end CslibFrontierTests.Crypto.AdversarialVectors.KeccakAndMerkleDamgard
