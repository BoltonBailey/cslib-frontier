/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Expansion

/-!
# Kernel-verified NIST FIPS 204 ML-DSA Codecs, Hints, Framing, and SHAKE Expansion Vectors

Pure-kernel (`decide` / `decide +kernel`, default `maxHeartbeats`) conformance test-vector suite
invoking canonical FIPS 204 [NISTFIPS204] definitions in `FIPS204.Encoding` and `FIPS204.Expansion`
directly (zero local redefinitions, zero `native_decide`, zero `sorry`). All vectors are
**spec-derived NIST FIPS 204 vectors** (Tables 1–2; Algorithms 6, 8, 14–15, 17, 19–22, 25–27,
29–31), independently cross-checked byte-for-byte against Python SHAKE128/SHAKE256 and a standalone
FIPS 204 reference (including bit-level Keccak-f[1600] for Algorithm 8 `representativeFromTr`).
Complements `CslibFrontierTests.Crypto.MLDSAFIPS204` with zero overlap (`MLDSAFIPS204` tests
symbolic unfolding `example`s, synthetic XOFs, and `#guard` checks on zero-digest `sampleInBall`,
zero-response `sigDecode`, and 5-byte `encodePublic`), proving kernel-verified theorems for:
(1) ML-DSA-44/65/87 parameters; (2) multi-width unsigned (`w = 10, 6, 4`) & signed (`η = 2, 4`,
`t₀`, `γ₁ = 2^17, 2^19`) bit packing; (3) sparse hint codecs + all five strict Algorithm 21
rejections; (4) key, commitment, & 2,420-byte non-zero signature framing + rejections; and
(5) real `Xofs.shake` (`SHAKE128`/`SHAKE256`) expansions.
-/

-- This test module verifies the exported FIPS 204 ML-DSA API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.FIPS204MldsaCodecs

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Crypto.MLDSA.FIPS204

/-! ### 1. Kernel-reducible proved-equivalent bridges for `toChunks 8`, `parse`, and `bitSponge` -/

private theorem vector_get_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
private def byteOf8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Byte :=
  Fin.ofNat 256 (b0.toNat + 2 * (b1.toNat + 2 * (b2.toNat + 2 * (b3.toNat +
    2 * (b4.toNat + 2 * (b5.toNat + 2 * (b6.toNat + 2 * b7.toNat)))))))
private def bitsToBytes8 : List Bool → List Byte
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    byteOf8 b0 b1 b2 b3 b4 b5 b6 b7 :: bitsToBytes8 rest
  | [] => []
  | rest => [Keccak.bitsToByteLE rest]
private theorem byteBitsLE_byteOf8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    Keccak.byteBitsLE (byteOf8 b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hb (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have heq : Keccak.bitsToByteLE [b0, b1, b2, b3, b4, b5, b6, b7] =
      byteOf8 b0 b1 b2 b3 b4 b5 b6 b7 := by
    apply Fin.ext
    simp only [Keccak.bitsToByteLE, List.take, BitString.lsbValue, byteOf8, Fin.val_ofNat]
    have := hb b0; have := hb b1; have := hb b2; have := hb b3
    have := hb b4; have := hb b5; have := hb b6; have := hb b7
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [← heq]; exact Keccak.byteBitsLE_bitsToByteLE _ rfl
private theorem bytesToBitsLE_bitsToBytes8 (xs : List Bool) (h8 : 8 ∣ xs.length) :
    Keccak.bytesToBitsLE (bitsToBytes8 xs) = xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] => rfl
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      have hlen : rest.length + 8 = n := by simp only [List.length_cons] at hn; omega
      obtain ⟨k, hk⟩ := h8
      change Keccak.byteBitsLE (byteOf8 b0 b1 b2 b3 b4 b5 b6 b7) ++
        Keccak.bytesToBitsLE (bitsToBytes8 rest) = _
      rw [byteBitsLE_byteOf8, ih rest.length (by omega) rest ⟨k - 1, by omega⟩ rfl]; rfl
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] => simp only [List.length_cons, List.length_nil] at h8; omega
private theorem bitsToBytes8_append {xs ys : List Bool} (hx : 8 ∣ xs.length) (hy : 8 ∣ ys.length) :
    bitsToBytes8 (xs ++ ys) = bitsToBytes8 xs ++ bitsToBytes8 ys :=
  Keccak.bytesToBitsLE_injective <| by
    rw [bytesToBitsLE_bitsToBytes8 _ (by rw [List.length_append]; exact dvd_add hx hy),
      Keccak.bytesToBitsLE, List.flatMap_append]
    exact congrArg₂ (· ++ ·) (bytesToBitsLE_bitsToBytes8 _ hx).symm
      (bytesToBitsLE_bitsToBytes8 _ hy).symm
private theorem bitsToBytes8_flatMap {α : Type*} (g : α → List Bool)
    (h8 : ∀ a, 8 ∣ (g a).length) : ∀ l : List α,
      bitsToBytes8 (l.flatMap g) = l.flatMap fun a => bitsToBytes8 (g a)
  | [] => rfl
  | a :: l => by
    have ht : 8 ∣ (l.flatMap g).length := by
      rw [List.length_flatMap]; exact List.dvd_sum fun _ hm => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm; exact h8 b
    simp only [List.flatMap_cons, bitsToBytes8_append (h8 a) ht, bitsToBytes8_flatMap g h8 l]
private theorem flatMap_assoc {α β γ : Type*} (f : α → List β) (g : β → List γ) :
    ∀ l : List α, (l.flatMap f).flatMap g = l.flatMap fun x => (f x).flatMap g
  | [] => rfl
  | _ :: l => by simp only [List.flatMap_cons, List.flatMap_append, flatMap_assoc f g l]
private theorem length_flatMap_lowBits {n : ℕ} (w : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).flatMap fun j => BitString.lowBits w (f j)).length = n * w := by
  simp only [List.length_flatMap, BitString.length_lowBits, List.map_const',
    List.length_finRange, List.sum_replicate_nat]
private theorem bytesToBitsLE_packCoeffs {rows : ℕ} (width : ℕ)
    (coeff : Fin rows → Fin 256 → ℕ) :
    Keccak.bytesToBitsLE (packCoeffs width coeff) = (List.finRange rows).flatMap fun i =>
      (List.finRange 256).flatMap fun j => BitString.lowBits width (coeff i j) := by
  unfold packCoeffs
  refine Keccak.bytesToBitsLE_toChunks ⟨rows * 32 * width, ?_⟩
  simp only [List.length_flatMap, BitString.length_lowBits, List.map_const', List.length_finRange,
    List.sum_replicate_nat]; ring
private def block8 (width : ℕ) (f : Fin 256 → ℕ) (q : Fin 32) : List Byte :=
  bitsToBytes8 ((List.finRange 8).flatMap fun r =>
    BitString.lowBits width (f ⟨8 * q.val + r.val, by omega⟩))
private theorem length_block8 (width : ℕ) (f : Fin 256 → ℕ) (q : Fin 32) :
    (block8 width f q).length = width := by
  have hlen := length_flatMap_lowBits width (fun r : Fin 8 => f ⟨8 * q.val + r.val, by omega⟩)
  have hb := congrArg List.length (bytesToBitsLE_bitsToBytes8 _ ⟨width, hlen⟩)
  rw [Keccak.length_bytesToBitsLE, hlen] at hb; exact Nat.eq_of_mul_eq_mul_left (by decide) hb
private theorem finRange256_eq_blocks8 :
    List.finRange 256 = (List.finRange 32).flatMap fun q =>
      (List.finRange 8).map fun r => (⟨8 * q.val + r.val, by omega⟩ : Fin 256) := by decide +kernel
private theorem finRange32_eq :
    List.finRange 32 = (0 : Fin 32) :: (1 : Fin 32) ::
      (List.finRange 30).map fun x => ⟨x.val + 2, by omega⟩ := by decide +kernel
private theorem packCoeffs_eq_blocks8 {rows : ℕ} (width : ℕ) (coeff : Fin rows → Fin 256 → ℕ) :
    packCoeffs width coeff = (List.finRange rows).flatMap fun i =>
      (List.finRange 32).flatMap (block8 width (coeff i)) := by
  have hb := bytesToBitsLE_packCoeffs width coeff
  have hl := congrArg List.length hb; rw [Keccak.length_bytesToBitsLE] at hl
  have h1 : packCoeffs width coeff = bitsToBytes8 ((List.finRange rows).flatMap fun i =>
      (List.finRange 256).flatMap fun j => BitString.lowBits width (coeff i j)) :=
    Keccak.bytesToBitsLE_injective
      (hb.trans (bytesToBitsLE_bitsToBytes8 _ ⟨(packCoeffs width coeff).length, hl.symm⟩).symm)
  rw [h1, bitsToBytes8_flatMap _ fun i => ⟨32 * width, by rw [length_flatMap_lowBits]; omega⟩]
  refine List.flatMap_congr fun i _ => ?_
  rw [finRange256_eq_blocks8, flatMap_assoc, bitsToBytes8_flatMap _ fun q =>
    ⟨width, by rw [List.flatMap_map]; exact length_flatMap_lowBits width _⟩]
  exact List.flatMap_congr fun q _ => by simp only [block8, List.flatMap_map]
private theorem packCoeffs_eq_blocks8_of_eq {rows : ℕ} (width : ℕ)
    (coeff : Fin rows → Fin 256 → ℕ) (spec : Fin rows → Fin 32 → List Byte)
    (h : ∀ i q, block8 width (coeff i) q = spec i q) :
    packCoeffs width coeff =
      (List.finRange rows).flatMap fun i => (List.finRange 32).flatMap (spec i) :=
  (packCoeffs_eq_blocks8 width coeff).trans <|
    List.flatMap_congr fun i _ => List.flatMap_congr fun q _ => h i q
private theorem block8_eq_const (width c : ℕ) (f : Fin 256 → ℕ) (q : Fin 32) (out : List Byte)
    (hf : ∀ r : Fin 8, f ⟨8 * q.val + r.val, by omega⟩ = c)
    (hc : block8 width (fun _ => c) 0 = out) : block8 width f q = out := by
  rw [← hc]; unfold block8; congr 1; exact List.flatMap_congr fun r _ => by rw [hf r]
private theorem get_unpackSigned_head (width upper : ℕ) (bytes : List Byte) (j : Fin 256)
    (k : ℕ) (hk : width * (j.val + 1) ≤ 8 * k) :
    ((unpackSigned 1 width upper bytes).get 0).get j =
      (upper : ZMod 8380417) -
        ↑(unpackCoeff (Keccak.bytesToBitsLE (bytes.take k)) width j.val) := by
  unfold unpackSigned unpackCoeff; rw [vector_get_ofFn, vector_get_ofFn]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, Array.toList_extract, List.toList_toArray,
    List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  congr 3; simp only [Keccak.bytesToBitsLE_take, List.drop_take, List.take_take]
  have h1 : width ≤ 8 * (32 * width * 1) - width * j.val := by
    have := j.isLt; have : width * j.val + width ≤ 8 * (32 * width * 1) := (by nlinarith); omega
  have h2 : width ≤ 8 * k - width * j.val := by
    have : width * j.val + width ≤ 8 * k := (by nlinarith); omega
  rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
private def parseFast : (bytes : List Byte) → (i n : ℕ) → Option (ChallengeRow.Trace i n)
  | tail, _, 0 => some (.done tail)
  | [], _, _ + 1 => none
  | b :: rest, i, k + 1 =>
    if h : i < b.val then (parseFast rest i (k + 1)).map (.reject b h)
    else (parseFast rest (i + 1) k).map (.accept b (Nat.le_of_not_gt h))
private theorem parse_eq_parseFast : ∀ (bytes : List Byte) (i n : ℕ),
    ChallengeRow.parse i n bytes = parseFast bytes i n
  | [], i, 0 => ChallengeRow.parse_zero i []
  | [], i, k + 1 => ChallengeRow.parse_nil i k
  | b :: rest, i, 0 => ChallengeRow.parse_zero i (b :: rest)
  | b :: rest, i, k + 1 => by
    rw [ChallengeRow.parse_cons, parseFast]; split_ifs <;> simp only [parse_eq_parseFast rest]

-- Fast raw-`Nat` 25-lane Keccak-f[1600] evaluator proved equal to 1-block `Keccak.bitSponge`.
private def mask64 : ℕ := 0xffffffffffffffff
private def rotl64 (v s : ℕ) : ℕ := ((v <<< s) ||| (v >>> (64 - s))) &&& mask64
private theorem testBit_mask64 (k : ℕ) : mask64.testBit k = decide (k < 64) :=
  Nat.testBit_two_pow_sub_one 64 k
private theorem toNat_not64 (w : Keccak.Lane) : (~~~w).toNat = w.toNat ^^^ mask64 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [BitVec.testBit_toNat, BitVec.getLsbD_not, Nat.testBit_xor, testBit_mask64,
    ← BitVec.testBit_toNat]
  by_cases hk : k < 64
  · simp only [hk, decide_true, Bool.true_and]; cases w.toNat.testBit k <;> rfl
  · simp only [hk, decide_false, Bool.false_and, Nat.testBit_lt_two_pow
      (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ k)))]; rfl
private theorem toNat_rotl64 (w : Keccak.Lane) (s : ℕ) :
    (w.rotateLeft s).toNat = rotl64 w.toNat (s % 64) := by
  have hs : s % 64 < 64 := Nat.mod_lt _ (by decide)
  apply Nat.eq_of_testBit_eq; intro k
  rw [BitVec.testBit_toNat, BitVec.getLsbD_rotateLeft]; unfold rotl64
  rw [Nat.testBit_and, testBit_mask64, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hk : k < 64
  · simp only [hk, decide_true, Bool.true_and, Bool.and_true]
    by_cases hks : k < s % 64
    · simp only [hks, ↓reduceIte, show ¬ s % 64 ≤ k by omega, decide_false, Bool.false_and,
        Bool.false_or]; exact (BitVec.testBit_toNat w).symm
    · simp only [hks, ↓reduceIte, show s % 64 ≤ k by omega, decide_true, Bool.true_and,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt
          (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ 64 - s % 64 + k))),
        Bool.or_false]; exact (BitVec.testBit_toNat w).symm
  · simp only [hk, decide_false, Bool.false_and, Bool.and_false, show ¬ k < s % 64 by omega,
      ↓reduceIte]
private def thetaNat : List ℕ → List ℕ
  | [a00, a10, a20, a30, a40, a01, a11, a21, a31, a41, a02, a12, a22, a32, a42,
     a03, a13, a23, a33, a43, a04, a14, a24, a34, a44] =>
    let c0 := a00 ^^^ a01 ^^^ a02 ^^^ a03 ^^^ a04; let c1 := a10 ^^^ a11 ^^^ a12 ^^^ a13 ^^^ a14
    let c2 := a20 ^^^ a21 ^^^ a22 ^^^ a23 ^^^ a24; let c3 := a30 ^^^ a31 ^^^ a32 ^^^ a33 ^^^ a34
    let c4 := a40 ^^^ a41 ^^^ a42 ^^^ a43 ^^^ a44
    let d0 := c4 ^^^ rotl64 c1 1; let d1 := c0 ^^^ rotl64 c2 1; let d2 := c1 ^^^ rotl64 c3 1
    let d3 := c2 ^^^ rotl64 c4 1; let d4 := c3 ^^^ rotl64 c0 1
    [a00 ^^^ d0, a10 ^^^ d1, a20 ^^^ d2, a30 ^^^ d3, a40 ^^^ d4, a01 ^^^ d0, a11 ^^^ d1,
     a21 ^^^ d2, a31 ^^^ d3, a41 ^^^ d4, a02 ^^^ d0, a12 ^^^ d1, a22 ^^^ d2, a32 ^^^ d3,
     a42 ^^^ d4, a03 ^^^ d0, a13 ^^^ d1, a23 ^^^ d2, a33 ^^^ d3, a43 ^^^ d4, a04 ^^^ d0,
     a14 ^^^ d1, a24 ^^^ d2, a34 ^^^ d3, a44 ^^^ d4]
  | a => a
private def rhoPiNat : List ℕ → List ℕ
  | [a00, a10, a20, a30, a40, a01, a11, a21, a31, a41, a02, a12, a22, a32, a42,
     a03, a13, a23, a33, a43, a04, a14, a24, a34, a44] =>
    [rotl64 a00 0, rotl64 a11 44, rotl64 a22 43, rotl64 a33 21, rotl64 a44 14,
     rotl64 a30 28, rotl64 a41 20, rotl64 a02 3, rotl64 a13 45, rotl64 a24 61,
     rotl64 a10 1, rotl64 a21 6, rotl64 a32 25, rotl64 a43 8, rotl64 a04 18,
     rotl64 a40 27, rotl64 a01 36, rotl64 a12 10, rotl64 a23 15, rotl64 a34 56,
     rotl64 a20 62, rotl64 a31 55, rotl64 a42 39, rotl64 a03 41, rotl64 a14 2]
  | a => a
private def chiRow (a0 a1 a2 a3 a4 : ℕ) : List ℕ :=
  [a0 ^^^ ((a1 ^^^ mask64) &&& a2), a1 ^^^ ((a2 ^^^ mask64) &&& a3),
   a2 ^^^ ((a3 ^^^ mask64) &&& a4), a3 ^^^ ((a4 ^^^ mask64) &&& a0),
   a4 ^^^ ((a0 ^^^ mask64) &&& a1)]
private def chiNat : List ℕ → List ℕ
  | [a00, a10, a20, a30, a40, a01, a11, a21, a31, a41, a02, a12, a22, a32, a42,
     a03, a13, a23, a33, a43, a04, a14, a24, a34, a44] =>
    chiRow a00 a10 a20 a30 a40 ++ chiRow a01 a11 a21 a31 a41 ++ chiRow a02 a12 a22 a32 a42 ++
      chiRow a03 a13 a23 a33 a43 ++ chiRow a04 a14 a24 a34 a44
  | a => a
private def iotaNat (rc : ℕ) : List ℕ → List ℕ
  | a0 :: rest => (a0 ^^^ rc) :: rest
  | [] => []
private def roundNat (rc : ℕ) (a : List ℕ) : List ℕ := iotaNat rc (chiNat (rhoPiNat (thetaNat a)))
private def keccakP1600Nat (a : List ℕ) : List ℕ :=
  (Keccak.roundConstants.map BitVec.toNat).foldl (fun st rc => roundNat rc st) a
private def stateToNats (A : Keccak.State) : List ℕ :=
  [(A.get 0).toNat, (A.get 1).toNat, (A.get 2).toNat, (A.get 3).toNat, (A.get 4).toNat,
   (A.get 5).toNat, (A.get 6).toNat, (A.get 7).toNat, (A.get 8).toNat, (A.get 9).toNat,
   (A.get 10).toNat, (A.get 11).toNat, (A.get 12).toNat, (A.get 13).toNat, (A.get 14).toNat,
   (A.get 15).toNat, (A.get 16).toNat, (A.get 17).toNat, (A.get 18).toNat, (A.get 19).toNat,
   (A.get 20).toNat, (A.get 21).toNat, (A.get 22).toNat, (A.get 23).toNat, (A.get 24).toNat]
private theorem stateToNats_eq_ofFn (A : Keccak.State) :
    stateToNats A = List.ofFn fun i : Fin 25 => (A.get i).toNat := by
  simp only [stateToNats, List.ofFn_succ, List.ofFn_zero]; rfl
private def colNat (A : Keccak.State) (x : Fin 5) : ℕ :=
  (Keccak.getLane A x 0).toNat ^^^ (Keccak.getLane A x 1).toNat ^^^
    (Keccak.getLane A x 2).toNat ^^^ (Keccak.getLane A x 3).toNat ^^^ (Keccak.getLane A x 4).toNat
private theorem toNat_theta_get (A : Keccak.State) (i : Fin 25) :
    ((Keccak.theta A).get i).toNat = (A.get i).toNat ^^^
      (colNat A (Keccak.coordinate ((Keccak.coordinate i.val).val + 4)) ^^^
        rotl64 (colNat A (Keccak.coordinate ((Keccak.coordinate i.val).val + 1))) 1) := by
  simp only [Keccak.theta, vector_get_ofFn, BitVec.toNat_xor, toNat_rotl64, colNat]
private theorem toNat_rhoPi_get (A : Keccak.State) (i : Fin 25) :
    ((Keccak.pi (Keccak.rho A)).get i).toNat =
      let x := Keccak.coordinate i.val; let srcX := Keccak.coordinate (x.val + 3 * (i.val / 5))
      rotl64 (Keccak.getLane A srcX x).toNat (Keccak.rotationOffset srcX x % 64) := by
  simp only [Keccak.pi, Keccak.rho, Keccak.getLane, Keccak.laneIndex, vector_get_ofFn,
    toNat_rotl64, Keccak.coordinate]
  congr 2; exact congrArg₂ Keccak.rotationOffset (Fin.ext (by dsimp only; omega))
    (Fin.ext (by dsimp only; omega))
private theorem toNat_chi_get (A : Keccak.State) (i : Fin 25) :
    ((Keccak.chi A).get i).toNat =
      let x := Keccak.coordinate i.val; let y : Fin 5 := ⟨i.val / 5, by omega⟩
      (Keccak.getLane A x y).toNat ^^^
        (((Keccak.getLane A (Keccak.coordinate (x.val + 1)) y).toNat ^^^ mask64) &&&
          (Keccak.getLane A (Keccak.coordinate (x.val + 2)) y).toNat) := by
  simp only [Keccak.chi, vector_get_ofFn, BitVec.toNat_xor, BitVec.toNat_and, toNat_not64]
private theorem toNat_iota_get (rc : Keccak.Lane) (A : Keccak.State) (i : Fin 25) :
    ((Keccak.iota rc A).get i).toNat =
      if i.val = 0 then (A.get i).toNat ^^^ rc.toNat else (A.get i).toNat := by
  simp only [Keccak.iota, vector_get_ofFn]; split_ifs <;> simp only [BitVec.toNat_xor]
private theorem stateToNats_round (rc : Keccak.Lane) (A : Keccak.State) :
    stateToNats (Keccak.round rc A) = roundNat rc.toNat (stateToNats A) := by
  rw [Keccak.round, roundNat,
    show ∀ B, stateToNats (Keccak.iota rc B) = iotaNat rc.toNat (stateToNats B) from fun B => by
      simp only [stateToNats, toNat_iota_get, iotaNat]; rfl,
    show ∀ B, stateToNats (Keccak.chi B) = chiNat (stateToNats B) from fun B => by
      simp only [stateToNats, toNat_chi_get, chiNat, chiRow, List.cons_append, List.nil_append]
      rfl,
    show ∀ B, stateToNats (Keccak.pi (Keccak.rho B)) = rhoPiNat (stateToNats B) from fun B => by
      simp only [stateToNats, toNat_rhoPi_get, rhoPiNat]; rfl,
    show ∀ B, stateToNats (Keccak.theta B) = thetaNat (stateToNats B) from fun B => by
      simp only [stateToNats, toNat_theta_get, thetaNat]; rfl]
private theorem stateToNats_keccakP1600Rounds24 (A : Keccak.State) :
    stateToNats (Keccak.keccakP1600Rounds24 A) = keccakP1600Nat (stateToNats A) := by
  unfold Keccak.keccakP1600Rounds24 keccakP1600Nat; rw [List.foldl_map]
  suffices h : ∀ (rcs : List Keccak.Lane) (st : Keccak.State),
      stateToNats (rcs.foldl (fun s c => Keccak.round c s) st) =
        rcs.foldl (fun s c => roundNat c.toNat s) (stateToNats st) from h Keccak.roundConstants A
  intro rcs; induction rcs with
  | nil => intro _; rfl
  | cons _ _ ih => intro st; simp only [List.foldl_cons, ih, stateToNats_round]
private def bitsToLaneNats : ℕ → List Bool → List ℕ
  | 0, _ => []
  | k + 1, bs => BitString.lsbValue (bs.take 64) :: bitsToLaneNats k (bs.drop 64)
private theorem length_bitsToLaneNats (k : ℕ) (bs : List Bool) :
    (bitsToLaneNats k bs).length = k := by
  induction k generalizing bs with
  | zero => rfl | succ _ ih => simp only [bitsToLaneNats, List.length_cons, ih]
private theorem testBit_bitsToLaneNats :
    ∀ (k : ℕ) (bs : List Bool) (l : ℕ) (hl : l < k) (z : ℕ) (_ : z < 64),
      ((bitsToLaneNats k bs)[l]'(by rw [length_bitsToLaneNats]; exact hl)).testBit z =
        bs.getD (64 * l + z) false
  | 0, _, _, hl, _, _ => by omega
  | _ + 1, _, 0, _, _, hz => by
    simp only [bitsToLaneNats, List.getElem_cons_zero, BitString.testBit_lsbValue,
      List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hz, Nat.mul_zero, Nat.zero_add]
  | k + 1, bs, l + 1, hl, z, hz => by
    simp only [bitsToLaneNats, List.getElem_cons_succ]
    rw [testBit_bitsToLaneNats k (bs.drop 64) l (by omega) z hz]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]; congr 2; omega
private theorem bitsToLaneNats_lt :
    ∀ (k : ℕ) (bs : List Bool) (l : ℕ) (hl : l < k),
      (bitsToLaneNats k bs)[l]'(by rw [length_bitsToLaneNats]; exact hl) < 2 ^ 64
  | 0, _, _, hl => by omega
  | _ + 1, bs, 0, _ => lt_of_lt_of_le (BitString.lsbValue_lt _)
      (Nat.pow_le_pow_right (by decide) (List.length_take_le 64 bs))
  | k + 1, bs, l + 1, hl => bitsToLaneNats_lt k (bs.drop 64) l (by omega)
private def laneBytesLE : List ℕ → List Byte
  | [] => []
  | n :: rest =>
    Fin.ofNat 256 n :: Fin.ofNat 256 (n >>> 8) :: Fin.ofNat 256 (n >>> 16) ::
    Fin.ofNat 256 (n >>> 24) :: Fin.ofNat 256 (n >>> 32) :: Fin.ofNat 256 (n >>> 40) ::
    Fin.ofNat 256 (n >>> 48) :: Fin.ofNat 256 (n >>> 56) :: laneBytesLE rest
private theorem length_laneBytesLE (ns : List ℕ) : (laneBytesLE ns).length = 8 * ns.length := by
  induction ns with
  | nil => rfl | cons _ _ ih => simp only [laneBytesLE, List.length_cons, ih]; omega
private theorem getElem_laneBytesLE :
    ∀ (ns : List ℕ) (idx : ℕ) (h : idx < (laneBytesLE ns).length),
      (laneBytesLE ns)[idx]'h =
        Fin.ofNat 256 (ns[idx / 8]'(by rw [length_laneBytesLE] at h; omega) >>> (8 * (idx % 8)))
  | [], _, h => by simp only [laneBytesLE, List.length_nil] at h; omega
  | _ :: _, 0, _ | _ :: _, 1, _ | _ :: _, 2, _ | _ :: _, 3, _ | _ :: _, 4, _ | _ :: _, 5, _
  | _ :: _, 6, _ | _ :: _, 7, _ => rfl
  | _ :: ns, k + 8, h => by
    simpa only [laneBytesLE, List.getElem_cons_succ, show (k + 8) / 8 = k / 8 + 1 by omega,
      show (k + 8) % 8 = k % 8 by omega] using
      getElem_laneBytesLE ns k (by simp only [laneBytesLE, List.length_cons] at h; omega)
private theorem rateBytesFor_toSpongeView (layout : Keccak.SpongeLayout) (A : Keccak.State) :
    Keccak.rateBytesFor layout (Keccak.toSpongeView layout A).1 =
      laneBytesLE ((stateToNats A).take layout.rateLanes) := by
  have hlc := layout.lane_count
  refine List.ext_getElem (by
    rw [Keccak.length_rateBytesFor, length_laneBytesLE, List.length_take, stateToNats_eq_ofFn,
      List.length_ofFn, Nat.min_eq_left (by omega)]) fun idx h1 _ => ?_
  have hidx : idx < 8 * layout.rateLanes := by rwa [Keccak.length_rateBytesFor] at h1
  rw [getElem_laneBytesLE]; simp only [List.getElem_take, stateToNats_eq_ofFn, List.getElem_ofFn]
  have h1' : idx < (List.ofFn fun byte : Fin (8 * layout.rateLanes) =>
      Keccak.bitsToByteLE (List.ofFn fun bit : Fin 8 =>
        (Keccak.toSpongeView layout A).1 ⟨8 * byte.val + bit.val, by omega⟩)).length := by
    simpa only [List.length_ofFn] using hidx
  change (List.ofFn _)[idx]'h1' = _; rw [List.getElem_ofFn]
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
  change (BitString.lsbValue ((List.ofFn fun bit : Fin 8 =>
      (Keccak.toSpongeView layout A).1 ⟨8 * idx + bit.val, by omega⟩).take 8)).testBit k =
    (((A.get ⟨idx / 8, by omega⟩).toNat >>> (8 * (idx % 8))) % 2 ^ 8).testBit k
  rw [List.take_of_length_le (by simp only [List.length_ofFn]; exact le_rfl),
    BitString.testBit_lsbValue, Nat.testBit_mod_two_pow]
  by_cases hk : k < 8
  · simp only [hk, decide_true, Bool.true_and, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      ↓reduceDIte, Option.getD_some, Nat.testBit_shiftRight, Keccak.toSpongeView,
      show (8 * idx + k) / 64 = idx / 8 by omega,
      show (8 * idx + k) % 64 = 8 * (idx % 8) + k by omega, BitVec.testBit_toNat]
  · simp only [hk, decide_false, Bool.false_and, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      ↓reduceDIte, Option.getD_none]
private def squeezeNats (rateLanes : ℕ) : ℕ → List ℕ → List Byte
  | 0, _ => []
  | k + 1, a => laneBytesLE (a.take rateLanes) ++ squeezeNats rateLanes k (keccakP1600Nat a)
private theorem squeezeBytesFor_toSpongeView (layout : Keccak.SpongeLayout) :
    ∀ (k : ℕ) (A : Keccak.State),
      (Sponge.squeeze (Keccak.keccakP1600Rounds24View layout) Prod.fst k
        (Keccak.toSpongeView layout A)).flatMap (Keccak.rateBytesFor layout) =
      squeezeNats layout.rateLanes k (stateToNats A)
  | 0, _ => rfl
  | k + 1, A => by
    simp only [Sponge.squeeze, List.flatMap_cons, squeezeNats, rateBytesFor_toSpongeView,
      Keccak.keccakP1600Rounds24View, Keccak.ofSpongeView_toSpongeView]
    rw [squeezeBytesFor_toSpongeView layout k (Keccak.keccakP1600Rounds24 A),
      stateToNats_keccakP1600Rounds24]
private def evalBitSpongeOneBlock (layout : Keccak.SpongeLayout) (suffix input : List Bool)
    (outputBytes : ℕ) : List Byte :=
  let suffixed := input ++ suffix
  let padded := suffixed ++ Keccak.pad10star1 (64 * layout.rateLanes) suffixed.length
  let state := keccakP1600Nat
    (bitsToLaneNats layout.rateLanes padded ++ List.replicate layout.capacityLanes 0)
  (squeezeNats layout.rateLanes (outputBytes ⌈/⌉ (8 * layout.rateLanes)) state).take outputBytes
private theorem bitSponge_oneBlock_eq_fast (layout : Keccak.SpongeLayout) (suffix input : List Bool)
    (outputBytes : ℕ)
    (h1 : (input ++ suffix ++
        Keccak.pad10star1 (64 * layout.rateLanes) (input ++ suffix).length).length =
      64 * layout.rateLanes) :
    Keccak.bitSponge layout suffix input outputBytes =
      evalBitSpongeOneBlock layout suffix input outputBytes := by
  unfold Keccak.bitSponge Keccak.squeezeBytesFor Sponge.hashBlocks evalBitSpongeOneBlock; dsimp only
  set padded := (input ++ suffix) ++
    Keccak.pad10star1 (64 * layout.rateLanes) (input ++ suffix).length
  rw [BitString.toBlocks_eq_map_range, h1, Nat.div_self (by have := layout.rate_pos; omega)]
  simp only [List.range_one, List.map_singleton, Nat.zero_mul, Sponge.absorb, List.foldl_cons,
    List.foldl_nil, Sponge.absorbStep, Prod.fst_zero, Prod.snd_zero, zero_add]
  rw [show Keccak.keccakP1600Rounds24View layout (fun j => padded.getD j.val false, 0) =
      Keccak.toSpongeView layout (Keccak.keccakP1600Rounds24
        (Keccak.ofSpongeView layout (fun j => padded.getD j.val false, 0))) from rfl,
    squeezeBytesFor_toSpongeView, stateToNats_keccakP1600Rounds24]; congr 3
  refine List.ext_getElem (by
    rw [stateToNats_eq_ofFn, List.length_ofFn, List.length_append, length_bitsToLaneNats,
      List.length_replicate, layout.lane_count]) fun i h1' _ => ?_
  simp only [stateToNats_eq_ofFn, List.getElem_ofFn]; apply Nat.eq_of_testBit_eq; intro z
  by_cases hr : i < layout.rateLanes
  · rw [List.getElem_append_left (by rw [length_bitsToLaneNats]; exact hr)]
    by_cases hz : z < 64
    · rw [BitVec.testBit_toNat, Keccak.get_ofSpongeView_rate layout _ _ hr,
        Keccak.getLsbD_laneOfBits _ z hz, testBit_bitsToLaneNats layout.rateLanes padded i hr z hz]
    · have hp : 2 ^ 64 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Keccak.ofSpongeView _ _ |>.get _).isLt hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToLaneNats_lt _ _ _ hr) hp)]
  · rw [List.getElem_append_right (by rw [length_bitsToLaneNats]; omega), List.getElem_replicate,
      Nat.zero_testBit]
    by_cases hz : z < 64
    · rw [BitVec.testBit_toNat, Keccak.get_ofSpongeView_capacity layout _ _ hr,
        Keccak.getLsbD_laneOfBits _ z hz]; rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Keccak.ofSpongeView _ _ |>.get _).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))

/-! ### 2. Fixture helper utilities -/

private def byteRange (start count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i) % 256, Nat.mod_lt _ (by decide)⟩
private def ofBytes {n : ℕ} (xs : List Byte) : FixedBytes n := fun i => xs.getD i.val 0
private def mkSparse {α : Type} [Zero α] (entries : List (ℕ × α)) : Fin 256 → α :=
  fun j => (entries.find? fun p => p.1 == j.val).map Prod.snd |>.getD 0
private theorem mkSparse_eq_zero {α : Type} [Zero α] {entries : List (ℕ × α)} {j : Fin 256}
    (h : ∀ p ∈ entries, p.1 ≠ j.val) : mkSparse entries j = 0 := by
  unfold mkSparse
  rw [List.find?_eq_none.mpr fun p hp => by simp only [beq_iff_eq]; exact h p hp]; rfl
private def mkHint (rows : List (List ℕ)) {k : ℕ} : Fin k → Fin 256 → Bool :=
  fun i j => (rows.getD i.val []).contains j.val
private def polyPrefix (p : Poly) (n : ℕ) (hn : n ≤ 256 := by omega) : List (ZMod 8380417) :=
  (List.finRange n).map fun j => p ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩
private def unpackedHead (w u n : ℕ) (bs : List Byte) (hn : n ≤ 256 := by decide) :
    List (ZMod 8380417) :=
  polyPrefix (fun j => ((unpackSigned 1 w u bs).get 0).get j) n hn
private def checkBallSupport (pos neg zeros : List ℕ) (p : Poly) : Bool :=
  pos.all (fun i => p (Fin.ofNat 256 i) == 1) && neg.all (fun i => p (Fin.ofNat 256 i) == -1) &&
  zeros.all (fun i => p (Fin.ofNat 256 i) == 0)

/-! ### 3. Standardized ML-DSA-44 / ML-DSA-65 / ML-DSA-87 parameter sizes -/

private def levelDims (s : Level) :=
  let p := s.params; (p.k, p.ℓ, p.η, p.γ₁, p.γ₂, p.τ, p.β)

/-- NIST FIPS 204 Tables 1–2 [NISTFIPS204]: standardized ML-DSA-44, ML-DSA-65, and ML-DSA-87
parameter dimensions, `digestBytes`, `hintLimit`, `signatureBytes`, `Level.commitmentInputBits`,
and public/private key byte lengths. -/
theorem fips204_parameter_sizes_table1_table2 :
    (digestBytes .mlDSA44, digestBytes .mlDSA65, digestBytes .mlDSA87) = (32, 48, 64) ∧
    (hintLimit .mlDSA44, hintLimit .mlDSA65, hintLimit .mlDSA87) = (80, 55, 75) ∧
    (signatureBytes .mlDSA44, signatureBytes .mlDSA65, signatureBytes .mlDSA87) =
      (2420, 3309, 4627) ∧
    (Level.commitmentInputBits .mlDSA44, Level.commitmentInputBits .mlDSA65,
      Level.commitmentInputBits .mlDSA87) = (6656, 6656, 8704) ∧
    levelDims .mlDSA44 = (4, 4, 2, 131072, 95232, 39, 78) ∧
    levelDims .mlDSA65 = (6, 5, 4, 524288, 261888, 49, 196) ∧
    levelDims .mlDSA87 = (8, 7, 2, 524288, 261888, 60, 120) ∧
    (32 + 320 * Level.mlDSA44.params.k, 32 + 320 * Level.mlDSA65.params.k,
      32 + 320 * Level.mlDSA87.params.k) = (1312, 1952, 2592) ∧
    (let sk (s : Level) := 128 + 32 * ((2 * s.params.η).log2 + 1) * (s.params.ℓ + s.params.k) +
        32 * 13 * s.params.k; (sk .mlDSA44, sk .mlDSA65, sk .mlDSA87)) = (2560, 4032, 4896) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### 4. FIPS 204 unsigned and signed coefficient bit packing / unpacking -/

private def coeffW10 : Fin 1 → Fin 256 → ℕ :=
  fun _ => mkSparse [(0, 0), (1, 1), (2, 511), (3, 512), (4, 1023), (5, 677), (6, 341), (7, 888)]
private def coeffW6 : Fin 1 → Fin 256 → ℕ :=
  fun _ => mkSparse [(0, 0), (1, 1), (2, 21), (3, 42), (4, 43), (5, 31), (6, 15), (7, 39)]
private def coeffW4 : Fin 1 → Fin 256 → ℕ :=
  fun _ => mkSparse [(0, 0), (1, 1), (2, 7), (3, 8), (4, 15), (5, 10), (6, 5), (7, 13)]
private theorem packCoeffs_one_sparse8 (w : ℕ) (entries : List (ℕ × ℕ)) (head : List Byte)
    (hlt : ∀ p ∈ entries, p.1 < 8 := by decide)
    (h0 : block8 w (mkSparse entries) 0 = head := by decide +kernel)
    (hz : block8 w (fun _ => 0) 0 = List.replicate w 0 := by decide +kernel)
    (hflat : (List.finRange 1).flatMap (fun _ => (List.finRange 32).flatMap fun q =>
      if q.val = 0 then head else List.replicate w 0) = head ++ List.replicate (31 * w) 0 := by
      decide +kernel) :
    packCoeffs w (fun (_ : Fin 1) => mkSparse entries) = head ++ List.replicate (31 * w) 0 := by
  rw [packCoeffs_eq_blocks8_of_eq w _ (fun _ q => if q.val = 0 then head else List.replicate w 0)]
  · exact hflat
  · intro _ q; by_cases hq : q.val = 0
    · rw [show q = 0 from Fin.ext hq, h0]; rfl
    · simp only [hq, ↓reduceIte]; exact block8_eq_const w 0 _ q _ (fun r =>
        mkSparse_eq_zero fun p hp => by have := hlt p hp; dsimp only; omega) hz

/-- Spec-derived NIST FIPS 204 unsigned `packCoeffs` / `unpackCoeff` vectors across `width = 10`
(`t₁`), `width = 6` (`w₁` ML-DSA-44), and `width = 4` (`w₁` ML-DSA-65/87), checking exact packed
byte lengths, bit-level hex prefixes, zero tails, and `unpackCoeff` round-trip recovery. -/
theorem fips204_unsigned_packCoeffs_unpackCoeff_vectors :
    let p10 := packCoeffs 10 coeffW10; let p6 := packCoeffs 6 coeffW6
    let p4 := packCoeffs 4 coeffW4
    p10.length = 320 ∧ p10.take 10 = [0x00, 0x04, 0xf0, 0x1f, 0x80, 0xff, 0x97, 0x5a, 0x15, 0xde] ∧
    p10.drop 10 = List.replicate 310 0 ∧
    (List.range 8).map (unpackCoeff (Keccak.bytesToBitsLE p10) 10) =
      [0, 1, 511, 512, 1023, 677, 341, 888] ∧
    p6.length = 192 ∧ p6.take 6 = [0x40, 0x50, 0xa9, 0xeb, 0xf7, 0x9c] ∧
    p6.drop 6 = List.replicate 186 0 ∧
    (List.range 8).map (unpackCoeff (Keccak.bytesToBitsLE p6) 6) = [0, 1, 21, 42, 43, 31, 15, 39] ∧
    p4.length = 128 ∧ p4.take 4 = [0x10, 0x87, 0xaf, 0xd5] ∧ p4.drop 4 = List.replicate 124 0 ∧
    (List.range 8).map (unpackCoeff (Keccak.bytesToBitsLE p4) 4) = [0, 1, 7, 8, 15, 10, 5, 13] := by
  have hp10 : packCoeffs 10 coeffW10 =
      [0x00, 0x04, 0xf0, 0x1f, 0x80, 0xff, 0x97, 0x5a, 0x15, 0xde] ++ List.replicate 310 0 :=
    packCoeffs_one_sparse8 10 _ _
  have hp6 : packCoeffs 6 coeffW6 = [0x40, 0x50, 0xa9, 0xeb, 0xf7, 0x9c] ++ List.replicate 186 0 :=
    packCoeffs_one_sparse8 6 _ _
  have hp4 : packCoeffs 4 coeffW4 = [0x10, 0x87, 0xaf, 0xd5] ++ List.replicate 124 0 :=
    packCoeffs_one_sparse8 4 _ _
  dsimp only; rw [hp10, hp6, hp4]; decide +kernel

private def signedEta2 : Fin 1 → Poly :=
  fun _ => mkSparse [(0, 2), (1, 1), (2, 0), (3, -1), (4, -2), (5, 2), (6, -1), (7, 0)]
private def signedEta4 : Fin 1 → Poly :=
  fun _ => mkSparse [(0, 4), (1, 3), (2, 1), (3, 0), (4, -1), (5, -3), (6, -4), (7, 2)]
private def signedT0 : Fin 1 → Poly :=
  fun _ => mkSparse
    [(0, 4096), (1, 4095), (2, 1), (3, 0), (4, -1), (5, -2048), (6, -4095), (7, 1234)]
private def signedGamma17 : Fin 1 → Poly :=
  fun _ => mkSparse [(0, 131072), (1, -131071), (2, 42424), (3, -55555)]
private def signedGamma19 : Fin 1 → Poly :=
  fun _ => mkSparse [(0, 524288), (1, -524287), (2, 314159), (3, -271828)]
private theorem signedPack_check {width upper headLen len n : ℕ} {v : Fin 1 → Poly}
    {expectedHead : List Byte} {expectedCoeffs : List (ZMod 8380417)}
    (hbytes : 32 * width = len) (h2w : headLen ≤ 2 * width) (hlen : n ≤ 256)
    (hbound : width * n ≤ 8 * headLen)
    (hhead : (block8 width (fun j => ((upper : ℤ) - (v 0 j).valMinAbs).toNat) 0 ++
        block8 width (fun j => ((upper : ℤ) - (v 0 j).valMinAbs).toNat) 1).take headLen =
      expectedHead)
    (hunpack : (List.finRange n).map
      (fun j => (upper : ZMod 8380417) -
        ↑(unpackCoeff (Keccak.bytesToBitsLE expectedHead) width j.val)) = expectedCoeffs) :
    (packSigned width upper v).length = len ∧
    (packSigned width upper v).take headLen = expectedHead ∧
    unpackedHead width upper n (packSigned width upper v) hlen = expectedCoeffs := by
  have htake : (packSigned width upper v).take headLen = expectedHead := by
    rw [packSigned, packCoeffs_eq_blocks8, show List.finRange 1 = [0] from rfl, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, finRange32_eq]
    simp only [List.flatMap_cons, ← List.append_assoc]
    rw [List.take_append_of_le_length
      (by rw [List.length_append, length_block8, length_block8]; omega)]; exact hhead
  refine ⟨by rw [length_packSigned, Nat.mul_one, hbytes], htake, Eq.trans ?_ hunpack⟩
  unfold unpackedHead polyPrefix; refine List.map_congr_left fun j _ => ?_; dsimp only
  rw [get_unpackSigned_head width upper _ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen⟩ headLen
    (by have := j.isLt; nlinarith), htake]

/-- Spec-derived NIST FIPS 204 Algorithms 17 & 19 signed `packSigned` / `unpackSigned` vectors
across all five standardized signed bit-widths (`η = 2`, `η = 4`, `t₀`, `γ₁ = 2^17`, `γ₁ = 2^19`),
verifying exact byte lengths, hex byte encodings, and `unpackSigned` coefficient recovery. -/
theorem fips204_signed_packSigned_unpackSigned_vectors :
    let pe2 := packSigned 3 2 signedEta2; let pe4 := packSigned 4 4 signedEta4
    let pt0 := packSigned 13 4096 signedT0; let pg17 := packSigned 18 131072 signedGamma17
    let pg19 := packSigned 20 524288 signedGamma19
    (pe2.length = 96 ∧ pe2.take 6 = [0x88, 0x46, 0x4c, 0x92, 0x24, 0x49] ∧
      unpackedHead 3 2 8 pe2 = [2, 1, 0, -1, -2, 2, -1, 0]) ∧
    (pe4.length = 128 ∧ pe4.take 6 = [0x10, 0x43, 0x75, 0x28, 0x44, 0x44] ∧
      unpackedHead 4 4 8 pe4 = [4, 3, 1, 0, -1, -3, -4, 2]) ∧
    (pt0.length = 416 ∧
      pt0.take 13 = [0x00, 0x20, 0x00, 0xfc, 0x3f, 0x00, 0x18, 0x00, 0x01, 0xf0, 0xff, 0x77, 0x59] ∧
      unpackedHead 13 4096 8 pt0 = [4096, 4095, 1, 0, -1, -2048, -4095, 1234]) ∧
    (pg17.length = 576 ∧ pg17.take 9 = [0x00, 0x00, 0xfc, 0xff, 0x8f, 0xa4, 0xd5, 0x40, 0xb6] ∧
      unpackedHead 18 131072 4 pg17 = [131072, -131071, 42424, -55555]) ∧
    (pg19.length = 640 ∧
      pg19.take 10 = [0x00, 0x00, 0xf0, 0xff, 0xff, 0xd1, 0x34, 0x43, 0x5d, 0xc2] ∧
      unpackedHead 20 524288 4 pg19 = [524288, -524287, 314159, -271828]) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals (refine signedPack_check ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)

/-! ### 5. FIPS 204 Hint Bit-Packing & Strict Algorithm 21 Rejections -/

private def hint44 : Fin Level.mlDSA44.params.k → Fin 256 → Bool :=
  mkHint [[3, 17, 255], [], [0, 128], [42]]
private def hint65 : Fin Level.mlDSA65.params.k → Fin 256 → Bool :=
  mkHint [[1, 9], [200], [], [5, 50, 250], [0], [11, 22]]
private def hint65Full : Fin Level.mlDSA65.params.k → Fin 256 → Bool :=
  fun i j => decide (10 * i.val ≤ j.val ∧ j.val < min (10 * i.val + 10) 55)
private def hint87 : Fin Level.mlDSA87.params.k → Fin 256 → Bool :=
  mkHint [[4], [], [10, 20, 30], [100], [], [77, 177], [0, 1], [255]]
private def hint44BytesExpected : List Byte :=
  [0x03, 0x11, 0xff, 0x00, 0x80, 0x2a] ++ List.replicate 74 0 ++ [3, 3, 5, 6]
private def hint65BytesExpected : List Byte :=
  [0x01, 0x09, 0xc8, 0x05, 0x32, 0xfa, 0x00, 0x0b, 0x16] ++
    List.replicate 46 0 ++ [2, 3, 3, 6, 7, 9]
private def hint87BytesExpected : List Byte :=
  [0x04, 0x0a, 0x14, 0x1e, 0x64, 0x4d, 0xb1, 0x00, 0x01, 0xff] ++
    List.replicate 65 0 ++ [1, 1, 4, 5, 5, 7, 9, 10]

/-- Spec-derived NIST FIPS 204 Algorithms 20–21 sparse hint bit-packing round-trips across
ML-DSA-44 (`k = 4, ω = 80`), ML-DSA-65 (`k = 6, ω = 55`, sparse & full-capacity `55`), and
ML-DSA-87 (`k = 8, ω = 75`), verifying `encodeHint`, `hintRows`, `hintEnd`, `hintRow`, and
`unpackHint`. -/
theorem fips204_hint_encode_unpack_all_levels :
    let e44 := encodeHint (s := .mlDSA44) hint44; let e65 := encodeHint (s := .mlDSA65) hint65
    let e65f := encodeHint (s := .mlDSA65) hint65Full; let e87 := encodeHint (s := .mlDSA87) hint87
    e44 = hint44BytesExpected ∧ (List.range 5).map (hintEnd 80 e44) = [0, 3, 3, 5, 6] ∧
    (List.range 4).map (hintRow 80 e44) = [[0x03, 0x11, 0xff], [], [0x00, 0x80], [0x2a]] ∧
    (unpackHint .mlDSA44 e44).map hintRows = some (hintRows (s := .mlDSA44) hint44) ∧
    e65 = hint65BytesExpected ∧ (List.range 7).map (hintEnd 55 e65) = [0, 2, 3, 3, 6, 7, 9] ∧
    (unpackHint .mlDSA65 e65).map hintRows = some (hintRows (s := .mlDSA65) hint65) ∧
    e65f = byteRange 0 55 ++ [10, 20, 30, 40, 50, 55] ∧
    (List.range 7).map (hintEnd 55 e65f) = [0, 10, 20, 30, 40, 50, 55] ∧
    (unpackHint .mlDSA65 e65f).map (fun h =>
      (h ⟨0, by decide⟩ 0, h ⟨0, by decide⟩ 9, h ⟨0, by decide⟩ 10,
       h ⟨5, by decide⟩ 54, h ⟨5, by decide⟩ 55)) = some (true, true, false, true, false) ∧
    e87 = hint87BytesExpected ∧ (List.range 9).map (hintEnd 75 e87) = [0, 1, 1, 4, 5, 5, 7, 9, 10] ∧
    (unpackHint .mlDSA87 e87).map hintRows = some (hintRows (s := .mlDSA87) hint87) := by
  have he44 : encodeHint (s := .mlDSA44) hint44 = hint44BytesExpected := by decide +kernel
  have he65 : encodeHint (s := .mlDSA65) hint65 = hint65BytesExpected := by decide +kernel
  have he65f : encodeHint (s := .mlDSA65) hint65Full =
      byteRange 0 55 ++ [10, 20, 30, 40, 50, 55] := by decide +kernel
  have he87 : encodeHint (s := .mlDSA87) hint87 = hint87BytesExpected := by decide +kernel
  dsimp only; rw [he44, he65, he65f, he87]; decide +kernel

/-- Strict NIST FIPS 204 Algorithm 21 (`unpackHint`) rejection suite covering all five rejection
classes across ML-DSA-44/65/87: wrong length (short/long), non-monotonic row ends, out-of-bounds
row ends (`> ω`), unsorted & duplicate row indices, and non-zero unused padding bytes. -/
theorem fips204_hint_strict_algorithm21_rejections :
    let h44 := hint44BytesExpected; let h65 := hint65BytesExpected; let h87 := hint87BytesExpected
    unpackHint .mlDSA44 (h44.take 83) = none ∧ unpackHint .mlDSA65 (h65 ++ [0]) = none ∧
    unpackHint .mlDSA44 (h44.set 81 2) = none ∧ unpackHint .mlDSA65 (h65.set 58 2) = none ∧
    unpackHint .mlDSA44 (h44.set 83 81) = none ∧ unpackHint .mlDSA65 (h65.set 60 56) = none ∧
    unpackHint .mlDSA87 (h87.set 82 76) = none ∧
    unpackHint .mlDSA44 ((h44.set 0 0x11).set 1 0x03) = none ∧
    unpackHint .mlDSA44 ((h44.set 3 0x13).set 4 0x13) = none ∧
    unpackHint .mlDSA44 (h44.set 6 0x01) = none ∧
    unpackHint .mlDSA65 (h65.set 54 0xff) = none := by decide +kernel

/-! ### 6. Public/private key, commitment, and signature framing -/

private def rhoPub44 : List Byte := byteRange 0xa0 32
private def pubRow0Entries : List (ℕ × ZMod 8380417) :=
  [(0, 0), (1, 4095), (2, 4096), (3, 4097), (4, 12288), (5, 12289), (6, 8376320), (7, 8380416)]
private def pubVec44 : Fin Level.mlDSA44.params.k → Poly := fun i =>
  if i.val = 0 then mkSparse pubRow0Entries else fun _ => 0
private def pk44Expected : List Byte :=
  rhoPub44 ++ [0x00, 0x00, 0x00, 0x40, 0x00, 0x01, 0x08, 0xe0, 0xff, 0xff] ++ List.replicate 1270 0
private def wCommit44 : Fin Level.mlDSA44.params.k → Fin 256 → ℤ := fun i => match i.val with
  | 0 => mkSparse [(0, 0), (1, 1), (2, 21), (3, 43)]
  | 1 => mkSparse [(0, 42), (1, 17)] | 3 => mkSparse [(255, 39)] | _ => fun _ => 0
private def wCommit65 : Fin Level.mlDSA65.params.k → Fin 256 → ℤ := fun i => match i.val with
  | 0 => mkSparse [(0, 0), (1, 1), (2, 7), (3, 15)]
  | 1 => mkSparse [(0, 14), (1, 9)] | 5 => mkSparse [(255, 11)] | _ => fun _ => 0
private def checkCommit44 (c : List Bool) : Bool :=
  bitsToBytes8 ((c.drop 512).take 24) == [0x40, 0x50, 0xad] &&
    unpackCommitment .mlDSA44 512 c ⟨3, by decide⟩ 255 == 39
private def checkCommit65 (c : List Bool) : Bool :=
  bitsToBytes8 ((c.drop 512).take 16) == [0x10, 0xf7] &&
    unpackCommitment .mlDSA65 512 c ⟨5, by decide⟩ 255 == 11

/-- Spec-derived NIST FIPS 204 public-key (`encodePublic` / `decodeRounded`), private-key
(`decodePrivate` malformed length rejections across all three levels), and commitment-input
(`commitmentInput` / `unpackCommitment`) framing vectors at ML-DSA-44 and ML-DSA-65. -/
theorem fips204_public_private_key_and_commitment_framing :
    let pk := encodePublic .mlDSA44 rhoPub44 pubVec44
    let μ := Keccak.bytesToBitsLE (byteRange 0x50 64)
    pk = pk44Expected ∧
    (pk.length = 1312 ∧
     (List.finRange 8).map
       (fun j => (decodeRounded .mlDSA44 pk ⟨0, by decide⟩ ⟨j.val, by omega⟩).val) =
       [0, 0, 0, 1, 1, 2, 1022, 1023] ∧
     (decodePrivate .mlDSA44 (List.replicate 2559 0)).isNone ∧
     (decodePrivate .mlDSA44 (List.replicate 2561 0)).isNone ∧
     (decodePrivate .mlDSA65 (List.replicate 4031 0)).isNone ∧
     (decodePrivate .mlDSA87 (List.replicate 4895 0)).isNone) ∧
    ((commitmentInput .mlDSA44 wCommit44 μ).length = 6656 ∧
     (commitmentInput .mlDSA65 wCommit65 μ).length = 6656) ∧
    (checkCommit44 (commitmentInput .mlDSA44 wCommit44 μ) = true ∧
     checkCommit65 (commitmentInput .mlDSA65 wCommit65 μ) = true) := by
  have hpk : encodePublic .mlDSA44 rhoPub44 pubVec44 = pk44Expected := by
    have hz : block8 10 (fun _ => (power2Round 8380417 13 (0 : ZMod 8380417)).1.toNat) 0 =
        List.replicate 10 0 := by decide +kernel
    have hlt : ∀ p ∈ pubRow0Entries, p.1 < 8 := by decide
    rw [encodePublic, packCoeffs_eq_blocks8_of_eq 10 _ (fun i q =>
      if i.val = 0 ∧ q.val = 0 then
        [0x00, 0x00, 0x00, 0x40, 0x00, 0x01, 0x08, 0xe0, 0xff, 0xff] else List.replicate 10 0)]
    · decide +kernel
    · intro i q; by_cases h0 : i.val = 0 ∧ q.val = 0
      · rw [show i = ⟨0, by decide⟩ from Fin.ext h0.1, show q = 0 from Fin.ext h0.2]; decide +kernel
      · simp only [h0, ↓reduceIte]; exact block8_eq_const 10 _ _ q _ (fun r => by
          rw [show pubVec44 i ⟨8 * q.val + r.val, by omega⟩ = 0 by
            unfold pubVec44; split_ifs with hi
            · exact mkSparse_eq_zero fun p hp => by
                have := hlt p hp; have : q.val ≠ 0 := fun hq => h0 ⟨hi, hq⟩; dsimp only; omega
            · rfl]) hz
  dsimp only; rw [hpk]
  refine ⟨rfl, by decide +kernel, ?_, ?_⟩
  · constructor <;> (rw [commitmentInput, List.length_append, Keccak.length_bytesToBitsLE,
      Keccak.length_bytesToBitsLE, length_packCoeffs]; decide)
  · constructor <;> (simp only [commitmentInput, bytesToBitsLE_packCoeffs]; decide +kernel)

private def sigDigest44 : List Byte := byteRange 0x80 32
private def sigZ44 : Fin Level.mlDSA44.params.ℓ → Poly := fun i j => match i.val with
  | 0 => if j.val = 0 then 130000 else if j.val = 1 then -130000
         else if j.val = 2 then 42424 else if j.val = 3 then -55555 else 0
  | 1 => if j.val = 0 then 1 else if j.val = 1 then -1 else 0
  | 3 => if j.val = 255 then 777 else 0 | _ => 0
private def sig44Fixture : Signature .mlDSA44 := ⟨sigDigest44, sigZ44, hint44⟩
private theorem responseShort_sigZ44 : ResponseShort Level.mlDSA44.params sigZ44 := by
  intro i j; unfold sigZ44; fin_cases i <;> dsimp only <;> split_ifs <;> decide
private def zeroZBlock18 : List Byte := [0x00, 0x00, 0x02, 0x00, 0x08, 0x00, 0x20, 0x00, 0x80]
private def sigBody44Expected : List Byte :=
  let z63 := (List.replicate 63 zeroZBlock18).flatten
  sigDigest44 ++ [0x30, 0x04, 0x40, 0xef, 0x8f, 0xa4, 0xd5, 0x40, 0xb6] ++ z63 ++
    [0xff, 0xff, 0x05, 0x00, 0x08, 0x00, 0x20, 0x00, 0x80] ++ z63 ++
    (List.replicate 64 zeroZBlock18).flatten ++ z63 ++
    [0x00, 0x00, 0x02, 0x00, 0x08, 0x00, 0xe0, 0x3d, 0x7f]
private theorem sigDecode_none_of_hint (body badHint : List Byte) (hlen : body.length = 2336)
    (hblen : badHint.length = 84 := by decide) (hh : unpackHint .mlDSA44 badHint = none := by
      decide +kernel) : sigDecode .mlDSA44 (body ++ badHint) = none := by
  unfold sigDecode
  have htot : (body ++ badHint).length = 2420 := by rw [List.length_append, hlen, hblen]
  have hdrop : (body ++ badHint).drop 2336 = badHint := by
    rw [← hlen, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
  change (guard ((body ++ badHint).length == 2420) >>= fun _ =>
    unpackHint .mlDSA44 ((body ++ badHint).drop 2336) >>= _) = none; rw [htot, hdrop, hh]; rfl
private theorem sigDecode_none_of_len (bytes : List Byte) (hne : bytes.length ≠ 2420) :
    sigDecode .mlDSA44 bytes = none := by
  unfold sigDecode; change (guard (bytes.length == 2420) >>= _) = none
  rw [beq_false_of_ne hne]; rfl
private theorem sigZ44_eq_zero (i : Fin Level.mlDSA44.params.ℓ) (q : Fin 32) (r : Fin 8)
    (h0 : ¬(i.val = 0 ∧ q.val = 0)) (h1 : ¬(i.val = 1 ∧ q.val = 0))
    (h3 : ¬(i.val = 3 ∧ q.val = 31)) : sigZ44 i ⟨8 * q.val + r.val, by omega⟩ = 0 := by
  unfold sigZ44; have hℓ : Level.mlDSA44.params.ℓ = 4 := rfl
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
  rcases hi with h | h | h | h <;> rw [h] <;> dsimp only <;>
    first | rfl | (split_ifs <;> first | rfl | omega)

/-- Spec-derived NIST FIPS 204 Algorithms 26–27 `encodeSignature` / `sigDecode` vector at
ML-DSA-44 verifying the full 2,420-byte encoding of a non-zero digest, non-zero signed response
`z` (rows `0`, `1`, and coefficient `255` of row `3`), and non-empty sparse hints (`hint44`),
round-trip `sigDecode`, and strict `sigDecode` rejections for wrong length and malformed hints. -/
theorem fips204_signature_encode_sigDecode_and_rejections :
    let encoded := encodeSignature .mlDSA44 sig44Fixture
    let b := sigBody44Expected; let h := hint44BytesExpected
    encoded = b ++ h ∧ encoded.length = 2420 ∧
    (List.range 4).map (fun j => (131072 : ZMod 8380417) -
      ↑(unpackCoeff (Keccak.bytesToBitsLE ((encoded.drop 32).take 9)) 18 j)) =
      [130000, -130000, 42424, -55555] ∧
    sigDecode .mlDSA44 encoded = some sig44Fixture ∧
    sigDecode .mlDSA44 (encoded.take 2419) = none ∧ sigDecode .mlDSA44 (encoded ++ [0]) = none ∧
    sigDecode .mlDSA44 (b ++ h.set 81 2) = none ∧ sigDecode .mlDSA44 (b ++ h.set 83 81) = none ∧
    sigDecode .mlDSA44 (b ++ (h.set 0 0x11).set 1 0x03) = none ∧
    sigDecode .mlDSA44 (b ++ h.set 79 0x01) = none := by
  have hdec : sigDecode .mlDSA44 (encodeSignature .mlDSA44 sig44Fixture) = some sig44Fixture :=
    sigDecode_encodeSignature .mlDSA44 sig44Fixture (by decide) responseShort_sigZ44
      (by decide +kernel)
  have henc : encodeSignature .mlDSA44 sig44Fixture = sigBody44Expected ++ hint44BytesExpected := by
    have hz : block8 18 (fun _ => ((131072 : ℤ) - (0 : ZMod 8380417).valMinAbs).toNat) 0 =
        zeroZBlock18 ++ zeroZBlock18 := by decide +kernel
    have hhint : encodeHint (s := .mlDSA44) hint44 = hint44BytesExpected := by decide +kernel
    rw [encodeSignature, packSigned]; dsimp only [sig44Fixture]
    rw [hhint, show Level.mlDSA44.params.γ₁.log2 + 1 = 18 from rfl,
      show Level.mlDSA44.params.γ₁ = 131072 from rfl]
    rw [packCoeffs_eq_blocks8_of_eq 18 _ (fun i q =>
      if i.val = 0 ∧ q.val = 0 then
        [0x30, 0x04, 0x40, 0xef, 0x8f, 0xa4, 0xd5, 0x40, 0xb6] ++ zeroZBlock18
      else if i.val = 1 ∧ q.val = 0 then
        [0xff, 0xff, 0x05, 0x00, 0x08, 0x00, 0x20, 0x00, 0x80] ++ zeroZBlock18
      else if i.val = 3 ∧ q.val = 31 then
        zeroZBlock18 ++ [0x00, 0x00, 0x02, 0x00, 0x08, 0x00, 0xe0, 0x3d, 0x7f]
      else zeroZBlock18 ++ zeroZBlock18)]
    · decide +kernel
    · intro i q; by_cases h0 : i.val = 0 ∧ q.val = 0
      · rw [show i = ⟨0, by decide⟩ from Fin.ext h0.1, show q = 0 from Fin.ext h0.2]; decide +kernel
      · by_cases h1 : i.val = 1 ∧ q.val = 0
        · rw [show i = ⟨1, by decide⟩ from Fin.ext h1.1, show q = 0 from Fin.ext h1.2]
          decide +kernel
        · by_cases h3 : i.val = 3 ∧ q.val = 31
          · rw [show i = ⟨3, by decide⟩ from Fin.ext h3.1, show q = 31 from Fin.ext h3.2]
            decide +kernel
          · simp only [h0, h1, h3, ↓reduceIte]; exact block8_eq_const 18 _ _ q _ (fun r => by
              rw [sigZ44_eq_zero i q r h0 h1 h3]; rfl) hz
  have hblen : sigBody44Expected.length = 2336 := by decide +kernel
  have hlen : (sigBody44Expected ++ hint44BytesExpected).length = 2420 := by
    rw [List.length_append, hblen]; decide
  dsimp only; rw [henc]
  refine ⟨rfl, hlen, by decide +kernel, henc ▸ hdec,
    sigDecode_none_of_len _ (by rw [List.length_take, hlen]; decide),
    sigDecode_none_of_len _ (by rw [List.length_append, hlen]; decide),
    sigDecode_none_of_hint _ _ hblen, sigDecode_none_of_hint _ _ hblen,
    sigDecode_none_of_hint _ _ hblen, sigDecode_none_of_hint _ _ hblen⟩

/-! ### 7. Real `Xofs.shake` (`SHAKE128` / `SHAKE256`) expansion vectors -/

private def seed44 : FixedBytes 32 := ofBytes (byteRange 0x00 32)
private def trSample : List Byte := byteRange 0x40 64
private def fmtUnaligned5 : List Bool := [true, false, true, true, false]
private def fmtByteAligned : List Bool := Keccak.bytesToBitsLE [0x00, 0x02, 0x68, 0x69, 0x4d, 0x4c]
private def exp44RhoExpected : List Byte :=
  [0xd7, 0xb2, 0xb4, 0x72, 0x54, 0xaa, 0xe0, 0xdb, 0x45, 0xe7, 0x93, 0x0d, 0x4a, 0x98, 0xd2, 0xc9,
   0x7d, 0x8f, 0x13, 0x97, 0xd1, 0x78, 0x9d, 0xaf, 0xa1, 0x70, 0x24, 0xb3, 0x16, 0xe9, 0xbe, 0xc9]
private def exp44RhoPrimeExpected : List Byte :=
  [0x55, 0xb7, 0x50, 0x0e, 0x19, 0x1b, 0xd0, 0x31, 0x22, 0x13, 0x35, 0xa1, 0xf8, 0x91, 0x34, 0xa5,
   0xbe, 0x67, 0xe8, 0x02, 0x62, 0xbb, 0x5c, 0xf1, 0x02, 0x78, 0xd6, 0x50, 0x67, 0x7d, 0x2a, 0x19,
   0x2d, 0x4f, 0x6c, 0xb1, 0x74, 0x74, 0xd6, 0x74, 0xa7, 0x19, 0x7a, 0x0a, 0x03, 0x55, 0xb5, 0xf0,
   0xdc, 0x26, 0x00, 0xbc, 0x48, 0x93, 0x38, 0x9a, 0x83, 0x61, 0x34, 0x6c, 0xf8, 0x07, 0x89, 0x60]
private def exp44KeyExpected : List Byte :=
  [0x39, 0xce, 0x0f, 0x7f, 0x77, 0xf8, 0xdb, 0x56, 0x44, 0xdc, 0xda, 0x36, 0x6b, 0xfe, 0x47, 0x34,
   0xbd, 0x95, 0xf4, 0x35, 0xff, 0x9a, 0x61, 0x3a, 0xa5, 0x4a, 0xa4, 0x1c, 0x2c, 0x69, 0x4c, 0x04]
private def muUnalignedExpected : List Byte :=
  [0x54, 0xcc, 0x17, 0xd0, 0x14, 0xb9, 0x56, 0xf7, 0xc7, 0x95, 0x81, 0x92, 0x8b, 0xd3, 0x35, 0x36,
   0x3b, 0x69, 0xaa, 0xe3, 0x11, 0xc5, 0x99, 0xfb, 0x49, 0x64, 0x70, 0xb5, 0x82, 0x00, 0x1b, 0xb0,
   0x6c, 0xba, 0x1a, 0x33, 0xf0, 0xc8, 0xed, 0x25, 0xcf, 0x0f, 0xef, 0xf5, 0x28, 0xdc, 0xc8, 0xe3,
   0xa9, 0x31, 0x9e, 0x83, 0x79, 0xde, 0x4a, 0x71, 0x9e, 0x17, 0x2c, 0xc9, 0x9a, 0x93, 0x5e, 0x52]
private def muAlignedExpected : List Byte :=
  [0x39, 0x6b, 0xa9, 0x21, 0xc6, 0xc1, 0xd2, 0xc0, 0x93, 0x17, 0x13, 0x0d, 0xa6, 0x66, 0x20, 0x5e,
   0x3a, 0xf5, 0xa2, 0xd6, 0x7d, 0x70, 0x8b, 0x87, 0x53, 0xfb, 0x22, 0xe3, 0xd2, 0xe4, 0x32, 0xe5,
   0xe8, 0xff, 0x8a, 0x7e, 0x0a, 0x36, 0x32, 0x21, 0x7e, 0xb8, 0x13, 0x87, 0xcf, 0xe1, 0x5f, 0x13,
   0xc7, 0xfe, 0xd4, 0xa1, 0x8b, 0x4b, 0xbe, 0xe0, 0x73, 0x3e, 0x8d, 0x66, 0x14, 0xa4, 0x3b, 0x4f]

/-- Real FIPS 202 `Xofs.shake` (`SHAKE256`) kernel-verified vectors for Algorithm 6
`Xofs.expandKeySeed` (`keySeedInput`, producing full 128-byte `ρ ‖ ρ' ‖ K`) and Algorithm 8
`representativeFromTr` (`representativeInput`), byte-aligned and 5-bit non-byte-aligned. -/
theorem fips204_shake_expandKeySeed_and_representativeFromTr :
    (keySeedInput .mlDSA44 seed44).length = 272 ∧
    Xofs.shake.expandKeySeed .mlDSA44 seed44 =
      exp44RhoExpected ++ exp44RhoPrimeExpected ++ exp44KeyExpected ∧
    (representativeInput trSample fmtUnaligned5).length = 517 ∧
    representativeFromTr trSample fmtUnaligned5 = Keccak.bytesToBitsLE muUnalignedExpected ∧
    representativeFromTr trSample fmtByteAligned = Keccak.bytesToBitsLE muAlignedExpected := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · simp only [Xofs.expandKeySeed, Xofs.shake]
    rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
  all_goals
    simp only [representativeFromTr, Xofs.representativeFromTr, Xofs.shake]
    refine congrArg Keccak.bytesToBitsLE ?_; rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
private def ballDigest44 : List Byte := byteRange 0x10 32
private def ballDigest65 : List Byte := byteRange 0x30 48
private def ball44Pos1 : List ℕ :=
  [8, 20, 37, 42, 66, 67, 80, 87, 89, 91, 99, 143, 168, 199, 200, 202, 217, 223, 231, 232, 249]
private def ball44Neg1 : List ℕ :=
  [12, 16, 40, 50, 54, 70, 85, 92, 105, 133, 138, 180, 195, 216, 220, 233, 242, 250]
private def ball65Pos1 : List ℕ :=
  [45, 73, 113, 129, 130, 131, 132, 134, 143, 151, 168, 169, 177, 189, 191, 192, 198, 208,
   215, 219, 228, 235, 242, 243, 244]
private def ball65Neg1 : List ℕ :=
  [6, 23, 32, 33, 35, 36, 43, 49, 54, 64, 65, 74, 85, 90, 125, 138, 144, 146, 152, 157, 180,
   225, 237, 250]
/-- Real FIPS 202 `Xofs.shake` (`SHAKE256` and `SHAKE128`) kernel-verified expansion vectors for
Algorithm 29 `sampleInBall` (ML-DSA-44/65 non-zero digests, verifying all 39 + 49 support signs +
zero witnesses), Algorithms 14 & 30 `RejNTTPoly` prefix (`nttCandidate`, `rejNTTCoefficients`, and
`Xofs.shake.h128` stream prefixes at `[0, 0]` and asymmetric `[1, 0]` vs `[0, 1]`), and Algorithms
15 & 31 `RejBoundedPoly` (`boundedCoeff` `η = 2, 4` and real `Xofs.shake.secretPoly` at nonces `0`,
`1`, and `4 = ℓ` for ML-DSA-44). (Wrapper-level Algorithm 32 `Xofs.expandA` and Algorithm 33
`Xofs.expandS` addressing checks live in `CslibFrontierTests.Crypto.MLDSAFIPS204`.) -/
theorem fips204_shake_sampleInBall_rejNTT_rejBounded_vectors :
    let s00 := Xofs.shake.h128.readBytes (exp44RhoExpected ++ [0, 0]) 168
    let s10 := Xofs.shake.h128.readBytes (exp44RhoExpected ++ [1, 0]) 168
    (sampleInBall .mlDSA44 ballDigest44).map (checkBallSupport ball44Pos1 ball44Neg1 [0, 7, 255]) =
      some true ∧
    (sampleInBall .mlDSA65 ballDigest65).map (checkBallSupport ball65Pos1 ball65Neg1 [0, 5, 255]) =
      some true ∧
    (s00.take 12 == [0xc2, 0x48, 0x9a, 0xe0, 0x4b, 0x55, 0x14, 0x39, 0x04, 0xa4, 0xc5, 0x87] &&
      (rejNTTCoefficients s00).take 8 ==
        [1722562, 5589984, 276756, 509348, 6132758, 2526390, 3076112, 5641563]) = true ∧
    (s10.take 12 == [0xab, 0x71, 0x40, 0x22, 0x6b, 0x76, 0x36, 0x2e, 0x62, 0x16, 0x8c, 0x25] &&
      (rejNTTCoefficients s10).take 8 ==
        [4223403, 7760674, 6434358, 2460694, 659489, 4944626, 1310477, 6325170]) = true ∧
    Xofs.shake.h128.readBytes (exp44RhoExpected ++ [1, 0]) 12 ≠
      Xofs.shake.h128.readBytes (exp44RhoExpected ++ [0, 1]) 12 ∧
    (Xofs.shake.secretPoly .mlDSA44 exp44RhoPrimeExpected 0).map
      (fun p => (polyPrefix p 12, p 255)) =
      some ([2, -2, -1, 2, 2, -2, -1, -1, -1, -2, 2, 0], 0) ∧
    (Xofs.shake.secretPoly .mlDSA44 exp44RhoPrimeExpected 1).map
      (fun p => (polyPrefix p 12, p 255)) =
      some ([-2, 0, 2, -2, 0, 2, -1, 0, 1, 2, 1, -2], 1) ∧
    (Xofs.shake.secretPoly .mlDSA44 exp44RhoPrimeExpected 4).map
      (fun p => (polyPrefix p 12, p 255)) =
      some ([0, -1, 1, -1, 2, 1, 0, 0, -1, 1, -1, 0], -1) ∧
    (nttCandidate 0x00 0xe0 0x7f = 8380416 ∧ nttCandidate 0x01 0xe0 0x7f = 8380417 ∧
     nttCandidate 0x00 0xe0 0xff = 8380416 ∧ nttCandidate 0x01 0xe0 0xff = 8380417 ∧
     rejNTTCoefficients [0x00, 0xe0, 0x7f, 0x01, 0xe0, 0x7f, 0x00, 0xe0, 0xff, 0x01, 0xe0, 0xff] =
       [8380416, 8380416] ∧
     (List.range 16).map (boundedCoeff 2) =
       [some 2, some 1, some 0, some (-1), some (-2), some 2, some 1, some 0, some (-1), some (-2),
        some 2, some 1, some 0, some (-1), some (-2), none] ∧
     (List.range 16).map (boundedCoeff 4) =
       [some 4, some 3, some 2, some 1, some 0, some (-1), some (-2), some (-3), some (-4),
        none, none, none, none, none, none, none]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · simp only [sampleInBall, Xofs.sampleInBall, sampleInBallBytes, parse_eq_parseFast,
      ExtendableOutput.readBytes, Xofs.shake]; rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
  · simp only [sampleInBall, Xofs.sampleInBall, sampleInBallBytes, parse_eq_parseFast,
      ExtendableOutput.readBytes, Xofs.shake]; rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
  · simp only [ExtendableOutput.readBytes, Xofs.shake]
    rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
  · simp only [ExtendableOutput.readBytes, Xofs.shake]
    rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
  · have h10 : Xofs.shake.h128.readBytes (exp44RhoExpected ++ [1, 0]) 12 =
        [0xab, 0x71, 0x40, 0x22, 0x6b, 0x76, 0x36, 0x2e, 0x62, 0x16, 0x8c, 0x25] := by
      simp only [ExtendableOutput.readBytes, Xofs.shake]
      rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
    have h01 : Xofs.shake.h128.readBytes (exp44RhoExpected ++ [0, 1]) 12 =
        [0x95, 0xbe, 0xc2, 0xc2, 0xba, 0xb4, 0xc7, 0x81, 0x95, 0x02, 0x29, 0x60] := by
      simp only [ExtendableOutput.readBytes, Xofs.shake]
      rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
    rw [h10, h01]
    decide
  · simp only [Xofs.secretPoly, ExtendableOutput.readBytes, Xofs.shake]
    rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
  · simp only [Xofs.secretPoly, ExtendableOutput.readBytes, Xofs.shake]
    rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel
  · simp only [Xofs.secretPoly, ExtendableOutput.readBytes, Xofs.shake]
    rw [bitSponge_oneBlock_eq_fast] <;> decide +kernel

end CslibFrontierTests.Crypto.Vectors.FIPS204MldsaCodecs
