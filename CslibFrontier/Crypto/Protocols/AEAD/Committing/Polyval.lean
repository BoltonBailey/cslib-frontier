/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Probability.HashFamily.Transport

/-!
# RFC 8452 `POLYVAL` Universal Hash and AXU / XOR-DUF Bound

This module formalizes the `POLYVAL` keyed universal hash function of RFC 8452 (Sections 3–4 and
Appendix A) over `GF(2^128)` (`x^128 + x^127 + x^126 + x^121 + 1`), together with its exact
algebraic correspondence to `Cslib.Crypto.ghash128` and its `ℓ / 2 ^ 128` almost-XOR-universal
(`IsDeltaUniversalHash`) security bound.

By RFC 8452 Appendix A, `POLYVAL` evaluation on 16-byte little-endian blocks is conjugate to
`Cslib.Crypto.ghash128` (over `Cslib.BinaryField 128`, modulo `X^128 + X^7 + X^2 + X + 1`) via
128-bit reversal (`bitrev128`) and multiplication of the reversed hash key by `X`:

$$\mathrm{POLYVAL}(H, [X_1, \dots, X_m]) =
  \mathrm{bitrev}_{128}\!\Big(\mathrm{ghash}_{128}\big(\mathrm{mul}_X(\mathrm{bitrev}_{128}(H)),
    [\mathrm{bitrev}_{128}(X_1), \dots, \mathrm{bitrev}_{128}(X_m)]\big)\Big).$$

Using `Cslib.clmul` and `Cslib.GF2Pow128.reduceGf128Code`, our single canonical definition
`polyval` is simultaneously:
1. fast and fully computable for kernel-checked RFC 8452 Appendix A test vectors (`decide`);
2. provably equal to `ghash128` under `bitrev128` and `mul_X` (`polyval_eq_ghash128`), transferring
   `Cslib.Crypto.isDeltaUniversalHash_ghashBits` directly to `POLYVAL` on RFC 8452 Section 4
   padded `(aad, pt)` framing (`isDeltaUniversalHash_polyvalBits_gcmSivHashBlocks` and
   `prob_polyval_xor_eq_le`);
3. accompanied by a missing-check counterexample (`polyval_nil_eq_zero_singleton`) showing that
   omitting the RFC 8452 length block allows `[]` and `[0]` to collide under every key `H`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.bitrev128Nat`,
  `Cslib.Crypto.Protocols.AEAD.Committing.bitrev128`: 128-bit reversal on `ℕ` and as an additive
  automorphism `BitString 128 ≃+ BitString 128`.
* `Cslib.Crypto.Protocols.AEAD.Committing.fixedBytes16EquivFin`,
  `Cslib.Crypto.Protocols.AEAD.Committing.fixedBytes16EquivBits`: little-endian bijections
  between `FixedBytes 16`, `Fin (2 ^ 128)`, and `BitString 128`.
* `Cslib.Crypto.Protocols.AEAD.Committing.polyvalStep`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyval`: canonical executable RFC 8452 `POLYVAL`.
* `Cslib.Crypto.Protocols.AEAD.Committing.padBytes16ToBlocks`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivLengthBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivHashBlocks`: RFC 8452 Section 4 16-byte zero
  padding and 64-bit little-endian bit-length framing.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.polyval_eq_ghash128`: exact RFC 8452 Appendix A
  correspondence between `polyval` and `Cslib.Crypto.ghash128`.
* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivHashBlocks_inj`: RFC 8452 Section 4 framing is
  injective for inputs shorter than `2 ^ 61` bytes.
* `Cslib.Crypto.Protocols.AEAD.Committing.isDeltaUniversalHash_polyvalBits_gcmSivHashBlocks`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prob_polyval_xor_eq_le`: exact `ℓ / 2 ^ 128`-AXU
  (XOR-DUF) bound for `polyval` on RFC 8452 Section 4 inputs.
* `Cslib.Crypto.Protocols.AEAD.Committing.polyval_nil_eq_zero_singleton`: omitting the length
  block collapses `[]` and `[0]` under every hash key `H`.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal

/-! ### 1. Little-endian `xorFixedBytes` compatibility and 128-bit reversal -/

/-- `fixedBytesToNatLE` maps byte-wise XOR to `Nat.xor`. -/
theorem fixedBytesToNatLE_xorFixedBytes {k : ℕ} (a b : FixedBytes k) :
    fixedBytesToNatLE (xorFixedBytes a b) = fixedBytesToNatLE a ^^^ fixedBytesToNatLE b := by
  induction k with
  | zero => simp [fixedBytesToNatLE]
  | succ k ih =>
    have hstep (c : FixedBytes (k + 1)) :
        fixedBytesToNatLE c =
          2 ^ 8 * fixedBytesToNatLE (fun i : Fin k => c i.succ) + (c 0).val := by
      rw [← bytesToNatLE_toList, FixedBytes.toList, List.ofFn_succ, bytesToNatLE_cons,
        Nat.add_comm, show (256 : ℕ) = 2 ^ 8 from rfl]
      simpa only [FixedBytes.toList] using congrArg (2 ^ 8 * · + (c 0).val)
        (bytesToNatLE_toList (fun i : Fin k => c i.succ))
    rw [hstep, hstep a, hstep b,
      show (fun i : Fin k => xorFixedBytes a b i.succ) =
          xorFixedBytes (fun i => a i.succ) (fun i => b i.succ) from rfl, ih]
    have hlt : (a 0).val ^^^ (b 0).val < 2 ^ 8 := Nat.xor_lt_two_pow (a 0).isLt (b 0).isLt
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_xor, xorFixedBytes, xorByte,
      Nat.testBit_two_pow_mul_add _ (a 0).isLt, Nat.testBit_two_pow_mul_add _ (b 0).isLt,
      Nat.testBit_two_pow_mul_add _ hlt]
    split_ifs <;> simp

/-- Little-endian bijection `FixedBytes 16 ≃ Fin (2 ^ 128)`. -/
@[expose]
def fixedBytes16EquivFin : FixedBytes 16 ≃ Fin (2 ^ 128) where
  toFun b := ⟨fixedBytesToNatLE b, fixedBytesToNatLE_lt b⟩
  invFun m := natToFixedBytesLE 16 m.val
  left_inv b := natToFixedBytesLE_fixedBytesToNatLE b
  right_inv m := Fin.ext (fixedBytesToNatLE_natToFixedBytesLE m.isLt)

/-- Little-endian bijection `FixedBytes 16 ≃ BitString 128`. -/
@[expose]
def fixedBytes16EquivBits : FixedBytes 16 ≃ BitString 128 :=
  fixedBytes16EquivFin.trans (BitString.equivFin 128).symm

/-- `BitString.equivFin 128` of `fixedBytes16EquivBits b` equals `fixedBytesToNatLE b`. -/
@[simp, scoped grind =]
theorem val_equivFin_fixedBytes16EquivBits (b : FixedBytes 16) :
    (BitString.equivFin 128 (fixedBytes16EquivBits b)).val = fixedBytesToNatLE b := by
  simp [fixedBytes16EquivBits, fixedBytes16EquivFin]

/-- `fixedBytes16EquivBits` converts `xorFixedBytes` to `BitString` addition (XOR). -/
@[simp, scoped grind =]
theorem fixedBytes16EquivBits_xorFixedBytes (a b : FixedBytes 16) :
    fixedBytes16EquivBits (xorFixedBytes a b) =
      fixedBytes16EquivBits a + fixedBytes16EquivBits b :=
  (BitString.equivFin 128).injective <| Fin.ext <| by
    rw [BitString.val_equivFin_add, val_equivFin_fixedBytes16EquivBits,
      val_equivFin_fixedBytes16EquivBits, val_equivFin_fixedBytes16EquivBits,
      fixedBytesToNatLE_xorFixedBytes]

/-- Reverse the low 128 bits of `x` (bit `i` moves to bit `127 - i`). -/
@[expose]
def bitrev128Nat (x : ℕ) : ℕ :=
  ((fun p : ℕ × ℕ => (p.1 >>> 1, (p.2 <<< 1) ||| (p.1 &&& 1)))^[128] (x, 0)).2

private abbrev bitrevStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 >>> 1, (p.2 <<< 1) ||| (p.1 &&& 1))

private theorem testBit_bitrevStep_iterate : ∀ (n x acc i : ℕ),
    ((bitrevStep^[n] (x, acc)).2).testBit i =
      if i < n then x.testBit (n - 1 - i) else acc.testBit (i - n)
  | 0, _, _, _ => by simp
  | n + 1, x, acc, i => by
    rw [Function.iterate_succ_apply, bitrevStep, testBit_bitrevStep_iterate n]
    split_ifs with hin h1
    · simp only [Nat.testBit_shiftRight, show n + 1 - 1 - i = 1 + (n - 1 - i) by omega]
    · omega
    · have heq : i = n := by omega
      subst heq
      simp
    · have h1bit : (1 : ℕ).testBit (i - n) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (show 1 ≤ i - n by omega)))
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
        show 1 ≤ i - n by omega, show i - n - 1 = i - (n + 1) by omega,
        h1bit, Bool.and_false, Bool.or_false, decide_true, Bool.true_and]

/-- `bitrev128Nat x` is strictly below `2 ^ 128`. -/
theorem bitrev128Nat_lt (x : ℕ) : bitrev128Nat x < 2 ^ 128 := by
  have hmod : bitrev128Nat x = bitrev128Nat x % 2 ^ 128 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 128
    · simp [hi]
    · have h : (bitrev128Nat x).testBit i = false := by
        have ht := testBit_bitrevStep_iterate 128 x 0 i
        simp only [hi, ↓reduceIte, Nat.zero_testBit] at ht
        exact ht
      simp only [h, hi, decide_false, Bool.false_and]
  exact hmod ▸ Nat.mod_lt _ (by decide)

scoped grind_pattern bitrev128Nat_lt => bitrev128Nat x

private theorem eq_of_testBit_lt_128 {x y : ℕ} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128)
    (h : ∀ i < 128, x.testBit i = y.testBit i) : x = y := by
  rw [← Nat.mod_eq_of_lt hx, ← Nat.mod_eq_of_lt hy]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 128
  · simp [hi, h i hi]
  · simp [hi]

/-- Bit `i < 128` of `bitrev128Nat x` equals bit `127 - i` of `x`. -/
@[simp, scoped grind =]
theorem testBit_bitrev128Nat (x : ℕ) {i : ℕ} (hi : i < 128) :
    (bitrev128Nat x).testBit i = x.testBit (127 - i) := by
  have h := testBit_bitrevStep_iterate 128 x 0 i
  simp only [hi, ↓reduceIte] at h
  exact h

/-- `bitrev128Nat` is an involution on codes below `2 ^ 128`. -/
@[simp, scoped grind =]
theorem bitrev128Nat_bitrev128Nat {x : ℕ} (hx : x < 2 ^ 128) :
    bitrev128Nat (bitrev128Nat x) = x :=
  eq_of_testBit_lt_128 (bitrev128Nat_lt _) hx fun i hi => by
    rw [testBit_bitrev128Nat _ hi, testBit_bitrev128Nat _ (by omega),
      show 127 - (127 - i) = i by omega]

/-- 128-bit reversal as an additive automorphism `BitString 128 ≃+ BitString 128`. -/
@[expose]
def bitrev128 : BitString 128 ≃+ BitString 128 where
  toFun b i := b ⟨127 - i.val, by omega⟩
  invFun b i := b ⟨127 - i.val, by omega⟩
  left_inv b :=
    funext fun i => congrArg b (Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt i.isLt)))
  right_inv b :=
    funext fun i => congrArg b (Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt i.isLt)))
  map_add' _ _ := rfl

/-- `bitrev128` is self-inverse. -/
@[simp, scoped grind =]
theorem bitrev128_bitrev128 (b : BitString 128) : bitrev128 (bitrev128 b) = b :=
  bitrev128.left_inv b

/-- `BitString.equivFin 128` commutes with `bitrev128` and `bitrev128Nat`. -/
@[simp, scoped grind =]
theorem val_equivFin_bitrev128 (b : BitString 128) :
    (BitString.equivFin 128 (bitrev128 b)).val = bitrev128Nat (BitString.equivFin 128 b).val :=
  eq_of_testBit_lt_128 (BitString.equivFin 128 _).isLt (bitrev128Nat_lt _) fun i hi => by
    rw [testBit_bitrev128Nat _ hi, BitString.testBit_equivFin _ ⟨i, hi⟩,
      BitString.testBit_equivFin _ ⟨127 - i, by omega⟩]
    rfl

/-! ### 2. Canonical executable RFC 8452 `POLYVAL` and Appendix A equivalence -/

/-- One Horner step of `POLYVAL` in reversed `BinaryField 128` coordinates:
`accRev ↦ reduceGf128Code (clmulFuel 128 (accRev ^^^ bitrev128Nat (fixedBytesToNatLE blk)) hRevX)`
(using structural-recursion `clmulFuel` for kernel reducibility; equal to `clmul` whenever
`hRevX < 2 ^ 128`). -/
@[expose]
def polyvalStep (hRevX accRev : ℕ) (blk : FixedBytes 16) : ℕ :=
  GF2Pow128.reduceGf128Code
    (clmulFuel 128 (accRev ^^^ bitrev128Nat (fixedBytesToNatLE blk)) hRevX)

/-- Canonical executable RFC 8452 `POLYVAL(H, blocks)` over `GF(2^128)` modulo
`x^128 + x^127 + x^126 + x^121 + 1`, using the RFC 8452 Appendix A isomorphism to `GF(2^128)`
modulo `X^128 + X^7 + X^2 + X + 1` (`Cslib.GF2Pow128.reduceGf128Code`). -/
@[expose]
def polyval (H : FixedBytes 16) (blocks : List (FixedBytes 16)) : FixedBytes 16 :=
  let hRevX := GF2Pow128.reduceGf128Code (clmulFuel 2 (bitrev128Nat (fixedBytesToNatLE H)) 2)
  natToFixedBytesLE 16 (bitrev128Nat (blocks.foldl (polyvalStep hRevX) 0))

/-- `polyval` on the empty block list is the all-zero 16-byte block. -/
@[simp, scoped grind =]
theorem polyval_nil (H : FixedBytes 16) : polyval H [] = fun _ => 0 := by
  have h0 : bitrev128Nat 0 = 0 := Nat.eq_of_testBit_eq fun i => by
    change (bitrevStep^[128] (0, 0)).2.testBit i = (0 : ℕ).testBit i
    rw [testBit_bitrevStep_iterate]
    simp
  funext i
  simp only [polyval, List.foldl_nil, h0, natToFixedBytesLE, Nat.zero_div, Nat.zero_mod]
  rfl

/-- Additive equivalence `BinaryField 128 ≃+ BitString 128`. -/
noncomputable abbrev bf128 : BinaryField 128 ≃+ BitString 128 :=
  BinaryField.equivBits (w := 128) (by decide)

private noncomputable def bf128X : BinaryField 128 :=
  AdjoinRoot.mk (leastIrreducible 128) (polyOfCode 2)

private theorem val_equivFin_bf128X :
    (BinaryField.equivFin (w := 128) (by decide) bf128X).val = 2 :=
  BinaryField.val_equivFin_mk_polyOfCode (w := 128) (by decide) (by decide)

private theorem bf128X_ne_zero : bf128X ≠ 0 := by
  intro h
  have hval := congrArg (fun x => (BinaryField.equivFin (w := 128) (by decide) x).val) h
  have h0 : (BinaryField.equivFin (w := 128) (by decide) (0 : BinaryField 128)).val = 0 := by
    change (BitString.equivFin 128 (bf128 0)).val = 0
    rw [map_zero]
    exact BitString.val_equivFin_false 128
  rw [val_equivFin_bf128X, h0] at hval
  omega

/-- The key-conjugation bijection `H ↦ bitrev128(H) · X` in `BitString 128` coordinates,
representing the RFC 8452 Appendix A key map from `POLYVAL` to `GHASH`. -/
noncomputable def polyvalKeyToGhashKey : BitString 128 ≃ BitString 128 :=
  bitrev128.toEquiv.trans
    (bf128.symm.toEquiv.trans
      ((Equiv.mulRight₀ bf128X bf128X_ne_zero).trans bf128.toEquiv))

private theorem val_equivFin_polyvalKeyToGhashKey (H : FixedBytes 16) :
    (BitString.equivFin 128 (polyvalKeyToGhashKey (fixedBytes16EquivBits H))).val =
      GF2Pow128.reduceGf128Code (clmul (bitrev128Nat (fixedBytesToNatLE H)) 2) := by
  change (BinaryField.equivFin (w := 128) (by decide)
    (bf128.symm (bitrev128 (fixedBytes16EquivBits H)) * bf128X)).val = _
  rw [GF2Pow128.val_equivFin_mul_128, val_equivFin_bf128X]
  change GF2Pow128.reduceGf128Code (clmul (BitString.equivFin 128 (bf128 _)).val 2) = _
  rw [AddEquiv.apply_symm_apply, val_equivFin_bitrev128, val_equivFin_fixedBytes16EquivBits]

private theorem polyvalStep_eq_clmul {hRevX : ℕ} (hlt : hRevX < 2 ^ 128) (accRev : ℕ)
    (blk : FixedBytes 16) :
    polyvalStep hRevX accRev blk =
      GF2Pow128.reduceGf128Code
        (clmul (accRev ^^^ bitrev128Nat (fixedBytesToNatLE blk)) hRevX) :=
  congrArg GF2Pow128.reduceGf128Code (clmulFuel_eq_clmul 128 _ _ hlt)

private theorem foldl_polyvalStep_eq_ghash128 (H : FixedBytes 16)
    (blocks : List (FixedBytes 16)) :
    blocks.foldl
        (polyvalStep
          (GF2Pow128.reduceGf128Code (clmulFuel 2 (bitrev128Nat (fixedBytesToNatLE H)) 2)))
        0 =
      (BitString.equivFin 128
        (ghash128 (polyvalKeyToGhashKey (fixedBytes16EquivBits H))
          (blocks.map (fun b => bitrev128 (fixedBytes16EquivBits b))))).val := by
  rw [clmulFuel_eq_clmul 2 _ 2 (by decide)]
  induction blocks using List.reverseRecOn with
  | nil =>
    rw [List.foldl_nil, List.map_nil, ghash128_nil]
    exact (BitString.val_equivFin_false 128).symm
  | append_singleton xs a ih =>
    have hlt : GF2Pow128.reduceGf128Code (clmul (bitrev128Nat (fixedBytesToNatLE H)) 2) < 2 ^ 128 :=
      val_equivFin_polyvalKeyToGhashKey H ▸ (BitString.equivFin 128 _).isLt
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, polyvalStep_eq_clmul hlt,
      List.map_append, List.map_singleton, val_equivFin_ghash128_concat,
      val_equivFin_polyvalKeyToGhashKey, val_equivFin_bitrev128,
      val_equivFin_fixedBytes16EquivBits]

/-- **RFC 8452 Appendix A Theorem**: `polyval H blocks` equals `ghash128` evaluated on bit-reversed
blocks with key `polyvalKeyToGhashKey (fixedBytes16EquivBits H)`, bit-reversed back into
`FixedBytes 16`. -/
theorem polyval_eq_ghash128 (H : FixedBytes 16) (blocks : List (FixedBytes 16)) :
    fixedBytes16EquivBits (polyval H blocks) =
      bitrev128 (ghash128 (polyvalKeyToGhashKey (fixedBytes16EquivBits H))
        (blocks.map (fun b => bitrev128 (fixedBytes16EquivBits b)))) :=
  (BitString.equivFin 128).injective <| Fin.ext <| by
    rw [val_equivFin_fixedBytes16EquivBits, val_equivFin_bitrev128, polyval,
      fixedBytesToNatLE_natToFixedBytesLE (bitrev128Nat_lt _), foldl_polyvalStep_eq_ghash128]

/-- **Missing-check counterexample (length block omitted)**: without RFC 8452 Section 4's trailing
length block, `polyval` is not collision-resistant even on empty vs all-zero inputs—`[]` and
`[0]` collide under *every* key `H`. -/
theorem polyval_nil_eq_zero_singleton (H : FixedBytes 16) :
    polyval H [] = polyval H [fun _ => 0] := by
  apply fixedBytes16EquivBits.injective
  have hzero : fixedBytes16EquivBits (fun _ => (0 : Byte)) = 0 := by
    simpa [polyval_nil, ghash128_nil] using polyval_eq_ghash128 H []
  simp [polyval_eq_ghash128, hzero, ghash128, ghashBits_def, ghash_cons_zero]

/-! ### 3. RFC 8452 Section 4 framing and `ℓ / 2 ^ 128` AXU / XOR-DUF theorem -/

/-- Zero-pad a byte list to whole 16-byte blocks (RFC 8452 Section 4). -/
@[expose]
def padBytes16ToBlocks (data : List Byte) : List (FixedBytes 16) :=
  List.ofFn fun i : Fin ((data.length + 15) / 16) =>
    fun j : Fin 16 => data.getD (i.val * 16 + j.val) 0

/-- Exact number of 16-byte blocks emitted by `padBytes16ToBlocks`. -/
@[simp, scoped grind =]
theorem length_padBytes16ToBlocks (data : List Byte) :
    (padBytes16ToBlocks data).length = (data.length + 15) / 16 := by
  simp [padBytes16ToBlocks]

/-- Byte strings of equal length with equal 16-byte padded blocks are equal. -/
theorem padBytes16ToBlocks_inj {xs ys : List Byte} (hlen : xs.length = ys.length)
    (h : padBytes16ToBlocks xs = padBytes16ToBlocks ys) : xs = ys := by
  refine List.ext_getElem hlen fun t ht₁ ht₂ => ?_
  unfold padBytes16ToBlocks at h
  have hblk := congrFun (List.getElem_of_eq h (i := t / 16)
    (by simpa only [List.length_ofFn] using (show t / 16 < (xs.length + 15) / 16 by omega)))
    ⟨t % 16, Nat.mod_lt _ (by decide)⟩
  simpa [List.getElem_ofFn, Nat.div_add_mod' t 16, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂] using hblk

/-- RFC 8452 Section 4 length block: `le64(aadLen * 8) ‖ le64(ptLen * 8)`. -/
@[expose]
def gcmSivLengthBlock (aadLen ptLen : ℕ) : FixedBytes 16 :=
  fun i =>
    if h : i.val < 8 then
      natToFixedBytesLE 8 (aadLen * 8) ⟨i.val, h⟩
    else
      natToFixedBytesLE 8 (ptLen * 8) ⟨i.val - 8, by omega⟩

/-- Byte lengths strictly below `2 ^ 61` (i.e. bit lengths `< 2 ^ 64`) are uniquely recovered from
`gcmSivLengthBlock`. -/
theorem gcmSivLengthBlock_inj {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ < 2 ^ 61) (hb₁ : b₁ < 2 ^ 61) (ha₂ : a₂ < 2 ^ 61) (hb₂ : b₂ < 2 ^ 61)
    (h : gcmSivLengthBlock a₁ b₁ = gcmSivLengthBlock a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hl : natToFixedBytesLE 8 (a₁ * 8) = natToFixedBytesLE 8 (a₂ * 8) :=
    funext fun j => by simpa [gcmSivLengthBlock, j.isLt] using congrFun h ⟨j.val, by omega⟩
  have hr : natToFixedBytesLE 8 (b₁ * 8) = natToFixedBytesLE 8 (b₂ * 8) :=
    funext fun j => by
      simpa [gcmSivLengthBlock, show ¬ 8 + j.val < 8 by omega] using
        congrFun h ⟨8 + j.val, by omega⟩
  have ha8 := natToFixedBytesLE_injOn 8 (show a₁ * 8 < 2 ^ (8 * 8) by omega)
    (show a₂ * 8 < 2 ^ (8 * 8) by omega) hl
  have hb8 := natToFixedBytesLE_injOn 8 (show b₁ * 8 < 2 ^ (8 * 8) by omega)
    (show b₂ * 8 < 2 ^ (8 * 8) by omega) hr
  omega

/-- RFC 8452 Section 4 `POLYVAL` input blocks:
`pad16(aad) ‖ pad16(plaintext) ‖ le64(aad.length * 8) ‖ le64(plaintext.length * 8)`. -/
@[expose]
def gcmSivHashBlocks (aad pt : List Byte) : List (FixedBytes 16) :=
  padBytes16ToBlocks aad ++ padBytes16ToBlocks pt ++ [gcmSivLengthBlock aad.length pt.length]

/-- Exact block count of `gcmSivHashBlocks`. -/
@[simp, scoped grind =]
theorem length_gcmSivHashBlocks (aad pt : List Byte) :
    (gcmSivHashBlocks aad pt).length = (aad.length + 15) / 16 + (pt.length + 15) / 16 + 1 := by
  simp [gcmSivHashBlocks, Nat.add_assoc]

/-- RFC 8452 Section 4 `POLYVAL` framing is injective on `(aad, pt)` pairs with lengths `< 2 ^ 61`
bytes. -/
theorem gcmSivHashBlocks_inj {aad₁ pt₁ aad₂ pt₂ : List Byte}
    (ha₁ : aad₁.length < 2 ^ 61) (hp₁ : pt₁.length < 2 ^ 61)
    (ha₂ : aad₂.length < 2 ^ 61) (hp₂ : pt₂.length < 2 ^ 61)
    (h : gcmSivHashBlocks aad₁ pt₁ = gcmSivHashBlocks aad₂ pt₂) :
    aad₁ = aad₂ ∧ pt₁ = pt₂ := by
  have hlast : gcmSivLengthBlock aad₁.length pt₁.length =
      gcmSivLengthBlock aad₂.length pt₂.length := by
    simpa [gcmSivHashBlocks] using congrArg (·.getLastD (fun _ => 0)) h
  obtain ⟨hal, hpl⟩ := gcmSivLengthBlock_inj ha₁ hp₁ ha₂ hp₂ hlast
  obtain ⟨h1, h2⟩ := List.append_inj (List.append_inj_left' h rfl)
    (by simp [length_padBytes16ToBlocks, hal])
  exact ⟨padBytes16ToBlocks_inj hal h1, padBytes16ToBlocks_inj hpl h2⟩

/-- `POLYVAL` conjugated to `BitString 128` keys and digests. -/
@[expose]
def polyvalBits (H : BitString 128) (blocks : List (FixedBytes 16)) : BitString 128 :=
  fixedBytes16EquivBits (polyval (fixedBytes16EquivBits.symm H) blocks)

/-- **RFC 8452 `POLYVAL` is an `ℓ / 2 ^ 128`-XOR-DUF (AXU)** on every injective family of
`(aad, pt)` pairs shorter than `2 ^ 61` bytes with at most `ℓ` framed blocks (length block
included). -/
-- game-spelling: exempt[ennreal-in-signature] (IsDeltaUniversalHash in Universal.lean uses ℝ≥0∞)
theorem isDeltaUniversalHash_polyvalBits_gcmSivHashBlocks {X : Type*} {ℓ : ℕ}
    (aad pt : X → List Byte) (hinj : ∀ x x', aad x = aad x' → pt x = pt x' → x = x')
    (ha : ∀ x, (aad x).length < 2 ^ 61) (hp : ∀ x, (pt x).length < 2 ^ 61)
    (hlen : ∀ x, (gcmSivHashBlocks (aad x) (pt x)).length ≤ ℓ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun H x => polyvalBits H (gcmSivHashBlocks (aad x) (pt x))) ((ℓ : ℝ≥0∞) / 2 ^ 128) := by
  let enc : X → List (BitString 128) :=
    fun x => (gcmSivHashBlocks (aad x) (pt x)).map (fun b => bitrev128 (fixedBytes16EquivBits b))
  have hblockInj :
      Function.Injective (fun b : FixedBytes 16 => bitrev128 (fixedBytes16EquivBits b)) :=
    bitrev128.injective.comp fixedBytes16EquivBits.injective
  have hpost := (isDeltaUniversalHash_ghashBits (ℓ := ℓ) bf128 enc
    (fun x x' h =>
      let ⟨haEq, hpEq⟩ := gcmSivHashBlocks_inj (ha x) (hp x) (ha x') (hp x')
        (List.map_injective_iff.mpr hblockInj h)
      hinj x x' haEq hpEq)
    (fun x x' h => by
      have ⟨hal, hpl⟩ := gcmSivLengthBlock_inj (ha x) (hp x) (ha x') (hp x')
        (hblockInj (by simpa [enc, gcmSivHashBlocks] using h))
      simp [enc, hal, hpl])
    (fun x => by simpa [enc] using hlen x)).postcompose bitrev128.toAddMonoidHom bitrev128.injective
  rw [← PMF.uniformOfFintype_map_equiv polyvalKeyToGhashKey] at hpost
  convert IsDeltaUniversalHash.precompose_seed _ _ hpost using 1
  funext H x
  simpa [polyvalBits, enc, ghash128] using
    polyval_eq_ghash128 (fixedBytes16EquivBits.symm H) (gcmSivHashBlocks (aad x) (pt x))

/-- **Direct byte-level `POLYVAL` AXU bound**: for any two distinct `(aad₁, pt₁) ≠ (aad₂, pt₂)`
shorter than `2 ^ 61` bytes with at most `ℓ` framed blocks each and any target 16-byte XOR
difference `Δ`, under a uniform 16-byte `POLYVAL` key `H`,
`Pr_H[POLYVAL(H, x₁) ⊕ POLYVAL(H, x₂) = Δ] ≤ ℓ / 2 ^ 128`. -/
-- game-spelling: exempt[ennreal-in-signature] (toOuterMeasure bound matching IsDeltaUniversalHash)
theorem prob_polyval_xor_eq_le {ℓ : ℕ} {aad₁ pt₁ aad₂ pt₂ : List Byte}
    (hne : (aad₁, pt₁) ≠ (aad₂, pt₂))
    (ha₁ : aad₁.length < 2 ^ 61) (hp₁ : pt₁.length < 2 ^ 61)
    (ha₂ : aad₂.length < 2 ^ 61) (hp₂ : pt₂.length < 2 ^ 61)
    (hlen₁ : (gcmSivHashBlocks aad₁ pt₁).length ≤ ℓ)
    (hlen₂ : (gcmSivHashBlocks aad₂ pt₂).length ≤ ℓ)
    (Δ : FixedBytes 16) :
    (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure
        {H | xorFixedBytes (polyval H (gcmSivHashBlocks aad₁ pt₁))
          (polyval H (gcmSivHashBlocks aad₂ pt₂)) = Δ} ≤ (ℓ : ℝ≥0∞) / 2 ^ 128 := by
  let aadOf : Bool → List Byte := fun b => bif b then aad₂ else aad₁
  let ptOf : Bool → List Byte := fun b => bif b then pt₂ else pt₁
  have hbind := isDeltaUniversalHash_polyvalBits_gcmSivHashBlocks (ℓ := ℓ) aadOf ptOf
    (fun b₁ b₂ ha hp => by
      cases b₁ <;> cases b₂ <;> first | rfl | exact (hne (Prod.ext ha hp)).elim |
        exact (hne (Prod.ext ha.symm hp.symm)).elim)
    (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)
    (fun b => by cases b <;> assumption) false true (by decide) (fixedBytes16EquivBits Δ)
  rw [← PMF.uniformOfFintype_map_equiv fixedBytes16EquivBits, PMF.toOuterMeasure_map_apply] at hbind
  convert hbind using 2
  ext H
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, aadOf, ptOf, Bool.cond_false, Bool.cond_true,
    polyvalBits, Equiv.symm_apply_apply, BitString.sub_eq_add,
    ← fixedBytes16EquivBits_xorFixedBytes, fixedBytes16EquivBits.apply_eq_iff_eq]

end Cslib.Crypto.Protocols.AEAD.Committing
