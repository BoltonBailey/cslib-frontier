/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.Blocks
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
public import CslibFrontier.Init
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

private theorem testBit_add_mul_256 {a b j : ℕ} (ha : a < 2 ^ 8) :
    (a + 2 ^ 8 * b).testBit j = if j < 8 then a.testBit j else b.testBit (j - 8) := by
  rw [Nat.testBit, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  split_ifs with hj
  · have hpow : 2 ^ 8 = 2 ^ j * 2 ^ (8 - j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv : (a + 2 ^ 8 * b) / 2 ^ j = a / 2 ^ j + 2 ^ (8 - j) * b := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity))]
    have heven : 2 ∣ 2 ^ (8 - j) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 8 - j by omega)
      rw [hk, pow_add, pow_one]
      exact dvd_mul_right 2 _
    rw [hdiv]
    obtain ⟨m, hm⟩ := heven
    rw [hm, mul_assoc, Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
      Nat.add_mul_mod_self_left]
  · have hpow : 2 ^ j = 2 ^ 8 * 2 ^ (j - 8) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv : (a + 2 ^ 8 * b) / 2 ^ j = b / 2 ^ (j - 8) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private theorem testBit_fixedBytesToNatLE {k : ℕ} (b : FixedBytes k) (i : ℕ) :
    (fixedBytesToNatLE b).testBit i =
      if h : i / 8 < k then (b ⟨i / 8, h⟩).val.testBit (i % 8) else false := by
  have hrec : ∀ (m : ℕ) (f : Fin m → Byte) (j : ℕ),
      (∑ t : Fin m, (f t).val * 2 ^ (8 * t.val)).testBit j =
        if h : j / 8 < m then (f ⟨j / 8, h⟩).val.testBit (j % 8) else false := by
    intro m
    induction m with
    | zero => intro f j; simp
    | succ m ih =>
      intro f j
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, mul_zero, pow_zero, mul_one, Fin.val_succ]
      have hshift :
          ∑ t : Fin m, (f t.succ).val * 2 ^ (8 * (t.val + 1)) =
            (∑ t : Fin m, (f t.succ).val * 2 ^ (8 * t.val)) * 2 ^ 8 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_assoc, ← pow_add, Nat.mul_add, mul_one]
      rw [hshift, mul_comm _ (2 ^ 8), testBit_add_mul_256 (f 0).isLt]
      by_cases hj : j < 8
      · have hj0 : j / 8 = 0 := Nat.div_eq_of_lt hj
        have hjm : j % 8 = j := Nat.mod_eq_of_lt hj
        have h0lt : j / 8 < m + 1 := by omega
        simp only [hj, ↓reduceIte, h0lt, ↓reduceDIte, hjm]
        congr 3
        exact Fin.ext hj0.symm
      · simp only [hj, ↓reduceIte]
        rw [ih (fun t => f t.succ) (j - 8)]
        have hq : (j - 8) / 8 + 1 = j / 8 := by omega
        have hr : (j - 8) % 8 = j % 8 := by omega
        by_cases hlt' : (j - 8) / 8 < m
        · have hlt'' : j / 8 < m + 1 := by omega
          simp only [hlt', hlt'', ↓reduceDIte, hr]
          congr 2
          exact Fin.ext (by simp [hq])
        · have hge'' : ¬ j / 8 < m + 1 := by omega
          simp only [hlt', hge'', ↓reduceDIte]
  exact hrec k b i

/-- `fixedBytesToNatLE` maps byte-wise XOR to `Nat.xor`. -/
theorem fixedBytesToNatLE_xorFixedBytes {k : ℕ} (a b : FixedBytes k) :
    fixedBytesToNatLE (xorFixedBytes a b) = fixedBytesToNatLE a ^^^ fixedBytesToNatLE b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_fixedBytesToNatLE, testBit_fixedBytesToNatLE,
    testBit_fixedBytesToNatLE]
  split_ifs with h
  · simp [xorFixedBytes, xorByte, Nat.testBit_xor]
  · rfl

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
      fixedBytes16EquivBits a + fixedBytes16EquivBits b := by
  apply (BitString.equivFin 128).injective
  apply Fin.ext
  rw [BitString.val_equivFin_add, val_equivFin_fixedBytes16EquivBits,
    val_equivFin_fixedBytes16EquivBits, val_equivFin_fixedBytes16EquivBits,
    fixedBytesToNatLE_xorFixedBytes]

/-- Reverse the low 128 bits of `x` (bit `i` moves to bit `127 - i`). -/
@[expose]
def bitrev128Nat (x : ℕ) : ℕ :=
  ((fun p : ℕ × ℕ => (p.1 >>> 1, (p.2 <<< 1) ||| (p.1 &&& 1)))^[128] (x, 0)).2

private abbrev bitrevStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 >>> 1, (p.2 <<< 1) ||| (p.1 &&& 1))

private theorem bitrevStep_iterate_lt : ∀ (n k x acc : ℕ), acc < 2 ^ k →
    (bitrevStep^[n] (x, acc)).2 < 2 ^ (k + n)
  | 0, k, _, acc, hacc => by simpa using hacc
  | n + 1, k, x, acc, hacc => by
    rw [Function.iterate_succ_apply]
    have hlow : (x &&& 1) < 2 := by
      rw [Nat.and_one_is_mod]
      exact Nat.mod_lt x (by decide)
    have hstep : ((acc <<< 1) ||| (x &&& 1)) < 2 ^ (k + 1) := by
      have h1 : (acc <<< 1) < 2 ^ (k + 1) := by
        rw [Nat.shiftLeft_eq, pow_one, pow_succ]
        omega
      have h2 : (x &&& 1) < 2 ^ (k + 1) := lt_of_lt_of_le hlow (by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this)
      exact Nat.or_lt_two_pow h1 h2
    simpa [bitrevStep, Nat.add_assoc, Nat.add_comm 1 n] using
      bitrevStep_iterate_lt n (k + 1) (x >>> 1) _ hstep

/-- `bitrev128Nat x` is strictly below `2 ^ 128`. -/
theorem bitrev128Nat_lt (x : ℕ) : bitrev128Nat x < 2 ^ 128 := by
  have h := bitrevStep_iterate_lt 128 0 x 0 (by decide)
  rw [Nat.zero_add] at h
  exact h

scoped grind_pattern bitrev128Nat_lt => bitrev128Nat x

private theorem testBit_bitrevStep_iterate : ∀ (n x acc i : ℕ),
    ((bitrevStep^[n] (x, acc)).2).testBit i =
      if i < n then x.testBit (n - 1 - i) else acc.testBit (i - n)
  | 0, _, acc, i => by simp
  | n + 1, x, acc, i => by
    rw [Function.iterate_succ_apply, bitrevStep, testBit_bitrevStep_iterate n]
    by_cases hin : i < n
    · have h1 : i < n + 1 := by omega
      have h2 : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      simp only [hin, h1, h2, ↓reduceIte, Nat.testBit_shiftRight, Nat.add_comm]
    · by_cases heq : i = n
      · subst heq
        simp
      · have hgt : ¬ i < n + 1 := by omega
        have hsub : 1 ≤ i - n := by omega
        have hsub2 : i - n - 1 = i - (n + 1) := by omega
        have h1bit : (1 : ℕ).testBit (i - n) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) hsub))
        simp only [hin, hgt, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
          hsub, hsub2, h1bit, Bool.and_false, Bool.or_false, decide_true, Bool.true_and]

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
    bitrev128Nat (bitrev128Nat x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · rw [testBit_bitrev128Nat _ hi, testBit_bitrev128Nat _ (by omega)]
    congr 1
    omega
  · have h1 : (bitrev128Nat (bitrev128Nat x)).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitrev128Nat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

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
    (BitString.equivFin 128 (bitrev128 b)).val = bitrev128Nat (BitString.equivFin 128 b).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · rw [testBit_bitrev128Nat _ hi]
    have h1 := BitString.testBit_equivFin (bitrev128 b) ⟨i, hi⟩
    have h2 := BitString.testBit_equivFin b ⟨127 - i, by omega⟩
    exact h1.trans h2.symm
  · have h1 : (BitString.equivFin 128 (bitrev128 b)).val.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitString.equivFin 128 _).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : (bitrev128Nat (BitString.equivFin 128 b).val).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitrev128Nat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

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

private theorem bitrevStep_iterate_zero : ∀ n, (bitrevStep^[n] (0, 0)).2 = 0
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    simpa [bitrevStep] using bitrevStep_iterate_zero n

/-- `polyval` on the empty block list is the all-zero 16-byte block. -/
@[simp, scoped grind =]
theorem polyval_nil (H : FixedBytes 16) : polyval H [] = fun _ => 0 := by
  funext i
  have h0 : bitrev128Nat 0 = 0 := bitrevStep_iterate_zero 128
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
  rw [val_equivFin_bf128X] at hval
  have h0 : (BinaryField.equivFin (w := 128) (by decide) (0 : BinaryField 128)).val = 0 := by
    change (BitString.equivFin 128 (bf128 0)).val = 0
    rw [map_zero]
    exact BitString.val_equivFin_false 128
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
  have hval : ∀ x : BinaryField 128,
      (BitString.equivFin 128 (bf128 x)).val =
        (BinaryField.equivFin (w := 128) (by decide) x).val := fun _ => rfl
  simp only [polyvalKeyToGhashKey, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe,
    Equiv.mulRight₀_apply]
  change (BitString.equivFin 128
      (bf128 (bf128.symm (bitrev128 (fixedBytes16EquivBits H)) * bf128X))).val = _
  rw [hval, GF2Pow128.val_equivFin_mul_128, val_equivFin_bf128X, ← hval,
    AddEquiv.apply_symm_apply, val_equivFin_bitrev128, val_equivFin_fixedBytes16EquivBits]

private theorem foldl_polyvalStep_eq_ghash128 (H : FixedBytes 16)
    (blocks : List (FixedBytes 16)) :
    blocks.foldl
        (polyvalStep
          (GF2Pow128.reduceGf128Code (clmulFuel 2 (bitrev128Nat (fixedBytesToNatLE H)) 2)))
        0 =
      (BitString.equivFin 128
        (ghash128 (polyvalKeyToGhashKey (fixedBytes16EquivBits H))
          (blocks.map (fun b => bitrev128 (fixedBytes16EquivBits b))))).val := by
  have hcl2 : clmulFuel 2 (bitrev128Nat (fixedBytesToNatLE H)) 2 =
      clmul (bitrev128Nat (fixedBytesToNatLE H)) 2 :=
    clmulFuel_eq_clmul 2 _ 2 (by decide)
  rw [hcl2]
  induction blocks using List.reverseRecOn with
  | nil =>
    rw [List.foldl_nil, List.map_nil, ghash128_nil]
    exact (BitString.val_equivFin_false 128).symm
  | append_singleton xs a ih =>
    have hlt :
        GF2Pow128.reduceGf128Code (clmul (bitrev128Nat (fixedBytesToNatLE H)) 2) < 2 ^ 128 := by
      rw [← val_equivFin_polyvalKeyToGhashKey]
      exact (BitString.equivFin 128 _).isLt
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.map_append,
      List.map_singleton, val_equivFin_ghash128_concat, polyvalStep,
      clmulFuel_eq_clmul 128 _ _ hlt,
      val_equivFin_polyvalKeyToGhashKey, val_equivFin_bitrev128,
      val_equivFin_fixedBytes16EquivBits]

/-- **RFC 8452 Appendix A Theorem**: `polyval H blocks` equals `ghash128` evaluated on bit-reversed
blocks with key `polyvalKeyToGhashKey (fixedBytes16EquivBits H)`, bit-reversed back into
`FixedBytes 16`. -/
theorem polyval_eq_ghash128 (H : FixedBytes 16) (blocks : List (FixedBytes 16)) :
    fixedBytes16EquivBits (polyval H blocks) =
      bitrev128 (ghash128 (polyvalKeyToGhashKey (fixedBytes16EquivBits H))
        (blocks.map (fun b => bitrev128 (fixedBytes16EquivBits b)))) := by
  apply (BitString.equivFin 128).injective
  apply Fin.ext
  rw [val_equivFin_fixedBytes16EquivBits, val_equivFin_bitrev128, polyval,
    fixedBytesToNatLE_natToFixedBytesLE (bitrev128Nat_lt _), foldl_polyvalStep_eq_ghash128]

/-- **Missing-check counterexample (length block omitted)**: without RFC 8452 Section 4's trailing
length block, `polyval` is not collision-resistant even on empty vs all-zero inputs—`[]` and
`[0]` collide under *every* key `H`. -/
theorem polyval_nil_eq_zero_singleton (H : FixedBytes 16) :
    polyval H [] = polyval H [fun _ => 0] := by
  apply fixedBytes16EquivBits.injective
  rw [polyval_eq_ghash128, polyval_eq_ghash128]
  have hzero : fixedBytes16EquivBits (fun _ => (0 : Byte)) = 0 := by
    apply (BitString.equivFin 128).injective
    apply Fin.ext
    rw [val_equivFin_fixedBytes16EquivBits]
    change fixedBytesToNatLE (fun _ => (0 : Byte)) = (BitString.equivFin 128 (fun _ => false)).val
    rw [BitString.val_equivFin_false]
    simp [fixedBytesToNatLE]
  simp only [List.map_nil, List.map_cons, hzero, map_zero]
  congr 1
  simp only [ghash128, ghashBits_def, List.map_nil, List.map_cons, map_zero, ghash_cons_zero]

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
  have hi : t / 16 < (xs.length + 15) / 16 := by omega
  have hblk := congrFun (List.getElem_of_eq h (by rw [List.length_ofFn]; exact hi))
    ⟨t % 16, Nat.mod_lt _ (by decide)⟩
  rw [List.getElem_ofFn, List.getElem_ofFn] at hblk
  have hidx : t / 16 * 16 + t % 16 = t := by omega
  simpa [hidx, List.getD_eq_getElem?_getD,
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
  have hl : natToFixedBytesLE 8 (a₁ * 8) = natToFixedBytesLE 8 (a₂ * 8) := by
    funext j
    have hj := j.isLt
    have h0 := congrFun h ⟨j.val, by omega⟩
    simpa [gcmSivLengthBlock, hj] using h0
  have hr : natToFixedBytesLE 8 (b₁ * 8) = natToFixedBytesLE 8 (b₂ * 8) := by
    funext j
    have hj := j.isLt
    have h1 := congrFun h ⟨8 + j.val, by omega⟩
    have hnot : ¬ 8 + j.val < 8 := by omega
    simpa [gcmSivLengthBlock, hnot] using h1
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
  have hlens (x x' : X)
      (h : (enc x).getLastD 0 = (enc x').getLastD 0) :
      (aad x).length = (aad x').length ∧ (pt x).length = (pt x').length := by
    have hlast :
        bitrev128 (fixedBytes16EquivBits (gcmSivLengthBlock (aad x).length (pt x).length)) =
        bitrev128 (fixedBytes16EquivBits (gcmSivLengthBlock (aad x').length (pt x').length)) := by
      simpa [enc, gcmSivHashBlocks] using h
    exact gcmSivLengthBlock_inj (ha x) (hp x) (ha x') (hp x') (hblockInj hlast)
  have hghash := isDeltaUniversalHash_ghashBits (ℓ := ℓ) bf128 enc
    (fun x x' h => by
      have hblks := List.map_injective_iff.mpr hblockInj h
      obtain ⟨haEq, hpEq⟩ := gcmSivHashBlocks_inj (ha x) (hp x) (ha x') (hp x') hblks
      exact hinj x x' haEq hpEq)
    (fun x x' h => by
      obtain ⟨hal, hpl⟩ := hlens x x' h
      simp [enc, length_gcmSivHashBlocks, hal, hpl])
    (fun x => by simpa [enc] using hlen x)
  have hpost := hghash.postcompose bitrev128.toAddMonoidHom bitrev128.injective
  rw [← PMF.uniformOfFintype_map_equiv polyvalKeyToGhashKey] at hpost
  have hpre := IsDeltaUniversalHash.precompose_seed _ _ hpost
  have heq :
      (fun H x => bitrev128.toAddMonoidHom (ghashBits bf128 (polyvalKeyToGhashKey H) (enc x))) =
      fun H x => polyvalBits H (gcmSivHashBlocks (aad x) (pt x)) := by
    funext H x
    have h := polyval_eq_ghash128 (fixedBytes16EquivBits.symm H) (gcmSivHashBlocks (aad x) (pt x))
    simpa [polyvalBits, enc, ghash128] using h.symm
  rwa [heq] at hpre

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
  let aadOf : Bool → List Byte := fun b => if b then aad₂ else aad₁
  let ptOf : Bool → List Byte := fun b => if b then pt₂ else pt₁
  have hduf := isDeltaUniversalHash_polyvalBits_gcmSivHashBlocks (ℓ := ℓ) aadOf ptOf
    (fun b₁ b₂ ha hp => by
      cases b₁ <;> cases b₂
      · rfl
      · simp only [aadOf, ptOf, Bool.false_eq_true, ↓reduceIte] at ha hp
        exact (hne (Prod.ext ha hp)).elim
      · simp only [aadOf, ptOf, Bool.false_eq_true, ↓reduceIte] at ha hp
        exact (hne (Prod.ext ha.symm hp.symm)).elim
      · rfl)
    (fun b => by cases b <;> simpa [aadOf])
    (fun b => by cases b <;> simpa [ptOf])
    (fun b => by
      cases b
      · simpa only [aadOf, ptOf, Bool.false_eq_true, ↓reduceIte] using hlen₁
      · simpa only [aadOf, ptOf, ↓reduceIte] using hlen₂)
  have hbind := hduf false true (by decide) (fixedBytes16EquivBits Δ)
  rw [← PMF.uniformOfFintype_map_equiv fixedBytes16EquivBits] at hbind
  rw [PMF.toOuterMeasure_map_apply] at hbind
  convert hbind using 2
  ext H
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, aadOf, ptOf, Bool.false_eq_true, ↓reduceIte,
    polyvalBits, Equiv.symm_apply_apply]
  have hsub : ∀ x y : BitString 128, x - y = x + y := fun x y => by
    funext i
    cases x i <;> cases y i <;> rfl
  rw [hsub, ← fixedBytes16EquivBits_xorFixedBytes]
  exact fixedBytes16EquivBits.apply_eq_iff_eq.symm

end Cslib.Crypto.Protocols.AEAD.Committing
