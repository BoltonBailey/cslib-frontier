/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.NMAC
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
import CslibFrontier.Tactic.RealizePPT

/-!
# RFC 2104 Single-Key HMAC over Iterated Compression Functions

This module formalizes single-key HMAC (RFC 2104, Section 2, p. 3, and Section 3, p. 4; Bellare
2006 / 2015, *New Proofs for NMAC and HMAC: Security without Collision Resistance*, locator not
verified) in two complementary, explicitly bridged layers:

1. **Word-level iterated-compression HMAC (`Cslib.Crypto.PRF.hmacWord`)** over an arbitrary
   compression function `F : List Bool → List Bool → List Bool`, public chaining-state IV schedule
   `iv : ℕ → List Bool`, and `width n`-bit pad schedules `ipad opad : ℕ → List Bool` (including the
   canonical RFC 2104 repeating-byte bit schedules `rfc2104IpadBits` for `0x36` and
   `rfc2104OpadBits` for `0x5c`). Given a single key `key`, HMAC pads `key` with zero bits to one
   block `K0`, forms the inner and outer key blocks `K0 ⊕ ipad` and `K0 ⊕ opad`, and computes
   `H((K0 ⊕ opad) ∥ pad(H((K0 ⊕ ipad) ∥ msg)))` where `H = cascadeFamily width F (iv n)`.
   Theorem `Cslib.Crypto.PRF.hmacWord_eq_nmac` proves that this single-key iterated-hash definition
   equals two-key NMAC (`F kOut (PRF.nmacDigest width F n kIn msg)`) evaluated at the derived
   chaining keys `kIn = F (iv n) (K0 ⊕ ipad)` and `kOut = F (iv n) (K0 ⊕ opad)`.

2. **Concrete SHA-256 and SHA-512 bridge** connecting merged `Cslib.Crypto.HMAC.hmacSHA256Bytes`
   and `Cslib.Crypto.HMAC.hmacSHA512Bytes` directly to two-key Merkle–Damgård NMAC starting from
   the first-block compressed chaining states `hmacSHA256InnerKey` / `hmacSHA256OuterKey` (and
   `hmacSHA512InnerKey` / `hmacSHA512OuterKey`), proved unconditionally for all byte-list keys and
   messages in `hmacSHA256Bytes_eq_iteratedNMAC`, `hmacSHA256Bytes_eq_outerCompress`,
   `hmacSHA512Bytes_eq_iteratedNMAC`, and `hmacSHA512Bytes_eq_outerCompress`.

## Main definitions

* `Cslib.Crypto.PRF.rfc2104IpadBits`, `Cslib.Crypto.PRF.rfc2104OpadBits`: canonical RFC 2104 `0x36`
  and `0x5c` repeating-byte bit schedules of arbitrary width `w`.
* `Cslib.Crypto.PRF.hmacPadKey`, `hmacInnerBlock`, `hmacOuterBlock`, `hmacInnerKey`,
  `hmacOuterKey`, `hmacWord`: single-key HMAC over `cascadeFamily`.
* `Cslib.Crypto.HMAC.sha256CompressBlock`, `sha256TailPad`, `sha256HashFromState`,
  `hmacSHA256InnerKey`, `hmacSHA256OuterKey` (and SHA-512 counterparts).

## Main results

* `Cslib.Crypto.PRF.rfc2104IpadBits_ne_opadBits`: the RFC 2104 pads are distinct for all widths
  `2 ≤ w`.
* `Cslib.Crypto.PRF.hmacWord_eq_nmac`: exact equality between single-key iterated-compression
  `hmacWord` and two-key `PRF.nmacDigest` + `F` from `NMAC.lean`.
* `Cslib.Crypto.PRF.computableInPolyTime_hmacWord`: polynomial-time evaluation of `hmacWord`.
* `Cslib.Crypto.HMAC.hmacSHA256Bytes_eq_iteratedNMAC`, `hmacSHA256Bytes_eq_outerCompress`,
  `hmacSHA512Bytes_eq_iteratedNMAC`, `hmacSHA512Bytes_eq_outerCompress`: exact bridges from merged
  FIPS 198-1 SHA-256 / SHA-512 HMAC to two-key iterated Merkle–Damgård NMAC.

## References

* H. Krawczyk, M. Bellare, R. Canetti, *HMAC: Keyed-Hashing for Message Authentication*, RFC 2104,
  February 1997, Section 2 (`Definition of HMAC`, p. 3) and Section 3 (`Keys`, p. 4).
* M. Bellare, *New Proofs for NMAC and HMAC: Security without Collision Resistance*, CRYPTO 2006 /
  Journal of Cryptology 28(4), 2015 (locator not verified).
* [National Institute of Standards and Technology, *The Keyed-Hash Message Authentication Code
  (HMAC)*, FIPS PUB 198-1, July 2008][NISTFIPS1981].
-/

public section

namespace Cslib.Crypto.PRF

open Turing.MultiTapeTM

/-! ### 1. RFC 2104 Bit-Level Pad Constants (`0x36` and `0x5c`) -/

/-- The RFC 2104 inner pad `ipad` truncated/repeated to `w` bits (for `w = 8 * B`, exactly `B`
copies of the byte `0x36 = 00110110₂` in big-endian bit order). -/
@[expose] def rfc2104IpadBits (w : ℕ) : List Bool :=
  (List.range w).map fun i =>
    ([false, false, true, true, false, true, true, false] : List Bool).getD (i % 8) false

/-- The RFC 2104 outer pad `opad` truncated/repeated to `w` bits (for `w = 8 * B`, exactly `B`
copies of the byte `0x5c = 01011100₂` in big-endian bit order). -/
@[expose] def rfc2104OpadBits (w : ℕ) : List Bool :=
  (List.range w).map fun i =>
    ([false, true, false, true, true, true, false, false] : List Bool).getD (i % 8) false

/-- `rfc2104IpadBits w` has exact bit length `w`. -/
@[simp, scoped grind =] theorem length_rfc2104IpadBits (w : ℕ) :
    (rfc2104IpadBits w).length = w := by
  simp [rfc2104IpadBits]

/-- `rfc2104OpadBits w` has exact bit length `w`. -/
@[simp, scoped grind =] theorem length_rfc2104OpadBits (w : ℕ) :
    (rfc2104OpadBits w).length = w := by
  simp [rfc2104OpadBits]

/-- The RFC 2104 inner and outer pads are distinct for every block width `2 ≤ w` (they already
differ at bit position 1: `0x36` has bit 1 equal to `0`, whereas `0x5c` has bit 1 equal to `1`). -/
theorem rfc2104IpadBits_ne_opadBits {w : ℕ} (hw : 2 ≤ w) :
    rfc2104IpadBits w ≠ rfc2104OpadBits w := by
  intro h
  have h1 := congrArg (fun xs => xs.getD 1 false) h
  have hlt : 1 < w := by omega
  simp [rfc2104IpadBits, rfc2104OpadBits, hlt] at h1

private theorem computableInPolyTime_padPattern (pat : List Bool) :
    ComputableInPolyTime (fun w : ℕ => (List.range w).map fun i => pat.getD (i % 8) false)
      encUnary encBits := by
  have hget : ComputableInPolyTime (fun p : ℕ × ℕ => pat.getD (p.2 % 8) false)
      (encProd encUnary encUnary) encBool := by
    have hmod : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % 8)
        (encProd encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_mod' (ComputableInPolyTime.snd' .id') (.const 8)
    have hpat : ComputableInPolyTime (fun _ : ℕ × ℕ => pat) (encProd encUnary encUnary) encBits :=
      .const pat
    exact (ComputableInPolyTime.bitsGetD false).comp (hpat.prod hmod)
  exact ComputableInPolyTime.mapToBitsWithInput ComputableInPolyTime.range hget

/-- `rfc2104IpadBits` is computable in polynomial time from the unary block width. -/
theorem computableInPolyTime_rfc2104IpadBits :
    ComputableInPolyTime rfc2104IpadBits encUnary encBits :=
  computableInPolyTime_padPattern [false, false, true, true, false, true, true, false]

/-- `rfc2104OpadBits` is computable in polynomial time from the unary block width. -/
theorem computableInPolyTime_rfc2104OpadBits :
    ComputableInPolyTime rfc2104OpadBits encUnary encBits :=
  computableInPolyTime_padPattern [false, true, false, true, true, true, false, false]

/-! ### 2. Word-Level Single-Key HMAC over `cascadeFamily` and Exact NMAC Identity -/

/-- Zero-pad a key word to one compression block of width `width n` (RFC 2104 `K0` for keys
fitting in one block). -/
@[expose] def hmacPadKey (width : ℕ → ℕ) (n : ℕ) (key : List Bool) : List Bool :=
  key ++ List.replicate (width n - key.length) false

/-- The inner padded key block `K0 ⊕ ipad`. -/
@[expose] def hmacInnerBlock (width : ℕ → ℕ) (ipad : ℕ → List Bool) (n : ℕ)
    (key : List Bool) : List Bool :=
  (hmacPadKey width n key).zipWith xor (ipad n)

/-- The outer padded key block `K0 ⊕ opad`. -/
@[expose] def hmacOuterBlock (width : ℕ → ℕ) (opad : ℕ → List Bool) (n : ℕ)
    (key : List Bool) : List Bool :=
  (hmacPadKey width n key).zipWith xor (opad n)

/-- The inner NMAC chaining key derived by one compression step: `kIn = F(IV, K0 ⊕ ipad)`. -/
@[expose] def hmacInnerKey (width : ℕ → ℕ) (iv ipad : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool) : List Bool :=
  F (iv n) (hmacInnerBlock width ipad n key)

/-- The outer NMAC chaining key derived by one compression step: `kOut = F(IV, K0 ⊕ opad)`. -/
@[expose] def hmacOuterKey (width : ℕ → ℕ) (iv opad : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool) : List Bool :=
  F (iv n) (hmacOuterBlock width opad n key)

/-- Single-key RFC 2104 HMAC on word messages over the iterated compression function
`H(x) = cascadeFamily width F (iv n) x`:
`HMAC(K, msg) = H((K0 ⊕ opad) ∥ pad(H((K0 ⊕ ipad) ∥ msg)))`, where `pad` appends zero bits to
embed the inner digest into one block of width `width n`. -/
@[expose] def hmacWord (width : ℕ → ℕ) (iv ipad opad : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key msg : List Bool) : List Bool :=
  let innerDigest := cascadeFamily width F (iv n) (hmacInnerBlock width ipad n key ++ msg)
  let paddedInner := innerDigest ++ List.replicate (width n - innerDigest.length) false
  cascadeFamily width F (iv n) (hmacOuterBlock width opad n key ++ paddedInner)

/-- Zero-padding a key of length at most `width n` yields a block of exact width `width n`. -/
@[simp, scoped grind =] theorem length_hmacPadKey {width : ℕ → ℕ} {n : ℕ} {key : List Bool}
    (hk : key.length ≤ width n) :
    (hmacPadKey width n key).length = width n := by
  simp [hmacPadKey, Nat.add_sub_of_le hk]

/-- The inner padded key block `K0 ⊕ ipad` has length `width n`. -/
@[simp, scoped grind =] theorem length_hmacInnerBlock {width : ℕ → ℕ} {ipad : ℕ → List Bool}
    {n : ℕ} {key : List Bool} (hk : key.length ≤ width n) (hipad : (ipad n).length = width n) :
    (hmacInnerBlock width ipad n key).length = width n := by
  simp [hmacInnerBlock, length_hmacPadKey hk, hipad]

/-- The outer padded key block `K0 ⊕ opad` has length `width n`. -/
@[simp, scoped grind =] theorem length_hmacOuterBlock {width : ℕ → ℕ} {opad : ℕ → List Bool}
    {n : ℕ} {key : List Bool} (hk : key.length ≤ width n) (hopad : (opad n).length = width n) :
    (hmacOuterBlock width opad n key).length = width n := by
  simp [hmacOuterBlock, length_hmacPadKey hk, hopad]

/-- The derived inner key `F(IV, K0 ⊕ ipad)` has length `n`. -/
@[simp, scoped grind =] theorem length_hmacInnerKey {width : ℕ → ℕ} {iv ipad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    {n : ℕ} {key : List Bool} (hiv : (iv n).length = n) (hk : key.length ≤ width n)
    (hipad : (ipad n).length = width n) :
    (hmacInnerKey width iv ipad F n key).length = n := by
  rw [hmacInnerKey, hLen (iv n) _ (by rw [hiv, length_hmacInnerBlock hk hipad]), hiv]

/-- The derived outer key `F(IV, K0 ⊕ opad)` has length `n`. -/
@[simp, scoped grind =] theorem length_hmacOuterKey {width : ℕ → ℕ} {iv opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    {n : ℕ} {key : List Bool} (hiv : (iv n).length = n) (hk : key.length ≤ width n)
    (hopad : (opad n).length = width n) :
    (hmacOuterKey width iv opad F n key).length = n := by
  rw [hmacOuterKey, hLen (iv n) _ (by rw [hiv, length_hmacOuterBlock hk hopad]), hiv]

/-- **Exact Single-Key HMAC = Two-Key NMAC Identity**: evaluating the iterated-hash definition
`hmacWord` on any key fitting in one block equals two-key NMAC
`F (hmacOuterKey ...) (PRF.nmacDigest width F n (hmacInnerKey ...) msg)` from `NMAC.lean`. -/
theorem hmacWord_eq_nmac {width : ℕ → ℕ} {iv ipad opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    {n : ℕ} {key : List Bool} (hPos : 0 < width n) (hFits : n ≤ width n)
    (hiv : (iv n).length = n) (hk : key.length ≤ width n)
    (hipad : (ipad n).length = width n) (hopad : (opad n).length = width n)
    (msg : List Bool) :
    hmacWord width iv ipad opad F n key msg =
      F (hmacOuterKey width iv opad F n key)
        (PRF.nmacDigest width F n (hmacInnerKey width iv ipad F n key) msg) := by
  have hInBlk : (hmacInnerBlock width ipad n key).length = width (iv n).length := by
    rw [hiv, length_hmacInnerBlock hk hipad]
  have hOutBlk : (hmacOuterBlock width opad n key).length = width (iv n).length := by
    rw [hiv, length_hmacOuterBlock hk hopad]
  have hPosIV : 0 < width (iv n).length := by rw [hiv]; exact hPos
  have hIn :
      cascadeFamily width F (iv n) (hmacInnerBlock width ipad n key ++ msg) =
        cascadeFamily width F (hmacInnerKey width iv ipad F n key) msg := by
    rw [cascadeFamily_append hLen (iv n) (hInBlk ▸ dvd_refl _),
      cascadeFamily_oneBlock hPosIV hInBlk]
    rfl
  have hInKeyLen : (hmacInnerKey width iv ipad F n key).length = n :=
    length_hmacInnerKey hLen hiv hk hipad
  have hOutKeyLen : (hmacOuterKey width iv opad F n key).length = n :=
    length_hmacOuterKey hLen hiv hk hopad
  have hDigLen : (cascadeFamily width F (hmacInnerKey width iv ipad F n key) msg).length = n := by
    rw [length_cascadeFamily hLen, hInKeyLen]
  have hPadEq :
      cascadeFamily width F (hmacInnerKey width iv ipad F n key) msg ++
          List.replicate (width n -
            (cascadeFamily width F (hmacInnerKey width iv ipad F n key) msg).length) false =
        PRF.nmacDigest width F n (hmacInnerKey width iv ipad F n key) msg := by
    rw [PRF.nmacDigest, hDigLen, hInKeyLen]
  have hPadLen :
      (PRF.nmacDigest width F n (hmacInnerKey width iv ipad F n key) msg).length =
        width (hmacOuterKey width iv opad F n key).length := by
    rw [hOutKeyLen, PRF.length_nmacDigest hLen (hInKeyLen.trans_le hFits)]
  rw [hmacWord]
  dsimp only
  rw [hIn, hPadEq, cascadeFamily_append hLen (iv n) (hOutBlk ▸ dvd_refl _),
    cascadeFamily_oneBlock hPosIV hOutBlk]
  exact cascadeFamily_oneBlock (hOutKeyLen.symm ▸ hPos) hPadLen

/-- Output length of `hmacWord` equals the chaining-state length `n`. -/
theorem length_hmacWord {width : ℕ → ℕ} {iv ipad opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    {n : ℕ} {key : List Bool} (hiv : (iv n).length = n) (msg : List Bool) :
    (hmacWord width iv ipad opad F n key msg).length = n := by
  rw [hmacWord, length_cascadeFamily hLen, hiv]

/-- Polynomial-time evaluation of `hmacInnerBlock`. -/
theorem computableInPolyTime_hmacInnerBlock {width : ℕ → ℕ} {ipad : ℕ → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hIpad : ComputableInPolyTime ipad encUnary encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool => hmacInnerBlock width ipad p.1 p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [hmacInnerBlock, hmacPadKey]

/-- Polynomial-time evaluation of `hmacOuterBlock`. -/
theorem computableInPolyTime_hmacOuterBlock {width : ℕ → ℕ} {opad : ℕ → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hOpad : ComputableInPolyTime opad encUnary encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool => hmacOuterBlock width opad p.1 p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [hmacOuterBlock, hmacPadKey]

/-- Polynomial-time evaluation of `hmacWord` from polynomial-time width, IV, pads, and compression
function `F`. -/
theorem computableInPolyTime_hmacWord {width : ℕ → ℕ} {iv ipad opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hIV : ComputableInPolyTime iv encUnary encBits)
    (hIpad : ComputableInPolyTime ipad encUnary encBits)
    (hOpad : ComputableInPolyTime opad encUnary encBits)
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      hmacWord width iv ipad opad F p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  have _ := computableInPolyTime_cascadeFamily hWidth hLen hF
  realize_ppt [hmacWord, hmacInnerBlock, hmacOuterBlock, hmacPadKey]

end Cslib.Crypto.PRF

namespace Cslib.Crypto.HMAC

open Cslib.Crypto

/-! ### 3. Direct Bridge from Merged `hmacSHA256Bytes` / `hmacSHA512Bytes` to Iterated NMAC -/

private theorem length_keyBlockList (hash : List Byte → List Byte) (blockBytes : ℕ)
    (hhash : ∀ xs, (hash xs).length ≤ blockBytes) (key : List Byte) :
    (Internal.keyBlockList hash blockBytes key).length = blockBytes := by
  unfold Internal.keyBlockList
  split_ifs with h
  · simp [Nat.add_sub_of_le (hhash key)]
  · simp [Nat.add_sub_of_le (Nat.le_of_not_lt h)]

private theorem length_xorBothPads_fst (bs : List Byte) :
    (Internal.xorBothPads bs).1.length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [Internal.xorBothPads, ih]

private theorem length_xorBothPads_snd (bs : List Byte) :
    (Internal.xorBothPads bs).2.length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [Internal.xorBothPads, ih]

private theorem takeWords32Rev_append :
    ∀ (k : ℕ) (blk tail : List Byte) (acc : List ℕ), blk.length = 4 * k →
      SHA2.Internal.takeWords32Rev k (blk ++ tail) acc =
        ((SHA2.Internal.takeWords32Rev k blk acc).1, tail)
  | 0, blk, tail, acc, hlen => by
    cases blk with
    | nil => rfl
    | cons _ _ => simp at hlen
  | k + 1, blk, tail, acc, hlen => by
    match blk with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      simp only [List.cons_append, SHA2.Internal.takeWords32Rev]
      exact takeWords32Rev_append k rest tail _ (by
        simp only [List.length_cons] at hlen
        omega)
    | [] | [_] | [_, _] | [_, _, _] =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega

private theorem takeWords64Rev_append :
    ∀ (k : ℕ) (blk tail : List Byte) (acc : List ℕ), blk.length = 8 * k →
      SHA2.Internal.takeWords64Rev k (blk ++ tail) acc =
        ((SHA2.Internal.takeWords64Rev k blk acc).1, tail)
  | 0, blk, tail, acc, hlen => by
    cases blk with
    | nil => rfl
    | cons _ _ => simp at hlen
  | k + 1, blk, tail, acc, hlen => by
    match blk with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      simp only [List.cons_append, SHA2.Internal.takeWords64Rev]
      exact takeWords64Rev_append k rest tail _ (by
        simp only [List.length_cons] at hlen
        omega)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] |
      [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega

/-- Compress one 64-byte block into a raw SHA-256 chaining state (matching `SHA2.sha256Bytes`). -/
@[expose] def sha256CompressBlock (st : List ℕ) (blk : List Byte) : List ℕ :=
  SHA2.Internal.sha256CompressNat st (SHA2.Internal.takeWords32Rev 16 blk []).1

/-- Compress one 128-byte block into a raw SHA-512 chaining state (matching `SHA2.sha512Bytes`). -/
@[expose] def sha512CompressBlock (st : List ℕ) (blk : List Byte) : List ℕ :=
  SHA2.Internal.sha512CompressNat st (SHA2.Internal.takeWords64Rev 16 blk []).1

/-- Suffix SHA-256 padding of `msg` assuming `prefixBytes` prefix bytes were already absorbed into
the chaining state (for HMAC, `prefixBytes = 64`). -/
@[expose] def sha256TailPad (prefixBytes : ℕ) (msg : List Byte) : List Byte :=
  let totalLen := prefixBytes + msg.length
  let zeroBytes := (56 + 64 - (totalLen + 1) % 64) % 64
  msg ++ [0x80] ++ List.replicate zeroBytes 0 ++ SHA2.Internal.natBytesBE 8 (8 * totalLen)

/-- Suffix SHA-512 padding of `msg` assuming `prefixBytes` prefix bytes were already absorbed into
the chaining state (for HMAC, `prefixBytes = 128`). -/
@[expose] def sha512TailPad (prefixBytes : ℕ) (msg : List Byte) : List Byte :=
  let totalLen := prefixBytes + msg.length
  let zeroBytes := (112 + 128 - (totalLen + 1) % 128) % 128
  msg ++ [0x80] ++ List.replicate zeroBytes 0 ++ SHA2.Internal.natBytesBE 16 (8 * totalLen)

/-- Evaluate iterated SHA-256 starting from an arbitrary chaining state `st`, recording
`prefixBytes` already-absorbed bytes in the FIPS 180-4 length trailer. -/
@[expose] def sha256HashFromState (st : List ℕ) (prefixBytes : ℕ) (msg : List Byte) : List Byte :=
  let padded := sha256TailPad prefixBytes msg
  (SHA2.Internal.sha256BlocksLoop (padded.length / 64) st padded).flatMap
    SHA2.Internal.word32ToBytes

/-- Evaluate iterated SHA-512 starting from an arbitrary chaining state `st`, recording
`prefixBytes` already-absorbed bytes in the FIPS 180-4 length trailer. -/
@[expose] def sha512HashFromState (st : List ℕ) (prefixBytes : ℕ) (msg : List Byte) : List Byte :=
  let padded := sha512TailPad prefixBytes msg
  (SHA2.Internal.sha512BlocksLoop (padded.length / 128) st padded).flatMap
    SHA2.Internal.word64ToBytes

/-- First-block compressed inner NMAC key of `hmacSHA256Bytes`:
`kIn = f_SHA256(IV_SHA256, K0 ⊕ 0x36)`. -/
@[expose] def hmacSHA256InnerKey (key : List Byte) : List ℕ :=
  sha256CompressBlock SHA2.Internal.sha256InitNat
    (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).1

/-- First-block compressed outer NMAC key of `hmacSHA256Bytes`:
`kOut = f_SHA256(IV_SHA256, K0 ⊕ 0x5c)`. -/
@[expose] def hmacSHA256OuterKey (key : List Byte) : List ℕ :=
  sha256CompressBlock SHA2.Internal.sha256InitNat
    (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).2

/-- First-block compressed inner NMAC key of `hmacSHA512Bytes`:
`kIn = f_SHA512(IV_SHA512, K0 ⊕ 0x36)`. -/
@[expose] def hmacSHA512InnerKey (key : List Byte) : List ℕ :=
  sha512CompressBlock SHA2.Internal.sha512InitNat
    (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).1

/-- First-block compressed outer NMAC key of `hmacSHA512Bytes`:
`kOut = f_SHA512(IV_SHA512, K0 ⊕ 0x5c)`. -/
@[expose] def hmacSHA512OuterKey (key : List Byte) : List ℕ :=
  sha512CompressBlock SHA2.Internal.sha512InitNat
    (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).2

/-- Peeling one 64-byte leading block off `SHA2.sha256Bytes` produces `sha256HashFromState`
initialized at `sha256CompressBlock SHA2.Internal.sha256InitNat blk`. -/
theorem sha256Bytes_block_append {blk : List Byte} (hblk : blk.length = 64) (msg : List Byte) :
    SHA2.sha256Bytes (blk ++ msg) =
      sha256HashFromState (sha256CompressBlock SHA2.Internal.sha256InitNat blk) 64 msg := by
  have hpad : SHA2.sha256Pad (blk ++ msg) = blk ++ sha256TailPad 64 msg := by
    simp only [SHA2.sha256Pad, sha256TailPad, List.length_append, hblk, List.append_assoc]
  have hdiv :
      (blk ++ sha256TailPad 64 msg).length / 64 = (sha256TailPad 64 msg).length / 64 + 1 := by
    rw [List.length_append, hblk, Nat.add_comm, Nat.add_div_right _ (by decide)]
  unfold SHA2.sha256Bytes sha256HashFromState
  dsimp only
  rw [hpad, hdiv]
  simp only [SHA2.Internal.sha256BlocksLoop,
    takeWords32Rev_append 16 blk (sha256TailPad 64 msg) [] (by omega), sha256CompressBlock]

/-- Peeling one 128-byte leading block off `SHA2.sha512Bytes` produces `sha512HashFromState`
initialized at `sha512CompressBlock SHA2.Internal.sha512InitNat blk`. -/
theorem sha512Bytes_block_append {blk : List Byte} (hblk : blk.length = 128) (msg : List Byte) :
    SHA2.sha512Bytes (blk ++ msg) =
      sha512HashFromState (sha512CompressBlock SHA2.Internal.sha512InitNat blk) 128 msg := by
  have hpad : SHA2.sha512Pad (blk ++ msg) = blk ++ sha512TailPad 128 msg := by
    simp only [SHA2.sha512Pad, sha512TailPad, List.length_append, hblk, List.append_assoc]
  have hdiv :
      (blk ++ sha512TailPad 128 msg).length / 128 = (sha512TailPad 128 msg).length / 128 + 1 := by
    rw [List.length_append, hblk, Nat.add_comm, Nat.add_div_right _ (by decide)]
  unfold SHA2.sha512Bytes sha512HashFromState
  dsimp only
  rw [hpad, hdiv]
  simp only [SHA2.Internal.sha512BlocksLoop,
    takeWords64Rev_append 16 blk (sha512TailPad 128 msg) [] (by omega), sha512CompressBlock]

/-- **Exact FIPS 198-1 HMAC-SHA256 = Two-Key Iterated NMAC Bridge**: for every key and message,
merged `Cslib.Crypto.HMAC.hmacSHA256Bytes` equals iterated SHA-256 under `hmacSHA256OuterKey`
applied to iterated SHA-256 under `hmacSHA256InnerKey`. -/
theorem hmacSHA256Bytes_eq_iteratedNMAC (key text : List Byte) :
    hmacSHA256Bytes key text =
      sha256HashFromState (hmacSHA256OuterKey key) 64
        (sha256HashFromState (hmacSHA256InnerKey key) 64 text) := by
  have hkb : (Internal.keyBlockList SHA2.sha256Bytes 64 key).length = 64 :=
    length_keyBlockList SHA2.sha256Bytes 64 (fun xs => by simp) key
  have hin : (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).1.length = 64 :=
    (length_xorBothPads_fst _).trans hkb
  have hout :
      (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).2.length = 64 :=
    (length_xorBothPads_snd _).trans hkb
  unfold hmacSHA256Bytes Internal.hmacOuterInput hmacSHA256OuterKey hmacSHA256InnerKey
  rw [sha256Bytes_block_append hout, sha256Bytes_block_append hin]

/-- **Single-Block Outer Compression Form of HMAC-SHA256**: because the inner SHA-256 digest is
always 32 bytes, its padded outer tail is a single 64-byte block, so `hmacSHA256Bytes` applies
exactly one outer SHA-256 compression step under `hmacSHA256OuterKey` to the padded inner digest. -/
theorem hmacSHA256Bytes_eq_outerCompress (key text : List Byte) :
    hmacSHA256Bytes key text =
      (sha256CompressBlock (hmacSHA256OuterKey key)
        (sha256TailPad 64 (sha256HashFromState (hmacSHA256InnerKey key) 64 text))).flatMap
        SHA2.Internal.word32ToBytes := by
  have hkb : (Internal.keyBlockList SHA2.sha256Bytes 64 key).length = 64 :=
    length_keyBlockList SHA2.sha256Bytes 64 (fun xs => by simp) key
  have hin : (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).1.length = 64 :=
    (length_xorBothPads_fst _).trans hkb
  have hinnerEq :
      sha256HashFromState (hmacSHA256InnerKey key) 64 text =
        SHA2.sha256Bytes
          ((Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).1 ++ text) :=
    (sha256Bytes_block_append hin text).symm
  have hinnerLen : (sha256HashFromState (hmacSHA256InnerKey key) 64 text).length = 32 := by
    rw [hinnerEq, SHA2.length_sha256Bytes]
  have hpadLen :
      (sha256TailPad 64 (sha256HashFromState (hmacSHA256InnerKey key) 64 text)).length = 64 := by
    have hnat : (SHA2.Internal.natBytesBE 8 (8 * (64 + 32))).length = 8 := by decide
    simp only [sha256TailPad, hinnerLen, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, hnat]
  rw [hmacSHA256Bytes_eq_iteratedNMAC]
  set inner := sha256HashFromState (hmacSHA256InnerKey key) 64 text
  unfold sha256HashFromState
  dsimp only
  rw [hpadLen]
  rfl

/-- **Exact FIPS 198-1 HMAC-SHA512 = Two-Key Iterated NMAC Bridge**: for every key and message,
merged `Cslib.Crypto.HMAC.hmacSHA512Bytes` equals iterated SHA-512 under `hmacSHA512OuterKey`
applied to iterated SHA-512 under `hmacSHA512InnerKey`. -/
theorem hmacSHA512Bytes_eq_iteratedNMAC (key text : List Byte) :
    hmacSHA512Bytes key text =
      sha512HashFromState (hmacSHA512OuterKey key) 128
        (sha512HashFromState (hmacSHA512InnerKey key) 128 text) := by
  have hkb : (Internal.keyBlockList SHA2.sha512Bytes 128 key).length = 128 :=
    length_keyBlockList SHA2.sha512Bytes 128 (fun xs => by simp) key
  have hin :
      (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).1.length = 128 :=
    (length_xorBothPads_fst _).trans hkb
  have hout :
      (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).2.length = 128 :=
    (length_xorBothPads_snd _).trans hkb
  unfold hmacSHA512Bytes Internal.hmacOuterInput hmacSHA512OuterKey hmacSHA512InnerKey
  rw [sha512Bytes_block_append hout, sha512Bytes_block_append hin]

/-- **Single-Block Outer Compression Form of HMAC-SHA512**: because the inner SHA-512 digest is
always 64 bytes, its padded outer tail is a single 128-byte block, so `hmacSHA512Bytes` applies
exactly one outer SHA-512 compression step under `hmacSHA512OuterKey` to the padded inner digest. -/
theorem hmacSHA512Bytes_eq_outerCompress (key text : List Byte) :
    hmacSHA512Bytes key text =
      (sha512CompressBlock (hmacSHA512OuterKey key)
        (sha512TailPad 128 (sha512HashFromState (hmacSHA512InnerKey key) 128 text))).flatMap
        SHA2.Internal.word64ToBytes := by
  have hkb : (Internal.keyBlockList SHA2.sha512Bytes 128 key).length = 128 :=
    length_keyBlockList SHA2.sha512Bytes 128 (fun xs => by simp) key
  have hin :
      (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).1.length = 128 :=
    (length_xorBothPads_fst _).trans hkb
  have hinnerEq :
      sha512HashFromState (hmacSHA512InnerKey key) 128 text =
        SHA2.sha512Bytes
          ((Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).1 ++ text) :=
    (sha512Bytes_block_append hin text).symm
  have hinnerLen : (sha512HashFromState (hmacSHA512InnerKey key) 128 text).length = 64 := by
    rw [hinnerEq, SHA2.length_sha512Bytes]
  have hpadLen :
      (sha512TailPad 128 (sha512HashFromState (hmacSHA512InnerKey key) 128 text)).length = 128 := by
    have hnat : (SHA2.Internal.natBytesBE 16 (8 * (128 + 64))).length = 16 := by decide
    simp only [sha512TailPad, hinnerLen, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, hnat]
  rw [hmacSHA512Bytes_eq_iteratedNMAC]
  set inner := sha512HashFromState (hmacSHA512InnerKey key) 128 text
  unfold sha512HashFromState
  dsimp only
  rw [hpadLen]
  rfl

end Cslib.Crypto.HMAC
