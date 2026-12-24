/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.CiphertextEncoding

/-!
# ML-KEM byte-level encapsulation-key serialization, FIPS 203 Section 7.2 checks, and seed framing

FIPS 203 serializes an ML-KEM encapsulation key as `ByteEncode_12(t̂) ‖ ρ`, occupying
`384 * k + 32` bytes (`800` for ML-KEM-512, `1184` for ML-KEM-768, `1568` for ML-KEM-1024;
Section 5 Algorithm 13, Section 8 Table 3). Before encapsulation, FIPS 203 Section 7.2 requires
both a **type check** (`ek.length = 384 * k + 32`) and the **modulus check** (Equation (7.1)):
`ByteEncode_12(ByteDecode_12(ek[0 : 384 * k])) = ek[0 : 384 * k]`, which holds if and only if
every raw 12-bit coefficient field lies strictly below `q = 3329`.

This module builds directly on `CslibFrontier.Crypto.Computational.SIS.MLKEM.Encoding` and
`CslibFrontier.Crypto.Computational.SIS.MLKEM.CiphertextEncoding` with zero parallel definitions:

* **Encapsulation-key wire format & FIPS 203 Section 7.2 modulus check**: `ekByteLength`,
  `EncapsKeyBytes`, `EncapsKey`, `ekPolySlice`, `ekRhoSlice`, `IsValidEncapsKeyFixed`,
  `byteEncodeEncapsKeyFixed`, `byteDecodeEncapsKeyFixed`, and list-level `encodeEncapsKeyBytes`,
  `decodeEncapsKeyBytes`, `checkEncapsKeyBytes`.
* **Wire-level ciphertext list codec** (FIPS 203 Section 7.3 length check): `encodeCiphertextBytes`
  and `decodeCiphertextBytes` wrapping `byteEncodeCiphertext` / `byteDecodeCiphertext`.
* **64-byte ML-KEM seed `d ‖ z`** (`draft-irtf-cfrg-concrete-hybrid-kems` Section 3.2.1; FIPS 203
  Section 6 Algorithm 16 / Section 7.1): `MLKEMSeed`, `encodeMLKEMSeed`, `decodeMLKEMSeed`.

## Model boundary

* `EncapsKey` stores a vector of `k` 256-residue polynomials `Fin P.n → ZMod P.q` and a 32-byte
  seed `ρ`. `byteEncodeEncapsKeyFixed`, `encodeEncapsKeyBytes`, and `decodeEncapsKeyBytes`
  perform raw 12-bit coefficient serialization `ByteEncode_12(t) ‖ ρ` and the FIPS 203 Section 7.2
  modulus check without applying `NTT` or `NTT⁻¹`; callers implementing FIPS 203 Algorithms 13-17
  apply `nttPoly` before `encodeEncapsKeyBytes` and `invNttPoly` after `decodeEncapsKeyBytes` (see
  `CslibFrontier.Crypto.Computational.SIS.MLKEM.NTT` and
  `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMAdapter`).

## Main definitions

* `Cslib.Crypto.MLKEM.ekByteLength`, `Cslib.Crypto.MLKEM.EncapsKeyBytes`: exact FIPS 203
  encapsulation-key byte length (`384 * k + 32`) and fixed-length byte type.
* `Cslib.Crypto.MLKEM.EncapsKey`: structured encapsulation key `(t, ρ)` (storing NTT-domain `t̂`
  for FIPS 203 wire keys).
* `Cslib.Crypto.MLKEM.ekPolySlice`, `Cslib.Crypto.MLKEM.ekRhoSlice`: fixed-width polynomial and
  seed slices of `EncapsKeyBytes`.
* `Cslib.Crypto.MLKEM.IsValidEncapsKeyFixed`: FIPS 203 Section 7.2 Equation (7.1) modulus check
  on `EncapsKeyBytes`.
* `Cslib.Crypto.MLKEM.byteEncodeEncapsKeyFixed`, `Cslib.Crypto.MLKEM.byteDecodeEncapsKeyFixed`:
  fixed-length encapsulation-key serializer and validating parser.
* `Cslib.Crypto.MLKEM.encodeEncapsKeyBytes`, `Cslib.Crypto.MLKEM.decodeEncapsKeyBytes`,
  `Cslib.Crypto.MLKEM.checkEncapsKeyBytes`: wire-level `List Byte` encapsulation-key codec with
  type check and Section 7.2 modulus check.
* `Cslib.Crypto.MLKEM.encodeCiphertextBytes`, `Cslib.Crypto.MLKEM.decodeCiphertextBytes`:
  wire-level `List Byte` ciphertext codec with FIPS 203 Section 7.3 length check.
* `Cslib.Crypto.MLKEM.MLKEMSeed`, `Cslib.Crypto.MLKEM.encodeMLKEMSeed`,
  `Cslib.Crypto.MLKEM.decodeMLKEMSeed`: 64-byte seed pair `(d, z)` and wire codec.

## Main results

* `Cslib.Crypto.MLKEM.ekByteLength_eq_fips`, `Cslib.Crypto.MLKEM.ekByteLength_mlkem512`,
  `Cslib.Crypto.MLKEM.ekByteLength_mlkem768`, `Cslib.Crypto.MLKEM.ekByteLength_mlkem1024`:
  exact standard encapsulation-key lengths (`800`, `1184`, `1568`).
* `Cslib.Crypto.MLKEM.isValidEncapsKeyFixed_iff_reencode`,
  `Cslib.Crypto.MLKEM.isValidEncapsKeyFixed_iff_raw_lt`: exact equivalence of
  `IsValidEncapsKeyFixed` with FIPS 203 Equation (7.1) re-encoding and with every raw 12-bit
  field lying strictly below `3329`.
* `Cslib.Crypto.MLKEM.byteDecodeEncapsKeyFixed_encode`,
  `Cslib.Crypto.MLKEM.byteEncodeEncapsKeyFixed_of_decode`,
  `Cslib.Crypto.MLKEM.byteDecodeEncapsKeyFixed_eq_none_iff`: fixed-length round-trip and
  non-canonical rejection.
* `Cslib.Crypto.MLKEM.decodeEncapsKeyBytes_encode`,
  `Cslib.Crypto.MLKEM.encodeEncapsKeyBytes_of_decode`,
  `Cslib.Crypto.MLKEM.decodeEncapsKeyBytes_eq_none_of_length_ne`,
  `Cslib.Crypto.MLKEM.decodeEncapsKeyBytes_eq_none_of_raw_ge`,
  `Cslib.Crypto.MLKEM.checkEncapsKeyBytes_eq_true_iff`,
  `Cslib.Crypto.MLKEM.encodeEncapsKeyBytes_injective`: wire-level round-trip, rejection, and
  injectivity.
* `Cslib.Crypto.MLKEM.decodeCiphertextBytes_encode`,
  `Cslib.Crypto.MLKEM.encodeCiphertextBytes_of_decode`,
  `Cslib.Crypto.MLKEM.decodeCiphertextBytes_eq_none_iff`,
  `Cslib.Crypto.MLKEM.encodeCiphertextBytes_injective`: wire-level ciphertext round-trip and
  length rejection.
* `Cslib.Crypto.MLKEM.decodeMLKEMSeed_encode`, `Cslib.Crypto.MLKEM.encodeMLKEMSeed_of_decode`,
  `Cslib.Crypto.MLKEM.decodeMLKEMSeed_eq_none_iff`,
  `Cslib.Crypto.MLKEM.encodeMLKEMSeed_injective`: 64-byte seed round-trip and length rejection.

## References

* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], Section 5
  (Algorithm 13), Section 6 (Algorithm 16), Section 7.1–7.3 (Equation (7.1)), and Section 8
  (Table 3).
* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnes2026], Section 3.2.1.
-/

public section

namespace Cslib.Crypto.MLKEM

open Cslib

/-! ### Encapsulation-Key Byte Length and Representation -/

/-- Exact byte length of a FIPS 203 encapsulation key `ByteEncode_12(t̂) ‖ ρ`:
`k * (32 * 12) + 32 = 384 * k + 32` ([NISTFIPS203], Section 8, Table 3). -/
@[expose] def ekByteLength (P : Params) (_h : P.IsStandard) : ℕ :=
  P.k * (32 * width12.val) + 32

/-- `ekByteLength` matches the FIPS 203 formula `384 * k + 32`. -/
theorem ekByteLength_eq_fips (P : Params) (h : P.IsStandard) :
    ekByteLength P h = 384 * P.k + 32 := by
  simp only [ekByteLength, width12]
  omega

/-- Exact fixed-length encapsulation-key byte boundary for a standard parameter set. -/
abbrev EncapsKeyBytes (P : Params) (h : P.IsStandard) := FixedBytes (ekByteLength P h)

/-- `mlkem512` satisfies `Params.IsStandard`. -/
theorem mlkem512_isStandard : mlkem512.IsStandard := Or.inl rfl

/-- `mlkem768` satisfies `Params.IsStandard`. -/
theorem mlkem768_isStandard : mlkem768.IsStandard := Or.inr (Or.inl rfl)

/-- `mlkem1024` satisfies `Params.IsStandard`. -/
theorem mlkem1024_isStandard : mlkem1024.IsStandard := Or.inr (Or.inr rfl)

/-- ML-KEM-512 encapsulation keys occupy `800` bytes ([NISTFIPS203], Table 3). -/
@[simp, scoped grind =] theorem ekByteLength_mlkem512 (h : mlkem512.IsStandard) :
    ekByteLength mlkem512 h = 800 := rfl

/-- ML-KEM-768 encapsulation keys occupy `1184` bytes ([NISTFIPS203], Table 3;
[ConnollyBarnes2026], Section 3.2.1). -/
@[simp, scoped grind =] theorem ekByteLength_mlkem768 (h : mlkem768.IsStandard) :
    ekByteLength mlkem768 h = 1184 := rfl

/-- ML-KEM-1024 encapsulation keys occupy `1568` bytes ([NISTFIPS203], Table 3;
[ConnollyBarnes2026], Section 3.2.1). -/
@[simp, scoped grind =] theorem ekByteLength_mlkem1024 (h : mlkem1024.IsStandard) :
    ekByteLength mlkem1024 h = 1568 := rfl

/-- Structured ML-KEM encapsulation key storing `k` 256-residue polynomials `t` (in NTT domain `t̂`
for FIPS 203 wire keys) and the 32-byte public matrix seed `ρ` ([NISTFIPS203], Algorithm 13). -/
@[ext] structure EncapsKey (P : Params) where
  /-- Public polynomial vector `t` (NTT-domain `t̂` for FIPS 203 wire keys). -/
  t : Fin P.k → Fin P.n → ZMod P.q
  /-- 32-byte public matrix seed `ρ`. -/
  rho : FixedBytes 32
  deriving DecidableEq

/-- Equivalence between `Fin P.n → ZMod P.q` and `Coefficients width12` for standard parameters. -/
private def keyPolyEquiv (P : Params) (h : P.IsStandard) :
    (Fin P.n → ZMod P.q) ≃ Coefficients width12 :=
  (finCongr h.bounds.1).arrowCongr
    (ZMod.ringEquivCongr (show P.q = codecModulus width12 from h.bounds.2.1)).toEquiv

/-! ### Fixed-Length Encapsulation-Key Codec and FIPS 203 Section 7.2 Modulus Check -/

/-- Extract the `i`-th 384-byte `ByteEncode_12` polynomial slice from `B : EncapsKeyBytes P h`. -/
@[expose] def ekPolySlice {P : Params} (h : P.IsStandard) (B : EncapsKeyBytes P h)
    (i : Fin P.k) : EncodedBytes width12 := fun r =>
  B (Fin.castAdd 32 (finProdFinEquiv (i, r)))

/-- Extract the trailing 32-byte seed `ρ` from `B : EncapsKeyBytes P h`. -/
@[expose] def ekRhoSlice {P : Params} (h : P.IsStandard) (B : EncapsKeyBytes P h) :
    FixedBytes 32 :=
  fun r => B (Fin.natAdd (P.k * (32 * width12.val)) r)

/-- FIPS 203 Section 7.2 encapsulation-key modulus check (Equation (7.1)): every one of the `k`
384-byte encoded polynomial slices passes `IsCanonical width12`. -/
@[expose] def IsValidEncapsKeyFixed {P : Params} (h : P.IsStandard)
    (B : EncapsKeyBytes P h) : Prop :=
  ∀ i : Fin P.k, IsCanonical width12 (ekPolySlice h B i)

instance {P : Params} (h : P.IsStandard) (B : EncapsKeyBytes P h) :
    Decidable (IsValidEncapsKeyFixed h B) := by
  unfold IsValidEncapsKeyFixed
  exact Fintype.decidableForallFintype

/-- Serialize `ek : EncapsKey P` as raw 12-bit bytes `ByteEncode_12(ek.t) ‖ ek.rho` (without
applying `NTT`; FIPS 203 Algorithm 13 passes NTT-domain `t̂`). -/
def byteEncodeEncapsKeyFixed {P : Params} (h : P.IsStandard) (ek : EncapsKey P) :
    EncapsKeyBytes P h :=
  Fin.append (byteEncodeVector width12 P.k fun i => keyPolyEquiv P h (ek.t i)) ek.rho

private theorem ekPolySlice_byteEncodeEncapsKeyFixed {P : Params}
    (h : P.IsStandard) (ek : EncapsKey P) (i : Fin P.k) :
    ekPolySlice h (byteEncodeEncapsKeyFixed h ek) i =
      byteEncode width12 (keyPolyEquiv P h (ek.t i)) := by
  funext r
  simp only [ekPolySlice, byteEncodeEncapsKeyFixed, Fin.append_left, byteEncodeVector,
    Equiv.symm_apply_apply]

/-- Reading the trailing 32-byte seed of `byteEncodeEncapsKeyFixed h ek` recovers `ek.rho`. -/
@[simp, scoped grind =] theorem ekRhoSlice_byteEncodeEncapsKeyFixed {P : Params}
    (h : P.IsStandard) (ek : EncapsKey P) :
    ekRhoSlice h (byteEncodeEncapsKeyFixed h ek) = ek.rho := by
  funext r
  simp only [ekRhoSlice, byteEncodeEncapsKeyFixed, Fin.append_right]

/-- **FIPS 203 Section 7.2 Equation (7.1) characterization**: `IsValidEncapsKeyFixed h B` holds if
and only if vector decoding and re-encoding preserves the `384 * k`-byte polynomial prefix. -/
theorem isValidEncapsKeyFixed_iff_reencode {P : Params} (h : P.IsStandard)
    (B : EncapsKeyBytes P h) :
    IsValidEncapsKeyFixed h B ↔
      byteEncodeVector width12 P.k
          (byteDecodeVector width12 P.k fun r => B (Fin.castAdd 32 r)) =
        fun r => B (Fin.castAdd 32 r) := by
  constructor
  · intro hval
    funext r
    have hi := congrFun (hval (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2
    simp only [ekPolySlice, Prod.mk.eta, Equiv.apply_symm_apply] at hi
    exact hi
  · intro hre i
    funext r
    have hr := congrFun hre (finProdFinEquiv (i, r))
    simp only [byteEncodeVector, byteDecodeVector, Equiv.symm_apply_apply] at hr
    exact hr

/-- **Coefficient-range characterization of FIPS 203 Section 7.2**: `IsValidEncapsKeyFixed h B`
holds if and only if every raw 12-bit coefficient across all `k` polynomials is strictly below
`3329`. -/
theorem isValidEncapsKeyFixed_iff_raw_lt {P : Params} (h : P.IsStandard)
    (B : EncapsKeyBytes P h) :
    IsValidEncapsKeyFixed h B ↔
      ∀ (i : Fin P.k) (j : Fin 256), rawCoefficient width12 (ekPolySlice h B i) j < 3329 := by
  simp only [IsValidEncapsKeyFixed, isCanonical_width12_iff]

/-- Every output of `byteEncodeEncapsKeyFixed` passes the FIPS 203 Section 7.2 modulus check. -/
theorem byteEncodeEncapsKeyFixed_isValid {P : Params} (h : P.IsStandard) (ek : EncapsKey P) :
    IsValidEncapsKeyFixed h (byteEncodeEncapsKeyFixed h ek) := fun i => by
  rw [ekPolySlice_byteEncodeEncapsKeyFixed]
  exact byteEncode_isCanonical width12 _

/-- Parse `B : EncapsKeyBytes P h` with the FIPS 203 Section 7.2 modulus check: returns `some ek`
when every 12-bit coefficient is below `3329`, and `none` otherwise. -/
def byteDecodeEncapsKeyFixed {P : Params} (h : P.IsStandard)
    (B : EncapsKeyBytes P h) : Option (EncapsKey P) :=
  if IsValidEncapsKeyFixed h B then
    some ⟨fun i => (keyPolyEquiv P h).symm (byteDecode width12 (ekPolySlice h B i)),
      ekRhoSlice h B⟩
  else none

/-- Decoding a serialized encapsulation key succeeds and recovers `ek`. -/
@[simp, scoped grind =] theorem byteDecodeEncapsKeyFixed_encode {P : Params} (h : P.IsStandard)
    (ek : EncapsKey P) :
    byteDecodeEncapsKeyFixed h (byteEncodeEncapsKeyFixed h ek) = some ek := by
  simp only [byteDecodeEncapsKeyFixed, byteEncodeEncapsKeyFixed_isValid h ek, ↓reduceIte,
    ekPolySlice_byteEncodeEncapsKeyFixed, byteDecode_byteEncode, Equiv.symm_apply_apply,
    ekRhoSlice_byteEncodeEncapsKeyFixed]

/-- Re-encoding any accepted `EncapsKeyBytes` recovers the exact input byte array. -/
theorem byteEncodeEncapsKeyFixed_of_decode {P : Params} {h : P.IsStandard}
    {B : EncapsKeyBytes P h} {ek : EncapsKey P}
    (hdec : byteDecodeEncapsKeyFixed h B = some ek) :
    byteEncodeEncapsKeyFixed h ek = B := by
  simp only [byteDecodeEncapsKeyFixed] at hdec
  split_ifs at hdec with hval
  simp only [Option.some.injEq] at hdec
  subst hdec
  have hre := (isValidEncapsKeyFixed_iff_reencode h B).mp hval
  have hvec : byteEncodeVector width12 P.k
      (fun i => keyPolyEquiv P h
        ((keyPolyEquiv P h).symm (byteDecode width12 (ekPolySlice h B i)))) =
      fun r => B (Fin.castAdd 32 r) := by
    simp only [Equiv.apply_symm_apply]
    exact hre
  exact (congrArg (fun f => Fin.append f (ekRhoSlice h B)) hvec).trans Fin.append_castAdd_natAdd

/-- `byteDecodeEncapsKeyFixed h B` rejects `B` if and only if some raw 12-bit coefficient is at
least `3329` (FIPS 203 Section 7.2). -/
theorem byteDecodeEncapsKeyFixed_eq_none_iff {P : Params} {h : P.IsStandard}
    {B : EncapsKeyBytes P h} :
    byteDecodeEncapsKeyFixed h B = none ↔
      ∃ (i : Fin P.k) (j : Fin 256), 3329 ≤ rawCoefficient width12 (ekPolySlice h B i) j := by
  simp only [byteDecodeEncapsKeyFixed]
  split_ifs with hval
  · simp only [false_iff, not_exists, not_le]
    exact (isValidEncapsKeyFixed_iff_raw_lt h B).mp hval
  · simp only [true_iff]
    by_contra hlt
    push Not at hlt
    exact hval ((isValidEncapsKeyFixed_iff_raw_lt h B).mpr hlt)

/-! ### Wire-Level `List Byte` Encapsulation-Key Codec -/

/-- Serialize `ek : EncapsKey P` as a wire-level `List Byte` of length `ekByteLength P h`. -/
@[expose] def encodeEncapsKeyBytes {P : Params} (h : P.IsStandard) (ek : EncapsKey P) :
    List Byte :=
  (byteEncodeEncapsKeyFixed h ek).toList

/-- Exact wire byte length of `encodeEncapsKeyBytes`. -/
@[simp, scoped grind =] theorem length_encodeEncapsKeyBytes {P : Params} (h : P.IsStandard)
    (ek : EncapsKey P) :
    (encodeEncapsKeyBytes h ek).length = ekByteLength P h :=
  FixedBytes.length_toList _

/-- Parse and validate a wire-level encapsulation key `List Byte` per FIPS 203 Section 7.2:
rejects any byte string whose length differs from `ekByteLength P h` or whose 12-bit coefficients
include any value `≥ 3329`. -/
@[expose] def decodeEncapsKeyBytes {P : Params} (h : P.IsStandard) (bytes : List Byte) :
    Option (EncapsKey P) :=
  if hlen : bytes.length = ekByteLength P h then
    byteDecodeEncapsKeyFixed h (FixedBytes.ofListExact bytes hlen)
  else none

/-- Boolean FIPS 203 Section 7.2 encapsulation-key validation check (`type` + `modulus` check). -/
@[expose] def checkEncapsKeyBytes {P : Params} (h : P.IsStandard) (bytes : List Byte) : Bool :=
  (decodeEncapsKeyBytes h bytes).isSome

private theorem ofListExact_apply {n : ℕ} (bytes : List Byte) (hlen : bytes.length = n)
    (i : Fin n) :
    FixedBytes.ofListExact bytes hlen i = bytes[i.val]'(by omega) := by
  have h := congrArg (fun l => l[i.val]?) (FixedBytes.toList_ofListExact bytes hlen)
  have hi : i.val < bytes.length := by omega
  rw [FixedBytes.toList, List.getElem?_ofFn, dite_eq_left i.isLt, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private theorem ofListExact_toList {n : ℕ} (X : FixedBytes n) :
    FixedBytes.ofListExact X.toList (FixedBytes.length_toList X) = X := by
  funext i
  rw [ofListExact_apply]
  simp only [FixedBytes.toList, List.getElem_ofFn, Fin.eta]

/-- Decoding `encodeEncapsKeyBytes h ek` always succeeds and recovers `ek`. -/
@[simp, scoped grind =] theorem decodeEncapsKeyBytes_encode {P : Params} (h : P.IsStandard)
    (ek : EncapsKey P) :
    decodeEncapsKeyBytes h (encodeEncapsKeyBytes h ek) = some ek := by
  simp only [decodeEncapsKeyBytes, encodeEncapsKeyBytes, FixedBytes.length_toList, ↓reduceDIte,
    ofListExact_toList, byteDecodeEncapsKeyFixed_encode]

/-- Re-encoding any accepted wire encapsulation key recovers the exact input byte list. -/
theorem encodeEncapsKeyBytes_of_decode {P : Params} {h : P.IsStandard} {bytes : List Byte}
    {ek : EncapsKey P} (hdec : decodeEncapsKeyBytes h bytes = some ek) :
    encodeEncapsKeyBytes h ek = bytes := by
  simp only [decodeEncapsKeyBytes] at hdec
  split_ifs at hdec with hlen
  simp only [encodeEncapsKeyBytes, byteEncodeEncapsKeyFixed_of_decode hdec,
    FixedBytes.toList_ofListExact]

/-- Any wire encapsulation key accepted by `decodeEncapsKeyBytes` has length `ekByteLength P h`. -/
theorem length_of_decodeEncapsKeyBytes_eq_some {P : Params} {h : P.IsStandard}
    {bytes : List Byte} {ek : EncapsKey P} (hdec : decodeEncapsKeyBytes h bytes = some ek) :
    bytes.length = ekByteLength P h := by
  rw [← encodeEncapsKeyBytes_of_decode hdec, length_encodeEncapsKeyBytes]

/-- Wrong-length wire encapsulation keys are rejected (`none`). -/
@[scoped grind =] theorem decodeEncapsKeyBytes_eq_none_of_length_ne {P : Params} {h : P.IsStandard}
    {bytes : List Byte} (hne : bytes.length ≠ ekByteLength P h) :
    decodeEncapsKeyBytes h bytes = none := by
  simp only [decodeEncapsKeyBytes, hne, ↓reduceDIte]

/-- Exact-length wire encapsulation keys containing any raw 12-bit coefficient `≥ 3329` are
rejected (`none`) per FIPS 203 Section 7.2. -/
theorem decodeEncapsKeyBytes_eq_none_of_raw_ge {P : Params} {h : P.IsStandard}
    {bytes : List Byte} (hlen : bytes.length = ekByteLength P h)
    {i : Fin P.k} {j : Fin 256}
    (hge : 3329 ≤ rawCoefficient width12 (ekPolySlice h (FixedBytes.ofListExact bytes hlen) i) j) :
    decodeEncapsKeyBytes h bytes = none := by
  simp only [decodeEncapsKeyBytes, hlen, ↓reduceDIte]
  exact byteDecodeEncapsKeyFixed_eq_none_iff.mpr ⟨i, j, hge⟩

/-- **FIPS 203 Section 7.2 rejection of all-`0xff` keys**: an exact-length encapsulation key of
`0xff` bytes has raw 12-bit coefficient `4095 ≥ 3329` and is rejected by `decodeEncapsKeyBytes`. -/
theorem decodeEncapsKeyBytes_replicate_allFF {P : Params} (h : P.IsStandard) :
    decodeEncapsKeyBytes h (List.replicate (ekByteLength P h) 0xff) = none := by
  have hk : 0 < P.k := by rcases h with rfl | rfl | rfl <;> decide
  have hlen : (List.replicate (ekByteLength P h) (0xff : Byte)).length = ekByteLength P h :=
    List.length_replicate ..
  refine decodeEncapsKeyBytes_eq_none_of_raw_ge hlen (i := ⟨0, hk⟩) (j := ⟨0, by decide⟩) ?_
  have hslice : ekPolySlice h (FixedBytes.ofListExact
      (List.replicate (ekByteLength P h) 0xff) hlen) ⟨0, hk⟩ = fun _ => 0xff := by
    funext r
    exact (ofListExact_apply _ hlen _).trans (List.getElem_replicate ..)
  rw [hslice]
  decide +kernel

/-- Exact raw-coefficient characterization of `decodeEncapsKeyBytes h bytes = some ek`:
`bytes` decodes to `ek` when it has length `ekByteLength P h`, every raw 12-bit coefficient of
each `ekPolySlice` equals `(ek.t i _).val` (automatically `< 3329`), and `ekRhoSlice` equals
`ek.rho`. -/
theorem decodeEncapsKeyBytes_eq_some_of_slices {P : Params} {h : P.IsStandard}
    {bytes : List Byte} (hlen : bytes.length = ekByteLength P h) {ek : EncapsKey P}
    (hRaw : ∀ (i : Fin P.k) (j : Fin 256),
      rawCoefficient width12 (ekPolySlice h (FixedBytes.ofListExact bytes hlen) i) j =
        (ek.t i (j.cast h.bounds.1.symm)).val)
    (hRho : ekRhoSlice h (FixedBytes.ofListExact bytes hlen) = ek.rho) :
    decodeEncapsKeyBytes h bytes = some ek := by
  have hq : P.q = 3329 := h.bounds.2.1
  have : NeZero P.q := ⟨by omega⟩
  have hVal : IsValidEncapsKeyFixed h (FixedBytes.ofListExact bytes hlen) :=
    (isValidEncapsKeyFixed_iff_raw_lt h _).mpr fun i j => by
      rw [hRaw i j]
      have hlt : (ek.t i (j.cast h.bounds.1.symm)).val < P.q := ZMod.val_lt _
      omega
  simp only [decodeEncapsKeyBytes, hlen, ↓reduceDIte, byteDecodeEncapsKeyFixed, hVal, ↓reduceIte,
    Option.some.injEq]
  cases ek with | mk t rho =>
  congr 1
  funext i l
  simp only [keyPolyEquiv, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.symm_symm, byteDecode, finCongr_apply]
  change (ZMod.ringEquivCongr (show P.q = codecModulus width12 from h.bounds.2.1)).symm
      (rawCoefficient width12 (ekPolySlice h (FixedBytes.ofListExact bytes hlen) i)
        (l.cast h.bounds.1) : ZMod (codecModulus width12)) = t i l
  rw [map_natCast, hRaw i (l.cast h.bounds.1), Fin.cast_cast, Fin.cast_refl,
    ZMod.natCast_zmod_val]
  rfl

/-- `checkEncapsKeyBytes h bytes = true` if and only if `bytes` is the canonical wire encoding of
some `EncapsKey P`. -/
theorem checkEncapsKeyBytes_eq_true_iff {P : Params} {h : P.IsStandard} {bytes : List Byte} :
    checkEncapsKeyBytes h bytes = true ↔ ∃ ek : EncapsKey P, encodeEncapsKeyBytes h ek = bytes := by
  simp only [checkEncapsKeyBytes, Option.isSome_iff_exists]
  exact ⟨fun ⟨ek, hdec⟩ => ⟨ek, encodeEncapsKeyBytes_of_decode hdec⟩,
    fun ⟨ek, heq⟩ => ⟨ek, heq ▸ decodeEncapsKeyBytes_encode h ek⟩⟩

/-- Wire-level encapsulation-key serialization is injective. -/
theorem encodeEncapsKeyBytes_injective {P : Params} (h : P.IsStandard) :
    Function.Injective (encodeEncapsKeyBytes h) := by
  intro ek₁ ek₂ heq
  have hdec := congrArg (decodeEncapsKeyBytes h) heq
  simp only [decodeEncapsKeyBytes_encode, Option.some.injEq] at hdec
  exact hdec

/-! ### Wire-Level `List Byte` Ciphertext Codec (FIPS 203 Section 7.3 Length Check) -/

/-- Serialize `ct : Ciphertext P` into a wire-level `List Byte` of length
`ciphertextByteLength P h`, reusing `byteEncodeCiphertext`. -/
@[expose] def encodeCiphertextBytes {P : Params} (h : P.IsStandard) (ct : Ciphertext P) :
    List Byte :=
  (byteEncodeCiphertext h ct).toList

/-- Exact wire byte length of `encodeCiphertextBytes`. -/
@[simp, scoped grind =] theorem length_encodeCiphertextBytes {P : Params} (h : P.IsStandard)
    (ct : Ciphertext P) :
    (encodeCiphertextBytes h ct).length = ciphertextByteLength P h :=
  FixedBytes.length_toList _

/-- Parse a wire-level ciphertext `List Byte` with the FIPS 203 Section 7.3 length check, reusing
`byteDecodeCiphertext`. -/
@[expose] def decodeCiphertextBytes {P : Params} (h : P.IsStandard) (bytes : List Byte) :
    Option (Ciphertext P) :=
  if hlen : bytes.length = ciphertextByteLength P h then
    some (byteDecodeCiphertext h (FixedBytes.ofListExact bytes hlen))
  else none

/-- Decoding `encodeCiphertextBytes h ct` recovers `ct`. -/
@[simp, scoped grind =] theorem decodeCiphertextBytes_encode {P : Params} (h : P.IsStandard)
    (ct : Ciphertext P) :
    decodeCiphertextBytes h (encodeCiphertextBytes h ct) = some ct := by
  simp only [decodeCiphertextBytes, encodeCiphertextBytes, FixedBytes.length_toList, ↓reduceDIte,
    ofListExact_toList, byteDecodeCiphertext_byteEncodeCiphertext]

/-- Re-encoding any accepted wire ciphertext recovers the exact input byte list. -/
theorem encodeCiphertextBytes_of_decode {P : Params} {h : P.IsStandard} {bytes : List Byte}
    {ct : Ciphertext P} (hdec : decodeCiphertextBytes h bytes = some ct) :
    encodeCiphertextBytes h ct = bytes := by
  simp only [decodeCiphertextBytes] at hdec
  split_ifs at hdec with hlen
  simp only [Option.some.injEq] at hdec
  subst hdec
  simp only [encodeCiphertextBytes, byteEncodeCiphertext_byteDecodeCiphertext,
    FixedBytes.toList_ofListExact]

/-- `decodeCiphertextBytes` rejects a wire ciphertext if and only if its byte length differs from
`ciphertextByteLength P h`. -/
@[simp, scoped grind =] theorem decodeCiphertextBytes_eq_none_iff {P : Params} {h : P.IsStandard}
    {bytes : List Byte} :
    decodeCiphertextBytes h bytes = none ↔ bytes.length ≠ ciphertextByteLength P h := by
  simp only [decodeCiphertextBytes]
  split_ifs with hlen <;> simp [hlen]

/-- Wire-level ciphertext serialization is injective. -/
theorem encodeCiphertextBytes_injective {P : Params} (h : P.IsStandard) :
    Function.Injective (encodeCiphertextBytes h) := by
  intro ct₁ ct₂ heq
  have hdec := congrArg (decodeCiphertextBytes h) heq
  simp only [decodeCiphertextBytes_encode, Option.some.injEq] at hdec
  exact hdec

/-! ### 64-Byte ML-KEM Seed `(d, z)` Wire Codec -/

/-- The 64-byte seed pair `(d, z)` consumed by `ML-KEM.KeyGen_internal(d, z)` ([NISTFIPS203],
Algorithm 16; [ConnollyBarnes2026], Section 3.2.1 `Nseed = 64`). -/
@[ext] structure MLKEMSeed where
  /-- 32-byte key-generation randomness `d` (expanded via `G(d ‖ k)`). -/
  d : FixedBytes 32
  /-- 32-byte implicit-rejection seed `z`. -/
  z : FixedBytes 32
  deriving DecidableEq

/-- Serialize `s : MLKEMSeed` into a 64-byte wire string `d ‖ z`. -/
@[expose] def encodeMLKEMSeed (s : MLKEMSeed) : List Byte :=
  s.d.toList ++ s.z.toList

/-- Exact byte length (`64`) of `encodeMLKEMSeed`. -/
@[simp, scoped grind =] theorem length_encodeMLKEMSeed (s : MLKEMSeed) :
    (encodeMLKEMSeed s).length = 64 := by
  simp only [encodeMLKEMSeed, List.length_append, FixedBytes.length_toList]

/-- Parse a 64-byte wire seed into `MLKEMSeed`, rejecting any length other than `64`. -/
@[expose] def decodeMLKEMSeed (bytes : List Byte) : Option MLKEMSeed :=
  if hlen : bytes.length = 64 then
    let fb : FixedBytes 64 := FixedBytes.ofListExact bytes hlen
    some ⟨fun i => fb (Fin.castAdd 32 i), fun i => fb (Fin.natAdd 32 i)⟩
  else none

/-- Decoding `encodeMLKEMSeed s` recovers `s`. -/
@[simp, scoped grind =] theorem decodeMLKEMSeed_encode (s : MLKEMSeed) :
    decodeMLKEMSeed (encodeMLKEMSeed s) = some s := by
  simp only [decodeMLKEMSeed, length_encodeMLKEMSeed, ↓reduceDIte, Option.some.injEq]
  apply MLKEMSeed.ext <;> funext i
  · dsimp only
    rw [ofListExact_apply]
    simp only [encodeMLKEMSeed, FixedBytes.toList, Fin.val_castAdd]
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact i.isLt)]
    simp only [List.getElem_ofFn, Fin.eta]
  · dsimp only
    rw [ofListExact_apply]
    simp only [encodeMLKEMSeed, FixedBytes.toList, Fin.val_natAdd]
    rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel_left, Fin.eta]

/-- Re-encoding any accepted 64-byte wire seed recovers the exact input byte list. -/
theorem encodeMLKEMSeed_of_decode {bytes : List Byte} {s : MLKEMSeed}
    (hdec : decodeMLKEMSeed bytes = some s) :
    encodeMLKEMSeed s = bytes := by
  simp only [decodeMLKEMSeed] at hdec
  split_ifs at hdec with hlen
  simp only [Option.some.injEq] at hdec
  subst hdec
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  simp only [encodeMLKEMSeed, FixedBytes.toList]
  by_cases h32 : i < 32
  · rw [List.getElem_append_left (by simp [h32]), List.getElem_ofFn, ofListExact_apply]
    rfl
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, ofListExact_apply]
    simp only [List.length_ofFn, Fin.natAdd]
    congr 1
    omega

/-- `decodeMLKEMSeed` rejects a wire seed if and only if its byte length differs from `64`. -/
@[simp, scoped grind =] theorem decodeMLKEMSeed_eq_none_iff {bytes : List Byte} :
    decodeMLKEMSeed bytes = none ↔ bytes.length ≠ 64 := by
  simp only [decodeMLKEMSeed]
  split_ifs with hlen <;> simp [hlen]

/-- Wire-level 64-byte seed serialization is injective. -/
theorem encodeMLKEMSeed_injective : Function.Injective encodeMLKEMSeed := by
  intro s₁ s₂ heq
  have hdec := congrArg decodeMLKEMSeed heq
  simp only [decodeMLKEMSeed_encode, Option.some.injEq] at hdec
  exact hdec

/-! ### Checked FIPS 203 Section 7.2 Boundary Witnesses -/

section BoundaryWitnesses

private def zeroEncapsKey (P : Params) : EncapsKey P :=
  ⟨fun _ _ => 0, fun _ => 0⟩

private def maxCoeffEncapsKey (P : Params) : EncapsKey P :=
  ⟨fun i j => if i.val = 0 ∧ j.val = 0 then (3328 : ZMod P.q) else 0, fun _ => 0⟩

private def boundaryBadEKBytes (n : ℕ) (b0 b1 : Byte) : List Byte :=
  b0 :: b1 :: List.replicate (n - 2) 0

private theorem length_boundaryBadEKBytes {n : ℕ} (hn : 2 ≤ n) (b0 b1 : Byte) :
    (boundaryBadEKBytes n b0 b1).length = n := by
  simp only [boundaryBadEKBytes, List.length_cons, List.length_replicate]
  omega

private theorem rawCoeff0_boundaryBadEKBytes {P : Params} (h : P.IsStandard)
    {n : ℕ} (hn : n = ekByteLength P h) (b0 b1 : Byte) (hk : 0 < P.k) :
    rawCoefficient width12
        (ekPolySlice h
          (FixedBytes.ofListExact (boundaryBadEKBytes n b0 b1)
            ((length_boundaryBadEKBytes (by rw [hn, ekByteLength_eq_fips]; omega) b0 b1).trans hn))
          ⟨0, hk⟩)
        0 =
      b0.val + 256 * (b1.val % 16) := by
  set bytes := boundaryBadEKBytes n b0 b1
  have hlen : bytes.length = ekByteLength P h :=
    (length_boundaryBadEKBytes (by rw [hn, ekByteLength_eq_fips]; omega) b0 b1).trans hn
  set slice : EncodedBytes width12 :=
    ekPolySlice h (FixedBytes.ofListExact bytes hlen) ⟨0, hk⟩
  have hslice (k : ℕ) (hlt : k < 32 * width12.val) :
      (slice ⟨k, hlt⟩).val =
        (bytes[(Fin.castAdd 32 (finProdFinEquiv (⟨0, hk⟩, ⟨k, hlt⟩))).val]'(by
          rw [hlen]; exact (Fin.castAdd 32 (finProdFinEquiv (⟨0, hk⟩, ⟨k, hlt⟩))).isLt)).val := by
    exact congrArg Fin.val (ofListExact_apply bytes hlen
      (Fin.castAdd 32 (finProdFinEquiv (⟨0, hk⟩, ⟨k, hlt⟩))))
  have hs0 : ∀ (hlt : 0 < 32 * width12.val), (slice ⟨0, hlt⟩).val = b0.val := fun hlt => by
    have hidx : (Fin.castAdd 32 (finProdFinEquiv (⟨0, hk⟩, ⟨0, hlt⟩))).val = 0 := by
      simp [finProdFinEquiv]
    simpa only [hidx, bytes, boundaryBadEKBytes, List.getElem_cons_zero] using hslice 0 hlt
  have hs1 : ∀ (hlt : 1 < 32 * width12.val), (slice ⟨1, hlt⟩).val = b1.val := fun hlt => by
    have hidx : (Fin.castAdd 32 (finProdFinEquiv (⟨0, hk⟩, ⟨1, hlt⟩))).val = 1 := by
      simp [finProdFinEquiv]
    simpa only [hidx, bytes, boundaryBadEKBytes, List.getElem_cons_succ, List.getElem_cons_zero]
      using hslice 1 hlt
  have hbits : ∀ b : Fin 12,
      BitString.readPackedBit 8 (fun r => (slice r).val) b.val =
        (b0.val + 256 * (b1.val % 16)).testBit b.val := by
    intro b
    rw [BitString.readPackedBit_eq_word _ (by have := b.isLt; simp only [width12]; omega)]
    have hb0 := b0.isLt
    have hb1 := b1.isLt
    fin_cases b
    all_goals
      dsimp only
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, hs0, hs1, decide_eq_decide]
      omega
  change Nat.ofBits (fun b : Fin 12 =>
    BitString.readPackedBit 8 (fun r => (slice r).val) (0 * 12 + b.val)) = _
  simp only [Nat.zero_mul, Nat.zero_add]
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk12 : k < 12
  · rw [Nat.testBit_ofBits_lt _ _ hk12, hbits ⟨k, hk12⟩]
  · rw [Nat.testBit_ofBits_ge _ _ (by omega), Nat.testBit_lt_two_pow]
    have hb0 := b0.isLt
    have h12 : (2 : ℕ) ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private example :
    -- 1. Valid ML-KEM-768 and ML-KEM-1024 keys (including max valid coeff 3328 = q - 1) pass
    checkEncapsKeyBytes mlkem768_isStandard
      (encodeEncapsKeyBytes mlkem768_isStandard (zeroEncapsKey mlkem768)) = true ∧
    checkEncapsKeyBytes mlkem768_isStandard
      (encodeEncapsKeyBytes mlkem768_isStandard (maxCoeffEncapsKey mlkem768)) = true ∧
    checkEncapsKeyBytes mlkem1024_isStandard
      (encodeEncapsKeyBytes mlkem1024_isStandard (maxCoeffEncapsKey mlkem1024)) = true ∧
    -- 2. Exact boundary non-canonical coeff 3329 = q ([0x01, 0x0d]) and 4095 ([0xff, 0x0f]) fail
    decodeEncapsKeyBytes mlkem768_isStandard (boundaryBadEKBytes 1184 0x01 0x0d) = none ∧
    decodeEncapsKeyBytes mlkem768_isStandard (boundaryBadEKBytes 1184 0xff 0x0f) = none ∧
    decodeEncapsKeyBytes mlkem1024_isStandard (boundaryBadEKBytes 1568 0x01 0x0d) = none ∧
    -- 3. Wrong-length encapsulation keys, ciphertexts, and 64-byte seeds fail
    decodeEncapsKeyBytes mlkem768_isStandard (List.replicate 1183 0) = none ∧
    decodeEncapsKeyBytes mlkem1024_isStandard (List.replicate 1184 0) = none ∧
    decodeCiphertextBytes mlkem768_isStandard (List.replicate 1087 0) = none ∧
    decodeCiphertextBytes mlkem1024_isStandard (List.replicate 1567 0) = none ∧
    decodeMLKEMSeed (List.replicate 63 0) = none ∧
    decodeMLKEMSeed (List.replicate 65 0) = none := by
  refine ⟨by simp [checkEncapsKeyBytes], by simp [checkEncapsKeyBytes],
    by simp [checkEncapsKeyBytes], ?_, ?_, ?_,
    decodeEncapsKeyBytes_eq_none_of_length_ne
      (by simp only [List.length_replicate, ekByteLength_mlkem768]; decide),
    decodeEncapsKeyBytes_eq_none_of_length_ne
      (by simp only [List.length_replicate, ekByteLength_mlkem1024]; decide),
    decodeCiphertextBytes_eq_none_iff.mpr
      (by simp only [List.length_replicate, ciphertextByteLength_mlkem768]; decide),
    decodeCiphertextBytes_eq_none_iff.mpr
      (by simp only [List.length_replicate, ciphertextByteLength_mlkem1024]; decide),
    decodeMLKEMSeed_eq_none_iff.mpr (by simp only [List.length_replicate]; decide),
    decodeMLKEMSeed_eq_none_iff.mpr (by simp only [List.length_replicate]; decide)⟩
  · refine decodeEncapsKeyBytes_eq_none_of_raw_ge (h := mlkem768_isStandard)
      ((length_boundaryBadEKBytes (by decide) _ _).trans
        (ekByteLength_mlkem768 mlkem768_isStandard).symm)
      (i := ⟨0, by decide⟩) (j := 0) ?_
    rw [rawCoeff0_boundaryBadEKBytes mlkem768_isStandard
      (ekByteLength_mlkem768 mlkem768_isStandard).symm 0x01 0x0d (by decide)]
    decide
  · refine decodeEncapsKeyBytes_eq_none_of_raw_ge (h := mlkem768_isStandard)
      ((length_boundaryBadEKBytes (by decide) _ _).trans
        (ekByteLength_mlkem768 mlkem768_isStandard).symm)
      (i := ⟨0, by decide⟩) (j := 0) ?_
    rw [rawCoeff0_boundaryBadEKBytes mlkem768_isStandard
      (ekByteLength_mlkem768 mlkem768_isStandard).symm 0xff 0x0f (by decide)]
    decide
  · refine decodeEncapsKeyBytes_eq_none_of_raw_ge (h := mlkem1024_isStandard)
      ((length_boundaryBadEKBytes (by decide) _ _).trans
        (ekByteLength_mlkem1024 mlkem1024_isStandard).symm)
      (i := ⟨0, by decide⟩) (j := 0) ?_
    rw [rawCoeff0_boundaryBadEKBytes mlkem1024_isStandard
      (ekByteLength_mlkem1024 mlkem1024_isStandard).symm 0x01 0x0d (by decide)]
    decide

end BoundaryWitnesses

end Cslib.Crypto.MLKEM
