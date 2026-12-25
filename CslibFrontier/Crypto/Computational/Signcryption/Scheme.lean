/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Protocols.Signcryption
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level Computational Zheng Signcryption (`SDSS1` and `SDSS2`)

This module realizes the word-level algorithms, wire encodings (`enc_structure`), uniform strict
(oracle-)PPT certificates, and bridges to the algebraic core `Cslib.Crypto.Protocols.Signcryption`
for Zheng's discrete-logarithm signcryption schemes `SDSS1` and `SDSS2` (Zheng, CRYPTO 1997;
neither paper nor locator is registered in `references.bib`) over a
`DecodablePrimeOrderGroupFamily` `F`.

Plaintext payloads are `msgLen n`-bit strings (`BitString (msgLen n)`) masked by bitwise XOR
(`Cslib.BitString.listXor`), matching addition in the `AddCommGroup` `BitString (msgLen n)`.
The two random oracles are routed on `SigncryptOp` (`kdf` on group-element words and `hash` on
framed `(keyElem, message)` words encoded via `encSigncryptHashQuery`).

## Main definitions

* `Cslib.Crypto.Signcryption.Variant`: selector between `SDSS1` (`s = k * (r + xA)⁻¹`) and `SDSS2`
  (`s = k * (1 + xA * r)⁻¹`).
* `Cslib.Crypto.Signcryption.SigncryptOp`: random-oracle channel tag (`kdf` or `hash`).
* `Cslib.Crypto.Signcryption.SigncryptPublicKeys`, `SigncryptHashQuery`, `SigncryptKeyPair`,
  `SigncryptCiphertext`: wire records with `enc_structure` encodings.
* `Cslib.Crypto.Signcryption.isHashQuery`, `decodeHashQuery`: canonical polynomial-time membership
  test and partial decoder for `hash` oracle words.
* `Cslib.Crypto.Signcryption.signcryptKeyGenProb`, `signcryptDen`, `signcryptScalar`,
  `signcryptWithCoinsDet`, `signcryptOracleWithNonce`, `signcryptOracleProb`, `unsigncryptOracle`:
  fair-coin nonzero key generation, polynomial-time scalar inversion/signing, and word-level
  signcryption / unsigncryption oracle programs.
* `Cslib.Crypto.Signcryption.signcryptROAnswer`: deterministic oracle evaluator pairing typed
  `KDF : F.Carrier d → BitString m` and `H : F.Carrier d × List Bool → ZMod (F.order d)`.

## Main results

* `Cslib.Crypto.Signcryption.mem_support_signcryptKeyGenProb`,
  `Cslib.Crypto.Signcryption.isPPTOn_signcryptKeyGenProb`,
  `Cslib.Crypto.Signcryption.computableInPolyTime_signcryptScalar`,
  `Cslib.Crypto.Signcryption.signcryptWithCoinsDet_eq_none_iff`,
  `Cslib.Crypto.Signcryption.signcryptWithCoinsDet_s_pos`,
  `Cslib.Crypto.Signcryption.isOraclePPTOn_signcryptOracleProb`,
  `Cslib.Crypto.Signcryption.isOraclePPTOn_unsigncryptOracle`: nonzero keygen support, deterministic
  zero-key/nonce/denominator rejection, and uniform strict-(oracle-)PPT certificates.
* `Cslib.Crypto.Signcryption.run_signcryptOracleProb_reject`,
  `Cslib.Crypto.Signcryption.run_signcryptOracleProb_eq`,
  `Cslib.Crypto.Signcryption.run_signcryptOracleProb_s_pos`,
  `Cslib.Crypto.Signcryption.run_unsigncryptOracle_eq`: rejection of zero keys, nonzero signature
  scalar guarantee, and exact correspondence with
  `Cslib.Crypto.Protocols.Signcryption.{signcrypt1,signcrypt2,unsigncrypt1,unsigncrypt2}`.
* `Cslib.Crypto.Signcryption.run_unsigncryptOracle_signcryptOracleProb`,
  `Cslib.Crypto.Signcryption.run_unsigncryptOracle_reject`: support-level
  unsigncryption completeness and rejection boundaries (non-canonical or identity sender key
  `yAWord`, zero recipient key `xB % F.order d = 0`, out-of-range scalars `q ≤ c.r` / `q ≤ c.s`,
  `c.s = 0`, `SDSS2` `c.r = 0`, and mismatched ciphertext length).

## References

* Yuliang Zheng, *Digital Signcryption or How to Achieve Cost(Signature & Encryption) ≪
  Cost(Signature) + Cost(Encryption)*, CRYPTO 1997.
-/

public section

namespace Cslib.Crypto.Signcryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Scheme variant, oracle channels, and `enc_structure` wire types -/

/-- Variant of Zheng's discrete-logarithm signcryption scheme (`SDSS1` or `SDSS2`). -/
inductive Variant where
  /-- `SDSS1`: signature scalar `s = k * (r + xA)⁻¹` and key recovery `(s * xB) • (yA + r • g)`. -/
  | sdss1
  /-- `SDSS2`: signature scalar `s = k * (1 + xA * r)⁻¹`, recovery `(s * xB) • (g + r • yA)`. -/
  | sdss2
  deriving DecidableEq

/-- Random-oracle channels queried by Zheng signcryption and its adversaries. -/
inductive SigncryptOp where
  /-- Key-derivation random oracle mapping an encoded group element to a mask word. -/
  | kdf
  /-- Hash random oracle mapping `(K, m)` to a scalar modulo `F.order d`. -/
  | hash
  deriving DecidableEq

instance : FinEnum SigncryptOp :=
  FinEnum.ofList [.kdf, .hash] (by intro x; cases x <;> simp)

instance : Finite SigncryptOp :=
  Finite.of_injective (fun | .kdf => false | .hash => true)
    (by rintro (_ | _) (_ | _) <;> simp)

/-- Challenge public parameters `(d, yA, yB)` given to the adversary. -/
structure SigncryptPublicKeys (F : PrimeOrderGroupFamily) where
  /-- Public group description selecting carrier, order, and generator. -/
  groupParameters : F.Desc
  /-- Encoded sender public key `yA = xA • g`. -/
  senderPublicKey : List Bool
  /-- Encoded receiver public key `yB = xB • g`. -/
  receiverPublicKey : List Bool

/-- Framed wire encoding of `SigncryptPublicKeys`: `groupParameters` (`F.encDesc`), followed by
`senderPublicKey` and `receiverPublicKey` (`encBits`, raw binary bitstrings). -/
enc_structure encSigncryptPublicKeys (F : PrimeOrderGroupFamily) : SigncryptPublicKeys F where
  groupParameters : F.encDesc, senderPublicKey : encBits, receiverPublicKey : encBits

/-- Structured query `(K, m)` to the `hash` random oracle. -/
structure SigncryptHashQuery where
  /-- Encoded shared group element `K`. -/
  keyElem : List Bool
  /-- Message payload word `m`. -/
  message : List Bool
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptHashQuery`: `keyElem` (`encBits`, raw bitstring), followed by
`message` (`encBits`, raw bitstring). -/
enc_structure encSigncryptHashQuery : SigncryptHashQuery where
  keyElem : encBits, message : encBits

/-- Keypair produced by `signcryptKeyGenProb`. -/
structure SigncryptKeyPair where
  /-- Encoded public key `F.encode d ((secretKey : ZMod (F.order d)) • F.generator d)`. -/
  publicKey : List Bool
  /-- Secret exponent residue modulo `F.order d`. -/
  secretKey : ℕ
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptKeyPair`: `publicKey` (`encBits`, raw bitstring), followed by
`secretKey` (`encNat`, binary natural encoding). -/
enc_structure encSigncryptKeyPair : SigncryptKeyPair where
  publicKey : encBits, secretKey : encNat

/-- Word-level signcryption ciphertext `(ct, r, s)`. -/
structure SigncryptCiphertext where
  /-- XOR-masked message `m ⊕ kdf(K)` of bit length `msgLen n`. -/
  ct : List Bool
  /-- Scalar hash commitment `r` modulo `F.order d`. -/
  r : ℕ
  /-- Signature scalar `s` modulo `F.order d`. -/
  s : ℕ
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptCiphertext`: `ct` (`encBits`, raw bitstring), followed by
`r` and `s` (`encNat`, binary natural encodings). -/
enc_structure encSigncryptCiphertext : SigncryptCiphertext where
  ct : encBits, r : encNat, s : encNat

/-! ### 2. Hash-query decoding and polynomial-time group arithmetic -/

/-- Canonical test for `encSigncryptHashQuery` wire format with an in-group `keyElem`. -/
def isHashQuery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : List Bool) : Bool :=
  (w == encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩) && F.isElem (d, undelimit w)

/-- Canonical partial decoder for `hash` oracle words into `F.Carrier d × List Bool`. -/
def decodeHashQuery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : List Bool) :
    Option (F.Carrier d × List Bool) :=
  if w = encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩ then
    (F.decode d (undelimit w)).map (·, dropDelimited w)
  else
    none

theorem decodeHashQuery_eq_some_iff {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {w : List Bool} {K : F.Carrier d} {m : List Bool} :
    decodeHashQuery F d w = some (K, m) ↔ w = encSigncryptHashQuery ⟨F.encode d K, m⟩ := by
  constructor
  · intro h
    simp only [decodeHashQuery] at h
    split_ifs at h with hfmt
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨K', hdec, rfl, rfl⟩ := h
      rw [F.encode_eq_of_decode_eq_some hdec] at hfmt
      exact hfmt
  · rintro rfl
    have heq : encSigncryptHashQuery ⟨F.encode d K, m⟩ =
        encSigncryptHashQuery
          ⟨undelimit (encSigncryptHashQuery ⟨F.encode d K, m⟩),
            dropDelimited (encSigncryptHashQuery ⟨F.encode d K, m⟩)⟩ := by
      simp [encSigncryptHashQuery_apply]
    rw [decodeHashQuery, ite_eq_left heq]
    simp [encSigncryptHashQuery_apply, F.decode_encode]

theorem isHashQuery_eq_isSome_decode {F : DecodablePrimeOrderGroupFamily} (d : F.Desc)
    (w : List Bool) :
    isHashQuery F d w = (decodeHashQuery F d w).isSome := by
  simp only [isHashQuery, decodeHashQuery]
  by_cases hfmt : w = encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩
  · have hb : (w == encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩) = true :=
      beq_iff_eq.mpr hfmt
    rw [ite_eq_left hfmt, hb, Bool.true_and, Option.isSome_map]
    rfl
  · have hb : (w == encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩) = false :=
      Bool.eq_false_iff.mpr (by simpa [beq_iff_eq] using hfmt)
    rw [ite_eq_right hfmt, hb, Bool.false_and, Option.isSome_none]

@[fun_prop] theorem computableInPolyTime_isHashQuery {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => isHashQuery F (d a) (w a)) enc encBool := by
  unfold isHashQuery
  realize_ppt

/-! ### 3. Key generation, modular signature scalar, and word-level signcryption -/

/-- Fair-coin keypair generation for Zheng signcryption at group `d`, drawing a nonzero secret
exponent in `{1, ..., F.order d - 1}` so neither the secret key nor the public key is `0`. -/
@[expose] noncomputable def signcryptKeyGenProb (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp SigncryptKeyPair := do
  let x ← F.sampleNonzeroExp n d
  return ⟨F.smul (d, x, F.encode d (F.generator d)), x⟩

/-- Every keypair in the support of `signcryptKeyGenProb` has a canonical nonzero secret exponent
`1 ≤ kp.secretKey < F.order d` and a non-identity canonical public key
`kp.publicKey ≠ F.encode d 0`. -/
theorem mem_support_signcryptKeyGenProb {F : PrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {kp : SigncryptKeyPair}
    (hkp : kp ∈ (ProbComp.eval (signcryptKeyGenProb F n d)).support) :
    1 ≤ kp.secretKey ∧ kp.secretKey < F.order d ∧
      kp.publicKey = F.encode d ((kp.secretKey : ZMod (F.order d)) • F.generator d) ∧
      kp.publicKey ≠ F.encode d 0 := by
  supp_cases hkp [signcryptKeyGenProb] with ⟨x, hx, rfl⟩
  obtain ⟨h1, hlt⟩ := F.mem_support_sampleNonzeroExp n d hx
  have hxNe : (x : ZMod (F.order d)) ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hx
  have hpk : F.smul (d, x, F.encode d (F.generator d)) =
      F.encode d ((x : ZMod (F.order d)) • F.generator d) := F.smul_encode d x (F.generator d)
  refine ⟨h1, hlt, hpk, fun h0 => hxNe ?_⟩
  have hsmul : (x : ZMod (F.order d)) • F.generator d = (0 : ZMod (F.order d)) • F.generator d := by
    simpa only [zero_smul] using F.encode_injective d (hpk.symm.trans h0)
  exact F.smul_generator_injective d hsmul

/-- `signcryptKeyGenProb` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_signcryptKeyGenProb (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) encSigncryptKeyPair
      (fun p => signcryptKeyGenProb F p.1 p.2) := by
  unfold signcryptKeyGenProb
  realize_ppt

/-- Denominator residue modulo `F.order d`: `(r + xA) % q` for `sdss1`, `(1 + xA * r) % q` for
`sdss2`. -/
def signcryptDen (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc) (r xA : ℕ) : ℕ :=
  match v with
  | .sdss1 => (r + xA) % F.order d
  | .sdss2 => (1 + xA * r) % F.order d

theorem signcryptDen_lt (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc) (r xA : ℕ) :
    signcryptDen F v d r xA < F.order d := by
  cases v <;> exact Nat.mod_lt _ (F.prime_order d).pos

theorem natCast_signcryptDen (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (r xA : ℕ) :
    (signcryptDen F v d r xA : ZMod (F.order d)) =
      match v with
      | .sdss1 => (r : ZMod (F.order d)) + xA
      | .sdss2 => 1 + (xA : ZMod (F.order d)) * r := by
  cases v <;> simp [signcryptDen]

@[fun_prop] theorem computableInPolyTime_signcryptDen (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {r xA : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hr : ComputableInPolyTime r enc encNat)
    (hxA : ComputableInPolyTime xA enc encNat) :
    ComputableInPolyTime (fun a => signcryptDen F v (d a) (r a) (xA a)) enc encNat := by
  cases v <;> unfold signcryptDen <;> realize_ppt

/-- Canonical `< F.order d` signature scalar `s = k * den⁻¹ mod q` (or `0` if `den = 0`). -/
def signcryptScalar (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc) (k r xA : ℕ) : ℕ :=
  let q := F.order d
  let den := signcryptDen F v d r xA
  if den = 0 then 0 else (k * BinaryGcd.modInv den q) % q

theorem signcryptScalar_lt (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (k r xA : ℕ) :
    signcryptScalar F v d k r xA < F.order d := by
  dsimp only [signcryptScalar]
  split_ifs
  · exact (F.prime_order d).pos
  · exact Nat.mod_lt _ (F.prime_order d).pos

theorem signcryptScalar_cast_eq (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (k r xA : ℕ) :
    (signcryptScalar F v d k r xA : ZMod (F.order d)) =
      match v with
      | .sdss1 => (k : ZMod (F.order d)) * ((r : ZMod (F.order d)) + xA)⁻¹
      | .sdss2 => (k : ZMod (F.order d)) * (1 + (xA : ZMod (F.order d)) * r)⁻¹ := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let den := signcryptDen F v d r xA
  have hdenCast := natCast_signcryptDen F v d r xA
  dsimp only [signcryptScalar]
  split_ifs with h0
  · cases v <;> simp only [← hdenCast, h0, Nat.cast_zero, inv_zero, mul_zero]
  · have hpos : 0 < den := Nat.pos_of_ne_zero h0
    have hlt : den < q := signcryptDen_lt F v d r xA
    rw [ZMod.natCast_mod, Nat.cast_mul,
      BinaryGcd.natCast_modInv_eq_inv_of_prime (F.prime_order d) hpos hlt, hdenCast]
    cases v <;> rfl

@[fun_prop] theorem computableInPolyTime_signcryptScalar (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {k r xA : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hk : ComputableInPolyTime k enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hxA : ComputableInPolyTime xA enc encNat) :
    ComputableInPolyTime (fun a => signcryptScalar F v (d a) (k a) (r a) (xA a)) enc encNat := by
  unfold signcryptScalar
  realize_ppt

/-- Deterministic ciphertext formation given sender secret `xA`, ephemeral nonce `k`, mask `pad`,
and hash residue `r`. Returns `none` whenever `xA ≡ 0`, `k ≡ 0`, or the signature denominator
`signcryptDen` vanishes modulo `F.order d`, ensuring every `some c` has `0 < c.s < F.order d`. -/
@[expose] def signcryptWithCoinsDet (F : PrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ)
    (d : F.Desc) (xA k : ℕ) (pad : List Bool) (r : ℕ) (m : List Bool) :
    Option SigncryptCiphertext :=
  let q := F.order d
  let rMod := r % q
  let den := signcryptDen F v d rMod xA
  if (xA % q != 0) && (k % q != 0) && (den != 0) then
    some ⟨BitString.listXor msgLen [m, pad], rMod, signcryptScalar F v d k rMod xA⟩
  else
    none

/-- Exact characterization of when `signcryptWithCoinsDet` aborts with `none`. -/
theorem signcryptWithCoinsDet_eq_none_iff (F : PrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ)
    (d : F.Desc) (xA k : ℕ) (pad : List Bool) (r : ℕ) (m : List Bool) :
    signcryptWithCoinsDet F v msgLen d xA k pad r m = none ↔
      xA % F.order d = 0 ∨ k % F.order d = 0 ∨ signcryptDen F v d (r % F.order d) xA = 0 := by
  dsimp only [signcryptWithCoinsDet]
  split_ifs with h
  · simp only [Bool.and_eq_true, bne_iff_ne] at h
    simp only [false_iff, not_or]
    exact ⟨h.1.1, h.1.2, h.2⟩
  · simp only [Bool.and_eq_true, bne_iff_ne, not_and, not_ne_iff] at h
    simp only [true_iff]
    by_cases hx : xA % F.order d = 0
    · exact Or.inl hx
    · by_cases hk : k % F.order d = 0
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr (h ⟨hx, hk⟩))

/-- Every ciphertext emitted by `signcryptWithCoinsDet` has a canonical positive signature scalar
`0 < c.s < F.order d`. -/
theorem signcryptWithCoinsDet_s_pos (F : PrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ)
    (d : F.Desc) (xA k : ℕ) (pad : List Bool) (r : ℕ) (m : List Bool) {c : SigncryptCiphertext}
    (hc : signcryptWithCoinsDet F v msgLen d xA k pad r m = some c) :
    0 < c.s ∧ c.s < F.order d := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  dsimp only [signcryptWithCoinsDet] at hc
  split_ifs at hc with h
  · simp only [Option.some.injEq] at hc
    subst hc
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    refine ⟨Nat.pos_of_ne_zero fun hs0 => ?_, signcryptScalar_lt F v d k (r % F.order d) xA⟩
    dsimp only at hs0
    have hcast := signcryptScalar_cast_eq F v d k (r % F.order d) xA
    rw [hs0, Nat.cast_zero] at hcast
    have hkNe : (k : ZMod (F.order d)) ≠ 0 := fun hk =>
      h.1.2 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff k (F.order d)).mp hk))
    have hdenNe : (signcryptDen F v d (r % F.order d) xA : ZMod (F.order d)) ≠ 0 := fun hd =>
      h.2 (by simpa only [ZMod.val_natCast_of_lt (signcryptDen_lt F v d (r % F.order d) xA),
        ZMod.val_zero] using congrArg ZMod.val hd)
    rw [natCast_signcryptDen] at hdenNe
    cases v <;> exact mul_ne_zero hkNe (inv_ne_zero hdenNe) hcast.symm

@[fun_prop] private theorem computableInPolyTime_signcryptWithCoinsDet (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {msgLen : α → ℕ} {d : α → F.Desc}
    {xA k r : α → ℕ} {pad m : α → List Bool}
    (hmLen : ComputableInPolyTime msgLen enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) (hxA : ComputableInPolyTime xA enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (hpad : ComputableInPolyTime pad enc encBits)
    (hr : ComputableInPolyTime r enc encNat) (hm : ComputableInPolyTime m enc encBits) :
    ComputableInPolyTime
      (fun a => signcryptWithCoinsDet F v (msgLen a) (d a) (xA a) (k a) (pad a) (r a) (m a))
      enc (encOption encSigncryptCiphertext) := by
  unfold signcryptWithCoinsDet
  realize_ppt

/-- Deterministic-nonce random-oracle stage of Zheng signcryption given ephemeral nonce `k`.
Rejects `yBWord = F.encode d 0`, `xA ≡ 0`, `k ≡ 0`, or zero signature denominator modulo
`F.order d`. -/
@[expose] noncomputable def signcryptOracleWithNonce (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (yBWord : List Bool) (xA : ℕ) (m : List Bool) (k : ℕ) :
    FunctionOracleComp SigncryptOp (Option SigncryptCiphertext) :=
  if (yBWord != F.encode d 0) && (xA % F.order d != 0) && (k % F.order d != 0) then do
    let shared := F.smul (d, k, yBWord)
    let pad ← List.take (msgLen n) <$> ProbOracleComp.query (.kdf, shared)
    let rWord ← List.take (encNat (F.order d)).length <$>
      ProbOracleComp.query (.hash, encSigncryptHashQuery ⟨shared, m⟩)
    return signcryptWithCoinsDet F v (msgLen n) d xA k pad (ofBits rWord) m
  else
    return none

/-- Fair-coin word-level random-oracle signcryption algorithm. Rejects identity receiver key
`yBWord = F.encode d 0` or zero sender key `xA ≡ 0 (mod F.order d)`, samples a nonzero ephemeral
nonce `k ← F.sampleNonzeroExp n d`, truncates `.kdf` replies to `msgLen n` and `.hash` replies to
`(encNat (F.order d)).length`, and returns `none` if the signature denominator vanishes. -/
@[expose] noncomputable def signcryptOracleProb (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (yBWord : List Bool) (xA : ℕ) (m : List Bool) :
    FunctionOracleComp SigncryptOp (Option SigncryptCiphertext) :=
  if (yBWord != F.encode d 0) && (xA % F.order d != 0) then do
    let k ← ProbOracleComp.sample (F.sampleNonzeroExp n d)
    signcryptOracleWithNonce F v msgLen n d yBWord xA m k
  else
    return none

/-- Honest signcryption oracle `signcryptOracleProb` runs in uniform strict oracle PPT. -/
theorem isOraclePPTOn_signcryptOracleProb (F : PrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {yBWord m : γ → List Bool} {xA : γ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hyB : ComputableInPolyTime yBWord encIn encBits)
    (hxA : ComputableInPolyTime xA encIn encNat)
    (hm : ComputableInPolyTime m encIn encBits) :
    IsOraclePPTOn encIn (encOption encSigncryptCiphertext)
      (fun a => signcryptOracleProb F v msgLen (n a) (d a) (yBWord a) (xA a) (m a)) := by
  unfold signcryptOracleProb signcryptOracleWithNonce
  realize_ppt

/-- Key recovery word computed by recipient `xB` on ciphertext scalars `(r, s)`. -/
private def recoverKeyWord (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (yAWord : List Bool) (xB r s : ℕ) : List Bool :=
  let base := match v with
    | .sdss1 => F.add (d, yAWord, F.smul (d, r, F.encode d (F.generator d)))
    | .sdss2 => F.add (d, F.encode d (F.generator d), F.smul (d, r, yAWord))
  F.smul (d, (s * xB) % F.order d, base)

@[fun_prop] private theorem computableInPolyTime_recoverKeyWord (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {yAWord : α → List Bool}
    {xB r s : α → ℕ} (hd : ComputableInPolyTime d enc F.encDesc)
    (hyA : ComputableInPolyTime yAWord enc encBits) (hxB : ComputableInPolyTime xB enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime (fun a => recoverKeyWord F v (d a) (yAWord a) (xB a) (r a) (s a))
      enc encBits := by
  unfold recoverKeyWord
  have hmul := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hs hxB)
    (F.computableInPolyTime_order_comp hd)
  cases v <;> dsimp only
  · exact F.computableInPolyTime_smul_comp hd hmul
      (F.computableInPolyTime_add_comp hd hyA
        (F.computableInPolyTime_smul_comp hd hr (F.computableInPolyTime_encode_generator hd)))
  · exact F.computableInPolyTime_smul_comp hd hmul
      (F.computableInPolyTime_add_comp hd (F.computableInPolyTime_encode_generator hd)
        (F.computableInPolyTime_smul_comp hd hr hyA))

/-- Word-level random-oracle unsigncryption with canonical subgroup and non-identity key checks
(`F.isElem (d, yAWord)`, `yAWord ≠ F.encode d 0`, `xB % F.order d ≠ 0`) and canonical scalar
guards (`c.r < F.order d`, `0 < c.s < F.order d`, and `c.r ≠ 0` for `SDSS2`). -/
def unsigncryptOracle (F : DecodablePrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (yAWord : List Bool) (xB : ℕ) (c : SigncryptCiphertext) :
    FunctionOracleComp SigncryptOp (Option (List Bool)) :=
  if F.isElem (d, yAWord) && (yAWord != F.encode d 0) && (xB % F.order d != 0) &&
      decide (c.r < F.order d) && decide (c.s < F.order d) &&
      (c.s != 0) && ((v == .sdss1) || (c.r != 0)) && (c.ct.length == msgLen n) then do
    let shared := recoverKeyWord F.toPrimeOrderGroupFamily v d yAWord xB c.r c.s
    let pad ← List.take (msgLen n) <$> ProbOracleComp.query (.kdf, shared)
    let m' := BitString.listXor (msgLen n) [c.ct, pad]
    let rWord ← List.take (encNat (F.order d)).length <$>
      ProbOracleComp.query (.hash, encSigncryptHashQuery ⟨shared, m'⟩)
    return if (ofBits rWord) % F.order d == c.r then some m' else none
  else
    return none

/-- Honest unsigncryption oracle `unsigncryptOracle` runs in uniform strict oracle PPT. -/
theorem isOraclePPTOn_unsigncryptOracle (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {yAWord : γ → List Bool} {xB : γ → ℕ} {c : γ → SigncryptCiphertext}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hyA : ComputableInPolyTime yAWord encIn encBits)
    (hxB : ComputableInPolyTime xB encIn encNat)
    (hc : ComputableInPolyTime c encIn encSigncryptCiphertext) :
    IsOraclePPTOn encIn (encOption encBits)
      (fun a => unsigncryptOracle F v msgLen (n a) (d a) (yAWord a) (xB a) (c a)) := by
  cases v <;> unfold unsigncryptOracle <;> realize_ppt

/-! ### 4. Deterministic oracle correspondence and algebraic core bridge -/

/-- Word-level random-oracle reply for fixed typed `KDF` and `H`. -/
def signcryptROAnswer (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (KDF : F.Carrier d → BitString m) (H : F.Carrier d × List Bool → ZMod (F.order d)) :
    SigncryptOp × List Bool → List Bool
  | (.kdf, w) =>
    match F.decode d w with
    | some K => List.ofFn (KDF K)
    | none => []
  | (.hash, w) =>
    match decodeHashQuery F d w with
    | some (K, msg) => encNat (H (K, msg)).val
    | none => []

/-- `signcryptOracleProb` unconditionally rejects an identity receiver key `yBWord = F.encode d 0`
or zero sender secret key `xA % F.order d = 0`. -/
theorem run_signcryptOracleProb_reject (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (oracle : SigncryptOp × List Bool → ProbComp (List Bool))
    (yBWord m : List Bool) (xA : ℕ)
    (hrej : yBWord = F.encode d 0 ∨ xA % F.order d = 0) :
    (signcryptOracleProb F v msgLen n d yBWord xA m).run oracle = (pure none : ProbComp _) := by
  have hcond : ((yBWord != F.encode d 0) && (xA % F.order d != 0)) = false := by
    rcases hrej with hyB | hxA
    · simp [hyB]
    · simp [hxA]
  dsimp only [signcryptOracleProb]
  rw [ite_eq_right (by simpa [Bool.false_eq_true] using hcond)]
  rfl

/-- Every `some c` output in the support of `signcryptOracleProb` (against any oracle) has a
canonical positive signature scalar `0 < c.s < F.order d`. -/
theorem run_signcryptOracleProb_s_pos (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (oracle : SigncryptOp × List Bool → ProbComp (List Bool))
    (yBWord m : List Bool) (xA : ℕ) {c : SigncryptCiphertext}
    (hc : some c ∈ (ProbComp.eval
      ((signcryptOracleProb F v msgLen n d yBWord xA m).run oracle)).support) :
    0 < c.s ∧ c.s < F.order d := by
  dsimp only [signcryptOracleProb] at hc
  split_ifs at hc with houter
  · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hc
    obtain ⟨k, _, hwith⟩ := hc
    dsimp only [signcryptOracleWithNonce] at hwith
    split_ifs at hwith with hinner
    · supp_cases hwith [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
          ProbOracleComp.run_pure] with ⟨_, _, _, _, heq⟩
      exact signcryptWithCoinsDet_s_pos F v (msgLen n) d xA k _ _ m heq.symm
    · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hwith
      cases hwith
  · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    cases hc

/-- Running `signcryptOracleProb` against `signcryptROAnswer` on a canonical non-identity `yB`,
nonzero `xA % F.order d ≠ 0`, and `msgLen n`-bit message produces `some` of the exact protocol
ciphertext of `Protocols.Signcryption.{signcrypt1,signcrypt2}` whenever the signature denominator is
nonzero, and `none` when the denominator vanishes. -/
theorem run_signcryptOracleProb_eq (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (KDF : F.Carrier d → BitString (msgLen n)) (H : F.Carrier d × List Bool → ZMod (F.order d))
    (yB : F.Carrier d) (hyB : yB ≠ 0) (xA : ℕ) (hxA : xA % F.order d ≠ 0) (msg : List Bool)
    (hmsg : msg.length = msgLen n) :
    (signcryptOracleProb F.toPrimeOrderGroupFamily v msgLen n d (F.encode d yB) xA msg).run
        (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))) =
      (fun k : ℕ =>
        let r := H ((k : ZMod (F.order d)) • yB, msg)
        if signcryptDen F.toPrimeOrderGroupFamily v d r.val xA = 0 then none
        else
          let c := match v with
            | .sdss1 => Protocols.Signcryption.signcrypt1
                (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF yB
                (xA : ZMod (F.order d)) (k : ZMod (F.order d)) (BitString.ofList (msgLen n) msg)
            | .sdss2 => Protocols.Signcryption.signcrypt2
                (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF yB
                (xA : ZMod (F.order d)) (k : ZMod (F.order d)) (BitString.ofList (msgLen n) msg)
          some (SigncryptCiphertext.mk (List.ofFn c.ct) c.r.val c.s.val)) <$>
        F.toPrimeOrderGroupFamily.sampleNonzeroExp n d := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hq2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hyBWord : F.encode d yB ≠ F.encode d 0 := fun h => hyB (F.encode_injective d h)
  have houter : ((F.encode d yB != F.encode d 0) && (xA % F.order d != 0)) = true := by
    simp [hyBWord, hxA]
  dsimp only [signcryptOracleProb]
  rw [ite_eq_left houter]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    PrimeOrderGroupFamily.sampleNonzeroExp, ProbComp.sampleModNat,
    ← bind_pure_comp, bind_assoc, pure_bind]
  refine congrArg (ProbComp.sampleBinaryNat _ >>= ·) (funext fun raw => ?_)
  set k := raw % (F.order d - 1) + 1
  have hklt : k < F.order d := by
    have := Nat.mod_lt raw (by omega : 0 < F.order d - 1)
    omega
  have hkMod : k % F.order d ≠ 0 := by
    rw [Nat.mod_eq_of_lt hklt]
    omega
  have hinner : ((F.encode d yB != F.encode d 0) && (xA % F.order d != 0) &&
      (k % F.order d != 0)) = true := by simp [hyBWord, hxA, hkMod]
  dsimp only [signcryptOracleWithNonce, Function.comp_def]
  rw [ite_eq_left hinner]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, map_pure, pure_bind, F.smul_encode, signcryptROAnswer,
    F.decode_encode, decodeHashQuery_eq_some_iff.mpr rfl,
    List.take_of_length_le (by simp : (List.ofFn (KDF _)).length ≤ msgLen n),
    List.take_of_length_le (length_encNat_mono (ZMod.val_lt _).le), ofBits_encNat,
    signcryptWithCoinsDet, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hmsgFn : List.ofFn (BitString.ofList (msgLen n) msg) = msg := BitString.ofFn_ofList hmsg
  have hct : BitString.listXor (msgLen n) [msg, List.ofFn (KDF ((k : ZMod (F.order d)) • yB))] =
      List.ofFn (BitString.ofList (msgLen n) msg + KDF ((k : ZMod (F.order d)) • yB)) := by
    rw [BitString.listXor_pair, BitString.ofList_ofFn]
  by_cases hden : signcryptDen F.toPrimeOrderGroupFamily v d
      (H ((k : ZMod (F.order d)) • yB, msg)).val xA = 0
  · simp [hden]
  · have hdet : ((xA % F.order d != 0) && (k % F.order d != 0) &&
        (signcryptDen F.toPrimeOrderGroupFamily v d
          (H ((k : ZMod (F.order d)) • yB, msg)).val xA != 0)) = true := by
      simp [hxA, hkMod, hden]
    simp only [hden, ↓reduceIte, hdet]
    cases v
    · have hsVal := congrArg ZMod.val (signcryptScalar_cast_eq F.toPrimeOrderGroupFamily .sdss1 d k
        (H ((k : ZMod (F.order d)) • yB, msg)).val xA)
      simp only [ZMod.val_natCast_of_lt (signcryptScalar_lt _ _ _ _ _ _),
        ZMod.natCast_zmod_val] at hsVal
      simp only [Protocols.Signcryption.signcrypt1, hmsgFn, hct, hsVal]
    · have hsVal := congrArg ZMod.val (signcryptScalar_cast_eq F.toPrimeOrderGroupFamily .sdss2 d k
        (H ((k : ZMod (F.order d)) • yB, msg)).val xA)
      simp only [ZMod.val_natCast_of_lt (signcryptScalar_lt _ _ _ _ _ _),
        ZMod.natCast_zmod_val] at hsVal
      simp only [Protocols.Signcryption.signcrypt2, hmsgFn, hct, hsVal]

/-- Unsigncryption unconditionally rejects ciphertexts with a non-canonical or identity sender key
(`F.isElem (d, yAWord) = false` or `yAWord = F.encode d 0`), zero recipient key
(`xB % F.order d = 0`), `c.s = 0`, `c.r = 0` in `SDSS2`, mismatched ciphertext length
`c.ct.length ≠ msgLen n`, or non-canonical scalars (`F.order d ≤ c.r` or `F.order d ≤ c.s`). -/
theorem run_unsigncryptOracle_reject (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (oracle : SigncryptOp × List Bool → ProbComp (List Bool))
    (yAWord : List Bool) (xB : ℕ) (c : SigncryptCiphertext)
    (hrej : F.isElem (d, yAWord) = false ∨ yAWord = F.encode d 0 ∨
      xB % F.order d = 0 ∨ c.s = 0 ∨ (v = .sdss2 ∧ c.r = 0) ∨
      c.ct.length ≠ msgLen n ∨ F.order d ≤ c.r ∨ F.order d ≤ c.s) :
    (unsigncryptOracle F v msgLen n d yAWord xB c).run oracle = (pure none : ProbComp _) := by
  have hcond : (F.isElem (d, yAWord) && (yAWord != F.encode d 0) && (xB % F.order d != 0) &&
      decide (c.r < F.order d) && decide (c.s < F.order d) &&
      (c.s != 0) && ((v == .sdss1) || (c.r != 0)) && (c.ct.length == msgLen n)) = false := by
    rcases hrej with hyA | hyA0 | hxB0 | hs | ⟨hv, hr⟩ | hlen | hrge | hsge
    · simp [hyA]
    · simp [hyA0]
    · simp [hxB0]
    · simp [hs]
    · subst hv; simp [hr]
    · simp [hlen]
    · simp [Nat.not_lt.mpr hrge]
    · simp [Nat.not_lt.mpr hsge]
  dsimp only [unsigncryptOracle]
  rw [ite_eq_right (by simpa [Bool.false_eq_true] using hcond)]
  rfl

/-- Running `unsigncryptOracle` against `signcryptROAnswer` on a non-identity encoded `yA`,
nonzero recipient secret `xB % F.order d ≠ 0`, and a ciphertext of length `msgLen n` with
canonical scalars `c.r < F.order d` and `c.s < F.order d` agrees with
`Protocols.Signcryption.{unsigncrypt1,unsigncrypt2}`. -/
theorem run_unsigncryptOracle_eq (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (KDF : F.Carrier d → BitString (msgLen n)) (H : F.Carrier d × List Bool → ZMod (F.order d))
    (yA : F.Carrier d) (hyA : yA ≠ 0) (xB : ℕ) (hxB : xB % F.order d ≠ 0)
    (c : SigncryptCiphertext) (hcl : c.ct.length = msgLen n)
    (hrlt : c.r < F.order d) (hslt : c.s < F.order d) :
    (unsigncryptOracle F v msgLen n d (F.encode d yA) xB c).run
        (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))) =
      pure ((match v with
        | .sdss1 => Protocols.Signcryption.unsigncrypt1
            (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF (F.generator d) yA
            (xB : ZMod (F.order d))
            ⟨BitString.ofList (msgLen n) c.ct, (c.r : ZMod (F.order d)), (c.s : ZMod (F.order d))⟩
        | .sdss2 => Protocols.Signcryption.unsigncrypt2
            (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF (F.generator d) yA
            (xB : ZMod (F.order d))
            ⟨BitString.ofList (msgLen n) c.ct, (c.r : ZMod (F.order d)), (c.s : ZMod (F.order d))⟩
        ).map List.ofFn) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  by_cases hs0 : c.s = 0
  · rw [run_unsigncryptOracle_reject F v msgLen n d _ _ xB c
      (Or.inr (Or.inr (Or.inr (Or.inl hs0))))]
    cases v <;> simp [Protocols.Signcryption.unsigncrypt1_of_s_eq_zero,
      Protocols.Signcryption.unsigncrypt2_of_s_eq_zero, hs0]
  by_cases hr20 : v = .sdss2 ∧ c.r = 0
  · rw [run_unsigncryptOracle_reject F v msgLen n d _ _ xB c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr20)))))]
    rcases hr20 with ⟨rfl, hr0⟩
    simp [Protocols.Signcryption.unsigncrypt2_of_r_eq_zero, hr0]
  have hr0 : v = .sdss1 ∨ c.r ≠ 0 := by cases v <;> simp_all
  have hyAWord : F.encode d yA ≠ F.encode d 0 := fun h => hyA (F.encode_injective d h)
  have hguard : (F.isElem (d, F.encode d yA) && (F.encode d yA != F.encode d 0) &&
      (xB % F.order d != 0) && decide (c.r < F.order d) &&
      decide (c.s < F.order d) && (c.s != 0) && ((v == .sdss1) || (c.r != 0)) &&
      (c.ct.length == msgLen n)) = true := by
    cases v <;> simp_all [F.isElem_encode]
  have hsNe : (c.s : ZMod (F.order d)) ≠ 0 := fun h =>
    hs0 (by simpa [ZMod.val_natCast_of_lt hslt] using congrArg ZMod.val h)
  have hrNe : v = .sdss1 ∨ (c.r : ZMod (F.order d)) ≠ 0 := hr0.imp id fun h hz =>
    h (by simpa [ZMod.val_natCast_of_lt hrlt] using congrArg ZMod.val hz)
  let K' : F.Carrier d := match v with
    | .sdss1 => Protocols.Signcryption.recoverKey1 (F.generator d) yA (xB : ZMod (F.order d))
        (c.r : ZMod (F.order d)) (c.s : ZMod (F.order d))
    | .sdss2 => Protocols.Signcryption.recoverKey2 (F.generator d) yA (xB : ZMod (F.order d))
        (c.r : ZMod (F.order d)) (c.s : ZMod (F.order d))
  have hK' : recoverKeyWord F.toPrimeOrderGroupFamily v d (F.encode d yA) xB c.r c.s =
      F.encode d K' := by
    cases v <;> simp [recoverKeyWord, K', Protocols.Signcryption.recoverKey1,
      Protocols.Signcryption.recoverKey2, F.smul_encode, F.add_encode]
  let m' := BitString.ofList (msgLen n) c.ct - KDF K'
  have hm' : BitString.listXor (msgLen n) [c.ct, List.ofFn (KDF K')] = List.ofFn m' := by
    rw [← BitString.ofFn_ofList (BitString.length_listXor (msgLen n) _)]
    exact congrArg List.ofFn (by
      rw [BitString.ofList_listXor_pair, BitString.ofList_ofFn, ← BitString.sub_eq_add])
  dsimp only [unsigncryptOracle]
  rw [ite_eq_left hguard]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query, hK',
    signcryptROAnswer, F.decode_encode,
    List.take_of_length_le (by simp : (List.ofFn (KDF K')).length ≤ msgLen n),
    bind_pure_comp, map_pure, hm', decodeHashQuery_eq_some_iff.mpr rfl,
    List.take_of_length_le (length_encNat_mono (ZMod.val_lt _).le), ofBits_encNat]
  have hmodEq : ((H (K', List.ofFn m')).val % F.order d == c.r) =
      decide (H (K', List.ofFn m') = (c.r : ZMod (F.order d))) := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [← ZMod.natCast_zmod_val (H (K', List.ofFn m')), h],
      fun h => by rw [h, ZMod.val_natCast_of_lt hrlt]⟩
  cases v
  · simp only [Protocols.Signcryption.unsigncrypt1, K'] at hmodEq ⊢
    by_cases heq : H (K', List.ofFn m') = (c.r : ZMod (F.order d)) <;>
      simp [K', hsNe, heq, hmodEq, m', Nat.mod_eq_of_lt hrlt]
  · rcases hrNe with h | hrNe
    · cases h
    · simp only [Protocols.Signcryption.unsigncrypt2, K'] at hmodEq ⊢
      by_cases heq : H (K', List.ofFn m') = (c.r : ZMod (F.order d)) <;>
        simp [K', hsNe, hrNe, heq, hmodEq, m', Nat.mod_eq_of_lt hrlt]

/-- Support-level unsigncryption completeness: every `some c` emitted by `signcryptOracleProb` on
a `msgLen n`-bit message (with nonzero hash `r` for `SDSS2`) unsigncrypts back to `some msg`,
with nonzero keys, nonce, and signature scalar guaranteed automatically by `signcryptOracleProb`. -/
theorem run_unsigncryptOracle_signcryptOracleProb (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (KDF : F.Carrier d → BitString (msgLen n)) (H : F.Carrier d × List Bool → ZMod (F.order d))
    (xA xB : ℕ) (msg : List Bool) (hmsg : msg.length = msgLen n)
    {c : SigncryptCiphertext}
    (hc : some c ∈ (ProbComp.eval ((signcryptOracleProb F.toPrimeOrderGroupFamily v msgLen n d
      (F.encode d ((xB : ZMod (F.order d)) • F.generator d)) xA msg).run
      (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))))).support)
    (hr0 : v = .sdss1 ∨ c.r ≠ 0) :
    (unsigncryptOracle F v msgLen n d (F.encode d ((xA : ZMod (F.order d)) • F.generator d))
      xB c).run (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))) =
      pure (some msg) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let ro : SigncryptOp × List Bool → ProbComp (List Bool) :=
    fun req => pure (signcryptROAnswer F d KDF H req)
  have hyB : (xB : ZMod (F.order d)) • F.generator d ≠ 0 := fun h0 => by
    have hrej := run_signcryptOracleProb_reject F.toPrimeOrderGroupFamily v msgLen n d ro
      (F.encode d ((xB : ZMod (F.order d)) • F.generator d)) msg xA (Or.inl (by rw [h0]))
    rw [hrej, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    cases hc
  have hxA : xA % F.order d ≠ 0 := fun h0 => by
    have hrej := run_signcryptOracleProb_reject F.toPrimeOrderGroupFamily v msgLen n d ro
      (F.encode d ((xB : ZMod (F.order d)) • F.generator d)) msg xA (Or.inr h0)
    rw [hrej, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    cases hc
  have hxB : xB % F.order d ≠ 0 := fun h0 => hyB (by
    rw [(ZMod.natCast_eq_zero_iff xB (F.order d)).mpr (Nat.dvd_of_mod_eq_zero h0), zero_smul])
  have hyA : (xA : ZMod (F.order d)) • F.generator d ≠ 0 := fun h0 => hxA (Nat.mod_eq_zero_of_dvd
    ((ZMod.natCast_eq_zero_iff xA (F.order d)).mp
      (F.smul_generator_injective d (by simpa using h0))))
  have hs0 : c.s ≠ 0 := (run_signcryptOracleProb_s_pos F.toPrimeOrderGroupFamily v msgLen n d ro
    _ msg xA hc).1.ne'
  rw [run_signcryptOracleProb_eq F v msgLen n d KDF H _ hyB xA hxA msg hmsg,
    ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨k, _, hceq⟩ := hc
  dsimp only at hceq
  split_ifs at hceq with hden0
  simp only [Option.some.injEq] at hceq
  subst hceq
  have hmsgFn : List.ofFn (BitString.ofList (msgLen n) msg) = msg := BitString.ofFn_ofList hmsg
  have hprotEq : ∀ prot : Protocols.Signcryption.Ciphertext (BitString (msgLen n)) (F.order d),
      (⟨BitString.ofList (msgLen n) (List.ofFn prot.ct),
        ((prot.r.val : ℕ) : ZMod (F.order d)),
        ((prot.s.val : ℕ) : ZMod (F.order d))⟩ :
        Protocols.Signcryption.Ciphertext (BitString (msgLen n)) (F.order d)) = prot :=
    fun prot => by ext <;> simp [BitString.ofList_ofFn]
  set f := fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)
  let protOf : Variant → Protocols.Signcryption.Ciphertext (BitString (msgLen n)) (F.order d)
    | .sdss1 => Protocols.Signcryption.signcrypt1 f KDF
        ((xB : ZMod (F.order d)) • F.generator d) (xA : ZMod (F.order d)) (k : ZMod (F.order d))
        (BitString.ofList (msgLen n) msg)
    | .sdss2 => Protocols.Signcryption.signcrypt2 f KDF
        ((xB : ZMod (F.order d)) • F.generator d) (xA : ZMod (F.order d)) (k : ZMod (F.order d))
        (BitString.ofList (msgLen n) msg)
  cases v
  · rw [run_unsigncryptOracle_eq F .sdss1 msgLen n d KDF H _ hyA xB hxB _ List.length_ofFn
      (ZMod.val_lt _) (ZMod.val_lt _), hprotEq (protOf .sdss1)]
    have hsNe : (protOf .sdss1).s ≠ 0 := fun h => hs0 (by simp [protOf, h])
    rw [Protocols.Signcryption.unsigncrypt1_signcrypt1 f KDF (F.generator d) _ _ _ _
      (fun hk => hsNe (by simp [protOf, Protocols.Signcryption.signcrypt1, hk]))
      (fun hd => hsNe (by simp [protOf, Protocols.Signcryption.signcrypt1, hd]))]
    simp [hmsgFn]
  · rw [run_unsigncryptOracle_eq F .sdss2 msgLen n d KDF H _ hyA xB hxB _ List.length_ofFn
      (ZMod.val_lt _) (ZMod.val_lt _), hprotEq (protOf .sdss2)]
    have hsNe : (protOf .sdss2).s ≠ 0 := fun h => hs0 (by simp [protOf, h])
    rw [Protocols.Signcryption.unsigncrypt2_signcrypt2 f KDF (F.generator d) _ _ _ _
      (fun hk => hsNe (by simp [protOf, Protocols.Signcryption.signcrypt2, hk]))
      (fun hr => (hr0.resolve_left (by decide)) (by
        simp [Protocols.Signcryption.signcrypt2, hr]))
      (fun hd => hsNe (by simp [protOf, Protocols.Signcryption.signcrypt2, hd]))]
    simp [hmsgFn]

end Cslib.Crypto.Signcryption
