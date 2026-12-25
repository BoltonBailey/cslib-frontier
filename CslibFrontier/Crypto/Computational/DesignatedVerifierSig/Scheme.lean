/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Protocols.DesignatedVerifierSig
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational word-level designated-verifier signatures in the ROM

This module supplies the word-level algorithms, `enc_structure` encodings, total decoders,
uniform strict-PPT certificates, correctness proofs, and interactive shared-ROM non-transferability
for the compact four-scalar Fiat–Shamir Schnorr OR-proof designated-verifier signature (DVS) scheme
defined algebraically in `CslibFrontier.Crypto.Protocols.DesignatedVerifierSig`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.DVSPublicKey`, `DVSSecretKey`, `DVSSigWord`, `DVSHashQuery`:
  word-level DVS key, signature, and random-oracle query structures with `enc_structure`
  encodings (`encDVSPublicKey`, `encDVSSecretKey`, `encDVSSigWord`, `encDVSHashQuery`) and total
  polynomial-time decoders (`dvsPKDecoder`, `dvsSKDecoder`, `dvsSigWordDecoder`).
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsNativeKeyGen`, `dvsIdealKeyGen`: fair-coin `sampleExp`
  and ideal uniform key generators producing
  `(encDVSPublicKey ⟨F.encDesc d, pkS, pkV⟩, encDVSSecretKey ...)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsROMSign`, `dvsROMSimSign`, `dvsSigWordValid`,
  `dvsVerifyBits`, `dvsSignIdeal`, `dvsSimSignIdeal`: native signing (using `skS`),
  designated-verifier simulation (using `skV`), canonical signature-word validation, pure
  verification arithmetic, and ideal signing/simulation oracle programs against a shared
  `BitString w`-valued random oracle on `encDVSHashQuery`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dvsPublicKeyValid`, `dvsROMVerify`,
  `dvsVerifyIdeal`, `dvsEncodedROMScheme`, `dvsNativeROMScheme`: canonical public-key validation
  (enforcing canonical framing, `pk.descWord == F.encDesc d`, and `F.isElem` subgroup checks on
  `pkSWord` and `pkVWord`), hardened ROM verification, and `ROMSignature.Scheme` realizations.
* `Cslib.Crypto.PrimeOrderGroupFamily.DVSCommitWord`, `dvsHashPoint`, `dvsWordSigma`,
  `dvsIdealWitnessKeyGen`, `dvsWordROMScheme`, `dvsSimulateWords`, `dvsWordSimulate`,
  `dvsSampledSimulate`, `dvsDecodedForger`: word-level Sigma protocol, Fiat-Shamir ROM realization,
  witness-free simulators, and decoded forger adapter for the EUF-CMA reduction.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dvsNativeKeyGen`,
  `isOraclePPTOn_dvsROMSign`, `isOraclePPTOn_dvsROMSimSign`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_dvsROMVerify`:
  uniform strict-PPT certificates for all algorithms.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dvsNativeROMScheme_correct`,
  `dvsROMSimSign_correct`:
  completeness of both honest signing and verifier simulation under `dvsROMVerify`, proved via
  `DesignatedVerifierSig.verify_sign`, `DesignatedVerifierSig.verify_simSign`, and
  `DecodablePrimeOrderGroupFamily.isElem_encode`.
* `Cslib.Crypto.PrimeOrderGroupFamily.runWith_dvsSign_ideal_eq_simSign_ideal`: exact interactive
  shared-ROM non-transferability for ideal uniform randomness (`signDist_eq_simSignDist` lifted
  to arbitrary starting random-oracle caches).
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_runWith_dvsROMSign_dvsROMSimSign`: statistical
  interactive non-transferability of the fair-coin `dvsROMSign` and `dvsROMSimSign` within
  statistical distance `6 / 2 ^ n` per query across any stateful oracle reply handler.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsWordSigma_specialHVZK`,
  `dvsWordSigma_commit_map_fst_le`, `closeTo_simulateConversation_dvsSampledSimulate`,
  `callBounded_dvsDecodedForger`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eufCmaGame_dvsEncoded_eq_wordROMScheme`: special
  HVZK, commitment unpredictability, sampled-simulator closeness, and exact game equivalence for
  `dvsWordSigma`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 8.10.2, 10.5, 19.2, and 19.6.1.
* [R. Cramer, I. Damgård, B. Schoenmakers, *Proofs of Partial Knowledge and Simplified Design
  of Witness Hiding Protocols*][CramerDamgardSchoenmakers1994].
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.ROMSignature
  Protocols.DesignatedVerifierSig Interactive
open scoped ENNReal NNReal

/-! ### 1. Word structures, `enc_structure` encodings, and total decoders -/

/-- Word-level DVS public key `(descWord, pkSWord, pkVWord)` carrying the encoded public group
parameters `F.encDesc d` alongside the signer and designated-verifier public keys. -/
@[ext] structure DVSPublicKey where
  /-- Encoded public group parameters `F.encDesc d`. -/
  descWord : List Bool
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool

/-- Encoding of `DVSPublicKey` as framed `(descWord, pkSWord, pkVWord)`. -/
enc_structure encDVSPublicKey : DVSPublicKey where
  descWord : encBits, pkSWord : encBits, pkVWord : encBits

/-- Word-level DVS signing secret key `(skSWord, pkSWord, pkVWord)`. -/
@[ext] structure DVSSecretKey where
  /-- Binary-encoded signer secret scalar `skS`. -/
  skSWord : List Bool
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool

/-- Encoding of `DVSSecretKey` as framed `(skSWord, pkSWord, pkVWord)`. -/
enc_structure encDVSSecretKey : DVSSecretKey where
  skSWord : encBits, pkSWord : encBits, pkVWord : encBits

/-- Word-level compact DVS signature `(c1Word, s1Word, c2Word, s2Word)`. -/
@[ext] structure DVSSigWord where
  /-- Binary-encoded signer-branch challenge share `c₁`. -/
  c1Word : List Bool
  /-- Binary-encoded signer-branch response `s₁`. -/
  s1Word : List Bool
  /-- Binary-encoded verifier-branch challenge share `c₂`. -/
  c2Word : List Bool
  /-- Binary-encoded verifier-branch response `s₂`. -/
  s2Word : List Bool

/-- Encoding of `DVSSigWord` as framed `(c1Word, s1Word, c2Word, s2Word)`. -/
enc_structure encDVSSigWord : DVSSigWord where
  c1Word : encBits, s1Word : encBits, c2Word : encBits, s2Word : encBits

/-- Random-oracle query payload `(descWord, pkSWord, pkVWord, r1Word, r2Word, message)` binding
the encoded public group parameters `F.encDesc d` alongside the public keys, commitments, and
message. -/
@[ext] structure DVSHashQuery where
  /-- Encoded public group parameters `F.encDesc d`. -/
  descWord : List Bool
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool
  /-- Encoded signer-branch commitment `R₁`. -/
  r1Word : List Bool
  /-- Encoded verifier-branch commitment `R₂`. -/
  r2Word : List Bool
  /-- Signed message word `m`. -/
  message : List Bool

/-- Encoding of `DVSHashQuery` as framed
`(descWord, pkSWord, pkVWord, r1Word, r2Word, message)`. -/
enc_structure encDVSHashQuery : DVSHashQuery where
  descWord : encBits, pkSWord : encBits, pkVWord : encBits, r1Word : encBits, r2Word : encBits,
  message : encBits

/-- Total polynomial-time decoder for `encDVSPublicKey`. -/
def dvsPKDecoder : Decoder encDVSPublicKey :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun (desc, pkS, pkV) => ⟨desc, pkS, pkV⟩)
    (fun pk => (pk.descWord, pk.pkSWord, pk.pkVWord))
    (fun ⟨_, _, _⟩ => rfl)
    (fun ⟨_, _, _⟩ => rfl)

/-- Total polynomial-time decoder for `encDVSSecretKey`. -/
def dvsSKDecoder : Decoder encDVSSecretKey :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun (skS, pkS, pkV) => ⟨skS, pkS, pkV⟩)
    (fun sk => (sk.skSWord, sk.pkSWord, sk.pkVWord))
    (fun ⟨_, _, _⟩ => rfl)
    (fun ⟨_, _, _⟩ => rfl)

/-- Total polynomial-time decoder for `encDVSSigWord`. -/
def dvsSigWordDecoder : Decoder encDVSSigWord :=
  (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).map
    (fun (c1, s1, c2, s2) => ⟨c1, s1, c2, s2⟩)
    (fun sw => (sw.c1Word, sw.s1Word, sw.c2Word, sw.s2Word))
    (fun ⟨_, _, _, _⟩ => rfl)
    (fun ⟨_, _, _, _⟩ => rfl)

section PolyDecoders

/-- Decoding a polynomial-time-computable bitstring with `dvsPKDecoder` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dvsPKDecode {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => dvsPKDecoder.decode (w a)) enc encDVSPublicKey :=
  dvsPKDecoder.computableInPolyTime.comp hw

/-- Decoding a polynomial-time-computable bitstring with `dvsSKDecoder` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dvsSKDecode {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => dvsSKDecoder.decode (w a)) enc encDVSSecretKey :=
  dvsSKDecoder.computableInPolyTime.comp hw

/-- Decoding a polynomial-time-computable bitstring with `dvsSigWordDecoder` runs in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_dvsSigWordDecode {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => dvsSigWordDecoder.decode (w a)) enc encDVSSigWord :=
  dvsSigWordDecoder.computableInPolyTime.comp hw

end PolyDecoders

/-! ### 2. Bridges to algebraic `DesignatedVerifierSig` -/

/-- Interpret a `DVSSigWord` as an algebraic `DVSSig q` modulo `q`. -/
@[expose] def dvsSigOfWords (q : ℕ) (w : DVSSigWord) : DVSSig q :=
  ⟨ofBits w.c1Word, ofBits w.s1Word, ofBits w.c2Word, ofBits w.s2Word⟩

variable (F : PrimeOrderGroupFamily)

/-- Word-level recovery of the commitment pair `(R₁, R₂)` from `(pkSWord, pkVWord)` and
`DVSSigWord`: `(s₁ • g - c₁ • pkS, s₂ • g - c₂ • pkV)`. -/
def dvsCommitWords (d : F.Desc) (pkSWord pkVWord : List Bool) (w : DVSSigWord) :
    List Bool × List Bool :=
  (F.schnorrRecoverCommitBits (d, pkSWord, w.c1Word, w.s1Word),
   F.schnorrRecoverCommitBits (d, pkVWord, w.c2Word, w.s2Word))

/-- Word-level commitment recovery is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dvsCommitWords {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pkS pkV : α → List Bool} {w : α → DVSSigWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpkS : ComputableInPolyTime pkS enc encBits)
    (hpkV : ComputableInPolyTime pkV enc encBits)
    (hw : ComputableInPolyTime w enc encDVSSigWord) :
    ComputableInPolyTime (fun a => F.dvsCommitWords (d a) (pkS a) (pkV a) (w a))
      enc (encProd encBits encBits) := by
  unfold dvsCommitWords
  fun_prop

/-- On canonical public keys, `dvsCommitWords` equals the encodings of
`DesignatedVerifierSig.commitOfSig (F.generator d) pkS pkV (dvsSigOfWords (F.order d) w)`. -/
@[simp] theorem dvsCommitWords_encode (d : F.Desc) (pkS pkV : F.Carrier d) (w : DVSSigWord) :
    F.dvsCommitWords d (F.encode d pkS) (F.encode d pkV) w =
      let c := commitOfSig (F.generator d) pkS pkV (dvsSigOfWords (F.order d) w)
      (F.encode d c.R₁, F.encode d c.R₂) := by
  simp [dvsCommitWords, commitOfSig, dvsSigOfWords]

/-! ### 3. Key generation, signing, verifier simulation, and verification -/

/-- Fair-coin DVS key generation at parameter `n` and description `d`: draws `skS, skV` via
`F.sampleExp n d`, normalizes modulo `q`, and returns `(encDVSPublicKey, encDVSSecretKey)` with
`F.encDesc d` embedded in `DVSPublicKey.descWord`. -/
noncomputable def dvsNativeKeyGen (n : ℕ) (d : F.Desc) : ProbComp (List Bool × List Bool) := do
  let skS ← F.sampleExp n d
  let skV ← F.sampleExp n d
  let skS' := (skS % F.order d).bits
  let skV' := (skV % F.order d).bits
  let pkS := F.schnorrCommitBits (d, skS')
  let pkV := F.schnorrCommitBits (d, skV')
  return (encDVSPublicKey ⟨F.encDesc d, pkS, pkV⟩, encDVSSecretKey ⟨skS', pkS, pkV⟩)

/-- Ideal uniform DVS key generation for description `d`: samples uniform `(skS, skV) : (ZMod q)²`
and outputs the encoded `(pkWord, skWord)` pair with `F.encDesc d` embedded in
`DVSPublicKey.descWord`. -/
@[expose] noncomputable def dvsIdealKeyGen (d : F.Desc) : PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun skV =>
      let pkS := F.encode d (skS • F.generator d)
      let pkV := F.encode d (skV • F.generator d)
      (encDVSPublicKey ⟨F.encDesc d, pkS, pkV⟩, encDVSSecretKey ⟨F.encScalar d skS, pkS, pkV⟩)

/-- Output distribution of `dvsNativeKeyGen` in terms of `F.sampleExp n d`. -/
theorem eval_dvsNativeKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.dvsNativeKeyGen n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun skS =>
        ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun skV =>
          let pkS := F.encode d (skS • F.generator d)
          let pkV := F.encode d (skV • F.generator d)
          (encDVSPublicKey ⟨F.encDesc d, pkS, pkV⟩,
            encDVSSecretKey ⟨F.encScalar d skS, pkS, pkV⟩) := by
  have hbits (k : ℕ) : (k % F.order d).bits = F.encScalar d (k : ZMod (F.order d)) := by
    simp [encScalar, ZMod.val_natCast]
  simp only [dvsNativeKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.map_comp,
    Function.comp_def, hbits, schnorrCommitBits_encScalar]
  refine congrArg (PMF.bind _) (funext fun skS => ?_)
  rw [← PMF.bind_pure_comp]
  rfl

/-- Every public key emitted by `dvsNativeKeyGen n d` embeds `F.encDesc d` in `descWord`. -/
theorem descWord_of_mem_support_dvsNativeKeyGen {n : ℕ} {d : F.Desc}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.dvsNativeKeyGen n d)).support) :
    (dvsPKDecoder.decode keys.1).descWord = F.encDesc d := by
  rw [eval_dvsNativeKeyGen] at hkeys
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hkeys
  rcases hkeys with ⟨_, _, _, _, rfl⟩
  rw [dvsPKDecoder.decode_enc]

/-- `dvsNativeKeyGen n d` is within statistical distance `2 / 2 ^ n` of `dvsIdealKeyGen d`. -/
theorem closeTo_dvsNativeKeyGen (n : ℕ) (d : F.Desc) :
    CloseTo (F.dvsIdealKeyGen d) (ProbComp.eval (F.dvsNativeKeyGen n d)) (2 / 2 ^ n : ℝ≥0) := by
  rw [dvsIdealKeyGen, eval_dvsNativeKeyGen]
  have h1 := F.closeTo_uniform_sampleExp n d
  have h2 : ∀ skS : ZMod (F.order d), CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun skV =>
        (encDVSPublicKey ⟨F.encDesc d, F.encode d (skS • F.generator d),
            F.encode d (skV • F.generator d)⟩,
          encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
            F.encode d (skV • F.generator d)⟩))
      (((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun skV =>
        (encDVSPublicKey ⟨F.encDesc d, F.encode d (skS • F.generator d),
            F.encode d (skV • F.generator d)⟩,
          encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
            F.encode d (skV • F.generator d)⟩))
      (1 / 2 ^ n : ℝ≥0) := fun skS => h1.map _
  have h12 := h1.bind (δ := (1 / 2 ^ n : ℝ≥0)) fun skS _ => h2 skS
  have hsum : (1 / 2 ^ n : ℝ≥0) + 1 / 2 ^ n = 2 / 2 ^ n := by
    rw [← add_div, one_add_one_eq_two]
  simpa only [← ENNReal.coe_add, hsum] using h12

/-- **DVS key generation is uniform strict PPT** in `(n, d)`. -/
theorem isPPTOn_dvsNativeKeyGen :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun input => F.dvsNativeKeyGen input.1 input.2) := by
  ppt [dvsNativeKeyGen]

/-- Deterministic word arithmetic for real DVS signing given `(d, sk, rand, roOut)`. -/
@[expose] def dvsSignWords (d : F.Desc) (sk : DVSSecretKey) (rand : Rand (F.order d))
    (roOut : List Bool) : List Bool :=
  let cSim' := F.encScalar d rand.cSim
  let sSim' := F.encScalar d rand.sSim
  let r' := F.encScalar d rand.r
  let c1 := (subModNat (F.order d) (ofBits roOut) rand.cSim.val).bits
  let s1 := F.schnorrRespondBits (d, sk.skSWord, r', c1)
  encDVSSigWord ⟨c1, s1, cSim', sSim'⟩

/-- Word arithmetic for designated-verifier simulation given `(d, skV, rand, roOut)`. -/
@[expose] def dvsSimSignWords (d : F.Desc) (skVWord : List Bool) (rand : Rand (F.order d))
    (roOut : List Bool) : List Bool :=
  let cSim' := F.encScalar d rand.cSim
  let sSim' := F.encScalar d rand.sSim
  let r' := F.encScalar d rand.r
  let c2 := (subModNat (F.order d) (ofBits roOut) rand.cSim.val).bits
  let s2 := F.schnorrRespondBits (d, skVWord, r', c2)
  encDVSSigWord ⟨cSim', sSim', c2, s2⟩

/-- On canonical keys `skS, pkS = skS • g, pkV`, `dvsSignWords` decodes to
`DesignatedVerifierSig.sign`. -/
private theorem dvsSigOfWords_dvsSignWords (d : F.Desc) (skS : ZMod (F.order d))
    (pkV : F.Carrier d) {pkSWord pkVWord : List Bool} (msg : List Bool) (rand : Rand (F.order d))
    (roOut : List Bool) :
    dvsSigOfWords (F.order d)
        (dvsSigWordDecoder.decode (F.dvsSignWords d ⟨F.encScalar d skS, pkSWord, pkVWord⟩
          rand roOut)) =
      sign (F.generator d) (fun _ _ _ _ _ => (ofBits roOut : ZMod (F.order d)))
        skS pkV msg rand := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hsub : (subModNat (F.order d) (ofBits roOut) rand.cSim.val).bits =
      F.encScalar d ((ofBits roOut : ZMod (F.order d)) - rand.cSim) := by
    rw [subModNat_natCast]; rfl
  simp only [dvsSignWords, dvsSigWordDecoder.decode_enc, dvsSigOfWords, sign, hsub,
    schnorrRespondBits_encScalar]
  ext <;> simp [encScalar, ofBits_bits]

/-- On canonical verifier secret key `skV`, `dvsSimSignWords` decodes to
`DesignatedVerifierSig.simSign`. -/
private theorem dvsSigOfWords_dvsSimSignWords (d : F.Desc) (pkS : F.Carrier d)
    (skV : ZMod (F.order d)) (msg : List Bool) (rand : Rand (F.order d)) (roOut : List Bool) :
    dvsSigOfWords (F.order d)
        (dvsSigWordDecoder.decode (F.dvsSimSignWords d (F.encScalar d skV) rand roOut)) =
      simSign (F.generator d) (fun _ _ _ _ _ => (ofBits roOut : ZMod (F.order d)))
        pkS skV msg rand := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hsub : (subModNat (F.order d) (ofBits roOut) rand.cSim.val).bits =
      F.encScalar d ((ofBits roOut : ZMod (F.order d)) - rand.cSim) := by
    rw [subModNat_natCast]; rfl
  simp only [dvsSimSignWords, dvsSigWordDecoder.decode_enc, dvsSigOfWords, simSign, hsub,
    schnorrRespondBits_encScalar]
  ext <;> simp [encScalar, ofBits_bits]

private def dvsROMSignQuery (d : F.Desc) (pkS pkV msg : List Bool) (r cSim sSim : ℕ) :
    List Bool :=
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let r1 := F.schnorrCommitBits (d, r')
  let r2 := F.schnorrRecoverCommitBits (d, pkV, cSim', sSim')
  encDVSHashQuery ⟨F.encDesc d, pkS, pkV, r1, r2, msg⟩

@[local fun_prop]
private theorem computableInPolyTime_dvsROMSignQuery {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pkS pkV msg : α → List Bool} {r cSim sSim : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpkS : ComputableInPolyTime pkS enc encBits)
    (hpkV : ComputableInPolyTime pkV enc encBits)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (hr : ComputableInPolyTime r enc encNat)
    (hcSim : ComputableInPolyTime cSim enc encNat)
    (hsSim : ComputableInPolyTime sSim enc encNat) :
    ComputableInPolyTime (fun a => F.dvsROMSignQuery (d a) (pkS a) (pkV a) (msg a)
        (r a) (cSim a) (sSim a)) enc encBits := by
  have := hd.encoding_comp
  unfold dvsROMSignQuery
  fun_prop

private def dvsROMSimSignQuery (d : F.Desc) (pkS pkV msg : List Bool) (r cSim sSim : ℕ) :
    List Bool :=
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let r1 := F.schnorrRecoverCommitBits (d, pkS, cSim', sSim')
  let r2 := F.schnorrCommitBits (d, r')
  encDVSHashQuery ⟨F.encDesc d, pkS, pkV, r1, r2, msg⟩

@[local fun_prop]
private theorem computableInPolyTime_dvsROMSimSignQuery {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pkS pkV msg : α → List Bool} {r cSim sSim : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpkS : ComputableInPolyTime pkS enc encBits)
    (hpkV : ComputableInPolyTime pkV enc encBits)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (hr : ComputableInPolyTime r enc encNat)
    (hcSim : ComputableInPolyTime cSim enc encNat)
    (hsSim : ComputableInPolyTime sSim enc encNat) :
    ComputableInPolyTime (fun a => F.dvsROMSimSignQuery (d a) (pkS a) (pkV a) (msg a)
        (r a) (cSim a) (sSim a)) enc encBits := by
  have := hd.encoding_comp
  unfold dvsROMSimSignQuery
  fun_prop

private def dvsROMSigFinish (d : F.Desc) (skWord c : List Bool) (r cSim sSim : ℕ) : List Bool :=
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let c1 := (subModNat (F.order d) (ofBits c) (ofBits cSim')).bits
  let s1 := F.schnorrRespondBits (d, skWord, r', c1)
  encDVSSigWord ⟨c1, s1, cSim', sSim'⟩

@[local fun_prop]
private theorem computableInPolyTime_dvsROMSigFinish {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {skWord c : α → List Bool} {r cSim sSim : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsk : ComputableInPolyTime skWord enc encBits)
    (hc : ComputableInPolyTime c enc encBits)
    (hr : ComputableInPolyTime r enc encNat)
    (hcSim : ComputableInPolyTime cSim enc encNat)
    (hsSim : ComputableInPolyTime sSim enc encNat) :
    ComputableInPolyTime (fun a => F.dvsROMSigFinish (d a) (skWord a) (c a)
        (r a) (cSim a) (sSim a)) enc encBits := by
  unfold dvsROMSigFinish
  fun_prop

private def dvsROMSimFinish (d : F.Desc) (skVWord c : List Bool) (r cSim sSim : ℕ) : List Bool :=
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let c2 := (subModNat (F.order d) (ofBits c) (ofBits cSim')).bits
  let s2 := F.schnorrRespondBits (d, skVWord, r', c2)
  encDVSSigWord ⟨cSim', sSim', c2, s2⟩

@[local fun_prop]
private theorem computableInPolyTime_dvsROMSimFinish {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {skVWord c : α → List Bool} {r cSim sSim : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hskV : ComputableInPolyTime skVWord enc encBits)
    (hc : ComputableInPolyTime c enc encBits)
    (hr : ComputableInPolyTime r enc encNat)
    (hcSim : ComputableInPolyTime cSim enc encNat)
    (hsSim : ComputableInPolyTime sSim enc encNat) :
    ComputableInPolyTime (fun a => F.dvsROMSimFinish (d a) (skVWord a) (c a)
        (r a) (cSim a) (sSim a)) enc encBits := by
  unfold dvsROMSimFinish
  fun_prop

/-- Native DVS signing against the shared hash oracle (channel `()`). Reads at most `w` bits of
the oracle reply. -/
noncomputable def dvsROMSign (n : ℕ) (d : F.Desc) (w : ℕ) (skWord msg : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let sk := dvsSKDecoder.decode skWord
  let r ← ProbOracleComp.sample (F.sampleExp n d)
  let cSim ← ProbOracleComp.sample (F.sampleExp n d)
  let sSim ← ProbOracleComp.sample (F.sampleExp n d)
  let c ← List.take w <$>
    ProbOracleComp.query ((), F.dvsROMSignQuery d sk.pkSWord sk.pkVWord msg r cSim sSim)
  return F.dvsROMSigFinish d sk.skSWord c r cSim sSim

/-- Native designated-verifier simulation using `skVWord` and `pkWord` (without `skS`). -/
noncomputable def dvsROMSimSign (n : ℕ) (d : F.Desc) (w : ℕ) (skVWord pkWord msg : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let pk := dvsPKDecoder.decode pkWord
  let r ← ProbOracleComp.sample (F.sampleExp n d)
  let cSim ← ProbOracleComp.sample (F.sampleExp n d)
  let sSim ← ProbOracleComp.sample (F.sampleExp n d)
  let c ← List.take w <$>
    ProbOracleComp.query ((), F.dvsROMSimSignQuery d pk.pkSWord pk.pkVWord msg r cSim sSim)
  return F.dvsROMSimFinish d skVWord c r cSim sSim

/-- Boolean validity check for an encoded `DVSSigWord`: requires canonical wire framing
`encDVSSigWord sw == sigWord` and canonical reduced scalar encodings
`ofBits x < F.order d && (ofBits x).bits == x` for all four fields `sw.c1Word`, `sw.s1Word`,
`sw.c2Word`, and `sw.s2Word`. -/
@[expose] def dvsSigWordValid (d : F.Desc) (sigWord : List Bool) : Bool :=
  let sw := dvsSigWordDecoder.decode sigWord
  (encDVSSigWord sw == sigWord) &&
    (decide (ofBits sw.c1Word < F.order d) && ((ofBits sw.c1Word).bits == sw.c1Word)) &&
    (decide (ofBits sw.s1Word < F.order d) && ((ofBits sw.s1Word).bits == sw.s1Word)) &&
    (decide (ofBits sw.c2Word < F.order d) && ((ofBits sw.c2Word).bits == sw.c2Word)) &&
    (decide (ofBits sw.s2Word < F.order d) && ((ofBits sw.s2Word).bits == sw.s2Word))

/-- A framed `encDVSSigWord sw` satisfies `dvsSigWordValid` iff all four scalar fields satisfy
`ofBits x < F.order d` and `(ofBits x).bits == x`. -/
theorem dvsSigWordValid_encDVSSigWord (d : F.Desc) (sw : DVSSigWord) :
    F.dvsSigWordValid d (encDVSSigWord sw) =
      ((decide (ofBits sw.c1Word < F.order d) && ((ofBits sw.c1Word).bits == sw.c1Word)) &&
       (decide (ofBits sw.s1Word < F.order d) && ((ofBits sw.s1Word).bits == sw.s1Word)) &&
       (decide (ofBits sw.c2Word < F.order d) && ((ofBits sw.c2Word).bits == sw.c2Word)) &&
       (decide (ofBits sw.s2Word < F.order d) && ((ofBits sw.s2Word).bits == sw.s2Word))) := by
  simp only [dvsSigWordValid, dvsSigWordDecoder.decode_enc, beq_self_eq_true, Bool.true_and]

/-- Every signature word produced by `dvsSignWords` is canonically framed and scalar-reduced. -/
@[simp] theorem dvsSigWordValid_dvsSignWords (d : F.Desc) (sk : DVSSecretKey)
    (rand : Rand (F.order d)) (roOut : List Bool) :
    F.dvsSigWordValid d (F.dvsSignWords d sk rand roOut) = true := by
  have hpos := (F.prime_order d).pos
  rw [dvsSignWords, dvsSigWordValid_encDVSSigWord]
  simp [subModNat, schnorrRespondBits, encScalar, ofBits_bits, Nat.mod_lt _ hpos,
    rand.cSim.val_lt, rand.sSim.val_lt]

/-- Every signature word produced by `dvsSimSignWords` is canonically framed and scalar-reduced. -/
@[simp] theorem dvsSigWordValid_dvsSimSignWords (d : F.Desc) (skVWord : List Bool)
    (rand : Rand (F.order d)) (roOut : List Bool) :
    F.dvsSigWordValid d (F.dvsSimSignWords d skVWord rand roOut) = true := by
  have hpos := (F.prime_order d).pos
  rw [dvsSimSignWords, dvsSigWordValid_encDVSSigWord]
  simp [subModNat, schnorrRespondBits, encScalar, ofBits_bits, Nat.mod_lt _ hpos,
    rand.cSim.val_lt, rand.sSim.val_lt]

/-- `dvsSigWordValid` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dvsSigWordValid {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {sigWord : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsig : ComputableInPolyTime sigWord enc encBits) :
    ComputableInPolyTime (fun a => F.dvsSigWordValid (d a) (sigWord a)) enc encBool := by
  have : ComputableInPolyTime Nat.bits encNat encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have hswEnc : ComputableInPolyTime
      (fun a => encDVSSigWord (dvsSigWordDecoder.decode (sigWord a))) enc encBits :=
    (computableInPolyTime_dvsSigWordDecode hsig).encoding_comp
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hofBits {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
      ComputableInPolyTime (fun a => ofBits (f a)) enc encNat :=
    ComputableInPolyTime.bitsToNat.comp hf
  have hc1 := hofBits (f := fun a => (dvsSigWordDecoder.decode (sigWord a)).c1Word) (by fun_prop)
  have hs1 := hofBits (f := fun a => (dvsSigWordDecoder.decode (sigWord a)).s1Word) (by fun_prop)
  have hc2 := hofBits (f := fun a => (dvsSigWordDecoder.decode (sigWord a)).c2Word) (by fun_prop)
  have hs2 := hofBits (f := fun a => (dvsSigWordDecoder.decode (sigWord a)).s2Word) (by fun_prop)
  unfold dvsSigWordValid
  realize_ppt

/-- Pure word verification check after receiving the random-oracle challenge `roOut`: enforces
`dvsSigWordValid` (canonical wire framing and canonical reduced scalars `< F.order d`) and checks
`(c₁ + c₂) mod q = H(…) mod q`. -/
@[expose] def dvsVerifyBits (d : F.Desc) (sigWord roOut : List Bool) : Bool :=
  let sw := dvsSigWordDecoder.decode sigWord
  F.dvsSigWordValid d sigWord &&
    ((ofBits sw.c1Word + ofBits sw.c2Word) % F.order d == ofBits roOut % F.order d)

/-- `dvsVerifyBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dvsVerifyBits {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {sigWord roOut : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsig : ComputableInPolyTime sigWord enc encBits)
    (hro : ComputableInPolyTime roOut enc encBits) :
    ComputableInPolyTime (fun a => F.dvsVerifyBits (d a) (sigWord a) (roOut a)) enc encBool := by
  have hvalid : ComputableInPolyTime (fun a => F.dvsSigWordValid (d a) (sigWord a)) enc encBool :=
    F.computableInPolyTime_dvsSigWordValid hd hsig
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hc1 : ComputableInPolyTime (fun a => ofBits (dvsSigWordDecoder.decode (sigWord a)).c1Word)
      enc encNat := ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hc2 : ComputableInPolyTime (fun a => ofBits (dvsSigWordDecoder.decode (sigWord a)).c2Word)
      enc encNat := ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hro' : ComputableInPolyTime (fun a => ofBits (roOut a)) enc encNat :=
    ComputableInPolyTime.bitsToNat.comp hro
  unfold dvsVerifyBits
  realize_ppt

/-- `dvsROMSign` is uniformly strict oracle-PPT in `(n, d, w, skWord, msg)`. -/
theorem isOraclePPTOn_dvsROMSign :
    IsOraclePPTOn
      (encProd encUnary (encProd F.encDesc (encProd encUnary (encProd encBits encBits)))) encBits
      (fun (n, d, w, skWord, msg) => F.dvsROMSign n d w skWord msg) := by
  change IsOraclePPTOn _ _ (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool =>
    F.dvsROMSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  ppt [PrimeOrderGroupFamily.dvsROMSign]

/-- `dvsROMSimSign` is uniformly strict oracle-PPT in `(n, d, w, skVWord, pkWord, msg)`. -/
theorem isOraclePPTOn_dvsROMSimSign :
    IsOraclePPTOn
      (encProd encUnary (encProd F.encDesc
        (encProd encUnary (encProd encBits (encProd encBits encBits))))) encBits
      (fun (n, d, w, skVWord, pkWord, msg) =>
        F.dvsROMSimSign n d w skVWord pkWord msg) := by
  change IsOraclePPTOn _ _ (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool × List Bool =>
    F.dvsROMSimSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  ppt [PrimeOrderGroupFamily.dvsROMSimSign]

/-! ### 4. `ROMSignature.Scheme` realizations, completeness, and non-transferability -/

/-- Sample `Rand q` from three independent `F.sampleExp n d` draws modulo `F.order d`. -/
@[expose] noncomputable def dvsSampledRand (n : ℕ) (d : F.Desc) : PMF (Rand (F.order d)) :=
  ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun r =>
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun cSim =>
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun sSim =>
        ⟨r, cSim, sSim⟩

private theorem uniformOfFintype_rand_eq {q : ℕ} [NeZero q] :
    PMF.uniformOfFintype (Rand q) =
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).bind fun cSim =>
          (PMF.uniformOfFintype (ZMod q)).map fun sSim => ⟨r, cSim, sSim⟩ := by
  let e : ZMod q × ZMod q × ZMod q ≃ Rand q :=
    { toFun := fun (r, cSim, sSim) => ⟨r, cSim, sSim⟩
      invFun := fun r => (r.r, r.cSim, r.sSim)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  relabel_uniform e

/-- `dvsSampledRand n d` is within statistical distance `3 / 2 ^ n` of uniform `Rand q`. -/
theorem closeTo_dvsSampledRand (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (Rand (F.order d))) (F.dvsSampledRand n d)
      (3 / 2 ^ n : ℝ≥0) := by
  rw [uniformOfFintype_rand_eq, dvsSampledRand]
  have h1 := F.closeTo_uniform_sampleExp n d
  simpa only [← ENNReal.coe_add, ← add_div, show (1 : ℝ≥0) + (1 + 1) = 3 by norm_num] using
    h1.bind fun _ _ => h1.bind fun _ _ => h1.map _

/-- Ideal-randomness signing algorithm matching `dvsROMSign` on canonical keys. -/
@[expose] noncomputable def dvsSignIdeal (d : F.Desc) (w : ℕ) (skWord msg : List Bool)
    (rand : Rand (F.order d)) : OracleComp (fun _ : List Bool => BitString w) (List Bool) :=
  let sk := dvsSKDecoder.decode skWord
  let r1 := F.schnorrCommitBits (d, F.encScalar d rand.r)
  let r2 := F.schnorrRecoverCommitBits (d, sk.pkVWord, F.encScalar d rand.cSim,
    F.encScalar d rand.sSim)
  (fun c => F.dvsSignWords d sk rand (List.ofFn c)) <$>
    OracleComp.query (encDVSHashQuery ⟨F.encDesc d, sk.pkSWord, sk.pkVWord, r1, r2, msg⟩)

private theorem runWith_dvsSampled_query (n : ℕ) (d : F.Desc) (w : ℕ) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (state : Store)
    (mkQuery : List Bool → List Bool → List Bool → List Bool)
    (mkSig : List Bool → List Bool → List Bool → List Bool → List Bool) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (do
          let r ← ProbOracleComp.sample (F.sampleExp n d)
          let cSim ← ProbOracleComp.sample (F.sampleExp n d)
          let sSim ← ProbOracleComp.sample (F.sampleExp n d)
          let r' := (r % F.order d).bits
          let cSim' := (cSim % F.order d).bits
          let sSim' := (sSim % F.order d).bits
          let c ← List.take w <$> ProbOracleComp.query ((), mkQuery r' cSim' sSim')
          return mkSig r' cSim' sSim' c) state =
      (F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply
          ((fun c => mkSig (F.encScalar d rand.r) (F.encScalar d rand.cSim)
              (F.encScalar d rand.sSim) (List.ofFn c)) <$>
            OracleComp.query (mkQuery (F.encScalar d rand.r) (F.encScalar d rand.cSim)
              (F.encScalar d rand.sSim))) state := by
  unfold dvsSampledRand
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun cSim =>
    congrArg (PMF.bind _) (funext fun sSim => ?_)))
  have hbits : ∀ x : ℕ, (x % F.order d).bits = F.encScalar d (x : ZMod (F.order d)) := fun x => by
    simp [encScalar, ZMod.val_natCast]
  simp only [hbits, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, pmf_norm, OracleComp.runWith_map, OracleComp.runWith_query]
  congr 1 with ans : 1
  rcases ans with ⟨c, st⟩
  have htake : (List.ofFn c).take w = List.ofFn c := List.take_of_length_le (by simp)
  simp [htake, Prod.map_apply]

/-- Exact realization of `dvsROMSign` in terms of `dvsSignIdeal` and `dvsSampledRand`. -/
theorem runWith_dvsROMSign (n : ℕ) (d : F.Desc) (w : ℕ)
    (skWord msg : List Bool) {Store : Type} (reply : List Bool → StateT Store PMF (BitString w))
    (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMSign n d w skWord msg) state =
      (F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply (F.dvsSignIdeal d w skWord msg rand) state := by
  let sk := dvsSKDecoder.decode skWord
  simp only [dvsROMSign, dvsROMSignQuery, dvsROMSigFinish]
  rw [F.runWith_dvsSampled_query n d w reply state
    (fun r' cSim' sSim' => encDVSHashQuery
      ⟨F.encDesc d, sk.pkSWord, sk.pkVWord, F.schnorrCommitBits (d, r'),
        F.schnorrRecoverCommitBits (d, sk.pkVWord, cSim', sSim'), msg⟩)
    (fun r' cSim' sSim' c =>
      let c1 := (subModNat (F.order d) (ofBits c) (ofBits cSim')).bits
      encDVSSigWord ⟨c1, F.schnorrRespondBits (d, sk.skSWord, r', c1), cSim', sSim'⟩)]
  refine congrArg (PMF.bind _) (funext fun rand => ?_)
  have hcSimVal : ofBits (F.encScalar d rand.cSim) = rand.cSim.val := by
    simp [encScalar, ofBits_bits]
  simp only [dvsSignIdeal, dvsSignWords, sk, hcSimVal]

/-- Ideal-randomness simulation algorithm matching `dvsROMSimSign` on canonical keys. -/
@[expose] noncomputable def dvsSimSignIdeal (d : F.Desc) (w : ℕ) (skVWord pkWord msg : List Bool)
    (rand : Rand (F.order d)) : OracleComp (fun _ : List Bool => BitString w) (List Bool) :=
  let pk := dvsPKDecoder.decode pkWord
  let r1 := F.schnorrRecoverCommitBits (d, pk.pkSWord, F.encScalar d rand.cSim,
    F.encScalar d rand.sSim)
  let r2 := F.schnorrCommitBits (d, F.encScalar d rand.r)
  (fun c => F.dvsSimSignWords d skVWord rand (List.ofFn c)) <$>
    OracleComp.query (encDVSHashQuery ⟨F.encDesc d, pk.pkSWord, pk.pkVWord, r1, r2, msg⟩)

/-- Exact realization of `dvsROMSimSign` in terms of `dvsSimSignIdeal` and `dvsSampledRand`. -/
theorem runWith_dvsROMSimSign (n : ℕ) (d : F.Desc) (w : ℕ) (skVWord pkWord msg : List Bool)
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString w)) (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMSimSign n d w skVWord pkWord msg) state =
      (F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply (F.dvsSimSignIdeal d w skVWord pkWord msg rand) state := by
  let pk := dvsPKDecoder.decode pkWord
  simp only [dvsROMSimSign, dvsROMSimSignQuery, dvsROMSimFinish]
  rw [F.runWith_dvsSampled_query n d w reply state
    (fun r' cSim' sSim' => encDVSHashQuery
      ⟨F.encDesc d, pk.pkSWord, pk.pkVWord,
        F.schnorrRecoverCommitBits (d, pk.pkSWord, cSim', sSim'),
        F.schnorrCommitBits (d, r'), msg⟩)
    (fun r' cSim' sSim' c =>
      let c2 := (subModNat (F.order d) (ofBits c) (ofBits cSim')).bits
      encDVSSigWord ⟨cSim', sSim', c2, F.schnorrRespondBits (d, skVWord, r', c2)⟩)]
  refine congrArg (PMF.bind _) (funext fun rand => ?_)
  have hcSimVal : ofBits (F.encScalar d rand.cSim) = rand.cSim.val := by
    simp [encScalar, ofBits_bits]
  simp only [dvsSimSignIdeal, dvsSimSignWords, pk, hcSimVal]

/-- On canonical keys, `dvsVerifyBits` equals `dvsSigWordValid` conjoined with
`DesignatedVerifierSig.verify`. -/
theorem dvsVerifyBits_eq_verify (d : F.Desc) (pkS pkV : F.Carrier d) (msg sigWord : List Bool)
    (roOut : List Bool) :
    F.dvsVerifyBits d sigWord roOut =
      (F.dvsSigWordValid d sigWord &&
        decide (verify (F.generator d) (fun _ _ _ _ _ => (ofBits roOut : ZMod (F.order d)))
          pkS pkV msg (dvsSigOfWords (F.order d) (dvsSigWordDecoder.decode sigWord)))) := by
  simp only [dvsVerifyBits, verify, dvsSigOfWords, beq_eq_decide]
  congr 2
  rw [propext_iff]
  simp only [← ZMod.natCast_eq_natCast_iff', Nat.cast_add]

/-- Word-level commitment recovery on an honest `dvsSignWords` output recovers the exact hash-query
commitment words `(R₁, R₂)`. -/
private theorem dvsCommitWords_dvsSignWords (d : F.Desc) (skS : ZMod (F.order d))
    (pkV : F.Carrier d) {pkSWord pkVWord : List Bool} (rand : Rand (F.order d))
    (roOut : List Bool) :
    F.dvsCommitWords d (F.encode d (skS • F.generator d)) (F.encode d pkV)
        (dvsSigWordDecoder.decode
          (F.dvsSignWords d ⟨F.encScalar d skS, pkSWord, pkVWord⟩ rand roOut)) =
      (F.schnorrCommitBits (d, F.encScalar d rand.r),
        F.schnorrRecoverCommitBits (d, F.encode d pkV, F.encScalar d rand.cSim,
          F.encScalar d rand.sSim)) := by
  rw [F.dvsCommitWords_encode, F.dvsSigOfWords_dvsSignWords d skS pkV [] rand roOut,
    commitOfSig_sign]
  exact Prod.ext (F.schnorrCommitBits_encScalar d rand.r).symm
    (by simp [schnorrRecoverCommitBits_encode, encScalar, ofBits_bits])

/-- Every honest `dvsSignWords` output passes `dvsVerifyBits` against the same `roOut`. -/
private theorem dvsVerifyBits_dvsSignWords (d : F.Desc) (skS : ZMod (F.order d))
    {pkSWord pkVWord : List Bool} (rand : Rand (F.order d)) (roOut : List Bool) :
    F.dvsVerifyBits d
        (F.dvsSignWords d ⟨F.encScalar d skS, pkSWord, pkVWord⟩ rand roOut) roOut = true := by
  rw [F.dvsVerifyBits_eq_verify d (skS • F.generator d) 0 [], F.dvsSigWordValid_dvsSignWords,
    Bool.true_and, F.dvsSigOfWords_dvsSignWords d skS 0 [] rand roOut]
  exact decide_eq_true (verify_sign (F.generator d) _ skS 0 [] rand)

/-- Word-level commitment recovery on a simulated `dvsSimSignWords` output recovers the exact
hash-query commitment words `(R₁, R₂)`. -/
private theorem dvsCommitWords_dvsSimSignWords (d : F.Desc) (pkS : F.Carrier d)
    (skV : ZMod (F.order d)) (rand : Rand (F.order d)) (roOut : List Bool) :
    F.dvsCommitWords d (F.encode d pkS) (F.encode d (skV • F.generator d))
        (dvsSigWordDecoder.decode (F.dvsSimSignWords d (F.encScalar d skV) rand roOut)) =
      (F.schnorrRecoverCommitBits (d, F.encode d pkS, F.encScalar d rand.cSim,
          F.encScalar d rand.sSim),
        F.schnorrCommitBits (d, F.encScalar d rand.r)) := by
  rw [F.dvsCommitWords_encode, F.dvsSigOfWords_dvsSimSignWords d pkS skV [] rand roOut,
    commitOfSig_simSign]
  exact Prod.ext (by simp [schnorrRecoverCommitBits_encode, encScalar, ofBits_bits])
    (F.schnorrCommitBits_encScalar d rand.r).symm

/-- Every simulated `dvsSimSignWords` output passes `dvsVerifyBits` against the same `roOut`. -/
private theorem dvsVerifyBits_dvsSimSignWords (d : F.Desc)
    (skV : ZMod (F.order d)) (rand : Rand (F.order d)) (roOut : List Bool) :
    F.dvsVerifyBits d (F.dvsSimSignWords d (F.encScalar d skV) rand roOut) roOut = true := by
  rw [F.dvsVerifyBits_eq_verify d 0 (skV • F.generator d) [], F.dvsSigWordValid_dvsSimSignWords,
    Bool.true_and, F.dvsSigOfWords_dvsSimSignWords d 0 skV [] rand roOut]
  exact decide_eq_true (verify_simSign (F.generator d) _ 0 skV [] rand)

/-- Change of variables inside the shared random oracle: ideal real signing (`skS`) equals ideal
verifier simulation (`skV`) identically across all starting oracle caches. -/
theorem runWith_dvsSign_ideal_eq_simSign_ideal (d : F.Desc) (w : ℕ)
    (skS skV : ZMod (F.order d)) (msg : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (state : Store) :
    ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSignIdeal d w
            (encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state) =
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSimSignIdeal d w (F.encScalar d skV)
            (encDVSPublicKey ⟨F.encDesc d, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩)
            msg rand) state) := by
  let pkSWord := F.encode d (skS • F.generator d)
  let pkVWord := F.encode d (skV • F.generator d)
  let skWord := encDVSSecretKey ⟨F.encScalar d skS, pkSWord, pkVWord⟩
  let pkWord := encDVSPublicKey ⟨F.encDesc d, pkSWord, pkVWord⟩
  let eL : (ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d) ≃ Rand (F.order d) :=
    { toFun := fun ((r₁, r₂), cSim) => ⟨r₁, cSim, r₂ + cSim * skV⟩
      invFun := fun rand => ((rand.r, rand.sSim - rand.cSim * skV), rand.cSim)
      left_inv := fun ((_, _), _) => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }
  let eR : (ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d) ≃ Rand (F.order d) :=
    { toFun := fun ((r₁, r₂), cSim) => ⟨r₂, cSim, r₁ + cSim * skS⟩
      invFun := fun rand => ((rand.sSim - rand.cSim * skS, rand.r), rand.cSim)
      left_inv := fun ((_, _), _) => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }
  have hL :
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply (F.dvsSignIdeal d w skWord msg rand) state) =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun p =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cSim =>
          OracleComp.runWith reply (F.dvsSignIdeal d w skWord msg (eL (p, cSim))) state := by
    relabel_uniform eL
  have hR :
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSimSignIdeal d w (F.encScalar d skV) pkWord msg rand) state) =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun p =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cSim =>
          OracleComp.runWith reply
            (F.dvsSimSignIdeal d w (F.encScalar d skV) pkWord msg (eR (p, cSim))) state := by
    relabel_uniform eR
  rw [show (PMF.uniformOfFintype (Rand (F.order d))).bind _ = _ from hL,
    show (PMF.uniformOfFintype (Rand (F.order d))).bind _ = _ from hR]
  have hpt : ∀ (s c r : ZMod (F.order d)),
      F.schnorrRecoverCommitBits (d, F.encode d (s • F.generator d), F.encScalar d c,
        F.encScalar d (r + c * s)) = F.encode d (r • F.generator d) := fun s c r => by
    simp [schnorrRecoverCommitBits_encode, encScalar, ofBits_bits, add_smul, mul_smul]
  simp only [dvsSignIdeal, dvsSimSignIdeal, skWord, pkWord, pkSWord, pkVWord,
    dvsSKDecoder.decode_enc, dvsPKDecoder.decode_enc, eL, eR, Equiv.coe_fn_mk,
    hpt skV, hpt skS, schnorrCommitBits_encScalar, OracleComp.runWith_map,
    OracleComp.runWith_query]
  pmf_swap with p
  rcases p with ⟨r₁, r₂⟩
  pmf_hoist (reply _ state)
  pmf_swap with ans
  rcases ans with ⟨c, st⟩
  relabel_uniform (Equiv.subLeft (ofBits (List.ofFn c) : ZMod (F.order d))) with c₁
  refine congrArg (fun sig => PMF.pure (sig, st)) ?_
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hof (x : ZMod (F.order d)) : (ofBits (F.encScalar d x) : ZMod (F.order d)) = x := by
    simp [encScalar, ofBits_bits]
  have hsub (a : ℕ) (y : ZMod (F.order d)) :
      (subModNat (F.order d) a y.val).bits = F.encScalar d ((a : ZMod (F.order d)) - y) := by
    simp [encScalar, subModNat_natCast]
  simp only [dvsSignWords, dvsSimSignWords, Equiv.subLeft_apply, hsub,
    sub_sub_cancel, hof, schnorrRespondBits_encScalar, mul_comm]

/-- **Statistical interactive non-transferability**: under any stateful `BitString w` hash handler
and any starting cache `state`, native signing (`dvsROMSign` with `skS`) and native verifier
simulation (`dvsROMSimSign` with `skV`) are within statistical distance `6 / 2 ^ n`. -/
theorem closeTo_runWith_dvsROMSign_dvsROMSimSign (n : ℕ) (d : F.Desc) (w : ℕ)
    (skS skV : ZMod (F.order d)) (msg : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (state : Store) :
    CloseTo
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMSign n d w (encDVSSecretKey ⟨F.encScalar d skS,
          F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩) msg) state)
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMSimSign n d w (F.encScalar d skV)
          (encDVSPublicKey ⟨F.encDesc d, F.encode d (skS • F.generator d),
            F.encode d (skV • F.generator d)⟩) msg) state)
      (6 / 2 ^ n : ℝ≥0) := by
  rw [F.runWith_dvsROMSign n d w, F.runWith_dvsROMSimSign]
  have hL : CloseTo
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSignIdeal d w
            (encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state)
      ((F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSignIdeal d w
            (encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state)
      (3 / 2 ^ n : ℝ≥0) := (F.closeTo_dvsSampledRand n d).bind_left _
  have hR : CloseTo
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSimSignIdeal d w (F.encScalar d skV)
            (encDVSPublicKey ⟨F.encDesc d, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state)
      ((F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSimSignIdeal d w (F.encScalar d skV)
            (encDVSPublicKey ⟨F.encDesc d, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state)
      (3 / 2 ^ n : ℝ≥0) := (F.closeTo_dvsSampledRand n d).bind_left _
  rw [← F.runWith_dvsSign_ideal_eq_simSign_ideal d w skS skV msg reply state] at hR
  have hsum : (3 / 2 ^ n : ℝ≥0) + 3 / 2 ^ n = 6 / 2 ^ n := by
    rw [← add_div]; norm_num
  simpa only [← ENNReal.coe_add, hsum] using hL.symm.trans hR

/-! ### 5. Word Sigma protocol and Fiat–Shamir ROM equivalence -/

open Protocols.SigmaProtocol

/-- Encoded commitment record carried into `encDVSHashQuery` for `dvsWordSigma`. -/
@[ext] structure DVSCommitWord where
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool
  /-- Encoded signer-branch commitment `R₁`. -/
  r1Word : List Bool
  /-- Encoded verifier-branch commitment `R₂`. -/
  r2Word : List Bool
  deriving DecidableEq, Inhabited

/-- Injective ROM hash embedding mapping `(msg, t)` to
`encDVSHashQuery ⟨F.encDesc d, t.pkSWord, t.pkVWord, t.r1Word, t.r2Word, msg⟩`. -/
@[expose] def dvsHashPoint (d : F.Desc) : (List Bool × DVSCommitWord) ↪ List Bool where
  toFun := fun (msg, t) =>
    encDVSHashQuery ⟨F.encDesc d, t.pkSWord, t.pkVWord, t.r1Word, t.r2Word, msg⟩
  inj' := fun ⟨msg₁, pkS₁, pkV₁, r1₁, r2₁⟩ ⟨msg₂, pkS₂, pkV₂, r1₂, r2₂⟩ h => by
    cases encDVSHashQuery.injective h
    rfl

/-- Word-level Schnorr-OR Sigma protocol underlying `dvsEncodedROMScheme`, with wide `BitString w`
challenges reduced modulo `F.order d`. -/
@[expose] noncomputable def dvsWordSigma (d : F.Desc) (w : ℕ) :
    SigmaProtocol (ZMod (F.order d)) (F.Carrier d × F.Carrier d) DVSCommitWord
      (BitString w) (List Bool) where
  State := Rand (F.order d)
  commit _ y :=
    let pkSWord := F.encode d y.1
    let pkVWord := F.encode d y.2
    (PMF.uniformOfFintype (Rand (F.order d))).map fun rand =>
      (⟨pkSWord, pkVWord, F.schnorrCommitBits (d, F.encScalar d rand.r),
        F.schnorrRecoverCommitBits (d, pkVWord, F.encScalar d rand.cSim,
          F.encScalar d rand.sSim)⟩, rand)
  respond skS y rand c :=
    F.dvsSignWords d ⟨F.encScalar d skS, F.encode d y.1, F.encode d y.2⟩ rand (List.ofFn c)
  verify y t c sigWord :=
    let pkSWord := F.encode d y.1
    let pkVWord := F.encode d y.2
    let r := F.dvsCommitWords d pkSWord pkVWord (dvsSigWordDecoder.decode sigWord)
    (t.pkSWord == pkSWord) && (t.pkVWord == pkVWord) && (r.1 == t.r1Word) && (r.2 == t.r2Word) &&
      F.dvsVerifyBits d sigWord (List.ofFn c)

/-- Ideal witness-statement key generator `((skS, (skS • g, skV • g)))` for `dvsWordSigma`. -/
@[expose] noncomputable def dvsIdealWitnessKeyGen (d : F.Desc) :
    PMF (ZMod (F.order d) × (F.Carrier d × F.Carrier d)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun skV =>
      (skS, (skS • F.generator d, skV • F.generator d))

/-- Fiat-Shamir ROM signature scheme obtained from `dvsWordSigma` and `dvsIdealWitnessKeyGen`. -/
@[expose] noncomputable def dvsWordROMScheme (d : F.Desc) (w : ℕ) :
    Scheme (F.Carrier d × F.Carrier d) (ZMod (F.order d) × (F.Carrier d × F.Carrier d))
      (List Bool) (DVSCommitWord × List Bool) (List Bool) (BitString w) :=
  fiatShamir (F.dvsHashPoint d) (F.dvsWordSigma d w) (F.dvsIdealWitnessKeyGen d)

/-- Deterministic witness-free HVZK transcript map shared by `dvsWordSimulate` and
`dvsSampledSimulate`. -/
@[expose] def dvsSimulateWords (d : F.Desc) (w : ℕ) (y : F.Carrier d × F.Carrier d)
    (c : BitString w) (rand : Rand (F.order d)) : DVSCommitWord × List Bool :=
  let pkSWord := F.encode d y.1
  let pkVWord := F.encode d y.2
  let c2 := (ofBits (List.ofFn c) : ZMod (F.order d)) - rand.r
  let c1' := F.encScalar d rand.r
  let s1' := F.encScalar d rand.cSim
  let c2' := F.encScalar d c2
  let s2' := F.encScalar d rand.sSim
  (⟨pkSWord, pkVWord, F.schnorrRecoverCommitBits (d, pkSWord, c1', s1'),
    F.schnorrRecoverCommitBits (d, pkVWord, c2', s2')⟩,
    encDVSSigWord ⟨c1', s1', c2', s2'⟩)

/-- Ideal witness-free HVZK simulator for `dvsWordSigma`. -/
@[expose] noncomputable def dvsWordSimulate (d : F.Desc) (w : ℕ)
    (y : F.Carrier d × F.Carrier d) (c : BitString w) : PMF (DVSCommitWord × List Bool) :=
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  (PMF.uniformOfFintype (Rand (F.order d))).map (F.dvsSimulateWords d w y c)

/-- Fair-coin `F.sampleExp`-backed witness-free simulator for `dvsWordSigma`. -/
@[expose] noncomputable def dvsSampledSimulate (n : ℕ) (d : F.Desc) (w : ℕ)
    (y : F.Carrier d × F.Carrier d) (c : BitString w) : PMF (DVSCommitWord × List Bool) :=
  (F.dvsSampledRand n d).map (F.dvsSimulateWords d w y c)

/-- `dvsWordSigma` satisfies exact `SpecialHVZK` with `dvsWordSimulate`. -/
theorem dvsWordSigma_specialHVZK (d : F.Desc) (w : ℕ) :
    (F.dvsWordSigma d w).SpecialHVZK (fun skS y => skS • F.generator d = y.1)
      (F.dvsWordSimulate d w) where
  accepts y c tr hmem := by
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    supp_cases hmem [dvsWordSimulate, dvsSimulateWords]
    simp only [SigmaProtocol.Accepts, dvsWordSigma, dvsSigWordDecoder.decode_enc,
      dvsCommitWords, dvsVerifyBits, dvsSigWordValid_encDVSSigWord, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, ZMod.val_lt, decide_true,
      beq_self_eq_true, Bool.true_and, beq_iff_eq, ← ZMod.val_natCast (n := F.order d)]
    congr 1; simp
  transcript_eq skS y hrel c := by
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    let e : Rand (F.order d) ≃ Rand (F.order d) :=
      { toFun := fun rand =>
          ⟨rand.cSim - rand.r * skS, (ofBits (List.ofFn c) : ZMod (F.order d)) - rand.r, rand.sSim⟩
        invFun := fun rand =>
          let c1 := (ofBits (List.ofFn c) : ZMod (F.order d)) - rand.cSim
          ⟨c1, rand.r + c1 * skS, rand.sSim⟩
        left_inv := fun ⟨c1, s1, s2⟩ => by
          simp only [Rand.mk.injEq]; exact ⟨by ring, by ring, trivial⟩
        right_inv := fun ⟨r, cSim, sSim⟩ => by
          simp only [Rand.mk.injEq]; exact ⟨by ring, by ring, trivial⟩ }
    simp only [SigmaProtocol.transcript, dvsWordSigma, dvsWordSimulate]
    relabel_uniform e with rand
    rcases rand with ⟨c1, s1, s2⟩
    have hof (a : ZMod (F.order d)) : (ofBits (F.encScalar d a) : ZMod (F.order d)) = a := by
      simp [encScalar, ofBits_bits]
    have hr1 : F.schnorrCommitBits (d, F.encScalar d (s1 - c1 * skS)) =
        F.schnorrRecoverCommitBits (d, F.encode d y.1, F.encScalar d c1, F.encScalar d s1) := by
      rw [F.schnorrCommitBits_encScalar, F.schnorrRecoverCommitBits_encode, hof s1, hof c1,
        ← hrel, sub_smul, mul_smul]
    have hc1 : (subModNat (F.order d) (ofBits (List.ofFn c))
        (((ofBits (List.ofFn c) : ZMod (F.order d)) - c1).val)).bits = F.encScalar d c1 := by
      rw [subModNat_natCast]; simp [encScalar]
    have hs1 : F.schnorrRespondBits (d, F.encScalar d skS, F.encScalar d (s1 - c1 * skS),
        F.encScalar d c1) = F.encScalar d s1 := by
      rw [F.schnorrRespondBits_encScalar, hof c1]; congr 1; ring
    simp only [dvsSimulateWords, dvsSignWords, e, Equiv.coe_fn_mk, hr1, hc1, hs1]

/-- Commitment unpredictability of `dvsWordSigma`: every commitment occurs with probability at
most `(F.order d)⁻¹`. -/
theorem dvsWordSigma_commit_map_fst_le (d : F.Desc) (w : ℕ) (skS : ZMod (F.order d))
    (y : F.Carrier d × F.Carrier d) (t : DVSCommitWord) :
    ((F.dvsWordSigma d w).commit skS y).map Prod.fst t ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hlaw : ((F.dvsWordSigma d w).commit skS y).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun r =>
          ⟨F.encode d y.1, F.encode d y.2, F.schnorrCommitBits (d, F.encScalar d r),
            F.schnorrRecoverCommitBits (d, F.encode d y.2, F.encScalar d x.1,
              F.encScalar d x.2)⟩ := by
    let e : (ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d) ≃ Rand (F.order d) :=
      { toFun := fun (x, r) => ⟨r, x.1, x.2⟩
        invFun := fun rand => ((rand.cSim, rand.sSim), rand.r)
        left_inv := fun ((_, _), _) => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    simp only [dvsWordSigma, PMF.map_comp]
    relabel_uniform e
  rw [hlaw]
  refine Probability.PMF.bind_apply_le_on_support _ fun x _ => ?_
  have hinj : Function.Injective (fun r : ZMod (F.order d) =>
      (⟨F.encode d y.1, F.encode d y.2, F.schnorrCommitBits (d, F.encScalar d r),
        F.schnorrRecoverCommitBits (d, F.encode d y.2, F.encScalar d x.1,
          F.encScalar d x.2)⟩ : DVSCommitWord)) := fun r₁ r₂ h => by
    have h1 : F.encode d (r₁ • F.generator d) = F.encode d (r₂ • F.generator d) := by
      simpa only [F.schnorrCommitBits_encScalar] using congrArg DVSCommitWord.r1Word h
    exact F.smul_generator_injective d (F.encode_injective d h1)
  exact RandomOracle.map_comp_apply_le_of_injective
    (μ := PMF.uniformOfFintype (ZMod (F.order d))) (g := id) (δ := (F.order d : ℝ≥0∞)⁻¹) hinj
    (fun r => by simp [PMF.uniformOfFintype_apply, ZMod.card]) t

/-- `dvsSampledSimulate` conversations are within `3 / 2 ^ n` of `dvsWordSimulate`. -/
theorem closeTo_simulateConversation_dvsSampledSimulate (n : ℕ) (d : F.Desc) (w : ℕ)
    (y : F.Carrier d × F.Carrier d) :
    CloseTo (simulateConversation (F.dvsWordSimulate d w) y)
      (simulateConversation (F.dvsSampledSimulate n d w) y) (3 / 2 ^ n : ℝ≥0) := by
  simp only [simulateConversation, dvsWordSimulate, dvsSampledSimulate, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  exact CloseTo.bind_right _ fun c _ => ((F.closeTo_dvsSampledRand n d).map _).map _

/-- Adapt a native DVS word forger `A` to `dvsWordROMScheme`: signing queries drop the commitment
prefix via `Prod.snd`, and the forged signature word is paired with its decoded `DVSCommitWord`. -/
@[expose] def dvsDecodedForger (d : F.Desc) {Digest : Type}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest) :
    Forger (F.Carrier d × F.Carrier d) (List Bool) (DVSCommitWord × List Bool) (List Bool) Digest
    where
  Coins := A.Coins
  coins := A.coins
  forge y coins :=
    let pkSWord := F.encode d y.1
    let pkVWord := F.encode d y.2
    let raw := A.forge (encDVSPublicKey ⟨F.encDesc d, pkSWord, pkVWord⟩) coins
    Prod.map id (fun sigWord =>
      let r := F.dvsCommitWords d pkSWord pkVWord (dvsSigWordDecoder.decode sigWord)
      (⟨pkSWord, pkVWord, r.1, r.2⟩, sigWord)) <$>
      OracleComp.interpret (OracleComp.sumHandler
        (fun msg => Prod.snd <$> OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (DVSCommitWord × List Bool) Digest) (Sum.inl msg))
        (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (DVSCommitWord × List Bool) Digest) (Sum.inr word))) raw

/-- `dvsDecodedForger` preserves both signing and random-oracle call budgets. -/
theorem callBounded_dvsDecodedForger (d : F.Desc) {Digest : Type}
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (F.dvsDecodedForger d A).CallBounded Qs Qro := by
  intro y coins
  have hroute (cost : List Bool ⊕ List Bool → ℕ) (q : List Bool ⊕ List Bool) :
      OracleComp.IsCostBounded cost (OracleComp.sumHandler
        (fun msg => Prod.snd <$> OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (DVSCommitWord × List Bool) Digest) (Sum.inl msg))
        (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (DVSCommitWord × List Bool) Digest) (Sum.inr word)) q) (cost q) := by
    cases q with
    | inl _ => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    | inr _ => exact OracleComp.IsCostBounded.query _
  let pk := encDVSPublicKey ⟨F.encDesc d, F.encode d y.1, F.encode d y.2⟩
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.interpret (hroute signingCost) (hA pk coins).1),
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.interpret (hroute hashCost) (hA pk coins).2)⟩

end Cslib.Crypto.PrimeOrderGroupFamily

/-! ### 6. Subgroup-validated ROM verification and `ROMSignature.Scheme` over
`DecodablePrimeOrderGroupFamily` -/

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.ROMSignature
  Protocols.DesignatedVerifierSig Protocols.SigmaProtocol Interactive PrimeOrderGroupFamily
open scoped ENNReal NNReal

variable (F : DecodablePrimeOrderGroupFamily)

/-- Boolean validity check for an encoded `DVSPublicKey` under group description `d`: requires
canonical wire framing `encDVSPublicKey pk == pkWord`, matching encoded group parameters
`pk.descWord == F.encDesc d`, and canonical subgroup membership `F.isElem` for both `pk.pkSWord`
and `pk.pkVWord`. The identity element `F.encode d 0` (`sk = 0`) remains accepted as a member of
`F.Carrier d` (consistent with `dvsNativeKeyGen` and `dvsZeroKeyForger`). -/
@[expose] def dvsPublicKeyValid (d : F.Desc) (pkWord : List Bool) : Bool :=
  let pk := dvsPKDecoder.decode pkWord
  (encDVSPublicKey pk == pkWord) && (pk.descWord == F.encDesc d) &&
    F.isElem (d, pk.pkSWord) && F.isElem (d, pk.pkVWord)

/-- A framed `encDVSPublicKey pk` satisfies `dvsPublicKeyValid` iff `pk.descWord == F.encDesc d`
and both `pk.pkSWord` and `pk.pkVWord` pass `F.isElem`. -/
theorem dvsPublicKeyValid_encDVSPublicKey (d : F.Desc) (pk : DVSPublicKey) :
    F.dvsPublicKeyValid d (encDVSPublicKey pk) =
      ((pk.descWord == F.encDesc d) && F.isElem (d, pk.pkSWord) && F.isElem (d, pk.pkVWord)) := by
  simp only [dvsPublicKeyValid, dvsPKDecoder.decode_enc, beq_self_eq_true, Bool.true_and]

/-- `dvsPublicKeyValid` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dvsPublicKeyValid {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pkWord : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime pkWord enc encBits) :
    ComputableInPolyTime (fun a => F.dvsPublicKeyValid (d a) (pkWord a)) enc encBool := by
  have hpkEnc : ComputableInPolyTime
      (fun a => encDVSPublicKey (dvsPKDecoder.decode (pkWord a))) enc encBits :=
    (computableInPolyTime_dvsPKDecode hpk).encoding_comp
  have hdescEnc : ComputableInPolyTime (fun a => F.encDesc (d a)) enc encBits :=
    hd.encoding_comp
  unfold dvsPublicKeyValid
  realize_ppt

/-- Native DVS verification against the shared hash oracle (channel `()`). Rejects malformed public
keys (`!F.dvsPublicKeyValid d pkWord`) and malformed signature words
(`!F.dvsSigWordValid d sigWord`) before querying the random oracle. -/
@[expose] def dvsROMVerify (d : F.Desc) (w : ℕ) (pkWord msg sigWord : List Bool) :
    FunctionOracleComp Unit Bool := do
  if !(F.dvsPublicKeyValid d pkWord && F.dvsSigWordValid d sigWord) then
    return false
  else
    let pk := dvsPKDecoder.decode pkWord
    let sw := dvsSigWordDecoder.decode sigWord
    let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord sw
    let c ← List.take w <$>
      ProbOracleComp.query
        ((), encDVSHashQuery ⟨F.encDesc d, pk.pkSWord, pk.pkVWord, r.1, r.2, msg⟩)
    return F.dvsVerifyBits d sigWord c

/-- `dvsROMVerify` is uniformly strict oracle-PPT in `(d, w, pkWord, msg, sigWord)`. -/
theorem isOraclePPTOn_dvsROMVerify :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits)))) encBool
      (fun (d, w, pkWord, msg, sigWord) => F.dvsROMVerify d w pkWord msg sigWord) := by
  change IsOraclePPTOn _ _ (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool =>
    F.dvsROMVerify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hdesc : ComputableInPolyTime
      (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool => F.encDesc p.1)
      (encProd F.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits))))
      encBits :=
    (ComputableInPolyTime.fst F.encDesc _).encoding_comp
  unfold dvsROMVerify
  realize_ppt

/-- Pure `OracleComp` verification program underlying `dvsROMVerify` and `dvsEncodedROMScheme`,
enforcing `dvsPublicKeyValid` and `dvsSigWordValid` prior to querying the random oracle. -/
@[expose] noncomputable def dvsVerifyIdeal (d : F.Desc) (w : ℕ)
    (pkWord msg sigWord : List Bool) : OracleComp (fun _ : List Bool => BitString w) Bool :=
  if !(F.dvsPublicKeyValid d pkWord && F.dvsSigWordValid d sigWord) then
    pure false
  else
    let pk := dvsPKDecoder.decode pkWord
    let sw := dvsSigWordDecoder.decode sigWord
    let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord sw
    (fun c => F.dvsVerifyBits d sigWord (List.ofFn c)) <$>
      OracleComp.query (encDVSHashQuery ⟨F.encDesc d, pk.pkSWord, pk.pkVWord, r.1, r.2, msg⟩)

/-- Word-level DVS `ROMSignature.Scheme` parameterized by explicit key and randomness laws over a
`DecodablePrimeOrderGroupFamily`, enforcing `dvsPublicKeyValid` and `dvsSigWordValid` prior to
oracle evaluation. -/
@[expose] noncomputable def dvsEncodedROMScheme (d : F.Desc) (w : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (randLaw : PMF (Rand (F.order d))) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString w) where
  keyGen := keyLaw
  SignCoins := Rand (F.order d)
  signCoins _ _ := randLaw
  sign := F.dvsSignIdeal d w
  verify := F.dvsVerifyIdeal d w

/-- **The native DVS signature scheme in the random-oracle model**: keys come from `dvsNativeKeyGen`
and signing coins come from `dvsSampledRand`. -/
@[expose] noncomputable def dvsNativeROMScheme (n : ℕ) (d : F.Desc) (w : ℕ) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString w) :=
  F.dvsEncodedROMScheme d w (ProbComp.eval (F.dvsNativeKeyGen n d)) (F.dvsSampledRand n d)

/-- On canonical encoded public keys and any valid `sigWord`, `dvsVerifyIdeal` passes its
pre-oracle guard and queries the shared random oracle at the decoded commitments. -/
theorem dvsVerifyIdeal_encode (d : F.Desc) (w : ℕ) (pkS pkV : F.Carrier d) (msg : List Bool)
    {sigWord : List Bool} (hsig : F.dvsSigWordValid d sigWord = true) :
    F.dvsVerifyIdeal d w (encDVSPublicKey ⟨F.encDesc d, F.encode d pkS, F.encode d pkV⟩)
        msg sigWord =
      let r := F.dvsCommitWords d (F.encode d pkS) (F.encode d pkV)
        (dvsSigWordDecoder.decode sigWord)
      (fun c => F.dvsVerifyBits d sigWord (List.ofFn c)) <$>
        OracleComp.query (encDVSHashQuery
          ⟨F.encDesc d, F.encode d pkS, F.encode d pkV, r.1, r.2, msg⟩) := by
  dsimp only [dvsVerifyIdeal]
  rw [F.dvsPublicKeyValid_encDVSPublicKey, hsig, beq_self_eq_true, F.isElem_encode,
    F.isElem_encode]
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    dvsPKDecoder.decode_enc]

/-- Exact realization of `dvsROMVerify` under any stateful `BitString w` hash handler. -/
theorem runWith_dvsROMVerify (d : F.Desc) (w : ℕ) (keyLaw : PMF (List Bool × List Bool))
    (randLaw : PMF (Rand (F.order d))) (pkWord msg sigWord : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMVerify d w pkWord msg sigWord) state =
      OracleComp.runWith reply
        ((F.dvsEncodedROMScheme d w keyLaw randLaw).verify pkWord msg sigWord) state := by
  dsimp only [dvsROMVerify, dvsEncodedROMScheme, dvsVerifyIdeal]
  by_cases hvalid : F.dvsPublicKeyValid d pkWord && F.dvsSigWordValid d sigWord
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Function.comp_def,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_comp, OracleComp.runWith_map,
      OracleComp.runWith_query]
    congr 1 with ans : 1
    rcases ans with ⟨c, st⟩
    have htake : (List.ofFn c).take w = List.ofFn c := List.take_of_length_le (by simp)
    simp [htake, Prod.map_apply]
  · simp [hvalid, ProbOracleComp.runWith_pure, OracleComp.runWith_pure]

/-- **Completeness of `dvsNativeROMScheme`**: every honest signature emitted by
`dvsNativeROMScheme` verifies with probability `1` in the shared random oracle, via
`DesignatedVerifierSig.verify_sign` and `F.isElem_encode`. -/
theorem dvsNativeROMScheme_correct (n : ℕ) (d : F.Desc) (w : ℕ) :
    (F.dvsNativeROMScheme n d w).Correct := by
  unfold Scheme.Correct dvsNativeROMScheme
  intro keys hkeys msg (rand : Rand (F.order d)) _ cache signed hsigned verified hverified
  supp_cases hkeys [dvsEncodedROMScheme, eval_dvsNativeKeyGen] with ⟨skS, -, skV, -, rfl⟩
  simp only [← OracleComp.runWith_eq_run_interpret, dvsEncodedROMScheme, dvsSignIdeal,
    dvsSKDecoder.decode_enc, OracleComp.runWith_map, OracleComp.runWith_query] at hsigned
  supp_cases hsigned with ⟨⟨c₁, st₁'⟩, hc₁, rfl⟩
  simp only [← OracleComp.runWith_eq_run_interpret, dvsEncodedROMScheme, Prod.map_apply, id_eq]
    at hverified
  rw [F.dvsVerifyIdeal_encode d w _ _ msg
      (F.dvsSigWordValid_dvsSignWords d _ rand (List.ofFn c₁)),
    OracleComp.runWith_map, OracleComp.runWith_query] at hverified
  supp_cases hverified with ⟨⟨c₂, st₂'⟩, hc₂, rfl⟩
  have hr := F.toPrimeOrderGroupFamily.dvsCommitWords_dvsSignWords d skS (skV • F.generator d)
    (pkSWord := F.encode d (skS • F.generator d)) (pkVWord := F.encode d (skV • F.generator d))
    rand (List.ofFn c₁)
  obtain ⟨hr1, hr2⟩ :
      _ = F.schnorrCommitBits (d, F.toPrimeOrderGroupFamily.encScalar d rand.r) ∧
      _ = F.schnorrRecoverCommitBits
        (d, F.encode d (skV • F.generator d), F.toPrimeOrderGroupFamily.encScalar d rand.cSim,
          F.toPrimeOrderGroupFamily.encScalar d rand.sSim) := Prod.ext_iff.mp hr
  change (c₂, st₂') ∈ ((oracle (BitString w) _).run st₁').support at hc₂
  rw [hr1, hr2] at hc₂
  dsimp only [oracle] at hc₁
  have hl :=
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc₁).1
  rw [run_oracle_of_lookup_eq_some hl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hc₂
  rcases hc₂ with ⟨rfl, -⟩
  simp only [Prod.map_apply, F.toPrimeOrderGroupFamily.dvsVerifyBits_dvsSignWords]

/-- **Completeness of verifier simulation (`dvsROMSimSign`)**: under canonical `(pkS, skV)`,
a simulated signature followed by `dvsROMVerify` passes with probability `1`. -/
theorem dvsROMSimSign_correct (n : ℕ) (d : F.Desc) (w : ℕ) (pkS : F.Carrier d)
    (skV : ZMod (F.order d)) (msg : List Bool) (state : List (List Bool × BitString w)) :
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (oracle (BitString w) q.2 st).map (Prod.map List.ofFn id))
      (do
        let sig ← F.dvsROMSimSign n d w (F.toPrimeOrderGroupFamily.encScalar d skV)
          (encDVSPublicKey ⟨F.encDesc d, F.encode d pkS, F.encode d (skV • F.generator d)⟩) msg
        F.dvsROMVerify d w
          (encDVSPublicKey ⟨F.encDesc d, F.encode d pkS, F.encode d (skV • F.generator d)⟩) msg sig)
      state).bind (fun res => PMF.pure res.1) true = 1 := by
  let G := F.toPrimeOrderGroupFamily
  rw [ProbOracleComp.runWith_bind, G.runWith_dvsROMSimSign]
  simp only [PMF.bind_bind]
  refine le_antisymm (PMF.coe_le_one _ _)
    (Probability.PMF.le_bind_apply_on_support _ fun rand _ => ?_)
  rw [dvsSimSignIdeal]
  dsimp only
  rw [OracleComp.runWith_map, OracleComp.runWith_query, PMF.bind_map]
  refine Probability.PMF.le_bind_apply_on_support _ fun ⟨c₁, st₁⟩ hc₁ => ?_
  simp only [Function.comp_def, Prod.map, dvsPKDecoder.decode_enc] at hc₁ ⊢
  rw [F.runWith_dvsROMVerify (keyLaw := PMF.pure ([], [])) (randLaw := PMF.pure rand),
    show (F.dvsEncodedROMScheme d w (PMF.pure ([], [])) (PMF.pure rand)).verify =
      F.dvsVerifyIdeal d w from rfl,
    F.dvsVerifyIdeal_encode d w pkS (skV • F.generator d) msg
      (G.dvsSigWordValid_dvsSimSignWords d _ rand (List.ofFn c₁))]
  simp only [OracleComp.runWith_map, OracleComp.runWith_query, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.le_bind_apply_on_support _ fun ⟨c₂, st₂⟩ hc₂ => ?_
  simp only [PMF.pure_apply, Prod.map]
  have hr := G.dvsCommitWords_dvsSimSignWords d pkS skV rand (List.ofFn c₁)
  obtain ⟨hr1, hr2⟩ :
      _ = G.schnorrRecoverCommitBits
        (d, G.encode d pkS, G.encScalar d rand.cSim, G.encScalar d rand.sSim) ∧
      _ = G.schnorrCommitBits (d, G.encScalar d rand.r) := Prod.ext_iff.mp hr
  change (c₂, st₂) ∈ ((oracle (BitString w) _).run st₁).support at hc₂
  rw [hr1, hr2] at hc₂
  dsimp only [oracle] at hc₁
  have hl :=
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc₁).1
  rw [run_oracle_of_lookup_eq_some hl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hc₂
  rcases hc₂ with ⟨rfl, -⟩
  rw [G.dvsVerifyBits_dvsSimSignWords]
  simp

/-- Exact equality between the ideal-key/ideal-randomness `dvsEncodedROMScheme` EUF-CMA game and
the Fiat-Shamir `dvsWordROMScheme` EUF-CMA game for `dvsDecodedForger`. -/
theorem eufCmaGame_dvsEncoded_eq_wordROMScheme (d : F.Desc) (w : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString w)) :
    eufCmaGame (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (PMF.uniformOfFintype _)) A =
      eufCmaGame (F.dvsWordROMScheme d w) (F.dvsDecodedForger d A) := by
  have hkg : (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (PMF.uniformOfFintype _)).keyGen =
      (F.dvsWordROMScheme d w).keyGen.map fun (y, skS, _) =>
        (encDVSPublicKey ⟨F.encDesc d, F.encode d y.1, F.encode d y.2⟩,
          encDVSSecretKey
            ⟨F.toPrimeOrderGroupFamily.encScalar d skS, F.encode d y.1, F.encode d y.2⟩) := by
    simp only [dvsEncodedROMScheme, dvsIdealKeyGen, dvsWordROMScheme, fiatShamir,
      dvsIdealWitnessKeyGen, PMF.map_bind, PMF.map_comp, Function.comp_def]
  unfold eufCmaGame
  rw [hkg]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨y, skS, y'⟩ hkeys =>
    PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  have hy' : y' = y := by
    simp only [dvsWordROMScheme, fiatShamir, PMF.mem_support_map_iff] at hkeys
    rcases hkeys with ⟨⟨_, _⟩, -, ⟨⟩⟩
    rfl
  subst y'
  have hrun : OracleComp.runWith (handler (F.dvsWordROMScheme d w) (skS, y))
      ((F.dvsDecodedForger d A).forge y coins) ([], []) =
      (OracleComp.runWith
        (handler (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (PMF.uniformOfFintype _))
          (encDVSSecretKey
            ⟨F.toPrimeOrderGroupFamily.encScalar d skS, F.encode d y.1, F.encode d y.2⟩))
        (A.forge (encDVSPublicKey ⟨F.encDesc d, F.encode d y.1, F.encode d y.2⟩) coins)
          ([], [])).map
        (Prod.map (Prod.map id fun sigWord =>
          let r := F.dvsCommitWords d (F.encode d y.1) (F.encode d y.2)
            (dvsSigWordDecoder.decode sigWord)
          (⟨F.encode d y.1, F.encode d y.2, r.1, r.2⟩, sigWord)) id) := by
    unfold dvsDecodedForger
    rw [OracleComp.runWith_map]
    congr 1
    rw [← OracleComp.substitute_eq_interpret, OracleComp.runWith_substitute]
    congr 2 with (msg | word) : 1
    · funext st
      change ((Prod.snd <$> handler (F.dvsWordROMScheme d w) (skS, y) (Sum.inl msg)).run st) = _
      rw [StateT.run_map]
      simp only [handler, dvsWordROMScheme, fiatShamir, dvsWordSigma, dvsEncodedROMScheme,
        dvsSignIdeal, dvsHashPoint, dvsSKDecoder.decode_enc, OracleComp.interpret_map,
        StateT.run_map]
      simp only [StateT.run, pmf_norm, Function.comp_def]
      rfl
    · simp [OracleComp.sumHandler, handler]
  dsimp only
  simp_rw [← OracleComp.runWith_eq_run_interpret]
  rw [hrun, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨msg, sigWord⟩, cache, signed⟩ _ => ?_
  dsimp only [Function.comp_def, Prod.map, id_eq]
  by_cases hsig : F.dvsSigWordValid d sigWord
  · rw [show (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
        (PMF.uniformOfFintype _)).verify = F.dvsVerifyIdeal d w from rfl,
      F.dvsVerifyIdeal_encode d w y.1 y.2 msg hsig]
    simp only [dvsWordROMScheme, fiatShamir, dvsWordSigma, dvsHashPoint, beq_self_eq_true,
      Bool.true_and]
    rfl
  · have hsigF : F.dvsSigWordValid d sigWord = false := Bool.eq_false_iff.mpr hsig
    simp only [dvsWordROMScheme, dvsEncodedROMScheme, dvsVerifyIdeal, fiatShamir, dvsWordSigma,
      dvsVerifyBits, hsigF, Bool.and_false, Bool.false_and, Bool.not_false, ↓reduceIte,
      OracleComp.runWith_pure, OracleComp.runWith_map, OracleComp.runWith_query, PMF.pure_bind,
      PMF.bind_map, Function.comp_def, Prod.map, PMF.bind_const]

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
