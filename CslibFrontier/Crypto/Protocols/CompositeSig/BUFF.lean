/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.CompositeSig.Combiner
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.ROBitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# BUFF Security Properties (`CEO`, `DEO`, `MBS`, and Uniform-Message `NR`) for Composite Signatures

Formalizes the public-key-bound BUFF transform (Cremers, Düzlü, Fiedler, Fischlin, and Janson,
IEEE S&P 2021; locator not verified) applied on top of our LAMPS Composite ML-DSA combiner
([RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), Sections 2.2 and 3.1-3.3), together with a
defensive counterexample proving that omitting public-key binding breaks exclusive ownership
(`CEO`/`DEO`):

* **Public-key-bound composite transcript (`buffInput`, `buffKeyGen`, `buffSign`, `buffVerify`):**
  encodes `buffInput pk msg := encProd encBits encBits (pk, msg)`, hashes `h = H hk (buffInput pk
  msg)`, signs `tag ++ h` with both `S₁` and `S₂`, and outputs `encBuffSig ⟨compSig, h⟩`.
  As a library-hardening guard beyond the abstract Cremers et al. (2021) transform, `buffSign`
  validates canonical secret-key framing (`sk == encBuffSK (buffSKDecoder.decode sk)`, failing
  closed to `pure []`, which is never accepted by `buffVerifyWithDigest`) and
  `buffVerifyWithDigest` / `buffVerify` validate canonical framing on `pk`, `sig`, and `compSig`
  together with `transcriptTag == H hk (buffInput pk msg)` and both component verifications.
* **Exclusive Ownership (`BuffCEO`, `BuffDEO`) and Message-Bound Signatures (`BuffMBS`):**
  tight loss-1 concrete and asymptotic reductions to `CollisionResistant H` (`buff_ceo_of_crhf`,
  `buff_deo_of_crhf`, `buff_mbs_of_crhf`) via explicit uniform strict PPT collision finders
  (`ceoToCollisionFinder`, `deoToCollisionFinder`, `mbsToCollisionFinder`). Here `deoGame`/`BuffDEO`
  is a universal/strong exclusive-ownership variant (`UEO = CEO ∧ DEO`, novel to this library) that
  omits the `msg₁ ≠ msg₂` side condition of standard DEO, yielding the direct implication
  `buffDEO_implies_buffCEO` via `eval_ceoGame_eq_deoGame`.
* **Uniform-message Non-Resignability specialization in the Random Oracle Model
  (`BuffUniformNRROM`):** falls short of full Cremers et al. (2021) non-resignability (`NR`, which
  remains open for general unpredictable `(mStar, aux)` message distributions and signing-oracle
  access) by fixing a uniformly random hidden message `mStar ← {0, 1}^n` with no auxiliary leakage
  `aux` and no signing oracle; proves the concrete query-bounded step
  `((Q + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)` (`succProbability_uniformNrRomGame_le`) via
  `ROBitString.ro_bind_check_le_with_init`, yielding unconditional asymptotic `BuffUniformNRROM`
  against all uniform strict oracle-PPT adversaries (`buff_uniform_nr_rom`).
* **Defensive counterexample (`not_plainCeo_of_altKey`):** omitting public-key binding from the
  pre-hash (`plainCeoGame`, hashing only `msg` while checking canonical alternate public keys) lets
  a 1-query oracle-PPT attacker (`unpkBoundCeoAttacker`) break `CEO` with exact probability `1`
  whenever a component admits an efficient alternate accepting public key `altPK₁ pk₁ ≠ pk₁`.

## Main definitions

* `Cslib.Crypto.CompositeSig.BuffPK`, `BuffSK`, `BuffSigVal`, `buffInput`: BUFF composite keys,
  signatures, and injective public-key-bound hash input.
* `Cslib.Crypto.CompositeSig.buffKeyGen`, `buffSign`, `buffVerifyWithDigest`, `buffVerify`:
  BUFF-transformed composite signature algorithms.
* `Cslib.Crypto.CompositeSig.ceoGame`, `BuffCEO`, `deoGame`, `BuffDEO`, `mbsGame`, `BuffMBS`:
  BUFF exclusive-ownership and message-bound-signature games and security predicates (`deoGame` /
  `BuffDEO` is the strong `UEO = CEO ∧ DEO` variant omitting `msg₁ ≠ msg₂`).
* `Cslib.Crypto.CompositeSig.uniformNrRomGame`, `BuffUniformNRROM`: specialized uniform-message,
  no-auxiliary-leakage, no-signing-oracle ROM non-resignability game and predicate (falling short
  of full Cremers et al. 2021 `NR`).
* `Cslib.Crypto.CompositeSig.ceoToCollisionFinder`, `deoToCollisionFinder`,
  `mbsToCollisionFinder`: explicit PPT collision-finding reductions.
* `Cslib.Crypto.CompositeSig.plainCeoGame`, `unpkBoundCeoAttacker`: un-key-bound CEO game and
  1-query counterexample attacker.

## Main results

* `Cslib.Crypto.CompositeSig.verify_sign_buff`: completeness of the BUFF composite transform.
* `Cslib.Crypto.CompositeSig.succProbability_ceoGame_le`, `buff_ceo_of_crhf`: Conservative
  Exclusive Ownership under `CollisionResistant H`.
* `Cslib.Crypto.CompositeSig.succProbability_deoGame_le`, `buff_deo_of_crhf`,
  `eval_ceoGame_eq_deoGame`, `buffDEO_implies_buffCEO`: universal/strong Exclusive Ownership under
  `CollisionResistant H` and direct implication to `BuffCEO`.
* `Cslib.Crypto.CompositeSig.succProbability_mbsGame_le`, `buff_mbs_of_crhf`: malicious-key
  Message-Bound Signatures under `CollisionResistant H`.
* `Cslib.Crypto.CompositeSig.succProbability_uniformNrRomGame_le`, `buff_uniform_nr_rom`:
  specialized uniform-message (no `aux`, no signing oracle) ROM non-resignability step with
  concrete bound `(Q + 1) / 2 ^ n` (full Cremers et al. 2021 `NR` remains open).
* `Cslib.Crypto.CompositeSig.succProbability_plainCeoGame_unpkBound_eq_one`,
  `not_plainCeo_of_altKey`: missing-PK-binding CEO counterexample.

## References

* C. Cremers, S. Düzlü, R. Fiedler, M. Fischlin, C. Janson, *BUFFing Signature Schemes Beyond
  Unforgeability and the Case of Post-Quantum Signatures*, IEEE S&P 2021 (BUFF transform and
  CEO/DEO/MBS/NR definitions; locator not verified).
* M. Ounsworth, J. Gray, M. Pala, J. Klaußner, S. Fluhrer,
  *Composite Module-Lattice-Based Digital Signature Algorithm (ML-DSA) for Use in X.509 Public Key
  Infrastructure*, [RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), November 2026,
  Sections 2.2 and 3.1-3.3.
-/

@[expose] public section

namespace Cslib.Crypto.CompositeSig

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### BUFF composite domain records and codecs -/

/-- BUFF composite public key (excluding the shared hash-function key `hk`). -/
structure BuffPK where
  /-- Post-quantum component public key. -/
  pqPK : List Bool
  /-- Traditional component public key. -/
  tradPK : List Bool
  deriving DecidableEq, Repr

/-- BUFF composite secret key storing both component signing keys and their public keys so signing
can bind `encBuffPK ⟨pqPK, tradPK⟩` into the transcript hash. -/
structure BuffSK where
  /-- Post-quantum component secret key. -/
  pqSK : List Bool
  /-- Traditional component secret key. -/
  tradSK : List Bool
  /-- Post-quantum component public key. -/
  pqPK : List Bool
  /-- Traditional component public key. -/
  tradPK : List Bool
  deriving DecidableEq, Repr

/-- BUFF composite signature pairing the serialized composite signature with the public-key-bound
transcript digest `h = H(pk, msg)`. -/
structure BuffSigVal where
  /-- Serialized composite signature `encCompositeSig ⟨σ₁, σ₂⟩`. -/
  compSig : List Bool
  /-- Public-key-bound transcript digest `h`. -/
  transcriptTag : List Bool
  deriving DecidableEq, Repr

/-- Output tuple for the Conservative Exclusive Ownership (`CEO`) game. -/
structure BuffCeoOutput where
  /-- Shared message verifying under both `pk₁` and `altPK`. -/
  msg : List Bool
  /-- Shared BUFF signature. -/
  sig : List Bool
  /-- Alternate public key `altPK ≠ pk₁`. -/
  altPK : List Bool
  deriving DecidableEq, Repr

/-- Output tuple for the Destructive Exclusive Ownership (`DEO`) game. -/
structure BuffDeoOutput where
  /-- Message verifying under the honest key `pk₁`. -/
  msg₁ : List Bool
  /-- Message verifying under the alternate key `altPK`. -/
  msg₂ : List Bool
  /-- Shared BUFF signature. -/
  sig : List Bool
  /-- Alternate public key `altPK ≠ pk₁`. -/
  altPK : List Bool
  deriving DecidableEq, Repr

/-- Output tuple for the strong malicious-key Message-Bound Signatures (`MBS`) game. -/
structure BuffMbsOutput where
  /-- First (adversary-chosen) public key. -/
  pk₁ : List Bool
  /-- Second (adversary-chosen) public key. -/
  pk₂ : List Bool
  /-- First message. -/
  msg₁ : List Bool
  /-- Second message (`msg₁ ≠ msg₂`). -/
  msg₂ : List Bool
  /-- Shared BUFF signature. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `BuffPK`. -/
dec_structure encBuffPK buffPKDecoder : BuffPK where
  pqPK : Decoder.bits,
  tradPK : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffSK`. -/
dec_structure encBuffSK buffSKDecoder : BuffSK where
  pqSK : Decoder.bits,
  tradSK : Decoder.bits,
  pqPK : Decoder.bits,
  tradPK : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffSigVal`. -/
dec_structure encBuffSig buffSigDecoder : BuffSigVal where
  compSig : Decoder.bits,
  transcriptTag : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffCeoOutput`. -/
dec_structure encBuffCeoOutput buffCeoOutputDecoder : BuffCeoOutput where
  msg : Decoder.bits,
  sig : Decoder.bits,
  altPK : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffDeoOutput`. -/
dec_structure encBuffDeoOutput buffDeoOutputDecoder : BuffDeoOutput where
  msg₁ : Decoder.bits,
  msg₂ : Decoder.bits,
  sig : Decoder.bits,
  altPK : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffMbsOutput`. -/
dec_structure encBuffMbsOutput buffMbsOutputDecoder : BuffMbsOutput where
  pk₁ : Decoder.bits,
  pk₂ : Decoder.bits,
  msg₁ : Decoder.bits,
  msg₂ : Decoder.bits,
  sig : Decoder.bits

/-! ### Injective public-key-bound hash input -/

/-- Canonical injective encoding of `(pk, msg)` fed into the BUFF transcript hash. -/
def buffInput (pkBits msg : List Bool) : List Bool :=
  encProd encBits encBits (pkBits, msg)

@[simp, scoped grind =] theorem undelimit_buffInput (pkBits msg : List Bool) :
    undelimit (buffInput pkBits msg) = pkBits := by
  simp [buffInput]

@[simp, scoped grind =] theorem dropDelimited_buffInput (pkBits msg : List Bool) :
    dropDelimited (buffInput pkBits msg) = msg := by
  simp [buffInput]

/-- `buffInput` is injective in both the public key and the message. -/
theorem buffInput_injective {pk₁ pk₂ m₁ m₂ : List Bool}
    (h : buffInput pk₁ m₁ = buffInput pk₂ m₂) : pk₁ = pk₂ ∧ m₁ = m₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg undelimit h
  · simpa using congrArg dropDelimited h

/-! ### BUFF-transformed composite signature algorithms -/

section BuffAlgorithms

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- BUFF composite key generation: independently generate `(pk₁, sk₁) ← S₁.keyGen n` and
`(pk₂, sk₂) ← S₂.keyGen n`, storing the public keys inside `BuffSK`. -/
noncomputable def buffKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let (pk₁, sk₁) ← S₁.keyGen n
  let (pk₂, sk₂) ← S₂.keyGen n
  return (encBuffPK ⟨pk₁, pk₂⟩, encBuffSK ⟨sk₁, sk₂, pk₁, pk₂⟩)

/-- BUFF composite signing with pre-hash key `hk`: as a library-hardening guard beyond the
abstract Cremers et al. (2021) transform, validate canonical `BuffSK` framing
(`sk == encBuffSK (buffSKDecoder.decode sk)`, failing closed to `pure []` otherwise), compute
`h = H hk (buffInput pk msg)`, sign `tag ++ h` under both `S₁` and `S₂`, and return
`encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, h⟩`. -/
def buffSign (hk sk msg : List Bool) : ProbComp (List Bool) :=
  let skRec := buffSKDecoder.decode sk
  if sk == encBuffSK skRec then do
    let pkBits := encBuffPK ⟨skRec.pqPK, skRec.tradPK⟩
    let h := H hk (buffInput pkBits msg)
    let m' := tag ++ h
    let σ₁ ← S₁.sign skRec.pqSK m'
    let σ₂ ← S₂.sign skRec.tradSK m'
    return encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, h⟩
  else
    pure []

/-- BUFF composite verification given an already-computed transcript digest `h` (used by both the
standard-model verifier `buffVerify` and the random-oracle verifier in `uniformNrRomGame`).
As a library-hardening guard beyond the abstract Cremers et al. (2021) transform, enforces
canonical framing on the public key (`pk == encBuffPK pkRec`), signature
(`sig == encBuffSig sigRec`), and inner composite signature
(`sigRec.compSig == encCompositeSig compRec`) alongside `sigRec.transcriptTag == h` and both
component verifications. -/
def buffVerifyWithDigest (pk h sig : List Bool) : Bool :=
  let pkRec := buffPKDecoder.decode pk
  let sigRec := buffSigDecoder.decode sig
  let compRec := compositeSigDecoder.decode sigRec.compSig
  let m' := tag ++ h
  (pk == encBuffPK pkRec) && (sig == encBuffSig sigRec) && (sigRec.transcriptTag == h) &&
    (sigRec.compSig == encCompositeSig compRec) &&
    S₁.verify pkRec.pqPK m' compRec.pqSig && S₂.verify pkRec.tradPK m' compRec.tradSig

/-- Standard-model BUFF composite verification under hash key `hk`. -/
def buffVerify (hk pk msg sig : List Bool) : Bool :=
  buffVerifyWithDigest S₁ S₂ tag pk (H hk (buffInput pk msg)) sig

/-- If `buffVerifyWithDigest` accepts, then the signature's embedded `transcriptTag` equals `h`. -/
theorem transcriptTag_eq_of_buffVerifyWithDigest {pk h sig : List Bool}
    (hver : buffVerifyWithDigest S₁ S₂ tag pk h sig = true) :
    (buffSigDecoder.decode sig).transcriptTag = h := by
  unfold buffVerifyWithDigest at hver
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  exact hver.1.1.1.2

/-- If `buffVerify` accepts `(pk, msg, sig)` under `hk`, then
`(buffSigDecoder.decode sig).transcriptTag` equals `H hk (buffInput pk msg)`. -/
theorem transcriptTag_eq_of_buffVerify {hk pk msg sig : List Bool}
    (hver : buffVerify S₁ S₂ H tag hk pk msg sig = true) :
    (buffSigDecoder.decode sig).transcriptTag = H hk (buffInput pk msg) :=
  transcriptTag_eq_of_buffVerifyWithDigest S₁ S₂ tag hver

/-- Completeness of `buffKeyGen` / `buffSign` / `buffVerify`. -/
theorem verify_sign_buff (n : ℕ) (hk pk sk : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (buffKeyGen S₁ S₂ n)).support)
    (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (buffSign S₁ S₂ H tag hk sk msg)).support) :
    buffVerify S₁ S₂ H tag hk pk msg sig = true := by
  supp_cases hkeys [buffKeyGen] with ⟨⟨pk₁, sk₁⟩, h₁, ⟨pk₂, sk₂⟩, h₂, hpair⟩
  obtain ⟨rfl, rfl⟩ := hpair
  simp only [buffSign, buffSKDecoder.decode_enc, beq_self_eq_true, ↓reduceIte] at hsig
  supp_cases hsig with ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
  unfold buffVerify buffVerifyWithDigest
  rw [buffPKDecoder.decode_enc, buffSigDecoder.decode_enc]
  dsimp only
  rw [compositeSigDecoder.decode_enc]
  simp only [beq_self_eq_true, Bool.true_and]
  rw [S₁.verify_sign n pk₁ sk₁ h₁ _ σ₁ hσ₁, S₂.verify_sign n pk₂ sk₂ h₂ _ σ₂ hσ₂]
  rfl

@[program_certificate]
theorem isPPTOn_buffKeyGen :
    IsPPTOn encUnary (encProd encBits encBits) (buffKeyGen S₁ S₂) := by
  have _ := S₁.keyGen_ppt
  have _ := S₂.keyGen_ppt
  realize_ppt [buffKeyGen]

/-- Named encoding for the triple `(hk, sk, msg)` passed to `buffSign`. -/
abbrev encBuffSignInput : (List Bool × (List Bool × List Bool)) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Named encoding for the quadruple `(hk, pk, msg, sig)` passed to `buffVerify`. -/
abbrev encBuffVerifyInput : (List Bool × (List Bool × (List Bool × List Bool))) ↪ List Bool :=
  encProd encBits encBuffSignInput

@[program_certificate]
theorem isPPTOn_buffSign
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn encBuffSignInput encBits
      (fun ⟨hk, sk, msg⟩ => buffSign S₁ S₂ H tag hk sk msg) := by
  have _ := S₁.sign_ppt
  have _ := S₂.sign_ppt
  realize_ppt [buffSign, buffInput]

@[fun_prop]
theorem computableInPolyTime_buffVerify
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun ⟨hk, pk, msg, sig⟩ => buffVerify S₁ S₂ H tag hk pk msg sig)
      encBuffVerifyInput encBool := by
  have _ := S₁.verify_polyTime
  have _ := S₂.verify_polyTime
  realize_ppt [buffVerify, buffVerifyWithDigest, buffInput]

/-- Stateful BUFF signing oracle under hash key `hk` and secret key `sk` (logs queried messages). -/
def buffSigningOracle (hk sk : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queried => do
    let sig ← buffSign S₁ S₂ H tag hk sk request.2
    return (sig, request.2 :: queried)

/-- Running an oracle-PPT adversary against `buffSigningOracle` is uniformly strict PPT in
`(n, hk, pk, sk)`. -/
private theorem isPPTOn_run_buffSigningOracle {β : Type} {outEnc : β ↪ List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : ℕ → List Bool → FunctionOracleComp Unit β}
    (hadversary : IsOraclePPT outEnc adversary) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encBits)))
      (encProd outEnc (encList encBits))
      (fun caller : ℕ × (List Bool × (List Bool × List Bool)) =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (buffSigningOracle S₁ S₂ H tag caller.2.1 caller.2.2.2))
          (adversary caller.1 (encProd encBits encBits (caller.2.2.1, caller.2.1)))).run []) := by
  have hsign := isPPTOn_buffSign S₁ S₂ H tag hH
  obtain ⟨c, d, hlen⟩ := hsign.length_le
  apply hadversary.run_interpret_preprocess
    (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × (List Bool × (List Bool × List Bool)) =>
      (caller.1, encProd encBits encBits (caller.2.2.1, caller.2.1)))
    (initial := fun _ => ([] : List (List Bool)))
    (resources := fun caller query =>
      4 * (c * (4 * (caller.2.1.length + caller.2.2.2.length + query.length) + 8) ^ d) +
        8 * query.length + 12)
    (by realize_ppt)
    (by
      simp only [buffSigningOracle]
      realize_ppt)
    (by fun_prop) (fun _ _ => True) (fun _ => trivial) (by fun_prop)
  intro caller request queried _ result hresult
  dsimp only [buffSigningOracle] at hresult
  supp_cases hresult with ⟨sig, hsig, rfl⟩
  have hsigLen := hlen (caller.2.1, (caller.2.2.2, request.2)) sig hsig
  have hdom : (encProd encBits (encProd encBits encBits)
      (caller.2.1, (caller.2.2.2, request.2))).length + 1 ≤
      4 * (caller.2.1.length + caller.2.2.2.length + request.2.length) + 8 := by
    enc_len
  have hsig_le : sig.length ≤
      c * (4 * (caller.2.1.length + caller.2.2.2.length + request.2.length) + 8) ^ d :=
    hsigLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hdom d))
  refine ⟨trivial, by dsimp only; omega, ?_⟩
  enc_len

end BuffAlgorithms

/-! ### `CEO`, `DEO`, and `MBS` games and CRHF reductions -/

section CRHFProperties

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- Adaptive oracle adversary for the `CEO` game. -/
abbrev BuffCeoAdversary := ℕ → List Bool → FunctionOracleComp Unit BuffCeoOutput

/-- Adaptive oracle adversary for the `DEO` game. -/
abbrev BuffDeoAdversary := ℕ → List Bool → FunctionOracleComp Unit BuffDeoOutput

/-- Non-oracle PPT adversary for the strong malicious-key `MBS` game. -/
abbrev BuffMbsAdversary := ℕ → List Bool → ProbComp BuffMbsOutput

/-- **Conservative Exclusive Ownership (`CEO`) game** (Cremers et al., IEEE S&P 2021; locator not
verified): sample `hk ← {0, 1}^n` and honest `(pk₁, sk₁) ← buffKeyGen n`, give `adversary`
`(pk₁, hk)` and oracle access to `buffSigningOracle hk sk₁`, and accept iff `altPK ≠ pk₁` and
`sig` verifies `msg` under both `pk₁` and `altPK`. -/
noncomputable def ceoGame (adversary : BuffCeoAdversary) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (pk₁, sk₁) ← buffKeyGen S₁ S₂ n
  let (out, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (buffSigningOracle S₁ S₂ H tag hk sk₁))
    (adversary n (encProd encBits encBits (pk₁, hk)))).run []
  return (out.altPK != pk₁) &&
    buffVerify S₁ S₂ H tag hk pk₁ out.msg out.sig &&
    buffVerify S₁ S₂ H tag hk out.altPK out.msg out.sig

/-- Conservative Exclusive Ownership (`BuffCEO`) security predicate against all uniform strict
oracle-PPT adversaries. -/
def BuffCEO : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (ceoGame S₁ S₂ H tag adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBuffCeoOutput)

/-- **Universal / Strong Destructive Exclusive Ownership (`DEO` / `UEO`) game** (novel to this
library; strengthens Cremers et al.'s `DEO`, IEEE S&P 2021, locator not verified, by omitting
`msg₁ ≠ msg₂` so it captures `UEO = CEO ∧ DEO`): sample `hk ← {0, 1}^n` and honest
`(pk₁, sk₁) ← buffKeyGen n`, give `adversary` `(pk₁, hk)` and signing oracle access, and accept iff
`altPK ≠ pk₁` and `sig` verifies `msg₁` under `pk₁` and `msg₂` under `altPK` (allowing both
`msg₁ = msg₂` and `msg₁ ≠ msg₂`). -/
noncomputable def deoGame (adversary : BuffDeoAdversary) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (pk₁, sk₁) ← buffKeyGen S₁ S₂ n
  let (out, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (buffSigningOracle S₁ S₂ H tag hk sk₁))
    (adversary n (encProd encBits encBits (pk₁, hk)))).run []
  return (out.altPK != pk₁) &&
    buffVerify S₁ S₂ H tag hk pk₁ out.msg₁ out.sig &&
    buffVerify S₁ S₂ H tag hk out.altPK out.msg₂ out.sig

/-- Universal / strong Exclusive Ownership (`BuffDEO`, novel to this library): omits `msg₁ ≠ msg₂`
relative to Cremers et al.'s `DEO` (capturing `UEO = CEO ∧ DEO`), so `BuffDEO` is strictly
stronger than standard `DEO` and directly implies `BuffCEO` (`buffDEO_implies_buffCEO`). -/
def BuffDEO : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (deoGame S₁ S₂ H tag adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBuffDeoOutput)

/-- **Strong malicious-key Message-Bound Signatures (`MBS`) game** (Cremers et al., IEEE S&P 2021;
locator not verified): sample `hk ← {0, 1}^n`, run `adversary n hk`, and accept iff `msg₁ ≠ msg₂`
and `sig` verifies both `(pk₁, msg₁)` and `(pk₂, msg₂)` under `hk` (even for adversary-chosen keys
`pk₁, pk₂`). -/
noncomputable def mbsGame (adversary : BuffMbsAdversary) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let out ← adversary n hk
  return (out.msg₁ != out.msg₂) &&
    buffVerify S₁ S₂ H tag hk out.pk₁ out.msg₁ out.sig &&
    buffVerify S₁ S₂ H tag hk out.pk₂ out.msg₂ out.sig

/-- Message-Bound Signatures (`BuffMBS`) security predicate against all uniform strict PPT
adversaries. -/
def BuffMBS : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (mbsGame S₁ S₂ H tag adversary n))
    (fun _ _ => PMF.pure false)
    (IsPPT encBuffMbsOutput)

/-- Explicit collision-finding reduction from `BuffCEO` to `CollisionResistant H`. -/
noncomputable def ceoToCollisionFinder (adversary : BuffCeoAdversary) : CollisionFinder :=
  fun n hk => do
    let (pk₁, sk₁) ← buffKeyGen S₁ S₂ n
    let (out, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (buffSigningOracle S₁ S₂ H tag hk sk₁))
      (adversary n (encProd encBits encBits (pk₁, hk)))).run []
    return (buffInput pk₁ out.msg, buffInput out.altPK out.msg)

/-- Explicit collision-finding reduction from `BuffDEO` to `CollisionResistant H`. -/
noncomputable def deoToCollisionFinder (adversary : BuffDeoAdversary) : CollisionFinder :=
  fun n hk => do
    let (pk₁, sk₁) ← buffKeyGen S₁ S₂ n
    let (out, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (buffSigningOracle S₁ S₂ H tag hk sk₁))
      (adversary n (encProd encBits encBits (pk₁, hk)))).run []
    return (buffInput pk₁ out.msg₁, buffInput out.altPK out.msg₂)

/-- Explicit collision-finding reduction from `BuffMBS` to `CollisionResistant H`. -/
def mbsToCollisionFinder (adversary : BuffMbsAdversary) : CollisionFinder :=
  fun n hk => do
    let out ← adversary n hk
    return (buffInput out.pk₁ out.msg₁, buffInput out.pk₂ out.msg₂)

/-- `ceoToCollisionFinder` is uniformly strict PPT whenever `adversary` is oracle-PPT. -/
@[program_certificate]
theorem isPPT_ceoToCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : BuffCeoAdversary}
    (hadversary : IsOraclePPT encBuffCeoOutput adversary) :
    IsPPT (encProd encBits encBits) (ceoToCollisionFinder S₁ S₂ H tag adversary) := by
  have _ := isPPTOn_buffKeyGen S₁ S₂
  have _ := isPPTOn_run_buffSigningOracle S₁ S₂ H tag hH hadversary
  realize_ppt [ceoToCollisionFinder, buffInput]

/-- `deoToCollisionFinder` is uniformly strict PPT whenever `adversary` is oracle-PPT. -/
@[program_certificate]
theorem isPPT_deoToCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : BuffDeoAdversary}
    (hadversary : IsOraclePPT encBuffDeoOutput adversary) :
    IsPPT (encProd encBits encBits) (deoToCollisionFinder S₁ S₂ H tag adversary) := by
  have _ := isPPTOn_buffKeyGen S₁ S₂
  have _ := isPPTOn_run_buffSigningOracle S₁ S₂ H tag hH hadversary
  realize_ppt [deoToCollisionFinder, buffInput]

/-- `mbsToCollisionFinder` is uniformly strict PPT whenever `adversary` is PPT. -/
@[program_certificate]
theorem isPPT_mbsToCollisionFinder {adversary : BuffMbsAdversary}
    (hadversary : IsPPT encBuffMbsOutput adversary) :
    IsPPT (encProd encBits encBits) (mbsToCollisionFinder adversary) := by
  have _ := hadversary.on
  realize_ppt [mbsToCollisionFinder, buffInput]

/-- Shared pointwise collision extraction helper for `CEO`, `DEO`, and `MBS`: whenever two
distinct `(pk, msg)` pairs verify the same BUFF signature under `hk`, their `buffInput` encodings
form a hash collision for `H`. -/
private theorem buff_collision_pointwise_le {n : ℕ} {hk pk₁ msg₁ pk₂ msg₂ sig : List Bool}
    {distinguish : Bool} (hne : distinguish = true → buffInput pk₁ msg₁ ≠ buffInput pk₂ msg₂) :
    Game.succProbability (PMF.pure (distinguish &&
        buffVerify S₁ S₂ H tag hk pk₁ msg₁ sig &&
        buffVerify S₁ S₂ H tag hk pk₂ msg₂ sig)) ≤
      Game.succProbability (PMF.pure
        (isCollision H (fun _ _ => true) n hk (buffInput pk₁ msg₁) (buffInput pk₂ msg₂))) := by
  cases hwin : (distinguish &&
      buffVerify S₁ S₂ H tag hk pk₁ msg₁ sig &&
      buffVerify S₁ S₂ H tag hk pk₂ msg₂ sig)
  · simp [Game.succProbability]
  · simp only [Bool.and_eq_true] at hwin
    obtain ⟨⟨hd, hv₁⟩, hv₂⟩ := hwin
    have hH₁ := transcriptTag_eq_of_buffVerify S₁ S₂ H tag hv₁
    have hH₂ := transcriptTag_eq_of_buffVerify S₁ S₂ H tag hv₂
    have hcol : isCollision H (fun _ _ => true) n hk
        (buffInput pk₁ msg₁) (buffInput pk₂ msg₂) = true := by
      simp [isCollision, hne hd, hH₁.symm.trans hH₂]
    rw [hcol]

/-- **Concrete `CEO` reduction (loss 1):** winning `ceoGame` directly yields a collision for `H`
via `ceoToCollisionFinder`. -/
theorem succProbability_ceoGame_le (adversary : BuffCeoAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (ceoGame S₁ S₂ H tag adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true) (ceoToCollisionFinder S₁ S₂ H tag adversary) n)) := by
  simp only [ceoGame, collisionGame, ceoToCollisionFinder, BitString.eval_sampleList, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun hk _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨pk₁, _⟩ _ =>
      Game.succProbability_bind_mono_on_support _ fun ⟨out, _⟩ _ =>
        buff_collision_pointwise_le S₁ S₂ H tag fun hd heq =>
          bne_iff_ne.mp hd (buffInput_injective heq).1.symm

/-- **Asymptotic `BuffCEO` theorem:** the BUFF composite transform achieves Conservative Exclusive
Ownership whenever `H` is collision-resistant (Cremers et al., IEEE S&P 2021; locator not
verified). -/
theorem buff_ceo_of_crhf
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H) :
    BuffCEO S₁ S₂ H tag := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hcol := hCR.negligible (ceoToCollisionFinder S₁ S₂ H tag adversary)
    (isPPT_ceoToCollisionFinder S₁ S₂ H tag hH hadversary)
  negligible using fun n => succProbability_ceoGame_le S₁ S₂ H tag adversary n

/-- **Concrete `DEO` reduction (loss 1):** winning `deoGame` directly yields a collision for `H`
via `deoToCollisionFinder`. -/
theorem succProbability_deoGame_le (adversary : BuffDeoAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (deoGame S₁ S₂ H tag adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true) (deoToCollisionFinder S₁ S₂ H tag adversary) n)) := by
  simp only [deoGame, collisionGame, deoToCollisionFinder, BitString.eval_sampleList, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun hk _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨pk₁, _⟩ _ =>
      Game.succProbability_bind_mono_on_support _ fun ⟨out, _⟩ _ =>
        buff_collision_pointwise_le S₁ S₂ H tag fun hd heq =>
          bne_iff_ne.mp hd (buffInput_injective heq).1.symm

/-- **Asymptotic `BuffDEO` theorem:** the BUFF composite transform achieves universal/strong
Exclusive Ownership (`UEO = CEO ∧ DEO`, omitting `msg₁ ≠ msg₂`) whenever `H` is
collision-resistant (Cremers et al., IEEE S&P 2021; locator not verified). -/
theorem buff_deo_of_crhf
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H) :
    BuffDEO S₁ S₂ H tag := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hcol := hCR.negligible (deoToCollisionFinder S₁ S₂ H tag adversary)
    (isPPT_deoToCollisionFinder S₁ S₂ H tag hH hadversary)
  negligible using fun n => succProbability_deoGame_le S₁ S₂ H tag adversary n

/-- Embed a `CEO` adversary into a `DEO` adversary by duplicating `msg` into `(msg, msg)`. -/
def ceoToDeoAdversary (adversary : BuffCeoAdversary) : BuffDeoAdversary :=
  fun n aux => do
    let out ← adversary n aux
    return ⟨out.msg, out.msg, out.sig, out.altPK⟩

/-- `ceoToDeoAdversary` preserves `IsOraclePPT`. -/
theorem isOraclePPT_ceoToDeoAdversary {adversary : BuffCeoAdversary}
    (hadversary : IsOraclePPT encBuffCeoOutput adversary) :
    IsOraclePPT encBuffDeoOutput (ceoToDeoAdversary adversary) := by
  realize_ppt [ceoToDeoAdversary]

/-- Exact game equivalence embedding `ceoGame` into `deoGame` via `ceoToDeoAdversary`: together
with `isOraclePPT_ceoToDeoAdversary`, any `BuffDEO`-secure scheme is `BuffCEO`-secure. -/
theorem eval_ceoGame_eq_deoGame (adversary : BuffCeoAdversary) (n : ℕ) :
    ProbComp.eval (ceoGame S₁ S₂ H tag adversary n) =
      ProbComp.eval (deoGame S₁ S₂ H tag (ceoToDeoAdversary adversary) n) := by
  simp only [ceoGame, deoGame, ceoToDeoAdversary, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, pmf_norm]

/-- Structural hierarchy helper: because `deoGame` omits `msg₁ ≠ msg₂` (`UEO = CEO ∧ DEO`),
`eval_ceoGame_eq_deoGame` and `isOraclePPT_ceoToDeoAdversary` lift `BuffDEO` directly to
`BuffCEO`. -/
theorem buffDEO_implies_buffCEO (hDEO : BuffDEO S₁ S₂ H tag) : BuffCEO S₁ S₂ H tag := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hneg := hDEO.negligible_succProbability (ceoToDeoAdversary adversary)
    (isOraclePPT_ceoToDeoAdversary hadversary)
  simpa only [eval_ceoGame_eq_deoGame] using hneg

/-- **Concrete `MBS` reduction (loss 1):** winning the malicious-key `mbsGame` directly yields a
collision for `H` via `mbsToCollisionFinder`. -/
theorem succProbability_mbsGame_le (adversary : BuffMbsAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (mbsGame S₁ S₂ H tag adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true) (mbsToCollisionFinder adversary) n)) := by
  simp only [mbsGame, collisionGame, mbsToCollisionFinder, BitString.eval_sampleList, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun hk _ =>
    Game.succProbability_bind_mono_on_support _ fun out _ =>
      buff_collision_pointwise_le S₁ S₂ H tag fun hd heq =>
        bne_iff_ne.mp hd (buffInput_injective heq).2

/-- **Asymptotic `BuffMBS` theorem:** the BUFF composite transform achieves malicious-key
Message-Bound Signatures whenever `H` is collision-resistant (Cremers et al., IEEE S&P 2021;
locator not verified). -/
theorem buff_mbs_of_crhf (hCR : CollisionResistant H) : BuffMBS S₁ S₂ H tag := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hcol := hCR.negligible (mbsToCollisionFinder adversary)
    (isPPT_mbsToCollisionFinder hadversary)
  negligible using fun n => succProbability_mbsGame_le S₁ S₂ H tag adversary n

end CRHFProperties

/-! ### Specialized Uniform-Message Non-Resignability in the Random Oracle Model -/

section NonResignabilityROM

/-- Adaptive random-oracle adversary for `uniformNrRomGame`: given `(pk, sigStar)` for a hidden
uniform `n`-bit message `mStar` (with no auxiliary leakage `aux` and no signing oracle) and oracle
access to the `n`-bit random oracle, outputs `(pk', sig')`. -/
abbrev NRAdversary := ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool)

/-- Lazy `n`-bit random oracle over `ProbComp` backed by an association list. -/
noncomputable def nrRoOracle (n : ℕ) (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun cache =>
    match cache.lookup request.2 with
    | some digest => pure (digest, cache)
    | none => do
      let digest ← BitString.sampleList n
      return (digest, (request.2, digest) :: cache)

/-- Specialized uniform-message ROM non-resignability game that falls short of full Cremers et al.
(IEEE S&P 2021) BUFF Non-Resignability (`NR`, which remains open): instead of an arbitrary
unpredictable message/auxiliary-leakage sampler `(mStar, aux)` and a signing oracle, this step
fixes a uniformly random hidden message `mStar ← {0, 1}^n` with no auxiliary leakage `aux` and no
signing oracle. Samples `(pk, sk) ← buffKeyGen n`, `mStar ← {0, 1}^n`, and random-oracle digest
`hStar ← {0, 1}^n` at `qStar = buffInput pk mStar`; signs `tag ++ hStar` with both components to
form `sigStar`; runs `adversary` on `(pk, sigStar)` with RO access initialized to
`[(qStar, hStar)]`; and accepts iff `pk' ≠ pk` and `buffVerifyWithDigest` accepts `(pk', h', sig')`
where `h'` is returned by the same RO on `buffInput pk' mStar`. -/
noncomputable def uniformNrRomGame (S₁ S₂ : WordSignatureScheme) (tag : List Bool)
    (adversary : NRAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← buffKeyGen S₁ S₂ n
  let skRec := buffSKDecoder.decode sk
  let mStar ← BitString.sampleList n
  let hStar ← BitString.sampleList n
  let σ₁ ← S₁.sign skRec.pqSK (tag ++ hStar)
  let σ₂ ← S₂.sign skRec.tradSK (tag ++ hStar)
  let sigStar := encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩
  let qStar := buffInput pk mStar
  let ((pk', sig'), cache) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j)) (nrRoOracle n))
    (adversary n (encProd encBits encBits (pk, sigStar)))).run [(qStar, hStar)]
  let (h', _) ← (nrRoOracle n ((), buffInput pk' mStar)).run cache
  return (pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig'

/-- Specialized uniform-message ROM non-resignability predicate (`BuffUniformNRROM`) that falls
short of full Cremers et al. (IEEE S&P 2021) BUFF Non-Resignability (`NR`, which remains open),
requiring `uniformNrRomGame` (uniform `mStar ← {0, 1}^n`, no auxiliary leakage `aux`, and no
signing oracle) to have negligible success probability against all uniform strict oracle-PPT
adversaries. -/
def BuffUniformNRROM (S₁ S₂ : WordSignatureScheme) (tag : List Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (uniformNrRomGame S₁ S₂ tag adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

private theorem eval_nrRoOracle (n : ℕ) (q : Unit × List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp.eval (nrRoOracle n q cache) = ROBitString.roDistHandler n q cache := by
  unfold nrRoOracle ROBitString.roDistHandler memoize
  cases h : cache.lookup q.2 <;> simp [BitString.eval_sampleList, pmf_norm, PMF.map]

/-- Concrete query-bounded ROM step for `uniformNrRomGame` (falling short of full Cremers et al.,
IEEE S&P 2021, BUFF Non-Resignability `NR` by fixing uniform `mStar ← {0, 1}^n` with no auxiliary
leakage `aux` and no signing oracle; full `NR` remains open): for every adversary whose calls on
supported `(pk, sigStar)` inputs are `Q`-query-bounded, `uniformNrRomGame` succeeds with
probability at most `((Q + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)`. -/
theorem succProbability_uniformNrRomGame_le (S₁ S₂ : WordSignatureScheme) (tag : List Bool)
    (adversary : NRAdversary) (n Q : ℕ)
    (hQ : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (buffKeyGen S₁ S₂ n)).support →
      ∀ hStar, hStar.length = n →
        ∀ σ₁, σ₁ ∈
          (ProbComp.eval (S₁.sign (buffSKDecoder.decode sk).pqSK (tag ++ hStar))).support →
        ∀ σ₂, σ₂ ∈
          (ProbComp.eval (S₂.sign (buffSKDecoder.decode sk).tradSK (tag ++ hStar))).support →
          (adversary n (encProd encBits encBits
            (pk, encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩))).IsQueryBounded Q) :
    Game.succProbability (ProbComp.eval (uniformNrRomGame S₁ S₂ tag adversary n)) ≤
      ((Q + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n) := by
  rw [Game.succProbability_le_iff_apply_true_le]
  have hcast : (((((Q + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) : ℝ≥0) : ℝ≥0∞) =
      (Q : ℝ≥0∞) * (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ + (1 : ℝ≥0∞) / 2 ^ n := by
    simp [ENNReal.coe_mul, ENNReal.coe_pow, one_div, add_mul]
  rw [hcast]
  simp only [uniformNrRomGame, ProbOracleComp.eval_run_interpret, BitString.eval_sampleList,
    pmf_norm]
  simp only [StateT.run, eval_nrRoOracle]
  refine PMF.bind_apply_le_on_support _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun hStar hhStar => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun σ₁ hσ₁ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun σ₂ hσ₂ => ?_
  simp only [BitString.uniformList, PMF.bind_map, Function.comp_def]
  simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
    ROBitString.ro_bind_check_le_with_init (α := BitString n) n
      (fun a => [(buffInput pk (List.ofFn a), hStar)])
      (fun a out c => (ROBitString.roDistHandler n ((), buffInput out.1 (List.ofFn a)) c).bind
        fun r => PMF.pure ((out.1 != pk) && buffVerifyWithDigest S₁ S₂ tag out.1 r.1 out.2))
      (fun k a => dropDelimited k = List.ofFn a)
      (fun _ _ h₁ _ h₂ => List.ofFn_injective (h₁.symm.trans h₂))
      (fun a e he => (List.mem_singleton.mp he) ▸ dropDelimited_buffInput pk (List.ofFn a))
      (p₀ := (1 : ℝ≥0∞) / 2 ^ n)
      (fun a ⟨pk', sig'⟩ pre hmiss => by
        by_cases hpk : pk' = pk
        · subst hpk
          simp [ROBitString.roDistHandler]
        · have hqNe : buffInput pk' (List.ofFn a) ≠ buffInput pk (List.ofFn a) := fun h =>
            hpk (buffInput_injective h).1
          have hpre : pre.lookup (buffInput pk' (List.ofFn a)) = none :=
            List.lookup_eq_none_iff.mpr fun e he => bne_iff_ne.mpr fun h =>
              hmiss e he (by rw [← h, dropDelimited_buffInput])
          have hlook : (pre ++ [(buffInput pk (List.ofFn a), hStar)]).lookup
              (buffInput pk' (List.ofFn a)) = none := by
            simp [List.lookup_append, hpre, beq_false_of_ne hqNe]
          simp only [ROBitString.roDistHandler, Cslib.memoize_of_none _ _ _ hlook,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
          calc ((BitString.uniformList n).bind fun h' =>
                  PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')) true
              ≤ ((BitString.uniformList n).bind fun h' =>
                  PMF.pure (decide ((buffSigDecoder.decode sig').transcriptTag = h'))) true :=
                PMF.bind_apply_mono_on_support _ true fun h' _ => by
                  cases hv : ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')
                  · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
                  · simp only [transcriptTag_eq_of_buffVerifyWithDigest S₁ S₂ tag
                      (Bool.and_eq_true_iff.mp hv).2, decide_true, le_rfl]
            _ = BitString.uniformList n (buffSigDecoder.decode sig').transcriptTag := by
                  simp only [PMF.bind_apply, PMF.pure_apply]
                  rw [tsum_eq_single (buffSigDecoder.decode sig').transcriptTag]
                  · simp
                  · intro b hb
                    simp [Ne.symm hb]
            _ ≤ (1 : ℝ≥0∞) / 2 ^ n := BitString.uniformList_apply_le n _)
      (adversary n (encProd encBits encBits
        (pk, encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩)))
      (hQ pk sk hkeys hStar (BitString.length_of_mem_support_uniformList hhStar) σ₁ hσ₁ σ₂ hσ₂)

/-- Polynomial length bound on the auxiliary input `(pk, sigStar)` handed to `NRAdversary`. -/
private theorem exists_nr_aux_length_bound (S₁ S₂ : WordSignatureScheme) (tag : List Bool) :
    ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧
      ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (buffKeyGen S₁ S₂ n)).support →
        ∀ hStar, hStar.length = n →
          ∀ σ₁, σ₁ ∈
            (ProbComp.eval (S₁.sign (buffSKDecoder.decode sk).pqSK (tag ++ hStar))).support →
          ∀ σ₂, σ₂ ∈
            (ProbComp.eval (S₂.sign (buffSKDecoder.decode sk).tradSK (tag ++ hStar))).support →
            (encProd encBits encBits
              (pk, encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩)).length ≤ L n := by
  obtain ⟨cK, dK, hK⟩ := (isPPTOn_buffKeyGen S₁ S₂).length_le
  obtain ⟨c₁, d₁, h₁⟩ := S₁.sign_ppt.length_le
  obtain ⟨c₂, d₂, h₂⟩ := S₂.sign_ppt.length_le
  let skCap (n : ℕ) : ℕ := cK * (n + 1) ^ dK
  let s₁Cap (n : ℕ) : ℕ := c₁ * (2 * skCap n + tag.length + n + 4) ^ d₁
  let s₂Cap (n : ℕ) : ℕ := c₂ * (2 * skCap n + tag.length + n + 4) ^ d₂
  let L (n : ℕ) : ℕ := 2 * skCap n + 4 * s₁Cap n + 2 * s₂Cap n + 2 * n + 16
  refine ⟨L, by dsimp only [L, s₁Cap, s₂Cap, skCap]; fun_prop, ?_⟩
  intro n pk sk hkeys hStar hhStar σ₁ hσ₁ σ₂ hσ₂
  have hkeysLen := hK n (pk, sk) hkeys
  supp_cases hkeys [buffKeyGen] with ⟨⟨pk₁, sk₁⟩, _, ⟨pk₂, sk₂⟩, _, hpair⟩
  obtain ⟨rfl, rfl⟩ := hpair
  have hpkLen : (encBuffPK ⟨pk₁, pk₂⟩).length ≤ skCap n :=
    (show (encBuffPK ⟨pk₁, pk₂⟩).length ≤
        (encProd encBits encBits (encBuffPK ⟨pk₁, pk₂⟩, encBuffSK ⟨sk₁, sk₂, pk₁, pk₂⟩)).length by
      enc_len).trans (by simpa [skCap] using hkeysLen)
  have hskLen : (encBuffSK ⟨sk₁, sk₂, pk₁, pk₂⟩).length ≤ skCap n :=
    (show (encBuffSK ⟨sk₁, sk₂, pk₁, pk₂⟩).length ≤
        (encProd encBits encBits (encBuffPK ⟨pk₁, pk₂⟩, encBuffSK ⟨sk₁, sk₂, pk₁, pk₂⟩)).length by
      enc_len).trans (by simpa [skCap] using hkeysLen)
  rw [buffSKDecoder.decode_enc] at hσ₁ hσ₂
  have hsk₁ : sk₁.length ≤ skCap n :=
    (show sk₁.length ≤ (encBuffSK ⟨sk₁, sk₂, pk₁, pk₂⟩).length by enc_len [encBuffSK_apply]).trans
      hskLen
  have hsk₂ : sk₂.length ≤ skCap n :=
    (show sk₂.length ≤ (encBuffSK ⟨sk₁, sk₂, pk₁, pk₂⟩).length by enc_len [encBuffSK_apply]).trans
      hskLen
  have hdom : ∀ {k : List Bool}, k.length ≤ skCap n →
      (encProd encBits encBits (k, tag ++ hStar)).length + 1 ≤
        2 * skCap n + tag.length + n + 4 := fun {k} hk => by
    have : (tag ++ hStar).length = tag.length + n := by simp [hhStar]
    enc_len
  have hσ₁Len : σ₁.length ≤ s₁Cap n :=
    (h₁ (sk₁, tag ++ hStar) σ₁ hσ₁).trans
      (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (hdom hsk₁) d₁))
  have hσ₂Len : σ₂.length ≤ s₂Cap n :=
    (h₂ (sk₂, tag ++ hStar) σ₂ hσ₂).trans
      (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (hdom hsk₂) d₂))
  dsimp only [L]
  enc_len [encBuffSig_apply, encCompositeSig_apply]

/-- Asymptotic uniform-message ROM non-resignability step (`BuffUniformNRROM`), falling short of
full Cremers et al. (IEEE S&P 2021) BUFF Non-Resignability (`NR`, which remains open for general
unpredictable `(mStar, aux)` distributions and signing-oracle access): in the uniform-message,
no-auxiliary-leakage, no-signing-oracle specialization, `uniformNrRomGame` has negligible success
probability against all uniform strict oracle-PPT adversaries. -/
theorem buff_uniform_nr_rom (S₁ S₂ : WordSignatureScheme) (tag : List Bool) :
    BuffUniformNRROM S₁ S₂ tag := by
  obtain ⟨L, hLpoly, hL⟩ := exists_nr_aux_length_bound S₁ S₂ tag
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  obtain ⟨cQ, dQ, hQb⟩ := hadversary.on.query_bounds
  let Q (n : ℕ) : ℕ := cQ * (2 * n + L n + 4) ^ dQ
  have hQpoly : PolynomiallyBounded (fun n => Q n + 1) := by
    dsimp only [Q]
    fun_prop
  have hneg : Negligible (fun n => ((Q n + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) :=
    (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).polynomiallyBounded_mul hQpoly
  have hbound (n : ℕ) :
      Game.succProbability (ProbComp.eval (uniformNrRomGame S₁ S₂ tag adversary n)) ≤
        ((Q n + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n) := by
    refine succProbability_uniformNrRomGame_le S₁ S₂ tag adversary n (Q n) ?_
    intro pk sk hkeys hStar hhStar σ₁ hσ₁ σ₂ hσ₂
    have hlen := hL n pk sk hkeys hStar hhStar σ₁ hσ₁ σ₂ hσ₂
    have hin : (encProd encUnary encBits
        (n, encProd encBits encBits
          (pk, encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩))).length + 1 ≤
        2 * n + L n + 4 := by
      have hlen' : 2 * pk.length + 1 +
          (encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩).length ≤ L n := by
        simpa only [length_encProd, encBits_apply] using hlen
      enc_len
    exact (hQb (n, encProd encBits encBits
        (pk, encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩))).1.mono
      (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left hin dQ))
  negligible using hbound

end NonResignabilityROM

/-! ### Defensive Counterexample: Omitting Public-Key Binding Breaks `CEO` -/

section MissingPKBindingCounterexample

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- **Plain (un-key-bound) `CEO` game:** the honest composite scheme hashes only `msg` (omitting
`pk`), and the adversary wins by producing `(msg, sig, altPK)` where `altPK` is a canonically
encoded `BuffPK` distinct from `pkCore` (equivalently `altRec ≠ ⟨pk₁, pk₂⟩`) verifying under both
`⟨pk₁, pk₂⟩` and `altRec` with the same `hk`. -/
noncomputable def plainCeoGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : BuffCeoAdversary) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (pk₁, sk₁) ← S₁.keyGen n
  let (pk₂, sk₂) ← S₂.keyGen n
  let pkCore := encBuffPK ⟨pk₁, pk₂⟩
  let (out, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩)))
    (adversary n (encProd encBits encBits (pkCore, hk)))).run []
  let altRec := buffPKDecoder.decode out.altPK
  return (out.altPK == encBuffPK altRec) && (out.altPK != pkCore) &&
    compositeVerify S₁ S₂ H tag (encCompositePK ⟨pk₁, pk₂, hk⟩) out.msg out.sig &&
    compositeVerify S₁ S₂ H tag (encCompositePK ⟨altRec.pqPK, altRec.tradPK, hk⟩) out.msg out.sig

/-- Exclusive Ownership predicate for plain (un-key-bound) composite signatures. -/
def PlainCompositeCEO
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (plainCeoGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBuffCeoOutput)

/-- One-query `CEO` attacker exploiting omitted public-key binding whenever `S₁` admits an
efficient alternate accepting public key `altPK₁ pk₁ ≠ pk₁`. -/
def unpkBoundCeoAttacker (replyBound : ℕ → ℕ) (altPK₁ : List Bool → List Bool) :
    BuffCeoAdversary :=
  fun n aux => do
    let pkCore := undelimit aux
    let pkRec := buffPKDecoder.decode pkCore
    let compSig ← List.take (replyBound n) <$> ProbOracleComp.query ((), ([] : List Bool))
    return ⟨[], compSig, encBuffPK ⟨altPK₁ pkRec.pqPK, pkRec.tradPK⟩⟩

/-- `unpkBoundCeoAttacker` is uniformly strict oracle-PPT whenever `replyBound` and `altPK₁` are
polynomial-time computable. -/
theorem isOraclePPT_unpkBoundCeoAttacker {replyBound : ℕ → ℕ}
    (hreply : ComputableInPolyTime replyBound encUnary encUnary)
    {altPK₁ : List Bool → List Bool}
    (halt : ComputableInPolyTime altPK₁ encBits encBits) :
    IsOraclePPT encBuffCeoOutput (unpkBoundCeoAttacker replyBound altPK₁) := by
  realize_ppt [unpkBoundCeoAttacker]

/-- **Defensive missing-PK-binding counterexample:** when public-key binding is omitted, if `S₁`
admits a distinct alternate accepting key `altPK₁`, `unpkBoundCeoAttacker` breaks `plainCeoGame`
with exact probability `1`, even if both `S₁` and `S₂` are `EUFCMA` and `H` is
`CollisionResistant`. -/
theorem succProbability_plainCeoGame_unpkBound_eq_one
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {replyBound : ℕ → ℕ} {altPK₁ : List Bool → List Bool}
    (halt_spec : ∀ n pk₁ sk₁, (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support →
      altPK₁ pk₁ ≠ pk₁ ∧
      ∀ msg σ₁, S₁.verify pk₁ msg σ₁ = true → S₁.verify (altPK₁ pk₁) msg σ₁ = true)
    (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).sign keys.2 [])).support →
        sig.length ≤ replyBound n) :
    Game.succProbability (ProbComp.eval
      (plainCeoGame S₁ S₂ H tag hH (unpkBoundCeoAttacker replyBound altPK₁) n)) = 1 := by
  have heval : ProbComp.eval
      (plainCeoGame S₁ S₂ H tag hH (unpkBoundCeoAttacker replyBound altPK₁) n) = PMF.pure true := by
    simp only [plainCeoGame, unpkBoundCeoAttacker, compositeScheme, OracleComp.interpret_bind,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_map, StateT.run_pure]
    simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, compositeSign_enc, undelimit_encProd_encBits,
      buffPKDecoder.decode_enc, beq_self_eq_true, Bool.true_and, ↓reduceIte,
      BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun hk hhk => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk₁, sk₁⟩ hk₁ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk₂, sk₂⟩ hk₂ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun σ₁ hσ₁ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun σ₂ hσ₂ => ?_
    rw [List.take_of_length_le (hreply _ (mem_support_compositeKeyGen_mk S₁ S₂ hk₁ hk₂ hhk) _
        (mem_support_compositeSign_mk S₁ S₂ H tag hσ₁ hσ₂)),
      compositeVerify_enc_sig, compositeVerify_enc_sig]
    obtain ⟨hne₁, halt_ver⟩ := halt_spec n pk₁ sk₁ hk₁
    have hv₁ : S₁.verify pk₁ (framedRep tag H hk []) σ₁ = true :=
      S₁.verify_sign n pk₁ sk₁ hk₁ _ σ₁ hσ₁
    have hv₁' : S₁.verify (altPK₁ pk₁) (framedRep tag H hk []) σ₁ = true := halt_ver _ _ hv₁
    have hv₂ : S₂.verify pk₂ (framedRep tag H hk []) σ₂ = true :=
      S₂.verify_sign n pk₂ sk₂ hk₂ _ σ₂ hσ₂
    have hpkNe : encBuffPK ⟨altPK₁ pk₁, pk₂⟩ ≠ encBuffPK ⟨pk₁, pk₂⟩ := fun heq =>
      hne₁ (congrArg BuffPK.pqPK (encBuffPK.injective heq))
    rw [bne_iff_ne.mpr hpkNe]
    simp [hv₁, hv₁', hv₂]
  rw [heval]
  simp [Game.succProbability]

/-- **Omitting public-key binding breaks `CEO` unconditionally** whenever `S₁` admits a distinct
alternate accepting public key (even if `S₁`, `S₂` are `EUFCMA` and `H` is `CollisionResistant`). -/
theorem not_plainCeo_of_altKey
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {altPK₁ : List Bool → List Bool}
    (halt_ppt : ComputableInPolyTime altPK₁ encBits encBits)
    (halt_spec : ∀ n pk₁ sk₁, (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support →
      altPK₁ pk₁ ≠ pk₁ ∧
      ∀ msg σ₁, S₁.verify pk₁ msg σ₁ = true → S₁.verify (altPK₁ pk₁) msg σ₁ = true) :
    ¬ PlainCompositeCEO S₁ S₂ H tag hH := by
  intro hCEO
  obtain ⟨bound, hboundPoly, hbound⟩ :=
    (compositeScheme S₁ S₂ H tag hH).toSignatureScheme.exists_sign_length_bound
  have hreplyPoly : ComputableInPolyTime (fun n => bound n 0) encUnary encUnary := by
    realize_ppt
  have hneg := hCEO.negligible_succProbability
    (unpkBoundCeoAttacker (fun n => bound n 0) altPK₁)
    (isOraclePPT_unpkBoundCeoAttacker hreplyPoly halt_ppt)
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
    negligible using fun n =>
      (succProbability_plainCeoGame_unpkBound_eq_one S₁ S₂ H tag hH
        (replyBound := fun n => bound n 0) halt_spec n
        (fun keys hk sig hs => hbound n keys hk [] sig hs)).ge
  exact not_negligible_const one_ne_zero hconst

end MissingPKBindingCounterexample

end Cslib.Crypto.CompositeSig
