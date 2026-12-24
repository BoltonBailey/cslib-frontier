/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Expansion
public import CslibFrontier.Crypto.Computational.SIS.SelfTargetFork
import CslibFrontier.Crypto.Game.Linear

/-!
# ML-DSA verification, witness extraction, and key-only reduction (FIPS 204)

Defines pure-mode message formatting and verification (Algorithms 3 and 8 of [NISTFIPS204]),
self-target witness extraction and raw-stream witness opening, the seeded key-only forgery
reduction, and classical self-target forking on fixed-length commitment digests.

## Main definitions

* `Cslib.Crypto.MLDSA.FIPS204.formatMessage`, `Xofs.check`, `Xofs.verifyInternalWith`,
  `verifyInternal`, `Xofs.verifyWithExpansion`, `verifyWithExpansion`, `Xofs.verify`, `verify`:
  Algorithms 3 and 8 byte-level verification distinguishing verification rejection (`some false`,
  including contexts over 255 bytes and malformed keys or signatures) from XOF exhaustion (`none`).
* `Cslib.Crypto.MLDSA.FIPS204.Xofs.algebraicHash`, `algebraicHash`, `Forgery`, `formattedMessage`,
  `candidate`: algebraic hash view of Algorithm 29, byte-level forgery records, and self-target
  candidates.
* `Cslib.Crypto.MLDSA.FIPS204.Xofs.extractFull`, `Xofs.openFullWitness`, `extract`, `solves`:
  self-target witness extraction and raw-stream witness opening.
* `Cslib.Crypto.MLDSA.FIPS204.Xofs.keyExperiment`, `keyExperiment`, `keyOnlyGame`,
  `extractedSelfTargetGame`, `expandDigest`: seeded key-only game and digest-expansion wrapper.

## Main results

* `Cslib.Crypto.MLDSA.FIPS204.formatMessage_inj`: injectivity of Algorithm 3 context framing.
* `Cslib.Crypto.MLDSA.FIPS204.Xofs.verify_congr_of_reads`: oracle-congruence characterization of
  byte verification.
* `Cslib.Crypto.MLDSA.FIPS204.parsed_of_verifyWithExpansion`,
  `recovered_of_verifyWithExpansion`, `verifiedSignature_of_verifyWithExpansion`,
  `verifyWithExpansion_of_recovered`: round-trip recovery of the parsed signature, sparse
  challenge, short response, and exact FIPS digest equality.
* `Cslib.Crypto.MLDSA.FIPS204.opening_extractFull_of_verifyWithExpansion`,
  `extractFull_of_verifyWithExpansion`, `solves_extract_of_verify`: witness extraction and
  opening from accepted byte signatures.
* `Cslib.Crypto.MLDSA.FIPS204.succProbability_verify_le_seededSelfTarget`: finite seeded
  key-only reduction to self-target extraction.
* `Cslib.Crypto.MLDSA.FIPS204.selfTarget_digest_fork`: classical self-target forking bound
  under uniform fixed-length commitment digests.

## Implementation notes

Verification factors through `Xofs.verifyWithExpansion` so reductions that supply a fixed or
reprogrammed matrix `A` share the exact context framing, public-key length check, signature
decoding, sparse challenge expansion, and full digest comparison with the concrete FIPS 202
verifier `verify`. Witness opening (`Xofs.openFullWitness`, characterized by
`openFullWitness_eq_some_iff`) keeps the 512-bit representative length, `OnCommitmentGrid`
invariant, and successful Algorithm 29 expansion explicit alongside `IsSelfTargetSolution`.

## References

* [NIST FIPS 204, *Module-Lattice-Based Digital Signature Standard*][NISTFIPS204],
  Section 5.3 Algorithm 3 (with 2026-02-23 Section 5.3
  [Errata](https://csrc.nist.gov/files/pubs/fips/204/final/docs/fips-204-potential-updates.xlsx)),
  Algorithms 2, 6, 8, and Appendix C.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability

/-! ### Verification (Algorithms 3 and 8) -/

/-- Algorithm 8 after successful parsing and expansion. The digest from the signature must match
the full SHAKE output byte for byte. -/
@[expose] def Xofs.check (H : Xofs) (s : Level) (pk : MLDSA.PublicKey s.params) (μ : List Bool)
    (σ : Signature s) (c : Poly) : Bool :=
  decide (ResponseShort s.params σ.z) &&
    decide (H.commitmentDigest s (hintedCommitment s pk σ c) μ = σ.digest)

private abbrev check := Xofs.check Xofs.shake

/-- Algorithm 8 verification given a supplied public-matrix expansion function. -/
@[expose] def Xofs.verifyInternalWith (H : Xofs) (s : Level)
    (expand : List Byte → Option (PublicMatrix s))
    (pk : List Byte) (formatted : List Bool) (signature : List Byte) :
    Option Bool := do
  if pk.length != 32 + 320 * s.params.k then return false
  let some σ := sigDecode s signature | return false
  let matrix ← expand (pk.take 32)
  let c ← H.sampleInBall s σ.digest
  return H.check s (publicKey s pk matrix) (H.messageRepresentative pk formatted) σ c

/-- The pure-mode prefix in Algorithms 2 and 3, including the context length. -/
@[expose] def formatMessage (message : List Bool) (ctx : List Byte) : List Bool :=
  Keccak.bytesToBitsLE (0 :: Fin.ofNat 256 ctx.length :: ctx) ++ message

/-- Equal 512-bit representatives give equal full SHAKE256 outputs at the two raw inputs. -/
theorem read_eq_of_messageRepresentative_eq (H : Xofs) (pk : List Byte) {m n : List Bool}
    (h : H.messageRepresentative pk m = H.messageRepresentative pk n) :
    H.h256.read (representativeInput (H.h256.readBytes pk 64) m) 64 =
      H.h256.read (representativeInput (H.h256.readBytes pk 64) n) 64 :=
  Keccak.bytesToBitsLE_injective h

/-- The byte verifier places exactly 512 message-representative bits before the commitment. -/
@[simp] theorem length_messageRepresentative (H : Xofs) (pk : List Byte) (m : List Bool) :
    (H.messageRepresentative pk m).length = 512 := by
  rw [Xofs.messageRepresentative, Xofs.representativeFromTr, Keccak.length_bytesToBitsLE,
    H.h256.length_read]

/-- On the contexts allowed by Algorithm 3, the pure-mode prefix determines both the external
context and the entire bit-string message, including a final incomplete byte. -/
theorem formatMessage_inj {m n : List Bool} {c d : List Byte} (hc : c.length ≤ 255)
    (hd : d.length ≤ 255) (h : formatMessage m c = formatMessage n d) : c = d ∧ m = n := by
  let lenBits (x : List Byte) := Keccak.byteBitsLE (Fin.ofNat 256 x.length)
  have h' : lenBits c ++ (Keccak.bytesToBitsLE c ++ m) =
      lenBits d ++ (Keccak.bytesToBitsLE d ++ n) := by
    apply List.append_cancel_left (as := Keccak.byteBitsLE 0)
    simpa only [formatMessage, Keccak.bytesToBitsLE, List.flatMap_cons, List.append_assoc] using h
  obtain ⟨ht, hb⟩ := List.append_inj h' (by simp [lenBits, Keccak.byteBitsLE])
  have hv := congrArg (fun v => (Keccak.bitsToByteLE v).val) ht
  simp only [lenBits, Keccak.bitsToByteLE_byteBitsLE, Fin.val_ofNat,
    Nat.mod_eq_of_lt (by omega : c.length < 256),
    Nat.mod_eq_of_lt (by omega : d.length < 256)] at hv
  obtain ⟨hctx, hmsg⟩ := List.append_inj hb (by simp [Keccak.length_bytesToBitsLE, hv])
  exact ⟨Keccak.bytesToBitsLE_injective hctx, hmsg⟩

/-- Algorithm 8 for a formatted message. Invalid encodings return `some false`, and the
uniform Appendix C error for an exhausted SHAKE rejection stream is `none`. -/
@[expose] def verifyInternal (s : Level) := Xofs.verifyInternalWith Xofs.shake s (expandA s)

/-- Algorithm 3 ([NISTFIPS204], Section 5.3, with the 2026-02-23 Section 5.3 erratum returning
`false` rather than `⊥` when `ctx.length > 255`) with the public matrix expansion supplied at its
call site. Contexts longer than 255 bytes return `some false` (distinct from Appendix C XOF
exhaustion `none`), and the public-key, signature, message-hashing, challenge-expansion, and full
digest checks are shared with the concrete verifier. -/
@[expose] def Xofs.verifyWithExpansion (H : Xofs) (s : Level)
    (expand : List Byte → Option (PublicMatrix s))
    (pk : List Byte) (message : List Bool) (ctx signature : List Byte) : Option Bool := do
  if ctx.length > 255 then return false
  H.verifyInternalWith s expand pk (formatMessage message ctx) signature

/-- Unfold `Xofs.verifyWithExpansion` into its context check, public-key length check, signature
decoding, matrix and challenge expansion, and response/digest check. -/
theorem Xofs.verifyWithExpansion_eq (H : Xofs) (s : Level)
    (expand : List Byte → Option (PublicMatrix s))
    (pk : List Byte) (message : List Bool) (ctx signature : List Byte) :
    H.verifyWithExpansion s expand pk message ctx signature = (do
      if ctx.length > 255 then return false
      if pk.length != 32 + 320 * s.params.k then return false
      let some σ := sigDecode s signature | return false
      let matrix ← expand (pk.take 32)
      let c ← H.sampleInBall s σ.digest
      return decide (ResponseShort s.params σ.z) &&
        decide (H.commitmentDigest s (hintedCommitment s (publicKey s pk matrix) σ c)
          (H.messageRepresentative pk (formatMessage message ctx)) = σ.digest)) := by
  unfold Xofs.verifyWithExpansion Xofs.verifyInternalWith Xofs.check
  rfl

/-- FIPS 202 specialization of `Xofs.verifyWithExpansion`. -/
abbrev verifyWithExpansion := Xofs.verifyWithExpansion Xofs.shake

/-- Acceptance by `Xofs.verifyWithExpansion` implies the Algorithm 3 context length bound. -/
theorem context_length_of_verifyWithExpansion {H : Xofs} {s : Level}
    {expand : List Byte → Option (PublicMatrix s)} {pk : List Byte} {msg : List Bool}
    {ctx sig : List Byte} (hv : H.verifyWithExpansion s expand pk msg ctx sig = some true) :
    ctx.length ≤ 255 := by
  by_contra hc
  simp [Xofs.verifyWithExpansion, Nat.lt_of_not_ge hc] at hv

/-- On freshly encoded public bytes, the verifier reads exactly the published seed. Once its
matrix has been obtained from the shared oracle it can be reused in the digest check. -/
theorem verifyWithExpansion_encodePublic (s : Level) (expand : List Byte → Option (PublicMatrix s))
    (rho : FixedBytes 32) (t : Fin s.params.k → Poly) (A : PublicMatrix s)
    (hA : expand rho.toList = some A) (msg : List Bool) (ctx sig : List Byte) :
    verifyWithExpansion s expand (encodePublic s rho.toList t) msg ctx sig =
      verifyWithExpansion s (fun _ => some A) (encodePublic s rho.toList t) msg ctx sig := by
  simp only [verifyWithExpansion, Xofs.verifyWithExpansion, Xofs.verifyInternalWith,
    take_encodePublic, hA]

/-- Pure ML-DSA verification ([NISTFIPS204], Section 5.3, Algorithm 3): reject contexts longer
than 255 bytes with `some false` (per the 2026-02-23 Section 5.3 erratum, distinct from XOF
exhaustion `none`), otherwise format the context and bit-string message and run Algorithm 8. -/
@[expose] def Xofs.verify (H : Xofs) (s : Level) := H.verifyWithExpansion s (H.expandA s)

/-- The two verifiers return the same Boolean or error if their matrix, bounded sparse
challenge, message representative and final commitment digest agree. The representative
needs to agree only for a well-formed context and public-key length. -/
theorem Xofs.verify_congr_of_reads {H G : Xofs} (s : Level) (pk : List Byte)
    (msg : List Bool) (ctx sig : List Byte)
    (matrix : H.expandA s (pk.take 32) = G.expandA s (pk.take 32))
    (challenge : ∀ d : List Byte, d.length = digestBytes s →
      H.sampleInBall s d = G.sampleInBall s d)
    (rep : ctx.length ≤ 255 → pk.length = 32 + 320 * s.params.k →
      H.messageRepresentative pk (formatMessage msg ctx) =
        G.messageRepresentative pk (formatMessage msg ctx))
    (digest : ∀ w, H.commitmentDigest s w (G.messageRepresentative pk (formatMessage msg ctx)) =
      G.commitmentDigest s w (G.messageRepresentative pk (formatMessage msg ctx))) :
    H.verify s pk msg ctx sig = G.verify s pk msg ctx sig := by
  unfold Xofs.verify Xofs.verifyWithExpansion Xofs.verifyInternalWith
  by_cases hc : ctx.length ≤ 255
  · by_cases hk : pk.length = 32 + 320 * s.params.k
    · simp only [gt_iff_lt, not_lt_of_ge hc, hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Option.pure_def, Option.bind_eq_bind]
      cases hd : sigDecode s sig with
      | none => rfl
      | some σ => simp only [matrix, challenge _ (length_digest_of_sigDecode hd),
          rep hc hk, Xofs.check, digest]
    · simp only [gt_iff_lt, not_lt_of_ge hc, bne_iff_ne, ne_eq, hk, not_false_eq_true, ↓reduceIte]
  · simp only [gt_iff_lt, Nat.lt_of_not_ge hc, ↓reduceIte]

/-- FIPS 202 specialization of `Xofs.verify`. -/
abbrev verify := Xofs.verify Xofs.shake

/-- Expand the concrete FIPS commitment digest to a sparse challenge. The zero value on
exhaustion is outside the challenge ball for every standard set. -/
@[expose] def Xofs.algebraicHash (H : Xofs) (s : Level) : Hash s.params :=
  fun ⟨w, μ⟩ => (H.sampleInBall s (H.commitmentDigest s w μ)).getD 0

/-- FIPS 202 specialization of `Xofs.algebraicHash`. -/
abbrev algebraicHash := Xofs.algebraicHash Xofs.shake

private theorem compressedVerify_of_check {s : Level} {bytes : List Byte} {matrix : PublicMatrix s}
    {μ : List Bool} {σ : Signature s} {c : Poly} (hc : sampleInBall s σ.digest = some c)
    (hv : check s (publicKey s bytes matrix) μ σ c) :
    compressedVerify s.params 13 (algebraicHash s) (publicKey s bytes matrix) μ ⟨σ.z, σ.h, c⟩ := by
  simp only [check, Xofs.check, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [compressedVerify, Bool.and_eq_true, decide_eq_true_eq, algebraicHash,
    Xofs.algebraicHash, compressedVerifierCommitment, highTerm_publicKey, Pi.sub_apply,
    hv.1, inBall_of_sampleInBall hc, true_and]
  exact congrArg (Option.getD · 0) (hv.2.symm ▸ hc)

/-- The byte-level forger chooses the context, message, and signature after seeing only the
published key. -/
structure Forgery where
  /-- External context of at most 255 bytes for an accepted forgery. -/
  context : List Byte
  /-- Original bit-string message. -/
  message : List Bool
  /-- Byte encoding of the purported signature. -/
  signature : List Byte
deriving DecidableEq

/-- Algorithm 3 frames the context before the bit-string message. -/
@[expose] def formattedMessage (f : Forgery) : List Bool :=
  formatMessage f.message f.context

/-- Acceptance by the byte verifier at a supplied matrix `A`, including the context and key
length bounds, signature decoding, challenge expansion, response shortness, and full
commitment-digest equality. -/
theorem verifyWithMatrix_eq_some_true_iff (s : Level) (bytes : List Byte) (A : PublicMatrix s)
    (f : Forgery) :
    verifyWithExpansion s (fun _ => some A) bytes f.message f.context f.signature = some true ↔
      f.context.length ≤ 255 ∧ bytes.length = 32 + 320 * s.params.k ∧
      ∃ σ c, sigDecode s f.signature = some σ ∧ sampleInBall s σ.digest = some c ∧
        ResponseShort s.params σ.z ∧
        commitmentDigest s (hintedCommitment s (publicKey s bytes A) σ c)
          (messageRepresentative bytes (formattedMessage f)) = σ.digest := by
  unfold verifyWithExpansion Xofs.verifyWithExpansion Xofs.verifyInternalWith
  by_cases hctx : f.context.length ≤ 255
  · by_cases hlen : bytes.length = 32 + 320 * s.params.k
    · simp only [gt_iff_lt, not_lt_of_ge hctx, hctx, hlen, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, Option.pure_def, Option.bind_eq_bind, true_and]
      cases hσ : sigDecode s f.signature with
      | none =>
        simp only [Option.some.injEq, Bool.false_eq_true, reduceCtorEq, false_and, exists_false]
      | some σ =>
        simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, Xofs.check,
          Bool.and_eq_true, decide_eq_true_eq, formattedMessage]
        exact ⟨fun ⟨c, hc, h⟩ => ⟨σ, c, rfl, hc, h⟩, fun ⟨_, c, hσ', hc, h⟩ => hσ' ▸ ⟨c, hc, h⟩⟩
    · simp only [gt_iff_lt, not_lt_of_ge hctx, hctx, hlen, bne_iff_ne, ne_eq, not_false_eq_true,
        ↓reduceIte, Option.pure_def, Option.some.injEq, Bool.false_eq_true, false_and, true_and]
  · simp only [gt_iff_lt, Nat.lt_of_not_ge hctx, hctx, ↓reduceIte, Option.pure_def,
      Option.some.injEq, Bool.false_eq_true, false_and]

/-- Construct a self-target MSIS candidate from a public key, message representative,
decoded signature `(z, h)`, and challenge polynomial `c`. -/
@[expose] def candidate (s : Level) (pk : MLDSA.PublicKey s.params) (μ : List Bool)
    (σ : Signature s) (c : Poly) : SelfTargetCandidate s.params :=
  SelfTargetCandidate.ofCompressedForgery s.params 13 pk μ ⟨σ.z, σ.h, c⟩

private theorem hintedCommitment_encodePublic {s : Level} (rho : FixedBytes 32)
    (A : PublicMatrix s) (t : Fin s.params.k → Poly) (σ : Signature s) (c : Poly) :
    hintedCommitment s (publicKey s (encodePublic s rho.toList t) A) σ c =
      fun i => useHintVec s.params.q s.params.γ₂ (σ.h i)
        (compressedVerifierCommitment s.params 13 ⟨A, t⟩ σ.z c i) := by
  unfold hintedCommitment compressedVerifierCommitment
  rw [decode_encodePublic, publicKey_matrix]
  rfl

section VerifyRecovery

variable {H : Xofs} {s : Level}

/-- Acceptance by `Xofs.verifyWithExpansion` yields the expanded matrix, decoded signature,
sparse challenge, short response, and matching commitment digest. -/
theorem parsed_of_verifyWithExpansion {bytes : List Byte}
    {expand : List Byte → Option (PublicMatrix s)} {f : Forgery}
    (hv : H.verifyWithExpansion s expand bytes f.message f.context f.signature = some true) :
    ∃ A σ c, expand (bytes.take 32) = some A ∧ sigDecode s f.signature = some σ ∧
      H.sampleInBall s σ.digest = some c ∧ ResponseShort s.params σ.z ∧
      H.commitmentDigest s (hintedCommitment s (publicKey s bytes A) σ c)
        (H.messageRepresentative bytes (formattedMessage f)) = σ.digest := by
  have hctx : ¬ 255 < f.context.length := not_lt_of_ge (context_length_of_verifyWithExpansion hv)
  simp only [Xofs.verifyWithExpansion, gt_iff_lt, hctx, ↓reduceIte, Xofs.verifyInternalWith] at hv
  by_cases hk : bytes.length = 32 + 320 * s.params.k
  · cases hσ : sigDecode s f.signature with
    | none =>
      simp only [hk, hσ, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
        Option.some.injEq] at hv
    | some σ =>
      simp only [hk, hσ, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Xofs.check, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨A, hA, c, hc, hz, hd⟩ := hv
      exact ⟨A, σ, c, hA, rfl, hc, hz, hd⟩
  · simp only [bne_iff_ne, ne_eq, hk, not_false_eq_true, ↓reduceIte, Option.pure_def,
      Option.some.injEq, Bool.false_eq_true] at hv

/-- A verifying byte string determines a short response and the precise digest equality for
the public vector decoded from the bytes. The calculation needs only that key and its matrix. -/
theorem recovered_of_verifyWithExpansion {bytes : List Byte}
    {expand : List Byte → Option (PublicMatrix s)} {A : PublicMatrix s} {f : Forgery}
    (hA : expand (bytes.take 32) = some A)
    (hv : H.verifyWithExpansion s expand bytes f.message f.context f.signature = some true) :
    ∃ σ c, sigDecode s f.signature = some σ ∧ H.sampleInBall s σ.digest = some c ∧
      ResponseShort s.params σ.z ∧
      H.commitmentDigest s (fun i => useHintVec s.params.q s.params.γ₂ (σ.h i)
        (compressedVerifierCommitment s.params 13 (publicKey s bytes A) σ.z c i))
        (H.messageRepresentative bytes (formattedMessage f)) = σ.digest := by
  obtain ⟨A', σ, c, hA', hσ, hc, hshort, hdig⟩ := parsed_of_verifyWithExpansion hv
  obtain rfl := Option.some.inj (hA.symm.trans hA')
  refine ⟨σ, c, hσ, hc, hshort, ?_⟩
  simp only [compressedVerifierCommitment, highTerm_publicKey, Pi.sub_apply]
  exact hdig

/-- A successful byte verification on a published `(ρ,t₁)` determines the parsed signature,
its sparse challenge, the response bound, and the complete FIPS digest equality, expressed
using the rounded high term of the original full vector `t`. -/
theorem verifiedSignature_of_verifyWithExpansion
    {expand : List Byte → Option (PublicMatrix s)} {rho : FixedBytes 32}
    {A : PublicMatrix s} {t : Fin s.params.k → Poly} {f : Forgery}
    (hA : expand rho.toList = some A)
    (hv : H.verifyWithExpansion s expand (encodePublic s rho.toList t)
      f.message f.context f.signature = some true) :
    ∃ σ c, sigDecode s f.signature = some σ ∧ H.sampleInBall s σ.digest = some c ∧
      ResponseShort s.params σ.z ∧
      H.commitmentDigest s (fun i => useHintVec s.params.q s.params.γ₂ (σ.h i)
        (compressedVerifierCommitment s.params 13 ⟨A, t⟩ σ.z c i))
        (H.messageRepresentative (encodePublic s rho.toList t) (formattedMessage f)) =
        σ.digest := by
  obtain ⟨σ, c, hσ, hc, hz, hd⟩ := recovered_of_verifyWithExpansion (f := f)
    (by rwa [take_encodePublic]) hv
  refine ⟨σ, c, hσ, hc, hz, ?_⟩
  rw [← hintedCommitment_encodePublic rho A t σ c]
  simp only [compressedVerifierCommitment, highTerm_publicKey, Pi.sub_apply] at hd
  exact hd

/-- Positive verification direction for an encoded public key and the verifier's exact
digest check. This also covers fixed, externally supplied matrix expansions. -/
theorem verifyWithExpansion_of_recovered
    {expand : List Byte → Option (PublicMatrix s)}
    {rho : FixedBytes 32} {A : PublicMatrix s} {t : Fin s.params.k → Poly} {f : Forgery}
    {σ : Signature s} {c : Poly} (hA : expand rho.toList = some A) (hctx : f.context.length ≤ 255)
    (hσ : sigDecode s f.signature = some σ) (hc : H.sampleInBall s σ.digest = some c)
    (hz : ResponseShort s.params σ.z)
    (hd : H.commitmentDigest s (fun i => useHintVec s.params.q s.params.γ₂ (σ.h i)
      (compressedVerifierCommitment s.params 13 ⟨A, t⟩ σ.z c i))
      (H.messageRepresentative (encodePublic s rho.toList t) (formattedMessage f)) = σ.digest) :
    H.verifyWithExpansion s expand (encodePublic s rho.toList t)
      f.message f.context f.signature = some true := by
  simp only [formattedMessage] at hd
  simp only [Xofs.verifyWithExpansion, Xofs.verifyInternalWith, gt_iff_lt, not_lt_of_ge hctx,
    length_encodePublic, FixedBytes.length_toList, hσ, hc, hA, Xofs.check, hz,
    hintedCommitment_encodePublic, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, take_encodePublic, decide_true,
    Bool.and_self, hd]

end VerifyRecovery

/-! ### Self-target witness extraction and reduction -/

private theorem solution_of_compressed {s : Level} {hash : Hash s.params}
    {pk : MLDSA.PublicKey s.params} {μ : List Bool} {σ : Signature s} {c : Poly}
    (hv : compressedVerify s.params 13 hash pk μ ⟨σ.z, σ.h, c⟩) :
    IsSelfTargetSolution s.params (selfTargetHash s.params hash)
      (compressedSelfTargetRadius s.params 13) pk (candidate s pk μ σ c) := by
  exact isSelfTargetSolution_of_compressedVerify s.valid
    (by cases s <;> decide : 4 * s.params.γ₂ < s.params.q) (by decide : 0 < 13) hv

/-- Extraction for a full challenge `(A,t)`. The published bytes and message representative
use the rounded key, while the witness computed from the full key includes the term `c t₀`
in the low vector (Dilithium v3.1, §6.2.1, equation (10)). -/
@[expose] def Xofs.extractFull (H : Xofs) (s : Level) (rho : FixedBytes 32) (A : PublicMatrix s)
    (t : Fin s.params.k → Poly) (f : Forgery) : Option (SelfTargetCandidate s.params) := do
  let σ ← sigDecode s f.signature
  let c ← H.sampleInBall s σ.digest
  return candidate s ⟨A, t⟩ (H.messageRepresentative (encodePublic s rho.toList t)
    (formattedMessage f)) σ c

/-- Check a corrected short witness on the original raw FIPS streams. Recover the complete
commitment digest only when the representative is 512 bits, the product is on the commitment
grid, the low part and response obey the extraction bound, and Algorithm 29 returns the
witness challenge. An exhausted expansion fails the check. -/
@[expose] def Xofs.openFullWitness (H : Xofs) (s : Level) (pk : MLDSA.PublicKey s.params)
    (y : SelfTargetCandidate s.params) : Option (List Byte) := do
  let v := selfTargetMap s.params pk y.u y.z y.c
  let w := highBitsVec s.params v
  let radius := compressedSelfTargetRadius s.params 13
  guard (y.msg.length = 512)
  guard (ModuleSIS.inInfNormBound radius y.u ∧ ModuleSIS.inInfNormBound radius y.z)
  guard (SharedDigest.OnCommitmentGrid s v)
  let digest := H.commitmentDigest s w y.msg
  guard (H.sampleInBall s digest = some y.c)
  return digest

section WitnessExtraction

variable {H : Xofs} {s : Level}

/-- A raw opening is equivalent to a short-vector solution on the canonical grid, with
the exact commitment digest and a successful sparse expansion at that digest. -/
theorem openFullWitness_eq_some_iff
    {pk : MLDSA.PublicKey s.params} {y : SelfTargetCandidate s.params} {d : List Byte} :
    H.openFullWitness s pk y = some d ↔
      y.msg.length = 512 ∧
        SharedDigest.OnCommitmentGrid s (selfTargetMap s.params pk y.u y.z y.c) ∧
        H.commitmentDigest s (highBitsVec s.params (selfTargetMap s.params pk y.u y.z y.c))
          y.msg = d ∧
        H.sampleInBall s d = some y.c ∧
        IsSelfTargetSolution s.params (selfTargetHash s.params (H.algebraicHash s))
          (compressedSelfTargetRadius s.params 13) pk y := by
  simp only [Xofs.openFullWitness, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.guard_eq_some', exists_const, Option.pure_def, Option.some.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨len, ⟨hu, hz⟩, grid, hc, rfl⟩
    exact ⟨len, grid, rfl, hc, hu, hz, inBall_of_sampleInBall hc, congrArg (Option.getD · 0) hc⟩
  · rintro ⟨len, grid, rfl, hc, hu, hz, _, _⟩
    exact ⟨len, ⟨hu, hz⟩, grid, hc, rfl⟩

/-- An accepting byte signature gives a short witness whose raw opening recovers exactly the
digest bytes in that signature. The matrix at the public seed and the full public vector are
those of the lattice pair supplied to the extractor. -/
theorem opening_extractFull_of_verifyWithExpansion
    {expand : List Byte → Option (PublicMatrix s)} {rho : FixedBytes 32}
    {pk : MLDSA.PublicKey s.params} {f : Forgery} (hA : expand rho.toList = some pk.A)
    (hv : H.verifyWithExpansion s expand (encodePublic s rho.toList pk.t)
      f.message f.context f.signature = some true) :
    ∃ y, H.extractFull s rho pk.A pk.t f = some y ∧
      H.openFullWitness s pk y = some (f.signature.take (digestBytes s)) := by
  obtain ⟨σ, c, hs, hc, hz, hd⟩ := verifiedSignature_of_verifyWithExpansion hA hv
  let μ := H.messageRepresentative (encodePublic s rho.toList pk.t) (formattedMessage f)
  let sig : CompressedSignature s.params := ⟨σ.z, σ.h, c⟩
  have accepted : compressedVerify s.params 13 (H.algebraicHash s) pk μ sig := by
    simp only [compressedVerify, Bool.and_eq_true, decide_eq_true_eq, Xofs.algebraicHash, sig, μ,
      hz, inBall_of_sampleInBall hc, hd, hc, Option.getD_some, and_self]
  have high := highBits_selfTargetMap_compressedForgeryLowPart s.valid
    (by cases s <;> decide) 13 pk sig
  refine ⟨candidate s pk μ σ c, by simp only [Xofs.extractFull, hs, hc, μ, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def], ?_⟩
  rw [openFullWitness_eq_some_iff, digest_of_sigDecode hs]
  refine ⟨length_messageRepresentative .., fun i j =>
    high.symm ▸ congrFun (congrFun (selfTargetMap_compressedForgeryLowPart 13 pk sig) i) j, ?_,
    hc, solution_of_compressed accepted⟩
  dsimp only [candidate, SelfTargetCandidate.ofCompressedForgery]
  rw [high]
  exact hd

/-- Every accepted byte forgery yields a solution on the full vector supplied by the challenge. -/
theorem extractFull_of_verifyWithExpansion
    {expand : List Byte → Option (PublicMatrix s)} {rho : FixedBytes 32}
    {A : PublicMatrix s} {t : Fin s.params.k → Poly} {f : Forgery}
    (hA : expand rho.toList = some A)
    (hv : H.verifyWithExpansion s expand (encodePublic s rho.toList t)
      f.message f.context f.signature = some true) :
    ∃ y, H.extractFull s rho A t f = some y ∧
      IsSelfTargetSolution s.params (selfTargetHash s.params (H.algebraicHash s))
        (compressedSelfTargetRadius s.params 13) ⟨A, t⟩ y :=
  let ⟨y, get, opened⟩ := opening_extractFull_of_verifyWithExpansion (pk := ⟨A, t⟩) hA hv
  ⟨y, get, (openFullWitness_eq_some_iff.mp opened).2.2.2.2⟩

end WitnessExtraction

/-- For each fixed published byte key, the solver parses the forgery and extracts a self-target
candidate. The hash input contains its actual public-key-bound message representative. -/
@[expose] def extract (s : Level) (bytes : List Byte)
    (matrix : PublicMatrix s)
    (f : Forgery) : Option (SelfTargetCandidate s.params) := do
  let σ ← sigDecode s f.signature
  let c ← sampleInBall s σ.digest
  return candidate s (publicKey s bytes matrix)
    (messageRepresentative bytes (formattedMessage f)) σ c

/-- Self-target acceptance for a solver on a published byte key. The experiment constructs its
own challenge matrix from that key's seed and rounded coefficients. -/
@[expose] def solves (s : Level) (bytes : List Byte)
    (solver : PublicMatrix s →
      Option (SelfTargetCandidate s.params)) : Bool :=
  (do
    let matrix ← expandA s (bytes.take 32)
    let sol ← solver matrix
    return decide (IsSelfTargetSolution s.params (selfTargetHash s.params (algebraicHash s))
      (compressedSelfTargetRadius s.params 13) (publicKey s bytes matrix) sol)).getD false

/-- Acceptance by the FIPS byte verifier implies self-target acceptance for the extracted
candidate on the same published key, including its matrix seed. -/
theorem solves_extract_of_verify {s : Level} {bytes : List Byte} {f : Forgery}
    (hv : verify s bytes f.message f.context f.signature = some true) :
    solves s bytes (fun matrix => extract s bytes matrix f) = true := by
  obtain ⟨A, σ, c, hA, hσ, hc, hshort, hdig⟩ := parsed_of_verifyWithExpansion hv
  simp only [solves, hA, extract, hσ, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.getD_some, decide_eq_true_eq]
  exact solution_of_compressed (compressedVerify_of_check hc (by
    simp only [check, Xofs.check, hshort, hdig, decide_true, Bool.and_self]))

/-- Draw one uniform 32-byte seed and run an experiment under the resulting Algorithm 6
key pair. A key-generation failure is an unsuccessful trial. -/
@[expose] noncomputable def Xofs.keyExperiment (H : Xofs) (s : Level) (run : KeyPair → Game) :
    Game :=
  (PMF.uniformOfFintype (FixedBytes 32)).bind fun seed =>
    match H.keyGen s seed with
    | none => PMF.pure false
    | some keys => run keys

/-- Seeded key-generation experiment with the FIPS 202 XOFs. -/
noncomputable abbrev keyExperiment := Xofs.keyExperiment Xofs.shake

/-- FIPS 204 key-only forgery: draw the uniform key-generation seed, give the generated
public-key bytes to the adversary, and run Algorithm 3 on its context, message and signature. -/
@[expose] noncomputable def keyOnlyGame (s : Level) (adv : List Byte → ProbComp Forgery) : Game :=
  keyExperiment s fun keys => (adv keys.publicKey).eval.map fun f =>
    (verify s keys.publicKey f.message f.context f.signature).getD false

/-- Self-target success for the solver extracted from the byte-key forger, on the seeded
matrix and lifted public vector that the verifier can compute from the published key. -/
@[expose] noncomputable def extractedSelfTargetGame (s : Level)
    (adv : List Byte → ProbComp Forgery) : Game :=
  keyExperiment s fun keys => (adv keys.publicKey).eval.map fun f =>
    solves s keys.publicKey fun matrix => extract s keys.publicKey matrix f

/-- The finite success bound under the Algorithm 6 seed law and Algorithm 3 verification.
The right-hand game tests the actual extracted candidate under that same seeded public key.
Replacing this seeded target by standard uniform-matrix hardness is a separate reduction. -/
theorem succProbability_verify_le_seededSelfTarget (s : Level)
    (adv : List Byte → ProbComp Forgery) :
    (keyOnlyGame s adv).succProbability ≤ (extractedSelfTargetGame s adv).succProbability := by
  unfold keyOnlyGame extractedSelfTargetGame keyExperiment Xofs.keyExperiment
  refine Game.succProbability_bind_mono_on_support _ fun seed _ => ?_
  cases hk : Xofs.shake.keyGen s seed with
  | none => exact le_rfl
  | some keys =>
    simp only [PMF.map]
    refine Game.succProbability_bind_mono_on_support _ fun f _ => ?_
    match hv : verify s keys.publicKey f.message f.context f.signature with
    | none | some false =>
      simp only [Function.comp_apply, hv, Game.succProbability, Option.getD_none, Option.getD_some,
        PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, zero_le]
    | some true =>
      simp only [Function.comp_apply, hv, Option.getD_some, solves_extract_of_verify hv, le_refl]

/-- Expand an oracle's fixed-length commitment digest by Algorithm 29, including XOF
exhaustion at the Appendix C limit. -/
@[expose] def expandDigest (s : Level) (digest : FixedBytes (digestBytes s)) : Option Poly :=
  sampleInBall s digest.toList

open ModuleSIS.SelfTarget in
/-- Classical self-target forking for the three FIPS parameter sets, in the model where a fresh
commitment query returns a uniform digest. Algorithm 29 acts on those digest bytes. The
collision term is the largest distinct-digest collision probability of the fixed SHAKE256
expansion; the library gives it only the trivial bound of one
(tracked in [#4987](https://github.com/cslib-community/cslib-frontier/issues/4987)). -/
theorem selfTarget_digest_fork (s : Level) (Q : ℕ) {Coins : Type}
    (matrices : PMF (Matrix (Fin s.params.k) (Fin (s.params.k + s.params.ℓ + 1)) Poly))
    (coins : PMF Coins) (adv : Adversary s.params.k (s.params.k + s.params.ℓ) 256 8380417
      (FixedBytes (digestBytes s)) Coins)
    (hQ : ∀ A r, (adv A r).IsQueryBounded Q) :
    ((matrices.bind (game (expandDigest s) (compressedSelfTargetRadius s.params 13) coins adv))
      true).toReal ≤
      (Q + 1 : ℕ) / ((256 : ℝ) ^ digestBytes s) + Real.sqrt ((Q + 1 : ℕ) *
        ((matrices.bind fun A =>
          (reductionLaw 0 (expandDigest s) (compressedSelfTargetRadius s.params 13) Q coins adv
            A).map fun w =>
              decide (ModuleSIS.IsSolution A (2 * compressedSelfTargetRadius s.params 13) w))
          true + collisionMass (expandDigest s)).toReal) := by
  have hbyte : (2 : ℝ) ^ 8 = 256 := by norm_num
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, hbyte] using
    success_le_fork_digest (expandDigest s) (compressedSelfTargetRadius s.params 13) Q
      matrices coins adv hQ 0

end Cslib.Crypto.MLDSA.FIPS204
