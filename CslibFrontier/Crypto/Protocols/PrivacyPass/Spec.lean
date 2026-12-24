/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec

/-!
# RFC 9578 Privacy Pass VOPRF wire format and protocol specification

This module formalizes the wire structures, exact byte-level serialization and parsing, and
group-level protocol operations for IETF RFC 9578 (*Privacy Pass Issuance Protocols*, S. Celi,
A. Davidson, S. Valdez, and C. A. Wood, June 2024) in the privately verifiable VOPRF mode
(`token_type = 0x0001`, RFC 9578 Sections 5 and 8.2.1), together with the default `TokenChallenge`
and `Token` wire structures from IETF RFC 9577 (*The Privacy Pass HTTP Authentication Scheme*,
T. Pauly, S. Valdez, and C. A. Wood, June 2024; Sections 2.1.1, 2.2.1, and 2.2.3), built directly
on the merged RFC 9497 VOPRF specification (`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec`,
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat`, and
`CslibFrontier.Crypto.Primitives.ByteString.BigEndian`):

1. **RFC 9577 / RFC 9578 constants and wire structures (`TokenChallenge`, `TokenRequest`,
   `TokenResponse`, `Token`, `TokenInput`):** exact byte-level representations over
   `List Cslib.Crypto.Byte`, including RFC 9577 Section 2.1.1's `TokenChallenge` length
   constraints (`1 ≤ issuerName.length < 65536` and `redemptionContext.length ∈ {0, 32}`) and
   RFC 9578 Sections 5.1 and 5.4's 98-byte canonical `tokenInput` encoding
   `I2OSP(token_type, 2) || nonce || challenge_digest || token_key_id`.
2. **Exact round-trip parsing and injectivity:** complete serialization definedness
   characterizations (`*_isSome_iff`), exact serialized byte lengths (`*_length`), round-trip
   parsing (`parseTokenChallenge_serialize`, `parseTokenRequest_serialize`,
   `parseTokenResponse_serialize`, `parseToken_serialize`, `parseTokenInput_tokenInput`), exact
   parser characterizations (`parse*_eq_some_iff`), and injectivity
   (`serializeTokenChallenge_injective`, `serializeTokenRequest_injective`,
   `serializeTokenResponse_injective`, `serializeToken_injective`, `tokenInput_injective`).
3. **VOPRF Privacy Pass protocol operations:** `blindTokenInput`, `createTokenRequest`,
   `issueToken` (checking `sk ≠ 0`, `req.tokenType = tokenTypeVOPRF`, and
   `req.truncatedTokenKeyId = expectedTruncatedKeyId` before delegating to
   `RFC9497.voprfBlindEvaluate`), `finalizeToken` (checking `req.tokenType = tokenTypeVOPRF` and
   `req.truncatedTokenKeyId = truncatedKeyId tokenKeyId` before delegating to
   `RFC9497.voprfFinalize`), `verifyToken` (checking `sk ≠ 0`, `tok.tokenType = tokenTypeVOPRF`,
   and fixed field lengths before delegating to `RFC9497.evaluate`), and `redeemToken`.
4. **Honest completeness and abort/rejection boundaries:** `verifyToken_finalize` proves that
   every honestly blinded, issued, and finalized token under prime `q`, nonzero generator `g ≠ 0`,
   nonzero secret key `sk ≠ 0`, and nonzero `H1 (tokenInput ...) ≠ 0` passes both `verifyToken`
   and `redeemToken`, accompanied by `verifyToken_eq_true_iff`, zero-key and truncated-key-ID
   mismatch rejection lemmas, and identity-element abort lemmas.

## Scope

This module formalizes byte-level wire framing, single-key group-level VOPRF token
issuance/finalization (where multi-key issuers dispatch on `req.truncatedTokenKeyId` before
invoking `issueToken`), and token verification/redemption completeness and boundary rejection.
Direct-evaluation one-more unforgeability and single-request issuance blindness games live in
`CslibFrontier.Crypto.Protocols.PrivacyPass.Security`; full blind-issuance VOPRF OMUF and
malicious-issuer issuance-to-redemption unlinkability are tracked in `#18278`.

## Main definitions

* `Cslib.Crypto.Protocols.PrivacyPass.tokenTypeVOPRF`,
  `Cslib.Crypto.Protocols.PrivacyPass.nonceLength`,
  `Cslib.Crypto.Protocols.PrivacyPass.challengeDigestLength`,
  `Cslib.Crypto.Protocols.PrivacyPass.tokenKeyIdLength`,
  `Cslib.Crypto.Protocols.PrivacyPass.tokenInputLength`: RFC 9578 VOPRF wire constants.
* `Cslib.Crypto.Protocols.PrivacyPass.TokenChallenge`,
  `Cslib.Crypto.Protocols.PrivacyPass.TokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.TokenResponse`,
  `Cslib.Crypto.Protocols.PrivacyPass.Token`,
  `Cslib.Crypto.Protocols.PrivacyPass.TokenInput`,
  `Cslib.Crypto.Protocols.PrivacyPass.BlindTokenRequest`: RFC 9578 wire and group-level message
  records.
* `Cslib.Crypto.Protocols.PrivacyPass.tokenInput`,
  `Cslib.Crypto.Protocols.PrivacyPass.parseTokenInput`,
  `Cslib.Crypto.Protocols.PrivacyPass.serializeTokenChallenge`,
  `Cslib.Crypto.Protocols.PrivacyPass.parseTokenChallenge`,
  `Cslib.Crypto.Protocols.PrivacyPass.serializeTokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.parseTokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.serializeTokenResponse`,
  `Cslib.Crypto.Protocols.PrivacyPass.parseTokenResponse`,
  `Cslib.Crypto.Protocols.PrivacyPass.serializeToken`,
  `Cslib.Crypto.Protocols.PrivacyPass.parseToken`: wire framing and parsing.
* `Cslib.Crypto.Protocols.PrivacyPass.blindTokenInput`,
  `Cslib.Crypto.Protocols.PrivacyPass.createTokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.issueToken`,
  `Cslib.Crypto.Protocols.PrivacyPass.finalizeToken`,
  `Cslib.Crypto.Protocols.PrivacyPass.verifyToken`,
  `Cslib.Crypto.Protocols.PrivacyPass.redeemToken`: RFC 9578 VOPRF token protocol operations.

## Main results

* `Cslib.Crypto.Protocols.PrivacyPass.parseTokenChallenge_serialize`,
  `Cslib.Crypto.Protocols.PrivacyPass.serializeTokenChallenge_injective`,
  `Cslib.Crypto.Protocols.PrivacyPass.parseTokenRequest_serialize`,
  `Cslib.Crypto.Protocols.PrivacyPass.serializeTokenRequest_injective`,
  `Cslib.Crypto.Protocols.PrivacyPass.parseTokenResponse_serialize`,
  `Cslib.Crypto.Protocols.PrivacyPass.serializeTokenResponse_injective`,
  `Cslib.Crypto.Protocols.PrivacyPass.parseToken_serialize`,
  `Cslib.Crypto.Protocols.PrivacyPass.serializeToken_injective`,
  `Cslib.Crypto.Protocols.PrivacyPass.parseTokenInput_tokenInput`,
  `Cslib.Crypto.Protocols.PrivacyPass.tokenInput_injective`: exact wire round-trips and
  injectivity across all RFC 9578 wire messages and `tokenInput`.
* `Cslib.Crypto.Protocols.PrivacyPass.verifyToken_finalize`: exact honest completeness of
  VOPRF Privacy Pass token issuance, finalization, verification, and redemption.
* `Cslib.Crypto.Protocols.PrivacyPass.verifyToken_eq_true_iff`,
  `Cslib.Crypto.Protocols.PrivacyPass.verifyToken_zero_sk`,
  `Cslib.Crypto.Protocols.PrivacyPass.redeemToken_zero_sk`,
  `Cslib.Crypto.Protocols.PrivacyPass.createTokenRequest_eq_none_of_H1_zero`,
  `Cslib.Crypto.Protocols.PrivacyPass.issueToken_zero_sk`,
  `Cslib.Crypto.Protocols.PrivacyPass.issueToken_zero_blinded`,
  `Cslib.Crypto.Protocols.PrivacyPass.issueToken_of_truncatedKeyId_ne`,
  `Cslib.Crypto.Protocols.PrivacyPass.finalizeToken_zero_pk`,
  `Cslib.Crypto.Protocols.PrivacyPass.finalizeToken_zero_blinded`,
  `Cslib.Crypto.Protocols.PrivacyPass.finalizeToken_of_evaluated_zero`,
  `Cslib.Crypto.Protocols.PrivacyPass.finalizeToken_of_truncatedKeyId_ne`: exact verification
  characterization, zero-key and key-ID mismatch rejections, and identity-element abort boundary
  theorems.

## References

* T. Pauly, S. Valdez, and C. A. Wood, *The Privacy Pass HTTP Authentication Scheme*, IETF RFC
  9577, June 2024 (Sections 2.1.1, 2.2.1, and 2.2.3).
* S. Celi, A. Davidson, S. Valdez, and C. A. Wood, *Privacy Pass Issuance Protocols*, IETF RFC
  9578, June 2024 (Sections 5.1–5.5 and 8.2.1).
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IRTF RFC 9497, December 2023]
  [DavidsonFazHernandezSullivanWood2023] (Sections 2.1, 2.2, 3.2, 3.3.1, 3.3.2, and 4.4).
-/

public section

namespace Cslib.Crypto.Protocols.PrivacyPass

open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF
open Cslib.Crypto.Protocols.OPRF.RFC9497

/-! ### RFC 9578 VOPRF wire constants and parameter sizes -/

/-- RFC 9578 token type `0x0001` for privately verifiable VOPRF tokens
(RFC 9578 Sections 5.1, 5.3, and 8.2.1). -/
@[expose] def tokenTypeVOPRF : ℕ := 0x0001

/-- Fixed byte length of a Privacy Pass token `nonce` (`32` bytes; RFC 9577 Section 2.2.1;
RFC 9578 Sections 5.1 and 5.3). -/
@[expose] def nonceLength : ℕ := 32

/-- Fixed byte length of a Privacy Pass `challenge_digest` (`32` bytes, SHA-256; RFC 9577
Section 2.2.1; RFC 9578 Sections 5.1 and 5.3). -/
@[expose] def challengeDigestLength : ℕ := 32

/-- Fixed byte length of a Privacy Pass `token_key_id` (`32` bytes, SHA-256; RFC 9578
Sections 5.3, 5.5, and 8.2.1; `Nid = 32` in RFC 9577 Section 2.2.1). -/
@[expose] def tokenKeyIdLength : ℕ := 32

/-- Exact byte length of canonical `tokenInput`: `2 + 32 + 32 + 32 = 98` bytes. -/
@[expose] def tokenInputLength : ℕ := 2 + nonceLength + challengeDigestLength + tokenKeyIdLength

/-- Compute the 1-byte `truncated_token_key_id` as the last byte of `tokenKeyId` (defaulting to
`0x00` if empty; RFC 9578 Section 5.1). -/
@[expose] def truncatedKeyId (tokenKeyId : List Byte) : Byte :=
  tokenKeyId.getLastD 0x00

/-- `tokenInputLength` evaluates to `98`. -/
@[simp, scoped grind =]
theorem tokenInputLength_eq : tokenInputLength = 98 := rfl

/-! ### 1-byte big-endian length-prefixed framing (internal to `TokenChallenge`) -/

private def lenPrefixed1 (bs : List Byte) : Option (List Byte) :=
  (i2osp 1 bs.length).map (· ++ bs)

private def parseLenPrefixed1 : List Byte → Option (List Byte × List Byte)
  | b :: tail =>
      let len := os2ip [b]
      if len ≤ tail.length then
        some (tail.take len, tail.drop len)
      else
        none
  | [] => none

private theorem lenPrefixed1_isSome_iff {bs : List Byte} :
    (lenPrefixed1 bs).isSome ↔ bs.length < 256 := by
  simp only [lenPrefixed1, Option.isSome_map, i2osp_isSome_iff, pow_one]

private theorem parseLenPrefixed1_append {bs framed : List Byte}
    (h : lenPrefixed1 bs = some framed) (rest : List Byte) :
    parseLenPrefixed1 (framed ++ rest) = some (bs, rest) := by
  obtain ⟨hdr, hhdr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hlen : hdr.length = 1 := i2osp_length hhdr
  match hdr, hlen, hhdr with
  | [b], _, hhdr =>
    have hos : os2ip [b] = bs.length := os2ip_i2osp hhdr
    have hle : bs.length ≤ (bs ++ rest).length := by
      simp only [List.length_append]
      omega
    simp only [List.cons_append, List.nil_append, parseLenPrefixed1, hos, hle, ↓reduceIte,
      List.take_left, List.drop_left]

private theorem parseLenPrefixed1_eq_some_iff {stream payload rest : List Byte} :
    parseLenPrefixed1 stream = some (payload, rest) ↔
      ∃ framed, lenPrefixed1 payload = some framed ∧ stream = framed ++ rest := by
  constructor
  · intro h
    cases stream with
    | nil => cases h
    | cons b tail =>
      simp only [parseLenPrefixed1] at h
      split at h
      · next hle =>
        cases h
        have hplen : (tail.take (os2ip [b])).length = os2ip [b] :=
          List.length_take_of_le hle
        refine ⟨[b] ++ tail.take (os2ip [b]), ?_, ?_⟩
        · simp only [lenPrefixed1, hplen]
          have hi := i2osp_os2ip [b]
          simp only [List.length_cons, List.length_nil] at hi
          rw [hi, Option.map_some]
        · simp only [List.cons_append, List.nil_append, List.take_append_drop]
      · cases h
  · rintro ⟨_, hframed, rfl⟩
    exact parseLenPrefixed1_append hframed rest

/-! ### RFC 9577 / RFC 9578 wire structures -/

/-- RFC 9577 `TokenChallenge` wire structure (RFC 9577 Section 2.1.1, incorporated by RFC 9578
Section 8.2.1): carries the 2-byte `tokenType`, 2-byte length-prefixed `issuerName`, 1-byte
length-prefixed `redemptionContext`, and 2-byte length-prefixed `originInfo`. -/
@[ext] structure TokenChallenge where
  /-- Two-byte token type identifier (`0x0001` for privately verifiable VOPRF). -/
  tokenType : ℕ
  /-- Issuer name bytes (`<1..2^16-1>` in RFC 9577 Section 2.1.1). -/
  issuerName : List Byte
  /-- Optional redemption context bytes (`<0..32>`, length `0` or `32` in RFC 9577
  Section 2.1.1). -/
  redemptionContext : List Byte
  /-- Optional comma-separated origin information bytes (`<0..2^16-1>` in RFC 9577
  Section 2.1.1). -/
  originInfo : List Byte
  deriving DecidableEq, Repr

/-- RFC 9578 `TokenRequest` wire structure for VOPRF mode `0x0001` (RFC 9578 Section 5.1):
carries the 2-byte `tokenType`, 1-byte `truncatedTokenKeyId`, and fixed-length (`Ne`-byte)
serialized `blindedMsg`. -/
@[ext] structure TokenRequest where
  /-- Two-byte token type identifier. -/
  tokenType : ℕ
  /-- Single-byte truncated token key identifier (`token_key_id[len - 1]`). -/
  truncatedTokenKeyId : Byte
  /-- Serialized blinded group element (`Ne` bytes on the wire). -/
  blindedMsg : List Byte
  deriving DecidableEq, Repr

/-- RFC 9578 `TokenResponse` wire structure for VOPRF mode `0x0001` (RFC 9578 Section 5.2):
carries the fixed-length (`Ne`-byte) serialized `evaluatedMsg` and the fixed-length (`2 * Ns`-byte)
serialized batched DLEQ `evaluatedProof`. -/
@[ext] structure TokenResponse where
  /-- Serialized evaluated group element (`Ne` bytes on the wire). -/
  evaluatedMsg : List Byte
  /-- Serialized DLEQ proof (`2 * Ns` bytes on the wire). -/
  evaluatedProof : List Byte
  deriving DecidableEq, Repr

/-- Privacy Pass `Token` wire structure (RFC 9577 Section 2.2.1; RFC 9578 Sections 5.3 and 8.2.1):
carries the 2-byte `tokenType`, 32-byte `nonce`, 32-byte `challengeDigest`, 32-byte `tokenKeyId`,
and `Nk`-byte `authenticator`. -/
@[ext] structure Token where
  /-- Two-byte token type identifier (`0x0001` for VOPRF mode). -/
  tokenType : ℕ
  /-- Client-chosen 32-byte nonce. -/
  nonce : List Byte
  /-- 32-byte SHA-256 digest of the serialized `TokenChallenge`. -/
  challengeDigest : List Byte
  /-- 32-byte SHA-256 identifier of the issuer's token public key. -/
  tokenKeyId : List Byte
  /-- VOPRF authenticator output (`Nk = Nh` bytes in RFC 9578 Sections 5 and 8.2.1). -/
  authenticator : List Byte
  deriving DecidableEq, Repr

/-! ### Canonical `TokenInput` record, byte encoding, and parsing -/

/-- Canonical parsed fields of an RFC 9578 `token_input` / `token_authenticator_input`
(RFC 9578 Sections 5.1 and 5.4; `AuthenticatorInput` in RFC 9577 Section 2.2.3): pairs `tokenType`
with the three fixed-length 32-byte fields `nonce`, `challengeDigest`, and `tokenKeyId` so callers
cannot confuse the three `List Byte` components. -/
@[ext] structure TokenInput where
  /-- Two-byte token type identifier (`0x0001` for privately verifiable VOPRF). -/
  tokenType : ℕ
  /-- Client-chosen 32-byte nonce. -/
  nonce : List Byte
  /-- 32-byte SHA-256 digest of the serialized `TokenChallenge`. -/
  challengeDigest : List Byte
  /-- 32-byte SHA-256 identifier of the issuer's token public key. -/
  tokenKeyId : List Byte
  deriving DecidableEq, Repr

/-- Canonical RFC 9578 `token_input` byte encoding (RFC 9578 Sections 5.1 and 5.4;
`AuthenticatorInput` in RFC 9577 Section 2.2.3):
`I2OSP(tokenType, 2) || nonce || challengeDigest || tokenKeyId`, validating `tokenType < 65536`
and fixed 32-byte lengths for `nonce`, `challengeDigest`, and `tokenKeyId`. -/
@[expose] def tokenInput (inp : TokenInput) : Option (List Byte) :=
  if inp.nonce.length = nonceLength ∧ inp.challengeDigest.length = challengeDigestLength ∧
      inp.tokenKeyId.length = tokenKeyIdLength then
    (i2osp 2 inp.tokenType).map fun tt =>
      tt ++ inp.nonce ++ inp.challengeDigest ++ inp.tokenKeyId
  else
    none

/-- Parse a canonical 98-byte `tokenInput` byte list back into a structured `TokenInput`. -/
@[expose] def parseTokenInput (bs : List Byte) : Option TokenInput :=
  if bs.length = tokenInputLength then
    let tt := os2ip (bs.take 2)
    let rest₁ := bs.drop 2
    let nonce := rest₁.take nonceLength
    let rest₂ := rest₁.drop nonceLength
    let challengeDigest := rest₂.take challengeDigestLength
    let tokenKeyId := rest₂.drop challengeDigestLength
    some ⟨tt, nonce, challengeDigest, tokenKeyId⟩
  else
    none

/-- `tokenInput inp` succeeds if and only if `inp.tokenType < 65536` and all three fixed fields
have length `32`. -/
@[simp, scoped grind =]
theorem tokenInput_isSome_iff {inp : TokenInput} :
    (tokenInput inp).isSome ↔
      inp.tokenType < 65536 ∧ inp.nonce.length = nonceLength ∧
      inp.challengeDigest.length = challengeDigestLength ∧
      inp.tokenKeyId.length = tokenKeyIdLength := by
  unfold tokenInput
  by_cases hlen : inp.nonce.length = nonceLength ∧
      inp.challengeDigest.length = challengeDigestLength ∧
      inp.tokenKeyId.length = tokenKeyIdLength
  · simp only [hlen, ↓reduceIte, Option.isSome_map, i2osp_isSome_iff, and_true]
  · simp only [hlen, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false]

/-- Every successful `tokenInput` has exact length `tokenInputLength` (`98` bytes). -/
theorem tokenInput_length {inp : TokenInput} {bs : List Byte}
    (h : tokenInput inp = some bs) :
    bs.length = tokenInputLength := by
  unfold tokenInput at h
  split_ifs at h with hlen
  obtain ⟨tt, htt, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [List.length_append, i2osp_length htt, hlen.1, hlen.2.1, hlen.2.2, tokenInputLength]

/-- Exact round-trip parsing for `tokenInput`: `parseTokenInput` recovers `inp`. -/
theorem parseTokenInput_tokenInput {inp : TokenInput} {bs : List Byte}
    (h : tokenInput inp = some bs) :
    parseTokenInput bs = some inp := by
  have htot := tokenInput_length h
  unfold tokenInput at h
  split_ifs at h with hlen
  obtain ⟨tt, htt, rfl⟩ := Option.map_eq_some_iff.mp h
  have httLen : tt.length = 2 := i2osp_length htt
  have httOs : os2ip tt = inp.tokenType := os2ip_i2osp htt
  have htake2 : (tt ++ inp.nonce ++ inp.challengeDigest ++ inp.tokenKeyId).take 2 = tt := by
    rw [List.append_assoc, List.append_assoc, ← httLen, List.take_left]
  have hdrop2 : (tt ++ inp.nonce ++ inp.challengeDigest ++ inp.tokenKeyId).drop 2 =
      inp.nonce ++ inp.challengeDigest ++ inp.tokenKeyId := by
    rw [List.append_assoc, List.append_assoc, ← httLen, List.drop_left, List.append_assoc]
  have htakeN : (inp.nonce ++ inp.challengeDigest ++ inp.tokenKeyId).take nonceLength =
      inp.nonce := by
    rw [List.append_assoc, ← hlen.1, List.take_left]
  have hdropN : (inp.nonce ++ inp.challengeDigest ++ inp.tokenKeyId).drop nonceLength =
      inp.challengeDigest ++ inp.tokenKeyId := by
    rw [List.append_assoc, ← hlen.1, List.drop_left]
  have htakeC : (inp.challengeDigest ++ inp.tokenKeyId).take challengeDigestLength =
      inp.challengeDigest := by
    rw [← hlen.2.1, List.take_left]
  have hdropC : (inp.challengeDigest ++ inp.tokenKeyId).drop challengeDigestLength =
      inp.tokenKeyId := by
    rw [← hlen.2.1, List.drop_left]
  simp only [parseTokenInput, htot, ↓reduceIte, htake2, httOs, hdrop2, htakeN, hdropN, htakeC,
    hdropC]

/-- Exact characterization of `parseTokenInput`. -/
theorem parseTokenInput_eq_some_iff {bs : List Byte} {inp : TokenInput} :
    parseTokenInput bs = some inp ↔ tokenInput inp = some bs := by
  constructor
  · intro h
    unfold parseTokenInput at h
    split_ifs at h with hlen
    cases h
    have h2 : (bs.take 2).length = 2 := by
      rw [List.length_take]
      simp only [hlen, tokenInputLength, nonceLength, challengeDigestLength, tokenKeyIdLength]
      omega
    have hrest1 : (bs.drop 2).length = nonceLength + challengeDigestLength + tokenKeyIdLength := by
      rw [List.length_drop, hlen, tokenInputLength]
      omega
    have hN : ((bs.drop 2).take nonceLength).length = nonceLength := by
      rw [List.length_take, hrest1]
      omega
    have hrest2 : ((bs.drop 2).drop nonceLength).length =
        challengeDigestLength + tokenKeyIdLength := by
      rw [List.length_drop, hrest1]
      omega
    have hC : (((bs.drop 2).drop nonceLength).take challengeDigestLength).length =
        challengeDigestLength := by
      rw [List.length_take, hrest2]
      omega
    have hK : (((bs.drop 2).drop nonceLength).drop challengeDigestLength).length =
        tokenKeyIdLength := by
      rw [List.length_drop, hrest2]
      omega
    have hi : i2osp 2 (os2ip (bs.take 2)) = some (bs.take 2) := by
      simpa only [h2] using i2osp_os2ip (bs.take 2)
    have hcat : bs.take 2 ++ (bs.drop 2).take nonceLength ++
        ((bs.drop 2).drop nonceLength).take challengeDigestLength ++
        ((bs.drop 2).drop nonceLength).drop challengeDigestLength = bs := by
      rw [List.append_assoc (bs.take 2 ++ _), List.take_append_drop,
        List.append_assoc, List.take_append_drop, List.take_append_drop]
    simp only [tokenInput, hN, hC, hK, and_self, ↓reduceIte, hi, Option.map_some, hcat]
  · exact parseTokenInput_tokenInput

/-- `tokenInput` is injective on `TokenInput`. -/
theorem tokenInput_injective {inp₁ inp₂ : TokenInput} {bs : List Byte}
    (h₁ : tokenInput inp₁ = some bs) (h₂ : tokenInput inp₂ = some bs) :
    inp₁ = inp₂ :=
  Option.some.inj ((parseTokenInput_tokenInput h₁).symm.trans (parseTokenInput_tokenInput h₂))

/-- Canonical `tokenInput` associated with a `Token`. -/
@[expose] def Token.input (tok : Token) : Option (List Byte) :=
  tokenInput ⟨tok.tokenType, tok.nonce, tok.challengeDigest, tok.tokenKeyId⟩

/-- `Token.input` expands directly to `tokenInput`. -/
@[simp, scoped grind =]
theorem Token.input_eq (tok : Token) :
    tok.input = tokenInput ⟨tok.tokenType, tok.nonce, tok.challengeDigest, tok.tokenKeyId⟩ := rfl

/-! ### Wire serialization and parsing for `TokenChallenge`, `TokenRequest`, `TokenResponse`,
and `Token` -/

/-- Serialize a `TokenChallenge` into wire bytes (RFC 9577 Section 2.1.1, incorporated by
RFC 9578 Section 8.2.1):
`I2OSP(tokenType, 2) || lenPrefixed(issuerName) || I2OSP(|redemptionContext|, 1) ||
redemptionContext || lenPrefixed(originInfo)`. Enforces the RFC 9577 Section 2.1.1 wire length
constraints: `tokenType < 65536`, `1 ≤ issuerName.length < 65536` (`issuer_name<1..2^16-1>`),
`redemptionContext.length = 0 ∨ redemptionContext.length = 32` (`redemption_context<0..32>`),
and `originInfo.length < 65536` (`origin_info<0..2^16-1>`). -/
@[expose] def serializeTokenChallenge (c : TokenChallenge) : Option (List Byte) :=
  if 1 ≤ c.issuerName.length ∧
      (c.redemptionContext.length = 0 ∨ c.redemptionContext.length = 32) then do
    let tt ← i2osp 2 c.tokenType
    let issuer ← Wire.lenPrefixed c.issuerName
    let ctx ← (i2osp 1 c.redemptionContext.length).map (· ++ c.redemptionContext)
    let orig ← Wire.lenPrefixed c.originInfo
    pure (tt ++ issuer ++ ctx ++ orig)
  else
    none

/-- Parse a complete `TokenChallenge` byte encoding (RFC 9577 Section 2.1.1, incorporated by
RFC 9578 Section 8.2.1), enforcing non-empty `issuerName`, `redemptionContext` length `0` or `32`,
and rejecting truncated or trailing bytes. -/
@[expose] def parseTokenChallenge : List Byte → Option TokenChallenge
  | b₀ :: b₁ :: tail => do
      let (issuer, r₁) ← Wire.parseLenPrefixed tail
      if issuer.isEmpty then
        none
      else
        let (ctx, r₂) ← match r₁ with
          | b :: rest =>
              let len := os2ip [b]
              if (len = 0 ∨ len = 32) ∧ len ≤ rest.length then
                some (rest.take len, rest.drop len)
              else
                none
          | [] => none
        let (orig, r₃) ← Wire.parseLenPrefixed r₂
        if r₃.isEmpty then
          pure ⟨os2ip [b₀, b₁], issuer, ctx, orig⟩
        else
          none
  | _ => none

private theorem serializeTokenChallenge_eq (c : TokenChallenge) :
    serializeTokenChallenge c =
      if 1 ≤ c.issuerName.length ∧
          (c.redemptionContext.length = 0 ∨ c.redemptionContext.length = 32) then (do
        let tt ← i2osp 2 c.tokenType
        let issuer ← Wire.lenPrefixed c.issuerName
        let ctx ← lenPrefixed1 c.redemptionContext
        let orig ← Wire.lenPrefixed c.originInfo
        pure (tt ++ issuer ++ ctx ++ orig))
      else
        none := rfl

private theorem parseTokenChallenge_cons_cons (b₀ b₁ : Byte) (tail : List Byte) :
    parseTokenChallenge (b₀ :: b₁ :: tail) = (do
      let (issuer, r₁) ← Wire.parseLenPrefixed tail
      if issuer.isEmpty then
        none
      else
        let (ctx, r₂) ← parseLenPrefixed1 r₁
        if ctx.length = 0 ∨ ctx.length = 32 then
          let (orig, r₃) ← Wire.parseLenPrefixed r₂
          if r₃.isEmpty then
            pure ⟨os2ip [b₀, b₁], issuer, ctx, orig⟩
          else
            none
        else
          none) := by
  simp only [parseTokenChallenge, Option.bind_eq_bind]
  congr 1
  funext ⟨issuer, r₁⟩
  split_ifs
  · rfl
  · cases r₁ with
    | nil => rfl
    | cons b rest =>
      dsimp only [parseLenPrefixed1]
      by_cases hle : os2ip [b] ≤ rest.length
      · have htake : (rest.take (os2ip [b])).length = os2ip [b] := List.length_take_of_le hle
        by_cases hctx : os2ip [b] = 0 ∨ os2ip [b] = 32
        · simp only [hctx, hle, and_self, ↓reduceIte, Option.bind_some, htake]
        · simp only [hctx, false_and, ↓reduceIte, hle, Option.bind_none, Option.bind_some, htake]
      · simp only [hle, and_false, ↓reduceIte, Option.bind_none]

/-- `serializeTokenChallenge c` succeeds if and only if `tokenType < 65536`,
`1 ≤ issuerName.length`, `issuerName.length < 65536`,
`redemptionContext.length = 0 ∨ redemptionContext.length = 32`, and `originInfo.length < 65536`. -/
@[simp, scoped grind =]
theorem serializeTokenChallenge_isSome_iff {c : TokenChallenge} :
    (serializeTokenChallenge c).isSome ↔
      c.tokenType < 65536 ∧ 1 ≤ c.issuerName.length ∧ c.issuerName.length < 65536 ∧
      (c.redemptionContext.length = 0 ∨ c.redemptionContext.length = 32) ∧
      c.originInfo.length < 65536 := by
  constructor
  · intro h
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h
    rw [serializeTokenChallenge_eq] at hbs
    split_ifs at hbs with hbounds
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hbs
    obtain ⟨tt, htt, iss, hiss, ctx, hctx, orig, horig, _⟩ := hbs
    exact ⟨by simpa using i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨tt, htt⟩),
      hbounds.1,
      Wire.lenPrefixed_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨iss, hiss⟩),
      hbounds.2,
      Wire.lenPrefixed_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨orig, horig⟩)⟩
  · rintro ⟨htt, hiss1, hiss, hctx, horig⟩
    have hctx256 : c.redemptionContext.length < 256 := by omega
    obtain ⟨tt, htt'⟩ := Option.isSome_iff_exists.mp
      ((i2osp_isSome_iff (len := 2) (n := c.tokenType)).mpr (by simpa using htt))
    obtain ⟨iss, hiss'⟩ := Option.isSome_iff_exists.mp (Wire.lenPrefixed_isSome_iff.mpr hiss)
    obtain ⟨ctx, hctx'⟩ := Option.isSome_iff_exists.mp (lenPrefixed1_isSome_iff.mpr hctx256)
    obtain ⟨orig, horig'⟩ := Option.isSome_iff_exists.mp (Wire.lenPrefixed_isSome_iff.mpr horig)
    exact Option.isSome_iff_exists.mpr ⟨tt ++ iss ++ ctx ++ orig, by
      rw [serializeTokenChallenge_eq]
      simp only [hiss1, hctx, and_self, ↓reduceIte, Option.bind_eq_bind, htt', hiss', hctx', horig',
        Option.bind_some, Option.pure_def]⟩

/-- Every successful `serializeTokenChallenge c` has exact length
`7 + c.issuerName.length + c.redemptionContext.length + c.originInfo.length`. -/
theorem serializeTokenChallenge_length {c : TokenChallenge} {bs : List Byte}
    (h : serializeTokenChallenge c = some bs) :
    bs.length = 7 + c.issuerName.length + c.redemptionContext.length + c.originInfo.length := by
  rw [serializeTokenChallenge_eq] at h
  split_ifs at h with hbounds
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨tt, htt, iss, hiss, ctx, hctx, orig, horig, rfl⟩ := h
  obtain ⟨hdr, hhdr, rfl⟩ := Option.map_eq_some_iff.mp hctx
  simp only [List.length_append, i2osp_length htt, Wire.lenPrefixed_length hiss,
    i2osp_length hhdr, Wire.lenPrefixed_length horig]
  omega

/-- Exact round-trip parsing for `TokenChallenge`: `parseTokenChallenge` inverts
`serializeTokenChallenge`. -/
theorem parseTokenChallenge_serialize {c : TokenChallenge} {bs : List Byte}
    (h : serializeTokenChallenge c = some bs) :
    parseTokenChallenge bs = some c := by
  rw [serializeTokenChallenge_eq] at h
  split_ifs at h with hbounds
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨tt, htt, iss, hiss, ctx, hctx, orig, horig, rfl⟩ := h
  have httLen : tt.length = 2 := i2osp_length htt
  have hissne : c.issuerName.isEmpty = false := by
    cases his : c.issuerName with
    | nil => simp only [his, List.length_nil] at hbounds; omega
    | cons _ _ => rfl
  match tt, httLen, htt with
  | [b₀, b₁], _, htt =>
    have hos : os2ip [b₀, b₁] = c.tokenType := os2ip_i2osp htt
    have hp1 : Wire.parseLenPrefixed (iss ++ ctx ++ orig) = some (c.issuerName, ctx ++ orig) := by
      rw [List.append_assoc]
      exact Wire.parseLenPrefixed_append hiss (ctx ++ orig)
    have hp2 : parseLenPrefixed1 (ctx ++ orig) = some (c.redemptionContext, orig) :=
      parseLenPrefixed1_append hctx orig
    have hp3 : Wire.parseLenPrefixed orig = some (c.originInfo, []) := by
      simpa only [List.append_nil] using Wire.parseLenPrefixed_append horig []
    simp only [List.append_assoc, List.cons_append, List.nil_append, parseTokenChallenge_cons_cons,
      Option.bind_eq_bind]
    rw [← List.append_assoc iss ctx orig, hp1]
    simp only [Option.bind_some, hissne, Bool.false_eq_true, ↓reduceIte, hp2, hbounds.2, hp3,
      List.isEmpty_nil, Option.pure_def, hos]

/-- Exact characterization of `parseTokenChallenge`. -/
theorem parseTokenChallenge_eq_some_iff {bs : List Byte} {c : TokenChallenge} :
    parseTokenChallenge bs = some c ↔ serializeTokenChallenge c = some bs := by
  constructor
  · intro h
    cases bs with
    | nil => cases h
    | cons b₀ t₀ =>
      cases t₀ with
      | nil => cases h
      | cons b₁ tail =>
        simp only [parseTokenChallenge_cons_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨iss, r₁⟩, hp1, h1⟩ := h
        split_ifs at h1 with hissempty
        simp only [Option.bind_eq_some_iff] at h1
        obtain ⟨⟨ctx, r₂⟩, hp2, h2⟩ := h1
        split_ifs at h2 with hctx
        simp only [Option.bind_eq_some_iff] at h2
        obtain ⟨⟨orig, r₃⟩, hp3, hfin⟩ := h2
        split_ifs at hfin with hempty
        have hr3 : r₃ = [] := List.isEmpty_iff.mp hempty
        subst hr3
        simp only [Option.pure_def, Option.some.injEq] at hfin
        subst hfin
        have hiss1 : 1 ≤ iss.length := by
          cases iss with
          | nil => simp only [List.isEmpty_nil, not_true_eq_false] at hissempty
          | cons _ _ => simp only [List.length_cons]; omega
        obtain ⟨f1, hf1, htail⟩ := Wire.parseLenPrefixed_eq_some_iff.mp hp1
        obtain ⟨f2, hf2, hr1⟩ := parseLenPrefixed1_eq_some_iff.mp hp2
        obtain ⟨f3, hf3, hr2⟩ := Wire.parseLenPrefixed_eq_some_iff.mp hp3
        subst htail; subst hr1; subst hr2
        have htt : i2osp 2 (os2ip [b₀, b₁]) = some [b₀, b₁] := by
          simpa only [List.length_cons, List.length_nil] using i2osp_os2ip [b₀, b₁]
        simp only [serializeTokenChallenge_eq, hiss1, hctx, and_self, ↓reduceIte,
          Option.bind_eq_bind, htt, hf1, hf2, hf3, Option.bind_some, Option.pure_def,
          List.append_nil, List.cons_append, List.nil_append, List.append_assoc]
  · exact parseTokenChallenge_serialize

/-- `serializeTokenChallenge` is injective on successful serializations. -/
theorem serializeTokenChallenge_injective {c₁ c₂ : TokenChallenge} {bs : List Byte}
    (h₁ : serializeTokenChallenge c₁ = some bs) (h₂ : serializeTokenChallenge c₂ = some bs) :
    c₁ = c₂ :=
  Option.some.inj ((parseTokenChallenge_serialize h₁).symm.trans (parseTokenChallenge_serialize h₂))

/-- Serialize an RFC 9578 VOPRF `TokenRequest` with fixed element length `Ne` (RFC 9578
Section 5.1): `I2OSP(tokenType, 2) || truncatedTokenKeyId || blindedMsg`, validating
`tokenType < 65536` and `blindedMsg.length = Ne`. -/
@[expose] def serializeTokenRequest (Ne : ℕ) (req : TokenRequest) : Option (List Byte) :=
  if req.blindedMsg.length = Ne then
    (i2osp 2 req.tokenType).map fun tt => tt ++ [req.truncatedTokenKeyId] ++ req.blindedMsg
  else
    none

/-- Parse an RFC 9578 VOPRF `TokenRequest` of fixed element length `Ne`. -/
@[expose] def parseTokenRequest (Ne : ℕ) : List Byte → Option TokenRequest
  | b₀ :: b₁ :: tid :: tail =>
      if tail.length = Ne then
        some ⟨os2ip [b₀, b₁], tid, tail⟩
      else
        none
  | _ => none

/-- `serializeTokenRequest Ne req` succeeds if and only if `req.tokenType < 65536` and
`req.blindedMsg.length = Ne`. -/
@[simp, scoped grind =]
theorem serializeTokenRequest_isSome_iff {Ne : ℕ} {req : TokenRequest} :
    (serializeTokenRequest Ne req).isSome ↔ req.tokenType < 65536 ∧ req.blindedMsg.length = Ne := by
  unfold serializeTokenRequest
  by_cases hlen : req.blindedMsg.length = Ne
  · simp only [hlen, ↓reduceIte, Option.isSome_map, i2osp_isSome_iff, and_true]
  · simp only [hlen, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false]

/-- Every successful `serializeTokenRequest Ne req` has exact length `3 + Ne`. -/
theorem serializeTokenRequest_length {Ne : ℕ} {req : TokenRequest} {bs : List Byte}
    (h : serializeTokenRequest Ne req = some bs) : bs.length = 3 + Ne := by
  unfold serializeTokenRequest at h
  split_ifs at h with hlen
  obtain ⟨tt, htt, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [List.length_append, List.length_cons, List.length_nil, i2osp_length htt, hlen]

/-- Exact round-trip parsing for `TokenRequest`: `parseTokenRequest Ne` inverts
`serializeTokenRequest Ne`. -/
theorem parseTokenRequest_serialize {Ne : ℕ} {req : TokenRequest} {bs : List Byte}
    (h : serializeTokenRequest Ne req = some bs) :
    parseTokenRequest Ne bs = some req := by
  unfold serializeTokenRequest at h
  split_ifs at h with hlen
  obtain ⟨tt, htt, rfl⟩ := Option.map_eq_some_iff.mp h
  have httLen : tt.length = 2 := i2osp_length htt
  match tt, httLen, htt with
  | [b₀, b₁], _, htt =>
    simp only [List.cons_append, List.nil_append, parseTokenRequest, hlen, ↓reduceIte,
      os2ip_i2osp htt]

/-- Exact characterization of `parseTokenRequest`. -/
theorem parseTokenRequest_eq_some_iff {Ne : ℕ} {bs : List Byte} {req : TokenRequest} :
    parseTokenRequest Ne bs = some req ↔ serializeTokenRequest Ne req = some bs := by
  constructor
  · intro h
    cases bs with
    | nil => cases h
    | cons b₀ t₀ =>
      cases t₀ with
      | nil => cases h
      | cons b₁ t₁ =>
        cases t₁ with
        | nil => cases h
        | cons tid tail =>
          simp only [parseTokenRequest] at h
          split_ifs at h with hlen
          cases h
          have htt : i2osp 2 (os2ip [b₀, b₁]) = some [b₀, b₁] := by
            simpa only [List.length_cons, List.length_nil] using i2osp_os2ip [b₀, b₁]
          simp only [serializeTokenRequest, hlen, ↓reduceIte, htt, Option.map_some,
            List.cons_append, List.nil_append]
  · exact parseTokenRequest_serialize

/-- `serializeTokenRequest Ne` is injective on successful serializations. -/
theorem serializeTokenRequest_injective {Ne : ℕ} {r₁ r₂ : TokenRequest} {bs : List Byte}
    (h₁ : serializeTokenRequest Ne r₁ = some bs) (h₂ : serializeTokenRequest Ne r₂ = some bs) :
    r₁ = r₂ :=
  Option.some.inj ((parseTokenRequest_serialize h₁).symm.trans (parseTokenRequest_serialize h₂))

/-- Serialize an RFC 9578 VOPRF `TokenResponse` with fixed element length `Ne` and proof length
`proofLen` (`Ns + Ns = 2 * Ns` for RFC 9497 Section 2.2 batched DLEQ; RFC 9578 Section 5.2):
`evaluatedMsg || evaluatedProof`. -/
@[expose] def serializeTokenResponse (Ne proofLen : ℕ) (resp : TokenResponse) :
    Option (List Byte) :=
  if resp.evaluatedMsg.length = Ne ∧ resp.evaluatedProof.length = proofLen then
    some (resp.evaluatedMsg ++ resp.evaluatedProof)
  else
    none

/-- Parse an RFC 9578 VOPRF `TokenResponse` of fixed element length `Ne` and proof length
`proofLen`. -/
@[expose] def parseTokenResponse (Ne proofLen : ℕ) (bs : List Byte) : Option TokenResponse :=
  if bs.length = Ne + proofLen then
    some ⟨bs.take Ne, bs.drop Ne⟩
  else
    none

/-- `serializeTokenResponse Ne proofLen resp` succeeds if and only if `evaluatedMsg.length = Ne`
and `evaluatedProof.length = proofLen`. -/
@[simp, scoped grind =]
theorem serializeTokenResponse_isSome_iff {Ne proofLen : ℕ} {resp : TokenResponse} :
    (serializeTokenResponse Ne proofLen resp).isSome ↔
      resp.evaluatedMsg.length = Ne ∧ resp.evaluatedProof.length = proofLen := by
  unfold serializeTokenResponse
  split_ifs with h <;> simp [h]

/-- Every successful `serializeTokenResponse Ne proofLen resp` has exact length
`Ne + proofLen`. -/
theorem serializeTokenResponse_length {Ne proofLen : ℕ} {resp : TokenResponse} {bs : List Byte}
    (h : serializeTokenResponse Ne proofLen resp = some bs) : bs.length = Ne + proofLen := by
  unfold serializeTokenResponse at h
  split_ifs at h with hlen
  cases h
  rw [List.length_append, hlen.1, hlen.2]

/-- Exact round-trip parsing for `TokenResponse`: `parseTokenResponse Ne proofLen` inverts
`serializeTokenResponse Ne proofLen`. -/
theorem parseTokenResponse_serialize {Ne proofLen : ℕ} {resp : TokenResponse} {bs : List Byte}
    (h : serializeTokenResponse Ne proofLen resp = some bs) :
    parseTokenResponse Ne proofLen bs = some resp := by
  have htot := serializeTokenResponse_length h
  unfold serializeTokenResponse at h
  split_ifs at h with hlen
  cases h
  simp only [parseTokenResponse, htot, ↓reduceIte, ← hlen.1, List.take_left, List.drop_left]

/-- Exact characterization of `parseTokenResponse`. -/
theorem parseTokenResponse_eq_some_iff {Ne proofLen : ℕ} {bs : List Byte} {resp : TokenResponse} :
    parseTokenResponse Ne proofLen bs = some resp ↔
      serializeTokenResponse Ne proofLen resp = some bs := by
  constructor
  · intro h
    unfold parseTokenResponse at h
    split_ifs at h with hlen
    cases h
    have h1 : (bs.take Ne).length = Ne := by
      rw [List.length_take, hlen]
      omega
    have h2 : (bs.drop Ne).length = proofLen := by
      rw [List.length_drop, hlen]
      omega
    simp only [serializeTokenResponse, h1, h2, and_self, ↓reduceIte, List.take_append_drop]
  · exact parseTokenResponse_serialize

/-- `serializeTokenResponse Ne proofLen` is injective on successful serializations. -/
theorem serializeTokenResponse_injective {Ne proofLen : ℕ} {r₁ r₂ : TokenResponse} {bs : List Byte}
    (h₁ : serializeTokenResponse Ne proofLen r₁ = some bs)
    (h₂ : serializeTokenResponse Ne proofLen r₂ = some bs) :
    r₁ = r₂ :=
  Option.some.inj ((parseTokenResponse_serialize h₁).symm.trans (parseTokenResponse_serialize h₂))

/-- Serialize a Privacy Pass `Token` with fixed authenticator length `Nk` (`Nh` for VOPRF mode;
RFC 9577 Section 2.2.1; RFC 9578 Sections 5, 5.3, and 8.2.1): `tokenInput || authenticator`. -/
@[expose] def serializeToken (Nk : ℕ) (tok : Token) : Option (List Byte) :=
  if tok.authenticator.length = Nk then
    tok.input.map (· ++ tok.authenticator)
  else
    none

/-- Parse a Privacy Pass `Token` of fixed authenticator length `Nk` (RFC 9577 Section 2.2.1;
RFC 9578 Section 5.3). -/
@[expose] def parseToken (Nk : ℕ) (bs : List Byte) : Option Token :=
  if bs.length = tokenInputLength + Nk then
    (parseTokenInput (bs.take tokenInputLength)).map fun inp =>
      ⟨inp.tokenType, inp.nonce, inp.challengeDigest, inp.tokenKeyId, bs.drop tokenInputLength⟩
  else
    none

/-- `serializeToken Nk tok` succeeds if and only if `tokenType < 65536`, the three fixed fields
each have length `32`, and `authenticator.length = Nk`. -/
@[simp, scoped grind =]
theorem serializeToken_isSome_iff {Nk : ℕ} {tok : Token} :
    (serializeToken Nk tok).isSome ↔
      tok.tokenType < 65536 ∧ tok.nonce.length = nonceLength ∧
      tok.challengeDigest.length = challengeDigestLength ∧
      tok.tokenKeyId.length = tokenKeyIdLength ∧ tok.authenticator.length = Nk := by
  unfold serializeToken
  by_cases hlen : tok.authenticator.length = Nk
  · simp only [hlen, ↓reduceIte, Option.isSome_map, Token.input_eq, tokenInput_isSome_iff, and_true]
  · simp only [hlen, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false]

/-- Every successful `serializeToken Nk tok` has exact length `tokenInputLength + Nk`
(`98 + Nk` bytes). -/
theorem serializeToken_length {Nk : ℕ} {tok : Token} {bs : List Byte}
    (h : serializeToken Nk tok = some bs) : bs.length = tokenInputLength + Nk := by
  unfold serializeToken at h
  split_ifs at h with hlen
  obtain ⟨ti, hti, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_append, tokenInput_length hti, hlen]

/-- Exact round-trip parsing for `Token`: `parseToken Nk` inverts `serializeToken Nk`. -/
theorem parseToken_serialize {Nk : ℕ} {tok : Token} {bs : List Byte}
    (h : serializeToken Nk tok = some bs) :
    parseToken Nk bs = some tok := by
  have htot := serializeToken_length h
  unfold serializeToken at h
  split_ifs at h with hlen
  obtain ⟨ti, hti, rfl⟩ := Option.map_eq_some_iff.mp h
  have htiLen : ti.length = tokenInputLength := tokenInput_length hti
  simp only [parseToken, htot, ↓reduceIte, ← htiLen, List.take_left, List.drop_left,
    parseTokenInput_tokenInput hti, Option.map_some]

/-- Exact characterization of `parseToken`. -/
theorem parseToken_eq_some_iff {Nk : ℕ} {bs : List Byte} {tok : Token} :
    parseToken Nk bs = some tok ↔ serializeToken Nk tok = some bs := by
  constructor
  · intro h
    unfold parseToken at h
    split_ifs at h with hlen
    obtain ⟨inp, hparse, rfl⟩ := Option.map_eq_some_iff.mp h
    have hti : tokenInput inp = some (bs.take tokenInputLength) :=
      parseTokenInput_eq_some_iff.mp hparse
    have hauth : (bs.drop tokenInputLength).length = Nk := by
      rw [List.length_drop, hlen]
      omega
    simp only [serializeToken, hauth, ↓reduceIte, Token.input_eq, hti, Option.map_some,
      List.take_append_drop]
  · exact parseToken_serialize

/-- `serializeToken Nk` is injective on successful serializations. -/
theorem serializeToken_injective {Nk : ℕ} {t₁ t₂ : Token} {bs : List Byte}
    (h₁ : serializeToken Nk t₁ = some bs) (h₂ : serializeToken Nk t₂ = some bs) :
    t₁ = t₂ :=
  Option.some.inj ((parseToken_serialize h₁).symm.trans (parseToken_serialize h₂))

/-! ### Group-level RFC 9578 VOPRF protocol operations -/

/-- Typed group-level Privacy Pass token request over a prime-order group `G`: pairs the 2-byte
`tokenType` and 1-byte `truncatedTokenKeyId` with the blinded group element `r • H1(tokenInput)`. -/
@[ext] structure BlindTokenRequest (G : Type) where
  /-- Two-byte token type identifier (`tokenTypeVOPRF = 0x0001`). -/
  tokenType : ℕ
  /-- Single-byte truncated token key identifier. -/
  truncatedTokenKeyId : Byte
  /-- Blinded group element `r • H1(tokenInput)`. -/
  blindedElement : G
  deriving DecidableEq, Repr

section Protocol

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Client-side VOPRF blinding of a Privacy Pass token input (RFC 9578 Section 5.1): encodes
`tokenInput` for `tokenTypeVOPRF` and delegates to `RFC9497.blind` (RFC 9497 Sections 3.3.1 and
3.3.2). -/
@[expose] def blindTokenInput (H1 : List Byte → G)
    (nonce challengeDigest tokenKeyId : List Byte) (r : (ZMod q)ˣ) : Option G := do
  let ti ← tokenInput ⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId⟩
  RFC9497.blind H1 ti r

/-- Client-side Privacy Pass VOPRF `TokenRequest` construction (RFC 9578 Section 5.1): blinds the
canonical `tokenInput` and packages
`(tokenTypeVOPRF, truncatedKeyId tokenKeyId, blindedElement)`. -/
@[expose] def createTokenRequest (H1 : List Byte → G)
    (nonce challengeDigest tokenKeyId : List Byte) (r : (ZMod q)ˣ) :
    Option (BlindTokenRequest G) := do
  let blinded ← blindTokenInput H1 nonce challengeDigest tokenKeyId r
  some ⟨tokenTypeVOPRF, truncatedKeyId tokenKeyId, blinded⟩

/-- Issuer-side Privacy Pass VOPRF token issuance (RFC 9578 Section 5.2): checks that the
issuer's secret key is nonzero (`sk ≠ 0`), `req.tokenType = tokenTypeVOPRF`, and
`req.truncatedTokenKeyId = expectedTruncatedKeyId`, then delegates to `RFC9497.voprfBlindEvaluate`
(RFC 9497 Section 3.3.2), returning the evaluated group element and batched DLEQ proof. -/
@[expose] def issueToken (g : G) (hashes : DLEQHashes q G) (sk : ZMod q)
    (expectedTruncatedKeyId : Byte) (req : BlindTokenRequest G) (proofNonce : ZMod q) :
    Option (VerifiableEvaluation q G) :=
  if sk ≠ 0 ∧ req.tokenType = tokenTypeVOPRF ∧
      req.truncatedTokenKeyId = expectedTruncatedKeyId then
    RFC9497.voprfBlindEvaluate g hashes sk req.blindedElement proofNonce
  else
    none

/-- Client-side Privacy Pass VOPRF token finalization (RFC 9578 Section 5.3): checks
`req.tokenType = tokenTypeVOPRF` and `req.truncatedTokenKeyId = truncatedKeyId tokenKeyId`,
reconstructs `tokenInput`, verifies the batched DLEQ proof and unblinds via
`RFC9497.voprfFinalize` (RFC 9497 Section 3.3.2), and assembles the resulting `Token`. -/
@[expose] def finalizeToken (g : G) (hashes : DLEQHashes q G)
    (H2 : List Byte → G → List Byte) (pk : G)
    (nonce challengeDigest tokenKeyId : List Byte)
    (r : (ZMod q)ˣ) (req : BlindTokenRequest G)
    (resp : VerifiableEvaluation q G) : Option Token :=
  if req.tokenType = tokenTypeVOPRF ∧ req.truncatedTokenKeyId = truncatedKeyId tokenKeyId then do
    let ti ← tokenInput ⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId⟩
    let auth ← RFC9497.voprfFinalize g hashes H2 pk ti r req.blindedElement resp
    some ⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId, auth⟩
  else
    none

/-- Origin/issuer-side Privacy Pass VOPRF token verification (RFC 9578 Section 5.4): checks that
the secret key is nonzero (`sk ≠ 0`), `tok.tokenType = tokenTypeVOPRF`, validates fixed field
lengths via `Token.input`, and checks `RFC9497.evaluate H1 H2 sk ti = some tok.authenticator`. -/
@[expose] def verifyToken (H1 : List Byte → G) (H2 : List Byte → G → List Byte)
    (sk : ZMod q) (tok : Token) : Bool :=
  if sk ≠ 0 ∧ tok.tokenType = tokenTypeVOPRF then
    match tok.input with
    | none => false
    | some ti => decide (RFC9497.evaluate H1 H2 sk ti = some tok.authenticator)
  else
    false

/-- Privacy Pass VOPRF token redemption against an expected challenge digest and token key ID
(RFC 9577 Sections 2.2.1 and 2.2.3; RFC 9578 Section 5.4): checks that `tok` matches the expected
`challengeDigest` and `tokenKeyId` and passes `verifyToken` (including `sk ≠ 0`). -/
@[expose] def redeemToken (H1 : List Byte → G) (H2 : List Byte → G → List Byte)
    (sk : ZMod q) (expectedChallengeDigest expectedTokenKeyId : List Byte)
    (tok : Token) : Bool :=
  decide (tok.challengeDigest = expectedChallengeDigest ∧
    tok.tokenKeyId = expectedTokenKeyId) &&
  verifyToken H1 H2 sk tok

/-! ### Rejection and abort boundary characterizations -/

/-- `createTokenRequest` aborts with `none` whenever `H1 ti = 0`. -/
theorem createTokenRequest_eq_none_of_H1_zero (H1 : List Byte → G)
    {nonce challengeDigest tokenKeyId ti : List Byte}
    (hti : tokenInput ⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId⟩ = some ti)
    (hzero : H1 ti = 0) (r : (ZMod q)ˣ) :
    createTokenRequest H1 nonce challengeDigest tokenKeyId r = none := by
  simp only [createTokenRequest, blindTokenInput, hti, Option.bind_eq_bind, Option.bind_some,
    RFC9497.blind, ite_eq_left hzero, Option.bind_none]

/-- `issueToken` rejects the degenerate zero secret key `sk = 0`. -/
@[simp]
theorem issueToken_zero_sk (g : G) (hashes : DLEQHashes q G) (expectedTruncatedKeyId : Byte)
    (req : BlindTokenRequest G) (proofNonce : ZMod q) :
    issueToken g hashes 0 expectedTruncatedKeyId req proofNonce = none := by
  simp only [issueToken, ne_eq, not_true_eq_false, false_and, ↓reduceIte]

/-- `issueToken` rejects the identity element `req.blindedElement = 0`. -/
@[simp, scoped grind =]
theorem issueToken_zero_blinded (g : G) (hashes : DLEQHashes q G) (sk : ZMod q)
    (expectedTruncatedKeyId : Byte) (tokenType : ℕ) (tid : Byte) (proofNonce : ZMod q) :
    issueToken g hashes sk expectedTruncatedKeyId ⟨tokenType, tid, 0⟩ proofNonce = none := by
  unfold issueToken
  split_ifs
  · exact (RFC9497.voprfBlindEvaluate_eq_none_iff g hashes sk 0 proofNonce).mpr rfl
  · rfl

/-- `issueToken` rejects a request whose `truncatedTokenKeyId` does not match
`expectedTruncatedKeyId` (RFC 9578 Section 5.2). -/
theorem issueToken_of_truncatedKeyId_ne (g : G) (hashes : DLEQHashes q G) (sk : ZMod q)
    {expectedTruncatedKeyId : Byte} {req : BlindTokenRequest G}
    (hne : req.truncatedTokenKeyId ≠ expectedTruncatedKeyId) (proofNonce : ZMod q) :
    issueToken g hashes sk expectedTruncatedKeyId req proofNonce = none := by
  simp only [issueToken, hne, and_false, ↓reduceIte]

/-- `finalizeToken` rejects the identity public key `pk = 0`. -/
@[simp, scoped grind =]
theorem finalizeToken_zero_pk (g : G) (hashes : DLEQHashes q G)
    (H2 : List Byte → G → List Byte) (nonce challengeDigest tokenKeyId : List Byte)
    (r : (ZMod q)ˣ) (req : BlindTokenRequest G) (resp : VerifiableEvaluation q G) :
    finalizeToken g hashes H2 0 nonce challengeDigest tokenKeyId r req resp = none := by
  unfold finalizeToken
  split_ifs
  · cases hti : tokenInput ⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId⟩ with
    | none => simp
    | some ti => simp [RFC9497.voprfFinalize_zero_pk]
  · rfl

/-- `finalizeToken` rejects the identity blinded element `req.blindedElement = 0`. -/
@[simp, scoped grind =]
theorem finalizeToken_zero_blinded (g : G) (hashes : DLEQHashes q G)
    (H2 : List Byte → G → List Byte) (pk : G) (nonce challengeDigest tokenKeyId : List Byte)
    (r : (ZMod q)ˣ) (tokenType : ℕ) (tid : Byte) (resp : VerifiableEvaluation q G) :
    finalizeToken g hashes H2 pk nonce challengeDigest tokenKeyId r ⟨tokenType, tid, 0⟩ resp =
      none := by
  unfold finalizeToken
  split_ifs
  · cases hti : tokenInput ⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId⟩ with
    | none => simp
    | some ti => simp [RFC9497.voprfFinalize_zero_blinded]
  · rfl

/-- `finalizeToken` rejects a server response whose evaluated element is the identity `0`. -/
theorem finalizeToken_of_evaluated_zero (g : G) (hashes : DLEQHashes q G)
    (H2 : List Byte → G → List Byte) (pk : G) (nonce challengeDigest tokenKeyId : List Byte)
    (r : (ZMod q)ˣ) (req : BlindTokenRequest G) {resp : VerifiableEvaluation q G}
    (heval : resp.evaluatedElement = 0) :
    finalizeToken g hashes H2 pk nonce challengeDigest tokenKeyId r req resp = none := by
  unfold finalizeToken
  split_ifs
  · cases hti : tokenInput ⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId⟩ with
    | none => simp
    | some ti =>
      simp only [Option.bind_eq_bind, Option.bind_some,
        RFC9497.voprfFinalize_of_evaluated_zero g hashes H2 pk ti r req.blindedElement heval,
        Option.bind_none]
  · rfl

/-- `finalizeToken` rejects a request whose `truncatedTokenKeyId` disagrees with
`truncatedKeyId tokenKeyId`. -/
theorem finalizeToken_of_truncatedKeyId_ne (g : G) (hashes : DLEQHashes q G)
    (H2 : List Byte → G → List Byte) (pk : G) (nonce challengeDigest tokenKeyId : List Byte)
    (r : (ZMod q)ˣ) {req : BlindTokenRequest G}
    (hne : req.truncatedTokenKeyId ≠ truncatedKeyId tokenKeyId)
    (resp : VerifiableEvaluation q G) :
    finalizeToken g hashes H2 pk nonce challengeDigest tokenKeyId r req resp = none := by
  simp only [finalizeToken, hne, and_false, ↓reduceIte]

/-- Exact acceptance characterization of `verifyToken`. -/
@[simp, scoped grind =]
theorem verifyToken_eq_true_iff (H1 : List Byte → G) (H2 : List Byte → G → List Byte)
    (sk : ZMod q) (tok : Token) :
    verifyToken H1 H2 sk tok = true ↔
      sk ≠ 0 ∧ tok.tokenType = tokenTypeVOPRF ∧
      ∃ ti, tok.input = some ti ∧ RFC9497.evaluate H1 H2 sk ti = some tok.authenticator := by
  unfold verifyToken
  by_cases h : sk ≠ 0 ∧ tok.tokenType = tokenTypeVOPRF
  · rw [ite_eq_left h]
    cases hti : tok.input with
    | none => simp
    | some ti => simp [h.1, h.2]
  · simp only [h, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact fun ⟨hsk, htt, _⟩ => h ⟨hsk, htt⟩

/-- `verifyToken` rejects the degenerate zero secret key `sk = 0`. -/
@[simp]
theorem verifyToken_zero_sk (H1 : List Byte → G) (H2 : List Byte → G → List Byte) (tok : Token) :
    verifyToken H1 H2 (0 : ZMod q) tok = false := by
  simp only [verifyToken, ne_eq, not_true_eq_false, false_and, ↓reduceIte]

/-- `redeemToken` rejects the degenerate zero secret key `sk = 0`. -/
@[simp]
theorem redeemToken_zero_sk (H1 : List Byte → G) (H2 : List Byte → G → List Byte)
    (expectedChallengeDigest expectedTokenKeyId : List Byte) (tok : Token) :
    redeemToken H1 H2 (0 : ZMod q) expectedChallengeDigest expectedTokenKeyId tok = false := by
  simp only [redeemToken, verifyToken_zero_sk, Bool.and_false]

/-! ### Exact honest token completeness -/

/-- **Exact honest completeness of RFC 9578 VOPRF Privacy Pass** (RFC 9578 Sections 5.1–5.4):
for prime `q`, nonzero generator `g ≠ 0`, nonzero issuer secret key `sk ≠ 0`, valid `tokenInput`
`ti` with `H1 ti ≠ 0`, any unit blinding scalar `r : (ZMod q)ˣ`, and any DLEQ proof nonce
`proofNonce`, honestly blinding, issuing, and finalizing yields a `Token` that passes both
`verifyToken` and `redeemToken`. -/
theorem verifyToken_finalize [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (hashes : DLEQHashes q G) (H1 : List Byte → G) (H2 : List Byte → G → List Byte)
    {sk : ZMod q} (hsk : sk ≠ 0)
    {nonce challengeDigest tokenKeyId ti : List Byte}
    (hti : tokenInput ⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId⟩ = some ti)
    (hH1 : H1 ti ≠ 0) (r : (ZMod q)ˣ) (proofNonce : ZMod q) :
    ∃ tok,
      (do
        let req ← createTokenRequest H1 nonce challengeDigest tokenKeyId r
        let resp ← issueToken g hashes sk (truncatedKeyId tokenKeyId) req proofNonce
        finalizeToken g hashes H2 (sk • g) nonce challengeDigest tokenKeyId r req resp) =
        some tok ∧
      verifyToken H1 H2 sk tok = true ∧
      redeemToken H1 H2 sk challengeDigest tokenKeyId tok = true := by
  have hpipe := RFC9497.voprfFinalize_voprfBlindEvaluate_eq_evaluate hg hashes H1 H2 hsk ti r
    proofNonce
  have hb : RFC9497.blind H1 ti r = some (r • H1 ti) := by
    simp only [RFC9497.blind, hH1, ↓reduceIte]
  have hbne : r • H1 ti ≠ 0 := RFC9497.blind_ne_zero_of_eq_some hb
  have heval : RFC9497.evaluate H1 H2 sk ti = some (H2 ti (sk • H1 ti)) := by
    simp only [RFC9497.evaluate, hH1, ↓reduceIte]
  simp only [Option.bind_eq_bind, hb, Option.bind_some, heval] at hpipe
  cases hresp : RFC9497.voprfBlindEvaluate g hashes sk (r • H1 ti) proofNonce with
  | none =>
    exact absurd ((RFC9497.voprfBlindEvaluate_eq_none_iff g hashes sk (r • H1 ti) proofNonce).mp
      hresp) hbne
  | some resp =>
    simp only [hresp, Option.bind_some] at hpipe
    refine ⟨⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId, H2 ti (sk • H1 ti)⟩, ?_, ?_, ?_⟩
    · simp only [createTokenRequest, blindTokenInput, issueToken, finalizeToken, hti, hb, hresp,
        hpipe, hsk, Option.bind_eq_bind, Option.bind_some, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte]
    · simp only [verifyToken_eq_true_iff, Token.input_eq, hsk, ne_eq, not_false_eq_true, true_and]
      exact ⟨ti, hti, heval⟩
    · simp only [redeemToken, Bool.and_eq_true, decide_eq_true_eq, verifyToken_eq_true_iff,
        Token.input_eq, hsk, ne_eq, not_false_eq_true, true_and]
      exact ⟨ti, hti, heval⟩

end Protocol

/-! ### Concrete wire vectors and protocol boundary checks -/

private example :
    let nonce := List.replicate 32 (0x11 : Byte)
    let cd := List.replicate 32 (0x22 : Byte)
    let kid := List.replicate 32 (0x33 : Byte)
    let ch0 : TokenChallenge := ⟨tokenTypeVOPRF, [0x65, 0x78], [], [0x6f, 0x72]⟩
    let ch32 : TokenChallenge :=
      ⟨tokenTypeVOPRF, [0x65, 0x78], List.replicate 32 (0xaa : Byte), [0x6f, 0x72]⟩
    let req : TokenRequest := ⟨tokenTypeVOPRF, 0x33, [0x04, 0x05, 0x06]⟩
    let resp : TokenResponse := ⟨[0x07, 0x08, 0x09], [0x0a, 0x0b, 0x0c, 0x0d]⟩
    let tok : Token := ⟨tokenTypeVOPRF, nonce, cd, kid, [0xee, 0xff]⟩
    ((serializeTokenChallenge ch0).bind parseTokenChallenge = some ch0) ∧
    ((serializeTokenChallenge ch32).bind parseTokenChallenge = some ch32) ∧
    ((serializeTokenChallenge ch0).bind (fun bs => parseTokenChallenge (bs ++ [0x00])) = none) ∧
    (serializeTokenChallenge ⟨tokenTypeVOPRF, [], [], [0x6f, 0x72]⟩ = none) ∧
    (serializeTokenChallenge ⟨tokenTypeVOPRF, [0x65, 0x78], [0xaa], [0x6f, 0x72]⟩ = none) ∧
    ((serializeTokenRequest 3 req).bind (parseTokenRequest 3) = some req) ∧
    (serializeTokenRequest 4 req = none) ∧
    ((serializeTokenResponse 3 4 resp).bind (parseTokenResponse 3 4) = some resp) ∧
    ((serializeToken 2 tok).bind (parseToken 2) = some tok) ∧
    ((tokenInput ⟨tokenTypeVOPRF, nonce, cd, kid⟩).bind parseTokenInput =
      some ⟨tokenTypeVOPRF, nonce, cd, kid⟩) ∧
    (tokenInput ⟨65536, nonce, cd, kid⟩ = none) ∧
    (tokenInput ⟨tokenTypeVOPRF, List.replicate 31 (0x11 : Byte), cd, kid⟩ = none) := by
  decide

private example :
    let g7 : ZMod 7 := 1
    let sk7 : ZMod 7 := 3
    let pk7 : ZMod 7 := sk7 • g7
    let blind7 : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
    let hashes7 : DLEQHashes 7 (ZMod 7) :=
      { batchWeight := fun pk i c d => pk + (i + 1 : ZMod 7) * c + 2 * d
        challenge := fun pk m z t2 t3 => pk * pk + m + 2 * z + 3 * t2 * t2 + t3 + 1 }
    let H1 : List Byte → ZMod 7 := fun bs => ((bs.getD 2 0x00).val : ZMod 7)
    let H2 : List Byte → ZMod 7 → List Byte := fun _ u =>
      [⟨u.val, Nat.lt_trans u.val_lt (by decide)⟩]
    let nonce := List.replicate 32 (0x02 : Byte)
    let cd := List.replicate 32 (0x10 : Byte)
    let kid := List.replicate 32 (0x21 : Byte)
    let badNonce := List.replicate 32 (0x00 : Byte)
    let issuedTok := do
      let req ← createTokenRequest H1 nonce cd kid blind7
      let resp ← issueToken g7 hashes7 sk7 (truncatedKeyId kid) req (4 : ZMod 7)
      finalizeToken g7 hashes7 H2 pk7 nonce cd kid blind7 req resp
    let tamperedFinalize := do
      let req ← createTokenRequest H1 nonce cd kid blind7
      let resp ← issueToken g7 hashes7 sk7 (truncatedKeyId kid) req (4 : ZMod 7)
      finalizeToken g7 hashes7 H2 pk7 nonce cd kid blind7
        { req with truncatedTokenKeyId := 0x99 } resp
    let expectedTok : Token := ⟨tokenTypeVOPRF, nonce, cd, kid, [0x06]⟩
    let forgedZeroTok : Token := ⟨tokenTypeVOPRF, nonce, cd, kid, [0x00]⟩
    issuedTok = some expectedTok ∧
    verifyToken H1 H2 sk7 expectedTok = true ∧
    redeemToken H1 H2 sk7 cd kid expectedTok = true ∧
    verifyToken H1 H2 sk7 { expectedTok with tokenType := 0x0002 } = false ∧
    verifyToken H1 H2 sk7 { expectedTok with authenticator := [0x05] } = false ∧
    redeemToken H1 H2 sk7 (List.replicate 32 (0x99 : Byte)) kid expectedTok = false ∧
    createTokenRequest H1 badNonce cd kid blind7 = none ∧
    issueToken g7 hashes7 sk7 0x21 ⟨tokenTypeVOPRF, 0x21, (0 : ZMod 7)⟩ (4 : ZMod 7) = none ∧
    issueToken g7 hashes7 sk7 0x21 ⟨tokenTypeVOPRF, 0xff, (3 : ZMod 7)⟩ (4 : ZMod 7) = none ∧
    issueToken g7 hashes7 (0 : ZMod 7) 0x21 ⟨tokenTypeVOPRF, 0x21, (3 : ZMod 7)⟩ (4 : ZMod 7) =
      none ∧
    tamperedFinalize = none ∧
    verifyToken H1 H2 (0 : ZMod 7) forgedZeroTok = false ∧
    redeemToken H1 H2 (0 : ZMod 7) cd kid forgedZeroTok = false := by
  decide

end Cslib.Crypto.Protocols.PrivacyPass
