/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Protocols.Threshold.Signature
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.SampleEach
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Support

/-!
# Core Unified Blind, Multi-, and Threshold Signature Interfaces and Games

Core domain records, RFC 9591 `H1`–`H5` domain-separated concatenation framing, and canonical
interfaces and two-phase rushing security games for blind, multi-, and threshold signature protocols
(downstream computational ROM/AGM reductions tracked in `#18079`). Concrete library wirings
(`BlindSchnorr`, `MuSig`, `FROST`), checked negative attack witnesses, interactive oracle boundary
witnesses, and finite-field non-vacuity checks live in
`CslibFrontier.Crypto.Protocols.Signatures.Unified`.

## Main definitions

* **Shared records & session table:** `KeyPair`, `MsgSigPair`, `NoncePairOut`, `OpenSession`,
  `takeOpenSession`, `PartyNonceState`. Finite-tuple and finite-party sampling reuse
  `Cslib.OracleComp.replicateFin` and `Cslib.ProbComp.sampleEach`; static secret-share views reuse
  `Cslib.Crypto.Protocols.Threshold.Signature.corruptKeys`.
* **RFC 9591 `H1`-`H5` framing:** `RFC9591HashDomain`, `RFC9591HashDomain.tagBytes`,
  `rfc9591Concat` (`contextString || tag || m`, used for all five domains in IRTF RFC 9591
  Section 6.2 `FROST(ristretto255, SHA-512)`, for `H1`/`H3`/`H4`/`H5` in Sections 6.1 and 6.3, and
  for `H4`/`H5` in Sections 6.4-6.5), `rfc9591H1Input`-`rfc9591H5Input`, and generalized
  `RFC9591HashSuite` (`ofPrefixHash`, `H1`-`H5`, `frostBindingPrefix`, `frostBindingFactor`,
  `frostChallenge`), consumed by `frostThresholdSignatureOfSuite` in
  `CslibFrontier.Crypto.Protocols.Signatures.Unified`.
* **Blind signatures (`BlindSignature`):** interactive blind signature interface hooking into
  `Cslib.Crypto.Signature.Scheme` (`BlindSignature.toSignatureScheme`), with concurrent two-phase
  one-more unforgeability (`BlindSignature.omufOracle`, `BlindSignature.omufExperiment`,
  `BlindSignature.OMUF`) and parallel two-message blindness (`BlindSignature.blindnessExperiment`,
  `BlindSignature.Blindness`).
* **Multi-signatures (`MultiSignature`):** MuSig2-style interface with explicit `keyAgg`,
  support-level partial- and aggregate-signature correctness (`MultiSignature.Correct`), and a
  two-phase rushing honest-cosigner signing oracle (`MultiSignature.rogueKeyOracle`,
  `MultiSignature.rogueKeyEufCmaExperiment`, `MultiSignature.RogueKeyEUFCMA`) checking
  cosigner-multiset freshness (`MultiSignature.cosignerMultiset`,
  `MultiSignature.CosignerMsgPair`; Nick-Ruffing-Seurin, CRYPTO 2021, Section 2.2, locator not
  verified).
* **Threshold signatures (`ThresholdSignature`, `ThresholdAggregateResult`):** two-round
  commit-then-sign `t`-of-`n` interface (contrasting with existing one-round
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme`, while reusing its `corruptKeys`), with
  minimum-quorum enforcement (`ThresholdAggregateResult.insufficientQuorum`), a per-party
  untrusted-coordinator two-phase rushing signing oracle (`ThresholdSignature.tsSignOracle`,
  `ThresholdSignature.tsStaticUfCmaExperimentWithCap`,
  `ThresholdSignature.tsStaticUfCmaExperiment`, `ThresholdSignature.StaticTSUFCMA`), and
  identifiable abort with per-signer non-framing (`ThresholdSignature.IdentifiableAbort`).

## Main results

* **RFC 9591 fixed-context domain separation:** `RFC9591HashDomain.tagBytes_append_injective`,
  `rfc9591Concat_injective`, `rfc9591Concat_ne_of_domain_ne`, and bit-level
  `bytesToBitsBE_rfc9591Concat_injective` (reusing `Cslib.Crypto.bytesToBitsBE_injective`).
* **Generic correctness & game boundaries:** `BlindSignature.prob_correctnessExperiment_of_correct`,
  `BlindSignature.toSignatureScheme_correct`, `BlindSignature.omufExperiment_empty_advantage_zero`,
  `BlindSignature.omufExperiment_trivial_verify_advantage_one`,
  `MultiSignature.prob_honestExperiment_of_correct`,
  `ThresholdSignature.prob_honestExperiment_of_correct`,
  `ThresholdSignature.IdentifiableAbort.not_mem_blame_of_honest`, and
  `ThresholdSignature.tsStaticUfCmaExperimentWithCap_advantage_zero_of_cap_le`.

## Scope and model boundaries

* **RFC 9591 framing (`#18079`):** `RFC9591HashSuite` fixes a ciphersuite `context`, routes
  `H4` and `H5` through fixed-context concatenation `rawHash (context ++ dom.tagBytes ++ payload)`,
  routes `H1` and `H3` through a DST-parameterized `hashToScalar`, and exposes a separate
  `challengeHash` for `H2`. `RFC9591HashSuite.ofPrefixHash` instantiates the uniform
  prefix-concatenated layout of IRTF RFC 9591 Section 6.2 (`FROST(ristretto255, SHA-512)`), while
  the generalized fields accommodate Section 6.1 (Ed25519 unprefixed `H2` for RFC 8032
  compatibility), Section 6.3 (Ed448 `"SigEd448" || 0x00 || 0x00` `H2`), and Sections 6.4-6.5
  (P-256 and secp256k1 RFC 9380 `hash_to_field` via `expand_message_xmd` with `L = 48` for
  `H1`-`H3`). Separation holds for any fixed `context` under `rfc9591Concat`
  (`rfc9591Concat_injective`); cross-context separation is not claimed unless callers choose
  prefix-free context strings, and injectivity of `frostBindingPrefix` requires fixed-length
  `pkBytes` and fixed-length `H4`/`H5` digests. `H3` and bit-level
  `bytesToBitsBE_rfc9591Concat_injective` are included as the framing surface for downstream
  RFC 9591 ROM reductions tracked in `#18079`.
* **`MultiSignature.rogueKeyEufCmaExperiment` / `RogueKeyEUFCMA` deviations:** relative to
  Nick-Ruffing-Seurin (CRYPTO 2021, Section 2.2, locator not verified), the signer count `n` is
  fixed per scheme rather than adversary-chosen per session/forgery, and the signing/forgery APIs
  pass an ordered vector `Fin n → PK` rather than an unordered multiset `L`. Freshness checks the
  cosigner-multiset/message pair `(cosignerMultiset pks, msg)` matching Nick-Ruffing-Seurin,
  Section 2.2 (checking `(keyAgg pks, msg)` instead would impose a stricter freshness guard on the
  adversary whenever `keyAgg` collides across distinct cosigner multisets and therefore yield a
  strictly weaker security notion). Adversaries may abstain with `none` (always scoring `false`),
  keeping dependent adversary families inhabited even when `n κ₀ = 0`, `M κ₀`, or `Sig κ₀` is
  empty at a degenerate index `κ₀`; `RogueKeyEUFCMA` also requires `∃ A, Admissible A`.
* **`ThresholdSignature.tsStaticUfCmaExperiment` / `StaticTSUFCMA` boundaries:** static corruptions
  only, with `(Party, threshold)` fixed per scheme and an untrusted-coordinator per-party signing
  oracle (`openPartySession` / `completePartySession`, checking only the queried honest party's own
  commitment slot so peer commitments, cross-session nonces, and per-signer views are
  adversary-controlled; IRTF RFC 9591, Sections 5.1-5.2 and 7.2). `StaticTSUFCMA` uses
  unqueried-message freshness (`forgery.msg ∉ finalSt.queriedMsgs`) rather than the
  threshold-quota freshness of
  `Cslib.Crypto.Protocols.Threshold.Signature.ThresholdStaticEUFCMA`, allows abstention with `none`
  so degenerate indices cannot collapse adversary families, requires `∃ τ A, Admissible A`, and
  contributes advantage `0` when `(TS κ).threshold = 0` because `choice.corrupt.card < 0` is
  impossible (callers should enforce `0 < (TS κ).threshold ≤ Fintype.card (Party κ)` for finite
  `Party κ`).
* **Asymptotic predicates:** computational ROM / AGM forking reductions are out of scope (`#18079`);
  asymptotic predicates `OMUF`, `Blindness`, `RogueKeyEUFCMA`, and `StaticTSUFCMA` are
  parameterized by a caller-supplied adversary class `Admissible`. `RogueKeyEUFCMA` and
  `StaticTSUFCMA` additionally require an inhabited admissibility class (`∃ A, Admissible A` /
  `∃ τ A, Admissible A`) to rule out vacuous predicates, whereas `BlindSignature.OMUF` and
  `BlindSignature.Blindness` intentionally omit that conjunct so polymorphic-in-`Admissible`
  theorems such as `blindSchnorrBlindSignature_blindness` hold for every `Admissible`.

## References

* [D. Connolly, C. Komlo, I. Goldberg, C. A. Wood, *The Flexible Round-Optimized Schnorr Threshold
  (FROST) Protocol for Two-Round Schnorr Signatures*][ConnollyKomloGoldbergWood2024], IRTF
  RFC 9591, June 2024, Section 4.1 (`nonce_generate` via `H3`), Section 4.4
  (`compute_binding_factors`), Section 4.6 (`compute_challenge`), Section 5 (Sections 5.1-5.4:
  Two-Round FROST Signing Protocol and Identifiable Abort), Section 6.2
  (`FROST(ristretto255, SHA-512)` uniform `contextString || tag || m` prefix across `H1`-`H5`;
  Section 6.1 Ed25519 uses unprefixed `H2`, Section 6.3 Ed448 uses 114-byte `SHAKE256` with
  `"SigEd448" || 0x00 || 0x00`-prefixed `H2`, and Sections 6.4-6.5 use RFC 9380 `hash_to_field` for
  `H1`-`H3`), and Section 7.2 (untrusted coordinator).
* C. Komlo, I. Goldberg, *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*, SAC 2020
  (locator not verified).
* J. Nick, T. Ruffing, Y. Seurin, *MuSig2: Simple Two-Round Schnorr Multi-Signatures*, CRYPTO 2021,
  Section 2.2 (locator not verified).
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Chapters 13 and 22.
-/

public section

namespace Cslib.Crypto.Protocols.Signatures

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.Threshold.Signature (corruptKeys)

/-! ### 1. Shared Domain Records and Session Table -/

/-- A public verification key paired with its secret signing key. -/
@[ext] structure KeyPair (PK SK : Type) where
  /-- Public verification key. -/ pk : PK
  /-- Secret signing key. -/ sk : SK

/-- A candidate `(msg, sig)` pair for forgery and one-more unforgeability games. -/
@[ext] structure MsgSigPair (M Sig : Type) where
  /-- Message. -/ msg : M
  /-- Signature on `msg`. -/ sig : Sig

/-- Handwritten `DecidableEq` for `MsgSigPair` so `decide` unfolds cleanly across module
boundaries. -/
instance instDecidableEqMsgSigPair {M Sig : Type} [DecidableEq M] [DecidableEq Sig] :
    DecidableEq (MsgSigPair M Sig)
  | ⟨m₁, s₁⟩, ⟨m₂, s₂⟩ =>
    if hm : m₁ = m₂ then
      if hs : s₁ = s₂ then isTrue (by rw [hm, hs])
      else isFalse (fun h => hs (congrArg MsgSigPair.sig h))
    else isFalse (fun h => hm (congrArg MsgSigPair.msg h))

/-- A secret round-1 nonce state paired with its public commitment or nonce value. -/
@[ext] structure NoncePairOut (NonceSec NoncePub : Type) where
  /-- Secret nonce state kept private by the signer. -/ sec : NonceSec
  /-- Public nonce commitment broadcast in round 1. -/ pub : NoncePub

/-- An open two-round signing session tracked by a stateful interactive oracle. -/
structure OpenSession (St : Type) where
  /-- Fresh session identifier allocated in round 1. -/ sid : ℕ
  /-- Honest round-1 secret state consumed at most once in round 2. -/ state : St

/-- Look up and remove open session `sid` from `sessions` (single-use state consumption). -/
@[expose] def takeOpenSession {St : Type} (sid : ℕ) :
    List (OpenSession St) → Option (St × List (OpenSession St))
  | [] => none
  | sess :: rest =>
      if sess.sid = sid then some (sess.state, rest)
      else (fun p => let (s, rem) := p; (s, sess :: rem)) <$> takeOpenSession sid rest

/-- Looking up any session identifier in an empty session table fails. -/
@[simp, scoped grind =]
theorem takeOpenSession_nil {St : Type} (sid : ℕ) :
    takeOpenSession (St := St) sid [] = none := rfl

/-- Looking up the head session identifier removes it and returns its stored round-1 state. -/
@[simp, scoped grind =]
theorem takeOpenSession_cons_self {St : Type} (sid : ℕ) (s : St) (rest : List (OpenSession St)) :
    takeOpenSession sid (⟨sid, s⟩ :: rest) = some (s, rest) := by
  simp only [takeOpenSession, ↓reduceIte]

/-- Looking up a session identifier distinct from the head skips the head entry. -/
@[scoped grind =]
theorem takeOpenSession_cons_ne {St : Type} {sid sid' : ℕ} (hne : sid' ≠ sid) (s : St)
    (rest : List (OpenSession St)) :
    takeOpenSession sid (⟨sid', s⟩ :: rest) =
      (takeOpenSession sid rest).map fun p => (p.1, ⟨sid', s⟩ :: p.2) := by
  simp only [takeOpenSession, hne, ↓reduceIte, Option.map_eq_map]

/-! ### 2. RFC 9591 `H1`–`H5` Domain-Separated Hash and Binding-Factor Framing -/

/-- The five IRTF RFC 9591 hash domains for FROST ciphersuites (IRTF RFC 9591, Sections 4.1, 4.4,
4.6, and Section 6.2 `FROST(ristretto255, SHA-512)`). -/
inductive RFC9591HashDomain : Type where
  /-- `H1`: binding factor domain (`"rho"`). -/ | H1
  /-- `H2`: signature challenge domain (`"chal"`). -/ | H2
  /-- `H3`: nonce generation domain (`"nonce"`). -/ | H3
  /-- `H4`: message digest domain (`"msg"`). -/ | H4
  /-- `H5`: commitment-list digest domain (`"com"`). -/ | H5
  deriving DecidableEq

/-- ASCII byte tag for each RFC 9591 hash domain (`"rho"`, `"chal"`, `"nonce"`, `"msg"`,
`"com"`). -/
@[expose, simp, scoped grind =]
def RFC9591HashDomain.tagBytes : RFC9591HashDomain → List Byte
  | .H1 => [⟨114, by decide⟩, ⟨104, by decide⟩, ⟨111, by decide⟩]
  | .H2 => [⟨99, by decide⟩, ⟨104, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩]
  | .H3 => [⟨110, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩]
  | .H4 => [⟨109, by decide⟩, ⟨115, by decide⟩, ⟨103, by decide⟩]
  | .H5 => [⟨99, by decide⟩, ⟨111, by decide⟩, ⟨109, by decide⟩]

/-- Prefix-freeness of the five RFC 9591 domain tags. -/
theorem RFC9591HashDomain.tagBytes_append_injective {d₁ d₂ : RFC9591HashDomain}
    {p₁ p₂ : List Byte} (h : d₁.tagBytes ++ p₁ = d₂.tagBytes ++ p₂) : d₁ = d₂ ∧ p₁ = p₂ := by
  cases d₁ <;> cases d₂ <;> simp only [tagBytes, List.cons_append, List.nil_append,
    List.cons.injEq, Fin.mk.injEq] at h
  all_goals first
    | exact ⟨rfl, by tauto⟩
    | (exfalso
       omega)

/-- Fixed-context IRTF RFC 9591 domain-separated concatenation `(context ++ dom.tagBytes) ++
payload` (`contextString || tag || m`), used across `H1`-`H5` in Section 6.2 (`FROST(ristretto255,
SHA-512)`), for `H1`/`H3`/`H4`/`H5` in Sections 6.1 and 6.3, and for `H4`/`H5` in Sections 6.4-6.5
(Sections 6.1 and 6.3 alter `H2` framing for RFC 8032 compatibility; Sections 6.4-6.5 use RFC 9380
`hash_to_field` with `expand_message_xmd` and `L = 48` for `H1`-`H3`). -/
@[expose] def rfc9591Concat (context : List Byte) (dom : RFC9591HashDomain) (payload : List Byte) :
    List Byte :=
  (context ++ dom.tagBytes) ++ payload

/-- For any fixed ciphersuite `context`, `rfc9591Concat` is injective in `(dom, payload)`. -/
theorem rfc9591Concat_injective {context : List Byte} {d₁ d₂ : RFC9591HashDomain}
    {p₁ p₂ : List Byte}
    (h : rfc9591Concat context d₁ p₁ = rfc9591Concat context d₂ p₂) : d₁ = d₂ ∧ p₁ = p₂ := by
  simp only [rfc9591Concat, List.append_assoc] at h
  exact RFC9591HashDomain.tagBytes_append_injective (List.append_cancel_left h)

/-- For any fixed ciphersuite `context`, distinct RFC 9591 `H1`–`H5` domains never collide under
`rfc9591Concat`. -/
theorem rfc9591Concat_ne_of_domain_ne {context : List Byte} {d₁ d₂ : RFC9591HashDomain}
    (hne : d₁ ≠ d₂) (p₁ p₂ : List Byte) :
    rfc9591Concat context d₁ p₁ ≠ rfc9591Concat context d₂ p₂ :=
  fun h => hne (rfc9591Concat_injective h).1

/-- RFC 9591 `H1` (`"rho"`) binding-factor hash input via `rfc9591Concat`. -/
abbrev rfc9591H1Input (context payload : List Byte) : List Byte :=
  rfc9591Concat context .H1 payload
/-- RFC 9591 `H2` (`"chal"`) signature-challenge hash input via `rfc9591Concat`. -/
abbrev rfc9591H2Input (context payload : List Byte) : List Byte :=
  rfc9591Concat context .H2 payload
/-- RFC 9591 `H3` (`"nonce"`) nonce-generation hash input via `rfc9591Concat`. -/
abbrev rfc9591H3Input (context payload : List Byte) : List Byte :=
  rfc9591Concat context .H3 payload
/-- RFC 9591 `H4` (`"msg"`) message-digest hash input via `rfc9591Concat`. -/
abbrev rfc9591H4Input (context payload : List Byte) : List Byte :=
  rfc9591Concat context .H4 payload
/-- RFC 9591 `H5` (`"com"`) commitment-list digest hash input via `rfc9591Concat`. -/
abbrev rfc9591H5Input (context payload : List Byte) : List Byte :=
  rfc9591Concat context .H5 payload

/-- Fixed-context bit-level RFC 9591 domain-separation injectivity into word-level random-oracle
inputs, reusing `Cslib.Crypto.bytesToBitsBE_injective`. -/
theorem bytesToBitsBE_rfc9591Concat_injective {context : List Byte} {d₁ d₂ : RFC9591HashDomain}
    {p₁ p₂ : List Byte}
    (h : bytesToBitsBE (rfc9591Concat context d₁ p₁) =
      bytesToBitsBE (rfc9591Concat context d₂ p₂)) :
    d₁ = d₂ ∧ p₁ = p₂ :=
  rfc9591Concat_injective (Cslib.Crypto.bytesToBitsBE_injective h)

/-- An IRTF RFC 9591 Section 6 hash suite for FROST ciphersuites. `H4` and `H5` route through
fixed-context concatenation `rawHash (context ++ tag || m)`; `H1` and `H3` route through the
DST-parameterized `hashToScalar` (`toScalar ∘ rawHash` on `dst ++ payload` in Sections 6.1-6.3, or
RFC 9380 `hash_to_field` with `expand_message_xmd` and `L = 48` in Sections 6.4-6.5); and `H2` uses
`challengeHash` (`hashToScalar (context ++ "chal")` in Sections 6.2, 6.4, and 6.5; unprefixed
`toScalar ∘ rawHash` in Section 6.1 Ed25519; `"SigEd448" || 0x00 || 0x00`-prefixed in Section 6.3
Ed448). Use `RFC9591HashSuite.ofPrefixHash` for Section 6.2 uniform prefix-concatenated suites. -/
structure RFC9591HashSuite (q : ℕ) where
  /-- Fixed ciphersuite context string bytes (`contextString`). -/
  context : List Byte
  /-- Underlying byte-level hash function `H` used for `H4` and `H5`. -/
  rawHash : List Byte → List Byte
  /-- DST-parameterized hash-to-scalar `(dst, payload) ↦ ZMod q` used for `H1` (`"rho"`) and
  `H3` (`"nonce"`). -/
  hashToScalar : List Byte → List Byte → ZMod q
  /-- Signature-challenge hash `H2` in `ZMod q`. -/
  challengeHash : List Byte → ZMod q

namespace RFC9591HashSuite

/-- Construct an IRTF RFC 9591 Section 6.2 (`FROST(ristretto255, SHA-512)`-style) uniform
prefix-concatenated hash suite routing `H1`-`H5` through `rawHash (context ++ dom.tagBytes ++ m)`
with scalar reduction `toScalar` for `H1`-`H3`. -/
@[expose] def ofPrefixHash {q : ℕ} (context : List Byte) (rawHash : List Byte → List Byte)
    (toScalar : List Byte → ZMod q) : RFC9591HashSuite q where
  context := context
  rawHash := rawHash
  hashToScalar dst payload := toScalar (rawHash (dst ++ payload))
  challengeHash payload := toScalar (rawHash (rfc9591H2Input context payload))

/-- `H1` (binding factor hash) in `ZMod q` via `hashToScalar (context ++ "rho")`. -/
@[expose] def H1 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : ZMod q :=
  S.hashToScalar (S.context ++ RFC9591HashDomain.H1.tagBytes) payload
/-- `H2` (signature challenge hash) in `ZMod q` via `challengeHash`. -/
@[expose] def H2 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : ZMod q :=
  S.challengeHash payload
/-- `H3` (nonce generation hash) in `ZMod q` via `hashToScalar (context ++ "nonce")`. -/
@[expose] def H3 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : ZMod q :=
  S.hashToScalar (S.context ++ RFC9591HashDomain.H3.tagBytes) payload
/-- `H4` (message pre-hash) returning digest bytes via fixed-context `rfc9591Concat`. -/
@[expose] def H4 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : List Byte :=
  S.rawHash (rfc9591H4Input S.context payload)
/-- `H5` (commitment-list digest hash) returning digest bytes via fixed-context `rfc9591Concat`. -/
@[expose] def H5 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : List Byte :=
  S.rawHash (rfc9591H5Input S.context payload)

/-- IRTF RFC 9591 Section 4.4 (`compute_binding_factors`) binding-factor input prefix
`pkBytes ++ H4(msg) ++ H5(encodedCommits)`. Downstream injectivity requires fixed-length `pkBytes`
and fixed-length `H4`/`H5` digest outputs per RFC 9591 Section 4.4. -/
@[expose] def frostBindingPrefix {q : ℕ} (S : RFC9591HashSuite q)
    (pkBytes encodedCommits msgBytes : List Byte) : List Byte :=
  pkBytes ++ S.H4 msgBytes ++ S.H5 encodedCommits

/-- IRTF RFC 9591 Section 4.4 (`compute_binding_factors`) binding factor
`H1(rho_input_prefix ++ signerIdBytes)`. -/
@[expose] def frostBindingFactor {q : ℕ} (S : RFC9591HashSuite q)
    (pkBytes encodedCommits msgBytes signerIdBytes : List Byte) : ZMod q :=
  S.H1 (S.frostBindingPrefix pkBytes encodedCommits msgBytes ++ signerIdBytes)

/-- IRTF RFC 9591 Section 4.6 (`compute_challenge`) signature challenge
`H2(RBytes ++ pkBytes ++ msgBytes)`. -/
@[expose] def frostChallenge {q : ℕ} (S : RFC9591HashSuite q)
    (RBytes pkBytes msgBytes : List Byte) : ZMod q :=
  S.H2 (RBytes ++ pkBytes ++ msgBytes)

end RFC9591HashSuite

/-! ### 3. Unified Blind Signature Interface, OMUF, and Blindness -/

/-- Signer round-1 output in a blind signature protocol. -/
@[ext] structure BlindSignerCommit (St Cmt : Type) where
  /-- Signer internal state for round 2. -/ state : St
  /-- Commitment sent to the user. -/ commit : Cmt
/-- User blinding move output in a blind signature protocol. -/
@[ext] structure BlindUserState (USt Chal : Type) where
  /-- User blinding state for unblinding. -/ state : USt
  /-- Blinded challenge sent to the signer. -/ challenge : Chal

/-- Canonical interactive blind signature protocol interface. -/
structure BlindSignature (PK SK M Cmt Chal Resp St USt Sig : Type) where
  /-- Key generation sampling `(pk, sk)`. -/ keyGen : ProbComp (KeyPair PK SK)
  /-- Round 1 (signer): generate session state and commitment. -/
  signerCommit : SK → ProbComp (BlindSignerCommit St Cmt)
  /-- Round 2 (user): blind `m` against `pk` and `cmt`. -/
  userBlind : PK → M → Cmt → ProbComp (BlindUserState USt Chal)
  /-- Round 3 (signer): answer blinded challenge `chal` using `st`. -/
  signerRespond : SK → St → Chal → ProbComp Resp
  /-- User unblinding and transcript check returning `some sig` or `none` on abort. -/
  userUnblind : PK → M → Cmt → USt → Chal → Resp → Option Sig
  /-- Standard signature verification predicate. -/ verify : PK → M → Sig → Bool

namespace BlindSignature

variable {PK SK M Cmt Chal Resp St USt Sig : Type}

/-- Honest single-session blind signing execution between signer and user. -/
@[expose] def honestSign (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (pk : PK) (sk : SK) (m : M) : ProbComp (Option Sig) := do
  let cm ← B.signerCommit sk
  let bl ← B.userBlind pk m cm.commit
  let resp ← B.signerRespond sk cm.state bl.challenge
  return B.userUnblind pk m cm.commit bl.state bl.challenge resp

/-- Honest correctness experiment for a fixed message `m`. -/
@[expose] def correctnessExperiment (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) (m : M) :
    Experiment := do
  let kp ← B.keyGen
  let res ← B.honestSign kp.pk kp.sk m
  return match res with
    | some sig => B.verify kp.pk m sig
    | none => false

/-- Support-level correctness: every honest blind signing run produces `some sig` verified by
`B.verify`. -/
@[expose] def Correct (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) : Prop :=
  ∀ kp ∈ (ProbComp.eval B.keyGen).support, ∀ m : M,
    ∀ res ∈ (ProbComp.eval (B.honestSign kp.pk kp.sk m)).support,
      ∃ sig, res = some sig ∧ B.verify kp.pk m sig = true

/-- A correct blind signature scheme passes `correctnessExperiment m` with probability `1`. -/
theorem prob_correctnessExperiment_of_correct
    {B : BlindSignature PK SK M Cmt Chal Resp St USt Sig} (hB : B.Correct) (m : M) :
    Pr[B.correctnessExperiment m] = 1 := by
  have heval : ProbComp.eval (B.correctnessExperiment m) = PMF.pure true := by
    simp only [correctnessExperiment, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun res hres => ?_
    obtain ⟨sig, rfl, hver⟩ := hB kp hkp m res hres
    simp only [hver, ProbComp.eval_pure]
  rw [← Experiment.coe_succProbability, Experiment.succProbability,
    Game.succProbability_eq_one_iff.mpr heval, NNReal.coe_one]

/-- Hook into `Cslib.Crypto.Signature.Scheme` with `Option Sig` signatures. -/
@[expose] def toSignatureScheme (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (pkOfSk : SK → PK) : Cslib.Crypto.Signature.Scheme PK SK M (Option Sig) where
  keyGen := (fun kp => (kp.pk, kp.sk)) <$> B.keyGen
  sign sk m := B.honestSign (pkOfSk sk) sk m
  verify pk m res := match res with
    | some sig => B.verify pk m sig
    | none => false

/-- Correctness of `B` transfers directly to `Cslib.Crypto.Signature.Scheme.Correct` for
`B.toSignatureScheme pkOfSk` whenever `pkOfSk` recovers `kp.pk` on supported key pairs. -/
theorem toSignatureScheme_correct {B : BlindSignature PK SK M Cmt Chal Resp St USt Sig}
    {pkOfSk : SK → PK} (hB : B.Correct)
    (hpk : ∀ kp ∈ (ProbComp.eval B.keyGen).support, pkOfSk kp.sk = kp.pk) :
    (B.toSignatureScheme pkOfSk).Correct := by
  intro keys hkeys m res hres
  simp only [toSignatureScheme, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨kp, hkp, rfl⟩ := hkeys
  simp only [toSignatureScheme, hpk kp hkp] at hres ⊢
  obtain ⟨sig, rfl, hver⟩ := hB kp hkp m res hres
  exact hver

/-! #### One-More Unforgeability (OMUF) -/

/-- Query submitted to the interactive OMUF blind-signing oracle. -/
inductive BlindOracleReq (Chal : Type) : Type where
  /-- Open a new signing session. -/ | openSession
  /-- Complete an open session `sid` with blinded challenge `challenge`. -/
  | completeSession (sid : ℕ) (challenge : Chal)

/-- Response returned by the interactive OMUF blind-signing oracle. -/
inductive BlindOracleResp (Cmt Resp : Type) : Type where
  /-- Session `sid` opened with signer commitment `commit`. -/
  | opened (sid : ℕ) (commit : Cmt)
  /-- Open session completed with signer response `response`. -/
  | responded (response : Resp)
  /-- Rejected completion request. -/ | rejected

/-- Mutable state of the interactive OMUF signing oracle. -/
structure OMUFOracleState (St : Type) where
  /-- Next fresh session identifier. -/ nextSid : ℕ
  /-- Currently open (uncompleted) sessions. -/ openSessions : List (OpenSession St)
  /-- Exact count `ℓ` of completed signing-oracle interactions. -/ completed : ℕ
/-- Initial empty OMUF oracle state. -/
@[expose] def OMUFOracleState.empty (St : Type) : OMUFOracleState St := ⟨0, [], 0⟩

/-- Stateful interactive blind-signing oracle for the OMUF experiment. -/
@[expose] def omufOracle (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) (sk : SK)
    (req : BlindOracleReq Chal) :
    StateT (OMUFOracleState St) ProbComp (BlindOracleResp Cmt Resp) :=
  fun st =>
    match req with
    | .openSession => do
        let cm ← B.signerCommit sk
        let nextSt : OMUFOracleState St :=
          ⟨st.nextSid + 1, ⟨st.nextSid, cm.state⟩ :: st.openSessions, st.completed⟩
        return (.opened st.nextSid cm.commit, nextSt)
    | .completeSession sid chal =>
        match takeOpenSession sid st.openSessions with
        | none => pure (.rejected, st)
        | some (sessSt, remaining) => do
            let resp ← B.signerRespond sk sessSt chal
            let nextSt : OMUFOracleState St := ⟨st.nextSid, remaining, st.completed + 1⟩
            return (.responded resp, nextSt)

/-- OMUF adversary interacting adaptively with the blind-signing oracle. -/
abbrev OMUFAdversary (PK M Cmt Chal Resp Sig : Type) : Type :=
  PK → ProbOracleComp (fun _ : BlindOracleReq Chal => BlindOracleResp Cmt Resp)
    (List (MsgSigPair M Sig))

/-- OMUF acceptance predicate: after `completed` (`ℓ`) completed interactions, the adversary outputs
strictly more than `ℓ` (`≥ ℓ + 1`) pairwise-distinct valid `(msg, sig)` pairs. -/
@[expose] def omufAccept [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (pk : PK) (completed : ℕ) (forgeries : List (MsgSigPair M Sig)) : Bool :=
  decide (completed < forgeries.length) &&
  decide forgeries.Nodup &&
  forgeries.all fun pair => B.verify pk pair.msg pair.sig

/-- An empty candidate forgery list is always rejected by `omufAccept`. -/
@[simp, scoped grind =]
theorem omufAccept_nil [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) (pk : PK) (completed : ℕ) :
    B.omufAccept pk completed [] = false := by
  simp only [omufAccept, List.length_nil, Nat.not_lt_zero, decide_false, Bool.false_and]

/-- Acceptance in OMUF strictly requires `completed < forgeries.length`, pairwise-distinct
forgeries, and validity of every output pair. -/
theorem omufAccept_eq_true_iff [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (pk : PK) (completed : ℕ) (forgeries : List (MsgSigPair M Sig)) :
    B.omufAccept pk completed forgeries = true ↔
      completed < forgeries.length ∧
      forgeries.Nodup ∧
      ∀ pair ∈ forgeries, B.verify pk pair.msg pair.sig = true := by
  simp only [omufAccept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Interactive one-more unforgeability (OMUF) experiment for a blind signature scheme. -/
@[expose] def omufExperiment [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (A : OMUFAdversary PK M Cmt Chal Resp Sig) : Experiment := do
  let kp ← B.keyGen
  let (forgeries, finalSt) ←
    ((A kp.pk).runState (B.omufOracle kp.sk)).run (OMUFOracleState.empty St)
  return B.omufAccept kp.pk finalSt.completed forgeries

/-- Zero-query OMUF boundary check: an adversary outputting `[]` achieves exact advantage `0`. -/
theorem omufExperiment_empty_advantage_zero [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) :
    Game.advantage (ProbComp.eval (B.omufExperiment fun _ => pure [])) (PMF.pure false) = 0 := by
  have heval : ProbComp.eval (B.omufExperiment fun _ => pure []) = PMF.pure false := by
    simp only [omufExperiment, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp _ => ?_
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      omufAccept_nil]
  rw [heval, Game.advantage_self]

/-- Checked negative witness for OMUF: any blind signature scheme whose verifier accepts a fixed
`(m, sig)` under every supported public key is broken in zero oracle queries with advantage `1`. -/
theorem omufExperiment_trivial_verify_advantage_one [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) (m : M) (sig : Sig)
    (hver : ∀ kp ∈ (ProbComp.eval B.keyGen).support, B.verify kp.pk m sig = true) :
    Game.advantage (ProbComp.eval (B.omufExperiment fun _ => pure [⟨m, sig⟩]))
      (PMF.pure false) = 1 := by
  have heval : ProbComp.eval (B.omufExperiment fun _ => pure [⟨m, sig⟩]) = PMF.pure true := by
    simp only [omufExperiment, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp => ?_
    have hacc : B.omufAccept kp.pk 0 [⟨m, sig⟩] = true :=
      (B.omufAccept_eq_true_iff kp.pk 0 [⟨m, sig⟩]).mpr
        ⟨by simp only [List.length_singleton, Nat.zero_lt_one], List.nodup_singleton _,
          fun pair hpair => by
            simp only [List.mem_singleton] at hpair
            subst hpair
            exact hver kp hkp⟩
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      OMUFOracleState.empty, hacc]
  rw [heval, Game.advantage_pure_of_ne (by decide)]

/-- Asymptotic one-more unforgeability (`OMUF`) against an admissibility class `Admissible`. -/
@[expose] def OMUF
    {PK SK M Cmt Chal Resp St USt Sig : ℕ → Type}
    [∀ κ, DecidableEq (M κ)] [∀ κ, DecidableEq (Sig κ)]
    (B : (κ : ℕ) →
      BlindSignature (PK κ) (SK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (St κ) (USt κ) (Sig κ))
    (Admissible : ((κ : ℕ) →
      OMUFAdversary (PK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (Sig κ)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A κ => ProbComp.eval ((B κ).omufExperiment (A κ)))
    (fun _ _ => PMF.pure false)
    Admissible

/-! #### Interactive Two-Message Blindness -/

/-- Stage-1 output of a malicious blindness adversary. -/
structure BlindnessChoice (PK M Cmt St₁ : Type) where
  /-- Public verification key. -/ pk : PK
  /-- First challenge message `m₀`. -/ msg₀ : M
  /-- Second challenge message `m₁`. -/ msg₁ : M
  /-- Adversary state carried to round 2. -/ state : St₁
  /-- Signer commitment for session 0. -/ commit₀ : Cmt
  /-- Signer commitment for session 1. -/ commit₁ : Cmt
/-- Stage-2 output of a malicious blindness adversary. -/
structure BlindnessRespPair (St₂ Resp : Type) where
  /-- Final internal state handed to the distinguisher. -/ state : St₂
  /-- Signer response for session 0. -/ resp₀ : Resp
  /-- Signer response for session 1. -/ resp₁ : Resp
/-- Ordered pair of unblinded signatures `(sig₀, sig₁)` for `(msg₀, msg₁)`. -/
@[ext] structure BlindSigPair (Sig : Type) where
  /-- Unblinded signature on `msg₀`. -/ sig₀ : Sig
  /-- Unblinded signature on `msg₁`. -/ sig₁ : Sig

/-- Full view handed to the distinguisher in the parallel two-message blindness experiment. -/
structure BlindnessTranscript (PK Cmt Chal Resp Sig St₂ : Type) where
  /-- Public verification key. -/ pk : PK
  /-- Session 0 commitment. -/ commit₀ : Cmt
  /-- Session 1 commitment. -/ commit₁ : Cmt
  /-- Session 0 blinded challenge. -/ chal₀ : Chal
  /-- Session 1 blinded challenge. -/ chal₁ : Chal
  /-- Final signer state. -/ state : St₂
  /-- Session 0 response. -/ resp₀ : Resp
  /-- Session 1 response. -/ resp₁ : Resp
  /-- Released signatures in `(msg₀, msg₁)` order, or `none` if either session aborted. -/
  released : Option (BlindSigPair Sig)

/-- Interactive parallel two-message blindness adversary (malicious signer plus distinguisher).
Stage 1 returns `Option (BlindnessChoice ...)` so an adversary may abstain with `none` (outputting
`false` in both worlds) at degenerate indices (e.g., where `M` is empty, or where `PK` or `Cmt` is
empty for a standalone `BlindnessAdversary`) without collapsing dependent adversary families. -/
structure BlindnessAdversary (PK M Cmt Chal Resp Sig St₁ St₂ : Type) where
  /-- Stage 1: choose `(pk, msg₀, msg₁)` and emit round-1 commitments `(commit₀, commit₁)`, or
  abstain with `none`. -/
  choose : ProbComp (Option (BlindnessChoice PK M Cmt St₁))
  /-- Stage 2: answer blinded challenges `(chal₀, chal₁)`. -/
  respond : St₁ → Chal → Chal → ProbComp (BlindnessRespPair St₂ Resp)
  /-- Stage 3: distinguish the `b = false` and `b = true` transcripts. -/
  distinguish : BlindnessTranscript PK Cmt Chal Resp Sig St₂ → Experiment

/-- Release unblinded signatures in canonical `(msg₀, msg₁)` order iff both sessions succeeded. -/
@[expose] def releaseBlindPair {Sig : Type} (out₀ out₁ : Option Sig) (b : Bool) :
    Option (BlindSigPair Sig) :=
  match out₀, out₁ with
  | some s₀, some s₁ => some (if b then ⟨s₁, s₀⟩ else ⟨s₀, s₁⟩)
  | _, _ => none

/-- If the left blind-signing session aborts (`none`), `releaseBlindPair` releases `none`. -/
@[simp, scoped grind =]
theorem releaseBlindPair_none_left {Sig : Type} (out₁ : Option Sig) (b : Bool) :
    releaseBlindPair none out₁ b = none := rfl

/-- If the right blind-signing session aborts (`none`), `releaseBlindPair` releases `none`. -/
@[simp, scoped grind =]
theorem releaseBlindPair_none_right {Sig : Type} (out₀ : Option Sig) (b : Bool) :
    releaseBlindPair out₀ none b = none := by
  cases out₀ <;> rfl

/-- Parallel two-message blindness experiment with hidden message-ordering bit `b`. Abstaining
(`none`) returns `false` in both worlds. -/
@[expose] def blindnessExperiment {St₁ St₂ : Type}
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (A : BlindnessAdversary PK M Cmt Chal Resp Sig St₁ St₂) (b : Bool) : Experiment := do
  let ch? ← A.choose
  match ch? with
  | none => return false
  | some ch =>
      let m0 := if b then ch.msg₁ else ch.msg₀
      let m1 := if b then ch.msg₀ else ch.msg₁
      let bl₀ ← B.userBlind ch.pk m0 ch.commit₀
      let bl₁ ← B.userBlind ch.pk m1 ch.commit₁
      let rp ← A.respond ch.state bl₀.challenge bl₁.challenge
      let out₀ := B.userUnblind ch.pk m0 ch.commit₀ bl₀.state bl₀.challenge rp.resp₀
      let out₁ := B.userUnblind ch.pk m1 ch.commit₁ bl₁.state bl₁.challenge rp.resp₁
      A.distinguish ⟨ch.pk, ch.commit₀, ch.commit₁, bl₀.challenge, bl₁.challenge,
        rp.state, rp.resp₀, rp.resp₁, releaseBlindPair out₀ out₁ b⟩

/-- Asymptotic blindness against an admissibility class `Admissible`. -/
@[expose] def Blindness
    {PK SK M Cmt Chal Resp St USt Sig : ℕ → Type}
    (B : (κ : ℕ) →
      BlindSignature (PK κ) (SK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (St κ) (USt κ) (Sig κ))
    (Admissible : ∀ {St₁ St₂ : ℕ → Type},
      ((κ : ℕ) →
        BlindnessAdversary (PK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (Sig κ) (St₁ κ) (St₂ κ)) →
      Prop) : Prop :=
  ∀ {St₁ St₂ : ℕ → Type},
    Game.Indistinguishable
      (fun (A : (κ : ℕ) →
          BlindnessAdversary (PK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (Sig κ) (St₁ κ) (St₂ κ))
        κ => ProbComp.eval ((B κ).blindnessExperiment (A κ) false))
      (fun (A : (κ : ℕ) →
          BlindnessAdversary (PK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (Sig κ) (St₁ κ) (St₂ κ))
        κ => ProbComp.eval ((B κ).blindnessExperiment (A κ) true))
      Admissible

end BlindSignature

/-! ### 4. Unified Multi-Signature Interface and Rogue-Key `EUF-CMA` -/

/-- Canonical `MuSig2`-style `n`-signer multi-signature interface with key aggregation `keyAgg`. -/
structure MultiSignature (n : ℕ) (PK SK M NonceSec NoncePub PartialSig Sig : Type) where
  /-- Per-signer key generation sampling `(pk_i, sk_i)`. -/
  keyGen : ProbComp (KeyPair PK SK)
  /-- Deterministic key aggregation combining `n` cosigner public keys. -/
  keyAgg : (Fin n → PK) → PK
  /-- Round 1: sample one signer's secret nonce state and public nonce contribution. -/
  nonceGen : ProbComp (NoncePairOut NonceSec NoncePub)
  /-- Round 2: produce signer `i`'s partial signature. -/
  partialSign : (Fin n → PK) → (Fin n → NoncePub) → M → Fin n → NonceSec → SK → PartialSig
  /-- Deterministic partial-signature verification for signer `i`. -/
  verifyPartial : (Fin n → PK) → (Fin n → NoncePub) → M → Fin n → PartialSig → Bool
  /-- Deterministic aggregation of `n` partial signatures into one standard signature. -/
  aggregate : (Fin n → PK) → (Fin n → NoncePub) → M → (Fin n → PartialSig) → Sig
  /-- Standard single-key signature verification under `keyAgg pks`. -/
  verify : PK → M → Sig → Bool

namespace MultiSignature

variable {n : ℕ} {PK SK M NonceSec NoncePub PartialSig Sig : Type}

/-- Support-level multi-signature correctness: every honest `n`-party key and nonce tuple produces
partial signatures that each pass `MS.verifyPartial` and whose aggregate verifies under
`MS.keyAgg pks`. -/
@[expose] def Correct (MS : MultiSignature n PK SK M NonceSec NoncePub PartialSig Sig) : Prop :=
  ∀ (kps : Fin n → KeyPair PK SK),
    (∀ i, kps i ∈ (ProbComp.eval MS.keyGen).support) →
    ∀ (nonces : Fin n → NoncePairOut NonceSec NoncePub),
      (∀ i, nonces i ∈ (ProbComp.eval MS.nonceGen).support) →
      ∀ m : M,
        let pks : Fin n → PK := fun i => (kps i).pk
        let pubNonces : Fin n → NoncePub := fun i => (nonces i).pub
        let partials : Fin n → PartialSig := fun i =>
          MS.partialSign pks pubNonces m i (nonces i).sec (kps i).sk
        (∀ i : Fin n, MS.verifyPartial pks pubNonces m i (partials i) = true) ∧
        MS.verify (MS.keyAgg pks) m (MS.aggregate pks pubNonces m partials) = true

/-- Honest `n`-party multi-signing execution checking all partial signatures via `verifyPartial`
and the aggregated signature under `keyAgg pks`. -/
@[expose] def honestExperiment (MS : MultiSignature n PK SK M NonceSec NoncePub PartialSig Sig)
    (m : M) : Experiment := do
  let kps ← OracleComp.replicateFin n MS.keyGen
  let nonces ← OracleComp.replicateFin n MS.nonceGen
  let pks : Fin n → PK := fun i => (kps i).pk
  let pubNonces : Fin n → NoncePub := fun i => (nonces i).pub
  let partials : Fin n → PartialSig := fun i =>
    MS.partialSign pks pubNonces m i (nonces i).sec (kps i).sk
  return decide (∀ i : Fin n, MS.verifyPartial pks pubNonces m i (partials i) = true) &&
    MS.verify (MS.keyAgg pks) m (MS.aggregate pks pubNonces m partials)

/-- A correct multi-signature scheme passes `honestExperiment m` with probability `1`. -/
theorem prob_honestExperiment_of_correct
    {MS : MultiSignature n PK SK M NonceSec NoncePub PartialSig Sig}
    (hMS : MS.Correct) (m : M) :
    Pr[MS.honestExperiment m] = 1 := by
  have heval : ProbComp.eval (MS.honestExperiment m) = PMF.pure true := by
    simp only [honestExperiment, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kps hkps => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun nonces hnonces => ?_
    obtain ⟨hvp, hver⟩ := hMS kps ((ProbComp.mem_support_replicateFin_iff n MS.keyGen kps).mp hkps)
      nonces ((ProbComp.mem_support_replicateFin_iff n MS.nonceGen nonces).mp hnonces) m
    simp only [hvp, implies_true, decide_true, Bool.true_and, hver, ProbComp.eval_pure]
  rw [← Experiment.coe_succProbability, Experiment.succProbability,
    Game.succProbability_eq_one_iff.mpr heval, NNReal.coe_one]

/-- Query to the two-phase rushing honest-cosigner signing oracle in rogue-key `EUF-CMA`. -/
inductive RogueKeyOracleReq (n : ℕ) (PK M NoncePub : Type) : Type where
  /-- Round 1: open a fresh signing session and receive the honest signer's public nonce. -/
  | openSession
  /-- Round 2: complete open session `sid` with adaptively chosen cosigner keys `pks`, honest
  slot `honestIdx`, rushing cosigner nonces `otherNonces`, and message `msg`. -/
  | completeSession (sid : ℕ) (pks : Fin n → PK) (honestIdx : Fin n)
      (otherNonces : Fin n → NoncePub) (msg : M)

/-- Response from the two-phase rushing honest-cosigner signing oracle. -/
inductive RogueKeyOracleResp (NoncePub PartialSig : Type) : Type where
  /-- Session `sid` opened with honest round-1 public nonce `honestNonce`. -/
  | opened (sid : ℕ) (honestNonce : NoncePub)
  /-- Open session completed with honest partial signature `partialSig`. -/
  | responded (partialSig : PartialSig)
  /-- Rejected round-2 request (unknown/consumed `sid` or `pks honestIdx ≠ pk*`). -/
  | rejected

/-- Unordered multiset of cosigner public keys extracted from an ordered `Fin n → PK` tuple. -/
@[expose] def cosignerMultiset (pks : Fin n → PK) : Multiset PK :=
  ↑(List.ofFn pks)

/-- Permuting the cosigner public-key vector preserves `cosignerMultiset`. -/
theorem cosignerMultiset_comp_equiv (pks : Fin n → PK) (π : Equiv.Perm (Fin n)) :
    cosignerMultiset (pks ∘ π) = cosignerMultiset pks := by
  have hcoe (f : Fin n → PK) : cosignerMultiset f = Finset.univ.val.map f := by
    simp only [cosignerMultiset, List.ofFn_eq_map, ← Multiset.map_coe]
    rfl
  rw [hcoe, hcoe, ← Multiset.map_map]
  exact congrArg (Multiset.map pks) (congrArg Finset.val (Finset.map_univ_equiv π))

/-- A `(cosigners, msg)` pair recording a completed rogue-key signing session for multiset
freshness (Nick-Ruffing-Seurin, CRYPTO 2021, Section 2.2, locator not verified). -/
@[ext] structure CosignerMsgPair (PK M : Type) where
  /-- Unordered multiset of cosigner public keys `cosignerMultiset pks`. -/
  cosigners : Multiset PK
  /-- Signed message. -/ msg : M

/-- Handwritten `DecidableEq` for `CosignerMsgPair` so `decide` unfolds cleanly across module
boundaries. -/
instance instDecidableEqCosignerMsgPair {PK M : Type} [DecidableEq PK] [DecidableEq M] :
    DecidableEq (CosignerMsgPair PK M)
  | ⟨ks₁, m₁⟩, ⟨ks₂, m₂⟩ =>
    if hks : ks₁ = ks₂ then
      if hm : m₁ = m₂ then isTrue (by rw [hks, hm])
      else isFalse (fun h => hm (congrArg CosignerMsgPair.msg h))
    else isFalse (fun h => hks (congrArg CosignerMsgPair.cosigners h))

/-- Mutable state of the two-phase rushing rogue-key signing oracle. -/
structure RogueKeyOracleState (PK M NonceSec NoncePub : Type) where
  /-- Next fresh session identifier. -/ nextSid : ℕ
  /-- Currently open (uncompleted) sessions holding honest round-1 nonce pairs. -/
  openSessions : List (OpenSession (NoncePairOut NonceSec NoncePub))
  /-- Completed `(cosignerMultiset pks, msg)` pairs recorded for freshness. -/
  queried : List (CosignerMsgPair PK M)

/-- Initial empty rogue-key oracle state. -/
@[expose] def RogueKeyOracleState.empty (PK M NonceSec NoncePub : Type) :
    RogueKeyOracleState PK M NonceSec NoncePub := ⟨0, [], []⟩

/-- Candidate forgery output by a rogue-key `EUF-CMA` adversary after seeing `pk*`. -/
structure RogueKeyForgery (n : ℕ) (PK M Sig : Type) where
  /-- Adversary-chosen cosigner public-key vector including `pk*` at `honestIdx`. -/
  pks : Fin n → PK
  /-- Slot carrying the honest challenge key `pk*`. -/ honestIdx : Fin n
  /-- Target message (fresh under `(cosignerMultiset pks, msg)`). -/ msg : M
  /-- Candidate multi-signature verified under `keyAgg pks`. -/ sig : Sig

/-- Adaptive two-phase rushing rogue-key `EUF-CMA` adversary. Returning `none` abstains (always
losing), which gives no extra advantage where `Fin n`, `M`, and `Sig` are nonempty while keeping
dependent adversary families inhabited even if a degenerate index has `n κ₀ = 0` or empty `M`/`Sig`.
-/
abbrev RogueKeyAdversary (n : ℕ) (PK M NoncePub PartialSig Sig : Type) : Type :=
  PK → ProbOracleComp
    (fun _ : RogueKeyOracleReq n PK M NoncePub => RogueKeyOracleResp NoncePub PartialSig)
    (Option (RogueKeyForgery n PK M Sig))

/-- Stateful two-phase rushing honest-cosigner oracle for `rogueKeyEufCmaExperiment`. -/
@[expose] def rogueKeyOracle [DecidableEq PK]
    (MS : MultiSignature n PK SK M NonceSec NoncePub PartialSig Sig) (kp : KeyPair PK SK)
    (req : RogueKeyOracleReq n PK M NoncePub) :
    StateT (RogueKeyOracleState PK M NonceSec NoncePub) ProbComp
      (RogueKeyOracleResp NoncePub PartialSig) :=
  fun st =>
    match req with
    | .openSession => do
        let np ← MS.nonceGen
        let nextSt : RogueKeyOracleState PK M NonceSec NoncePub :=
          ⟨st.nextSid + 1, ⟨st.nextSid, np⟩ :: st.openSessions, st.queried⟩
        return (.opened st.nextSid np.pub, nextSt)
    | .completeSession sid pks honestIdx otherNonces msg =>
        if pks honestIdx = kp.pk then
          match takeOpenSession sid st.openSessions with
          | none => pure (.rejected, st)
          | some (np, remaining) =>
              let fullNonces := Function.update otherNonces honestIdx np.pub
              let ps := MS.partialSign pks fullNonces msg honestIdx np.sec kp.sk
              let nextSt : RogueKeyOracleState PK M NonceSec NoncePub :=
                ⟨st.nextSid, remaining, ⟨cosignerMultiset pks, msg⟩ :: st.queried⟩
              pure (.responded ps, nextSt)
        else
          pure (.rejected, st)

/-- Rogue-key `EUF-CMA` experiment: sample honest `(pk*, sk*)`, allow concurrent two-phase rushing
signing sessions and adaptive rogue-key selection, and accept `some forgery` whose
cosigner-multiset/message pair `(cosignerMultiset forgery.pks, forgery.msg)` was never completed
in a signing session. Abstaining with `none` always scores `false`.

Model comparison with Nick-Ruffing-Seurin (CRYPTO 2021, Section 2.2, locator not verified):
freshness matches Section 2.2's unordered cosigner-multiset `(L, msg)` check (checking
`(keyAgg pks, msg)` instead would restrict the adversary's freshness guard whenever `keyAgg`
collides across distinct cosigner multisets and therefore yield a strictly weaker security notion),
while signer arity `n` is fixed per scheme rather than adversary-chosen per session/forgery and the
signing/forgery APIs pass an ordered `Fin n → PK` vector rather than a multiset `L`. -/
@[expose] def rogueKeyEufCmaExperiment [DecidableEq PK] [DecidableEq M]
    (MS : MultiSignature n PK SK M NonceSec NoncePub PartialSig Sig)
    (A : RogueKeyAdversary n PK M NoncePub PartialSig Sig) : Experiment := do
  let kp ← MS.keyGen
  let (forgery?, finalSt) ←
    ((A kp.pk).runState (MS.rogueKeyOracle kp)).run
      (RogueKeyOracleState.empty PK M NonceSec NoncePub)
  return match forgery? with
    | none => false
    | some forgery =>
        decide (forgery.pks forgery.honestIdx = kp.pk) &&
        decide (⟨cosignerMultiset forgery.pks, forgery.msg⟩ ∉ finalSt.queried) &&
        MS.verify (MS.keyAgg forgery.pks) forgery.msg forgery.sig

/-- Asymptotic rogue-key `EUF-CMA` security against an admissibility class `Admissible`.

Requires `∃ A, Admissible A` so an empty admissibility predicate cannot make security vacuous, and
allows abstaining with `none` so a single degenerate index (such as `n κ₀ = 0` or empty `M κ₀`)
contributes advantage `0` instead of collapsing the `ℕ`-indexed adversary family type to `Empty`.
See `rogueKeyEufCmaExperiment` for fixed-arity and ordered-vector model deviations and multiset
freshness details. -/
@[expose] def RogueKeyEUFCMA
    {n : ℕ → ℕ} {PK SK M NonceSec NoncePub PartialSig Sig : ℕ → Type}
    [∀ κ, DecidableEq (PK κ)] [∀ κ, DecidableEq (M κ)]
    (MS : (κ : ℕ) → MultiSignature (n κ) (PK κ) (SK κ) (M κ) (NonceSec κ)
      (NoncePub κ) (PartialSig κ) (Sig κ))
    (Admissible : ((κ : ℕ) →
      RogueKeyAdversary (n κ) (PK κ) (M κ) (NoncePub κ) (PartialSig κ) (Sig κ)) → Prop) : Prop :=
  (∃ A, Admissible A) ∧
  Game.Indistinguishable
    (fun A κ => ProbComp.eval ((MS κ).rogueKeyEufCmaExperiment (A κ)))
    (fun _ _ => PMF.pure false)
    Admissible

end MultiSignature

/-! ### 5. Unified `t`-of-`n` Threshold Signature Interface, `TS-UF-CMA`, and Identifiable Abort -/

/-- Output of threshold key generation. -/
structure ThresholdKeys (Party PK SK : Type) where
  /-- Single aggregate group verification public key. -/ groupPk : PK
  /-- Per-party public verification shares `vk_i`. -/ verShares : Party → PK
  /-- Per-party secret signing key shares `s_i`. -/ secShares : Party → SK

/-- Output of `t`-of-`n` threshold signature share aggregation: a combined signature, a set of
blamed misbehaving parties, or rejection of an unauthorized sub-threshold quorum
(`quorum.card < threshold`; IRTF RFC 9591, Sections 5 and 5.3). -/
inductive ThresholdAggregateResult (Party Sig : Type) : Type where
  /-- Aggregation succeeded with combined signature `sig`. -/
  | signature (sig : Sig)
  /-- Aggregation aborted blaming misbehaving signers `culprits`. -/
  | blame (culprits : Finset Party)
  /-- Aggregation rejected a sub-threshold quorum (`quorum.card < threshold`). -/
  | insufficientQuorum

/-- Handwritten `DecidableEq` for `ThresholdAggregateResult` so `decide` unfolds cleanly across
module boundaries. -/
instance instDecidableEqThresholdAggregateResult {Party Sig : Type} [DecidableEq Party]
    [DecidableEq Sig] : DecidableEq (ThresholdAggregateResult Party Sig)
  | .signature s₁, .signature s₂ =>
      if h : s₁ = s₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .blame c₁, .blame c₂ =>
      if h : c₁ = c₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .insufficientQuorum, .insufficientQuorum => isTrue rfl
  | .signature _, .blame _ => isFalse (fun heq => by cases heq)
  | .signature _, .insufficientQuorum => isFalse (fun heq => by cases heq)
  | .blame _, .signature _ => isFalse (fun heq => by cases heq)
  | .blame _, .insufficientQuorum => isFalse (fun heq => by cases heq)
  | .insufficientQuorum, .signature _ => isFalse (fun heq => by cases heq)
  | .insufficientQuorum, .blame _ => isFalse (fun heq => by cases heq)

/-- Canonical `t`-of-`n` two-round threshold signature interface (`FROST` / IRTF RFC 9591,
Section 5 (Sections 5.1-5.4)) with partial-signature verification, minimum-quorum enforcement, and
identifiable-abort aggregation via `ThresholdAggregateResult`. -/
structure ThresholdSignature (Party PK SK M NonceSec Commit Share Sig : Type) where
  /-- Minimum quorum size `t` required to sign. -/
  threshold : ℕ
  /-- Trusted-dealer or DKG key generation. -/
  keyGen : ProbComp (ThresholdKeys Party PK SK)
  /-- Round 1: sample one signer's secret nonce state and public commitment. -/
  commitGen : ProbComp (NoncePairOut NonceSec Commit)
  /-- Round 2: compute party `i`'s partial signature. -/
  partialSign : PK → Finset Party → (Party → Commit) → M → Party → NonceSec → SK → Share
  /-- Individual partial-signature verification checking party `i`'s share against `vk_i`. -/
  verifyShare : PK → Finset Party → (Party → Commit) → M → Party → PK → Share → Bool
  /-- Aggregate partial signatures over `quorum` (`ThresholdAggregateResult.signature`, `.blame`,
  or `.insufficientQuorum`). -/
  aggregate : PK → Finset Party → (Party → Commit) → (Party → PK) → M → (Party → Share) →
    ThresholdAggregateResult Party Sig
  /-- Standard single-key verification under `groupPk`. -/
  verify : PK → M → Sig → Bool

namespace ThresholdSignature

variable {Party PK SK M NonceSec Commit Share Sig : Type}

/-- Support-level threshold correctness on every authorized quorum (`threshold ≤ quorum.card`). -/
@[expose] def Correct (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig) : Prop :=
  ∀ keys ∈ (ProbComp.eval TS.keyGen).support,
    ∀ (quorum : Finset Party), TS.threshold ≤ quorum.card →
    ∀ (m : M) (nonces : Party → NoncePairOut NonceSec Commit),
      (∀ i ∈ quorum, nonces i ∈ (ProbComp.eval TS.commitGen).support) →
      let commits : Party → Commit := fun i => (nonces i).pub
      let shares : Party → Share := fun i =>
        TS.partialSign keys.groupPk quorum commits m i (nonces i).sec (keys.secShares i)
      (∀ i ∈ quorum, TS.verifyShare keys.groupPk quorum commits m i (keys.verShares i) (shares i) =
        true) ∧
      ∃ sig, TS.aggregate keys.groupPk quorum commits keys.verShares m shares = .signature sig ∧
        TS.verify keys.groupPk m sig = true

/-- Honest threshold signing experiment on a fixed quorum `quorum` and message `m`. -/
@[expose] noncomputable def honestExperiment [Fintype Party]
    (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig)
    (quorum : Finset Party) (m : M) : Experiment := do
  let keys ← TS.keyGen
  let nonces ← ProbComp.sampleEach (fun _ : Party => TS.commitGen)
  let commits : Party → Commit := fun i => (nonces i).pub
  let shares : Party → Share := fun i =>
    TS.partialSign keys.groupPk quorum commits m i (nonces i).sec (keys.secShares i)
  return match TS.aggregate keys.groupPk quorum commits keys.verShares m shares with
    | .signature sig => TS.verify keys.groupPk m sig
    | .blame _ | .insufficientQuorum => false

/-- A correct threshold signature scheme passes `honestExperiment quorum m` with probability `1`
for every authorized quorum `quorum`. -/
theorem prob_honestExperiment_of_correct [Fintype Party]
    {TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig}
    (hTS : TS.Correct) {quorum : Finset Party} (hq : TS.threshold ≤ quorum.card) (m : M) :
    Pr[TS.honestExperiment quorum m] = 1 := by
  have heval : ProbComp.eval (TS.honestExperiment quorum m) = PMF.pure true := by
    simp only [honestExperiment, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun nonces hnonces => ?_
    obtain ⟨_, sig, hagg, hver⟩ := hTS keys hkeys quorum hq m nonces
      (fun i _ => (ProbComp.mem_support_sampleEach_iff _ nonces).mp hnonces i)
    simp only [hagg, hver, ProbComp.eval_pure]
  rw [← Experiment.coe_succProbability, Experiment.succProbability,
    Game.succProbability_eq_one_iff.mpr heval, NNReal.coe_one]

/-- **Identifiable abort, minimum-quorum enforcement, accurate blaming with non-framing, and
aggregation consistency**: sub-threshold quorums (`quorum.card < TS.threshold`) are rejected with
`.insufficientQuorum` (and authorized quorums never return `.insufficientQuorum`), `.blame culprits`
occurs only on authorized quorums and blames only signers in `quorum` failing `verifyShare`, every
invalid share on an authorized quorum is blamed, every `.signature` comes from an authorized quorum
and passes `TS.verify`, and on an authorized quorum every honest signer `i ∈ quorum` using a
supported `commitGen` nonce pair passes `verifyShare` even under arbitrary peer commitments
`commits` (non-framing). This captures accurate blaming plus aggregation consistency, not
fault-tolerant completion when a signer misbehaves. -/
@[expose] def IdentifiableAbort (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig) :
    Prop :=
  ∀ keys ∈ (ProbComp.eval TS.keyGen).support,
    ∀ (quorum : Finset Party) (commits : Party → Commit) (m : M) (shares : Party → Share),
      (TS.aggregate keys.groupPk quorum commits keys.verShares m shares = .insufficientQuorum ↔
        quorum.card < TS.threshold) ∧
      (∀ culprits,
        TS.aggregate keys.groupPk quorum commits keys.verShares m shares = .blame culprits →
          TS.threshold ≤ quorum.card ∧ culprits.Nonempty ∧ culprits ⊆ quorum ∧
            ∀ j ∈ culprits,
              TS.verifyShare keys.groupPk quorum commits m j (keys.verShares j) (shares j) =
                false) ∧
      (TS.threshold ≤ quorum.card →
        ∀ j ∈ quorum,
          TS.verifyShare keys.groupPk quorum commits m j (keys.verShares j) (shares j) = false →
            ∃ culprits,
              TS.aggregate keys.groupPk quorum commits keys.verShares m shares = .blame culprits ∧
                j ∈ culprits) ∧
      (∀ sig,
        TS.aggregate keys.groupPk quorum commits keys.verShares m shares = .signature sig →
          TS.threshold ≤ quorum.card ∧ TS.verify keys.groupPk m sig = true) ∧
      (TS.threshold ≤ quorum.card →
        ∀ i ∈ quorum, ∀ np ∈ (ProbComp.eval TS.commitGen).support,
          commits i = np.pub →
            TS.verifyShare keys.groupPk quorum commits m i (keys.verShares i)
              (TS.partialSign keys.groupPk quorum commits m i np.sec (keys.secShares i)) = true)

/-- **Non-framing consequence of `IdentifiableAbort`**: on any supported keys and arbitrary peer
commitments `commits`, an honest signer `i` whose commitment `commits i` and partial signature
`shares i` come from a supported `commitGen` nonce pair is never blamed in `.blame` (any blamed
signer lies in `quorum` on an authorized quorum, whence non-framing applies). -/
theorem IdentifiableAbort.not_mem_blame_of_honest
    {TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig}
    (hia : TS.IdentifiableAbort) {keys : ThresholdKeys Party PK SK}
    (hkeys : keys ∈ (ProbComp.eval TS.keyGen).support)
    {quorum : Finset Party} {commits : Party → Commit} {m : M} {shares : Party → Share}
    {i : Party} {np : NoncePairOut NonceSec Commit}
    (hnp : np ∈ (ProbComp.eval TS.commitGen).support) (hcomm : commits i = np.pub)
    (hsh : shares i =
      TS.partialSign keys.groupPk quorum commits m i np.sec (keys.secShares i))
    {culprits : Finset Party}
    (hblame : TS.aggregate keys.groupPk quorum commits keys.verShares m shares =
      .blame culprits) :
    i ∉ culprits := by
  obtain ⟨_, hacc, _, _, hhon⟩ := hia keys hkeys quorum commits m shares
  intro hmem
  obtain ⟨hq, _, hsub, hbad⟩ := hacc culprits hblame
  have hfalse := hbad i hmem
  have htrue := hhon hq i (hsub hmem) np hnp hcomm
  rw [hsh] at hfalse
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-! #### `t`-of-`n` Static-Corruption Unforgeability (`StaticTSUFCMA`) -/

/-- Stage-1 static corruption choice paired with adversary state. -/
structure CorruptChoice (Party τ : Type) where
  /-- Statically corrupted party subset. -/ corrupt : Finset Party
  /-- Adversary state passed to stage 2. -/ state : τ

/-- Signer-owned round-1 nonce pair stored in an open per-party threshold signing session. -/
structure PartyNonceState (Party NonceSec Commit : Type) where
  /-- Honest signer owning this round-1 commitment. -/ party : Party
  /-- Secret nonce state and public commitment generated in round 1. -/
  nonce : NoncePairOut NonceSec Commit

/-- Query to the per-party two-phase rushing honest-signer oracle in static `TS-UF-CMA`
(untrusted coordinator model; IRTF RFC 9591, Sections 5.1-5.2 and 7.2). -/
inductive TSOracleReq (Party M Commit : Type) : Type where
  /-- Round 1: open a fresh signing session for honest party `party` and receive its round-1
  commitment. -/
  | openPartySession (party : Party)
  /-- Round 2: complete honest party `party`'s open session `sid` with adaptively chosen `quorum`,
  `msg`, and rushing commitment map `commits` (allowing arbitrary peer commitments, equivocation
  across honest signers, and cross-session nonce mixing). -/
  | completePartySession (party : Party) (sid : ℕ) (quorum : Finset Party) (msg : M)
      (commits : Party → Commit)

/-- Response from the per-party two-phase rushing honest-signer oracle in static `TS-UF-CMA`. -/
inductive TSOracleResp (Commit Share : Type) : Type where
  /-- Per-party session `sid` opened with honest round-1 commitment `commit`. -/
  | opened (sid : ℕ) (commit : Commit)
  /-- Open per-party session completed with honest partial signature `share`. -/
  | responded (share : Share)
  /-- Rejected request (corrupt party, unknown/consumed/wrong-party `sid`, `party ∉ quorum`,
  unauthorized `quorum`, or `commits party ≠ storedCommit`). -/
  | rejected

/-- Mutable state of the per-party two-phase rushing static `TS-UF-CMA` signing oracle. -/
structure TSOracleState (Party M NonceSec Commit : Type) where
  /-- Next fresh per-party session identifier. -/ nextSid : ℕ
  /-- Currently open (uncompleted) per-party sessions holding `(party, nonce)`. -/
  openSessions : List (OpenSession (PartyNonceState Party NonceSec Commit))
  /-- Messages for which a round-2 honest partial signature was issued. -/ queriedMsgs : List M

/-- Initial empty static `TS-UF-CMA` oracle state. -/
@[expose] def TSOracleState.empty (Party M NonceSec Commit : Type) :
    TSOracleState Party M NonceSec Commit := ⟨0, [], []⟩

/-- Two-stage static-corruption rushing `TS-UF-CMA` adversary. Stage 2 returns
`Option (MsgSigPair M Sig)` so an adversary may abstain with `none` (always losing) at degenerate
indices where `M` or `Sig` is empty without collapsing dependent adversary families. -/
structure StaticForger (Party PK SK M Commit Share Sig τ : Type) where
  /-- Stage 1: statically choose the corrupted subset and internal state. -/
  corruptChoose : ProbComp (CorruptChoice Party τ)
  /-- Stage 2: adaptively interact with concurrent per-party two-phase signing sessions and output
  a candidate forgery `some ⟨msg, sig⟩` or abstain with `none`. -/
  forge : τ → PK → (Party → PK) → (Party → Option SK) →
    ProbOracleComp
      (fun _ : TSOracleReq Party M Commit => TSOracleResp Commit Share)
      (Option (MsgSigPair M Sig))

/-- Stateful per-party two-phase rushing honest-signer oracle for static `TS-UF-CMA` (untrusted
coordinator model; IRTF RFC 9591, Sections 5.1-5.2 and 7.2). Each honest signer `party ∉ corrupt`
independently opens single-use round-1 commitments and checks only its own ownership, quorum
membership, minimum quorum, and own commitment slot `commits party = entry.nonce.pub`. -/
@[expose] def tsSignOracle [DecidableEq Party] [DecidableEq Commit]
    (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig)
    (corrupt : Finset Party) (keys : ThresholdKeys Party PK SK)
    (req : TSOracleReq Party M Commit) :
    StateT (TSOracleState Party M NonceSec Commit) ProbComp (TSOracleResp Commit Share) :=
  fun st =>
    match req with
    | .openPartySession i =>
        if i ∉ corrupt then do
          let np ← TS.commitGen
          let nextSt : TSOracleState Party M NonceSec Commit :=
            ⟨st.nextSid + 1, ⟨st.nextSid, ⟨i, np⟩⟩ :: st.openSessions, st.queriedMsgs⟩
          return (.opened st.nextSid np.pub, nextSt)
        else
          pure (.rejected, st)
    | .completePartySession i sid quorum msg commits =>
        if i ∉ corrupt ∧ i ∈ quorum ∧ TS.threshold ≤ quorum.card then
          match takeOpenSession sid st.openSessions with
          | none => pure (.rejected, st)
          | some (entry, remaining) =>
              if entry.party = i ∧ commits i = entry.nonce.pub then
                let sh := TS.partialSign keys.groupPk quorum commits msg i
                  entry.nonce.sec (keys.secShares i)
                let nextSt : TSOracleState Party M NonceSec Commit :=
                  ⟨st.nextSid, remaining, msg :: st.queriedMsgs⟩
                pure (.responded sh, nextSt)
              else
                pure (.rejected, st)
        else
          pure (.rejected, st)

/-- Parameterized static-corruption threshold forgery experiment accepting strict corruption cap
`corruptCap` (`corrupt.card < corruptCap`) with concurrent per-party two-phase rushing signing
sessions and unqueried-message freshness (`forgery.msg ∉ finalSt.queriedMsgs`). Abstaining with
`none` always scores `false`. -/
@[expose] def tsStaticUfCmaExperimentWithCap [DecidableEq Party] [DecidableEq M]
    [DecidableEq Commit] {τ : Type}
    (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig)
    (corruptCap : ℕ) (A : StaticForger Party PK SK M Commit Share Sig τ) : Experiment := do
  let choice ← A.corruptChoose
  let keys ← TS.keyGen
  let (forgery?, finalSt) ←
    ((A.forge choice.state keys.groupPk keys.verShares
        (corruptKeys choice.corrupt keys.secShares)).runState
      (TS.tsSignOracle choice.corrupt keys)).run (TSOracleState.empty Party M NonceSec Commit)
  return match forgery? with
    | none => false
    | some forgery =>
        decide (choice.corrupt.card < corruptCap) &&
        decide (forgery.msg ∉ finalSt.queriedMsgs) &&
        TS.verify keys.groupPk forgery.msg forgery.sig

/-- **Generic threshold corruption-cap guard**: any static forger whose supported Stage-1 corruption
choices all satisfy `corruptCap ≤ choice.corrupt.card` achieves exact advantage `0` in
`tsStaticUfCmaExperimentWithCap corruptCap`. -/
theorem tsStaticUfCmaExperimentWithCap_advantage_zero_of_cap_le [DecidableEq Party] [DecidableEq M]
    [DecidableEq Commit] {τ : Type}
    (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig)
    (corruptCap : ℕ) (A : StaticForger Party PK SK M Commit Share Sig τ)
    (hcap : ∀ choice ∈ (ProbComp.eval A.corruptChoose).support,
      corruptCap ≤ choice.corrupt.card) :
    Game.advantage (ProbComp.eval (TS.tsStaticUfCmaExperimentWithCap corruptCap A))
      (PMF.pure false) = 0 := by
  have heval :
      ProbComp.eval (TS.tsStaticUfCmaExperimentWithCap corruptCap A) = PMF.pure false := by
    simp only [tsStaticUfCmaExperimentWithCap, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun choice hchoice => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun out _ => ?_
    have hnotlt : ¬ choice.corrupt.card < corruptCap := Nat.not_lt.mpr (hcap choice hchoice)
    rcases out with ⟨_ | forgery, finalSt⟩ <;>
      simp only [hnotlt, decide_false, Bool.false_and, ProbComp.eval_pure]
  rw [heval, Game.advantage_self]

/-- Standard static-corruption `t`-of-`n` threshold unforgeability (`StaticTSUFCMA`) experiment
(`< t` static corruptions, per-party untrusted-coordinator signing oracle, unqueried-message
freshness). -/
abbrev tsStaticUfCmaExperiment [DecidableEq Party] [DecidableEq M] [DecidableEq Commit]
    {τ : Type} (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig)
    (A : StaticForger Party PK SK M Commit Share Sig τ) : Experiment :=
  TS.tsStaticUfCmaExperimentWithCap TS.threshold A

/-- Asymptotic static-corruption `t`-of-`n` threshold unforgeability (`StaticTSUFCMA`) against
`Admissible`.

Model boundaries: static corruptions only; `(Party, threshold)` is fixed per scheme and
`Admissible` is caller-supplied (requiring `∃ τ A, Admissible A`); the signing oracle is per-party
under an untrusted coordinator (IRTF RFC 9591, Sections 5.1-5.2 and 7.2); freshness is
unqueried-message (`forgery.msg ∉ finalSt.queriedMsgs`) rather than the threshold-quota
freshness of `Cslib.Crypto.Protocols.Threshold.Signature.ThresholdStaticEUFCMA`; adversaries may
abstain with `none` at degenerate indices; and any index with `(TS κ).threshold = 0` contributes
advantage `0` because `choice.corrupt.card < 0` is impossible (callers should enforce
`0 < (TS κ).threshold ≤ Fintype.card (Party κ)` for finite `Party κ`). -/
@[expose] def StaticTSUFCMA
    {Party PK SK M NonceSec Commit Share Sig : ℕ → Type}
    [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)] [∀ κ, DecidableEq (Commit κ)]
    (TS : (κ : ℕ) → ThresholdSignature (Party κ) (PK κ) (SK κ) (M κ)
      (NonceSec κ) (Commit κ) (Share κ) (Sig κ))
    (Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) →
        StaticForger (Party κ) (PK κ) (SK κ) (M κ) (Commit κ) (Share κ) (Sig κ) (τ κ)) →
      Prop) : Prop :=
  (∃ (τ : ℕ → Type) (A : (κ : ℕ) →
      StaticForger (Party κ) (PK κ) (SK κ) (M κ) (Commit κ) (Share κ) (Sig κ) (τ κ)),
    Admissible A) ∧
  ∀ {τ : ℕ → Type},
    Game.Indistinguishable
      (fun (A : (κ : ℕ) →
          StaticForger (Party κ) (PK κ) (SK κ) (M κ) (Commit κ) (Share κ) (Sig κ) (τ κ))
        κ => ProbComp.eval ((TS κ).tsStaticUfCmaExperiment (A κ)))
      (fun _ _ => PMF.pure false)
      Admissible

end ThresholdSignature

end Cslib.Crypto.Protocols.Signatures
