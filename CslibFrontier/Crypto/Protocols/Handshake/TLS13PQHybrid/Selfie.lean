/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Spec
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop

/-!
# Selfie Reflection Attack Counterexample and Identity-Bound Transcript Mitigation

Formalizes the Drucker–Gueron (2019) **Selfie** reflection vulnerability discussed in RFC 9846
(`tls13bis`, Appendix F.8, "External PSKs and Rerouting") and RFC 9257 §4.1 ("Shared PSKs")
(contrasted with RFC 9258 §5.1 import-time `ImportedIdentity` external-PSK diversification)
for TLS 1.3 external-PSK handshakes where an endpoint `selfId` acts as both client and server under
a shared group/pairwise symmetric PSK, together with a library-defined custom identity- and
role-bound transcript mitigation:

* **Defensive counterexample (`bindIdentity = false`)**: when `(clientId, serverId)` identity
  binding is omitted from the PSK handshake transcript, the trivial zero-secret reflection
  adversary `selfieReflectionMitm` routes `selfId`'s outgoing `ClientHello` (intended for a
  distinct peer `intendedPeer ≠ selfId`) back to `selfId`'s own server endpoint and forwards the
  resulting server flight back to `selfId`'s client. Because both endpoints hash the identical
  unbound transcript `CH ‖ SH`, they derive the same transcript-bound `Finished` key `fkS = fkC`,
  so the client accepts a self-connection with exact probability `1`
  (`selfieAttack_succeeds_prob_one`), and `selfieKeyEqDistinguisher` distinguishes the client's
  application traffic key from uniform given the reflected server key with exact advantage
  `1 - (Fintype.card K)⁻¹` (`selfieAttack_keySeparation_adv_eq`, `≥ 1 / 2` whenever
  `2 ≤ Fintype.card K`).
* **Custom identity-bound transcript fix (`bindIdentity = true`)**: binding ordered
  `(clientId, serverId)` into the raw transcript via the library-defined custom encoding
  `encodeRoleBoundContext` (from `Spec.lean`, inspired by RFC 9846 Appendix F.8 / RFC 9257 /
  RFC 9258, rather than RFC 9258 §5.1 import-time `ImportedIdentity` PSK diversification) ensures
  that for every `intendedPeer ≠ selfId` and every adversarial `declaredClient`, the server's
  encoded transcript bytes `(declaredClient, selfId, ...)` and client's encoded transcript bytes
  `(selfId, intendedPeer, ...)` are unconditionally distinct
  (`encodeBoundTranscript_ne_of_serverId_ne`). Consequently, any active reflection adversary `M`
  succeeds with probability at most the sum of `selfieToCRHF` collision probability, `selfieToFkPRF`
  2-query PRF advantage for transcript-dependent `deriveFinKey`, and 1-time `Finished` MAC forgery
  probability (`roleBoundPSK_selfie_prob_le`), and the passive reflection adversary succeeds with
  exact probability `0` whenever `hash` is collision-free on bound transcripts
  (`Set.InjOn S.hash (S.wire.boundTranscripts S.group)`) and `d ↦ S.mac (S.deriveFinKey psk d) d`
  is injective (`roleBoundPSK_selfieReflection_prob_zero_of_injOn`).

Strict-PPT and strict oracle-PPT efficiency certificates for `selfieToCRHF`, `selfieToFkPRF`,
`selfieToMACChoose`, and `selfieToMACGuess` live in
`CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Efficiency`.

## Scope

Fixed-parameter single-session PSK-only handshake core capturing the reflection mechanism discussed
in RFC 9846 Appendix F.8 (one honest client initiation by `selfId` targeting `intendedPeer` and one
server response by `selfId` sharing the same PSK):

* Models transcript-dependent `Finished`-key derivation `deriveFinKey : K → D → K` (mirroring
  TLS 1.3 `HKDF-Expand-Label(Derive-Secret(HS, "s hs traffic", th), "finished", "", HashLen)` so
  altered transcripts `thS ≠ thC` derive distinct finished keys `fkS` and `fkC`).
* Omits PSK binders, `EncryptedExtensions` (`EE`), `(EC)DHE`/PQ-KEM key exchange (recording
  `group : HybridNamedGroup` only as a domain separator in `RoleBoundContext`), client `Finished`,
  multi-session concurrent oracles, and AEAD record-layer encryption.
* Uses the library-defined custom `encodeRoleBoundContext` transcript-binding encoding for
  `bindIdentity = true` rather than RFC 9258 §5.1 import-time `ImportedIdentity` PSK
  diversification.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKClientHello`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKServerHello`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKServerFlight`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKWireFormat`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme`: PSK handshake messages and
  scheme interface with toggleable `bindIdentity : Bool` and transcript-dependent `deriveFinKey`.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.SelfieMitm`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.selfieReflectionMitm`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.selfieKeyEqDistinguisher`: active reflection
  adversary class and concrete zero-secret Selfie reflection attacker.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieActiveExperiment`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieKeySepExperiment`:
  reflection acceptance and key-separation security games.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieToCRHF`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieToFkPRF`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieToMACChoose`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieToMACGuess`: explicit
  reductions for the identity-bound anti-reflection bound.

## Main results

* `PSKHandshakeScheme.selfieAttack_succeeds_prob_one`: exact probability `1` Selfie reflection
  attack when identity binding is omitted.
* `PSKHandshakeScheme.selfieAttack_keySeparation_adv_eq`, `selfieAttack_keySeparation_adv_ge_half`:
  exact `1 - (Fintype.card K)⁻¹` (and `≥ 1 / 2`) key-separation break under reflection.
* `PSKHandshakeScheme.roleBoundPSK_reflection_dichotomy`: deterministic anti-reflection dichotomy
  under `bindIdentity = true` for `intendedPeer ≠ selfId`.
* `PSKHandshakeScheme.roleBoundPSK_selfie_prob_le`: active computational anti-reflection bound
  reducing to CRHF, 2-query `deriveFinKey` PRF, and 1-time `Finished` MAC.
* `PSKHandshakeScheme.roleBoundPSK_selfieReflection_prob_zero_of_injOn`: zero reflection
  probability against `selfieReflectionMitm` when `hash` is injective on `boundTranscripts` and
  `d ↦ S.mac (S.deriveFinKey psk d) d` is injective.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4, 6.1, and 8.1 (underlying PRF, MAC, and CRHF
  primitives).
* Standards with verified section locators cited above:
  E. Rescorla, *The Transport Layer Security (TLS) Protocol Version 1.3*, RFC 8446 (2018) and
  RFC 9846 (`tls13bis`), Appendix F.8 ("External PSKs and Rerouting"); R. Housley, J. Hoyland,
  M. Sethi, C. A. Wood, *Guidance for External Pre-Shared Key (PSK) Usage in TLS*, RFC 9257,
  Section 4.1 ("Shared PSKs"), and *Importing External Pre-Shared Keys (PSKs) for TLS 1.3*,
  RFC 9258, Section 5.1 ("External PSK Diversification" / `ImportedIdentity`).
* Background attack paper (primary-source section locators not verified in this file):
  N. Drucker and S. Gueron, *Selfie: reflections on TLS 1.3 with PSK*, J. Cryptology 34(3):27,
  2021 (IACR ePrint 2019/347).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake Cslib.Probability
open scoped NNReal

/-! ### 1. PSK Handshake Messages, Transcript Framing, and Scheme -/

/-- Minimal TLS 1.3 PSK `ClientHello` carrying the client random nonce. -/
structure PSKClientHello (R : Type) where
  /-- Client random nonce. -/
  clientRandom : R
  deriving DecidableEq, Repr

/-- Minimal TLS 1.3 PSK `ServerHello` carrying the server random nonce. -/
structure PSKServerHello (R : Type) where
  /-- Server random nonce. -/
  serverRandom : R
  deriving DecidableEq, Repr

/-- Minimal TLS 1.3 PSK server flight `(SH, Finished)`. -/
structure PSKServerFlight (R K : Type) where
  /-- Server hello message. -/
  sh : PSKServerHello R
  /-- Server `Finished` MAC tag over the handshake transcript hash. -/
  finished : K
  deriving DecidableEq, Repr

/-- Injective, length-bounded byte serializers for PSK identities and random nonces. -/
structure PSKWireFormat (Id R : Type) where
  /-- Serialize endpoint identity to bytes (`< 65536` bytes for 2-byte `RoleBoundContext`
  framing). -/
  encodeId : Id → List Byte
  /-- Serialize handshake nonce to bytes (`< 16384` bytes so framed `CH ‖ SH` fits in `uint16`). -/
  encodeRandom : R → List Byte
  /-- Injectivity of `encodeId`. -/
  encodeId_injective : Function.Injective encodeId
  /-- Injectivity of `encodeRandom`. -/
  encodeRandom_injective : Function.Injective encodeRandom
  /-- 16-bit length bound on serialized identities. -/
  encodeId_lt : ∀ i, (encodeId i).length < 256 ^ 2
  /-- Bound ensuring framed `CH ‖ SH` fits inside 16-bit `RoleBoundContext` transcript framing. -/
  encodeRandom_lt : ∀ r, (encodeRandom r).length < 16384

namespace PSKWireFormat

variable {Id R : Type} (W : PSKWireFormat Id R)

/-- Unbound RFC 8446 framed bytes of `CH ‖ SH` (omitting client/server identities). -/
@[expose] def encodeUnboundTranscript (ch : PSKClientHello R) (sh : PSKServerHello R) :
    List Byte :=
  frameHandshakeMessageBytes .clientHello (W.encodeRandom ch.clientRandom) ++
    frameHandshakeMessageBytes .serverHello (W.encodeRandom sh.serverRandom)

/-- Framed `CH ‖ SH` has length strictly below `65536`, so it fits inside `RoleBoundContext`. -/
theorem length_encodeUnboundTranscript_lt (ch : PSKClientHello R) (sh : PSKServerHello R) :
    (W.encodeUnboundTranscript ch sh).length < 256 ^ 2 := by
  have hlen (ty : TLS13HandshakeType) {b : List Byte} (hb : b.length < 16384) :
      (frameHandshakeMessageBytes ty b).length = b.length + 4 := by
    obtain ⟨lenB, hlenB⟩ := Option.isSome_iff_exists.mp
      ((i2osp_isSome_iff (len := 3) (n := b.length)).mpr (by omega))
    simp only [frameHandshakeMessageBytes, frameHandshakeMessage, hlenB, Option.map_some,
      Option.getD_some, List.length_cons, List.length_append, i2osp_length hlenB]
    omega
  have h1 := W.encodeRandom_lt ch.clientRandom
  have h2 := W.encodeRandom_lt sh.serverRandom
  simp only [encodeUnboundTranscript, List.length_append, hlen _ h1, hlen _ h2]
  omega

/-- Library-defined custom identity- and role-bound transcript encoding inspired by RFC 9846
Appendix F.8 / RFC 9257 / RFC 9258 (not an RFC wire format): places ordered
`(clientId, serverId, .server, group, CH ‖ SH)` into `encodeRoleBoundContext`, passing the raw
framed `CH ‖ SH` bytes into `RoleBoundContext.transcript`. -/
@[expose] def encodeBoundTranscript (group : HybridNamedGroup) (clientId serverId : Id)
    (ch : PSKClientHello R) (sh : PSKServerHello R) : List Byte :=
  (encodeRoleBoundContext
    ⟨W.encodeId clientId, W.encodeId serverId, .server, group,
      W.encodeUnboundTranscript ch sh⟩).getD []

/-- `encodeRoleBoundContext` always succeeds on `W.encodeId` and `W.encodeUnboundTranscript`. -/
theorem encodeRoleBoundContext_eq_some_bound (group : HybridNamedGroup) (clientId serverId : Id)
    (ch : PSKClientHello R) (sh : PSKServerHello R) :
    encodeRoleBoundContext
        ⟨W.encodeId clientId, W.encodeId serverId, .server, group,
          W.encodeUnboundTranscript ch sh⟩ =
      some (W.encodeBoundTranscript group clientId serverId ch sh) := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp <|
    (encodeRoleBoundContext_isSome_iff
      ⟨W.encodeId clientId, W.encodeId serverId, .server, group,
        W.encodeUnboundTranscript ch sh⟩).mpr
      ⟨W.encodeId_lt clientId, W.encodeId_lt serverId, W.length_encodeUnboundTranscript_lt ch sh⟩
  simp only [encodeBoundTranscript, hbs, Option.getD_some]

/-- Set of all library-defined identity-bound transcript byte strings produced by `W` for `group`.
-/
@[expose] def boundTranscripts (group : HybridNamedGroup) : Set (List Byte) :=
  { b | ∃ c s ch sh, b = W.encodeBoundTranscript group c s ch sh }

/-- Distinct server identities unconditionally separate `encodeBoundTranscript`, regardless of
`declaredClient`, `ch`, `ch'`, `sh`, or `shC`. -/
theorem encodeBoundTranscript_ne_of_serverId_ne {group : HybridNamedGroup}
    {c₁ s₁ c₂ s₂ : Id} {ch₁ ch₂ : PSKClientHello R} {sh₁ sh₂ : PSKServerHello R}
    (hne : s₁ ≠ s₂) :
    W.encodeBoundTranscript group c₁ s₁ ch₁ sh₁ ≠
      W.encodeBoundTranscript group c₂ s₂ ch₂ sh₂ := fun heq =>
  hne <| W.encodeId_injective <| congrArg RoleBoundContext.serverId <|
    encodeRoleBoundContext_injective (W.encodeRoleBoundContext_eq_some_bound group c₁ s₁ ch₁ sh₁)
      (heq ▸ W.encodeRoleBoundContext_eq_some_bound group c₂ s₂ ch₂ sh₂)

end PSKWireFormat

/-- Fixed-parameter TLS 1.3 PSK-only handshake core for analyzing the Selfie reflection attack
(`bindIdentity = false`) and its library-defined custom role/identity-bound transcript mitigation
(`bindIdentity = true`). -/
structure PSKHandshakeScheme (Id R K D : Type) where
  /-- Hybrid named group identifier recorded as a domain separator in `RoleBoundContext` (no
  `(EC)DHE` or PQ-KEM exchange is modeled in this PSK-only core). -/
  group : HybridNamedGroup
  /-- Derive the `Finished` MAC key from the shared PSK and handshake transcript digest
  (mirroring TLS 1.3 `HKDF-Expand-Label(Derive-Secret(HS, "s hs traffic", th), "finished", "",
  HashLen)` so distinct transcripts yield distinct finished keys). -/
  deriveFinKey : K → D → K
  /-- Derive the application traffic key from the shared PSK and handshake transcript digest. -/
  deriveAppKey : K → D → K
  /-- `Finished` MAC (`HMAC(finished_key, th)`). -/
  mac : K → D → K
  /-- Transcript hash function `H`. -/
  hash : List Byte → D
  /-- Wire-format serializers for identities and nonces. -/
  wire : PSKWireFormat Id R

/-- Phase-1 output of a `SelfieMitm` adversary: claimed client identity, forwarded `ClientHello`,
and saved state. -/
structure SelfiePhase1Out (Id R St₁ : Type) where
  /-- Claimed client identity delivered to `selfId`'s server endpoint. -/
  declaredClient : Id
  /-- Forwarded or modified `ClientHello`. -/
  ch' : PSKClientHello R
  /-- Saved adversary state passed to `phase2`. -/
  state : St₁
  deriving DecidableEq

/-- Two-phase active MITM adversary against a self-capable PSK node `selfId`: intercepts `selfId`'s
client `ClientHello`, chooses `(declaredClient, ch')` for `selfId`'s server endpoint, and delivers
a candidate `flightC` back to `selfId`'s client endpoint. -/
structure SelfieMitm (Id R K St₁ : Type) where
  /-- Phase 1: given client's `ch`, produce `SelfiePhase1Out` for `selfId`'s server endpoint. -/
  phase1 : PSKClientHello R → ProbComp (SelfiePhase1Out Id R St₁)
  /-- Phase 2: given `St₁` and server flight, deliver candidate `flightC` to client. -/
  phase2 : St₁ → PSKServerFlight R K → ProbComp (PSKServerFlight R K)

/-- Canonical zero-secret **Selfie reflection adversary**: reflects `selfId`'s own `ClientHello`
straight back to `selfId`'s server endpoint and forwards the server flight straight back to
`selfId`'s client. -/
@[expose] def selfieReflectionMitm {Id R K : Type} (selfId : Id) : SelfieMitm Id R K Unit where
  phase1 ch := pure ⟨selfId, ch, ()⟩
  phase2 _ flightS := pure flightS

/-- Key-equality distinguisher checking whether the challenge client key equals the reflected
server session key. -/
@[expose] def selfieKeyEqDistinguisher {K : Type} [DecidableEq K] (appKeyS kChal : K) :
    ProbComp Bool :=
  pure (decide (appKeyS = kChal))

namespace PSKHandshakeScheme

variable {Id R K D St₁ : Type} (S : PSKHandshakeScheme Id R K D)

/-- Encoded handshake transcript bytes under mode `bindIdentity`. -/
@[expose] def encodeTranscript (bindIdentity : Bool) (clientId serverId : Id)
    (ch : PSKClientHello R) (sh : PSKServerHello R) : List Byte :=
  if bindIdentity then
    S.wire.encodeBoundTranscript S.group clientId serverId ch sh
  else
    S.wire.encodeUnboundTranscript ch sh

/-- Transcript digest under mode `bindIdentity`. -/
@[expose] def transcriptHash (bindIdentity : Bool) (clientId serverId : Id)
    (ch : PSKClientHello R) (sh : PSKServerHello R) : D :=
  S.hash (S.encodeTranscript bindIdentity clientId serverId ch sh)

/-! ### 2. Selfie Reflection Games and Defensive Counterexample Theorems -/

section Games

variable [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]

/-- Active Selfie reflection acceptance experiment: node `selfId` initiates a client handshake
intending to authenticate `intendedPeer`, while `M` interacts only with `selfId`'s own server
endpoint sharing the same symmetric PSK. Each endpoint derives its `Finished` key from `(psk, th)`
for its own transcript digest (`thS` vs `thC`). `M` wins if `selfId`'s client accepts `flightC`. -/
@[expose] noncomputable def selfieActiveExperiment (bindIdentity : Bool)
    (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁) : Experiment := do
  let psk ← $ᵗ K
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : PSKClientHello R := ⟨rC⟩
  let out₁ ← M.phase1 ch
  let shS : PSKServerHello R := ⟨rS⟩
  let thS := S.transcriptHash bindIdentity out₁.declaredClient selfId out₁.ch' shS
  let fkS := S.deriveFinKey psk thS
  let flightS : PSKServerFlight R K := ⟨shS, S.mac fkS thS⟩
  let flightC ← M.phase2 out₁.state flightS
  let thC := S.transcriptHash bindIdentity selfId intendedPeer ch flightC.sh
  let fkC := S.deriveFinKey psk thC
  return decide (flightC.finished = S.mac fkC thC)

/-- Selfie key-separation experiment: runs the reflected handshake; when `selfId`'s client accepts,
hands the distinguisher `D` both `selfId`'s server-derived application key `appKeyS` and either
the client's application key `appKeyC` (`ideal = false`) or an independent uniform key
(`ideal = true`). Returns `false` if the client rejects. -/
@[expose] noncomputable def selfieKeySepExperiment (bindIdentity : Bool)
    (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁)
    (D : K → K → ProbComp Bool) (ideal : Bool) : Experiment := do
  let psk ← $ᵗ K
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : PSKClientHello R := ⟨rC⟩
  let out₁ ← M.phase1 ch
  let shS : PSKServerHello R := ⟨rS⟩
  let thS := S.transcriptHash bindIdentity out₁.declaredClient selfId out₁.ch' shS
  let fkS := S.deriveFinKey psk thS
  let flightS : PSKServerFlight R K := ⟨shS, S.mac fkS thS⟩
  let flightC ← M.phase2 out₁.state flightS
  let thC := S.transcriptHash bindIdentity selfId intendedPeer ch flightC.sh
  let fkC := S.deriveFinKey psk thC
  if flightC.finished = S.mac fkC thC then
    let appKeyS := S.deriveAppKey psk thS
    if ideal then
      let kRand ← $ᵗ K
      D appKeyS kRand
    else
      D appKeyS (S.deriveAppKey psk thC)
  else
    return false

/-- **Defensive Counterexample Theorem 1 (`selfieAttack_succeeds_prob_one`)**: when identity
binding is omitted (`bindIdentity = false`), `selfieReflectionMitm selfId` forces `selfId`
(initiating toward any peer `intendedPeer`, including `intendedPeer ≠ selfId`) to accept a
reflected session with itself with exact probability `1`. -/
theorem selfieAttack_succeeds_prob_one (selfId intendedPeer : Id) :
    Experiment.succProbability
      (S.selfieActiveExperiment false selfId intendedPeer (selfieReflectionMitm selfId)) = 1 := by
  simp [Experiment.succProbability, Game.succProbability, selfieActiveExperiment,
    selfieReflectionMitm, transcriptHash, encodeTranscript, ProbComp.eval_bind, PMF.bind_const]

/-- **Defensive Counterexample Theorem 2 (`selfieAttack_keySeparation_adv_eq`)**: when identity
binding is omitted (`bindIdentity = false`), `selfieReflectionMitm selfId` paired with
`selfieKeyEqDistinguisher` breaks key separation between the reflected client and server sessions
with exact advantage `1 - (Fintype.card K)⁻¹`. -/
theorem selfieAttack_keySeparation_adv_eq (selfId intendedPeer : Id) :
    Experiment.advantage
      (S.selfieKeySepExperiment false selfId intendedPeer
        (selfieReflectionMitm selfId) selfieKeyEqDistinguisher false)
      (S.selfieKeySepExperiment false selfId intendedPeer
        (selfieReflectionMitm selfId) selfieKeyEqDistinguisher true) =
      1 - (Fintype.card K : ℝ≥0)⁻¹ := by
  have hReal : ProbComp.eval
      (S.selfieKeySepExperiment false selfId intendedPeer
        (selfieReflectionMitm selfId) selfieKeyEqDistinguisher false) = PMF.pure true := by
    simp [selfieKeySepExperiment, selfieReflectionMitm, selfieKeyEqDistinguisher,
      transcriptHash, encodeTranscript, ProbComp.eval_bind, PMF.map, Function.comp_def,
      PMF.bind_const]
  have hIdeal : (ProbComp.eval
      (S.selfieKeySepExperiment false selfId intendedPeer
        (selfieReflectionMitm selfId) selfieKeyEqDistinguisher true)) true =
      (Fintype.card K : ENNReal)⁻¹ := by
    simp [selfieKeySepExperiment, selfieReflectionMitm, selfieKeyEqDistinguisher,
      transcriptHash, encodeTranscript, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_apply, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := K)))
        (ENNReal.natCast_ne_top _),
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := R)))
        (ENNReal.natCast_ne_top _)]
  rw [Experiment.advantage, hReal, Game.advantage_pure_true_left, Game.failProbability_eq,
    Game.succProbability, hIdeal, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Whenever `2 ≤ Fintype.card K`, the Selfie reflection key-separation advantage is at least
`1 / 2`. -/
theorem selfieAttack_keySeparation_adv_ge_half (selfId intendedPeer : Id)
    (hcard : 2 ≤ Fintype.card K) :
    (1 / 2 : ℝ≥0) ≤ Experiment.advantage
      (S.selfieKeySepExperiment false selfId intendedPeer
        (selfieReflectionMitm selfId) selfieKeyEqDistinguisher false)
      (S.selfieKeySepExperiment false selfId intendedPeer
        (selfieReflectionMitm selfId) selfieKeyEqDistinguisher true) := by
  rw [S.selfieAttack_keySeparation_adv_eq selfId intendedPeer]
  have h2 : (2 : ℝ≥0) ≤ (Fintype.card K : ℝ≥0) := by exact_mod_cast hcard
  exact le_tsub_of_add_le_left
    ((add_le_add_left (by simpa only [one_div] using inv_anti₀ (by norm_num) h2) _).trans_eq
      (by norm_num))

end Games

/-! ### 3. Custom Identity-Bound Anti-Reflection Dichotomy and Security Reduction -/

/-- **Deterministic anti-reflection dichotomy (`roleBoundPSK_reflection_dichotomy`)**: under
custom identity-bound transcripts (`bindIdentity = true`) with `intendedPeer ≠ selfId`, whenever
`selfId`'s client accepts `flightC` under client finished key `fk` against `selfId`'s server
endpoint, either `S.hash` collides on the unconditionally distinct encoded contexts, or
`flightC.finished` is a valid `Finished` MAC tag under `fk` on a digest `thC ≠ thS`. -/
theorem roleBoundPSK_reflection_dichotomy {selfId intendedPeer declaredClient : Id}
    {ch ch' : PSKClientHello R} {shS : PSKServerHello R} {flightC : PSKServerFlight R K} {fk : K}
    (hne : intendedPeer ≠ selfId)
    (hacc : flightC.finished = S.mac fk (S.transcriptHash true selfId intendedPeer ch flightC.sh)) :
    (S.encodeTranscript true selfId intendedPeer ch flightC.sh ≠
        S.encodeTranscript true declaredClient selfId ch' shS ∧
      S.transcriptHash true selfId intendedPeer ch flightC.sh =
        S.transcriptHash true declaredClient selfId ch' shS) ∨
    (S.transcriptHash true selfId intendedPeer ch flightC.sh ≠
        S.transcriptHash true declaredClient selfId ch' shS ∧
      flightC.finished = S.mac fk (S.transcriptHash true selfId intendedPeer ch flightC.sh)) := by
  by_cases hh : S.transcriptHash true selfId intendedPeer ch flightC.sh =
      S.transcriptHash true declaredClient selfId ch' shS
  · exact Or.inl ⟨S.wire.encodeBoundTranscript_ne_of_serverId_ne hne, hh⟩
  · exact Or.inr ⟨hh, hacc⟩

section Reductions

variable [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq D]

/-- Collision-finding experiment for `S.hash`. -/
@[expose] def selfieCollisionExperiment (finder : ProbComp (List Byte × List Byte)) :
    Experiment := do
  let pair ← finder
  return decide (pair.1 ≠ pair.2 ∧ S.hash pair.1 = S.hash pair.2)

/-- **CRHF collision finder (`selfieToCRHF`)**: runs `M` under `bindIdentity = true` and outputs
the client and server identity-bound encoded transcripts. -/
@[expose] noncomputable def selfieToCRHF (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁) :
    ProbComp (List Byte × List Byte) := do
  let psk ← $ᵗ K
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : PSKClientHello R := ⟨rC⟩
  let out₁ ← M.phase1 ch
  let shS : PSKServerHello R := ⟨rS⟩
  let bS := S.encodeTranscript true out₁.declaredClient selfId out₁.ch' shS
  let thS := S.hash bS
  let flightS : PSKServerFlight R K := ⟨shS, S.mac (S.deriveFinKey psk thS) thS⟩
  let flightC ← M.phase2 out₁.state flightS
  let bC := S.encodeTranscript true selfId intendedPeer ch flightC.sh
  return (bC, bS)

/-- **Finished-key 2-query PRF reduction (`selfieToFkPRF`)**: queries the `D → K` finished-key
oracle at `thS` to form `flightS`, runs `M.phase2`, then queries at `thC` and checks whether `M`
produces a valid `Finished` tag on a distinct digest `thC ≠ thS`. -/
@[expose] noncomputable def selfieToFkPRF (selfId intendedPeer : Id)
    (M : SelfieMitm Id R K St₁) : ProbOracleComp (fun _ : D => K) Bool := do
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let ch : PSKClientHello R := ⟨rC⟩
  let out₁ ← ProbOracleComp.sample (M.phase1 ch)
  let shS : PSKServerHello R := ⟨rS⟩
  let thS := S.transcriptHash true out₁.declaredClient selfId out₁.ch' shS
  let fkS ← ProbOracleComp.query thS
  let flightS : PSKServerFlight R K := ⟨shS, S.mac fkS thS⟩
  let flightC ← ProbOracleComp.sample (M.phase2 out₁.state flightS)
  let thC := S.transcriptHash true selfId intendedPeer ch flightC.sh
  let fkC ← ProbOracleComp.query thC
  return decide (thC ≠ thS ∧ flightC.finished = S.mac fkC thC)

/-- Saved state between the `choose` and `guess` stages of `oneTimeForgeExperiment` for
anti-reflection `Finished` MAC unforgeability: candidate client digest and tag produced against an
independent server `Finished` key. -/
structure SelfieMACState (D K : Type) where
  /-- Client's identity-bound transcript digest `thC`. -/
  thC : D
  /-- Candidate `Finished` MAC tag delivered by `M` to the client. -/
  finished : K
  deriving DecidableEq

/-- **One-time `Finished` MAC reduction (choose stage)**: runs `M` with an independent uniform
server finished key `fkS`, submits `thS` as the single queried message, and saves
`(thC, flightC.finished)` in `SelfieMACState`. -/
@[expose] noncomputable def selfieToMACChoose (selfId intendedPeer : Id)
    (M : SelfieMitm Id R K St₁) : ProbComp (D × SelfieMACState D K) := do
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : PSKClientHello R := ⟨rC⟩
  let out₁ ← M.phase1 ch
  let shS : PSKServerHello R := ⟨rS⟩
  let thS := S.transcriptHash true out₁.declaredClient selfId out₁.ch' shS
  let fkS ← $ᵗ K
  let flightS : PSKServerFlight R K := ⟨shS, S.mac fkS thS⟩
  let flightC ← M.phase2 out₁.state flightS
  let thC := S.transcriptHash true selfId intendedPeer ch flightC.sh
  return (thS, ⟨thC, flightC.finished⟩)

/-- **One-time `Finished` MAC reduction (guess stage)**: outputs the saved candidate
`(st.thC, st.finished)` without using the oracle tag on `thS`. -/
@[expose] def selfieToMACGuess (st : SelfieMACState D K) (_fin : K) : ProbComp (D × K) :=
  pure (st.thC, st.finished)

/-- **Custom Identity-Bound Active Anti-Reflection Security Bound (`roleBoundPSK_selfie_prob_le`)**:
under the library-defined identity-bound transcript encoding (`bindIdentity = true`) with
`intendedPeer ≠ selfId`, every active adversary `M` attempting to reflect `selfId`'s handshake back
to `selfId` succeeds with probability bounded in `ℝ≥0` by `S.hash` collision probability, 2-query
`deriveFinKey` PRF advantage, and 1-time `Finished` MAC forgery probability. -/
theorem roleBoundPSK_selfie_prob_le [Fintype D] {selfId intendedPeer : Id}
    (hne : intendedPeer ≠ selfId) (M : SelfieMitm Id R K St₁) :
    Experiment.succProbability (S.selfieActiveExperiment true selfId intendedPeer M) ≤
      Experiment.succProbability
        (S.selfieCollisionExperiment (S.selfieToCRHF selfId intendedPeer M)) +
      PRF.advantage S.deriveFinKey (S.selfieToFkPRF selfId intendedPeer M) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (S.selfieToMACChoose selfId intendedPeer M) selfieToMACGuess) := by
  have hSplit : Experiment.succProbability (S.selfieActiveExperiment true selfId intendedPeer M) ≤
      Experiment.succProbability
        (S.selfieCollisionExperiment (S.selfieToCRHF selfId intendedPeer M)) +
      Experiment.succProbability
        (PRF.realExperiment S.deriveFinKey (S.selfieToFkPRF selfId intendedPeer M)) := by
    simp only [Experiment.succProbability, selfieActiveExperiment, selfieCollisionExperiment,
      selfieToCRHF, PRF.realExperiment, selfieToFkPRF, transcriptHash, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
    refine Game.succProbability_bind_le_add_on_support _ fun psk _ =>
      Game.succProbability_bind_le_add_on_support _ fun rC _ =>
      Game.succProbability_bind_le_add_on_support _ fun rS _ =>
      Game.succProbability_bind_le_add_on_support _ fun out₁ _ =>
      Game.succProbability_bind_le_add_on_support _ fun fl _ => ?_
    by_cases hacc : fl.finished = S.mac
        (S.deriveFinKey psk (S.hash (S.encodeTranscript true selfId intendedPeer ⟨rC⟩ fl.sh)))
        (S.hash (S.encodeTranscript true selfId intendedPeer ⟨rC⟩ fl.sh))
    · rcases S.roleBoundPSK_reflection_dichotomy
          (declaredClient := out₁.declaredClient) (ch' := out₁.ch') (shS := ⟨rS⟩) hne hacc with
        ⟨hb, hh⟩ | ⟨hh, _⟩
      · simp [Game.succProbability, hacc, hb, show S.hash _ = S.hash _ from hh]
      · simp [Game.succProbability, hacc, show S.hash _ ≠ S.hash _ from hh]
    · simp [Game.succProbability, hacc]
  have hIdeal : ProbComp.eval (PRF.idealExperiment (S.selfieToFkPRF selfId intendedPeer M)) =
      ProbComp.eval (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
        (fun fk d tag => decide (tag = S.mac fk d))
        (S.selfieToMACChoose selfId intendedPeer M) selfieToMACGuess) := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    simp only [selfieToFkPRF, oneTimeForgeExperiment, selfieToMACChoose, selfieToMACGuess,
      freshPair, List.mem_singleton, Prod.mk.injEq, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      memoize, List.lookup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      pmf_norm]
    symm
    refine (PMF.bind_comm ..).trans <| congrArg _ <| funext fun rC =>
      (PMF.bind_comm ..).trans <| congrArg _ <| funext fun rS =>
        (PMF.bind_comm ..).trans <| congrArg _ <| funext fun out₁ =>
          (PMF.bind_comm ..).trans <| congrArg _ <| funext fun fkS =>
            (PMF.bind_comm ..).trans <| congrArg _ <| funext fun fl => ?_
    by_cases hth : S.transcriptHash true selfId intendedPeer ⟨rC⟩ fl.sh =
        S.transcriptHash true out₁.declaredClient selfId out₁.ch' ⟨rS⟩
    · simp [hth, PMF.bind_const]
    · simp only [beq_eq_false_iff_ne.mpr hth, pmf_norm]
      exact congrArg _ (funext fun _ => congrArg PMF.pure (by grind))
  refine hSplit.trans ?_
  rw [add_assoc]
  gcongr
  rw [Experiment.succProbability, Experiment.succProbability, ← hIdeal, add_comm]
  exact Game.succProbability_le_add_of_advantage_le le_rfl

omit [DecidableEq D] in
/-- **Unconditional zero reflection probability against `selfieReflectionMitm`**: when `S.hash` is
injective on `S.wire.boundTranscripts S.group` (no hash collisions among identity-bound
transcripts), `d ↦ S.mac (S.deriveFinKey psk d) d` is injective for every `psk`, and
`intendedPeer ≠ selfId`, enabling custom identity binding reduces `selfieReflectionMitm`'s
acceptance probability from `1` to exactly `0`. -/
theorem roleBoundPSK_selfieReflection_prob_zero_of_injOn {selfId intendedPeer : Id}
    (hne : intendedPeer ≠ selfId)
    (hHash : Set.InjOn S.hash (S.wire.boundTranscripts S.group))
    (hTag : ∀ psk, Function.Injective fun d => S.mac (S.deriveFinKey psk d) d) :
    Experiment.succProbability
      (S.selfieActiveExperiment true selfId intendedPeer (selfieReflectionMitm selfId)) = 0 := by
  have hFalse (psk : K) (rC rS : R) :
      S.mac (S.deriveFinKey psk (S.transcriptHash true selfId selfId ⟨rC⟩ ⟨rS⟩))
          (S.transcriptHash true selfId selfId ⟨rC⟩ ⟨rS⟩) ≠
        S.mac (S.deriveFinKey psk (S.transcriptHash true selfId intendedPeer ⟨rC⟩ ⟨rS⟩))
          (S.transcriptHash true selfId intendedPeer ⟨rC⟩ ⟨rS⟩) :=
    fun heq => S.wire.encodeBoundTranscript_ne_of_serverId_ne hne.symm <|
      hHash ⟨selfId, selfId, ⟨rC⟩, ⟨rS⟩, rfl⟩ ⟨selfId, intendedPeer, ⟨rC⟩, ⟨rS⟩, rfl⟩
        (hTag psk heq)
  simp [Experiment.succProbability, Game.succProbability, selfieActiveExperiment,
    selfieReflectionMitm, hFalse, ProbComp.eval_bind, PMF.bind_const]

end Reductions

end PSKHandshakeScheme

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
