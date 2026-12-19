/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Spec
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# RFC 9846 (`tls13bis`) Selfie Reflection Attack Counterexample and Identity-Bound Fix

Formalizes the Drucker–Gueron (2019) **Selfie** reflection vulnerability documented in RFC 9846
(`tls13bis`, Appendix F.8, locator not verified) and RFC 9257 / RFC 9258 (locator not verified)
for TLS 1.3 external-PSK handshakes where an endpoint `selfId` acts as both client and server under
a shared group/pairwise symmetric PSK, together with the identity/role-bound transcript fix:

* **Defensive counterexample (`bindIdentity = false`)**: when `(clientId, serverId)` identity
  binding is omitted from the PSK handshake transcript, the trivial zero-secret reflection
  adversary `selfieReflectionMitm` routes `selfId`'s outgoing `ClientHello` (intended for a
  distinct peer `intendedPeer ≠ selfId`) back to `selfId`'s own server endpoint and forwards the
  resulting server flight back to `selfId`'s client. The client accepts a self-connection with
  exact probability `1` (`selfieAttack_succeeds_prob_one`), and `selfieKeyEqDistinguisher`
  distinguishes the client's application traffic key from uniform given the reflected server key
  with exact advantage `1 - (Fintype.card K)⁻¹` (`selfieAttack_keySeparation_adv_eq`, `≥ 1 / 2`
  whenever `2 ≤ Fintype.card K`).
* **RFC 9846 / RFC 9257 / RFC 9258 identity-bound fix (`bindIdentity = true`)**: binding ordered
  `(clientId, serverId)` into the transcript via `encodeRoleBoundContext` (from `Spec.lean`) ensures
  that for every `intendedPeer ≠ selfId` and every adversarial `declaredClient`, the server's
  encoded transcript bytes `(declaredClient, selfId, ...)` and client's encoded transcript bytes
  `(selfId, intendedPeer, ...)` are unconditionally distinct (`encodeBoundTranscript_ne_of_ne`).
  Consequently, any active reflection adversary `M` succeeds with probability at most the sum of
  `selfieToCRHF` collision probability, `selfieToFkKDF` key-derivation advantage, and 1-time
  `Finished` MAC forgery probability (`roleBoundPSK_selfie_prob_le`), and the passive reflection
  adversary succeeds with exact probability `0` whenever `hash` is collision-free on bound
  transcripts (`Set.InjOn S.hash (S.wire.boundTranscripts S.group)`) and `mac fk` is injective
  (`roleBoundPSK_selfieReflection_prob_zero_of_injOn`).

Strict-PPT efficiency certificates for `selfieToCRHF`, `selfieToFkKDF`, `selfieToMACChoose`, and
`selfieToMACGuess` live in `CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Efficiency`.

## Scope

Fixed-parameter single-session PSK handshake core capturing the exact reflection mechanism of
RFC 9846 Appendix F.8 (one honest client initiation by `selfId` targeting `intendedPeer` and one
server response by `selfId` sharing the same PSK), without multi-session concurrent oracles or
AEAD record-layer encryption.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKClientHello`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKServerHello`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKServerFlight`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKWireFormat`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme`: PSK handshake messages and
  scheme interface with toggleable `bindIdentity : Bool`.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.SelfieMitm`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.selfieReflectionMitm`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.selfieKeyEqDistinguisher`: active reflection
  adversary class and concrete zero-secret Selfie reflection attacker.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieActiveExperiment`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieKeySepExperiment`:
  reflection acceptance and key-separation security games.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieToCRHF`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.PSKHandshakeScheme.selfieToFkKDF`,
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
  reducing to CRHF, KDF, and 1-time `Finished` MAC.
* `PSKHandshakeScheme.roleBoundPSK_selfieReflection_prob_zero_of_injOn`: zero reflection
  probability against `selfieReflectionMitm` when `hash` is injective on `boundTranscripts` and
  `mac fk` is injective.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 6.1, 7.6, 8.1, and 11.5 (underlying MAC, CRHF, and KDF
  primitives).
* Background standards and attack paper (primary-source section locators not verified in this file):
  N. Drucker and S. Gueron, *Selfie: reflections on TLS 1.3 with PSK*, J. Cryptology 34(3):27,
  2021 (IACR ePrint 2019/347); E. Rescorla, *The Transport Layer Security (TLS) Protocol Version
  1.3*, RFC 9846 (`tls13bis`, Appendix F.8); R. Housley, J. Hoyland, M. Sethi, C. A. Wood,
  RFC 9257 and RFC 9258.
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

private theorem length_frameHandshakeMessageBytes_lt {ty : TLS13HandshakeType} {body : List Byte}
    (h : body.length < 16384) :
    (frameHandshakeMessageBytes ty body).length = body.length + 4 := by
  have h24 : body.length < 256 ^ 3 := lt_trans h (by decide)
  obtain ⟨lenB, hlenB⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr h24)
  have hf : frameHandshakeMessage ty body = some (ty.toByte :: (lenB ++ body)) := by
    simp only [frameHandshakeMessage, hlenB, Option.map_some]
  simp only [frameHandshakeMessageBytes, hf, Option.getD_some, List.length_cons, List.length_append,
    i2osp_length hlenB]
  omega

/-- Framed `CH ‖ SH` has length strictly below `65536`, so it fits inside `RoleBoundContext`. -/
theorem length_encodeUnboundTranscript_lt (ch : PSKClientHello R) (sh : PSKServerHello R) :
    (W.encodeUnboundTranscript ch sh).length < 256 ^ 2 := by
  unfold encodeUnboundTranscript
  rw [List.length_append, length_frameHandshakeMessageBytes_lt (W.encodeRandom_lt _),
    length_frameHandshakeMessageBytes_lt (W.encodeRandom_lt _)]
  have h1 := W.encodeRandom_lt ch.clientRandom
  have h2 := W.encodeRandom_lt sh.serverRandom
  omega

/-- RFC 9846 / RFC 9258 identity- and role-bound transcript encoding embedding ordered
`(clientId, serverId, .server, group, CH ‖ SH)` via `encodeRoleBoundContext`. -/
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
  have hsome : (encodeRoleBoundContext
      ⟨W.encodeId clientId, W.encodeId serverId, .server, group,
        W.encodeUnboundTranscript ch sh⟩).isSome :=
    (encodeRoleBoundContext_isSome_iff _).mpr
      ⟨W.encodeId_lt clientId, W.encodeId_lt serverId, W.length_encodeUnboundTranscript_lt ch sh⟩
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsome
  simp only [encodeBoundTranscript, hbs, Option.getD_some]

/-- Set of all RFC 9846 identity-bound transcript byte strings produced by `W` for `group`. -/
@[expose] def boundTranscripts (group : HybridNamedGroup) : Set (List Byte) :=
  { b | ∃ c s ch sh, b = W.encodeBoundTranscript group c s ch sh }

/-- Distinct server identities unconditionally separate `encodeBoundTranscript`, regardless of
`declaredClient`, `ch`, `ch'`, `sh`, or `shC`. -/
theorem encodeBoundTranscript_ne_of_serverId_ne {group : HybridNamedGroup}
    {c₁ s₁ c₂ s₂ : Id} {ch₁ ch₂ : PSKClientHello R} {sh₁ sh₂ : PSKServerHello R}
    (hne : s₁ ≠ s₂) :
    W.encodeBoundTranscript group c₁ s₁ ch₁ sh₁ ≠
      W.encodeBoundTranscript group c₂ s₂ ch₂ sh₂ := by
  intro heq
  have h1 := W.encodeRoleBoundContext_eq_some_bound group c₁ s₁ ch₁ sh₁
  have h2 := W.encodeRoleBoundContext_eq_some_bound group c₂ s₂ ch₂ sh₂
  have hctx := encodeRoleBoundContext_injective h1 (heq ▸ h2)
  exact hne (W.encodeId_injective (congrArg RoleBoundContext.serverId hctx))

end PSKWireFormat

/-- Fixed-parameter TLS 1.3 PSK handshake scheme for analyzing the RFC 9846 Selfie reflection
attack (`bindIdentity = false`) and its role/identity-bound mitigation (`bindIdentity = true`). -/
structure PSKHandshakeScheme (Id R K D : Type) where
  /-- Negotiated hybrid named group recorded in `RoleBoundContext`. -/
  group : HybridNamedGroup
  /-- Derive the `Finished` MAC key from the shared PSK. -/
  deriveFinKey : K → K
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
endpoint sharing the same symmetric PSK. `M` wins if `selfId`'s client accepts `flightC`. -/
@[expose] noncomputable def selfieActiveExperiment (bindIdentity : Bool)
    (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁) : Experiment := do
  let psk ← $ᵗ K
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : PSKClientHello R := ⟨rC⟩
  let out₁ ← M.phase1 ch
  let fk := S.deriveFinKey psk
  let shS : PSKServerHello R := ⟨rS⟩
  let thS := S.transcriptHash bindIdentity out₁.declaredClient selfId out₁.ch' shS
  let flightS : PSKServerFlight R K := ⟨shS, S.mac fk thS⟩
  let flightC ← M.phase2 out₁.state flightS
  let thC := S.transcriptHash bindIdentity selfId intendedPeer ch flightC.sh
  return decide (flightC.finished = S.mac fk thC)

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
  let fk := S.deriveFinKey psk
  let shS : PSKServerHello R := ⟨rS⟩
  let thS := S.transcriptHash bindIdentity out₁.declaredClient selfId out₁.ch' shS
  let flightS : PSKServerFlight R K := ⟨shS, S.mac fk thS⟩
  let flightC ← M.phase2 out₁.state flightS
  let thC := S.transcriptHash bindIdentity selfId intendedPeer ch flightC.sh
  if flightC.finished = S.mac fk thC then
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
  have hEval : ProbComp.eval
      (S.selfieActiveExperiment false selfId intendedPeer (selfieReflectionMitm selfId)) =
      PMF.pure true := by
    simp only [selfieActiveExperiment, selfieReflectionMitm, transcriptHash, encodeTranscript,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, decide_true,
      PMF.pure_bind, PMF.bind_const]
  simp only [Experiment.succProbability, hEval, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one]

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
    simp only [selfieKeySepExperiment, selfieReflectionMitm, selfieKeyEqDistinguisher,
      transcriptHash, encodeTranscript, Bool.false_eq_true, ↓reduceIte, decide_true,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
  let μ : PMF K := ProbComp.eval (do
    let psk ← $ᵗ K
    let rC ← $ᵗ R
    let rS ← $ᵗ R
    return S.deriveAppKey psk (S.transcriptHash false selfId selfId ⟨rC⟩ ⟨rS⟩))
  have hIdeal : ProbComp.eval
      (S.selfieKeySepExperiment false selfId intendedPeer
        (selfieReflectionMitm selfId) selfieKeyEqDistinguisher true) =
      μ.bind fun v => (PMF.uniformOfFintype K).bind fun s =>
        (PMF.pure v).map fun s' => decide (s' = s) := by
    simp only [μ, selfieKeySepExperiment, selfieReflectionMitm, selfieKeyEqDistinguisher,
      transcriptHash, encodeTranscript, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  rw [Experiment.advantage, hReal, hIdeal, Game.advantage_pure_true_left, Game.failProbability_eq,
    Game.succProbability_bind_uniformOfFintype_decide_eq]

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
    ((add_le_add_left (by simpa only [one_div] using inv_anti₀ (by norm_num) h2) (1 / 2)).trans_eq
      (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))

end Games

/-! ### 3. RFC 9846 Identity-Bound Anti-Reflection Dichotomy and Security Reduction -/

/-- **Deterministic anti-reflection dichotomy (`roleBoundPSK_reflection_dichotomy`)**: under
identity-bound transcripts (`bindIdentity = true`) with `intendedPeer ≠ selfId`, whenever `selfId`'s
client accepts `flightC` against `selfId`'s server endpoint, either `S.hash` collides on the
unconditionally distinct encoded contexts, or `flightC.finished` is a valid `Finished` MAC tag on a
digest `thC ≠ thS` distinct from the server's single MAC query. -/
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
  have hbytes : S.encodeTranscript true selfId intendedPeer ch flightC.sh ≠
      S.encodeTranscript true declaredClient selfId ch' shS := by
    simp only [encodeTranscript, ↓reduceIte]
    exact S.wire.encodeBoundTranscript_ne_of_serverId_ne hne
  by_cases hh : S.transcriptHash true selfId intendedPeer ch flightC.sh =
      S.transcriptHash true declaredClient selfId ch' shS
  · exact Or.inl ⟨hbytes, hh⟩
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
  let fk := S.deriveFinKey psk
  let shS : PSKServerHello R := ⟨rS⟩
  let bS := S.encodeTranscript true out₁.declaredClient selfId out₁.ch' shS
  let flightS : PSKServerFlight R K := ⟨shS, S.mac fk (S.hash bS)⟩
  let flightC ← M.phase2 out₁.state flightS
  let bC := S.encodeTranscript true selfId intendedPeer ch flightC.sh
  return (bC, bS)

/-- **Finished-key KDF reduction (`selfieToFkKDF`)**: given candidate `fk : K`, runs `M` under
`bindIdentity = true` and checks whether `M` produces a distinct-digest valid `Finished` tag. -/
-- negative-witness: exempt (explicit KDF reduction adversary returning Experiment, not a game)
@[expose] noncomputable def selfieToFkKDF (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁)
    (fk : K) : Experiment := do
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : PSKClientHello R := ⟨rC⟩
  let out₁ ← M.phase1 ch
  let shS : PSKServerHello R := ⟨rS⟩
  let thS := S.transcriptHash true out₁.declaredClient selfId out₁.ch' shS
  let flightS : PSKServerFlight R K := ⟨shS, S.mac fk thS⟩
  let flightC ← M.phase2 out₁.state flightS
  let thC := S.transcriptHash true selfId intendedPeer ch flightC.sh
  return decide (thC ≠ thS ∧ flightC.finished = S.mac fk thC)

/-- Saved state between the `choose` and `guess` stages of `oneTimeForgeExperiment` for
anti-reflection `Finished` MAC unforgeability. -/
structure SelfieMACState (R St₁ : Type) where
  /-- Honest client hello. -/
  ch : PSKClientHello R
  /-- Honest server hello. -/
  shS : PSKServerHello R
  /-- Adversary state from `phase1`. -/
  st₁ : St₁

/-- **One-time `Finished` MAC reduction (choose stage)**: runs `M.phase1` and outputs the server's
identity-bound transcript digest `thS` as the single queried message. -/
@[expose] noncomputable def selfieToMACChoose (selfId : Id) (M : SelfieMitm Id R K St₁) :
    ProbComp (D × SelfieMACState R St₁) := do
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : PSKClientHello R := ⟨rC⟩
  let out₁ ← M.phase1 ch
  let shS : PSKServerHello R := ⟨rS⟩
  return (S.transcriptHash true out₁.declaredClient selfId out₁.ch' shS, ⟨ch, shS, out₁.state⟩)

/-- **One-time `Finished` MAC reduction (guess stage)**: completes `flightS` with oracle tag `fin`,
runs `M.phase2`, and outputs `(thC, flightC.finished)`. -/
@[expose] def selfieToMACGuess (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁)
    (st : SelfieMACState R St₁) (fin : K) : ProbComp (D × K) := do
  let flightC ← M.phase2 st.st₁ ⟨st.shS, fin⟩
  return (S.transcriptHash true selfId intendedPeer st.ch flightC.sh, flightC.finished)

private structure SelfiePrefixOut (Id R K : Type) where
  psk : K
  rC : R
  rS : R
  declaredClient : Id
  ch' : PSKClientHello R
  flightC : PSKServerFlight R K

private theorem eval_selfieIdealFk_eq_oneTimeForge (selfId intendedPeer : Id)
    (M : SelfieMitm Id R K St₁) :
    KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ()) (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (S.selfieToFkKDF selfId intendedPeer M fk)) =
      ProbComp.eval (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
        (fun fk d tag => decide (tag = S.mac fk d))
        (S.selfieToMACChoose selfId M) (S.selfieToMACGuess selfId intendedPeer M)) := by
  simp only [KeyDerivation.idealOutput, PMF.bind_const, selfieToFkKDF, oneTimeForgeExperiment,
    selfieToMACChoose, selfieToMACGuess, freshPair, List.mem_singleton, Prod.mk.injEq,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  peel_binds fk rC rS out₁ fl
  refine congrArg PMF.pure ?_
  by_cases htag : fl.finished = S.mac fk (S.transcriptHash true selfId intendedPeer ⟨rC⟩ fl.sh)
  · by_cases hth : S.transcriptHash true selfId intendedPeer ⟨rC⟩ fl.sh =
        S.transcriptHash true out₁.declaredClient selfId out₁.ch' ⟨rS⟩
    · simp [htag, hth]
    · simp [htag, hth]
  · simp [htag]

/-- **RFC 9846 Active Anti-Reflection Security Bound (`roleBoundPSK_selfie_prob_le`)**: under
identity-bound transcripts (`bindIdentity = true`) with `intendedPeer ≠ selfId`, every active
adversary `M` attempting to reflect `selfId`'s handshake back to `selfId` succeeds with probability
bounded in `ℝ≥0` by `S.hash` collision probability, `deriveFinKey` KDF advantage, and 1-time
`Finished` MAC forgery probability. -/
theorem roleBoundPSK_selfie_prob_le {selfId intendedPeer : Id} (hne : intendedPeer ≠ selfId)
    (M : SelfieMitm Id R K St₁) :
    Experiment.succProbability (S.selfieActiveExperiment true selfId intendedPeer M) ≤
      Experiment.succProbability
        (S.selfieCollisionExperiment (S.selfieToCRHF selfId intendedPeer M)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.deriveFinKey
        (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (S.selfieToFkKDF selfId intendedPeer M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (S.selfieToMACChoose selfId M) (S.selfieToMACGuess selfId intendedPeer M)) := by
  let prefixComp : ProbComp (SelfiePrefixOut Id R K) := do
    let psk ← $ᵗ K
    let rC ← $ᵗ R
    let rS ← $ᵗ R
    let out₁ ← M.phase1 ⟨rC⟩
    let thS := S.transcriptHash true out₁.declaredClient selfId out₁.ch' ⟨rS⟩
    let fl ← M.phase2 out₁.state ⟨⟨rS⟩, S.mac (S.deriveFinKey psk) thS⟩
    return ⟨psk, rC, rS, out₁.declaredClient, out₁.ch', fl⟩
  have hAct : ProbComp.eval (S.selfieActiveExperiment true selfId intendedPeer M) =
      (ProbComp.eval prefixComp).bind fun o =>
        PMF.pure (decide (o.flightC.finished =
          S.mac (S.deriveFinKey o.psk)
            (S.transcriptHash true selfId intendedPeer ⟨o.rC⟩ o.flightC.sh))) := by
    simp only [selfieActiveExperiment, prefixComp, ProbComp.eval_bind, ProbComp.eval_pure,
      pmf_norm]
  have hCol : ProbComp.eval (S.selfieCollisionExperiment (S.selfieToCRHF selfId intendedPeer M)) =
      (ProbComp.eval prefixComp).bind fun o =>
        PMF.pure (decide (
          S.encodeTranscript true selfId intendedPeer ⟨o.rC⟩ o.flightC.sh ≠
            S.encodeTranscript true o.declaredClient selfId o.ch' ⟨o.rS⟩ ∧
          S.transcriptHash true selfId intendedPeer ⟨o.rC⟩ o.flightC.sh =
            S.transcriptHash true o.declaredClient selfId o.ch' ⟨o.rS⟩)) := by
    simp only [selfieCollisionExperiment, selfieToCRHF, prefixComp, transcriptHash,
      ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    rfl
  have hKDFReal : KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.deriveFinKey
        (fun _ fk => ProbComp.eval (S.selfieToFkKDF selfId intendedPeer M fk)) =
      (ProbComp.eval prefixComp).bind fun o =>
        PMF.pure (decide (
          S.transcriptHash true selfId intendedPeer ⟨o.rC⟩ o.flightC.sh ≠
            S.transcriptHash true o.declaredClient selfId o.ch' ⟨o.rS⟩ ∧
          o.flightC.finished = S.mac (S.deriveFinKey o.psk)
            (S.transcriptHash true selfId intendedPeer ⟨o.rC⟩ o.flightC.sh))) := by
    simp only [KeyDerivation.realOutput, selfieToFkKDF, prefixComp, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  have hSplit : Experiment.succProbability (S.selfieActiveExperiment true selfId intendedPeer M) ≤
      Experiment.succProbability
        (S.selfieCollisionExperiment (S.selfieToCRHF selfId intendedPeer M)) +
      Game.succProbability (KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ())
        S.deriveFinKey (fun _ fk => ProbComp.eval (S.selfieToFkKDF selfId intendedPeer M fk))) := by
    rw [Experiment.succProbability, Experiment.succProbability, hAct, hCol, hKDFReal]
    refine Game.succProbability_bind_pure_le_add _ fun o _ htrue => ?_
    rcases S.roleBoundPSK_reflection_dichotomy hne (of_decide_eq_true htrue) with hc | hf
    · exact Or.inl (decide_eq_true hc)
    · exact Or.inr (decide_eq_true hf)
  have hHop : Game.succProbability (KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ())
        S.deriveFinKey (fun _ fk => ProbComp.eval (S.selfieToFkKDF selfId intendedPeer M fk))) ≤
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.deriveFinKey
        (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (S.selfieToFkKDF selfId intendedPeer M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (S.selfieToMACChoose selfId M) (S.selfieToMACGuess selfId intendedPeer M)) := by
    rw [Experiment.succProbability, ← S.eval_selfieIdealFk_eq_oneTimeForge selfId intendedPeer M,
      add_comm]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  exact hSplit.trans ((add_le_add le_rfl hHop).trans_eq (add_assoc _ _ _).symm)

omit [DecidableEq D] in
/-- **Unconditional zero reflection probability against `selfieReflectionMitm`**: when `S.hash` is
injective on `S.wire.boundTranscripts S.group` (no hash collisions among identity-bound
transcripts), `S.mac fk` is injective, and `intendedPeer ≠ selfId`, enabling RFC 9846 identity
binding reduces `selfieReflectionMitm`'s acceptance probability from `1` to exactly `0`. -/
theorem roleBoundPSK_selfieReflection_prob_zero_of_injOn {selfId intendedPeer : Id}
    (hne : intendedPeer ≠ selfId)
    (hHash : Set.InjOn S.hash (S.wire.boundTranscripts S.group))
    (hMac : ∀ fk, Function.Injective (S.mac fk)) :
    Experiment.succProbability
      (S.selfieActiveExperiment true selfId intendedPeer (selfieReflectionMitm selfId)) = 0 := by
  have hFalse (psk : K) (rC rS : R) :
      decide (S.mac (S.deriveFinKey psk) (S.transcriptHash true selfId selfId ⟨rC⟩ ⟨rS⟩) =
        S.mac (S.deriveFinKey psk) (S.transcriptHash true selfId intendedPeer ⟨rC⟩ ⟨rS⟩)) =
        false := by
    rw [decide_eq_false_iff_not]
    intro heq
    have hth : S.transcriptHash true selfId selfId ⟨rC⟩ ⟨rS⟩ =
        S.transcriptHash true selfId intendedPeer ⟨rC⟩ ⟨rS⟩ := hMac _ heq
    have hm₁ : S.wire.encodeBoundTranscript S.group selfId selfId ⟨rC⟩ ⟨rS⟩ ∈
        S.wire.boundTranscripts S.group := ⟨selfId, selfId, ⟨rC⟩, ⟨rS⟩, rfl⟩
    have hm₂ : S.wire.encodeBoundTranscript S.group selfId intendedPeer ⟨rC⟩ ⟨rS⟩ ∈
        S.wire.boundTranscripts S.group := ⟨selfId, intendedPeer, ⟨rC⟩, ⟨rS⟩, rfl⟩
    simp only [transcriptHash, encodeTranscript, ↓reduceIte] at hth
    exact S.wire.encodeBoundTranscript_ne_of_serverId_ne hne.symm (hHash hm₁ hm₂ hth)
  have hEval : ProbComp.eval
      (S.selfieActiveExperiment true selfId intendedPeer (selfieReflectionMitm selfId)) =
      PMF.pure false := by
    simp only [selfieActiveExperiment, selfieReflectionMitm, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, hFalse, PMF.bind_const]
  simp only [Experiment.succProbability, hEval, Game.succProbability, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

end Reductions

end PSKHandshakeScheme

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
