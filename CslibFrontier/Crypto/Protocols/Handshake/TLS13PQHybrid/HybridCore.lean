/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.KDF.KeySchedule
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Spec
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Core
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Active 1-RTT TLS 1.3 PQ/T Hybrid Handshake Core: Messages, Framing, and Honest Agreement

Core data structures, injective RFC 8446 transcript framing, scheme operations, exact and
`δ_pq`-approximate honest-run agreement, and deterministic transcript-binding dichotomy for the
1-RTT TLS 1.3 Post-Quantum / Traditional (PQ/T) hybrid handshake combining a typed KEM
`pqKEM : KEM PQPK PQSK PQCT PQSS` with ephemeral Diffie-Hellman over a `ZMod q`-module `G`.

Active MITM security experiments and Dual-PRF best-of-both-worlds forward-secrecy and
transcript-binding reductions live in
`CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridKEX`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridClientHello`,
  `HybridServerHello`, `HybridServerFlight`, `HybridCVTranscript`, `HybridFinTranscript`,
  `HybridFullTranscript`, `HybridWireFormat`, `TLS13HybridScheme`: hybrid 1-RTT handshake records,
  framing, and protocol operations.
* `TLS13HybridScheme.HonestRunOutcome`, `TLS13HybridScheme.honestRun`,
  `TLS13HybridScheme.honestRunDisagreeExperiment`: honest 1-RTT execution over ephemeral unit
  scalars `(ZMod q)ˣ` and disagreement experiment.

## Main results

* `HybridWireFormat.encodeCVTranscript_injective`,
  `HybridWireFormat.encodeFinTranscript_injective`: injectivity of framed hybrid transcripts.
* `TLS13HybridScheme.tradShare_ne_zero_of_mem_serverRespond`,
  `TLS13HybridScheme.tradShare_ne_zero_of_clientFinish_eq_some`,
  `TLS13HybridScheme.honestRun_tradShare_ne_zero`: RFC 8446 / RFC 7748 / RFC 9954 traditional DH
  share and shared-secret non-zero validation laws preventing classical-leg stripping.
* `TLS13HybridScheme.tls13Hybrid_honest_delta_agreement`,
  `TLS13HybridScheme.tls13Hybrid_mlkemTransform_honest_delta_agreement`,
  `TLS13HybridScheme.tls13Hybrid_honest_agreement`,
  `TLS13HybridScheme.tls13Hybrid_mlkemTransform_honest_agreement`: `δ_pq`-approximate and exact
  honest-run agreement for nonzero generator `S.g ≠ 0` and FIPS 203 `MLKEMTransform` hooks.
* `TLS13HybridScheme.tls13Hybrid_transcriptBinding_dichotomy`: deterministic hash-collision vs
  `Finished` MAC forgery dichotomy.

## References

* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Section 6.1.
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], Section 6.
* Background standards (primary-source section locators not verified in this file):
  RFC 8446 / RFC 9846 (`tls13bis`), RFC 9954 (`draft-ietf-tls-hybrid-design`), and RFC 10024
  (`draft-ietf-tls-ecdhe-mlkem`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake
  Cslib.Crypto.Protocols.KEM.HybridCombiner Cslib.Probability
open scoped NNReal

/-! ### 1. Hybrid Handshake Messages, Wire Framing, and Scheme -/

/-- Hybrid TLS 1.3 `ClientHello`: client nonce, PQ KEM public key, and ephemeral DH share. -/
structure HybridClientHello (PQPK G R : Type) where
  /-- Client random nonce. -/
  clientRandom : R
  /-- Client ephemeral post-quantum KEM encapsulation key (`ek`). -/
  pqPK : PQPK
  /-- Client ephemeral traditional DH share `x • g`. -/
  tradShare : G
  deriving DecidableEq

/-- Hybrid TLS 1.3 `ServerHello`: server nonce, PQ KEM ciphertext, and ephemeral DH share. -/
structure HybridServerHello (PQCT G R : Type) where
  /-- Server random nonce. -/
  serverRandom : R
  /-- Server post-quantum KEM ciphertext (`ct`). -/
  pqCT : PQCT
  /-- Server ephemeral traditional DH share `y • g`. -/
  tradShare : G
  deriving DecidableEq

/-- Hybrid TLS 1.3 server flight (`SH, EE, Cert, CV, Fin`). -/
structure HybridServerFlight (PQCT G R Aux Sig K : Type) where
  /-- Hybrid server hello. -/
  sh : HybridServerHello PQCT G R
  /-- `EncryptedExtensions` payload. -/
  ee : Aux
  /-- Server `Certificate` payload. -/
  cert : Aux
  /-- Server `CertificateVerify` signature. -/
  certVerify : Sig
  /-- Server `Finished` MAC tag. -/
  finished : K
  deriving DecidableEq

/-- Pre-`CertificateVerify` hybrid transcript `(CH, SH, EE, Cert)`. -/
structure HybridCVTranscript (PQPK PQCT G R Aux : Type) where
  /-- Hybrid client hello. -/
  ch : HybridClientHello PQPK G R
  /-- Hybrid server hello. -/
  sh : HybridServerHello PQCT G R
  /-- Encrypted extensions. -/
  ee : Aux
  /-- Server certificate. -/
  cert : Aux
  deriving DecidableEq

/-- Pre-`Finished` hybrid transcript `(CH, SH, EE, Cert, CV)`. -/
structure HybridFinTranscript (PQPK PQCT G R Aux Sig : Type) where
  /-- Prefix hashed into `CertificateVerify`. -/
  cv : HybridCVTranscript PQPK PQCT G R Aux
  /-- Server `CertificateVerify` signature. -/
  certVerify : Sig
  deriving DecidableEq

/-- Full 1-RTT hybrid transcript `(CH, SH, EE, Cert, CV, Fin)`. -/
structure HybridFullTranscript (PQPK PQCT G R Aux Sig K : Type) where
  /-- Prefix hashed into `Finished`. -/
  fin : HybridFinTranscript PQPK PQCT G R Aux Sig
  /-- Server `Finished` MAC tag. -/
  finished : K
  deriving DecidableEq

/-- Injective, length-bounded wire serializers for hybrid TLS 1.3 handshake fields.
Fixed-parameter RFC 8446 / RFC 10024 instantiations use the default 3-byte (`uint24`) length field
(`lenBytes := 3`); asymptotic group-family instantiations whose element encodings can exceed
`256 ^ 3` bytes may widen `lenBytes` with the security parameter. -/
structure HybridWireFormat (PQPK PQCT G R Aux Sig K : Type) where
  /-- Byte width of each handshake message length field (`3` for RFC 8446 `uint24`). -/
  lenBytes : ℕ := 3
  /-- Serialize hybrid `ClientHello` body bytes. -/
  encodeCH : HybridClientHello PQPK G R → List Byte
  /-- Serialize hybrid `ServerHello` body bytes. -/
  encodeSH : HybridServerHello PQCT G R → List Byte
  /-- Serialize `EncryptedExtensions` / `Certificate` body bytes. -/
  encodeAux : Aux → List Byte
  /-- Serialize `CertificateVerify` body bytes. -/
  encodeSig : Sig → List Byte
  /-- Serialize `Finished` body bytes. -/
  encodeTag : K → List Byte
  /-- Injectivity of `encodeCH`. -/
  encodeCH_injective : Function.Injective encodeCH
  /-- Injectivity of `encodeSH`. -/
  encodeSH_injective : Function.Injective encodeSH
  /-- Injectivity of `encodeAux`. -/
  encodeAux_injective : Function.Injective encodeAux
  /-- Injectivity of `encodeSig`. -/
  encodeSig_injective : Function.Injective encodeSig
  /-- Injectivity of `encodeTag`. -/
  encodeTag_injective : Function.Injective encodeTag
  /-- TLS handshake payload length bound for `ClientHello`. -/
  encodeCH_lt : ∀ ch, (encodeCH ch).length < 256 ^ lenBytes
  /-- TLS handshake payload length bound for `ServerHello`. -/
  encodeSH_lt : ∀ sh, (encodeSH sh).length < 256 ^ lenBytes
  /-- TLS handshake payload length bound for `Aux`. -/
  encodeAux_lt : ∀ a, (encodeAux a).length < 256 ^ lenBytes
  /-- TLS handshake payload length bound for `CertificateVerify`. -/
  encodeSig_lt : ∀ s, (encodeSig s).length < 256 ^ lenBytes
  /-- TLS handshake payload length bound for `Finished`. -/
  encodeTag_lt : ∀ k, (encodeTag k).length < 256 ^ lenBytes

namespace HybridWireFormat

variable {PQPK PQCT G R Aux Sig K : Type} (W : HybridWireFormat PQPK PQCT G R Aux Sig K)

/-- RFC 8446 framed bytes of `CH ‖ SH`. -/
@[expose] def encodeHsTranscript (ch : HybridClientHello PQPK G R)
    (sh : HybridServerHello PQCT G R) : List Byte :=
  frameHandshakeMessageBytesWith W.lenBytes .clientHello (W.encodeCH ch) ++
    frameHandshakeMessageBytesWith W.lenBytes .serverHello (W.encodeSH sh)

/-- RFC 8446 framed bytes of `CH ‖ SH ‖ EE ‖ Cert`. -/
@[expose] def encodeCVTranscript (t : HybridCVTranscript PQPK PQCT G R Aux) : List Byte :=
  W.encodeHsTranscript t.ch t.sh ++
    frameHandshakeMessageBytesWith W.lenBytes .encryptedExtensions (W.encodeAux t.ee) ++
    frameHandshakeMessageBytesWith W.lenBytes .certificate (W.encodeAux t.cert)

/-- RFC 8446 framed bytes of `CH ‖ SH ‖ EE ‖ Cert ‖ CV`. -/
@[expose] def encodeFinTranscript (t : HybridFinTranscript PQPK PQCT G R Aux Sig) : List Byte :=
  W.encodeCVTranscript t.cv ++
    frameHandshakeMessageBytesWith W.lenBytes .certificateVerify (W.encodeSig t.certVerify)

/-- RFC 8446 framed bytes of `CH ‖ SH ‖ EE ‖ Cert ‖ CV ‖ Fin`. -/
@[expose] def encodeFullTranscript (t : HybridFullTranscript PQPK PQCT G R Aux Sig K) :
    List Byte :=
  W.encodeFinTranscript t.fin ++
    frameHandshakeMessageBytesWith W.lenBytes .finished (W.encodeTag t.finished)

private theorem encodeCVTranscript_append_inj {t₁ t₂ : HybridCVTranscript PQPK PQCT G R Aux}
    {r₁ r₂ : List Byte}
    (heq : W.encodeCVTranscript t₁ ++ r₁ = W.encodeCVTranscript t₂ ++ r₂) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  cases t₁
  cases t₂
  simp only [encodeCVTranscript, encodeHsTranscript, List.append_assoc] at heq
  obtain ⟨_, hch, hr₁⟩ :=
    frameHandshakeMessageBytesWith_append_inj (W.encodeCH_lt _) (W.encodeCH_lt _) heq
  obtain ⟨_, hsh, hr₂⟩ :=
    frameHandshakeMessageBytesWith_append_inj (W.encodeSH_lt _) (W.encodeSH_lt _) hr₁
  obtain ⟨_, hee, hr₃⟩ :=
    frameHandshakeMessageBytesWith_append_inj (W.encodeAux_lt _) (W.encodeAux_lt _) hr₂
  obtain ⟨_, hcert, hr⟩ :=
    frameHandshakeMessageBytesWith_append_inj (W.encodeAux_lt _) (W.encodeAux_lt _) hr₃
  exact ⟨by rw [W.encodeCH_injective hch, W.encodeSH_injective hsh, W.encodeAux_injective hee,
    W.encodeAux_injective hcert], hr⟩

/-- Framed `CH ‖ SH ‖ EE ‖ Cert` serialization is injective. -/
theorem encodeCVTranscript_injective : Function.Injective W.encodeCVTranscript := fun _ _ h =>
  (W.encodeCVTranscript_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Framed `CH ‖ SH ‖ EE ‖ Cert ‖ CV` serialization is injective. -/
theorem encodeFinTranscript_injective : Function.Injective W.encodeFinTranscript := by
  rintro ⟨cv₁, s₁⟩ ⟨cv₂, s₂⟩ h
  obtain ⟨rfl, hr⟩ := W.encodeCVTranscript_append_inj (by simpa only [encodeFinTranscript] using h)
  obtain ⟨_, hsig, _⟩ := frameHandshakeMessageBytesWith_append_inj (r₁ := []) (r₂ := [])
    (W.encodeSig_lt _) (W.encodeSig_lt _) (by simpa only [List.append_nil] using hr)
  exact congrArg _ (W.encodeSig_injective hsig)

end HybridWireFormat

/-- Complete fixed-parameter specification of the TLS 1.3 1-RTT PQ/T hybrid handshake combining
a typed KEM `pqKEM` with ephemeral DH over `G` through a Dual-PRF `extractHybrid` stage. -/
structure TLS13HybridScheme (PQPK PQSK PQCT PQSS G : Type) (q : ℕ)
    (R Aux K D PK SK Sig : Type) where
  /-- Negotiated RFC 10024 hybrid named group identifier. -/
  group : HybridNamedGroup
  /-- Post-quantum key-encapsulation mechanism (`ML-KEM`). -/
  pqKEM : KEM PQPK PQSK PQCT PQSS
  /-- Classical prime-order group generator `g`. -/
  g : G
  /-- Constant `Early Secret = HKDF-Extract(0, 0)`. -/
  earlySecret : K
  /-- Constant empty-transcript hash `H("")`. -/
  emptyHash : D
  /-- Hybrid `HKDF-Extract` stage combining `salt`, `ssPQ`, and classical DH element `ssTrad`
  (modeling `HKDF-Extract(salt, combineSharedSecret group ssPQ ssTrad)`). -/
  extractHybrid : K → PQSS → G → K
  /-- `Master Secret` extraction `HKDF-Extract(dHS, 0)`. -/
  extractZero : K → K
  /-- RFC 8446 §4.4.4 `finished_key = HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)`
  with empty 0-byte context `""` (not `H("")`). -/
  deriveFinishedKey : K → K
  /-- Domain-separated `HKDF-Expand-Label` keyed by secret, `TLS13Label`, and transcript digest. -/
  expand : K → TLS13Label → D → K
  /-- Transcript hash function `H`. -/
  hash : List Byte → D
  /-- Injective byte encoding of digests fed to `roleCertVerifyInput .server`. -/
  digestBytes : D → List Byte
  /-- Injectivity of `digestBytes`. -/
  digestBytes_injective : Function.Injective digestBytes
  /-- `Finished` MAC (`HMAC(finished_key, thFin)`). -/
  mac : K → D → K
  /-- Server long-term signature key generator. -/
  sigKeyGen : ProbComp (PK × SK)
  /-- Server long-term signing algorithm. -/
  sigSign : SK → List Byte → ProbComp Sig
  /-- Server long-term signature verification algorithm. -/
  sigVerify : PK → List Byte → Sig → Bool
  /-- Honest server `EncryptedExtensions` payload. -/
  serverEE : Aux
  /-- Honest server `Certificate` payload. -/
  serverCert : Aux
  /-- Wire-framing serializers. -/
  wire : HybridWireFormat PQPK PQCT G R Aux Sig K

namespace TLS13HybridScheme

section Core

variable {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig : Type} {q : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)

/-- `Derived Early Secret = HKDF-Expand-Label(earlySecret, "derived", H(""))`. -/
@[expose] def derivedEarly : K :=
  S.expand S.earlySecret .derived S.emptyHash

/-- Transcript hash `H(CH ‖ SH)`. -/
@[expose] def hsHash (ch : HybridClientHello PQPK G R) (sh : HybridServerHello PQCT G R) : D :=
  S.hash (S.wire.encodeHsTranscript ch sh)

/-- Transcript hash `H(CH ‖ SH ‖ EE ‖ Cert)`. -/
@[expose] def cvHash (t : HybridCVTranscript PQPK PQCT G R Aux) : D :=
  S.hash (S.wire.encodeCVTranscript t)

/-- Domain-separated server `CertificateVerify` signing message (`roleCertVerifyInput .server`). -/
@[expose] def cvSignMsg (t : HybridCVTranscript PQPK PQCT G R Aux) : List Byte :=
  roleCertVerifyInput .server (S.digestBytes (S.cvHash t))

/-- Transcript hash `H(CH ‖ SH ‖ EE ‖ Cert ‖ CV)`. -/
@[expose] def finHash (t : HybridFinTranscript PQPK PQCT G R Aux Sig) : D :=
  S.hash (S.wire.encodeFinTranscript t)

/-- Transcript hash `H(CH ‖ SH ‖ EE ‖ Cert ‖ CV ‖ Fin)`. -/
@[expose] def apHash (t : HybridFullTranscript PQPK PQCT G R Aux Sig K) : D :=
  S.hash (S.wire.encodeFullTranscript t)

/-- Derive the full multi-stage `TLS13KeySchedule` from `(ssPQ, dh, thHs, thAp)`. -/
@[expose] def deriveKeySchedule (ssPQ : PQSS) (dh : G) (thHs thAp : D) : TLS13KeySchedule K :=
  let hs := S.extractHybrid S.derivedEarly ssPQ dh
  let cHTS := S.expand hs .cHsTraffic thHs
  let sHTS := S.expand hs .sHsTraffic thHs
  let fk := S.deriveFinishedKey sHTS
  let dHS := S.expand hs .derived S.emptyHash
  let ms := S.extractZero dHS
  let cATS := S.expand ms .cApTraffic thAp
  let sATS := S.expand ms .sApTraffic thAp
  ⟨S.earlySecret, S.derivedEarly, hs, cHTS, sHTS, fk, dHS, ms, cATS, sATS⟩

/-- Honest hybrid client `ClientHello = ⟨rC, pqPK, x • g⟩`. -/
@[expose] def clientInit (rC : R) (pqPK : PQPK) (x : ZMod q) : HybridClientHello PQPK G R :=
  ⟨rC, pqPK, x • S.g⟩

/-- Honest hybrid server 1-RTT response: validates that the peer's traditional DH share
`ch.tradShare`, the server's share `y • S.g`, and the computed classical DH shared secret
`y • ch.tradShare` are all nonzero (returning `none` on failure to block RFC 8446 / RFC 7748 /
RFC 9954 classical-leg stripping), then encapsulates under `ch.pqPK`, signs `CertificateVerify`,
computes `Finished`, and returns `some (flight, transcript, keySchedule)`. -/
@[expose] def serverRespond [DecidableEq G] (sk : SK) (rS : R) (y : ZMod q)
    (ch : HybridClientHello PQPK G R) :
    ProbComp (Option (HybridServerFlight PQCT G R Aux Sig K ×
      HybridFullTranscript PQPK PQCT G R Aux Sig K × TLS13KeySchedule K)) := do
  let shTrad := y • S.g
  let dh := y • ch.tradShare
  if ch.tradShare = 0 ∨ shTrad = 0 ∨ dh = 0 then
    return none
  else
    let enc ← S.pqKEM.encaps ch.pqPK
    let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, shTrad⟩
    let thHs := S.hsHash ch sh
    let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let sig ← S.sigSign sk (S.cvSignMsg tCV)
    let tFin : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, sig⟩
    let hs := S.extractHybrid S.derivedEarly enc.2 dh
    let sHTS := S.expand hs .sHsTraffic thHs
    let fk := S.deriveFinishedKey sHTS
    let fin := S.mac fk (S.finHash tFin)
    let tFull : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin, fin⟩
    let ks := S.deriveKeySchedule enc.2 dh thHs (S.apHash tFull)
    return some (⟨sh, S.serverEE, S.serverCert, sig, fin⟩, tFull, ks)

/-- Honest hybrid client verification and key derivation upon receiving `flight`. Returns `none`
if the server's traditional DH share `flight.sh.tradShare` or computed shared secret
`x • flight.sh.tradShare` is `0` (RFC 8446 / RFC 7748 / RFC 9954), or if PQ decapsulation,
`CertificateVerify`, or `Finished` fails. -/
@[expose] def clientFinish [DecidableEq G] [DecidableEq K] (pk : PK) (pqSK : PQSK) (x : ZMod q)
    (ch : HybridClientHello PQPK G R) (flight : HybridServerFlight PQCT G R Aux Sig K) :
    Option (HybridFullTranscript PQPK PQCT G R Aux Sig K × TLS13KeySchedule K) :=
  let dh := x • flight.sh.tradShare
  if flight.sh.tradShare = 0 ∨ dh = 0 then
    none
  else
    match S.pqKEM.decaps pqSK flight.sh.pqCT with
    | none => none
    | some ssPQ =>
      let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, flight.sh, flight.ee, flight.cert⟩
      let tFin : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, flight.certVerify⟩
      let tFull : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin, flight.finished⟩
      let thHs := S.hsHash ch flight.sh
      let ks := S.deriveKeySchedule ssPQ dh thHs (S.apHash tFull)
      if S.sigVerify pk (S.cvSignMsg tCV) flight.certVerify &&
          decide (flight.finished = S.mac ks.serverFinishedKey (S.finHash tFin)) then
        some (tFull, ks)
      else
        none

/-- `serverRespond` deterministically rejects a `ClientHello` with zero traditional DH share. -/
@[simp] theorem serverRespond_eq_none_of_tradShare_zero [DecidableEq G] (sk : SK) (rS : R)
    (y : ZMod q) (rC : R) (pqPK : PQPK) :
    S.serverRespond sk rS y ⟨rC, pqPK, 0⟩ = pure none := by
  simp only [serverRespond, true_or, ↓reduceIte]

/-- `serverRespond` deterministically rejects any input whose classical DH shared secret
`y • ch.tradShare` collapses to `0` (e.g., low-order peer share or `y = 0`). -/
theorem serverRespond_eq_none_of_dh_zero [DecidableEq G] (sk : SK) (rS : R) (y : ZMod q)
    (ch : HybridClientHello PQPK G R) (hdh : y • ch.tradShare = 0) :
    S.serverRespond sk rS y ch = pure none := by
  simp only [serverRespond, hdh, or_true, ↓reduceIte]

/-- Every accepted output of `serverRespond` has nonzero client share, nonzero server share, and
nonzero classical DH shared secret. -/
theorem tradShare_ne_zero_of_mem_serverRespond [DecidableEq G] {sk : SK} {rS : R} {y : ZMod q}
    {ch : HybridClientHello PQPK G R} {flight : HybridServerFlight PQCT G R Aux Sig K}
    {tFull : HybridFullTranscript PQPK PQCT G R Aux Sig K} {ks : TLS13KeySchedule K}
    (hmem : some (flight, tFull, ks) ∈ (ProbComp.eval (S.serverRespond sk rS y ch)).support) :
    ch.tradShare ≠ 0 ∧ flight.sh.tradShare ≠ 0 ∧ y • ch.tradShare ≠ 0 := by
  dsimp only [serverRespond] at hmem
  split_ifs at hmem with hbad
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hmem
  · obtain ⟨h1, h23⟩ := not_or.mp hbad
    obtain ⟨h2, h3⟩ := not_or.mp h23
    supp_cases hmem with ⟨enc, _, sig, _, hEq⟩
    obtain ⟨rfl, _, _⟩ := Option.some.inj hEq
    exact ⟨h1, h2, h3⟩

/-- `clientFinish` deterministically rejects any server flight whose classical DH shared secret
`x • flight.sh.tradShare` collapses to `0` (e.g., low-order peer share or `x = 0`). -/
theorem clientFinish_eq_none_of_dh_zero [DecidableEq G] [DecidableEq K] (pk : PK) (pqSK : PQSK)
    (x : ZMod q) (ch : HybridClientHello PQPK G R)
    (flight : HybridServerFlight PQCT G R Aux Sig K) (hdh : x • flight.sh.tradShare = 0) :
    S.clientFinish pk pqSK x ch flight = none := by
  simp only [clientFinish, hdh, or_true, ↓reduceIte]

/-- Every accepted output of `clientFinish` has nonzero server traditional DH share and nonzero
classical DH shared secret. -/
theorem tradShare_ne_zero_of_clientFinish_eq_some [DecidableEq G] [DecidableEq K] {pk : PK}
    {pqSK : PQSK} {x : ZMod q} {ch : HybridClientHello PQPK G R}
    {flight : HybridServerFlight PQCT G R Aux Sig K}
    {res : HybridFullTranscript PQPK PQCT G R Aux Sig K × TLS13KeySchedule K}
    (h : S.clientFinish pk pqSK x ch flight = some res) :
    flight.sh.tradShare ≠ 0 ∧ x • flight.sh.tradShare ≠ 0 := by
  dsimp only [clientFinish] at h
  split_ifs at h with hbad
  exact not_or.mp hbad

/-- Signature verification completeness for `S`. -/
@[expose] def SigCorrect : Prop :=
  ∀ keys ∈ (ProbComp.eval S.sigKeyGen).support, ∀ msg,
    ∀ sig ∈ (ProbComp.eval (S.sigSign keys.2 msg)).support, S.sigVerify keys.1 msg sig = true

/-- Honest 1-RTT hybrid execution outcome. -/
structure HonestRunOutcome (PQPK PQCT G R Aux Sig K : Type) where
  /-- Server acceptance output (`none` on traditional DH share validation failure). -/
  serverOutput : Option (HybridFullTranscript PQPK PQCT G R Aux Sig K × TLS13KeySchedule K)
  /-- Client acceptance output (`none` on validation or verification failure). -/
  clientOutput : Option (HybridFullTranscript PQPK PQCT G R Aux Sig K × TLS13KeySchedule K)

/-- Complete honest 1-RTT PQ/T hybrid execution of `S`, drawing ephemeral classical DH unit
scalars uniformly from `(ZMod q)ˣ` (all nonzero residues `{1, ..., q - 1}` when `q` is prime). -/
@[expose] noncomputable def honestRun [NeZero q] [DecidableEq G] [Fintype R] [Nonempty R]
    [DecidableEq K] : ProbComp (HonestRunOutcome PQPK PQCT G R Aux Sig K) := do
  let (pk, sk) ← S.sigKeyGen
  let (pqPK, pqSK) ← S.pqKEM.keyGen
  let x ← $ᵗ (ZMod q)ˣ
  let y ← $ᵗ (ZMod q)ˣ
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqPK (x : ZMod q)
  match ← S.serverRespond sk rS (y : ZMod q) ch with
  | none => return ⟨none, none⟩
  | some (flight, tS, ksS) =>
    return ⟨some (tS, ksS), S.clientFinish pk pqSK (x : ZMod q) ch flight⟩

/-- Every accepted server or client transcript in the support of `S.honestRun` carries nonzero
client and server traditional DH shares. -/
theorem honestRun_tradShare_ne_zero [NeZero q] [DecidableEq G] [Fintype R] [Nonempty R]
    [DecidableEq K] :
    ∀ out ∈ (ProbComp.eval S.honestRun).support,
      (∀ tS ksS, out.serverOutput = some (tS, ksS) →
        tS.fin.cv.ch.tradShare ≠ 0 ∧ tS.fin.cv.sh.tradShare ≠ 0) ∧
      (∀ tC ksC, out.clientOutput = some (tC, ksC) →
        tC.fin.cv.ch.tradShare ≠ 0 ∧ tC.fin.cv.sh.tradShare ≠ 0) := by
  intro out hout
  simp only [honestRun, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.mem_support_bind_iff,
    PMF.mem_support_uniformOfFintype, true_and] at hout
  obtain ⟨keys, _, pqKeys, _, x, y, rC, rS, srv, hsrv, houtEq⟩ := hout
  cases srv with
  | none =>
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at houtEq
    subst houtEq
    exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | some val =>
    rcases val with ⟨flight, tS, ksS⟩
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at houtEq
    subst houtEq
    obtain ⟨hch, hsh, _⟩ := S.tradShare_ne_zero_of_mem_serverRespond hsrv
    have htS : tS.fin.cv.ch = S.clientInit rC pqKeys.1 (x : ZMod q) ∧
        tS.fin.cv.sh = flight.sh := by
      dsimp only [serverRespond] at hsrv
      split_ifs at hsrv with hbad
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hsrv
      · supp_cases hsrv with ⟨enc, _, sig, _, hEq⟩
        obtain ⟨rfl, rfl, _⟩ := Option.some.inj hEq
        exact ⟨rfl, rfl⟩
    refine ⟨fun tS' ksS' hEq => ?_, fun tC ksC hcf => ?_⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hEq)
      exact ⟨htS.1 ▸ hch, htS.2 ▸ hsh⟩
    · dsimp only [clientFinish] at hcf
      split_ifs at hcf
      cases hdec : S.pqKEM.decaps pqKeys.2 flight.sh.pqCT with
      | none => simp only [hdec, reduceCtorEq] at hcf
      | some ssPQ =>
        simp only [hdec] at hcf
        split_ifs at hcf
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hcf)
        exact ⟨hch, hsh⟩

/-- Honest-run disagreement experiment: returns `true` when an honest 1-RTT execution of `S` fails
to cause client and server to accept with identical full transcript and `TLS13KeySchedule`. -/
@[expose] noncomputable def honestRunDisagreeExperiment [NeZero q] [Fintype R] [Nonempty R]
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    [DecidableEq Sig] [DecidableEq K] : Experiment := do
  let out ← S.honestRun
  return match out.serverOutput with
    | none => true
    | some serverOut => decide (out.clientOutput ≠ some serverOut)

/-- Boundary behavior on a degenerate zero generator (`S.g = 0`): `S.honestRun` always rejects
(`serverOutput = none`, `clientOutput = none`) and `honestRunDisagreeExperiment` fails with
probability `1`. -/
theorem honestRunDisagreeExperiment_of_g_zero [NeZero q] [Fintype R] [Nonempty R]
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    [DecidableEq Sig] [DecidableEq K] (hg : S.g = 0) :
    Experiment.succProbability S.honestRunDisagreeExperiment = 1 := by
  have hEval : ProbComp.eval S.honestRunDisagreeExperiment = PMF.pure true := by
    simp only [honestRunDisagreeExperiment, honestRun, clientInit, hg, smul_zero,
      serverRespond_eq_none_of_tradShare_zero, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_const]
  simp only [Experiment.succProbability, hEval, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one]

/-- **`δ_pq`-approximate honest-run agreement (`tls13Hybrid_honest_delta_agreement`)**: for a
nonzero generator `S.g ≠ 0`, under signature completeness and `δ_pq`-correctness of `S.pqKEM`
(accommodating FIPS 203 ML-KEM decapsulation failure probability `δ_pq > 0`), honest-run
disagreement happens with probability at most `δ_pq`. -/
theorem tls13Hybrid_honest_delta_agreement [NeZero q] [Fintype R] [Nonempty R]
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    [DecidableEq Sig] [DecidableEq K] [DecidableEq PQSS]
    (hg : S.g ≠ 0) (hSig : S.SigCorrect) {δ_pq : ℝ≥0} (hPQ : S.pqKEM.DeltaCorrect δ_pq) :
    Experiment.succProbability S.honestRunDisagreeExperiment ≤ δ_pq := by
  have hGood (x y : (ZMod q)ˣ) :
      ¬ ((x : ZMod q) • S.g = 0 ∨ (y : ZMod q) • S.g = 0 ∨
        (y : ZMod q) • ((x : ZMod q) • S.g) = 0) :=
    not_or.mpr ⟨x.isUnit.smul_eq_zero.not.mpr hg,
      not_or.mpr ⟨y.isUnit.smul_eq_zero.not.mpr hg,
        y.isUnit.smul_eq_zero.not.mpr (x.isUnit.smul_eq_zero.not.mpr hg)⟩⟩
  let step (pqKeys : PQPK × PQSK) (enc : PQCT × PQSS) (keys : PK × SK) (x y : (ZMod q)ˣ)
      (rC rS : R) : Game :=
    let ch : HybridClientHello PQPK G R := ⟨rC, pqKeys.1, (x : ZMod q) • S.g⟩
    let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, (y : ZMod q) • S.g⟩
    let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    (ProbComp.eval (S.sigSign keys.2 (S.cvSignMsg tCV))).bind fun sig =>
      let tFin : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, sig⟩
      let hs := S.extractHybrid S.derivedEarly enc.2 ((y : ZMod q) • ((x : ZMod q) • S.g))
      let sHTS := S.expand hs .sHsTraffic (S.hsHash ch sh)
      let fin := S.mac (S.deriveFinishedKey sHTS) (S.finHash tFin)
      let tFull : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin, fin⟩
      let ks := S.deriveKeySchedule enc.2 ((y : ZMod q) • ((x : ZMod q) • S.g))
        (S.hsHash ch sh) (S.apHash tFull)
      PMF.pure (decide (S.clientFinish keys.1 pqKeys.2 (x : ZMod q) ch
        ⟨sh, S.serverEE, S.serverCert, sig, fin⟩ ≠ some (tFull, ks)))
  have hSwap : ProbComp.eval S.honestRunDisagreeExperiment =
      (ProbComp.eval S.pqKEM.keyGen).bind fun pqKeys =>
        (ProbComp.eval (S.pqKEM.encaps pqKeys.1)).bind fun enc =>
          (ProbComp.eval S.sigKeyGen).bind fun keys =>
            (ProbComp.eval ($ᵗ (ZMod q)ˣ)).bind fun x =>
              (ProbComp.eval ($ᵗ (ZMod q)ˣ)).bind fun y =>
                (ProbComp.eval ($ᵗ R)).bind fun rC =>
                  (ProbComp.eval ($ᵗ R)).bind fun rS => step pqKeys enc keys x y rC rS := by
    simp only [honestRunDisagreeExperiment, honestRun, serverRespond, clientInit, step, hGood,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    pmf_swap
  refine le_trans ?_ hPQ
  rw [Experiment.succProbability, hSwap, Experiment.succProbability, KEM.decapsFailExperiment,
    ProbComp.eval_bind]
  refine Game.succProbability_bind_mono_on_support _ fun pqKeys _ => ?_
  rw [ProbComp.eval_bind]
  refine Game.succProbability_bind_mono_on_support _ fun enc _ => ?_
  by_cases hdec : S.pqKEM.decaps pqKeys.2 enc.1 = some enc.2
  · rw [ProbComp.eval_pure, Game.succProbability_le_iff_apply_true_le]
    simp only [hdec, ne_eq, not_true_eq_false, decide_false, Game.succProbability, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, ENNReal.coe_zero, nonpos_iff_eq_zero,
      step, PMF.bind_apply, tsum_eq_zero_iff, mul_eq_zero]
    intro keys
    refine or_iff_not_imp_left.mpr fun hk x => Or.inr fun y => Or.inr fun rC => Or.inr fun rS =>
      Or.inr fun sig => or_iff_not_imp_left.mpr fun hsig => by
        have hY : (y : ZMod q) • S.g ≠ 0 := y.isUnit.smul_eq_zero.not.mpr hg
        simp [clientFinish, deriveKeySchedule, hg, hY, hdec, hSig keys hk _ sig hsig, smul_smul,
          mul_comm (x : ZMod q) (y : ZMod q)]
  · simp only [ProbComp.eval_pure, hdec, ne_eq, not_false_eq_true, decide_true,
      Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
    exact Game.succProbability_le_one _

/-- **ML-KEM `δ_pq`-agreement integration hook
(`tls13Hybrid_mlkemTransform_honest_delta_agreement`)**: instantiating `S.pqKEM` with FIPS 203
`mlkemTransformKEM` bounds honest-run disagreement by `δ_pq` whenever `S'.g ≠ 0` and derived
encryptions fail decryption with probability at most `δ_pq`. -/
theorem tls13Hybrid_mlkemTransform_honest_delta_agreement
    {M Coins Hk Z : Type} [NeZero q] [Fintype R] [Nonempty R]
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    [DecidableEq Sig] [DecidableEq K] [DecidableEq M]
    (pke : ExplicitCoinPKE PQPK PQSK M Coins PQCT)
    (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (GMap : M × Hk → PQSS × Coins) (HMap : PQPK → Hk) (JMap : Z × PQCT → PQSS)
    (S' : TLS13HybridScheme PQPK (Protocols.MLKEMTransform.DecapsKey PQPK PQSK Hk Z) PQCT PQSS
      G q R Aux K D PK SK Sig)
    (hKem : S'.pqKEM = mlkemTransformKEM pke sampleMsg sampleSeed GMap HMap JMap)
    (hg : S'.g ≠ 0) (hSig : S'.SigCorrect) {δ_pq : ℝ≥0}
    (hpke : Experiment.succProbability (do
        let (pk, sk) ← pke.keyGen
        let m ← sampleMsg
        return decide (pke.dec sk (pke.encDet pk m (GMap (m, HMap pk)).2) ≠ some m)) ≤ δ_pq) :
    Experiment.succProbability S'.honestRunDisagreeExperiment ≤ δ_pq := by
  classical
  exact S'.tls13Hybrid_honest_delta_agreement hg hSig
    (hKem ▸ mlkemTransformKEM_deltaCorrect pke sampleMsg sampleSeed GMap HMap JMap hpke)

/-- **Exact honest-run agreement (`tls13Hybrid_honest_agreement`)**: for a nonzero generator
`S.g ≠ 0`, under signature and exact zero-error PQ KEM completeness (`S.pqKEM.Correct`), every
supported honest execution causes client and server to accept with identical full transcript
(carrying nonzero client and server traditional DH shares) and identical `TLS13KeySchedule`. -/
theorem tls13Hybrid_honest_agreement [NeZero q] [DecidableEq G] [Fintype R] [Nonempty R]
    [DecidableEq K] (hg : S.g ≠ 0) (hSig : S.SigCorrect) (hPQ : S.pqKEM.Correct) :
    ∀ out ∈ (ProbComp.eval S.honestRun).support,
      ∃ tS ksS,
        out.serverOutput = some (tS, ksS) ∧
        out.clientOutput = some (tS, ksS) ∧
        tS.fin.cv.ch.tradShare ≠ 0 ∧
        tS.fin.cv.sh.tradShare ≠ 0 := by
  intro out hout
  simp only [honestRun, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.mem_support_bind_iff,
    PMF.mem_support_uniformOfFintype, true_and] at hout
  obtain ⟨keys, hkeys, pqKeys, hpqKeys, x, y, rC, rS, srv, hsrv, houtEq⟩ := hout
  have hX : (x : ZMod q) • S.g ≠ 0 := x.isUnit.smul_eq_zero.not.mpr hg
  have hY : (y : ZMod q) • S.g ≠ 0 := y.isUnit.smul_eq_zero.not.mpr hg
  have hYX : (y : ZMod q) • ((x : ZMod q) • S.g) ≠ 0 := y.isUnit.smul_eq_zero.not.mpr hX
  simp only [serverRespond, clientInit, hX, hY, hYX, or_self, ↓reduceIte] at hsrv
  supp_cases hsrv with ⟨enc, henc, sig, hsig, rfl⟩
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at houtEq
  subst houtEq
  refine ⟨_, _, rfl, ?_, hX, hY⟩
  simp [clientFinish, clientInit, deriveKeySchedule, hg, hY, hPQ pqKeys hpqKeys enc henc,
    hSig keys hkeys _ sig hsig, smul_smul, mul_comm (x : ZMod q) (y : ZMod q)]

/-- **Exact ML-KEM integration hook (`tls13Hybrid_mlkemTransform_honest_agreement`)**: under exact
zero-error decryption of every supported derived encryption (e.g., parameter regimes satisfying
`4 * mlkemDetNoiseBound P + 2 < P.q`) and `S'.g ≠ 0`, instantiating `S'.pqKEM` with
`mlkemTransformKEM` yields exact honest-run agreement with nonzero traditional DH shares. For
FIPS 203 ML-KEM-768/1024 with nonzero decryption failure probability, use
`tls13Hybrid_mlkemTransform_honest_delta_agreement`. -/
theorem tls13Hybrid_mlkemTransform_honest_agreement
    {M Coins Hk Z : Type} [NeZero q] [DecidableEq G] [Fintype R] [Nonempty R]
    [DecidableEq K] [DecidableEq PQCT]
    (pke : ExplicitCoinPKE PQPK PQSK M Coins PQCT)
    (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (GMap : M × Hk → PQSS × Coins) (HMap : PQPK → Hk) (JMap : Z × PQCT → PQSS)
    (S' : TLS13HybridScheme PQPK (Protocols.MLKEMTransform.DecapsKey PQPK PQSK Hk Z) PQCT PQSS
      G q R Aux K D PK SK Sig)
    (hKem : S'.pqKEM = mlkemTransformKEM pke sampleMsg sampleSeed GMap HMap JMap)
    (hg : S'.g ≠ 0) (hSig : S'.SigCorrect)
    (hpke : ∀ keys ∈ (ProbComp.eval pke.keyGen).support,
      ∀ m ∈ (ProbComp.eval sampleMsg).support,
        pke.dec keys.2 (pke.encDet keys.1 m (GMap (m, HMap keys.1)).2) = some m) :
    ∀ out ∈ (ProbComp.eval S'.honestRun).support,
      ∃ tS ksS,
        out.serverOutput = some (tS, ksS) ∧
        out.clientOutput = some (tS, ksS) ∧
        tS.fin.cv.ch.tradShare ≠ 0 ∧
        tS.fin.cv.sh.tradShare ≠ 0 :=
  S'.tls13Hybrid_honest_agreement hg hSig
    (hKem ▸ mlkemTransformKEM_correct pke sampleMsg sampleSeed GMap HMap JMap hpke)

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- **Deterministic hybrid transcript-binding dichotomy**: distinct accepting transcripts sharing
`serverHandshakeTrafficSecret` yield either a `S.hash` collision on distinct framed `T_fin` bytes
or a valid `Finished` MAC on a distinct digest. -/
theorem tls13Hybrid_transcriptBinding_dichotomy
    {tC tS : HybridFullTranscript PQPK PQCT G R Aux Sig K} {sHTS : K}
    (hfinC : tC.finished = S.mac (S.deriveFinishedKey sHTS) (S.finHash tC.fin))
    (hfinS : tS.finished = S.mac (S.deriveFinishedKey sHTS) (S.finHash tS.fin))
    (hne : tC ≠ tS) :
    (S.wire.encodeFinTranscript tC.fin ≠ S.wire.encodeFinTranscript tS.fin ∧
      S.hash (S.wire.encodeFinTranscript tC.fin) = S.hash (S.wire.encodeFinTranscript tS.fin)) ∨
    (S.finHash tC.fin ≠ S.finHash tS.fin ∧
      tC.finished = S.mac (S.deriveFinishedKey sHTS) (S.finHash tC.fin)) := by
  have hfinNe : tC.fin ≠ tS.fin := fun hEq => hne <| by
    cases tC
    cases tS
    simp_all
  by_cases hHash : S.finHash tC.fin = S.finHash tS.fin
  · exact Or.inl ⟨fun he => hfinNe (S.wire.encodeFinTranscript_injective he), hHash⟩
  · exact Or.inr ⟨hHash, hfinC⟩

end Core

end TLS13HybridScheme

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
