/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Noise Protocol Framework (Noise XX) Handshake Core

Formalization of the Noise Protocol Framework (Noise XX, Perrin 2018) 3-message mutual
authenticated Diffie–Hellman handshake (`-> e`, `<- e, ee, s, es`, `-> s, se`) over an additive
`ZMod q`-module `G`:

* **Symmetric state & 3-message Noise XX execution (`NoiseSymmetricState`, `NoiseXXScheme`):**
  chaining-key/transcript-hash state `(ck, h)` with `mixHash`, `mixKey`, `split`, nonce-indexed
  AEAD static-key and payload encryption (`Cslib.Crypto.NonceCipher`), and
  `init1` / `resp1` / `init2` / `resp2`.
* **Exact honest-run agreement (`noiseXX_honest_agreement`):** under `NonceCipher.Correct`, honest
  initiator and responder derive identical peer static keys, handshake hash `h`, and split
  transport keys `(k₁, k₂)`.
* **Passive forward secrecy (`noiseXX_forwardSecrecy_adv_le`):** concrete bound in `ℝ≥0` against
  a passive eavesdropper when *both* static private keys `(s_i, s_r)` are compromised after session
  completion, reducing to `ddhAdvantage` on `(e_i, e_r)`, `KeyDerivation.advantage` on `ee` and
  `split`, and `PRF.advantage` on the `es` and `se` chaining steps (with every reduction drawing
  exponents via an explicit sampler `sampleExp : ProbComp (ZMod q)`).
* **Known-ephemeral Key-Compromise Impersonation (KCI) resistance
  (`noiseXX_kci_impersonation_adv_le`):** even when the responder's own static private key `s_r` is
  compromised *before* the handshake, an active known-ephemeral adversary choosing an ephemeral
  scalar `e_a` cannot impersonate the honest initiator `S_i` beyond `ddhAdvantage` on `(s_i, e_r)`
  plus dual-PRF advantage of `hkdf2` on `se` plus 0-query AEAD ciphertext forgery
  (`noiseAEADZeroForgeExperiment`).

## Scope

This module analyzes the single-session Noise XX handshake core at fixed group and primitive
parameters: the protocol experiments draw exact uniform scalars `$ᵗ ZMod q` matching
`Cslib.Crypto.ddhAdvantage`, while every explicit reduction and security bound is parameterized by
an arbitrary exponent sampler `sampleExp : ProbComp (ZMod q)` with `CloseTo` statistical-distance
transfer (enabling strict fair-coin PPT realization on odd prime-order groups). Handshake messages
carry explicit empty payloads, empty-payload message 1 (`-> e`) omits the trailing `MixHash("")`
step of Noise Rev 34 §5.3 consistently across `init1` and `resp1`, and KCI attackers are
known-ephemeral (`e_a : ZMod q`, avoiding snPRF-ODH on arbitrary adversarially-chosen group
points). Strict-PPT efficiency certificates for every reduction live in
`CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency`.

## References

* T. Perrin, *The Noise Protocol Framework*, Revision 34, July 2018, Sections 4–7.
* B. Dowling, P. Rösler, J. Schwenk, *Flexible Authenticated and Confidential Channel
  Establishment (fACCE): Analyzing the Noise Protocol Framework*, PKC 2019.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §§8.10.1,
  10.5, 11.5.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Nonce-indexed AEAD forgery experiment, symmetric state, and Noise XX execution -/

/-- Zero-query AEAD ciphertext-forgery experiment at fixed nonce `n` over `NonceCipher`: sample
a fresh key `k ← $ᵗ K`, run `forger` to produce `(ad, ct)`, and win iff `decrypt k ct ad n`
accepts. -/
@[expose] noncomputable def noiseAEADZeroForgeExperiment {K M D C : Type} [Fintype K]
    [Nonempty K] (E : NonceCipher K M D C ℕ) (n : ℕ) (forger : ProbComp (D × C)) :
    Experiment := do
  let k ← $ᵗ K
  let (ad, ct) ← forger
  return (E.decrypt k ct ad n).isSome

/-- Noise `SymmetricState` pairing the chaining key `ck` and running handshake hash `h`. -/
structure NoiseSymmetricState (K D : Type) where
  /-- Chaining key `ck`. -/
  chainingKey : K
  /-- Running handshake transcript hash `h`. -/
  handshakeHash : D
  deriving DecidableEq

/-- Fixed-parameter specification of the `Noise_XX` handshake core over an additive
`ZMod q`-module `G`. -/
structure NoiseXXScheme (G : Type) (q : ℕ) (K D CTStatic CTEmpty : Type) where
  /-- Group generator `g`. -/
  g : G
  /-- Initial chaining key `ck₀ = H(protocol_name)`. -/
  initChainingKey : K
  /-- Initial handshake hash `h₀ = H(ck₀ || prologue)`. -/
  initHash : D
  /-- Transcript hash chaining step `H(h || data)`. -/
  mixHashOp : D → List Byte → D
  /-- Two-output HKDF chaining step `HKDF(ck, dh) = (ck', temp_k)`. -/
  hkdf2 : K → G → K × K
  /-- Final transport-key derivation `Split(ck) = (k₁, k₂)`. -/
  splitOp : K → K × K
  /-- AEAD encrypting a static public key `s ∈ G` with AD `h` and `ℕ` nonce counter. -/
  aeadStatic : NonceCipher K G D CTStatic ℕ
  /-- AEAD authenticating an empty handshake payload with AD `h` and `ℕ` nonce counter. -/
  aeadEmpty : NonceCipher K Unit D CTEmpty ℕ
  /-- Wire serializer for group elements. -/
  encodeGroup : G → List Byte
  /-- Wire serializer for encrypted static public keys. -/
  encodeCTStatic : CTStatic → List Byte
  /-- Wire serializer for encrypted empty payloads. -/
  encodeCTEmpty : CTEmpty → List Byte

/-- Message 1 of `Noise_XX` (`-> e`): initiator's ephemeral public key `E_i`. -/
structure NoiseXXMsg1 (G : Type) where
  /-- Initiator ephemeral key `E_i = e_i • g`. -/
  ephemeral : G
  deriving DecidableEq

/-- Message 2 of `Noise_XX` (`<- e, ee, s, es`): responder's ephemeral key `E_r`, encrypted static
key `S_r`, and encrypted empty payload. -/
structure NoiseXXMsg2 (G CTStatic CTEmpty : Type) where
  /-- Responder ephemeral key `E_r = e_r • g`. -/
  ephemeral : G
  /-- AEAD encryption of responder static public key `S_r` under `k_ee`. -/
  encStatic : CTStatic
  /-- AEAD authentication of empty payload under `k_es`. -/
  encPayload : CTEmpty
  deriving DecidableEq

/-- Message 3 of `Noise_XX` (`-> s, se`): initiator's encrypted static key `S_i` and encrypted empty
payload. -/
structure NoiseXXMsg3 (CTStatic CTEmpty : Type) where
  /-- AEAD encryption of initiator static public key `S_i` under `k_es`. -/
  encStatic : CTStatic
  /-- AEAD authentication of empty payload under `k_se`. -/
  encPayload : CTEmpty
  deriving DecidableEq

/-- Full 3-message `Noise_XX` handshake transcript. -/
structure NoiseXXTranscript (G CTStatic CTEmpty : Type) where
  /-- Message 1 (`-> e`). -/
  msg1 : NoiseXXMsg1 G
  /-- Message 2 (`<- e, ee, s, es`). -/
  msg2 : NoiseXXMsg2 G CTStatic CTEmpty
  /-- Message 3 (`-> s, se`). -/
  msg3 : NoiseXXMsg3 CTStatic CTEmpty
  deriving DecidableEq

/-- Session output upon completing `Noise_XX`: authenticated peer static public key, final
handshake hash `h`, and split transport keys `(k₁, k₂)`. -/
structure NoiseXXSession (G K D : Type) where
  /-- Authenticated remote static public key. -/
  peerStatic : G
  /-- Final handshake hash `h`. -/
  handshakeHash : D
  /-- Transport key pair `(k₁, k₂)` from `split`. -/
  transportKeys : K × K
  deriving DecidableEq

namespace NoiseXXScheme

section Core

variable {G K D CTStatic CTEmpty : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
  (S : NoiseXXScheme G q K D CTStatic CTEmpty)

/-- Initial symmetric state `⟨initChainingKey, initHash⟩`. -/
@[expose] def initState : NoiseSymmetricState K D :=
  ⟨S.initChainingKey, S.initHash⟩

/-- `MixHash(data)`: update `h ← H(h || data)`. -/
@[expose] def mixHash (st : NoiseSymmetricState K D) (data : List Byte) :
    NoiseSymmetricState K D :=
  ⟨st.chainingKey, S.mixHashOp st.handshakeHash data⟩

/-- `MixKey(dh)`: compute `(ck', temp_k) = hkdf2 ck dh`, update `ck ← ck'`, and return `temp_k`. -/
@[expose] def mixKey (st : NoiseSymmetricState K D) (dh : G) :
    NoiseSymmetricState K D × K :=
  let (ck', k) := S.hkdf2 st.chainingKey dh
  (⟨ck', st.handshakeHash⟩, k)

/-- `Split()`: derive the transport key pair `(k₁, k₂) = splitOp ck`. -/
@[expose] def split (st : NoiseSymmetricState K D) : K × K :=
  S.splitOp st.chainingKey

/-- `Noise_XX` message 1 (`-> e`): initiator sends `E_i = e_i • g` and updates `h`. -/
@[expose] def init1 (eI : ZMod q) : NoiseXXMsg1 G × NoiseSymmetricState K D :=
  let ePub := eI • S.g
  (⟨ePub⟩, S.mixHash S.initState (S.encodeGroup ePub))

/-- `Noise_XX` message 2 (`<- e, ee, s, es`): responder processes `msg₁`, sends `msg₂`, and retains
the intermediate symmetric state and key `k_es` for decrypting `msg₃`. -/
@[expose] def resp1 (sR eR : ZMod q) (msg₁ : NoiseXXMsg1 G) :
    NoiseXXMsg2 G CTStatic CTEmpty × NoiseSymmetricState K D × K :=
  let st₁ := S.mixHash S.initState (S.encodeGroup msg₁.ephemeral)
  let eRPub := eR • S.g
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let (st₃, kEE) := S.mixKey st₂ (eR • msg₁.ephemeral)
  let ctSR := S.aeadStatic.encrypt kEE (sR • S.g) st₃.handshakeHash 0
  let st₄ := S.mixHash st₃ (S.encodeCTStatic ctSR)
  let (st₅, kES) := S.mixKey st₄ (sR • msg₁.ephemeral)
  let ctP₂ := S.aeadEmpty.encrypt kES () st₅.handshakeHash 0
  let st₆ := S.mixHash st₅ (S.encodeCTEmpty ctP₂)
  (⟨eRPub, ctSR, ctP₂⟩, st₆, kES)

/-- `Noise_XX` message 3 (`-> s, se`): initiator authenticates `msg₂`, sends `msg₃`, and outputs
its completed `NoiseXXSession` (`none` if either AEAD decryption fails). Note that `ctP₂` uses
`(k_es, nonce = 0)` and `ctSI` uses `(k_es, nonce = 1)` per Noise Rev 34 §§5.1–5.3. -/
@[expose] def init2 (sI eI : ZMod q) (st₁ : NoiseSymmetricState K D)
    (msg₂ : NoiseXXMsg2 G CTStatic CTEmpty) :
    Option (NoiseXXMsg3 CTStatic CTEmpty × NoiseXXSession G K D) :=
  let st₂ := S.mixHash st₁ (S.encodeGroup msg₂.ephemeral)
  let (st₃, kEE) := S.mixKey st₂ (eI • msg₂.ephemeral)
  match S.aeadStatic.decrypt kEE msg₂.encStatic st₃.handshakeHash 0 with
  | none => none
  | some sRPub =>
    let st₄ := S.mixHash st₃ (S.encodeCTStatic msg₂.encStatic)
    let (st₅, kES) := S.mixKey st₄ (eI • sRPub)
    match S.aeadEmpty.decrypt kES msg₂.encPayload st₅.handshakeHash 0 with
    | none => none
    | some () =>
      let st₆ := S.mixHash st₅ (S.encodeCTEmpty msg₂.encPayload)
      let ctSI := S.aeadStatic.encrypt kES (sI • S.g) st₆.handshakeHash 1
      let st₇ := S.mixHash st₆ (S.encodeCTStatic ctSI)
      let (st₈, kSE) := S.mixKey st₇ (sI • msg₂.ephemeral)
      let ctP₃ := S.aeadEmpty.encrypt kSE () st₈.handshakeHash 0
      let st₉ := S.mixHash st₈ (S.encodeCTEmpty ctP₃)
      some (⟨ctSI, ctP₃⟩, ⟨sRPub, st₉.handshakeHash, S.split st₉⟩)

/-- `Noise_XX` responder finalization on `msg₃`: decrypts `S_i` at `(k_es, nonce = 1)`, mixes
`se = e_r • S_i`, verifies the final AEAD payload at `(k_se, nonce = 0)`, and splits transport
keys. -/
@[expose] def resp2 (eR : ZMod q) (kES : K) (st₆ : NoiseSymmetricState K D)
    (msg₃ : NoiseXXMsg3 CTStatic CTEmpty) : Option (NoiseXXSession G K D) :=
  match S.aeadStatic.decrypt kES msg₃.encStatic st₆.handshakeHash 1 with
  | none => none
  | some sIPub =>
    let st₇ := S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)
    let (st₈, kSE) := S.mixKey st₇ (eR • sIPub)
    match S.aeadEmpty.decrypt kSE msg₃.encPayload st₈.handshakeHash 0 with
    | none => none
    | some () =>
      let st₉ := S.mixHash st₈ (S.encodeCTEmpty msg₃.encPayload)
      some ⟨sIPub, st₉.handshakeHash, S.split st₉⟩

/-- Honest `Noise_XX` run outcome for fixed scalars `(sI, sR, eI, eR)`. -/
structure HonestOutcome (G K D CTStatic CTEmpty : Type) where
  /-- Initiator static public key `sI • g`. -/
  initStatic : G
  /-- Responder static public key `sR • g`. -/
  respStatic : G
  /-- Initiator session output (`none` on failure). -/
  initSession : Option (NoiseXXSession G K D)
  /-- Responder session output (`none` on failure). -/
  respSession : Option (NoiseXXSession G K D)
  /-- Executed 3-message transcript when `init2` succeeded. -/
  transcript : Option (NoiseXXTranscript G CTStatic CTEmpty)

/-- Deterministic honest 3-message `Noise_XX` execution for scalars `(sI, sR, eI, eR)`. -/
@[expose] def honestExec (sI sR eI eR : ZMod q) :
    HonestOutcome G K D CTStatic CTEmpty :=
  let (msg₁, st₁) := S.init1 eI
  let (msg₂, st₆, kES) := S.resp1 sR eR msg₁
  match S.init2 sI eI st₁ msg₂ with
  | none => ⟨sI • S.g, sR • S.g, none, none, none⟩
  | some (msg₃, sessI) =>
    ⟨sI • S.g, sR • S.g, some sessI, S.resp2 eR kES st₆ msg₃, some ⟨msg₁, msg₂, msg₃⟩⟩

/-- **Exact honest-run key and handshake-hash agreement (`noiseXX_honest_agreement`)**: under
AEAD correctness, every honest `Noise_XX` execution completes on both sides with matching peer
static public keys, identical final handshake hash `h`, and identical transport keys `(k₁, k₂)`. -/
theorem noiseXX_honest_agreement (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (sI sR eI eR : ZMod q) :
    ∃ sessI sessR,
      (S.honestExec sI sR eI eR).initSession = some sessI ∧
      (S.honestExec sI sR eI eR).respSession = some sessR ∧
      sessI.peerStatic = sR • S.g ∧
      sessR.peerStatic = sI • S.g ∧
      sessI.handshakeHash = sessR.handshakeHash ∧
      sessI.transportKeys = sessR.transportKeys := by
  have hee : eI • (eR • S.g) = eR • (eI • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  have hes : eI • (sR • S.g) = sR • (eI • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  have hse : eR • (sI • S.g) = sI • (eR • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  rcases h1 : S.hkdf2 S.initChainingKey (eR • (eI • S.g)) with ⟨ckEE, kEE⟩
  rcases h2 : S.hkdf2 ckEE (sR • (eI • S.g)) with ⟨ckES, kES⟩
  rcases h3 : S.hkdf2 ckES (sI • (eR • S.g)) with ⟨ckSE, kSE⟩
  dsimp only [NonceCipher.Correct] at hS hE
  simp [honestExec, init1, resp1, init2, resp2, mixKey, mixHash, split, initState,
    hee, hes, hse, h1, h2, h3, hS, hE]

end Core

/-! ### 2. Forward Secrecy (post-handshake compromise of both static keys) -/

/-- Forward-secrecy adversary view for `Noise_XX`: receives both compromised static private keys
`(sI, sR)`, the complete 3-message transcript, the final handshake hash `h`, and the challenge
transport key pair `(k₁, k₂)`. -/
structure NoiseXXFSView (G : Type) (q : ℕ) (K D CTStatic CTEmpty : Type) where
  /-- Compromised initiator static private key `s_i`. -/
  initStaticPriv : ZMod q
  /-- Compromised responder static private key `s_r`. -/
  respStaticPriv : ZMod q
  /-- Full 3-message handshake transcript. -/
  transcript : NoiseXXTranscript G CTStatic CTEmpty
  /-- Final handshake hash `h`. -/
  handshakeHash : D
  /-- Challenge transport key pair `(k₁, k₂)`. -/
  challengeKeys : K × K

/-- Forward-secrecy distinguisher against `Noise_XX`. -/
abbrev NoiseXXFSAdversary (G : Type) (q : ℕ) (K D CTStatic CTEmpty : Type) :=
  NoiseXXFSView G q K D CTStatic CTEmpty → ProbComp Bool

section ForwardSecrecy

variable {G K D CTStatic CTEmpty : Type} {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [Fintype K] [Nonempty K]
  (S : NoiseXXScheme G q K D CTStatic CTEmpty)

/-- Pure transcript-and-key builder for `Noise_XX` parameterized by the ephemeral public keys
`(eIPub, eRPub)`, static private keys `(sI, sR)`, and explicit `(ck_ee, k_ee)` output of the `ee`
step. Uses nonce `0` for `ctSR`/`ctP₂`/`ctP₃` and nonce `1` for `ctSI` (under `k_es`). -/
@[expose] def buildFromEE (sI sR : ZMod q) (eIPub eRPub : G) (ckEE kEE : K) :
    NoiseXXTranscript G CTStatic CTEmpty × D × K × K :=
  let st₁ := S.mixHash S.initState (S.encodeGroup eIPub)
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let st₃ : NoiseSymmetricState K D := ⟨ckEE, st₂.handshakeHash⟩
  let ctSR := S.aeadStatic.encrypt kEE (sR • S.g) st₃.handshakeHash 0
  let st₄ := S.mixHash st₃ (S.encodeCTStatic ctSR)
  let (st₅, kES) := S.mixKey st₄ (sR • eIPub)
  let ctP₂ := S.aeadEmpty.encrypt kES () st₅.handshakeHash 0
  let st₆ := S.mixHash st₅ (S.encodeCTEmpty ctP₂)
  let ctSI := S.aeadStatic.encrypt kES (sI • S.g) st₆.handshakeHash 1
  let st₇ := S.mixHash st₆ (S.encodeCTStatic ctSI)
  let (st₈, kSE) := S.mixKey st₇ (sI • eRPub)
  let ctP₃ := S.aeadEmpty.encrypt kSE () st₈.handshakeHash 0
  let st₉ := S.mixHash st₈ (S.encodeCTEmpty ctP₃)
  (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, st₉.handshakeHash, S.split st₉)

omit [NeZero q] [Fintype G] [Fintype K] [Nonempty K] in
/-- **Execution-to-builder equivalence (`honestExec_eq_buildFromEE`)**: under AEAD correctness,
honest 3-message `Noise_XX` execution (`honestExec`) produces the exact transcript, final handshake
hash, and split transport keys constructed by `buildFromEE` in `noiseXXFSExperiment`. -/
theorem honestExec_eq_buildFromEE (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (sI sR eI eR : ZMod q) :
    let (ckEE, kEE) := S.hkdf2 S.initChainingKey ((eI * eR) • S.g)
    let (tr, h, keys) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) ckEE kEE
    S.honestExec sI sR eI eR =
      ⟨sI • S.g, sR • S.g, some ⟨sR • S.g, h, keys⟩, some ⟨sI • S.g, h, keys⟩, some tr⟩ := by
  have hee : eI • (eR • S.g) = (eI * eR) • S.g := by rw [smul_smul]
  have heeR : eR • (eI • S.g) = (eI * eR) • S.g := by rw [smul_smul, mul_comm]
  have hes : eI • (sR • S.g) = sR • (eI • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  have hse : eR • (sI • S.g) = sI • (eR • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  rcases h1 : S.hkdf2 S.initChainingKey ((eI * eR) • S.g) with ⟨ckEE, kEE⟩
  rcases h2 : S.hkdf2 ckEE (sR • (eI • S.g)) with ⟨ckES, kES⟩
  rcases h3 : S.hkdf2 ckES (sI • (eR • S.g)) with ⟨ckSE, kSE⟩
  dsimp only [NonceCipher.Correct] at hS hE
  simp [honestExec, buildFromEE, init1, resp1, init2, resp2, mixKey, mixHash, split, initState,
    hee, heeR, hes, hse, h1, h2, h3, hS, hE]

/-- Pure transcript-and-key builder parameterized by `(ck_es, k_es)` after the `es` step. -/
@[expose] def buildFromES (sI sR : ZMod q) (eIPub eRPub : G) (kEE ckES kES : K) :
    NoiseXXTranscript G CTStatic CTEmpty × D × K × K :=
  let st₁ := S.mixHash S.initState (S.encodeGroup eIPub)
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let ctSR := S.aeadStatic.encrypt kEE (sR • S.g) st₂.handshakeHash 0
  let st₄ := S.mixHash st₂ (S.encodeCTStatic ctSR)
  let st₅ : NoiseSymmetricState K D := ⟨ckES, st₄.handshakeHash⟩
  let ctP₂ := S.aeadEmpty.encrypt kES () st₅.handshakeHash 0
  let st₆ := S.mixHash st₅ (S.encodeCTEmpty ctP₂)
  let ctSI := S.aeadStatic.encrypt kES (sI • S.g) st₆.handshakeHash 1
  let st₇ := S.mixHash st₆ (S.encodeCTStatic ctSI)
  let (st₈, kSE) := S.mixKey st₇ (sI • eRPub)
  let ctP₃ := S.aeadEmpty.encrypt kSE () st₈.handshakeHash 0
  let st₉ := S.mixHash st₈ (S.encodeCTEmpty ctP₃)
  (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, st₉.handshakeHash, S.split st₉)

/-- Pure transcript-and-key builder parameterized by `(ck_se, k_se)` after the `se` step. -/
@[expose] def buildFromSE (sI sR : ZMod q) (eIPub eRPub : G) (kEE kES ckSE kSE : K) :
    NoiseXXTranscript G CTStatic CTEmpty × D × K × K :=
  let st₁ := S.mixHash S.initState (S.encodeGroup eIPub)
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let ctSR := S.aeadStatic.encrypt kEE (sR • S.g) st₂.handshakeHash 0
  let st₄ := S.mixHash st₂ (S.encodeCTStatic ctSR)
  let ctP₂ := S.aeadEmpty.encrypt kES () st₄.handshakeHash 0
  let st₆ := S.mixHash st₄ (S.encodeCTEmpty ctP₂)
  let ctSI := S.aeadStatic.encrypt kES (sI • S.g) st₆.handshakeHash 1
  let st₇ := S.mixHash st₆ (S.encodeCTStatic ctSI)
  let ctP₃ := S.aeadEmpty.encrypt kSE () st₇.handshakeHash 0
  let st₉ : NoiseSymmetricState K D := ⟨ckSE, S.mixHashOp st₇.handshakeHash (S.encodeCTEmpty ctP₃)⟩
  (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, st₉.handshakeHash, S.split st₉)

/-- Forward-secrecy experiment for `Noise_XX` (`ideal = false`: real split transport keys;
`ideal = true`: independent uniform transport keys). Both static keys `(sI, sR)` are handed to
`A` after handshake completion. -/
@[expose] noncomputable def noiseXXFSExperiment
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (ideal : Bool) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let (ckEE, kEE) := S.hkdf2 S.initChainingKey ((eI * eR) • S.g)
  let (tr, h, keys) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) ckEE kEE
  if ideal then
    let kRand ← $ᵗ (K × K)
    A ⟨sI, sR, tr, h, kRand⟩
  else
    A ⟨sI, sR, tr, h, keys⟩

/-- **DDH reduction (`noiseXXFSToDDH`)**: embeds `(X, Y, Z)` into `(E_i, E_r, ee)` while sampling
`(sI, sR)` via `sampleExp` so `es = sR • X` and `se = sI • Y` require neither `e_i` nor `e_r`.
`ideal = false` hands `A` the derived transport keys; `ideal = true` hands independent uniform
transport keys for the reverse walk. -/
@[expose] noncomputable def noiseXXFSToDDH (sampleExp : ProbComp (ZMod q))
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (ideal : Bool) (X Y Z : G) : Experiment := do
  let sI ← sampleExp
  let sR ← sampleExp
  let (ckEE, kEE) := S.hkdf2 S.initChainingKey Z
  let (tr, h, keys) := S.buildFromEE sI sR X Y ckEE kEE
  if ideal then
    let kRand ← $ᵗ (K × K)
    A ⟨sI, sR, tr, h, kRand⟩
  else
    A ⟨sI, sR, tr, h, keys⟩

/-- **KDF reduction on `ee` (`noiseXXFSToEeKDF`)**: draws exponents via `sampleExp`, receives
candidate `(ck_ee, k_ee)`, and outputs the real (`ideal = false`) or uniform-key (`ideal = true`)
view. -/
@[expose] noncomputable def noiseXXFSToEeKDF (sampleExp : ProbComp (ZMod q))
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (ideal : Bool) (out : K × K) :
    Experiment := do
  let sI ← sampleExp
  let sR ← sampleExp
  let eI ← sampleExp
  let eR ← sampleExp
  let (tr, h, keys) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) out.1 out.2
  if ideal then
    let kRand ← $ᵗ (K × K)
    A ⟨sI, sR, tr, h, kRand⟩
  else
    A ⟨sI, sR, tr, h, keys⟩

/-- **PRF reduction on `es` (`noiseXXFSToEsPRF`)**: draws exponents via `sampleExp` and queries
`hkdf2(ck_ee, ·)` at `s_r • E_i`. -/
@[expose] noncomputable def noiseXXFSToEsPRF (sampleExp : ProbComp (ZMod q))
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (ideal : Bool) :
    ProbOracleComp (fun _ : G => K × K) Bool := do
  let sI ← ProbOracleComp.sample sampleExp
  let sR ← ProbOracleComp.sample sampleExp
  let eI ← ProbOracleComp.sample sampleExp
  let eR ← ProbOracleComp.sample sampleExp
  let kEE ← ProbOracleComp.sample ($ᵗ K)
  let (ckES, kES) ← ProbOracleComp.query (sR • (eI • S.g))
  let (tr, h, keys) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE ckES kES
  if ideal then
    let kRand ← ProbOracleComp.sample ($ᵗ (K × K))
    ProbOracleComp.sample (A ⟨sI, sR, tr, h, kRand⟩)
  else
    ProbOracleComp.sample (A ⟨sI, sR, tr, h, keys⟩)

/-- **PRF reduction on `se` (`noiseXXFSToSePRF`)**: draws exponents via `sampleExp` and queries
`hkdf2(ck_es, ·)` at `s_i • E_r`. -/
@[expose] noncomputable def noiseXXFSToSePRF (sampleExp : ProbComp (ZMod q))
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (ideal : Bool) :
    ProbOracleComp (fun _ : G => K × K) Bool := do
  let sI ← ProbOracleComp.sample sampleExp
  let sR ← ProbOracleComp.sample sampleExp
  let eI ← ProbOracleComp.sample sampleExp
  let eR ← ProbOracleComp.sample sampleExp
  let kEE ← ProbOracleComp.sample ($ᵗ K)
  let kES ← ProbOracleComp.sample ($ᵗ K)
  let (ckSE, kSE) ← ProbOracleComp.query (sI • (eR • S.g))
  let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
  if ideal then
    let kRand ← ProbOracleComp.sample ($ᵗ (K × K))
    ProbOracleComp.sample (A ⟨sI, sR, tr, h, kRand⟩)
  else
    ProbOracleComp.sample (A ⟨sI, sR, tr, h, keys⟩)

/-- **KDF reduction on `split` (`noiseXXFSToSplitKDF`)**: draws exponents via `sampleExp`, receives
candidate transport keys `(k₁, k₂)`, and runs `A` on the rest of the ideal-`se` view. -/
@[expose] noncomputable def noiseXXFSToSplitKDF (sampleExp : ProbComp (ZMod q))
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (keys : K × K) : Experiment := do
  let sI ← sampleExp
  let sR ← sampleExp
  let eI ← sampleExp
  let eR ← sampleExp
  let kEE ← $ᵗ K
  let kES ← $ᵗ K
  let kSE ← $ᵗ K
  let (tr, h, _) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES S.initChainingKey kSE
  A ⟨sI, sR, tr, h, keys⟩

/-- Shared ideal-`se` experiment stage: draw scalars via `sampleExp` and intermediate keys
uniformly, then hand `A` either the derived (`ideal = false`) or uniform (`ideal = true`) keys. -/
private noncomputable def idealSEStage (sampleExp : ProbComp (ZMod q))
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (ideal : Bool) : Experiment := do
  let sI ← sampleExp
  let sR ← sampleExp
  let eI ← sampleExp
  let eR ← sampleExp
  let kEE ← $ᵗ K
  let kES ← $ᵗ K
  let ckSE ← $ᵗ K
  let kSE ← $ᵗ K
  let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
  if ideal then
    let kRand ← $ᵗ (K × K)
    A ⟨sI, sR, tr, h, kRand⟩
  else
    A ⟨sI, sR, tr, h, keys⟩

/-- Replacing the two uniform exponents `(a, b) ← $ᵗ ZMod q` in `ddhRandomExperiment q g D` by
`sampleExp` (`δ`-close to uniform) and pushing `c • g` through the bijection `c ↦ c • g` to `$ᵗ G`
changes the experiment by advantage at most `2 * δ`. -/
private theorem ddhRandom_advantage_sampleExp_le {G : Type} {q : ℕ} [NeZero q] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] {g : G} (hg : Function.Bijective fun c : ZMod q => c • g)
    {sampleExp : ProbComp (ZMod q)} {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (D : G → G → G → Experiment) :
    Game.advantage (ProbComp.eval (ddhRandomExperiment q g D))
      ((ProbComp.eval sampleExp).bind fun a => (ProbComp.eval sampleExp).bind fun b =>
        (PMF.uniformOfFintype G).bind fun Z => ProbComp.eval (D (a • g) (b • g) Z)) ≤ 2 * δ := by
  have hL : ProbComp.eval (ddhRandomExperiment q g D) =
      (PMF.uniformOfFintype (ZMod q)).bind fun a => (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype G).bind fun Z => ProbComp.eval (D (a • g) (b • g) Z) := by
    simp only [ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    peel_binds a b
    exact uniformOfFintype_bind_smul hg fun Z => ProbComp.eval (D (a • g) (b • g) Z)
  rw [hL]
  exact Game.closeTo_iff_advantage_le.mp <| by
    simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _

/-- Shared 4-hop chain (DDH → `ee` KDF → `es` PRF → `se` PRF) for branch `ideal : Bool` under
exponent sampler `sampleExp`, incurring at most `2 * δ` statistical-distance transfer. -/
private theorem noiseXX_fourHop_adv_le [DecidableEq G]
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) (ideal : Bool) :
    Game.advantage (ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXFSToDDH sampleExp A ideal)))
      (ProbComp.eval (S.idealSEStage sampleExp A ideal)) ≤
      ddhAdvantage q S.g (S.noiseXXFSToDDH sampleExp A ideal) +
      KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
        (S.hkdf2 S.initChainingKey) (PMF.uniformOfFintype (K × K))
        (fun _ out => ProbComp.eval (S.noiseXXFSToEeKDF sampleExp A ideal out)) +
      PRF.advantage S.hkdf2 (S.noiseXXFSToEsPRF sampleExp A ideal) +
      PRF.advantage S.hkdf2 (S.noiseXXFSToSePRF sampleExp A ideal) +
      2 * δ := by
  have h1 : Game.advantage
      (ProbComp.eval (ddhRandomExperiment q S.g (S.noiseXXFSToDDH sampleExp A ideal)))
      (KeyDerivation.realOutput (PMF.uniformOfFintype G) (fun _ => ()) (S.hkdf2 S.initChainingKey)
        (fun _ out => ProbComp.eval (S.noiseXXFSToEeKDF sampleExp A ideal out))) ≤ 2 * δ := by
    have hR : KeyDerivation.realOutput (PMF.uniformOfFintype G) (fun _ => ())
          (S.hkdf2 S.initChainingKey)
          (fun _ out => ProbComp.eval (S.noiseXXFSToEeKDF sampleExp A ideal out)) =
        (ProbComp.eval sampleExp).bind fun eI => (ProbComp.eval sampleExp).bind fun eR =>
          (PMF.uniformOfFintype G).bind fun Z =>
            ProbComp.eval (S.noiseXXFSToDDH sampleExp A ideal (eI • S.g) (eR • S.g) Z) := by
      simp only [KeyDerivation.realOutput, noiseXXFSToEeKDF, noiseXXFSToDDH, ProbComp.eval_bind]
      pmf_swap
    exact hR ▸ ddhRandom_advantage_sampleExp_le hg hExp _
  have h2 : KeyDerivation.idealOutput (PMF.uniformOfFintype G) (fun _ => ())
        (PMF.uniformOfFintype (K × K))
        (fun _ out => ProbComp.eval (S.noiseXXFSToEeKDF sampleExp A ideal out)) =
      ProbComp.eval (PRF.realExperiment S.hkdf2 (S.noiseXXFSToEsPRF sampleExp A ideal)) := by
    cases ideal
    all_goals
      simp only [KeyDerivation.idealOutput, PMF.bind_const, noiseXXFSToEeKDF, PRF.realExperiment,
        noiseXXFSToEsPRF, buildFromEE, buildFromES, mixKey, mixHash, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
      rw [← PMF.uniformOfFintype_prod]
      pmf_swap
  have h3 : ProbComp.eval (PRF.idealExperiment (S.noiseXXFSToEsPRF sampleExp A ideal)) =
      ProbComp.eval (PRF.realExperiment S.hkdf2 (S.noiseXXFSToSePRF sampleExp A ideal)) := by
    cases ideal
    all_goals
      simp only [PRF.eval_idealExperiment_eq_runWith_memoize, PRF.realExperiment, noiseXXFSToEsPRF,
        noiseXXFSToSePRF, buildFromES, buildFromSE, mixKey, mixHash, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
        memoize, List.lookup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm,
        show (fun x : Bool => x) = id from rfl, PMF.map_id]
      simp_rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm, Function.comp_def]
      pmf_hoist (occ := 2) (PMF.uniformOfFintype K)
  have h4 : ProbComp.eval (PRF.idealExperiment (S.noiseXXFSToSePRF sampleExp A ideal)) =
      ProbComp.eval (S.idealSEStage sampleExp A ideal) := by
    cases ideal
    all_goals
      simp only [PRF.eval_idealExperiment_eq_runWith_memoize, noiseXXFSToSePRF, idealSEStage,
        Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_query, memoize, List.lookup, ProbComp.eval_bind,
        ProbComp.eval_uniform, pmf_norm, show (fun x : Bool => x) = id from rfl, PMF.map_id]
      simp_rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm, Function.comp_def]
  rw [← h4]
  game_trans [ProbComp.eval (ddhRandomExperiment q S.g (S.noiseXXFSToDDH sampleExp A ideal)),
    KeyDerivation.realOutput (PMF.uniformOfFintype G) (fun _ => ()) (S.hkdf2 S.initChainingKey)
      (fun _ out => ProbComp.eval (S.noiseXXFSToEeKDF sampleExp A ideal out)),
    ProbComp.eval (PRF.realExperiment S.hkdf2 (S.noiseXXFSToEsPRF sampleExp A ideal)),
    ProbComp.eval (PRF.realExperiment S.hkdf2 (S.noiseXXFSToSePRF sampleExp A ideal))]
    using [le_rfl, h1, (by rw [← h2]), (by rw [← h3]), le_rfl]
  exact le_of_eq (by
    simp only [ddhAdvantage, KeyDerivation.advantage, PRF.advantage]
    ring)

/-- **Headline Theorem 3a (`noiseXX_forwardSecrecy_adv_le`) — Passive Forward Secrecy of
`Noise_XX`**: against a passive eavesdropper who compromises *both* static private keys `(s_i, s_r)`
after an honest handshake completes, the distinguishing advantage on the split transport keys
`(k₁, k₂)` is bounded in `ℝ≥0` by DDH on `(e_i, e_r)`, `ee` and `split` KDF advantage, `es`/`se`
PRF advantage (with every reduction drawing exponents via `sampleExp`), plus `8 * δ`
statistical-distance transfer. -/
theorem noiseXX_forwardSecrecy_adv_le [DecidableEq G]
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseXXFSAdversary G q K D CTStatic CTEmpty) :
    Experiment.advantage (S.noiseXXFSExperiment A false) (S.noiseXXFSExperiment A true) ≤
      (ddhAdvantage q S.g (S.noiseXXFSToDDH sampleExp A false) +
       KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
         (S.hkdf2 S.initChainingKey) (PMF.uniformOfFintype (K × K))
         (fun _ out => ProbComp.eval (S.noiseXXFSToEeKDF sampleExp A false out)) +
       PRF.advantage S.hkdf2 (S.noiseXXFSToEsPRF sampleExp A false) +
       PRF.advantage S.hkdf2 (S.noiseXXFSToSePRF sampleExp A false)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        S.splitOp (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF sampleExp A keys)) +
      (ddhAdvantage q S.g (S.noiseXXFSToDDH sampleExp A true) +
       KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
         (S.hkdf2 S.initChainingKey) (PMF.uniformOfFintype (K × K))
         (fun _ out => ProbComp.eval (S.noiseXXFSToEeKDF sampleExp A true out)) +
       PRF.advantage S.hkdf2 (S.noiseXXFSToEsPRF sampleExp A true) +
       PRF.advantage S.hkdf2 (S.noiseXXFSToSePRF sampleExp A true)) +
      8 * δ := by
  have hExpHop (ideal : Bool) :
      Game.advantage (ProbComp.eval (S.noiseXXFSExperiment A ideal))
        (ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXFSToDDH sampleExp A ideal))) ≤ 2 * δ := by
    have hDDH : ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXFSToDDH sampleExp A ideal)) =
        (ProbComp.eval sampleExp).bind fun sI =>
          (ProbComp.eval sampleExp).bind fun sR =>
            (PMF.uniformOfFintype (ZMod q)).bind fun eI =>
              (PMF.uniformOfFintype (ZMod q)).bind fun eR =>
                let (ckEE, kEE) := S.hkdf2 S.initChainingKey ((eI * eR) • S.g)
                let (tr, h, keys) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) ckEE kEE
                ProbComp.eval (if ideal then ($ᵗ (K × K) >>= fun kRand => A ⟨sI, sR, tr, h, kRand⟩)
                  else A ⟨sI, sR, tr, h, keys⟩) := by
      simp only [ddhRealExperiment, noiseXXFSToDDH, ProbComp.eval_bind, ProbComp.eval_uniform]
      pmf_swap with sI sR eI eR
      cases ideal <;> rfl
    rw [hDDH]
    refine Game.closeTo_iff_advantage_le.mp ?_
    simp only [noiseXXFSExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    have h2 := hExp.bind fun sI _ => hExp.bind_left fun sR =>
      (PMF.uniformOfFintype (ZMod q)).bind fun eI =>
        (PMF.uniformOfFintype (ZMod q)).bind fun eR =>
          let (ckEE, kEE) := S.hkdf2 S.initChainingKey ((eI * eR) • S.g)
          let (tr, h, keys) := S.buildFromEE sI sR (eI • S.g) (eR • S.g) ckEE kEE
          ProbComp.eval (if ideal then ($ᵗ (K × K) >>= fun kRand => A ⟨sI, sR, tr, h, kRand⟩)
            else A ⟨sI, sR, tr, h, keys⟩)
    cases ideal <;> simpa only [two_mul, ENNReal.coe_add] using h2
  have hSplitReal : ProbComp.eval (S.idealSEStage sampleExp A false) =
      KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
        (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF sampleExp A keys)) := by
    simp only [idealSEStage, KeyDerivation.realOutput, noiseXXFSToSplitKDF, buildFromSE, split,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
    pmf_hoist (occ := 3) (PMF.uniformOfFintype K)
  have hSplitIdeal : KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
        (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF sampleExp A keys)) =
      ProbComp.eval (S.idealSEStage sampleExp A true) := by
    simp only [idealSEStage, KeyDerivation.idealOutput, PMF.bind_const, noiseXXFSToSplitKDF,
      buildFromSE, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
    pmf_hoist (PMF.uniformOfFintype (K × K))
  rw [Experiment.advantage]
  game_trans [ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXFSToDDH sampleExp A false)),
    KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
      (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF sampleExp A keys)),
    KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
      (PMF.uniformOfFintype (K × K))
      (fun _ keys => ProbComp.eval (S.noiseXXFSToSplitKDF sampleExp A keys)),
    ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXFSToDDH sampleExp A true))]
    using [hExpHop false,
      hSplitReal ▸ S.noiseXX_fourHop_adv_le hg sampleExp hExp A false,
      le_rfl,
      hSplitIdeal ▸ (Game.advantage_comm _ _ ▸ S.noiseXX_fourHop_adv_le hg sampleExp hExp A true),
      Game.advantage_comm _ _ ▸ hExpHop true]
  exact le_of_eq (by
    simp only [KeyDerivation.advantage]
    ring)

end ForwardSecrecy

/-! ### 3. Key-Compromise Impersonation (KCI) resistance via `se` -/

/-- Active KCI adversary against `Noise_XX`: receives the honest initiator's static public key `S_i`
and the **compromised responder static private key `s_r`** before the handshake begins, chooses an
ephemeral scalar `e_a : ZMod q` (sending `E_a = e_a • g`), observes `msg₂`, and attempts to forge
`msg₃` so the honest responder accepts peer static key `S_i`. -/
structure NoiseXXKCIAdversary (G : Type) (q : ℕ) (CTStatic CTEmpty St₁ : Type) where
  /-- Given `(S_i, s_r)`, choose ephemeral scalar `e_a` and state `st₁`. -/
  phase1 : G → ZMod q → ProbComp (ZMod q × St₁)
  /-- Given `st₁` and responder flight `msg₂`, output forged `msg₃`. -/
  phase2 : St₁ → NoiseXXMsg2 G CTStatic CTEmpty → ProbComp (NoiseXXMsg3 CTStatic CTEmpty)

section KCI

variable {G K D CTStatic CTEmpty St₁ : Type} {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G] [Fintype K] [Nonempty K] [DecidableEq K]
  (S : NoiseXXScheme G q K D CTStatic CTEmpty)

/-- Responder `msg₂` computation from `(sR, E_r, e_a)` without needing `e_r`, using
`ee = e_a • E_r`. -/
@[expose] def resp1FromScalar (sR eA : ZMod q) (eRPub : G) :
    NoiseXXMsg2 G CTStatic CTEmpty × NoiseSymmetricState K D × K :=
  let eAPub := eA • S.g
  let st₁ := S.mixHash S.initState (S.encodeGroup eAPub)
  let st₂ := S.mixHash st₁ (S.encodeGroup eRPub)
  let (st₃, kEE) := S.mixKey st₂ (eA • eRPub)
  let ctSR := S.aeadStatic.encrypt kEE (sR • S.g) st₃.handshakeHash 0
  let st₄ := S.mixHash st₃ (S.encodeCTStatic ctSR)
  let (st₅, kES) := S.mixKey st₄ (sR • eAPub)
  let ctP₂ := S.aeadEmpty.encrypt kES () st₅.handshakeHash 0
  let st₆ := S.mixHash st₅ (S.encodeCTEmpty ctP₂)
  (⟨eRPub, ctSR, ctP₂⟩, st₆, kES)

omit [NeZero q] [Fintype G] [DecidableEq G] [Fintype K] [Nonempty K] [DecidableEq K] in
/-- `resp1FromScalar` matches `resp1` whenever the initiator's ephemeral share is `eA • g`. -/
theorem resp1_eq_resp1FromScalar (sR eR eA : ZMod q) :
    S.resp1 sR eR ⟨eA • S.g⟩ = S.resp1FromScalar sR eA (eR • S.g) := by
  simp only [resp1, resp1FromScalar, smul_smul, mul_comm]

/-- Known-ephemeral KCI impersonation experiment: responder static key `s_r` is leaked to `A`
upfront; `A` wins iff `resp2` accepts `msg₃` with authenticated peer static key equal to
`S_i = s_i • g`. -/
@[expose] noncomputable def noiseXXKCIExperiment
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let (eA, st₁) ← A.phase1 (sI • S.g) sR
  let (msg₂, st₆, kES) := S.resp1 sR eR ⟨eA • S.g⟩
  let msg₃ ← A.phase2 st₁ msg₂
  match S.resp2 eR kES st₆ msg₃ with
  | none => return false
  | some sess => return decide (sess.peerStatic = sI • S.g)

/-- **DDH reduction for KCI (`noiseXXKCIToDDH`)**: draws `sR` via `sampleExp` and embeds
`(S_i, E_r, Z)` into `(S_i, E_r, se)` while computing `ee = e_a • E_r` without knowing `e_r`. -/
@[expose] noncomputable def noiseXXKCIToDDH (sampleExp : ProbComp (ZMod q))
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) (X Y Z : G) : Experiment := do
  let sR ← sampleExp
  let (eA, st₁) ← A.phase1 X sR
  let (msg₂, st₆, kES) := S.resp1FromScalar sR eA Y
  let msg₃ ← A.phase2 st₁ msg₂
  match S.aeadStatic.decrypt kES msg₃.encStatic st₆.handshakeHash 1 with
  | none => return false
  | some sIPub =>
    if sIPub ≠ X then
      return false
    else
      let st₇ := S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)
      let (_, kSE) := S.mixKey st₇ Z
      return (S.aeadEmpty.decrypt kSE msg₃.encPayload st₇.handshakeHash 0).isSome

/-- **Dual-PRF reduction on `se` (`noiseXXKCIToDualPRF`)**: draws scalars via `sampleExp` and
treats `hkdf2` as a PRF keyed by its second argument `IKM = z ∈ G` queried at salt `ck_es ∈ K`. -/
@[expose] noncomputable def noiseXXKCIToDualPRF (sampleExp : ProbComp (ZMod q))
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) :
    ProbOracleComp (fun _ : K => K × K) Bool := do
  let sI ← ProbOracleComp.sample sampleExp
  let sR ← ProbOracleComp.sample sampleExp
  let eR ← ProbOracleComp.sample sampleExp
  let (eA, st₁) ← ProbOracleComp.sample (A.phase1 (sI • S.g) sR)
  let (msg₂, st₆, kES) := S.resp1FromScalar sR eA (eR • S.g)
  let msg₃ ← ProbOracleComp.sample (A.phase2 st₁ msg₂)
  match S.aeadStatic.decrypt kES msg₃.encStatic st₆.handshakeHash 1 with
  | none => return false
  | some sIPub =>
    if sIPub ≠ sI • S.g then
      return false
    else
      let st₇ := S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)
      let (_, kSE) ← ProbOracleComp.query st₇.chainingKey
      return (S.aeadEmpty.decrypt kSE msg₃.encPayload st₇.handshakeHash 0).isSome

/-- **0-query AEAD ciphertext forger for KCI (`noiseXXKCIToAEADForge`)**: draws scalars via
`sampleExp`, runs `A` against the honest responder prefix, and unconditionally outputs
`(h₇, msg₃.encPayload)` as a candidate forgery for `aeadEmpty` at nonce `0` under fresh key
`k_se`. -/
@[expose] noncomputable def noiseXXKCIToAEADForge (sampleExp : ProbComp (ZMod q))
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) : ProbComp (D × CTEmpty) := do
  let sI ← sampleExp
  let sR ← sampleExp
  let eR ← sampleExp
  let (eA, st₁) ← A.phase1 (sI • S.g) sR
  let (msg₂, st₆, _) := S.resp1FromScalar sR eA (eR • S.g)
  let msg₃ ← A.phase2 st₁ msg₂
  let st₇ := S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)
  return (st₇.handshakeHash, msg₃.encPayload)

/-- **Headline Theorem 3b (`noiseXX_kci_impersonation_adv_le`) — Known-Ephemeral KCI-Resistance
of `Noise_XX`**: even when the responder's own static private key `s_r` is leaked upfront to an
active known-ephemeral attacker `A` (choosing an explicit ephemeral scalar `e_a : ZMod q`), `A`'s
probability of impersonating the honest initiator `S_i` is bounded in `ℝ≥0` by DDH on `(s_i, e_r)`,
dual-PRF security of `hkdf2` keyed by the `se` DH input, and 0-query AEAD ciphertext integrity of
`aeadEmpty` at nonce `0` (with every reduction drawing exponents via `sampleExp`), plus `3 * δ`
statistical-distance transfer. -/
theorem noiseXX_kci_impersonation_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseXXKCIAdversary G q CTStatic CTEmpty St₁) :
    Experiment.succProbability (S.noiseXXKCIExperiment A) ≤
      ddhAdvantage q S.g (S.noiseXXKCIToDDH sampleExp A) +
      PRF.advantage (fun z ck => S.hkdf2 ck z) (S.noiseXXKCIToDualPRF sampleExp A) +
      Experiment.succProbability
        (noiseAEADZeroForgeExperiment S.aeadEmpty 0 (S.noiseXXKCIToAEADForge sampleExp A)) +
      3 * δ := by
  simp only [ddhAdvantage, Experiment.advantage, PRF.advantage]
  game_trans [ProbComp.eval (ddhRealExperiment q S.g (S.noiseXXKCIToDDH sampleExp A)),
    ProbComp.eval (ddhRandomExperiment q S.g (S.noiseXXKCIToDDH sampleExp A)),
    ProbComp.eval (PRF.realExperiment (fun z ck => S.hkdf2 ck z)
      (S.noiseXXKCIToDualPRF sampleExp A)),
    ProbComp.eval (PRF.idealExperiment (S.noiseXXKCIToDualPRF sampleExp A))]
    using [_, le_rfl, _, le_rfl, _]
  · let body (sR : ZMod q) : Game := (PMF.uniformOfFintype (ZMod q)).bind fun sI =>
      (PMF.uniformOfFintype (ZMod q)).bind fun eR =>
        ProbComp.eval (S.noiseXXKCIToDDH (pure sR) A (sI • S.g) (eR • S.g) ((sI * eR) • S.g))
    refine (congrArg₂ Game.advantage ?_ ?_).trans_le
      (Game.advantage_bind_le_of_closeTo hExp body)
    · simp only [noiseXXKCIExperiment, body, noiseXXKCIToDDH, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
      rw [PMF.bind_comm]
      peel_binds sR sI eR p₁
      rw [S.resp1_eq_resp1FromScalar]
      peel_binds msg₃
      simp only [resp2]
      cases S.aeadStatic.decrypt _ msg₃.encStatic _ 1 with
      | none => rfl
      | some sIPub =>
        by_cases heq : sIPub = sI • S.g <;>
          simp only [heq, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, mixKey,
            smul_smul, mul_comm] <;>
          cases S.aeadEmpty.decrypt _ msg₃.encPayload _ 0 <;> simp [heq, ProbComp.eval_pure]
    · simp only [ddhRealExperiment, body, noiseXXKCIToDDH, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
      pmf_swap
  · refine (congrArg (Game.advantage _) ?_).trans_le (ddhRandom_advantage_sampleExp_le hg hExp _)
    simp only [PRF.realExperiment, noiseXXKCIToDualPRF, noiseXXKCIToDDH, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample, pmf_norm]
    rw [PMF.bind_comm]
    peel_binds sI
    rw [PMF.bind_comm (ProbComp.eval sampleExp) (PMF.uniformOfFintype G)]
    peel_binds z
    rw [PMF.bind_comm]
    peel_binds eR sR p₁ msg₃
    cases S.aeadStatic.decrypt _ msg₃.encStatic _ 1 with
    | none => simp [ProbOracleComp.run_pure, pmf_norm]
    | some sIPub =>
      by_cases heq : sIPub = sI • S.g <;>
        simp [ne_eq, heq, mixKey, ProbOracleComp.run_query, ProbOracleComp.run_pure, pmf_norm]
  · refine (Game.advantage_pure_false _).trans_le (?_ : _ ≤ Game.succProbability
      (ProbComp.eval (noiseAEADZeroForgeExperiment S.aeadEmpty 0
        (S.noiseXXKCIToAEADForge sampleExp A))))
    simp only [PRF.eval_idealExperiment_eq_runWith_memoize, noiseAEADZeroForgeExperiment,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    simp only [noiseXXKCIToDualPRF, noiseXXKCIToAEADForge, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    repeat refine Game.succProbability_bind_mono_on_support _ fun _ _ => ?_
    cases S.aeadStatic.decrypt _ _ _ 1 <;> dsimp only
    · simp [ProbOracleComp.runWith_pure, Game.succProbability, PMF.pure_apply, pmf_norm]
    · split_ifs
      · simp [ProbOracleComp.runWith_pure, Game.succProbability, PMF.pure_apply, pmf_norm]
      · simp [ProbOracleComp.runWith_query, memoize, List.lookup, ← PMF.uniformOfFintype_prod,
          Function.comp_def, PMF.bind_const, pmf_norm]
  · exact le_of_eq (by ring)

end KCI

end NoiseXXScheme

/-! ### 4. Concrete finite non-vacuity witness (`G = ZMod 7`) -/

private def noiseZMod7Scheme :
    NoiseXXScheme (ZMod 7) 7 (ZMod 7) (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) where
  g := 1
  initChainingKey := 0
  initHash := 0
  mixHashOp h bs := h + (bs.length : ZMod 7)
  hkdf2 ck dh := (ck + dh + 1, ck + dh + 2)
  splitOp ck := (ck + 3, ck + 4)
  aeadStatic :=
    { encrypt := fun k pt ad n => (pt + k + (n : ZMod 7), k + (n : ZMod 7) + ad + pt)
      decrypt := fun k ct ad n =>
        let pt := ct.1 - k - (n : ZMod 7)
        if ct.2 = k + (n : ZMod 7) + ad + pt then some pt else none }
  aeadEmpty :=
    { encrypt := fun k _ ad n => (k + (n : ZMod 7) + ad, k + (n : ZMod 7) + ad + 1)
      decrypt := fun k ct ad n =>
        if ct = (k + (n : ZMod 7) + ad, k + (n : ZMod 7) + ad + 1) then some () else none }
  encodeGroup x := [⟨x.val, lt_trans x.val_lt (by decide)⟩]
  encodeCTStatic p :=
    [⟨p.1.val, lt_trans p.1.val_lt (by decide)⟩, ⟨p.2.val, lt_trans p.2.val_lt (by decide)⟩]
  encodeCTEmpty p :=
    [⟨p.1.val, lt_trans p.1.val_lt (by decide)⟩, ⟨p.2.val, lt_trans p.2.val_lt (by decide)⟩]

/-- Concrete non-vacuity witness on prime-order `G = ZMod 7` (`g = 1`): verifies nonce-indexed AEAD
correctness (`NonceCipher.Correct`), `noiseXX_honest_agreement`, `honestExec_eq_buildFromEE`,
`noiseXX_forwardSecrecy_adv_le`, and `noiseXX_kci_impersonation_adv_le`. -/
private example :
    let S := noiseZMod7Scheme
    let A : NoiseXXScheme.NoiseXXFSAdversary (ZMod 7) 7 (ZMod 7) (ZMod 7)
        (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) := fun _ => pure false
    let K : NoiseXXScheme.NoiseXXKCIAdversary (ZMod 7) 7 (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7)
        Unit := ⟨fun _ _ => pure (0, ()), fun _ _ => pure ⟨(0, 0), (0, 0)⟩⟩
    S.aeadStatic.Correct ∧ S.aeadEmpty.Correct ∧
      (∀ sI sR eI eR, ∃ sessI sessR,
        (S.honestExec sI sR eI eR).initSession = some sessI ∧
        (S.honestExec sI sR eI eR).respSession = some sessR ∧
        sessI.handshakeHash = sessR.handshakeHash ∧
        sessI.transportKeys = sessR.transportKeys) ∧
      (∃ bound : ℝ≥0,
        Experiment.advantage (S.noiseXXFSExperiment A false) (S.noiseXXFSExperiment A true) ≤
          bound ∧
        Experiment.advantage (S.noiseXXFSExperiment A false) (S.noiseXXFSExperiment A true) = 0) ∧
      (∃ bound : ℝ≥0,
        Experiment.succProbability (S.noiseXXKCIExperiment K) ≤ bound ∧
        Experiment.succProbability (S.noiseXXKCIExperiment K) = 0) := by
  intro S A K
  have hS : S.aeadStatic.Correct := fun k pt ad n => by
    simp only [S, noiseZMod7Scheme]
    have hpt : pt + k + (n : ZMod 7) - k - (n : ZMod 7) = pt := by ring
    simp [hpt]
  have hE : S.aeadEmpty.Correct := fun k pt ad n => by
    cases pt
    simp [S, noiseZMod7Scheme]
  have hbi : Function.Bijective fun c : ZMod 7 => c • S.g :=
    ⟨fun _ _ h => by simpa [S, noiseZMod7Scheme] using h,
     fun y => ⟨y, by simp [S, noiseZMod7Scheme]⟩⟩
  have hUnif : CloseTo (PMF.uniformOfFintype (ZMod 7)) (ProbComp.eval ($ᵗ ZMod 7)) (0 : ℝ≥0) := by
    simpa only [ProbComp.eval_uniform, ENNReal.coe_zero] using
      CloseTo.refl (PMF.uniformOfFintype (ZMod 7))
  refine ⟨hS, hE, fun sI sR eI eR => ?_,
    ⟨_, S.noiseXX_forwardSecrecy_adv_le hbi ($ᵗ ZMod 7) hUnif A, ?_⟩,
    ⟨_, S.noiseXX_kci_impersonation_adv_le hbi ($ᵗ ZMod 7) hUnif K, ?_⟩⟩
  · obtain ⟨sessI, sessR, h1, h2, _, _, h5, h6⟩ := S.noiseXX_honest_agreement hS hE sI sR eI eR
    exact ⟨sessI, sessR, h1, h2, h5, h6⟩
  · have hconst (b : Bool) : ProbComp.eval (S.noiseXXFSExperiment A b) = PMF.pure false := by
      cases b <;> simp only [NoiseXXScheme.noiseXXFSExperiment, A, pmf_norm, Bool.false_eq_true,
        ↓reduceIte, PMF.bind_const]
    rw [Experiment.advantage, hconst false, hconst true, Game.advantage_self]
  · have hEmptyNone (k ad : ZMod 7) : S.aeadEmpty.decrypt k (0, 0) ad 0 = none := by
      simp only [S, noiseZMod7Scheme, Nat.cast_zero, add_zero, Prod.mk.injEq, ite_eq_right_iff,
        reduceCtorEq, imp_false, not_and]
      intro h0 h1
      rw [← h0] at h1
      exact absurd h1 (by decide)
    have hResp2None (eR kES : ZMod 7) (st₆ : NoiseSymmetricState (ZMod 7) (ZMod 7)) :
        S.resp2 eR kES st₆ ⟨(0, 0), (0, 0)⟩ = none := by
      simp only [NoiseXXScheme.resp2]
      cases S.aeadStatic.decrypt kES (0, 0) st₆.handshakeHash 1 <;> simp [hEmptyNone]
    have hK0 : ProbComp.eval (S.noiseXXKCIExperiment K) = PMF.pure false := by
      simp only [NoiseXXScheme.noiseXXKCIExperiment, K, hResp2None, pmf_norm, PMF.bind_const]
    rw [Experiment.succProbability, hK0]
    simp [Game.succProbability]

end Cslib.Crypto.Protocols.Handshake
