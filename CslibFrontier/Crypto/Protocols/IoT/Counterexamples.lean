/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSpec
public import CslibFrontier.Crypto.Protocols.IoT.GroupOSCORESpec
import CslibFrontier.Probability.PMF.Bind

/-!
# Defensive Counterexample Theorems for Group OSCORE and EDHOC Specification Checks

This module proves minimal, machine-checked defensive mathematical counterexamples showing exact
security breaks when critical RFC 10021 Group OSCORE or RFC 9528 EDHOC checks are omitted:

1. **Group OSCORE nonce-padding and mode-separation breaks:**
   * `brokenOSCORENonceNoLengthByte_collision`: omitting the 1-byte `S = |Sender ID|` length prefix
     from RFC 8613 §5.2 / RFC 10021 nonce padding causes distinct senders `[]` and `[0x00]` to
     collide on the exact same AEAD nonce for every `Common IV` of length `≥ 6` and every
     `Partial IV < 256 ^ 5`.
   * `brokenOSCORENonceNoSenderID_collision`: omitting `Sender ID` from the nonce causes any two
     distinct senders at the same `Partial IV` to collide on the same nonce.
   * `streamXORCipher_nonceReuse_plaintext_xor_leak` and
     `brokenGroupOSCORE_noModeSeparation_collision`: on any keystream-XOR cipher (modeling CTR /
     CCM / ChaCha20 encryption), sharing `(key, nonce)` across Group Mode and Pairwise Mode (when
     HKDF mode separation is omitted) leaks `m_group ⊕ m_pairwise` deterministically and gives a
     concrete 2-query distinguisher advantage `1`
     (`brokenGroupOSCORE_crossMode_cpa_advantage_eq_one`).
2. **EDHOC transcript-binding breaks (Unknown Key-Share and EAD desynchronization):**
   * `brokenEDHOC_noIdCred_uks_attack`: when `context_2` and `TH_3` omit `ID_CRED_R` binding, an
     active MITM replacing `ID_CRED_R` with any `rogueIdCredR ≠ idCredR` causes both honest parties
     to accept with identical `PRK_out` while disagreeing on the authenticated peer identity
     (`Experiment.succProbability = 1`).
   * `brokenEDHOC_noEAD_desync_attack`: when `context_2` and `TH_3` omit `EAD_2` binding, an
     active MITM tampering with `EAD_2` causes both honest parties to accept with identical
     `PRK_out` while disagreeing on `EAD_2` (`Experiment.succProbability = 1`).

## Main definitions

* `Cslib.Crypto.Protocols.IoT.brokenOSCORENonceNoLengthByte`,
  `Cslib.Crypto.Protocols.IoT.brokenOSCORENonceNoSenderID`: flawed Group OSCORE nonce variants
  omitting `S` or `Sender ID`.
* `Cslib.Crypto.Protocols.IoT.streamXORCipher`,
  `Cslib.Crypto.Protocols.IoT.brokenCrossModeExperiment`,
  `Cslib.Crypto.Protocols.IoT.crossModeCollisionDistinguisher`: stream-XOR model and cross-mode
  collision distinguishing game.
* `Cslib.Crypto.Protocols.IoT.BrokenEDHOCNoIdCredScheme`,
  `Cslib.Crypto.Protocols.IoT.brokenEDHOCNoIdCredUKSExperiment`,
  `Cslib.Crypto.Protocols.IoT.BrokenEDHOCNoEADScheme`,
  `Cslib.Crypto.Protocols.IoT.brokenEDHOCNoEADDesyncExperiment`: flawed EDHOC transcript-binding
  models and active MITM experiments.

## Main results

* `Cslib.Crypto.Protocols.IoT.brokenOSCORENonceNoLengthByte_collision`,
  `Cslib.Crypto.Protocols.IoT.brokenOSCORENonceNoSenderID_collision`: deterministic nonce
  collisions.
* `Cslib.Crypto.Protocols.IoT.streamXORCipher_nonceReuse_plaintext_xor_leak`,
  `Cslib.Crypto.Protocols.IoT.brokenGroupOSCORE_noModeSeparation_collision`,
  `Cslib.Crypto.Protocols.IoT.brokenGroupOSCORE_crossMode_cpa_advantage_eq_one`: deterministic
  two-time-pad plaintext XOR leak and exact advantage-`1` cross-mode CPA break.
* `Cslib.Crypto.Protocols.IoT.brokenEDHOC_noIdCred_uks_attack`: exact probability-`1` Unknown
  Key-Share (UKS) attack when `ID_CRED_R` is omitted from `context_2`/`TH_3`.
* `Cslib.Crypto.Protocols.IoT.brokenEDHOC_noEAD_desync_attack`: exact probability-`1` EAD
  transcript-desynchronization attack when `EAD_2` is omitted from `context_2`/`TH_3`.
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ## 1. Group OSCORE Nonce-Collision and Cross-Mode Separation Counterexamples -/

/-- Flawed OSCORE nonce construction omitting the 1-byte `S = |Sender ID|` length prefix:
`Common IV ⊕ (0-pad(nonceLen - 5 - |Sender ID|) ∥ Sender ID ∥ pad₅(Partial IV))`. -/
@[expose] def brokenOSCORENonceNoLengthByte (commonIV senderID : List Byte) (piv : ℕ) :
    Option (List Byte) :=
  if 6 ≤ commonIV.length ∧ senderID.length ≤ commonIV.length - 5 then
    (i2osp 5 piv).map fun pivBytes =>
      let pad := List.replicate (commonIV.length - 5 - senderID.length) (0 : Byte)
      xorBytes commonIV (pad ++ senderID ++ pivBytes)
  else
    none

/-- **Defensive Counterexample 1a (missing `S` length byte):** omitting the leading length byte
`S = |Sender ID|` from RFC 8613 §5.2 / RFC 10021 causes distinct sender IDs `[]` and `[0x00]` to
produce the exact same AEAD nonce for every `Common IV` of length `≥ 6` and `piv < 256 ^ 5`. -/
theorem brokenOSCORENonceNoLengthByte_collision (commonIV : List Byte) (piv : ℕ)
    (hlen : 6 ≤ commonIV.length) (hpiv : piv < 256 ^ 5) :
    ∃ nonce,
      brokenOSCORENonceNoLengthByte commonIV [] piv = some nonce ∧
      brokenOSCORENonceNoLengthByte commonIV [0x00] piv = some nonce := by
  obtain ⟨pivBytes, hp⟩ :=
    Option.isSome_iff_exists.mp (i2osp_isSome_iff (len := 5) |>.mpr hpiv)
  have hpad : List.replicate (commonIV.length - 5 - 0) (0 : Byte) ++ [] =
      List.replicate (commonIV.length - 5 - 1) (0 : Byte) ++ [0x00] := by
    have hk : commonIV.length - 5 = (commonIV.length - 5 - 1) + 1 := by omega
    rw [Nat.sub_zero, List.append_nil, hk, List.replicate_succ', Nat.add_sub_cancel]
  refine ⟨xorBytes commonIV (List.replicate (commonIV.length - 5) (0 : Byte) ++ pivBytes), ?_, ?_⟩
  · have hle0 : 0 ≤ commonIV.length - 5 := Nat.zero_le _
    simp only [brokenOSCORENonceNoLengthByte, List.length_nil, hlen, hle0, and_self, ↓reduceIte,
      hp, Option.map_some, Nat.sub_zero, List.append_nil]
  · have hle1 : 1 ≤ commonIV.length - 5 := by omega
    simp only [brokenOSCORENonceNoLengthByte, List.length_singleton, hlen, hle1, and_self,
      ↓reduceIte, hp, Option.map_some]
    rw [← hpad, Nat.sub_zero, List.append_nil]

/-- Flawed OSCORE nonce construction omitting `Sender ID` entirely:
`Common IV ⊕ (0-pad(nonceLen - 5) ∥ pad₅(Partial IV))`. -/
@[expose] def brokenOSCORENonceNoSenderID (commonIV : List Byte) (_senderID : List Byte)
    (piv : ℕ) : Option (List Byte) :=
  if 5 ≤ commonIV.length then
    (i2osp 5 piv).map fun pivBytes =>
      xorBytes commonIV (List.replicate (commonIV.length - 5) (0 : Byte) ++ pivBytes)
  else
    none

/-- **Defensive Counterexample 1b (missing `Sender ID`):** omitting `Sender ID` from the nonce
causes any two distinct senders `sid₁ ≠ sid₂` at the same `Partial IV` to reuse the exact same
AEAD nonce. -/
theorem brokenOSCORENonceNoSenderID_collision (commonIV sid₁ sid₂ : List Byte) (piv : ℕ)
    (hlen : 5 ≤ commonIV.length) (hpiv : piv < 256 ^ 5) :
    ∃ nonce,
      brokenOSCORENonceNoSenderID commonIV sid₁ piv = some nonce ∧
      brokenOSCORENonceNoSenderID commonIV sid₂ piv = some nonce := by
  obtain ⟨pivBytes, hp⟩ :=
    Option.isSome_iff_exists.mp (i2osp_isSome_iff (len := 5) |>.mpr hpiv)
  refine ⟨xorBytes commonIV (List.replicate (commonIV.length - 5) (0 : Byte) ++ pivBytes), ?_, ?_⟩
  · simp only [brokenOSCORENonceNoSenderID, hlen, ↓reduceIte, hp, Option.map_some]
  · simp only [brokenOSCORENonceNoSenderID, hlen, ↓reduceIte, hp, Option.map_some]

/-- Canonical keystream-XOR cipher modeling CTR / CCM / ChaCha20 encryption under keystream
generator `ks : K → N → List Byte`. -/
@[expose] def streamXORCipher {K N : Type} (ks : K → N → List Byte) :
    NonceCipher K (List Byte) (List Byte) (List Byte) N where
  encrypt k m _ad nonce := xorBytes m (ks k nonce)
  decrypt k c _ad nonce := some (xorBytes c (ks k nonce))

/-- **Two-time-pad plaintext XOR leak:** whenever a keystream-XOR cipher encrypts `m₁` and `m₂`
with `m₁.length ≤ |ks k nonce|` under the same `(k, nonce)`, XORing the two ciphertexts cancels
the keystream and recovers `m₁ ⊕ m₂` deterministically. -/
theorem streamXORCipher_nonceReuse_plaintext_xor_leak {K N : Type} (ks : K → N → List Byte)
    (k : K) (nonce : N) (m₁ m₂ ad₁ ad₂ : List Byte)
    (hLe : m₁.length ≤ (ks k nonce).length) :
    xorBytes ((streamXORCipher ks).encrypt k m₁ ad₁ nonce)
      ((streamXORCipher ks).encrypt k m₂ ad₂ nonce) = xorBytes m₁ m₂ := by
  simp only [streamXORCipher]
  have hStep :
      xorBytes (xorBytes m₁ (ks k nonce)) (xorBytes m₂ (ks k nonce)) =
        xorBytes (xorBytes (xorBytes m₁ (ks k nonce)) (ks k nonce)) m₂ := by
    rw [xorBytes_comm m₂ (ks k nonce), ← xorBytes_assoc]
  rw [hStep, xorBytes_cancel_right hLe]

/-- **Defensive Counterexample 1c (omitted Group-vs-Pairwise mode separation):** if Pairwise Mode
omits HKDF mode separation and reuses the Group Mode `Sender Key` with the same `groupOSCORENonce`,
then for any valid `(keyLen, ivLen, senderID, piv)` within the RFC 5869 expand bound, the derived
`(commonIV, key, nonce)` exist and encrypting `mGroup` and `mPairwise` under that `(key, nonce)`
deterministically leaks `xorBytes mGroup mPairwise`. -/
theorem brokenGroupOSCORE_noModeSeparation_collision
    (suite : EDHOCHashKDF) (ks : List Byte → List Byte → List Byte)
    (masterSecret masterSalt gid senderID : List Byte) (algAead keyLen ivLen piv : ℕ)
    (mGroup mPairwise adGroup adPairwise : List Byte)
    (hKeyBound : keyLen ≤ suite.maxExpandLen) (hIvBound : ivLen ≤ suite.maxExpandLen)
    (hIv : 7 ≤ ivLen) (hSid : senderID.length ≤ ivLen - 6) (hSid256 : senderID.length < 256)
    (hPiv : piv < 256 ^ 5)
    (hLe : ∀ commonIV key nonce,
      groupOSCOREDeriveCommonIV suite masterSecret masterSalt (some gid) algAead ivLen =
        some commonIV →
      groupOSCOREDeriveSenderKey suite masterSecret masterSalt senderID (some gid) algAead keyLen =
        some key →
      groupOSCORENonce commonIV senderID piv = some nonce →
      mGroup.length ≤ (ks key nonce).length) :
    ∃ commonIV key nonce,
      groupOSCOREDeriveCommonIV suite masterSecret masterSalt (some gid) algAead ivLen =
        some commonIV ∧
      groupOSCOREDeriveSenderKey suite masterSecret masterSalt senderID (some gid) algAead keyLen =
        some key ∧
      groupOSCORENonce commonIV senderID piv = some nonce ∧
      xorBytes ((streamXORCipher ks).encrypt key mGroup adGroup nonce)
        ((streamXORCipher ks).encrypt key mPairwise adPairwise nonce) =
        xorBytes mGroup mPairwise := by
  obtain ⟨commonIV, hCommonIV⟩ := Option.isSome_iff_exists.mp
    ((suite.toByteKDF.expand_isSome_iff _ _ ivLen).mpr hIvBound)
  obtain ⟨key, hKey⟩ := Option.isSome_iff_exists.mp
    ((suite.toByteKDF.expand_isSome_iff _ _ keyLen).mpr hKeyBound)
  have hLenIV : commonIV.length = ivLen := KDF.ByteKDF.length_of_expand_eq_some hCommonIV
  obtain ⟨pivBytes, hpiv⟩ :=
    Option.isSome_iff_exists.mp ((i2osp_isSome_iff (len := 5) (n := piv)).mpr hPiv)
  have hCond : 7 ≤ commonIV.length ∧ senderID.length ≤ commonIV.length - 6 ∧
      senderID.length < 256 := ⟨hLenIV ▸ hIv, hLenIV ▸ hSid, hSid256⟩
  let raw : List Byte := ⟨senderID.length, hSid256⟩ ::
    (List.replicate (commonIV.length - 6 - senderID.length) (0 : Byte) ++ senderID ++ pivBytes)
  have hRaw : groupOSCORENonceRaw commonIV.length senderID piv = some raw := by
    unfold groupOSCORENonceRaw
    split_ifs
    rw [hpiv]
    rfl
  refine ⟨commonIV, key, xorBytes commonIV raw, hCommonIV, hKey, ?_, ?_⟩
  · simp only [groupOSCORENonce, hRaw, Option.map_some]
  · exact streamXORCipher_nonceReuse_plaintext_xor_leak ks _ _ mGroup mPairwise adGroup adPairwise
      (hLe commonIV key _ hCommonIV hKey (by simp only [groupOSCORENonce, hRaw, Option.map_some]))

/-- Cross-mode IND-CPA experiment without mode separation: sample a key `k ← sampleKey`, expose
one Group Mode ciphertext encrypting `mGroup` at `nonce`, and challenge on Pairwise Mode
encrypting `if bit then m₁ else m₀` under the exact same unseparated `(k, nonce)`. -/
@[expose] def brokenCrossModeExperiment {K N : Type} (sampleKey : ProbComp K)
    (ks : K → N → List Byte) (nonce : N) (mGroup m₀ m₁ adGroup adPairwise : List Byte)
    (D : List Byte → List Byte → ProbComp Bool) (bit : Bool) : Experiment := do
  let k ← sampleKey
  let cGroup := (streamXORCipher ks).encrypt k mGroup adGroup nonce
  let cChal :=
    (streamXORCipher ks).encrypt k (if bit then m₁ else m₀) adPairwise nonce
  D cGroup cChal

/-- Explicit deterministic distinguisher for `brokenCrossModeExperiment`: checks whether
`xorBytes cGroup cChal = xorBytes mGroup m₁`. -/
@[expose] def crossModeCollisionDistinguisher (mGroup m₁ : List Byte)
    (cGroup cChal : List Byte) : ProbComp Bool :=
  pure (decide (xorBytes cGroup cChal = xorBytes mGroup m₁))

/-- **Exact advantage-1 cross-mode CPA break:** when Group Mode and Pairwise Mode share `(k, nonce)`
without mode separation on a keystream-XOR cipher, `crossModeCollisionDistinguisher` distinguishes
distinct equal-length messages `m₀ ≠ m₁` with advantage `1`, for every key sampler `sampleKey`. -/
theorem brokenGroupOSCORE_crossMode_cpa_advantage_eq_one {K N : Type}
    (sampleKey : ProbComp K) (ks : K → N → List Byte) (nonce : N)
    (mGroup m₀ m₁ adGroup adPairwise : List Byte)
    (hLen₀ : mGroup.length = m₀.length) (hLen₁ : mGroup.length = m₁.length)
    (hNe : m₀ ≠ m₁)
    (hKs : ∀ k ∈ (ProbComp.eval sampleKey).support, mGroup.length ≤ (ks k nonce).length) :
    Experiment.advantage
      (brokenCrossModeExperiment sampleKey ks nonce mGroup m₀ m₁ adGroup adPairwise
        (crossModeCollisionDistinguisher mGroup m₁) false)
      (brokenCrossModeExperiment sampleKey ks nonce mGroup m₀ m₁ adGroup adPairwise
        (crossModeCollisionDistinguisher mGroup m₁) true) = 1 := by
  have hXorNe : xorBytes mGroup m₀ ≠ xorBytes mGroup m₁ := by
    intro hEq
    have h1 := congrArg (xorBytes mGroup) hEq
    rw [xorBytes_cancel_left hLen₀.symm.le, xorBytes_cancel_left hLen₁.symm.le] at h1
    exact hNe h1
  have hFalse :
      ProbComp.eval
        (brokenCrossModeExperiment sampleKey ks nonce mGroup m₀ m₁ adGroup adPairwise
          (crossModeCollisionDistinguisher mGroup m₁) false) = PMF.pure false := by
    simp only [brokenCrossModeExperiment, crossModeCollisionDistinguisher, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [← PMF.bind_const (ProbComp.eval sampleKey) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    rw [streamXORCipher_nonceReuse_plaintext_xor_leak ks k nonce mGroup m₀ adGroup adPairwise
      (hKs k hk)]
    simp only [decide_eq_false hXorNe]
  have hTrue :
      ProbComp.eval
        (brokenCrossModeExperiment sampleKey ks nonce mGroup m₀ m₁ adGroup adPairwise
          (crossModeCollisionDistinguisher mGroup m₁) true) = PMF.pure true := by
    simp only [brokenCrossModeExperiment, crossModeCollisionDistinguisher, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure]
    rw [← PMF.bind_const (ProbComp.eval sampleKey) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    rw [streamXORCipher_nonceReuse_plaintext_xor_leak ks k nonce mGroup m₁ adGroup adPairwise
      (hKs k hk)]
    simp only [decide_true]
  rw [Experiment.advantage, hFalse, hTrue]
  simp only [Game.advantage, Game.succProbability, PMF.pure_apply, ↓reduceIte]
  norm_num

/-! ## 2. EDHOC Transcript-Binding Counterexamples (UKS & EAD Desynchronization) -/

/-- Flawed EDHOC SIGMA-I execution omitting `ID_CRED_R` from `context_2` and `TH_3`: the
responder's signature and `TH_3` bind only `(cR, th2, ead2, sig2)` and leave `idCredR` unbound,
so an active MITM can swap `idCredR` for `rogueIdCredR` in `message_2`. -/
structure BrokenEDHOCNoIdCredScheme
    (G : Type) (q : ℕ) (K D CID Cred EAD PK SK Sig CT3 : Type) where
  /-- Group generator `g`. -/
  g : G
  /-- Signature scheme authenticating `EDHOCSignMsg D K`. -/
  sigScheme : Signature.Scheme PK SK (EDHOCSignMsg D K) Sig
  /-- Hash for `TH_2`. -/
  hashTH2 : G → EDHOCMsg1 G CID EAD → D
  /-- Flawed `context_2` hash omitting `ID_CRED_R` (binds only `C_R`, `TH_2`, `EAD_2`). -/
  hashCtx2NoId : CID → D → EAD → D
  /-- Flawed `TH_3` hash omitting `ID_CRED_R` (binds only `TH_2`, `C_R`, `sig2`, `EAD_2`). -/
  hashTH3NoId : D → CID → Sig → EAD → D
  /-- Context digest for `message_3`. -/
  hashCtx3 : Cred → D → EAD → D
  /-- Hash for `TH_4`. -/
  hashTH4 : D → EDHOCPlaintext3 Cred Sig EAD → D
  /-- `PRK_2e = HKDF-Extract(TH_2, G_XY)`. -/
  extractDH : D → G → K
  /-- `EDHOC_KDF`. -/
  expand : K → EDHOCLabel → D → K
  /-- AEAD protecting `message_3`. -/
  aead3 : NonceCipher K (EDHOCPlaintext3 Cred Sig EAD) D CT3 K

/-- Active UKS MITM experiment on `BrokenEDHOCNoIdCredScheme`: responder sends `message_2` with
honest `idCredR`, MITM swaps `idCredR` to `rogueIdCredR`, both parties finish the handshake, and
the attacker wins iff BOTH accept with the EXACT SAME `PRK_out` while Initiator records
`peerIdCred = rogueIdCredR ≠ idCredR`. -/
@[expose] def brokenEDHOCNoIdCredUKSExperiment
    {G K D CID Cred EAD PK SK Sig CT3 : Type} {q : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq K] [DecidableEq Cred]
    (B : BrokenEDHOCNoIdCredScheme G q K D CID Cred EAD PK SK Sig CT3)
    (method suite : ℕ) (x y : ZMod q)
    (cI cR : CID) (idCredI idCredR rogueIdCredR : Cred) (ead1 ead2 ead3 : EAD) : Experiment := do
  let (pkR, skR) ← B.sigScheme.keyGen
  let (pkI, skI) ← B.sigScheme.keyGen
  let msg1 : EDHOCMsg1 G CID EAD := ⟨method, suite, x • B.g, cI, ead1⟩
  let gY := y • B.g
  let th2 := B.hashTH2 gY msg1
  let prk2eR := B.extractDH th2 (y • msg1.gX)
  let ctx2R := B.hashCtx2NoId cR th2 ead2
  let mac2R := B.expand prk2eR .mac2 ctx2R
  let sig2 ← B.sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩
  -- Active MITM swaps `idCredR` to `rogueIdCredR` while keeping `(gY, cR, sig2, ead2)` intact.
  let pt2Mitm : EDHOCPlaintext2 CID Cred Sig EAD := ⟨cR, rogueIdCredR, sig2, ead2⟩
  -- Initiator processes `pt2Mitm` under the flawed `ID_CRED_R`-omitting verification.
  let prk2eI := B.extractDH th2 (x • gY)
  let ctx2I := B.hashCtx2NoId pt2Mitm.cR th2 pt2Mitm.ead2
  let mac2I := B.expand prk2eI .mac2 ctx2I
  if B.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2Mitm.sig2 then
    let th3I := B.hashTH3NoId th2 pt2Mitm.cR pt2Mitm.sig2 pt2Mitm.ead2
    let k3I := B.expand prk2eI .k3 th3I
    let iv3I := B.expand prk2eI .iv3 th3I
    let ctx3I := B.hashCtx3 idCredI th3I ead3
    let mac3I := B.expand prk2eI .mac3 ctx3I
    let sig3 ← B.sigScheme.sign skI ⟨.initiator, ctx3I, mac3I⟩
    let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨idCredI, sig3, ead3⟩
    let ct3 := B.aead3.encrypt k3I pt3 th3I iv3I
    let th4I := B.hashTH4 th3I pt3
    let prkOutI := B.expand prk2eI .prkOut th4I
    -- Responder finishes on `ct3` using its honest `TH_3` (which omitted `idCredR`).
    let th3R := B.hashTH3NoId th2 cR sig2 ead2
    let k3R := B.expand prk2eR .k3 th3R
    let iv3R := B.expand prk2eR .iv3 th3R
    match B.aead3.decrypt k3R ct3 th3R iv3R with
    | none => return false
    | some pt3R =>
      let ctx3R := B.hashCtx3 pt3R.idCredI th3R pt3R.ead3
      let mac3R := B.expand prk2eR .mac3 ctx3R
      if B.sigScheme.verify pkI ⟨.initiator, ctx3R, mac3R⟩ pt3R.sig3 then
        let th4R := B.hashTH4 th3R pt3R
        let prkOutR := B.expand prk2eR .prkOut th4R
        return decide (prkOutI = prkOutR ∧ pt2Mitm.idCredR ≠ idCredR)
      else
        return false
  else
    return false

private theorem eval_bind_eq_pure {α β : Type} (p : ProbComp α) (f : α → ProbComp β) (b : β)
    (h : ∀ a ∈ (ProbComp.eval p).support, ProbComp.eval (f a) = PMF.pure b) :
    ProbComp.eval (p >>= f) = PMF.pure b := by
  rw [ProbComp.eval_bind, ← PMF.bind_const (ProbComp.eval p) (PMF.pure b)]
  exact PMF.bind_congr_on_support _ _ _ h

private theorem succProbability_eq_one_of_eval_pure_true {e : Experiment}
    (h : ProbComp.eval e = PMF.pure true) : e.succProbability = 1 := by
  rw [Experiment.succProbability, h]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte]
  norm_num

/-- **Defensive Counterexample 2a (Unknown Key-Share when `ID_CRED_R` is omitted):** for any
correct signature scheme and AEAD and any `rogueIdCredR ≠ idCredR`, the active MITM succeeds with
probability `1`: both parties accept identical `PRK_out` while Initiator attributes the session to
`rogueIdCredR ≠ idCredR`. -/
theorem brokenEDHOC_noIdCred_uks_attack
    {G K D CID Cred EAD PK SK Sig CT3 : Type} {q : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq K] [DecidableEq Cred]
    (B : BrokenEDHOCNoIdCredScheme G q K D CID Cred EAD PK SK Sig CT3)
    (hsig : B.sigScheme.Correct) (haead : B.aead3.Correct)
    (method suite : ℕ) (x y : ZMod q)
    (cI cR : CID) (idCredI idCredR rogueIdCredR : Cred) (ead1 ead2 ead3 : EAD)
    (hNe : rogueIdCredR ≠ idCredR) :
    (brokenEDHOCNoIdCredUKSExperiment B method suite x y cI cR idCredI idCredR rogueIdCredR
      ead1 ead2 ead3).succProbability = 1 := by
  have hdh : y • (x • B.g) = x • (y • B.g) := by rw [smul_smul, smul_smul, mul_comm]
  refine succProbability_eq_one_of_eval_pure_true ?_
  unfold brokenEDHOCNoIdCredUKSExperiment
  refine eval_bind_eq_pure _ _ true fun keysR hkeysR =>
    eval_bind_eq_pure _ _ true fun keysI hkeysI =>
      eval_bind_eq_pure _ _ true fun sig2 hsig2 => ?_
  have hver2 : B.sigScheme.verify keysR.1 _ sig2 = true := hsig keysR hkeysR _ sig2 hsig2
  simp only [hdh] at hver2 ⊢
  simp only [hver2, ↓reduceIte]
  refine eval_bind_eq_pure _ _ true fun sig3 hsig3 => ?_
  have hver3 : B.sigScheme.verify keysI.1 _ sig3 = true := hsig keysI hkeysI _ sig3 hsig3
  rw [haead]
  simp only [hver3, ↓reduceIte, true_and, decide_eq_true hNe, ProbComp.eval_pure]

/-- Flawed EDHOC SIGMA-I execution omitting `EAD_2` from `context_2` and `TH_3`, enabling active
EAD tampering/stripping without failing MAC/signature verification or key derivation. -/
structure BrokenEDHOCNoEADScheme
    (G : Type) (q : ℕ) (K D CID Cred EAD PK SK Sig CT3 : Type) where
  /-- Group generator `g`. -/
  g : G
  /-- Signature scheme authenticating `EDHOCSignMsg D K`. -/
  sigScheme : Signature.Scheme PK SK (EDHOCSignMsg D K) Sig
  /-- Hash for `TH_2`. -/
  hashTH2 : G → EDHOCMsg1 G CID EAD → D
  /-- Flawed `context_2` hash omitting `EAD_2` (binds only `C_R`, `ID_CRED_R`, `TH_2`). -/
  hashCtx2NoEAD : CID → Cred → D → D
  /-- Flawed `TH_3` hash omitting `EAD_2` (binds only `TH_2`, `C_R`, `ID_CRED_R`, `sig2`). -/
  hashTH3NoEAD : D → CID → Cred → Sig → D
  /-- Context digest for `message_3`. -/
  hashCtx3 : Cred → D → EAD → D
  /-- Hash for `TH_4`. -/
  hashTH4 : D → EDHOCPlaintext3 Cred Sig EAD → D
  /-- `PRK_2e = HKDF-Extract(TH_2, G_XY)`. -/
  extractDH : D → G → K
  /-- `EDHOC_KDF`. -/
  expand : K → EDHOCLabel → D → K
  /-- AEAD protecting `message_3`. -/
  aead3 : NonceCipher K (EDHOCPlaintext3 Cred Sig EAD) D CT3 K

/-- Active EAD-stripping/tampering MITM experiment on `BrokenEDHOCNoEADScheme`: responder sends
`ead2`, MITM replaces it with `tamperedEad2 ≠ ead2`, and attacker wins iff BOTH parties accept
identical `PRK_out` while disagreeing on `EAD_2`. -/
@[expose] def brokenEDHOCNoEADDesyncExperiment
    {G K D CID Cred EAD PK SK Sig CT3 : Type} {q : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq K] [DecidableEq EAD]
    (B : BrokenEDHOCNoEADScheme G q K D CID Cred EAD PK SK Sig CT3)
    (method suite : ℕ) (x y : ZMod q)
    (cI cR : CID) (idCredI idCredR : Cred) (ead1 ead2 tamperedEad2 ead3 : EAD) : Experiment := do
  let (pkR, skR) ← B.sigScheme.keyGen
  let (pkI, skI) ← B.sigScheme.keyGen
  let msg1 : EDHOCMsg1 G CID EAD := ⟨method, suite, x • B.g, cI, ead1⟩
  let gY := y • B.g
  let th2 := B.hashTH2 gY msg1
  let prk2eR := B.extractDH th2 (y • msg1.gX)
  let ctx2R := B.hashCtx2NoEAD cR idCredR th2
  let mac2R := B.expand prk2eR .mac2 ctx2R
  let sig2 ← B.sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩
  -- Active MITM swaps `ead2` to `tamperedEad2` while leaving `(gY, cR, idCredR, sig2)` intact.
  let pt2Mitm : EDHOCPlaintext2 CID Cred Sig EAD := ⟨cR, idCredR, sig2, tamperedEad2⟩
  let prk2eI := B.extractDH th2 (x • gY)
  let ctx2I := B.hashCtx2NoEAD pt2Mitm.cR pt2Mitm.idCredR th2
  let mac2I := B.expand prk2eI .mac2 ctx2I
  if B.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2Mitm.sig2 then
    let th3I := B.hashTH3NoEAD th2 pt2Mitm.cR pt2Mitm.idCredR pt2Mitm.sig2
    let k3I := B.expand prk2eI .k3 th3I
    let iv3I := B.expand prk2eI .iv3 th3I
    let ctx3I := B.hashCtx3 idCredI th3I ead3
    let mac3I := B.expand prk2eI .mac3 ctx3I
    let sig3 ← B.sigScheme.sign skI ⟨.initiator, ctx3I, mac3I⟩
    let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨idCredI, sig3, ead3⟩
    let ct3 := B.aead3.encrypt k3I pt3 th3I iv3I
    let th4I := B.hashTH4 th3I pt3
    let prkOutI := B.expand prk2eI .prkOut th4I
    let th3R := B.hashTH3NoEAD th2 cR idCredR sig2
    let k3R := B.expand prk2eR .k3 th3R
    let iv3R := B.expand prk2eR .iv3 th3R
    match B.aead3.decrypt k3R ct3 th3R iv3R with
    | none => return false
    | some pt3R =>
      let ctx3R := B.hashCtx3 pt3R.idCredI th3R pt3R.ead3
      let mac3R := B.expand prk2eR .mac3 ctx3R
      if B.sigScheme.verify pkI ⟨.initiator, ctx3R, mac3R⟩ pt3R.sig3 then
        let th4R := B.hashTH4 th3R pt3R
        let prkOutR := B.expand prk2eR .prkOut th4R
        return decide (prkOutI = prkOutR ∧ pt2Mitm.ead2 ≠ ead2)
      else
        return false
  else
    return false

/-- **Defensive Counterexample 2b (EAD transcript desynchronization when `EAD_2` is omitted):**
for any correct signature scheme and AEAD and any `tamperedEad2 ≠ ead2`, the active MITM tampers
with `EAD_2` and succeeds with probability `1`: both parties accept identical `PRK_out` while
disagreeing on `EAD_2`. -/
theorem brokenEDHOC_noEAD_desync_attack
    {G K D CID Cred EAD PK SK Sig CT3 : Type} {q : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq K] [DecidableEq EAD]
    (B : BrokenEDHOCNoEADScheme G q K D CID Cred EAD PK SK Sig CT3)
    (hsig : B.sigScheme.Correct) (haead : B.aead3.Correct)
    (method suite : ℕ) (x y : ZMod q)
    (cI cR : CID) (idCredI idCredR : Cred) (ead1 ead2 tamperedEad2 ead3 : EAD)
    (hNe : tamperedEad2 ≠ ead2) :
    (brokenEDHOCNoEADDesyncExperiment B method suite x y cI cR idCredI idCredR ead1 ead2
      tamperedEad2 ead3).succProbability = 1 := by
  have hdh : y • (x • B.g) = x • (y • B.g) := by rw [smul_smul, smul_smul, mul_comm]
  refine succProbability_eq_one_of_eval_pure_true ?_
  unfold brokenEDHOCNoEADDesyncExperiment
  refine eval_bind_eq_pure _ _ true fun keysR hkeysR =>
    eval_bind_eq_pure _ _ true fun keysI hkeysI =>
      eval_bind_eq_pure _ _ true fun sig2 hsig2 => ?_
  have hver2 : B.sigScheme.verify keysR.1 _ sig2 = true := hsig keysR hkeysR _ sig2 hsig2
  simp only [hdh] at hver2 ⊢
  simp only [hver2, ↓reduceIte]
  refine eval_bind_eq_pure _ _ true fun sig3 hsig3 => ?_
  have hver3 : B.sigScheme.verify keysI.1 _ sig3 = true := hsig keysI hkeysI _ sig3 hsig3
  rw [haead]
  simp only [hver3, ↓reduceIte, true_and, decide_eq_true hNe, ProbComp.eval_pure]

end Cslib.Crypto.Protocols.IoT
