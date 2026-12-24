/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Probabilistic.PPT.Dependent
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Efficiency
import CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency
import CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Spec
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# Parametric Noise Pattern Compiler and Signal PQXDH Kernel-Checked Tests

Kernel-checked (`decide` / `decide +kernel` / `rfl`, zero `native_decide`) test suite covering:

1. **Noise Pattern Compiler (`XX`, `IK`, `NK`, `IKpsk2`)**:
   * Executable `runPattern` initiator/responder agreement across `XX`, `IK`, `NK`, and `IKpsk2`
     on a concrete `ZMod 7` test scheme.
   * Concrete executable parity between `NoiseCompilerScheme.ofNoiseXXScheme` + `runPattern` and
     `NoiseXXScheme.honestExec`.
   * Concrete `NK` initiator-key independence (`peerStatic = none`) and concrete interactive
     `writeMessage`/`readMessage` omitted-`MixHash` transcript-binding separation on `Noise_XX`.
2. **Signal PQXDH (`Spec`)**:
   * Canonical framing lengths (`pqxdhCurve25519Prefix`, `pqxdhDefaultSalt`, `pqxdhDefaultInfo`,
     `pqxdhAD`, 160-byte 3-DH and 192-byte 4-DH `pqxdhKeyMaterial`).
   * Exact 32-byte `HKDF-SHA-256` Signal PQXDH shared-secret test vectors (`pqxdhDeriveSK`) for
     both 3-DH and 4-DH modes verified directly in the Lean kernel (`decide +kernel`), plus
     AD identity separation and 1-bit tamper sensitivity on both classical (`OPK_B`) and
     post-quantum (`SS_PQ`) inputs.

3. **Growing-parameter `schnorrGroups` Noise compiler efficiency & boundary witnesses**:
   * Instantiates `NoiseCompilerFamilyCtx schnorrGroups` (zero `ComputableInPolyTime.of_finite`)
     and certifies uniform `evalPattern`, unary-count `sampleOverrides`, `DDHDistinguisher.IsPPT`
     for `dhAnchorToDDHFamily` (with `schnorrGroups.DDH` scoped strictly to the `Negligible`
     consequence), classical `IsOraclePPTOn` for `dhAnchorToDualPRF` and `pskToDualPRF`, uniform
     `ikNoEEFSAttack`, and concrete `IKpsk2` FS and PSK bounds with explicit
     `δ = 1 / 2 ^ p.secParam` using input-reading PPT adversaries.
   * Negative boundary witnesses: constant-group `¬ schnorrGroups.DDH` refutation via
     `PrimeOrderGroupFixture.not_ddh_const`, and fixed-group `IsPPTOn` brute-force collapse on
     `noisePatternIK`.
4. **Growing-parameter `schnorrGroups` Signal PQXDH efficiency & boundary witnesses**:
   * Instantiates `PQXDHEncCtx schnorrGroups pqxdhSchnorrScheme` (zero
     `ComputableInPolyTime.of_finite`) and certifies all 10 uniform `(1^n, d)` strict-PPT and
     strict oracle-PPT PQXDH reduction certificates (including `DDHDistinguisher.IsPPT` with
     `schnorrGroups.DDH` scoped strictly to the `Negligible` consequence, unary-linear reply cap
     `p.secParam`, and `OracleCodec.run_functionOracle_toWord`), explicit `min` hybrid security
     bounds (`pqxdh_hybrid_keyInd_adv_le` for all `useOPK : Bool`), bundle authentication,
     omitted-signature MITM, and omitted-AD identity-misbinding witnesses.
   * Negative boundary witnesses: fixed-group `ZMod 7` brute-force `IsPPTOn` collapse (paired with
     constant-group `not_schnorrGroups_ddh_const_d23`) and constant-KDF hybrid
     key-indistinguishability advantage `1 / 2`.
-/

-- This test module exports no public declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.NoiseCompilerPQXDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake
open Cslib.Crypto.Protocols.Handshake.NoiseCompiler
open Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme
open Cslib.Crypto.Protocols.Handshake.PQXDH

/-! ### 1. Noise Pattern Compiler: concrete executable transcripts and parity checks -/

private def testNoiseXXScheme :
    NoiseXXScheme (ZMod 7) 7 Bool Bool (ZMod 7 × Bool) Bool where
  g := 1
  initChainingKey := false
  initHash := false
  mixHashOp h bs := xor h (decide (bs.headD 0 = 1))
  hkdf2 ck dh := (xor ck (decide (dh = 1)), ck)
  splitOp ck := (ck, !ck)
  aeadStatic :=
    { encrypt := fun k pt ad n =>
        (pt + (if k then 1 else 0) + (if ad then 2 else 0) + (if n = 1 then 4 else 0), ad)
      decrypt := fun k ct ad n =>
        if ct.2 = ad then
          some (ct.1 - (if k then 1 else 0) - (if ad then 2 else 0) - (if n = 1 then 4 else 0))
        else none }
  aeadEmpty :=
    { encrypt := fun k _ ad n => xor k (xor (decide (n = 1)) ad)
      decrypt := fun k ct ad n =>
        if ct = xor k (xor (decide (n = 1)) ad) then some () else none }
  encodeGroup x := [⟨x.val, lt_trans x.val_lt (by decide)⟩]
  encodeCTStatic c := [⟨c.1.val, lt_trans c.1.val_lt (by decide)⟩, if c.2 then 1 else 0]
  encodeCTEmpty c := [if c then 1 else 0]

private def testNoiseScheme :
    NoiseCompilerScheme (ZMod 7) 7 Bool Bool Bool (ZMod 7 × Bool) Bool :=
  { NoiseCompilerScheme.ofNoiseXXScheme testNoiseXXScheme with
    hkdf3 := fun ck psk => (xor ck psk, psk, ck)
    encodeDigest := fun d => [if d then 1 else 0] }

theorem noise_runPattern_agreement_concrete :
    let keys : HandshakeKeyBundle 7 Bool := ⟨2, 3, 4, 5, true⟩
    let check (p : HandshakePattern) : Bool :=
      let out := testNoiseScheme.runPattern p keys
      match out.initSession, out.respSession with
      | some sI, some sR =>
        decide (sI.transportKeys = sR.transportKeys ∧ sI.handshakeHash = sR.handshakeHash)
      | _, _ => false
    check noisePatternXX = true ∧
    check noisePatternIK = true ∧
    check noisePatternNK = true ∧
    check noisePatternIKpsk2 = true := by
  decide

theorem noise_xx_compiler_parity_concrete :
    let comp := (NoiseCompilerScheme.ofNoiseXXScheme testNoiseXXScheme).runPattern noisePatternXX
      ⟨2, 3, 4, 5, ()⟩
    let orig := testNoiseXXScheme.honestExec 2 3 4 5
    (match comp.initSession, comp.respSession, orig.initSession, orig.respSession with
    | some cI, some cR, some oI, some oR =>
      decide (cI.peerStatic = some oI.peerStatic ∧
        cR.peerStatic = some oR.peerStatic ∧
        cI.handshakeHash = oI.handshakeHash ∧
        cI.transportKeys = oI.transportKeys)
    | _, _, _, _ => false) = true := by
  decide

theorem noise_nk_unauth_concrete :
    let out1 := testNoiseScheme.runPattern noisePatternNK ⟨1, 3, 4, 5, false⟩
    let out2 := testNoiseScheme.runPattern noisePatternNK ⟨6, 3, 4, 5, false⟩
    out1 = out2 ∧ (out1.respSession.map CompiledSession.peerStatic = some none) :=
  ⟨rfl, rfl⟩

theorem noise_omitted_mixHash_interactive_concrete :
    let SNoMix : NoiseCompilerScheme (ZMod 7) 7 Bool Bool Bool (ZMod 7 × Bool) Bool :=
      { testNoiseScheme with mixHashOp := fun h _ => h }
    let f1 : MessagePattern := ⟨.initiator, [.e]⟩
    let f2 : MessagePattern := ⟨.responder, [.e, .ee, .s, .es]⟩
    let f3 : MessagePattern := ⟨.initiator, [.s, .se]⟩
    let ksI₀ : PartyKeyState (ZMod 7) 7 := ⟨3, 1, none, none⟩
    let ksR₀ : PartyKeyState (ZMod 7) 7 := ⟨0, 0, none, none⟩
    let m₁' : CompiledMessage (ZMod 7) (ZMod 7 × Bool) Bool := ⟨[.ephemeral 2], none⟩
    let noMixAccepts : Bool :=
      match SNoMix.writeMessage false false f1 ksI₀ SNoMix.initState,
            SNoMix.readMessage false false f1 ksR₀ SNoMix.initState m₁' with
      | some (m₁, stI₁), some (ksR₁, stR₁) =>
        match SNoMix.writeMessage false false f2 ksR₁ stR₁ with
        | some (m₂, stR₂) =>
          match SNoMix.readMessage false false f2 ksI₀ stI₁ m₂ with
          | some (ksI₂, stI₂) =>
            match SNoMix.writeMessage false false f3 ksI₂ stI₂ with
            | some (m₃, stI₃) =>
              match SNoMix.readMessage false false f3 ksR₁ stR₂ m₃ with
              | some (_, stR₃) =>
                let m1Ne : Bool := match m₁.wireTokens with
                  | [.ephemeral pk] => decide (pk ≠ (2 : ZMod 7))
                  | _ => false
                m1Ne &&
                  decide (stI₃.core.handshakeHash = stR₃.core.handshakeHash ∧
                    SNoMix.split stI₃ = SNoMix.split stR₃)
              | none => false
            | none => false
          | none => false
        | none => false
      | _, _ => false
    let realRejects : Bool :=
      match testNoiseScheme.writeMessage false false f1 ksI₀ testNoiseScheme.initState,
            testNoiseScheme.readMessage false false f1 ksR₀ testNoiseScheme.initState m₁' with
      | some (_, stI₁), some (ksR₁, stR₁) =>
        match testNoiseScheme.writeMessage false false f2 ksR₁ stR₁ with
        | some (m₂, _) => (testNoiseScheme.readMessage false false f2 ksI₀ stI₁ m₂).isNone
        | none => false
      | _, _ => false
    noMixAccepts = true ∧ realRejects = true := by
  decide

/-- Rev 34 §9.2 pre-message `e` PSK witnesses: `XXfallback+psk0` mixes pre-message `e_i` into
`ck` before flight 1, `preE-s` initializes a cipher key so flight-1 `s` emits `.staticCipher`
(while `securityProfile` keeps `respStaticEncrypted = false`), and non-PSK `XXfallback` leaves
`cipherKey = none` and `ck = initChainingKey`. -/
theorem noise_premessage_e_psk_concrete :
    let xxFallbackPsk0 : HandshakePattern :=
      ⟨"XXfallback+psk0", [.e], [],
        [⟨.responder, [.psk, .e, .ee, .s, .es]⟩, ⟨.initiator, [.s, .se]⟩], true⟩
    let preES : HandshakePattern :=
      ⟨"preE-s", [.e], [], [⟨.responder, [.s, .e, .ee, .psk]⟩], true⟩
    let xxFallback : HandshakePattern :=
      ⟨"XXfallback", [.e], [],
        [⟨.responder, [.e, .ee, .s, .es]⟩, ⟨.initiator, [.s, .se]⟩], false⟩
    let keys : HandshakeKeyBundle 7 Bool := ⟨2, 3, 1, 5, true⟩
    let inp := HandshakeDHInputs.ofScalars testNoiseScheme.g keys
    let stPsk0 := testNoiseScheme.initPreMessagesState xxFallbackPsk0 inp
    let stNoPsk := testNoiseScheme.initPreMessagesState xxFallback inp
    let outPsk0 := testNoiseScheme.runPattern xxFallbackPsk0 keys
    let outPreES := testNoiseScheme.runPattern preES keys
    let outNoPsk := testNoiseScheme.runPattern xxFallback keys
    let preESFlight1IsCipher : Bool :=
      match outPreES.transcript with
      | msg1 :: _ =>
        match msg1.wireTokens with
        | .staticCipher _ :: _ => true
        | _ => false
      | [] => false
    let agreed (out : CompiledRunOutcome (ZMod 7) Bool Bool (ZMod 7 × Bool) Bool) : Bool :=
      match out.initSession, out.respSession with
      | some sI, some sR =>
        decide (sI.transportKeys = sR.transportKeys ∧ sI.handshakeHash = sR.handshakeHash)
      | _, _ => false
    xxFallbackPsk0.validHandshake = true ∧
    preES.validHandshake = true ∧
    xxFallback.validHandshake = true ∧
    stPsk0.core.chainingKey = true ∧
    stPsk0.cipherKey = some false ∧
    stNoPsk.core.chainingKey = testNoiseScheme.initChainingKey ∧
    stNoPsk.cipherKey = none ∧
    preESFlight1IsCipher = true ∧
    agreed outPsk0 = true ∧
    agreed outPreES = true ∧
    agreed outNoPsk = true := by
  decide

/-- Security-profile boundary witnesses: `IKpsk2` has `initStaticEncrypted = true`, whereas PSK
patterns `INpsk1` / `INpsk2` (and `preE-s`) keep static encryption `false` because only public
ephemeral keys were mixed via `MixKey(e)`, and invalid `p_bad` returns `none`. -/
theorem noise_securityProfile_boundaries_concrete :
    let inPsk1 : HandshakePattern :=
      ⟨"INpsk1", [], [], [⟨.initiator, [.e, .s, .psk]⟩, ⟨.responder, [.e, .ee, .se]⟩], true⟩
    let inPsk2 : HandshakePattern :=
      ⟨"INpsk2", [], [], [⟨.initiator, [.e, .s]⟩, ⟨.responder, [.e, .ee, .se, .psk]⟩], true⟩
    let preES : HandshakePattern :=
      ⟨"preE-s", [.e], [], [⟨.responder, [.s, .e, .ee, .psk]⟩], true⟩
    let pBad : HandshakePattern :=
      ⟨"bad", [], [], [⟨.initiator, [.ee, .es, .se, .psk]⟩], false⟩
    inPsk1.validHandshake = true ∧
    inPsk2.validHandshake = true ∧
    pBad.validHandshake = false ∧
    (noisePatternIKpsk2.securityProfile.map NoiseSecurityProfile.initStaticEncrypted) = some true ∧
    (inPsk1.securityProfile.map NoiseSecurityProfile.initStaticEncrypted) = some false ∧
    (inPsk2.securityProfile.map NoiseSecurityProfile.initStaticEncrypted) = some false ∧
    (preES.securityProfile.map NoiseSecurityProfile.respStaticEncrypted) = some false ∧
    pBad.securityProfile = none := by
  decide

/-! ### 2. Signal PQXDH: framing, RFC 7748 / RFC 5869 HKDF-SHA-256 kernel vectors -/

private def byteRange (start count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i) % 256, Nat.mod_lt _ (by decide)⟩

private def vecDH1 : List Byte :=
  [0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1,
    0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35, 0x0f, 0x25,
    0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33,
    0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16, 0x17, 0x42]

private def vecDH2 : List Byte :=
  [0xc3, 0xda, 0x55, 0x37, 0x9d, 0xe9, 0xc6, 0x90,
    0x8e, 0x94, 0xea, 0x4d, 0xf2, 0x8d, 0x08, 0x4f,
    0x32, 0xec, 0xcf, 0x03, 0x49, 0x1c, 0x71, 0xf7,
    0x54, 0xb4, 0x07, 0x55, 0x77, 0xa2, 0x85, 0x52]

private def vecDH3 : List Byte :=
  [0x95, 0xcb, 0xde, 0x94, 0x76, 0xe8, 0x90, 0x7d,
    0x7a, 0xad, 0xe4, 0x5c, 0xb4, 0xb8, 0x73, 0xf8,
    0x8b, 0x59, 0x5a, 0x68, 0x79, 0x9f, 0xa1, 0x52,
    0xe6, 0xf8, 0xf7, 0x64, 0x7a, 0xac, 0x79, 0x57]

private def vecDH4 : List Byte := byteRange 0x10 32
private def vecSSPQ : List Byte := byteRange 0x40 32
private def vecSSPQFlipped : List Byte :=
  match vecSSPQ with
  | b :: rest => ⟨(b.val + 1) % 256, Nat.mod_lt _ (by decide)⟩ :: rest
  | [] => []

private def expectedPQXDHSK3DH : List Byte :=
  [0x47, 0xa8, 0xbb, 0x87, 0xf4, 0x32, 0x3a, 0x1a,
    0xca, 0xd8, 0x9c, 0xa7, 0x16, 0xe6, 0xca, 0xc7,
    0x9b, 0x70, 0x7a, 0xf6, 0x3b, 0xaf, 0xed, 0x08,
    0x9d, 0x65, 0x7d, 0x44, 0xd0, 0x69, 0xab, 0x8d]

private def expectedPQXDHSK4DH : List Byte :=
  [0x2e, 0x91, 0x3d, 0x7c, 0x41, 0xf0, 0xe1, 0x94,
    0x1d, 0x89, 0xf0, 0x9d, 0x67, 0xef, 0x85, 0xbb,
    0xbf, 0x0b, 0x51, 0xc1, 0x6b, 0x4a, 0xcc, 0x93,
    0x23, 0x6c, 0x51, 0xa3, 0x86, 0x98, 0xf1, 0x9d]

theorem pqxdh_framing_lengths_kernel :
    pqxdhCurve25519Prefix.length = 32 ∧
    pqxdhDefaultSalt.length = 32 ∧
    pqxdhDefaultInfo.length = 49 ∧
    (pqxdhAD vecDH1 vecDH2).length = 66 ∧
    (pqxdhKeyMaterial vecDH1 vecDH2 vecDH3 none vecSSPQ).length = 160 ∧
    (pqxdhKeyMaterial vecDH1 vecDH2 vecDH3 (some vecDH4) vecSSPQ).length = 192 := by
  decide +kernel

theorem pqxdh_ad_separates_identities_kernel :
    pqxdhAD vecDH1 vecDH2 ≠ pqxdhAD vecDH3 vecDH2 := by
  decide

/-- Kernel-checked Signal PQXDH 3-DH (`OPK_B = none`, 160-byte IKM) HKDF-SHA-256 vector. -/
theorem pqxdh_deriveSK_3dh_vector :
    pqxdhDeriveSK vecDH1 vecDH2 vecDH3 none vecSSPQ pqxdhDefaultInfo = expectedPQXDHSK3DH := by
  decide +kernel

/-- Kernel-checked Signal PQXDH 4-DH (`OPK_B = some`, 192-byte IKM) HKDF-SHA-256 vector. -/
theorem pqxdh_deriveSK_4dh_vector :
    pqxdhDeriveSK vecDH1 vecDH2 vecDH3 (some vecDH4) vecSSPQ pqxdhDefaultInfo =
      expectedPQXDHSK4DH := by
  decide +kernel

/-- Kernel-checked domain separation and PQ-input sensitivity: omitting `OPK_B` or flipping one
byte of `SS_PQ` strictly changes the derived 32-byte `SK`. -/
theorem pqxdh_deriveSK_tamper_sensitivity :
    expectedPQXDHSK3DH ≠ expectedPQXDHSK4DH ∧
    pqxdhDeriveSK vecDH1 vecDH2 vecDH3 none vecSSPQFlipped pqxdhDefaultInfo ≠
      expectedPQXDHSK3DH := by
  decide +kernel

/-! ### 3. Growing-parameter `schnorrGroups` Noise compiler witnesses -/

section SchnorrNoiseWitness

open Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime (encProd_snd)
open scoped NNReal ENNReal

private abbrev SchnorrParam := HandshakeParam schnorrGroups

private noncomputable def schnorrNoiseScheme (p : SchnorrParam) :
    NoiseCompilerScheme (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) Bool Bool Bool
      (schnorrGroups.Carrier p.groupParameters × Bool) Bool where
  g := schnorrGroups.generator p.groupParameters
  initChainingKey := false
  initHash := false
  mixHashOp h bs := xor h (decide (bs.headD 0 = 1))
  hkdf2 ck dh := (xor ck ((schnorrGroups.encode p.groupParameters dh).headD false), ck)
  hkdf3 ck psk := (xor ck psk, psk, ck)
  splitOp ck := (ck, !ck)
  aeadStatic :=
    { encrypt := fun k pt ad _ =>
        (pt + (if k then schnorrGroups.generator p.groupParameters else 0), ad)
      decrypt := fun k ct ad _ =>
        if ct.2 = ad then
          some (ct.1 - (if k then schnorrGroups.generator p.groupParameters else 0))
        else none }
  aeadEmpty :=
    { encrypt := fun k _ ad n => xor k (xor (decide (n = 1)) ad)
      decrypt := fun k ct ad n =>
        if ct = xor k (xor (decide (n = 1)) ad) then some () else none }
  encodeGroup x := [(if (schnorrGroups.encode p.groupParameters x).headD false then 1 else 0)]
  encodeDigest d := [if d then 1 else 0]
  encodeCTStatic c := [if c.2 then 1 else 0]
  encodeCTEmpty c := [if c then 1 else 0]

private theorem schnorrNoise_aeadStatic_correct (p : SchnorrParam) :
    (schnorrNoiseScheme p).aeadStatic.Correct := by
  intro k pt ad n
  simp [schnorrNoiseScheme]

private theorem schnorrNoise_aeadEmpty_correct (p : SchnorrParam) :
    (schnorrNoiseScheme p).aeadEmpty.Correct := by
  intro k pt ad n
  cases pt
  simp [schnorrNoiseScheme]

private theorem computable_encBool_head :
    ComputableInPolyTime (fun x : Bool => encBool x) encBool encBits :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

private theorem computable_encBool_decode :
    ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
  ComputableInPolyTime.bitsHeadDWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const false)

private theorem schnorr_paramPairBoolG_val :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        (x.val.1, schnorrGroups.encode x.param.groupParameters x.val.2))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters))
      (encProd encBool encBits) :=
  (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem schnorr_paramBool_val :
    ComputableInPolyTime (fun x : ParamInput schnorrGroups (fun _ => Bool) => x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBool :=
  (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem schnorr_paramBoolPair_val :
    ComputableInPolyTime (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) => x.val)
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool)
      (encProd encBool encBool) :=
  (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem schnorr_computable_mixHashBool :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val.1 [if x.val.2 then 1 else 0]))
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool) encBits := by
  have hval := schnorr_paramBoolPair_val
  have := computable_encBool_head
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        encBool (xor x.val.1 x.val.2))
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool) encBits).of_enc_eq
    fun x => by
      simp only [schnorrNoiseScheme, List.headD_cons]
      cases x.val.2 <;> rfl

private theorem schnorr_hHkdf2 :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        encProd encBool encBool ((schnorrNoiseScheme x.param).hkdf2 x.val.1 x.val.2))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters)) encBits := by
  have h1 := schnorr_paramPairBoolG_val.fst'
  have h2 := schnorr_paramPairBoolG_val.snd'
  have := computable_encBool_decode
  exact (by unfold schnorrNoiseScheme; realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        ((schnorrNoiseScheme x.param).hkdf2 x.val.1 x.val.2))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters))
      (encProd encBool encBool)).of_enc_eq fun _ => rfl

private theorem schnorr_hHkdf3 :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        encProd encBool (encProd encBool encBool)
          ((schnorrNoiseScheme x.param).hkdf3 x.val.1 x.val.2))
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool) encBits := by
  have hval := schnorr_paramBoolPair_val
  exact (by unfold schnorrNoiseScheme; realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        (schnorrNoiseScheme x.param).hkdf3 x.val.1 x.val.2)
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool)
      (encProd encBool (encProd encBool encBool))).of_enc_eq fun _ => rfl

private theorem schnorr_hSplitOp :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) =>
        encProd encBool encBool ((schnorrNoiseScheme x.param).splitOp x.val))
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBits := by
  have hval := schnorr_paramBool_val
  exact (by unfold schnorrNoiseScheme; realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) =>
        (schnorrNoiseScheme x.param).splitOp x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool))
      (encProd encBool encBool)).of_enc_eq fun _ => rfl

private theorem schnorr_hMixHashG :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val.1
          ((schnorrNoiseScheme x.param).encodeGroup x.val.2)))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters)) encBits := by
  have h1 := schnorr_paramPairBoolG_val.fst'
  have h2 := schnorr_paramPairBoolG_val.snd'
  have := computable_encBool_head
  have := computable_encBool_decode
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        encBool (xor x.val.1 ((schnorrGroups.encode x.param.groupParameters x.val.2).headD false)))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters))
      encBits).of_enc_eq fun x => by
    simp only [schnorrNoiseScheme, List.headD_cons]
    cases (schnorrGroups.encode x.param.groupParameters x.val.2).headD false <;> rfl

private theorem schnorr_hMixHashS :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × (schnorrGroups.Carrier p.groupParameters × Bool)) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val.1
          ((schnorrNoiseScheme x.param).encodeCTStatic x.val.2)))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (encProd (schnorrGroups.encodeEmbedding p.groupParameters) encBool))
      encBits := by
  let encIn := encParamInput schnorrGroups _ fun p =>
    encProd encBool (encProd (schnorrGroups.encodeEmbedding p.groupParameters) encBool)
  have hval : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × (schnorrGroups.Carrier p.groupParameters × Bool)) =>
        (x.val.1, schnorrGroups.encode x.param.groupParameters x.val.2.1, x.val.2.2))
      encIn (encProd encBool (encProd encBits encBool)) :=
    (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  have h1 := hval.fst'
  have h2 := hval.snd'.snd'
  have := computable_encBool_head
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × (schnorrGroups.Carrier p.groupParameters × Bool)) =>
        encBool (xor x.val.1 x.val.2.2)) encIn encBits).of_enc_eq fun x => by
    simp only [schnorrNoiseScheme, List.headD_cons]
    cases x.val.2.2 <;> rfl

private theorem schnorr_hMixHashEmpty :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val []))
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBits := by
  have hval := schnorr_paramBool_val
  have := computable_encBool_head
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) => encBool x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBits).of_enc_eq fun x => by
    simp [schnorrNoiseScheme]

private theorem schnorr_hEncStatic :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters × Bool × ℕ) =>
        encProd (schnorrGroups.encodeEmbedding x.param.groupParameters) encBool
          ((schnorrNoiseScheme x.param).aeadStatic.encrypt
            x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput schnorrGroups _ fun p =>
        encAEADNonceIn encBool (schnorrGroups.encodeEmbedding p.groupParameters) encBool)
      encBits := by
  let encIn := encParamInput schnorrGroups _ fun p =>
    encAEADNonceIn encBool (schnorrGroups.encodeEmbedding p.groupParameters) encBool
  have hd := encHandshakeParam_groupParameters_polyTime schnorrGroups
    (encParamInput_param_polyTime schnorrGroups _ _ (ComputableInPolyTime.id' (encIn := encIn)))
  have hval : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters × Bool × ℕ) =>
        (x.val.1, schnorrGroups.encode x.param.groupParameters x.val.2.1, x.val.2.2.1, x.val.2.2.2))
      encIn (encProd encBool (encProd encBits (encProd encBool encNat))) :=
    (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  have hmask : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters × Bool × ℕ) =>
        schnorrGroups.encode x.param.groupParameters
          (if x.val.1 then schnorrGroups.generator x.param.groupParameters else 0))
      encIn encBits :=
    (ComputableInPolyTime.ite' hval.fst'
      (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd)
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)).of_enc_eq fun x => by
        cases x.val.1 <;> rfl
  exact ((PrimeOrderGroupFamily.computableInPolyTime_encode_add hd hval.snd'.fst' hmask).prod
    hval.snd'.snd'.fst').of_enc_eq fun _ => rfl

private theorem schnorr_hEncEmpty :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool × ℕ) =>
        encBool ((schnorrNoiseScheme x.param).aeadEmpty.encrypt x.val.1 () x.val.2.1 x.val.2.2))
      (encParamInput schnorrGroups _ fun _ => encProd encBool (encProd encBool encNat))
      encBits := by
  have hval : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool × ℕ) => x.val)
      (encParamInput schnorrGroups _ fun _ => encProd encBool (encProd encBool encNat))
      (encProd encBool (encProd encBool encNat)) :=
    (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  have := computable_encBool_head
  unfold schnorrNoiseScheme
  realize_ppt

/-- Growing-parameter `NoiseCompilerFamilyCtx schnorrGroups` with zero
`ComputableInPolyTime.of_finite`: every group operation and primitive scales uniformly in
`(1^n, d)` across all Schnorr groups of arbitrary prime order `q`. -/
private noncomputable def schnorrNoiseCtx : NoiseCompilerFamilyCtx schnorrGroups where
  K _ := Bool
  D _ := Bool
  PSK _ := Bool
  CTStatic p := schnorrGroups.Carrier p.groupParameters × Bool
  CTEmpty _ := Bool
  scheme := schnorrNoiseScheme
  generator_eq _ := rfl
  encK _ := encBool
  encD _ := encBool
  encPSK _ := encBool
  encS p := encProd (schnorrGroups.encodeEmbedding p.groupParameters) encBool
  encE _ := encBool
  hInitCK := ComputableInPolyTime.const (encBool false)
  hInitHash := ComputableInPolyTime.const (encBool false)
  hHashEmptyFlag := ComputableInPolyTime.const true
  hUnifK := isPPTOn_iff_encoded.mp (isPPTOn_uniform_bool (encHandshakeParam schnorrGroups))
  hUnifD := isPPTOn_iff_encoded.mp (isPPTOn_uniform_bool (encHandshakeParam schnorrGroups))
  hUnifPSK := isPPTOn_iff_encoded.mp (isPPTOn_uniform_bool (encHandshakeParam schnorrGroups))
  hHkdf2 := schnorr_hHkdf2
  hHkdf3 := schnorr_hHkdf3
  hSplitOp := schnorr_hSplitOp
  hMixHashG := schnorr_hMixHashG
  hMixHashD := schnorr_computable_mixHashBool
  hMixHashS := schnorr_hMixHashS
  hMixHashE := schnorr_computable_mixHashBool
  hMixHashEmpty := schnorr_hMixHashEmpty
  hEncStatic := schnorr_hEncStatic
  hEncEmpty := schnorr_hEncEmpty

private def boolPairCodec : OracleCodec Unit Bool fun _ => Bool × Bool where
  encodeQuery b := ((), [b])
  decodeQuery req := match req.2 with | [b] => some b | _ => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ b
    cases w with
    | nil => simp
    | cons x xs =>
      cases xs <;> simp [eq_comm]
  encodeReply _ := ⟨fun p => [p.1, p.2], fun a b h => by
    cases a; cases b; simpa using h⟩

private def decBoolPairNC (w : List Bool) : Bool × Bool :=
  (w.getD 0 false, w.getD 1 false)

private def boolTripleCodec : OracleCodec Unit Bool fun _ => Bool × Bool × Bool where
  encodeQuery b := ((), [b])
  decodeQuery req := match req.2 with | [b] => some b | _ => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ b
    cases w with
    | nil => simp
    | cons x xs =>
      cases xs <;> simp [eq_comm]
  encodeReply _ := ⟨fun p => [p.1, p.2.1, p.2.2], fun a b h => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; simpa using h⟩

private def decBoolTripleNC (w : List Bool) : Bool × Bool × Bool :=
  (w.getD 0 false, w.getD 1 false, w.getD 2 false)

private def schnorrD23 : SchnorrGroup.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

private noncomputable def schnorrFSAdv (p : SchnorrParam) :
    NoiseFSAdversary (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) Bool Bool Bool
      (schnorrGroups.Carrier p.groupParameters × Bool) Bool :=
  fun v => pure (decide (v.challengeKeys.2 = !v.challengeKeys.1))

private noncomputable def schnorrPSKAdv (p : SchnorrParam) :
    NoisePSKAdversary (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) Bool Bool
      (schnorrGroups.Carrier p.groupParameters × Bool) Bool :=
  fun v => pure (decide (v.challengeKeys.2 = !v.challengeKeys.1))

private theorem isPPTOn_schnorrFSAdv :
    IsPPTOn (encParamInput schnorrGroups _ schnorrNoiseCtx.encFSView) encBool
      (fun x => schnorrFSAdv x.param x.val) := by
  have hv := (encParamInput_val_polyTime schnorrGroups _ schnorrNoiseCtx.encFSView .id').of_enc_eq
    (g := fun x => encProd (schnorrGroups.encScalar x.param.groupParameters)
      (encProd (schnorrGroups.encScalar x.param.groupParameters) (encProd encBool
        (encProd (schnorrNoiseCtx.encTranscript x.param) (encProd encBool
          (encProd encBool encBool)))))
      (x.val.initStaticPriv, x.val.respStaticPriv, x.val.psk, x.val.transcript,
        x.val.handshakeHash, x.val.challengeKeys)) fun _ => rfl
  have hk : ComputableInPolyTime (fun x => x.val.challengeKeys)
      (encParamInput schnorrGroups _ schnorrNoiseCtx.encFSView) (encProd encBool encBool) :=
    (encProd_snd (encProd_snd (encProd_snd (encProd_snd (encProd_snd hv))))).of_enc_eq fun _ => rfl
  have hnot := (ComputableInPolyTime.ite' hk.fst'
      (ComputableInPolyTime.const (encOut := encBool) false)
      (ComputableInPolyTime.const (encOut := encBool) true)).of_enc_eq
    (encD := encBool) (g := fun x => !x.val.challengeKeys.1) fun x => by
      cases x.val.challengeKeys.1 <;> rfl
  exact (ComputableInPolyTime.decide_eq' hk.snd' hnot).isPPTOn

private theorem isPPTOn_schnorrPSKAdv :
    IsPPTOn (encParamInput schnorrGroups _ schnorrNoiseCtx.encPSKView) encBool
      (fun x => schnorrPSKAdv x.param x.val) := by
  have hv := (encParamInput_val_polyTime schnorrGroups _ schnorrNoiseCtx.encPSKView .id').of_enc_eq
    (g := fun x => encProd (schnorrGroups.encScalar x.param.groupParameters)
      (encProd (schnorrGroups.encScalar x.param.groupParameters)
        (encProd (schnorrGroups.encScalar x.param.groupParameters)
          (encProd (schnorrGroups.encScalar x.param.groupParameters)
            (encProd (schnorrNoiseCtx.encTranscript x.param) (encProd encBool
              (encProd encBool encBool))))))
      (x.val.initStaticPriv, x.val.respStaticPriv, x.val.initEphemPriv, x.val.respEphemPriv,
        x.val.transcript, x.val.handshakeHash, x.val.challengeKeys)) fun _ => rfl
  have hk : ComputableInPolyTime (fun x => x.val.challengeKeys)
      (encParamInput schnorrGroups _ schnorrNoiseCtx.encPSKView) (encProd encBool encBool) :=
    (encProd_snd (encProd_snd (encProd_snd (encProd_snd (encProd_snd (encProd_snd hv))))))
      |>.of_enc_eq fun _ => rfl
  have hnot := (ComputableInPolyTime.ite' hk.fst'
      (ComputableInPolyTime.const (encOut := encBool) false)
      (ComputableInPolyTime.const (encOut := encBool) true)).of_enc_eq
    (encD := encBool) (g := fun x => !x.val.challengeKeys.1) fun x => by
      cases x.val.challengeKeys.1 <;> rfl
  exact (ComputableInPolyTime.decide_eq' hk.snd' hnot).isPPTOn

/-- Growing-parameter positive witness over `schnorrGroups` (zero `ComputableInPolyTime.of_finite`):
unconditionally certifies uniform `evalPattern`, unary-count `sampleOverrides`,
`DDHDistinguisher.IsPPT` for `dhAnchorToDDHFamily`, classical `IsOraclePPTOn` and exact
`run_functionOracle_toWord` round-trips for `dhAnchorToDualPRF` and `pskToDualPRF` with
unary-polynomial reply caps, uniform `ikNoEEFSAttack`, and concrete `IKpsk2` FS and PSK bounds
with explicit `δ = 1 / 2 ^ p.secParam` using input-reading PPT adversaries (`schnorrFSAdv` and
`schnorrPSKAdv`), scoping `schnorrGroups.DDH` strictly to the asymptotic `Negligible`
consequence. -/
theorem schnorrGroups_noiseCompiler_nonvacuity :
    (∀ p : SchnorrParam,
      let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
        Fintype.ofEquiv _
          (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
      Experiment.advantage
        ((schnorrNoiseScheme p).noiseFSInteractiveExperiment noisePatternIKpsk2
          (schnorrFSAdv p) false)
        ((schnorrNoiseScheme p).noiseFSInteractiveExperiment noisePatternIKpsk2
          (schnorrFSAdv p) true) ≤
        (schnorrNoiseScheme p).noiseFSBound
          (schnorrGroups.familySampleExp p.secParam p.groupParameters)
          (1 / 2 ^ p.secParam : ℝ≥0) noisePatternIKpsk2 4 (schnorrFSAdv p)) ∧
    (∀ p : SchnorrParam,
      let samp := schnorrGroups.familySampleExp p.secParam p.groupParameters
      Experiment.advantage
        ((schnorrNoiseScheme p).noisePSKInteractiveExperiment noisePatternIKpsk2
          (schnorrPSKAdv p) false)
        ((schnorrNoiseScheme p).noisePSKInteractiveExperiment noisePatternIKpsk2
          (schnorrPSKAdv p) true) ≤
        PRF.advantage (fun psk ck => (schnorrNoiseScheme p).hkdf3 ck psk)
          ((schnorrNoiseScheme p).pskToDualPRF samp false noisePatternIKpsk2 6
            (schnorrPSKAdv p) false) +
        KeyDerivation.advantage (PMF.uniformOfFintype Bool) (fun _ => ())
          (schnorrNoiseScheme p).splitOp (PMF.uniformOfFintype (Bool × Bool))
          (fun _ keys => ProbComp.eval
            ((schnorrNoiseScheme p).suffixSplitKDF noisePatternIKpsk2 6
              ((schnorrNoiseScheme p).pskBase samp false)
              (pskViewAdapter (schnorrPSKAdv p)) keys)) +
        PRF.advantage (fun psk ck => (schnorrNoiseScheme p).hkdf3 ck psk)
          ((schnorrNoiseScheme p).pskToDualPRF samp false noisePatternIKpsk2 6
            (schnorrPSKAdv p) true) +
        8 * (1 / 2 ^ p.secParam : ℝ≥0)) ∧
    (∀ p : SchnorrParam,
      Experiment.advantage
        ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIKNoEE
          (schnorrNoiseScheme p).ikNoEEFSAttack false)
        ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIKNoEE
          (schnorrNoiseScheme p).ikNoEEFSAttack true) =
        1 - (Fintype.card (Bool × Bool) : ℝ≥0)⁻¹) ∧
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun param => HandshakeDHInputs (schnorrGroups.Carrier param.groupParameters) Bool) =>
        schnorrNoiseCtx.encEvalOut x.param
          ((schnorrNoiseScheme x.param).evalPattern noisePatternIKpsk2 x.val))
      (encParamInput schnorrGroups _ schnorrNoiseCtx.encInp) encBits ∧
    IsPPTOn (encProd (encHandshakeParam schnorrGroups) encUnary) encBits
      (fun x : SchnorrParam × ℕ =>
        encList (schnorrNoiseCtx.encOverride x.1) <$>
          sampleOverrides (K := Bool) (D := Bool) x.2) ∧
    (schnorrNoiseCtx.dhAnchorToDDHFamily noisePatternIKpsk2
      (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
      (fun p => (schnorrNoiseScheme p).fsMkInputs)
      (fun p => fsViewAdapter (schnorrFSAdv p)) false).IsPPT ∧
    (∀ (setup : ℕ → PMF schnorrGroups.Desc), schnorrGroups.DDH setup →
      Negligible (fun n => Game.advantage
        (schnorrGroups.ddhRealGame setup
          (schnorrNoiseCtx.dhAnchorToDDHFamily noisePatternIKpsk2
            (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
            (fun p => (schnorrNoiseScheme p).fsMkInputs)
            (fun p => fsViewAdapter (schnorrFSAdv p)) false) n)
        (schnorrGroups.ddhRandomGame setup
          (schnorrNoiseCtx.dhAnchorToDDHFamily noisePatternIKpsk2
            (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
            (fun p => (schnorrNoiseScheme p).fsMkInputs)
            (fun p => fsViewAdapter (schnorrFSAdv p)) false) n))) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun p =>
      boolPairCodec.toWord (fun _ => p.secParam + 2) (fun _ => decBoolPairNC)
        ((schnorrNoiseScheme p).dhAnchorToDualPRF
          (schnorrGroups.familySampleExp p.secParam p.groupParameters)
          noisePatternIKpsk2 4
          (fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
          (schnorrNoiseScheme p).fsMkInputs (fsViewAdapter (schnorrFSAdv p)) false)) ∧
    (∀ (p : SchnorrParam) (oracle : Bool → ProbComp (Bool × Bool))
        (prog : ProbOracleComp (fun _ : Bool => Bool × Bool) Bool),
      ProbComp.eval ((boolPairCodec.toWord (fun _ => p.secParam + 2) (fun _ => decBoolPairNC)
        prog).run (boolPairCodec.functionOracle oracle)) = ProbComp.eval (prog.run oracle)) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun p =>
      boolTripleCodec.toWord (fun _ => p.secParam + 3) (fun _ => decBoolTripleNC)
        ((schnorrNoiseScheme p).pskToDualPRF
          (schnorrGroups.familySampleExp p.secParam p.groupParameters) false
          noisePatternIKpsk2 6 (schnorrPSKAdv p) false)) ∧
    (∀ (p : SchnorrParam) (oracle : Bool → ProbComp (Bool × Bool × Bool))
        (prog : ProbOracleComp (fun _ : Bool => Bool × Bool × Bool) Bool),
      ProbComp.eval ((boolTripleCodec.toWord (fun _ => p.secParam + 3) (fun _ => decBoolTripleNC)
        prog).run (boolTripleCodec.functionOracle oracle)) = ProbComp.eval (prog.run oracle)) ∧
    IsPPTOn (encParamInput schnorrGroups _ schnorrNoiseCtx.encFSView) encBool
      (fun x => (schnorrNoiseScheme x.param).ikNoEEFSAttack x.val) := by
  have hEncQPair : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) => boolPairCodec.encodeQuery x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) (encProd encUnit encBits) := by
    have hval := schnorr_paramBool_val
    unfold boolPairCodec; realize_ppt
  have hEncQTriple : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) => boolTripleCodec.encodeQuery x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) (encProd encUnit encBits) := by
    have hval := schnorr_paramBool_val
    unfold boolTripleCodec; realize_ppt
  have hDecPair : ComputableInPolyTime
      (fun x : SchnorrParam × List Bool => schnorrNoiseCtx.encKeyPair x.1 (decBoolPairNC x.2))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits :=
    (by unfold decBoolPairNC; realize_ppt :
      ComputableInPolyTime (fun x : SchnorrParam × List Bool => decBoolPairNC x.2)
        (encProd (encHandshakeParam schnorrGroups) encBits) (encProd encBool encBool)).of_enc_eq
      fun _ => rfl
  have hDecTriple : ComputableInPolyTime
      (fun x : SchnorrParam × List Bool => schnorrNoiseCtx.encOverride x.1 (decBoolTripleNC x.2))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits :=
    (by unfold decBoolTripleNC; realize_ppt :
      ComputableInPolyTime (fun x : SchnorrParam × List Bool => decBoolTripleNC x.2)
        (encProd (encHandshakeParam schnorrGroups) encBits)
        (encProd encBool (encProd encBool encBool))).of_enc_eq fun _ => rfl
  have hCap2 : ComputableInPolyTime (fun p : SchnorrParam => p.secParam + 2)
      (encHandshakeParam schnorrGroups) encUnary :=
    (encHandshakeParam_secParam_polyTime schnorrGroups .id').unary_add' (.const 2)
  have hCap3 : ComputableInPolyTime (fun p : SchnorrParam => p.secParam + 3)
      (encHandshakeParam schnorrGroups) encUnary :=
    (encHandshakeParam_secParam_polyTime schnorrGroups .id').unary_add' (.const 3)
  have hAdapt := schnorrNoiseCtx.isPPTOn_fsViewAdapter schnorrFSAdv isPPTOn_schnorrFSAdv
  have hDDHPPT := schnorrNoiseCtx.isPPT_dhAnchorToDDH schnorrNoiseCtx.encFSCtx noisePatternIKpsk2
    (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
    schnorrNoiseCtx.isPPTOn_fsCtxSampler (fun p => (schnorrNoiseScheme p).fsMkInputs)
    schnorrNoiseCtx.computable_fsMkInputs (fun p => fsViewAdapter (schnorrFSAdv p)) hAdapt false
  refine ⟨fun p => ?_, fun p => ?_,
    fun p => (schnorrNoiseScheme p).noiseIKNoEE_breaks_forwardSecrecy_counterexample,
    schnorrNoiseCtx.computable_evalPattern noisePatternIKpsk2,
    schnorrNoiseCtx.isPPTOn_sampleOverrides, hDDHPPT, fun _ hDDH => hDDH _ hDDHPPT,
    schnorrNoiseCtx.isOraclePPTOn_dhAnchorToDualPRF schnorrNoiseCtx.encFSCtx noisePatternIKpsk2 4
      (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
      schnorrNoiseCtx.isPPTOn_fsCtxSampler (fun p => (schnorrNoiseScheme p).fsMkInputs)
      schnorrNoiseCtx.computable_fsMkInputs (fun p => fsViewAdapter (schnorrFSAdv p)) hAdapt false
      encUnit (fun _ => boolPairCodec) hEncQPair (fun _ => decBoolPairNC) hDecPair
      (fun p => p.secParam + 2) hCap2,
    fun _ oracle prog => boolPairCodec.run_functionOracle_toWord oracle
      (fun _ _ _ => Nat.le_add_left 2 _) (fun _ ⟨_, _⟩ => rfl) prog,
    schnorrNoiseCtx.isOraclePPTOn_pskToDualPRF (fun _ => false) (.const (encBool false))
      noisePatternIKpsk2 6 schnorrPSKAdv isPPTOn_schnorrPSKAdv false
      encUnit (fun _ => boolTripleCodec) hEncQTriple (fun _ => decBoolTripleNC) hDecTriple
      (fun p => p.secParam + 3) hCap3,
    fun _ oracle prog => boolTripleCodec.run_functionOracle_toWord oracle
      (fun _ _ _ => Nat.le_add_left 3 _) (fun _ ⟨_, _, _⟩ => rfl) prog,
    schnorrNoiseCtx.isPPTOn_ikNoEEFSAttack⟩
  · let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
      Fintype.ofEquiv _
        (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
    exact (schnorrNoiseScheme p).noiseIKpsk2_compiler_forwardSecrecy_adv_le
      (schnorrNoise_aeadStatic_correct p) (schnorrNoise_aeadEmpty_correct p)
      (schnorrGroups.smul_generator_bijective p.groupParameters)
      (schnorrGroups.familySampleExp p.secParam p.groupParameters)
      (schnorrGroups.closeTo_uniform_familySampleExp p.secParam p.groupParameters) (schnorrFSAdv p)
  · have : Finite (schnorrGroups.Carrier p.groupParameters) :=
      Finite.of_equiv _
        (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
    exact (schnorrNoiseScheme p).noiseIKpsk2_psk_confidentiality_adv_le
      (schnorrNoise_aeadStatic_correct p) (schnorrNoise_aeadEmpty_correct p)
      (schnorrGroups.familySampleExp p.secParam p.groupParameters)
      (schnorrGroups.closeTo_uniform_familySampleExp p.secParam p.groupParameters)
      false (schnorrPSKAdv p)

/-- Negative witness 1: any constant finite Schnorr group setup (`schnorrD23`, order `11` mod `23`)
fails `PrimeOrderGroupFamily.DDH`, confirming that `DDH` genuinely requires growing group orders. -/
theorem not_schnorrGroups_ddh_const_d23 :
    ¬ schnorrGroups.DDH (fun _ => PMF.pure (schnorrD23 : schnorrGroups.Desc)) :=
  PrimeOrderGroupFixture.not_ddh_const schnorrGroups schnorrD23

private def extractEphem? {G CTStatic : Type} (wt : WireToken G CTStatic) : Option G :=
  match wireTokenToSum wt with
  | Sum.inl pk => some pk
  | Sum.inr _ => none

private def parseIKEphem? {G CTStatic CTEmpty : Type}
    (tr : List (CompiledMessage G CTStatic CTEmpty)) : Option (G × G) :=
  match tr with
  | [m1, m2] =>
    match m1.wireTokens, m2.wireTokens with
    | [.ephemeral eIPub, _], [.ephemeral eRPub] => some (eIPub, eRPub)
    | _, _ => none
  | _ => none

private theorem computable_parseIKEphem? (p : SchnorrParam) :
    let encG := schnorrGroups.encodeEmbedding p.groupParameters
    ComputableInPolyTime
      (parseIKEphem? (G := schnorrGroups.Carrier p.groupParameters)
        (CTStatic := schnorrGroups.Carrier p.groupParameters × Bool) (CTEmpty := Bool))
      (schnorrNoiseCtx.encTranscript p) (encOption (encProd encG encG)) := by
  let encG := schnorrGroups.encodeEmbedding p.groupParameters
  let encS := schnorrNoiseCtx.encS p
  let encWT := encWireToken encG encS
  let encMsg := encCompiledMessage encG encS encBool
  let encTr := schnorrNoiseCtx.encTranscript p
  have hExt : ComputableInPolyTime
      (extractEphem? (G := schnorrGroups.Carrier p.groupParameters)
        (CTStatic := schnorrGroups.Carrier p.groupParameters × Bool))
      encWT (encOption encG) := by
    have := computable_wireTokenToSum encG encS
    unfold extractEphem?; realize_ppt
  have hfn : ComputableInPolyTime
      (fun tr : List (CompiledMessage (schnorrGroups.Carrier p.groupParameters)
          (schnorrGroups.Carrier p.groupParameters × Bool) Bool) =>
        if decide (tr.length = 2) then
          let m1 := tr.headD ⟨[], none⟩
          let m2 := tr.tail.headD ⟨[], none⟩
          if decide (m1.wireTokens.length = 2) && decide (m2.wireTokens.length = 1) then
            match extractEphem? (m1.wireTokens.headD (.ephemeral 0)),
                  extractEphem? (m2.wireTokens.headD (.ephemeral 0)) with
            | some e1, some e2 => some (e1, e2)
            | _, _ => none
          else none
        else none)
      encTr (encOption (encProd encG encG)) := by
    realize_ppt
  refine hfn.of_enc_eq fun tr => ?_
  rcases tr with _ | ⟨⟨wt1, _⟩, _ | ⟨⟨wt2, _⟩, _ | _⟩⟩ <;> try rfl
  rcases wt1 with _ | ⟨w1, _ | ⟨_, _ | _⟩⟩ <;> rcases wt2 with _ | ⟨u1, _ | _⟩ <;>
    (try cases w1) <;> (try cases u1) <;> rfl

private noncomputable def fixedGroupIKBruteForceCore (p : SchnorrParam)
    (x : ZMod (schnorrGroups.order p.groupParameters) ×
      ZMod (schnorrGroups.order p.groupParameters) ×
      Option (schnorrGroups.Carrier p.groupParameters × schnorrGroups.Carrier p.groupParameters) ×
      Bool × (Bool × Bool)) : Bool :=
  match x.2.2.1 with
  | none => false
  | some (e1, e2) =>
    let eI := ((schnorrGroups.smul_generator_bijective p.groupParameters).surjective e1).choose
    let S := schnorrNoiseScheme p
    let inp := S.fsMkInputs e1 e2 (eI • e2) (x.1, x.2.1, x.2.2.2.1)
    decide (x.2.2.2.2 = S.split (S.evalPattern noisePatternIK inp).2)

private noncomputable def fixedGroupIKBruteForceBit (p : SchnorrParam)
    (v : NoiseFSView (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) Bool Bool Bool
      (schnorrGroups.Carrier p.groupParameters × Bool) Bool) : Bool :=
  fixedGroupIKBruteForceCore p
    (v.initStaticPriv, v.respStaticPriv, parseIKEphem? v.transcript, v.psk, v.challengeKeys)

/-- Negative witness 2 (fixed-group `IsPPTOn` collapse): at any fixed `p : SchnorrParam`, a
brute-force discrete-log attacker against the forward-secret `noisePatternIK` (which includes `ee`)
still satisfies fixed-group `IsPPTOn (schnorrNoiseCtx.encFSView p) encBool` via
`ComputableInPolyTime.of_finite` and achieves exact distinguishing advantage
`1 - |Bool × Bool|⁻¹`, demonstrating why fixed-group `IsPPTOn` does not separate
`noisePatternIKNoEE` from `noisePatternIK`. -/
theorem fixedGroup_ik_bruteForce_collapse (p : SchnorrParam) :
    let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
      Fintype.ofEquiv _
        (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
    IsPPTOn (schnorrNoiseCtx.encFSView p) encBool (fun v => pure (fixedGroupIKBruteForceBit p v)) ∧
    Experiment.advantage
      ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIK
        (fun v => pure (fixedGroupIKBruteForceBit p v)) false)
      ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIK
        (fun v => pure (fixedGroupIKBruteForceBit p v)) true) =
      1 - (Fintype.card (Bool × Bool) : ℝ≥0)⁻¹ := by
  let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
    Fintype.ofEquiv _
      (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
  have hparse := (computable_parseIKEphem? p).comp
    (encNoiseFSView_transcript_polyTime _ _ _ _ _ _ _
      (ComputableInPolyTime.id' (encIn := schnorrNoiseCtx.encFSView p)))
  have hbit : IsPPTOn (schnorrNoiseCtx.encFSView p) encBool
      (fun v => pure (fixedGroupIKBruteForceBit p v)) :=
    ((ComputableInPolyTime.of_finite (fixedGroupIKBruteForceCore p)).comp
      ((encNoiseFSView_initStaticPriv_polyTime _ _ _ _ _ _ _ .id').prod
      ((encNoiseFSView_respStaticPriv_polyTime _ _ _ _ _ _ _ .id').prod
        (hparse.prod ((encNoiseFSView_psk_polyTime _ _ _ _ _ _ _ .id').prod
          (encNoiseFSView_challengeKeys_polyTime _ _ _ _ _ _ _ .id')))))).isPPTOn
  refine ⟨hbit, ?_⟩
  have hRecomp : ∀ (sI sR eI eR : ZMod (schnorrGroups.order p.groupParameters)) (psk : Bool)
      (keys : Bool × Bool),
      let (tr, stF) := (schnorrNoiseScheme p).evalPattern noisePatternIK
        (HandshakeDHInputs.ofScalars (schnorrNoiseScheme p).g ⟨sI, sR, eI, eR, psk⟩)
      fixedGroupIKBruteForceBit p ⟨sI, sR, psk, tr, stF.core.handshakeHash, keys⟩ =
        decide (keys = (schnorrNoiseScheme p).split stF) := by
    intro sI sR eI eR psk keys
    have heI : ((schnorrGroups.smul_generator_bijective p.groupParameters).surjective
        (eI • (schnorrNoiseScheme p).g)).choose = eI :=
      (schnorrGroups.smul_generator_bijective p.groupParameters).injective
        ((schnorrGroups.smul_generator_bijective p.groupParameters).surjective _).choose_spec
    have hTr : parseIKEphem?
        ((schnorrNoiseScheme p).evalPattern noisePatternIK
          (HandshakeDHInputs.ofScalars (schnorrNoiseScheme p).g ⟨sI, sR, eI, eR, psk⟩)).1 =
        some (eI • (schnorrNoiseScheme p).g, eR • (schnorrNoiseScheme p).g) := rfl
    simp only [fixedGroupIKBruteForceBit, fixedGroupIKBruteForceCore,
      NoiseCompilerScheme.fsMkInputs, hTr, heI]
    simp [HandshakeDHInputs.ofScalars, smul_smul, mul_comm]
  have hReal : Game.succProbability (ProbComp.eval ((schnorrNoiseScheme p).noiseFSExperiment
      noisePatternIK (fun v => pure (fixedGroupIKBruteForceBit p v)) false)) = 1 := by
    simp only [noiseFSExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform,
      pmf_norm, hRecomp, decide_true, PMF.bind_const, Game.succProbability, PMF.pure_apply,
      ENNReal.toNNReal_one]
  have hIdeal : Game.succProbability (ProbComp.eval ((schnorrNoiseScheme p).noiseFSExperiment
      noisePatternIK (fun v => pure (fixedGroupIKBruteForceBit p v)) true)) =
      (Fintype.card (Bool × Bool) : ℝ≥0)⁻¹ := by
    have hTrue : (ProbComp.eval ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIK
        (fun v => pure (fixedGroupIKBruteForceBit p v)) true)) true =
        (Fintype.card (Bool × Bool) : ENNReal)⁻¹ := by
      simp only [noiseFSExperiment, ↓reduceIte, ProbComp.eval_uniform, pmf_norm, hRecomp]
      iterate 5 refine Probability.PMF.bind_apply_of_forall _ fun _ => ?_
      simpa only [eq_comm] using
        Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (α := Bool × Bool) _
    simp only [Game.succProbability, hTrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  rw [Experiment.advantage, Game.advantage_eq_tsub_of_le (by
    rw [hReal, hIdeal]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := Bool × Bool))),
    hReal, hIdeal]

end SchnorrNoiseWitness

/-! ### 4. Growing-parameter `schnorrGroups` PQXDH efficiency and boundary witnesses -/

section SchnorrPQXDHWitness

open Cslib.Probability Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime (encProd_mk encProd_fst encProd_snd
  encSilentOption_some decide_eq_of_enc)
open scoped ENNReal NNReal

private noncomputable def pqxdhSchnorrScheme (p : SchnorrParam) :
    PQXDHScheme (schnorrGroups.Carrier p.groupParameters) (schnorrGroups.order p.groupParameters)
      (BitString p.secParam) (BitString p.secParam) (BitString p.secParam) (BitString p.secParam)
      Unit Unit (Bool × List Bool) Bool (BitString p.secParam) (BitString p.secParam)
      (schnorrGroups.Carrier p.groupParameters × schnorrGroups.Carrier p.groupParameters)
      (BitString p.secParam ×
        (schnorrGroups.Carrier p.groupParameters × schnorrGroups.Carrier p.groupParameters)) where
  g := schnorrGroups.generator p.groupParameters
  pqKem :=
    { keyGen := pure (0, 0)
      encaps := fun pk => do
        let k ← $ᵗ BitString p.secParam
        return (k + pk, k)
      decaps := fun sk ct => some (ct + sk) }
  sig :=
    { keyGen := pure ((), ())
      sign := fun _ m => pure m.1
      verify := fun _ m σ => decide (σ = m.1) }
  aead :=
    { encrypt := fun k m ad _ => (k + m, ad)
      decrypt := fun k ct ad _ => if ct.2 = ad then some (k + ct.1) else none }
  encodeAD a b := (a, b)
  encodeSPKMsg x := (false, schnorrGroups.encode p.groupParameters x)
  encodePQPKMsg pk := (true, encBitString p.secParam pk)
  hkdfCombine dh1 dh2 dh3 dh4 ssPQ :=
    BitString.ofList p.secParam (schnorrGroups.encode p.groupParameters dh1) +
    BitString.ofList p.secParam (schnorrGroups.encode p.groupParameters dh2) +
    BitString.ofList p.secParam (schnorrGroups.encode p.groupParameters dh3) +
    BitString.ofList p.secParam
      (encSilentOption (schnorrGroups.encodeEmbedding p.groupParameters) dh4) +
    ssPQ

private theorem pqxdhSchnorr_kem_correct (p : SchnorrParam) :
    (pqxdhSchnorrScheme p).pqKem.Correct := by
  intro ⟨pk, sk⟩ hK ⟨ct, k⟩ hE
  simp only [pqxdhSchnorrScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hK
  obtain ⟨rfl, rfl⟩ := hK
  simp only [pqxdhSchnorrScheme, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hE
  obtain ⟨r, _, rfl, rfl⟩ := hE
  simp [pqxdhSchnorrScheme]

private theorem pqxdhSchnorr_sig_correct (p : SchnorrParam) :
    (pqxdhSchnorrScheme p).sig.Correct := by
  intro ⟨_, _⟩ _ m σ hS
  simp only [pqxdhSchnorrScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hS
  simp [pqxdhSchnorrScheme, hS]

private theorem pqxdhSchnorr_aead_correct (p : SchnorrParam) :
    (pqxdhSchnorrScheme p).aead.Correct :=
  fun _ _ _ _ => by simp [pqxdhSchnorrScheme]

private theorem pqxdhSchnorr_aead_adCheck (p : SchnorrParam) :
    ∀ k m ad₁ ad₂ n, ad₁ ≠ ad₂ →
      (pqxdhSchnorrScheme p).aead.decrypt k
        ((pqxdhSchnorrScheme p).aead.encrypt k m ad₁ n) ad₂ n = none :=
  fun _ _ _ _ _ hne => by simp [pqxdhSchnorrScheme, hne]

private theorem isPPTOn_pqxdhSchnorrKEMKeyGen :
    IsPPTOn (encHandshakeParam schnorrGroups) encBits
      (fun p => encProd (encBitString p.secParam) (encBitString p.secParam) <$>
        (pqxdhSchnorrScheme p).pqKem.keyGen) := by
  have hzero : ComputableInPolyTime
      (fun p : SchnorrParam => encBitString p.secParam (0 : BitString p.secParam))
      (encHandshakeParam schnorrGroups) encBits :=
    ((ComputableInPolyTime.bitsReplicate false).comp
      (encHandshakeParam_secParam_polyTime schnorrGroups .id')).of_enc_eq fun p => by
        change List.ofFn (fun _ : Fin p.secParam => false) = List.replicate p.secParam false
        exact List.ofFn_const _ _
  exact (encProd_mk hzero hzero).isPPTOn.congr fun _ => by
    simp only [pqxdhSchnorrScheme, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem isPPTOn_pqxdhSchnorrKEMEncaps :
    IsPPTOn (encParamInput schnorrGroups (fun p => BitString p.secParam)
        (fun p => encBitString p.secParam)) encBits
      (fun x => encProd (encBitString x.param.secParam) (encBitString x.param.secParam) <$>
        (pqxdhSchnorrScheme x.param).pqKem.encaps x.val) := by
  have hp0 := encParamInput_param_polyTime schnorrGroups (fun p => BitString p.secParam)
    (fun p => encBitString p.secParam) .id'
  have hpk0 := encParamInput_val_polyTime schnorrGroups (fun p => BitString p.secParam)
    (fun p => encBitString p.secParam) .id'
  have hunif : IsPPTOn (encParamInput schnorrGroups (fun p => BitString p.secParam)
      (fun p => encBitString p.secParam)) encBits
      (fun x => encBitString x.param.secParam <$> ProbComp.uniform (BitString x.param.secParam)) :=
    (ComputableInPolyTime.uniformBitString
      (encHandshakeParam_secParam_polyTime schnorrGroups .id')).preprocess hp0
  refine (IsPPTOn.dbind (second := fun x k =>
      pure (encProd (encBitString x.param.secParam) (encBitString x.param.secParam)
        (k + x.val, k))) hunif fun s1 hk =>
    (encProd_mk ((ComputableInPolyTime.bitsZipWithInput Bool.xor hk (hpk0.comp s1)).of_enc_eq
      fun _ => by
        simp only [encBits_apply, encBitString_apply, Function.comp_apply,
          Cslib.BitString.ofFn_add])
      hk).isPPTOn).congr fun _ => ?_
  simp only [pqxdhSchnorrScheme, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]

private theorem computable_pqxdhSchnorrKEMDecaps :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => BitString p.secParam × BitString p.secParam) =>
        encSilentOption (encBitString x.param.secParam)
          ((pqxdhSchnorrScheme x.param).pqKem.decaps x.val.1 x.val.2))
      (encParamInput schnorrGroups (fun p => BitString p.secParam × BitString p.secParam)
        (fun p => encProd (encBitString p.secParam) (encBitString p.secParam)))
      encBits := by
  have hv := encParamInput_val_polyTime schnorrGroups
    (fun p => BitString p.secParam × BitString p.secParam)
    (fun p => encProd (encBitString p.secParam) (encBitString p.secParam)) .id'
  exact encSilentOption_some ((ComputableInPolyTime.bitsZipWithInput Bool.xor
    (encProd_snd hv) (encProd_fst hv)).of_enc_eq fun _ => by
      simp only [encBits_apply, encBitString_apply, Cslib.BitString.ofFn_add])

private theorem computable_pqxdhSchnorrHKDF :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
        schnorrGroups.Carrier p.groupParameters × schnorrGroups.Carrier p.groupParameters ×
          schnorrGroups.Carrier p.groupParameters ×
          Option (schnorrGroups.Carrier p.groupParameters) × BitString p.secParam) =>
        encBitString x.param.secParam
          ((pqxdhSchnorrScheme x.param).hkdfCombine
            x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2.1 x.val.2.2.2.2))
      (encParamInput schnorrGroups _ (fun p =>
        encProd (schnorrGroups.encodeEmbedding p.groupParameters)
          (encProd (schnorrGroups.encodeEmbedding p.groupParameters)
            (encProd (schnorrGroups.encodeEmbedding p.groupParameters)
              (encProd (encSilentOption (schnorrGroups.encodeEmbedding p.groupParameters))
                (encBitString p.secParam))))))
      encBits := by
  let V : SchnorrParam → Type := fun p =>
    schnorrGroups.Carrier p.groupParameters × schnorrGroups.Carrier p.groupParameters ×
      schnorrGroups.Carrier p.groupParameters ×
      Option (schnorrGroups.Carrier p.groupParameters) × BitString p.secParam
  let encV : ∀ p, V p ↪ List Bool := fun p =>
    encProd (schnorrGroups.encodeEmbedding p.groupParameters)
      (encProd (schnorrGroups.encodeEmbedding p.groupParameters)
        (encProd (schnorrGroups.encodeEmbedding p.groupParameters)
          (encProd (encSilentOption (schnorrGroups.encodeEmbedding p.groupParameters))
            (encBitString p.secParam))))
  have hp := encParamInput_param_polyTime schnorrGroups V encV .id'
  have hv := encParamInput_val_polyTime schnorrGroups V encV .id'
  have hn := encHandshakeParam_secParam_polyTime schnorrGroups hp
  let ofL {w : ParamInput schnorrGroups V → List Bool}
      (hw : ComputableInPolyTime w (encParamInput schnorrGroups V encV) encBits) :
      ComputableInPolyTime (fun x => encBitString x.param.secParam
        (BitString.ofList x.param.secParam (w x))) (encParamInput schnorrGroups V encV) encBits :=
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend hw ((ComputableInPolyTime.bitsReplicate false).comp hn))
      hn).of_enc_eq fun _ => by
        simp only [encBits_apply, encBitString_apply, Function.comp_apply,
          Cslib.BitString.ofFn_ofList_eq_take]
  let xorB {u v : ∀ x : ParamInput schnorrGroups V, BitString x.param.secParam}
      (hu : ComputableInPolyTime (fun x => encBitString x.param.secParam (u x))
        (encParamInput schnorrGroups V encV) encBits)
      (hv' : ComputableInPolyTime (fun x => encBitString x.param.secParam (v x))
        (encParamInput schnorrGroups V encV) encBits) :
      ComputableInPolyTime (fun x => encBitString x.param.secParam (u x + v x))
        (encParamInput schnorrGroups V encV) encBits :=
    (ComputableInPolyTime.bitsZipWithInput Bool.xor hu hv').of_enc_eq fun _ => by
      simp only [encBits_apply, encBitString_apply, Cslib.BitString.ofFn_add]
  have r1 := encProd_snd hv
  have r2 := encProd_snd r1
  have r3 := encProd_snd r2
  exact xorB (xorB (xorB (xorB (ofL (encProd_fst hv)) (ofL (encProd_fst r1)))
    (ofL (encProd_fst r2))) (ofL (encProd_fst r3))) (encProd_snd r3)

private noncomputable def pqxdhSchnorrCtx :
    PQXDHEncCtx schnorrGroups pqxdhSchnorrScheme where
  hGen _ := rfl
  encPKPQ p := encBitString p.secParam
  encSKPQ p := encBitString p.secParam
  encCTPQ p := encBitString p.secParam
  encKPQ p := encBitString p.secParam
  encPKSig _ := encUnit
  encMsgSig _ := encProd encBool encBits
  encSig _ := encBool
  encK p := encBitString p.secParam
  hKEMKeyGen := isPPTOn_pqxdhSchnorrKEMKeyGen
  hKEMEncaps := isPPTOn_pqxdhSchnorrKEMEncaps
  hKEMDecaps := computable_pqxdhSchnorrKEMDecaps
  hHKDFCombine := computable_pqxdhSchnorrHKDF
  hEncodeSPK := (encProd_mk (ComputableInPolyTime.const (encBool false))
    (encParamInput_val_polyTime schnorrGroups (fun p => schnorrGroups.Carrier p.groupParameters)
      (fun p => schnorrGroups.encodeEmbedding p.groupParameters) .id')).of_enc_eq fun _ => rfl
  hEncodePQPK := (encProd_mk (ComputableInPolyTime.const (encBool true))
    (encParamInput_val_polyTime schnorrGroups (fun p => BitString p.secParam)
      (fun p => encBitString p.secParam) .id')).of_enc_eq fun _ => rfl

private theorem encCodec_decode_iff {Q : Type} (enc : Q ↪ List Bool) (req : Unit × List Bool)
    (q : Q) :
    (@dite _ (∃ y, enc y = req.2) (Classical.propDecidable _)
      (fun h => some h.choose) (fun _ => none)) = some q ↔ ((), enc q) = req := by
  rcases req with ⟨⟨⟩, w⟩
  constructor
  · intro h
    split_ifs at h with hex
    · obtain rfl := Option.some.inj h
      exact Prod.ext rfl hex.choose_spec
  · intro h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    have hex : ∃ y, enc y = enc q := ⟨q, rfl⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact enc.injective hex.choose_spec

private noncomputable def encOracleCodec {Q Out : Type}
    (encQ : Q ↪ List Bool) (encOut : Out ↪ List Bool) :
    OracleCodec Unit Q fun _ => Out where
  encodeQuery q := ((), encQ q)
  decodeQuery req :=
    @dite _ (∃ y, encQ y = req.2) (Classical.propDecidable _)
      (fun h => some h.choose) (fun _ => none)
  decodeQuery_eq_some_iff := encCodec_decode_iff encQ
  encodeReply _ := encOut

private def pqxdhInputReadAdv (p : SchnorrParam) :
    PQXDHScheme.PQXDHHybridAdversary (schnorrGroups.Carrier p.groupParameters)
      (BitString p.secParam) (BitString p.secParam) (BitString p.secParam) :=
  fun v => pure (decide (v.challengeKey = 0))

private theorem isPPTOn_pqxdhInputReadAdv :
    IsPPTOn pqxdhSchnorrCtx.encHybridViewIn encBool (fun x => pqxdhInputReadAdv x.param x.val) := by
  have hp := encParamInput_param_polyTime schnorrGroups _ pqxdhSchnorrCtx.encHybridView .id'
  have hv := (encParamInput_val_polyTime schnorrGroups _
    pqxdhSchnorrCtx.encHybridView .id').of_enc_eq fun _ => rfl
  have hkey := encProd_snd (encProd_snd (encProd_snd (encProd_snd
    (encProd_snd (encProd_snd (encProd_snd hv))))))
  have hzero : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups _ =>
        pqxdhSchnorrCtx.encK x.param (0 : BitString x.param.secParam))
      pqxdhSchnorrCtx.encHybridViewIn encBits :=
    ((ComputableInPolyTime.bitsReplicate false).comp
      (encHandshakeParam_secParam_polyTime schnorrGroups hp)).of_enc_eq fun x => by
        change List.ofFn (fun _ : Fin x.param.secParam => false) =
          List.replicate x.param.secParam false
        exact List.ofFn_const _ _
  exact (decide_eq_of_enc hkey hzero).isPPTOn

private def pqxdhBundleAdv (p : SchnorrParam) :
    PQXDHScheme.PQXDHBundleAuthAdversary (schnorrGroups.Carrier p.groupParameters)
      (BitString p.secParam) Unit Bool :=
  fun _ spk s1 pqpk s2 => pure (spk, s1, pqpk, s2)

private def decBoolWord (w : List Bool) : Bool := w.getD 0 false

private theorem computable_decBitString :
    ComputableInPolyTime
      (fun x : SchnorrParam × List Bool =>
        pqxdhSchnorrCtx.encK x.1 (BitString.ofList x.1.secParam x.2))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits := by
  have hn := (encHandshakeParam_secParam_polyTime schnorrGroups .id').comp
    (ComputableInPolyTime.fst _ encBits)
  exact (ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd _ encBits)
      ((ComputableInPolyTime.bitsReplicate false).comp hn))
    hn).of_enc_eq fun x => by
      change List.ofFn (BitString.ofList x.1.secParam x.2) =
        List.take x.1.secParam (x.2 ++ List.replicate x.1.secParam false)
      exact Cslib.BitString.ofFn_ofList_eq_take x.1.secParam x.2

private theorem isPPTOn_pqxdhBundleAdv :
    IsPPTOn pqxdhSchnorrCtx.encBundleAuthIn encBits (fun x =>
      let (pkSig, spk, s1, pqpk, s2) := x.val
      pqxdhSchnorrCtx.encBundleAuthOut x.param <$>
        pqxdhBundleAdv x.param pkSig spk s1 pqpk s2) := by
  have hv := encParamInput_val_polyTime schnorrGroups
    (fun p => Unit × schnorrGroups.Carrier p.groupParameters × Bool × BitString p.secParam × Bool)
    (fun p => encProd encUnit (pqxdhSchnorrCtx.encBundleAuthOut p)) .id'
  exact (encProd_snd hv).isPPTOn.congr fun _ => by
    simp only [pqxdhBundleAdv, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem computable_decBoolWord :
    ComputableInPolyTime
      (fun x : SchnorrParam × List Bool => pqxdhSchnorrCtx.encSig x.1 (decBoolWord x.2))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits := by
  have hbit : ComputableInPolyTime decBoolWord encBits encBool :=
    ((ComputableInPolyTime.bitsTakeWithInput .id' (.const 1)).decide_eq'
      (.const [true])).of_enc_eq fun w => by cases w with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  exact (hbit.comp (ComputableInPolyTime.snd _ encBits)).of_enc_eq fun _ => rfl

/-- Growing-parameter positive witness over `schnorrGroups` (zero `ComputableInPolyTime.of_finite`):
unconditionally instantiates `PQXDHEncCtx` and all 10 uniform `(1^n, d)` strict-PPT and strict
oracle-PPT PQXDH reduction certificates (including `isPPTOn_sampleOptScalar`,
`isPPTOn_pqxdhLiftToClassical`, `isPPTOn_pqxdhLiftToPQ`,
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`, unary-linear reply cap `p.secParam`, and
`OracleCodec.run_functionOracle_toWord` soundness) on input-reading adversaries, and scopes
`schnorrGroups.DDH` strictly to the asymptotic `Negligible` consequence. -/
theorem schnorrGroups_pqxdh_efficiency_nonvacuity (p : SchnorrParam) :
    let clAdv := fun q => (pqxdhSchnorrScheme q).pqxdhLiftToClassical (pqxdhInputReadAdv q)
    let pqAdv := fun q => (pqxdhSchnorrScheme q).pqxdhLiftToPQ (pqxdhInputReadAdv q)
    let clCodec := fun q => encOracleCodec
      (encProd (pqxdhSchnorrCtx.encG q) (encProd (pqxdhSchnorrCtx.encG q)
        (encProd (encSilentOption (pqxdhSchnorrCtx.encG q)) (encBitString q.secParam))))
      (encBitString q.secParam)
    let pqCodec := fun q => encOracleCodec
      (encProd (pqxdhSchnorrCtx.encG q) (encProd (pqxdhSchnorrCtx.encG q)
        (encProd (pqxdhSchnorrCtx.encG q) (encSilentOption (pqxdhSchnorrCtx.encG q)))))
      (encBitString q.secParam)
    let sigCodec := fun _ : SchnorrParam => encOracleCodec (encProd encBool encBits) encBool
    (∀ useOPK : Bool, IsPPTOn (encHandshakeParam schnorrGroups) encBits (fun q =>
      encSilentOption (schnorrGroups.encScalar q.groupParameters) <$>
        PQXDHScheme.sampleOptScalar
          (schnorrGroups.familySampleExp q.secParam q.groupParameters) useOPK)) ∧
    IsPPTOn pqxdhSchnorrCtx.encClassicalViewIn encBool (fun x => clAdv x.param x.val) ∧
    IsPPTOn pqxdhSchnorrCtx.encPQViewIn encBool (fun x => pqAdv x.param x.val) ∧
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := schnorrGroups)
      (fun n d X Y Z => (pqxdhSchnorrScheme ⟨n, d⟩).pqxdhClassicalToDDH
        (schnorrGroups.familySampleExp n d) true (clAdv ⟨n, d⟩) X Y Z) ∧
    (∀ (setup : ℕ → PMF schnorrGroups.Desc), schnorrGroups.DDH setup →
      Negligible (fun n => Game.advantage
        (schnorrGroups.ddhRealGame setup (fun n d X Y Z =>
          (pqxdhSchnorrScheme ⟨n, d⟩).pqxdhClassicalToDDH
            (schnorrGroups.familySampleExp n d) true (clAdv ⟨n, d⟩) X Y Z) n)
        (schnorrGroups.ddhRandomGame setup (fun n d X Y Z =>
          (pqxdhSchnorrScheme ⟨n, d⟩).pqxdhClassicalToDDH
            (schnorrGroups.familySampleExp n d) true (clAdv ⟨n, d⟩) X Y Z) n))) ∧
    IsPPTOn pqxdhSchnorrCtx.encKEMChallengeIn encBool
      (fun x => (pqxdhSchnorrScheme x.param).pqxdhPQToKEMCPA
        (schnorrGroups.familySampleExp x.param.secParam x.param.groupParameters)
        true (pqAdv x.param) x.val) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun q =>
      (clCodec q).toWord (fun _ => q.secParam) (fun _ w => BitString.ofList q.secParam w)
        ((pqxdhSchnorrScheme q).pqxdhClassicalToDualPRF
          (schnorrGroups.familySampleExp q.secParam q.groupParameters) true (clAdv q))) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun q =>
      (pqCodec q).toWord (fun _ => q.secParam) (fun _ w => BitString.ofList q.secParam w)
        ((pqxdhSchnorrScheme q).pqxdhPQToDualPRF
          (schnorrGroups.familySampleExp q.secParam q.groupParameters) true (pqAdv q))) ∧
    IsOraclePPTOn pqxdhSchnorrCtx.encPKSigIn encBits (fun x =>
      pqxdhSchnorrCtx.encForgeOut x.param <$>
        (sigCodec x.param).toWord (fun _ => 1) (fun _ => decBoolWord)
          ((pqxdhSchnorrScheme x.param).pqxdhBundleAuthToEUFCMA
            (schnorrGroups.familySampleExp x.param.secParam x.param.groupParameters)
            (pqxdhBundleAdv x.param) x.val)) ∧
    IsPPTOn pqxdhSchnorrCtx.encScalarIn encBits (fun x =>
      pqxdhSchnorrCtx.encMITMPhase1Out x.param <$>
        (pqxdhSchnorrScheme x.param).pqxdhUnverifiedMITMPhase1 x.val) ∧
    IsPPTOn pqxdhSchnorrCtx.encMITMPhase2In encBool (fun x =>
      let (spkM, skM, ikA, ekA, pqct, ikB, k) := x.val
      (pqxdhSchnorrScheme x.param).pqxdhUnverifiedMITMPhase2 spkM skM ikA ekA pqct ikB k) ∧
    (∀ oracle : _ → ProbComp (BitString p.secParam),
      ProbComp.eval (((clCodec p).toWord (fun _ => p.secParam)
        (fun _ w => BitString.ofList p.secParam w)
        ((pqxdhSchnorrScheme p).pqxdhClassicalToDualPRF
          (schnorrGroups.familySampleExp p.secParam p.groupParameters) true (clAdv p))).run
        ((clCodec p).functionOracle oracle)) =
      ProbComp.eval (((pqxdhSchnorrScheme p).pqxdhClassicalToDualPRF
        (schnorrGroups.familySampleExp p.secParam p.groupParameters) true (clAdv p)).run
        oracle)) := by
  intro clAdv pqAdv clCodec pqCodec sigCodec
  have hCl := isPPTOn_pqxdhLiftToClassical pqxdhSchnorrCtx pqxdhInputReadAdv
    isPPTOn_pqxdhInputReadAdv
  have hPQ := isPPTOn_pqxdhLiftToPQ pqxdhSchnorrCtx pqxdhInputReadAdv isPPTOn_pqxdhInputReadAdv
  have hDDH := isPPT_pqxdhClassicalToDDH pqxdhSchnorrCtx true clAdv hCl
  have hSec := encHandshakeParam_secParam_polyTime schnorrGroups .id'
  let encUnitQuery {V : SchnorrParam → Type} (encV : ∀ q, V q ↪ List Bool) :
      ComputableInPolyTime (fun x : ParamInput schnorrGroups V => ((), encV x.param x.val))
        (encParamInput schnorrGroups V encV) (encProd encUnit encBits) :=
    (ComputableInPolyTime.const ()).prod (encParamInput_val_polyTime schnorrGroups V encV .id')
  refine ⟨fun useOPK => isPPTOn_sampleOptScalar schnorrGroups useOPK, hCl, hPQ, hDDH,
    fun _ hddh => hddh _ hDDH,
    isPPTOn_pqxdhPQToKEMCPA pqxdhSchnorrCtx true pqAdv hPQ,
    isOraclePPTOn_pqxdhClassicalToDualPRF pqxdhSchnorrCtx true clAdv hCl encUnit clCodec
      (encUnitQuery fun q => encProd (pqxdhSchnorrCtx.encG q) (encProd (pqxdhSchnorrCtx.encG q)
        (encProd (encSilentOption (pqxdhSchnorrCtx.encG q)) (encBitString q.secParam))))
      (fun q w => BitString.ofList q.secParam w) computable_decBitString (fun q => q.secParam) hSec,
    isOraclePPTOn_pqxdhPQToDualPRF pqxdhSchnorrCtx true pqAdv hPQ encUnit pqCodec
      (encUnitQuery fun q => encProd (pqxdhSchnorrCtx.encG q) (encProd (pqxdhSchnorrCtx.encG q)
        (encProd (pqxdhSchnorrCtx.encG q) (encSilentOption (pqxdhSchnorrCtx.encG q)))))
      (fun q w => BitString.ofList q.secParam w) computable_decBitString (fun q => q.secParam) hSec,
    isOraclePPTOn_pqxdhBundleAuthToEUFCMA pqxdhSchnorrCtx pqxdhBundleAdv isPPTOn_pqxdhBundleAdv
      encUnit sigCodec (encUnitQuery pqxdhSchnorrCtx.encMsgSig) (fun _ => decBoolWord)
      computable_decBoolWord (fun _ => 1) (.const 1),
    isPPTOn_pqxdhUnverifiedMITMPhase1 pqxdhSchnorrCtx,
    isPPTOn_pqxdhUnverifiedMITMPhase2 pqxdhSchnorrCtx,
    fun oracle => (clCodec p).run_functionOracle_toWord oracle
      (fun _ k _ => by change (List.ofFn k).length ≤ p.secParam; rw [List.length_ofFn])
      (fun _ k => by
        change BitString.ofList p.secParam (List.ofFn k) = k
        exact BitString.ofList_ofFn k)
      _⟩

/-- Growing-parameter security-bound and defensive-counterexample witness over `schnorrGroups`:
connects `familySampleExp` with explicit sampling-loss term `δ = 1 / 2 ^ p.secParam` (`10 * δ < 1`
for `p.secParam ≥ 4`) to the explicit `min` hybrid reduction bound `pqxdh_hybrid_keyInd_adv_le`
(both 3-DH and 4-DH via `useOPK : Bool`), `pqxdh_active_bundleAuth_adv_le`, and
`pqxdh_omitted_sigCheck_mitm_counterexample`. See also `schnorrGroups_pqxdh_omitted_ad_misbinding`
for `pqxdh_omitted_ad_misbinding_counterexample`. -/
theorem schnorrGroups_pqxdh_security_bounds (p : SchnorrParam) :
    letI : Fintype (schnorrGroups.Carrier p.groupParameters) :=
      Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters)
    let S := pqxdhSchnorrScheme p
    let samp := schnorrGroups.familySampleExp p.secParam p.groupParameters
    let δ : ℝ≥0 := 1 / 2 ^ p.secParam
    (∀ useOPK : Bool,
      Experiment.advantage (S.pqxdhHybridKeyIndExperiment useOPK (pqxdhInputReadAdv p) false)
        (S.pqxdhHybridKeyIndExperiment useOPK (pqxdhInputReadAdv p) true) ≤
        min
          (ddhAdvantage (schnorrGroups.order p.groupParameters) S.g
             (S.pqxdhClassicalToDDH samp useOPK
               (S.pqxdhLiftToClassical (pqxdhInputReadAdv p))) +
           PRF.advantage S.pqxdhClassicalDualPRFFn
             (S.pqxdhClassicalToDualPRF samp useOPK
               (S.pqxdhLiftToClassical (pqxdhInputReadAdv p))) +
           (if useOPK then 10 else 8) * δ)
          (Experiment.advantage
             (S.pqKem.cpaExperiment ($ᵗ BitString p.secParam)
               (S.pqxdhPQToKEMCPA samp useOPK (S.pqxdhLiftToPQ (pqxdhInputReadAdv p))) false)
             (S.pqKem.cpaExperiment ($ᵗ BitString p.secParam)
               (S.pqxdhPQToKEMCPA samp useOPK (S.pqxdhLiftToPQ (pqxdhInputReadAdv p))) true) +
           PRF.advantage S.pqxdhPQDualPRFFn
             (S.pqxdhPQToDualPRF samp useOPK (S.pqxdhLiftToPQ (pqxdhInputReadAdv p))) +
           (if useOPK then 10 else 8) * δ)) ∧
    (Experiment.succProbability (S.pqxdhBundleAuthExperiment (pqxdhBundleAdv p)) ≤
      Experiment.succProbability
        (S.sig.eufCmaExperiment (S.pqxdhBundleAuthToEUFCMA samp (pqxdhBundleAdv p))) + δ) ∧
    Experiment.advantage
      (S.pqxdhUnverifiedKeyIndExperiment (S.pqxdhUnverifiedMITMAdversary 1) false)
      (S.pqxdhUnverifiedKeyIndExperiment (S.pqxdhUnverifiedMITMAdversary 1) true) =
      1 - (Fintype.card (BitString p.secParam) : ℝ≥0)⁻¹ := by
  let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
    Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters)
  have hbi := schnorrGroups.smul_generator_bijective p.groupParameters
  have hExp := schnorrGroups.closeTo_uniform_familySampleExp p.secParam p.groupParameters
  have hDomSep : ∀ x y, (pqxdhSchnorrScheme p).encodeSPKMsg x ≠
      (pqxdhSchnorrScheme p).encodePQPKMsg y :=
    fun _ _ h => Bool.noConfusion (Prod.mk.inj h).1
  have hSPKInj : Function.Injective (pqxdhSchnorrScheme p).encodeSPKMsg :=
    fun _ _ h => schnorrGroups.encode_injective p.groupParameters (Prod.mk.inj h).2
  have hPQInj : Function.Injective (pqxdhSchnorrScheme p).encodePQPKMsg :=
    fun _ _ h => (encBitString p.secParam).injective (Prod.mk.inj h).2
  exact ⟨
    fun useOPK => (pqxdhSchnorrScheme p).pqxdh_hybrid_keyInd_adv_le hbi _ hExp useOPK _,
    (pqxdhSchnorrScheme p).pqxdh_active_bundleAuth_adv_le hDomSep hSPKInj hPQInj _ hExp _,
    (pqxdhSchnorrScheme p).pqxdh_omitted_sigCheck_mitm_counterexample
      (pqxdhSchnorr_kem_correct p) 1⟩

/-- Growing-parameter protocol-level identity-misbinding witness over `schnorrGroups` (zero
`ComputableInPolyTime.of_finite`): instantiates `pqxdh_omitted_ad_misbinding_counterexample` on
`pqxdhSchnorrScheme p` with `ikA₁ = 0`, `ikA₂ = 1`, `spkB = 0`, proving that every supported
initiator output is accepted under identity re-attribution when `encodeAD` is constant, and
deterministically rejected (`= none`) under the real AD-binding scheme. -/
theorem schnorrGroups_pqxdh_omitted_ad_misbinding (p : SchnorrParam) :
    let S := pqxdhSchnorrScheme p
    let g := S.g
    let ikA₁ : ZMod (schnorrGroups.order p.groupParameters) := 0
    let ikA₂ : ZMod (schnorrGroups.order p.groupParameters) := 1
    let spkB : ZMod (schnorrGroups.order p.groupParameters) := 0
    let ad₀ : schnorrGroups.Carrier p.groupParameters × schnorrGroups.Carrier p.groupParameters :=
      (0, 0)
    let bundle : PQXDHPrekeyBundle (schnorrGroups.Carrier p.groupParameters)
        (BitString p.secParam) Unit Bool :=
      ⟨(0 : ZMod (schnorrGroups.order p.groupParameters)) • g, (), spkB • g, false, none, 0, true⟩
    let SConst := { S with encodeAD := fun _ _ => ad₀ }
    (∀ out ∈ (ProbComp.eval (SConst.pqxdhInitiator ikA₁ 0 bundle 0)).support,
      ∃ msg sk, out = some (msg, sk, ad₀) ∧
        SConst.pqxdhResponder 0 spkB none 0 { msg with ikAPub := ikA₂ • g } =
          some ⟨sk, ad₀, 0⟩) ∧
    (∀ out ∈ (ProbComp.eval (S.pqxdhInitiator ikA₁ 0 bundle 0)).support,
      ∃ msg sk ad, out = some (msg, sk, ad) ∧
        S.pqxdhResponder 0 spkB none 0 { msg with ikAPub := ikA₂ • g } = none) :=
  (pqxdhSchnorrScheme p).pqxdh_omitted_ad_misbinding_counterexample
    (pqxdhSchnorr_kem_correct p) (pqxdhSchnorr_sig_correct p)
    (pqxdhSchnorr_aead_correct p) (pqxdhSchnorr_aead_adCheck p)
    (fun _ _ _ h => (Prod.mk.inj h).1)
    0 1 0 0 0 none 0 (0, 0)
    (by simp [pqxdhSchnorrScheme, (schnorrGroups.generator_ne_zero p.groupParameters).symm])
    (by simp)
    (pkPQ := 0) (skPQ := 0) (by simp [pqxdhSchnorrScheme])
    (pkSig := ()) (skSig := ()) (by simp [pqxdhSchnorrScheme])
    (by simp [pqxdhSchnorrScheme]) (by simp [pqxdhSchnorrScheme])

private def bruteForceZMod7DDH (X Y Z : ZMod 7) : Experiment :=
  pure (decide (X * Y = Z))

/-- Negative boundary witness for the fixed-parameter PPT collapse: on a fixed finite group
`G = ZMod 7`, a brute-force discrete-logarithm DDH solver (`decide (X * Y = Z)`) is accepted by
fixed-parameter `IsPPTOn (encDDHTriple encZMod7) encBool` via `ComputableInPolyTime.of_finite`
while achieving exact `ddhAdvantage = 1 - 7⁻¹ > 0`, whereas uniform `PrimeOrderGroupFamily.DDH`
rejects any fixed constant group (`not_schnorrGroups_ddh_const_d23`). -/
theorem fixedParam_zmod7_bruteForce_ddh_isPPTOn :
    let encZMod7 : ZMod 7 ↪ List Bool :=
      ⟨fun a => encNat a.val, encNat.injective.comp (ZMod.val_injective 7)⟩
    IsPPTOn (encDDHTriple encZMod7) encBool (fun (X, Y, Z) => bruteForceZMod7DDH X Y Z) ∧
    ddhAdvantage 7 (1 : ZMod 7) bruteForceZMod7DDH = 1 - (7 : ℝ≥0)⁻¹ ∧
    (0 : ℝ≥0) < ddhAdvantage 7 (1 : ZMod 7) bruteForceZMod7DDH := by
  intro encZMod7
  have hPPT : IsPPTOn (encDDHTriple encZMod7) encBool
      (fun (X, Y, Z) => bruteForceZMod7DDH X Y Z) :=
    (ComputableInPolyTime.of_finite (encIn := encDDHTriple encZMod7) (encOut := encBool)
      (fun p : ZMod 7 × ZMod 7 × ZMod 7 => decide (p.1 * p.2.1 = p.2.2))).isPPTOn
  have hReal : ProbComp.eval (ddhRealExperiment 7 (1 : ZMod 7) bruteForceZMod7DDH) =
      PMF.pure true := by
    simp only [eval_ddhRealExperiment, bruteForceZMod7DDH, smul_eq_mul, mul_one, decide_true,
      ProbComp.eval_pure, PMF.bind_const]
  have hRand : Game.succProbability
      (ProbComp.eval (ddhRandomExperiment 7 (1 : ZMod 7) bruteForceZMod7DDH)) =
      (7 : ℝ≥0)⁻¹ := by
    simp only [eval_ddhRandomExperiment, bruteForceZMod7DDH, smul_eq_mul, mul_one,
      ProbComp.eval_pure, Game.succProbability]
    have hinner : ∀ a b : ZMod 7,
        ((PMF.uniformOfFintype (ZMod 7)).bind fun c => PMF.pure (decide (a * b = c))) true =
          (7 : ℝ≥0∞)⁻¹ := fun a b => by
      simpa only [eq_comm, ZMod.card, Nat.cast_ofNat] using
        PMF.uniformOfFintype_bind_decide_eq_apply_true (a * b)
    simp only [PMF.bind_apply, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  have hAdv : ddhAdvantage 7 (1 : ZMod 7) bruteForceZMod7DDH = 1 - (7 : ℝ≥0)⁻¹ := by
    rw [ddhAdvantage, Experiment.advantage, hReal, Game.advantage_pure_true_left,
      Game.failProbability_eq, hRand]
  exact ⟨hPPT, hAdv, by rw [hAdv]; exact tsub_pos_of_lt (by norm_num)⟩

/-- Negative non-triviality witness for `pqxdhHybridKeyIndExperiment`: replacing `hkdfCombine` with
a constant zero key lets the passive input-reading distinguisher `pqxdhInputReadAdv` achieve exact
distinguishing advantage `1 / 2 > 0` in both 3-DH (`useOPK = false`) and 4-DH (`useOPK = true`)
modes. -/
theorem pqxdh_constKDF_hybridKeyInd_adv_half (useOPK : Bool) :
    let p : SchnorrParam := ⟨1, schnorrD23⟩
    letI : Fintype (schnorrGroups.Carrier p.groupParameters) :=
      Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters)
    let SZero : PQXDHScheme (schnorrGroups.Carrier p.groupParameters)
        (schnorrGroups.order p.groupParameters) (BitString 1) (BitString 1) (BitString 1)
        (BitString 1) Unit Unit (Bool × List Bool) Bool (BitString 1) (BitString 1)
        (schnorrGroups.Carrier p.groupParameters × schnorrGroups.Carrier p.groupParameters)
        (BitString 1 ×
          (schnorrGroups.Carrier p.groupParameters × schnorrGroups.Carrier p.groupParameters)) :=
      { pqxdhSchnorrScheme p with hkdfCombine := fun _ _ _ _ _ => 0 }
    Experiment.advantage (SZero.pqxdhHybridKeyIndExperiment useOPK (pqxdhInputReadAdv p) false)
      (SZero.pqxdhHybridKeyIndExperiment useOPK (pqxdhInputReadAdv p) true) = (1 / 2 : ℝ≥0) := by
  intro p
  let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
    Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters)
  intro SZero
  have hReal : ProbComp.eval
      (SZero.pqxdhHybridKeyIndExperiment useOPK (pqxdhInputReadAdv p) false) =
      PMF.pure true := by
    cases useOPK <;>
      simp only [PQXDHScheme.pqxdhHybridKeyIndExperiment, PQXDHScheme.sampleOptScalar, SZero,
        pqxdhSchnorrScheme, pqxdhInputReadAdv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, decide_true, PMF.bind_const]
  have hIdeal : Game.succProbability
      (ProbComp.eval (SZero.pqxdhHybridKeyIndExperiment useOPK (pqxdhInputReadAdv p) true)) =
      (1 / 2 : ℝ≥0) := by
    have hpmf : ProbComp.eval
        (SZero.pqxdhHybridKeyIndExperiment useOPK (pqxdhInputReadAdv p) true) =
        (PMF.uniformOfFintype (BitString 1)).bind fun k => PMF.pure (decide (k = 0)) := by
      have hdrop : ∀ {α β : Type} (p : PMF α) {f : α → PMF β} {q : PMF β},
          (∀ a, f a = q) → p.bind f = q :=
        fun p _ _ h => (congrArg p.bind (funext h)).trans (PMF.bind_const p _)
      cases useOPK <;>
        simp only [PQXDHScheme.pqxdhHybridKeyIndExperiment, PQXDHScheme.sampleOptScalar, SZero,
          pqxdhSchnorrScheme, pqxdhInputReadAdv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      · iterate 5 refine hdrop _ fun _ => ?_
        rfl
      · iterate 6 refine hdrop _ fun _ => ?_
        rfl
    rw [Game.succProbability, hpmf]
    have hcard : Fintype.card (BitString 1) = 2 := by decide
    simpa only [eq_comm, hcard, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat,
      one_div] using congrArg ENNReal.toNNReal
        (PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : BitString 1))
  rw [Experiment.advantage, hReal, Game.advantage_pure_true_left, Game.failProbability_eq, hIdeal]
  exact tsub_eq_of_eq_add (by norm_num)

end SchnorrPQXDHWitness

end CslibFrontierTests.Crypto.NoiseCompilerPQXDH
