/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# WPA3 SAE-PK and SAE-PK+ Evil-Twin Unforgeability and Offline Modifier-Dictionary Separation

Formalizes the SAE-PK and `SAE-PK+` security analysis motivated by Chen-Pan-Sanina (EUROCRYPT 2026
/ IACR ePrint 2026/348, abstract verified) over the IEEE 802.11 SAE-PK framing (`hostap`
`src/common/sae_pk.c`, formalized in `CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Protocol`) and
the lazy-ROM / DDH framework of `CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Security`:

1. **Asymptotic evil-twin unforgeability for SAE-PK and `SAE-PK+` (`saepk_evilTwin_unforgeable`,
   `saepkPlus_evilTwin_unforgeable`, victim-STA specializations `saepk_evilTwin_unforgeable_sta`,
   `saepkPlus_evilTwin_unforgeable_sta`, concrete lemmas `succProbability_saePkEvilTwinGame_le`,
   `succProbability_saePkPlusEvilTwinGame_le`, and polynomial-time verification certificates
   `computableInPolyTime_saePkExpectedFp`, `computableInPolyTime_saePkStaVerify`,
   `computableInPolyTime_saePkPlusStaVerify`):** Over a setup-parameterized fingerprint-hash
   family `SAEPKHashFamily` with polynomial-time `(fpHash, sec, fpBits)` (byte-aligned `keyGen` and
   post-keyGen honest modifier provisioning `provision n d kAp` satisfying proof-of-work validity
   `SAEPKProvisionValid`), `expectedFp`-dependent victim STA commit `staMsgOf expectedFp`, and
   polytime session-key derivation `deriveKeysOf expectedFp apMsg` (canonically derived from
   `pweOfFp expectedFp` via `commit` and `saePkDeriveSessionKeys`), an adaptive evil-twin adversary
   receiving `SAEPKEvilTwinInput` (`n, d, pkAp, modifier, expectedFp, staMsg`) and adaptively
   selecting `(apMsg, scAP, payload)` after signing-oracle queries succeeds with negligible
   probability under `WordSignatureScheme.EUFCMA` and `CollisionResistantForOn` on the full
   `8 * sec d + fpBits d` prefix `saePkFullFpBitHash` restricted to byte-aligned inputs
   `saePkValidFpInput`.
2. **Standalone lazy-ROM proof-of-work target bound (`saepk_rom_fp_target_le`):** In the lazy ROM
   with an empty initial cache, finding any first preimage whose digest satisfies
   `saePkCheckFingerprint` (`8 * sec` leading zero bits followed by a target `fpBits`-bit
   fingerprint) in `qMax` RO queries has probability at most `(qMax + 1) / 2 ^ (8 * sec + fpBits)`.
3. **Standard SAE-PK offline modifier-dictionary vulnerability (`isPPTOn_saePkApConfirm`,
   `saePkOfflineModifierRecoverySingleGame`, `saepk_offline_modifier_test_true`,
   `saepk_offline_modifier_recovery_single_ge`, `saepk_offline_modifier_recovery_ge`,
   `saepk_offline_modifier_recovery_negligible_fail`,
   `saepk_offline_modifier_recovery_expectedFp_ge`):** Because standard SAE-PK sends `K_AP` and
   `KeyAuth` in plaintext in `SAEPKConfirmPayload`, a passive observer with zero online queries
   holding a finite dictionary of candidate *modifiers* `modOf : Dict → List Byte` (injective on
   `Dict`) tests candidates offline via `saePkOfflineModifierTest` against `(d, kAp)`-dependent
   commits `(staMsgOf d kAp, apMsgOf d kAp)` and recovers the exact secret modifier `d` (and hence
   the SAE-PK fingerprint `saePkExpectedFp`) with probability at least
   `1 - |Dict|⁻¹ * ∑ d, Pr[eufCmaGame (forger d) n]` (so failure probability is negligible under
   `EUFCMA` whenever `kAp ↦ (staMsgOf d kAp, apMsgOf d kAp)` is polynomial-time). Note that this
   attack requires candidate modifiers rather than raw SAE-PK passwords alone.
4. **Hardened `SAE-PK+` offline dictionary resistance in the RO-pad model
   (`saepkPlus_passive_transcript_adv_le`, `saepkPlus_passive_offline_dict_pwInd_le`,
   `saepkPlus_offline_dict_recovery_le`):** In the fixed-length deterministic RO-pad model
   `ct := mkBundle msgA msgB + H_wrap(KEK, inB)`, encrypting the bundle jointly under `KEK` via a
   domain-separated `H_wrap` pad restores offline dictionary-attack resistance with bound
   `1 / |Dict| + |Dict|⁻¹ * ∑ d, ddhAdv(d) + 4 * (q / 2 ^ sampleWidth) + qMax / q +
   qMax / 2 ^ bKck + qMax / 2 ^ bKek` (with fixed-parameter strict-PPT certificate
   `isPPTOn_saePkPlusDdhDistinguisher` using fair-coin `ProbComp.sampleModNat`).

## Model scope

* In the evil-twin games (`saePkEvilTwinGame`, `saePkPlusEvilTwinGame`), the victim STA's commit
  `staMsgOf expectedFp` and session-key derivation map `deriveKeysOf expectedFp : CommitMsg q G →
  Option (BitString bKck × BitString bKek)` depend on the provisioned public fingerprint
  `expectedFp` (canonically `commit (pweOfFp expectedFp) secSTA` and `saePkDeriveSessionKeys`
  combining `processCommitGroup` and `saeDeriveKeys`), so `(kck, kek)` are derived dynamically
  from both `expectedFp` and the rogue AP's adaptive `forged.apMsg`, while `modifier` is
  provisioned after `keyGen` via `provision n d kAp` (satisfying `SAEPKProvisionValid`) and the
  adversary receives `(n, d, pkAp, modifier, expectedFp, staMsg)`. Group and key-width parameters
  `(q, G, bKck, bKek, bConfirm)` remain fixed outside `n`, and `saepk_rom_fp_target_le` is a
  standalone empty-cache first-preimage lazy-ROM bound not composed into the standard-model
  evil-twin theorems.
* Standard SAE-PK offline recovery (`saepk_offline_modifier_recovery_ge`) models an offline
  dictionary of candidate modifiers `modOf : Dict → List Byte`, not a password-only dictionary
  without modifiers.
* The passive `SAE-PK+` ROM theorems (`saepkPlus_passive_transcript_adv_le`,
  `saepkPlus_passive_offline_dict_pwInd_le`, `saepkPlus_offline_dict_recovery_le`) analyze a
  fixed-length deterministic RO-pad model (`mkBundle msgA msgB + H_wrap(KEK, inB)`) rather than
  `Protocol.lean`'s `saePkPlusApConfirm` / `SAEPKWrap` (`AES-SIV`) over probabilistic signatures.
* They also inherit the same scope as `Security.lean`: injective group encoding
  `encG : G ↪ List Bool` in `H_kdf`, unconstrained `ZMod q` commits (`commitFull`), fixed-parameter
  `IsPPTOn` reductions using `ProbComp.sampleModNat sampleWidth q`, and modeled `H_wrap` encryption
  motivated by the ePrint 2026/348 abstract (family-uniform lifting to `PrimeOrderGroupFamily.DDH`
  remains tracked in `#18402`).

## References

* `[ChenPanSanina2026]` S. Chen, K. Pan, and O. Sanina, *Provable Security and Privacy Analysis of
  WPA3's SAE and SAE-PK Protocols*, EUROCRYPT 2026 / IACR ePrint 2026/348 (abstract verified;
  internal PDF locators not verified).
* `[Harkins2015]` D. Harkins, *Dragonfly Key Exchange*, IRTF RFC 7664 (November 2015).
* J. Malinen, `hostap` reference implementation `src/common/sae_pk.c`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.WPA3SAE

open Cslib Cslib.Crypto Cslib.Crypto.ROBitString Cslib.Crypto.Protocols.PAKE.CPace
  Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: SAE-PK and SAE-PK+ Evil-Twin Unforgeability and Proof-of-Work ROM Bound -/

/-- Input supplied to an adaptive SAE-PK or `SAE-PK+` evil-twin adversary: unary security
parameter `secParam`, public family parameter `param`, honest AP public key `pkAp`, provisioned
modifier `modifier`, derived public SAE-PK password fingerprint `expectedFp`, and the victim STA's
`expectedFp`-dependent Dragonfly commit `staMsg`. -/
structure SAEPKEvilTwinInput (Param : Type) (q : ℕ) (G : Type) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Public parameter `d ← fam.setup n`. -/
  param : Param
  /-- Honest AP verification key `pk_AP` (bit string). -/
  pkAp : List Bool
  /-- Provisioned modifier `M ← provision n d kAp`. -/
  modifier : List Byte
  /-- Public SAE-PK password fingerprint `saePkExpectedFp`. -/
  expectedFp : List Bool
  /-- Victim STA Dragonfly Commit message derived from `expectedFp`. -/
  staMsg : CommitMsg q G
  deriving DecidableEq

/-- Runtime inputs to victim-STA verification `saePkStaVerify` / `saePkPlusStaVerify`
parameterized by public family parameter `Param` and confirm payload type `Payload`. -/
structure SAEPKStaVerifyInput (Param : Type) (q bKck bKek : ℕ) (G Payload : Type) where
  /-- Public family parameter `d`. -/
  param : Param
  /-- Session Key Confirmation Key `KCK`. -/
  kck : BitString bKck
  /-- Session Key Encryption Key `KEK`. -/
  kek : BitString bKek
  /-- AP `sendConfirm` counter. -/
  scAP : ℕ
  /-- Victim STA Dragonfly Commit message. -/
  staMsg : CommitMsg q G
  /-- Peer AP Dragonfly Commit message. -/
  apMsg : CommitMsg q G
  /-- Expected `fpBits`-bit SAE-PK password fingerprint. -/
  expectedFp : List Bool
  /-- Received AP Confirm payload. -/
  payload : Payload
  deriving DecidableEq

/-- Adaptive output of a standard SAE-PK evil-twin adversary: chosen rogue AP commit `apMsg`,
send-confirm counter `scAP`, and forged confirm payload. -/
structure SAEPKEvilTwinOutput (q bConfirm : ℕ) (G : Type) where
  /-- Rogue AP commit message chosen adaptively after seeing `SAEPKEvilTwinInput`. -/
  apMsg : CommitMsg q G
  /-- Rogue AP send-confirm counter chosen adaptively. -/
  scAP : ℕ
  /-- Forged standard `SAEPKConfirmPayload`. -/
  payload : SAEPKConfirmPayload bConfirm
  deriving DecidableEq

/-- Adaptive output of a hardened `SAE-PK+` evil-twin adversary: chosen rogue AP commit `apMsg`,
send-confirm counter `scAP`, and forged confirm payload. -/
structure SAEPKPlusEvilTwinOutput (q bConfirm : ℕ) (G : Type) where
  /-- Rogue AP commit message chosen adaptively after seeing `SAEPKEvilTwinInput`. -/
  apMsg : CommitMsg q G
  /-- Rogue AP send-confirm counter chosen adaptively. -/
  scAP : ℕ
  /-- Forged hardened `SAEPKPlusConfirmPayload`. -/
  payload : SAEPKPlusConfirmPayload bConfirm
  deriving DecidableEq

/-- Setup-parameterized SAE-PK / `SAE-PK+` family: a public parameter `d ← setup n` indexes
`(sec d, fpBits d, fpHash d)`, allowing the proof-of-work level, fingerprint width, and keyed
hash function to vary with `n`, together with a byte-aligned `WordSignatureScheme` and key-wrap
layer. -/
structure SAEPKHashFamily (Param : Type) (bKek : ℕ) where
  /-- Public parameter setup sampler `d ← setup n`. -/
  setup : ℕ → ProbComp Param
  /-- Proof-of-work security parameter `Sec` (`8 * sec d` leading zero bits) at parameter `d`. -/
  sec : Param → ℕ
  /-- Fingerprint bit length `fpBits d` at parameter `d`. -/
  fpBits : Param → ℕ
  /-- Keyed fingerprint hash `Hash_d(SSID || M || K_AP) → bits`. -/
  fpHash : Param → List Byte → List Bool
  /-- Canonical digital signature scheme (`WordSignatureScheme`). -/
  sigScheme : WordSignatureScheme
  /-- Modifier wrapper (`AES-SIV` under `KEK`) for standard SAE-PK. -/
  modWrap : SAEPKWrap bKek (List Byte)
  /-- Full-bundle wrapper (`AES-SIV` under `KEK`) for hardened `SAE-PK+`. -/
  bundleWrap : SAEPKWrap bKek SAEPKBundle
  /-- Every public verification key in `sigScheme.keyGen n` support is byte-aligned. -/
  keyGen_byteAligned : ∀ n, ∀ keys ∈ (ProbComp.eval (sigScheme.keyGen n)).support,
    (bitsToBytesBE? keys.1).isSome = true

/-- Concrete `SAEPKConfig` instantiated from `fam` at public parameter `d`. -/
def SAEPKHashFamily.configAt {Param : Type} {bKek : ℕ} (fam : SAEPKHashFamily Param bKek)
    (d : Param) : SAEPKConfig bKek where
  sec := fam.sec d
  fpBits := fam.fpBits d
  fpHash := fam.fpHash d
  sigScheme := fam.sigScheme
  modWrap := fam.modWrap
  bundleWrap := fam.bundleWrap

/-- Dynamic runtime inputs to `saePkApConfirm`: session keys `(kck, kek)`, `sendConfirm` counter
`scAP`, Dragonfly commits `(apMsg, staMsg)`, provisioned `modifier`, and AP key pair
`(kAp, skAp)`. -/
structure SAEPKApConfirmInput (q bKck bKek : ℕ) (G : Type) where
  /-- Session Key Confirmation Key `KCK`. -/
  kck : BitString bKck
  /-- Session Key Encryption Key `KEK`. -/
  kek : BitString bKek
  /-- AP `sendConfirm` counter. -/
  scAP : ℕ
  /-- AP Dragonfly Commit message. -/
  apMsg : CommitMsg q G
  /-- STA Dragonfly Commit message. -/
  staMsg : CommitMsg q G
  /-- Provisioned secret modifier `M`. -/
  modifier : List Byte
  /-- Big-endian AP public verification key bytes `K_AP`. -/
  kAp : List Byte
  /-- AP secret signing key `sk_AP`. -/
  skAp : List Bool
  deriving DecidableEq

section SAEPKEvilTwinEncodings

variable {Param Payload : Type} {q bConfirm : ℕ} {G : Type}

/-- Framed tuple encoding of `SAEPKBundle`: `modifier`, `kAp`, and `keyAuth`. -/
enc_structure encSAEPKBundle : SAEPKBundle where
  modifier : encByteList, kAp : encByteList, keyAuth : encBits

/-- Framed tuple encoding of `SAEPKConfirmPayload bConfirm`: `confirmAP`, `kAp`, `keyAuth`, and
`encModifier` (with raw big-endian byte lists `encByteList`). -/
enc_structure encSAEPKConfirmPayload : SAEPKConfirmPayload bConfirm where
  confirmAP : (encBitString bConfirm), kAp : encByteList, keyAuth : encBits,
  encModifier : encByteList

/-- Framed tuple encoding of `SAEPKPlusConfirmPayload bConfirm`: `confirmAP` and `encBundle`. -/
enc_structure encSAEPKPlusConfirmPayload : SAEPKPlusConfirmPayload bConfirm where
  confirmAP : (encBitString bConfirm), encBundle : encByteList

/-- Framed tuple encoding of `SAEPKEvilTwinOutput q bConfirm G`: `apMsg`, binary `scAP`, and
`payload`. -/
enc_structure encSAEPKEvilTwinOutput (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPKEvilTwinOutput q bConfirm G where
  apMsg : (encCommitMsg encZ encG), scAP : encNat,
  payload : (encSAEPKConfirmPayload (bConfirm := bConfirm))

/-- Framed tuple encoding of `SAEPKPlusEvilTwinOutput q bConfirm G`: `apMsg`, binary `scAP`, and
`payload`. -/
enc_structure encSAEPKPlusEvilTwinOutput (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPKPlusEvilTwinOutput q bConfirm G where
  apMsg : (encCommitMsg encZ encG), scAP : encNat,
  payload : (encSAEPKPlusConfirmPayload (bConfirm := bConfirm))

/-- Framed input encoding `(n, d, kAp)` for post-keyGen modifier provisioning: unary `n`, framed
public parameter `d`, and big-endian AP key bytes `kAp` (`encByteList`). -/
abbrev encSAEPKProvisionInput {Param : Type} (encParam : Param ↪ List Bool) :
    (ℕ × Param × List Byte) ↪ List Bool :=
  encProd encUnary (encProd encParam encByteList)

/-- Framed tuple encoding of `SAEPKEvilTwinInput Param q G`: unary `secParam`, framed public
parameter `param`, AP public key `pkAp`, big-endian `modifier`, public fingerprint `expectedFp`,
and victim STA commit `staMsg`. -/
enc_structure encSAEPKEvilTwinInput (encParam : Param ↪ List Bool)
    (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPKEvilTwinInput Param q G where
  secParam : encUnary, param : encParam, pkAp : encBits, modifier : encByteList,
  expectedFp : encBits, staMsg : (encCommitMsg encZ encG)

variable {bKck bPmk bKek : ℕ}

/-- Framed tuple encoding of `SAEPKStaVerifyInput Param q bKck bKek G Payload`. -/
enc_structure encSAEPKStaVerifyInput (encParam : Param ↪ List Bool)
    (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) (encPayload : Payload ↪ List Bool) :
    SAEPKStaVerifyInput Param q bKck bKek G Payload where
  param : encParam, kck : (encBitString bKck), kek : (encBitString bKek), scAP : encNat,
  staMsg : (encCommitMsg encZ encG), apMsg : (encCommitMsg encZ encG),
  expectedFp : encBits, payload : encPayload

/-- Silent-option framed encoding of derived SAE-PK session keys `Option (KCK, KEK)`
(`encSilentOption (encProd (encBitString bKck) (encBitString bKek))`). -/
abbrev encSAEPKDerivedKeys (bKck bKek : ℕ) :
    Option (BitString bKck × BitString bKek) ↪ List Bool :=
  encSilentOption (encProd (encBitString bKck) (encBitString bKek))

/-- Framed tuple encoding of SAE-PK KDF output `(KCK, PMK, KEK)`
(`encProd (encBitString bKck) (encProd (encBitString bPmk) (encBitString bKek))`). -/
abbrev encSAEPKKdfOutput (bKck bPmk bKek : ℕ) :
    (BitString bKck × BitString bPmk × BitString bKek) ↪ List Bool :=
  encProd (encBitString bKck) (encProd (encBitString bPmk) (encBitString bKek))

/-- Framed tuple encoding of `SAEPKApConfirmInput q bKck bKek G`. -/
enc_structure encSAEPKApConfirmInput (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPKApConfirmInput q bKck bKek G where
  kck : (encBitString bKck), kek : (encBitString bKek), scAP : encNat,
  apMsg : (encCommitMsg encZ encG), staMsg : (encCommitMsg encZ encG),
  modifier : encByteList, kAp : encByteList, skAp : encBits

end SAEPKEvilTwinEncodings

section SAEPKEvilTwin

variable {q bKck bPmk bKek bConfirm : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

private theorem bitsToBytesBE?_eq_decByteList (w : List Bool) :
    bitsToBytesBE? w = decByteList w := by
  by_cases h : w.length % 8 = 0
  · have hdec : decByteList w = some (Decoder.byteList.decode w) := by simp [decByteList, h]
    have hw : w = bytesToBitsBE (Decoder.byteList.decode w) :=
      (decByteList_eq_some_iff w (Decoder.byteList.decode w)).mp hdec
    rw [hdec]
    conv_lhs => rw [hw]
    exact bitsToBytesBE?_bytesToBitsBE _
  · rw [bitsToBytesBE?_eq_none_of_not_dvd h, (decByteList_eq_none_iff w).mpr h]

private theorem computableInPolyTime_bitsToBytesBE? :
    ComputableInPolyTime bitsToBytesBE? encBits (encSilentOption encByteList) := by
  rw [show bitsToBytesBE? = decByteList from funext bitsToBytesBE?_eq_decByteList]
  exact ComputableInPolyTime.decByteList

attribute [local fun_prop] computableInPolyTime_bitsToBytesBE?

private def leb128Step (st : Bool × ℕ × List Byte) : Bool × ℕ × List Byte :=
  if st.1 then st
  else if st.2.1 < 128 then
    (true, 0, st.2.2 ++ [byteEquivUInt8.symm (UInt8.ofNat st.2.1)])
  else
    (false, st.2.1 / 128, st.2.2 ++ [byteEquivUInt8.symm (UInt8.ofNat (st.2.1 % 128 + 128))])

private theorem leb128Step_iterate_true (k m : ℕ) (acc : List Byte) :
    leb128Step^[k] (true, m, acc) = (true, m, acc) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simpa [leb128Step] using ih

private theorem byteEquivUInt8_symm_ofNat {k : ℕ} (hk : k < 256) :
    byteEquivUInt8.symm (UInt8.ofNat k) = ⟨k, hk⟩ := by
  ext
  simpa [byteEquivUInt8, UInt8.toNat_ofNat] using Nat.mod_eq_of_lt hk

private theorem leb128Step_iterate_false :
    ∀ k m acc, m < 128 ^ (k + 1) →
      leb128Step^[k + 1] (false, m, acc) = (true, 0, acc ++ leb128Encode m)
  | 0, m, acc, hm => by
    have hlt : m < 128 := by simpa using hm
    simp [leb128Step, hlt, byteEquivUInt8_symm_ofNat (by omega : m < 256)]
  | k + 1, m, acc, hm => by
    rw [Function.iterate_succ_apply]
    by_cases hlt : m < 128
    · simp only [leb128Step, Bool.false_eq_true, ↓reduceIte, hlt, leb128Step_iterate_true,
        leb128Encode_of_lt hlt, byteEquivUInt8_symm_ofNat (by omega : m < 256)]
    · have hge : 128 ≤ m := Nat.le_of_not_lt hlt
      have hdiv : m / 128 < 128 ^ (k + 1) := by
        have hpow : 128 ^ (k + 2) = 128 ^ (k + 1) * 128 := Nat.pow_succ _ _
        omega
      simp only [leb128Step, Bool.false_eq_true, ↓reduceIte, hlt]
      rw [leb128Step_iterate_false k (m / 128) _ hdiv, leb128Encode_of_ge hge,
        byteEquivUInt8_symm_ofNat (by omega : m % 128 + 128 < 256), List.append_assoc,
        List.singleton_append]

/-- Unsigned LEB128 encoding `CPace.leb128Encode` is polynomial-time on binary naturals (`encNat`).
-/
theorem computableInPolyTime_leb128Encode :
    ComputableInPolyTime leb128Encode encNat encByteList := by
  let encSt := encProd encBool (encProd encNat encByteList)
  have hbyte : ComputableInPolyTime
      (fun m : ℕ => byteEquivUInt8.symm (UInt8.ofNat m)) encNat encByte :=
    ComputableInPolyTime.uint8ToByte.comp (ComputableInPolyTime.uint8_ofNat' (by realize_ppt))
  have hstep : ComputableInPolyTime leb128Step encSt encSt := by
    have _ : ComputableInPolyTime (fun st : Bool × ℕ × List Byte =>
        byteEquivUInt8.symm (UInt8.ofNat st.2.1)) encSt encByte :=
      hbyte.comp (by realize_ppt)
    have _ : ComputableInPolyTime (fun st : Bool × ℕ × List Byte =>
        byteEquivUInt8.symm (UInt8.ofNat (st.2.1 % 128 + 128))) encSt encByte :=
      hbyte.comp (by realize_ppt)
    realize_ppt [leb128Step]
  have hiter := ComputableInPolyTime.iterate_of_bounded_growth
    (count := fun n : ℕ => n.size + 1) (init := fun n : ℕ => (false, n, ([] : List Byte)))
    (encIn := encNat) (encState := encSt) (by realize_ppt) (by realize_ppt) hstep (growth := 8)
    fun st => by
      dsimp only [encSt, leb128Step]
      split_ifs with h1 h2
      · omega
      · simp only [length_encProd, encBool_apply, List.length_singleton, encNat_apply,
          length_encByteList, List.length_append, List.length_singleton]
        have h0 : (0 : ℕ).bits.length ≤ st.2.1.bits.length := by simp
        omega
      · simp only [length_encProd, encBool_apply, List.length_singleton, encNat_apply,
          length_encByteList, List.length_append, List.length_singleton]
        have hdiv : (st.2.1 / 128).bits.length ≤ st.2.1.bits.length := by
          rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          exact Nat.size_le_size (Nat.div_le_self _ _)
        omega
  have hout : ComputableInPolyTime
      (fun n : ℕ => (leb128Step^[n.size + 1] (false, n, [])).2.2) encNat encByteList := by
    realize_ppt
  convert hout using 1
  funext n
  have hlt : n < 128 ^ (n.size + 1) := by
    calc n < 2 ^ n.size := Nat.lt_size_self n
      _ ≤ 128 ^ n.size := Nat.pow_le_pow_left (by decide) _
      _ ≤ 128 ^ (n.size + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  simp only [leb128Step_iterate_false n.size n [] hlt, List.nil_append]

/-- Unsigned LEB128 encoding `CPace.leb128Encode` is polynomial-time on unary naturals
(`encUnary`). -/
theorem computableInPolyTime_leb128Encode_unary :
    ComputableInPolyTime leb128Encode encUnary encByteList :=
  computableInPolyTime_leb128Encode.comp ComputableInPolyTime.unary_to_binary

attribute [local fun_prop] computableInPolyTime_leb128Encode computableInPolyTime_leb128Encode_unary

/-- Length-prefixed byte framing `CPace.prependLen` is polynomial-time on `encByteList`. -/
theorem computableInPolyTime_prependLen :
    ComputableInPolyTime prependLen encByteList encByteList := by
  have _ : ComputableInPolyTime (fun x : List Byte => x.length) encByteList encUnary :=
    ComputableInPolyTime.byteList_length' (by realize_ppt)
  realize_ppt [prependLen]

attribute [local fun_prop] computableInPolyTime_prependLen

/-- Length-value concatenation `CPace.lvCat` is polynomial-time from `encList encByteList` to
`encByteList`. -/
theorem computableInPolyTime_lvCat :
    ComputableInPolyTime lvCat (encList encByteList) encByteList := by
  have hfold_eq : ∀ (acc : List Byte) (xs : List (List Byte)),
      xs.foldl (fun a x => a ++ prependLen x) acc = acc ++ lvCat xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => simp [ih, List.append_assoc]
  have hfold := ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := encList encByteList) (encA := encByteList) (encL := encList encByteList)
    (encB := encByteList) (list := id) (init := fun _ => ([] : List Byte))
    (step := fun _ a x => a ++ prependLen x) (by realize_ppt)
    ⟨by realize_ppt, by realize_ppt, inferInstance, inferInstance⟩
    (growth := fun xs => 2 * (encList encByteList xs).length + 8)
    ⟨by growth_poly, fun xs acc x hx => by
      have hmem : (encByteList x).length ≤ (encList encByteList xs).length :=
        SizedListEncoding.length_elem_le xs x hx
      have hleb : (leb128Encode x.length).length ≤ x.length + 1 := by
        rw [leb128Encode_length]
        exact Nat.add_le_add_right (Nat.log_le_self 128 x.length) 1
      simp only [length_encByteList, List.length_append, prependLen_length] at hmem ⊢
      omega⟩
  convert hfold using 1
  funext xs
  simpa using (hfold_eq [] xs).symm

attribute [local fun_prop] computableInPolyTime_lvCat

private theorem computableInPolyTime_saePkSigData_comp {α : Type} [NeZero q]
    {encIn : α ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G)
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    {apMsg staMsg : α → CommitMsg q G} {modifier kAp apBssid staMac : α → List Byte}
    (hap : ComputableInPolyTime apMsg encIn (encCommitMsg encZ encG))
    (hsta : ComputableInPolyTime staMsg encIn (encCommitMsg encZ encG))
    (hmod : ComputableInPolyTime modifier encIn encByteList)
    (hkAp : ComputableInPolyTime kAp encIn encByteList)
    (hbssid : ComputableInPolyTime apBssid encIn encByteList)
    (hmac : ComputableInPolyTime staMac encIn encByteList) :
    ComputableInPolyTime
      (fun a => saePkSigData p (apMsg a) (staMsg a) (modifier a) (kAp a) (apBssid a) (staMac a))
      encIn encBits := by
  have _ : ComputableInPolyTime (encodeScalar (q := q)) encZ encByteList :=
    ComputableInPolyTime.of_finite _
  realize_ppt [saePkSigData]

private theorem computableInPolyTime_saeConfirmInput_comp {α : Type} [NeZero q]
    {encIn : α ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (variant : SAEVariant) (ctx : SAESessionCtx)
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    {sc : α → ℕ} {ownMsg peerMsg : α → CommitMsg q G}
    (hsc : ComputableInPolyTime sc encIn encNat)
    (hown : ComputableInPolyTime ownMsg encIn (encCommitMsg encZ encG))
    (hpeer : ComputableInPolyTime peerMsg encIn (encCommitMsg encZ encG)) :
    ComputableInPolyTime
      (fun a => saeConfirmInput p variant ctx (sc a) (ownMsg a) (peerMsg a))
      encIn encByteList := by
  have _ : ComputableInPolyTime (encodeScalar (q := q)) encZ encByteList :=
    ComputableInPolyTime.of_finite _
  cases variant <;> realize_ppt [saeConfirmInput]

private theorem computableInPolyTime_saeKdfContext_comp {α : Type} [NeZero q]
    {encIn : α ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (variant : SAEVariant) (ctx : SAESessionCtx)
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    {ownMsg peerMsg : α → CommitMsg q G}
    (hown : ComputableInPolyTime ownMsg encIn (encCommitMsg encZ encG))
    (hpeer : ComputableInPolyTime peerMsg encIn (encCommitMsg encZ encG)) :
    ComputableInPolyTime
      (fun a => saeKdfContext p variant ctx (ownMsg a) (peerMsg a))
      encIn encByteList := by
  have _ : ComputableInPolyTime (encodeScalar (q := q)) encZ encByteList :=
    ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (fun x : ZMod q × ZMod q => x.1 + x.2)
      (encProd encZ encZ) encZ := ComputableInPolyTime.of_finite _
  rcases ctx with ⟨ssid, pw, pwId, ownMac, peerMac, role⟩
  cases variant
  · realize_ppt [saeKdfContext]
  · realize_ppt [saeKdfContext]
  · cases role <;> realize_ppt [saeKdfContext]

/-- Canonical victim-STA SAE-PK session-key derivation from a peer AP commit `apMsg`, combining
`Dragonfly.processCommitGroup` and `Protocol.saeDeriveKeys` (`isPk := true`): returns `none` on
reflection, invalid commit scalar/element, or neutral shared secret `K = 0`, and `some (kck, kek)`
otherwise. -/
def saePkDeriveSessionKeys [DecidableEq G] (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (pwe : G) (secSTA : CommitSecrets q)
    (apMsg : CommitMsg q G) : Option (BitString bKck × BitString bKek) :=
  (processCommitGroup pwe secSTA apMsg).bind fun kElem =>
    let keys := saeDeriveKeys p ks variant true ctxSTA (commit pwe secSTA) apMsg kElem
    keys.kek.map fun kek => (keys.kck, kek)

/-- Unfolded form of `saePkDeriveSessionKeys` exposing `ks.kdfSAEPK` directly. -/
@[simp, scoped grind =] theorem saePkDeriveSessionKeys_eq [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (pwe : G) (secSTA : CommitSecrets q)
    (apMsg : CommitMsg q G) :
    saePkDeriveSessionKeys p ks variant ctxSTA pwe secSTA apMsg =
      (processCommitGroup pwe secSTA apMsg).map fun kElem =>
        let (kck, _, kek) := ks.kdfSAEPK (p.encodeShared kElem)
          (saeKdfContext p variant ctxSTA (commit pwe secSTA) apMsg)
        (kck, kek) := by
  simp only [saePkDeriveSessionKeys, saeDeriveKeys, ↓reduceIte]
  cases processCommitGroup pwe secSTA apMsg <;> rfl

/-- Component-level polynomial-time certificate for `saePkDeriveSessionKeys` jointly in
`(pwe, apMsg)`, derived from polynomial-time `commit`, `deriveSharedGroup`, `p.encode`,
`p.encodeShared`, and `ks.kdfSAEPK`. -/
theorem computableInPolyTime_saePkDeriveSessionKeys [NeZero q] [DecidableEq G]
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (secSTA : CommitSecrets q)
    (hCommit : ComputableInPolyTime (fun pwe : G => commit pwe secSTA)
      encG (encCommitMsg encZ encG))
    (hDeriveShared : ComputableInPolyTime
      (fun x : G × CommitMsg q G => deriveSharedGroup x.1 secSTA.rand x.2)
      (encProd encG (encCommitMsg encZ encG)) encG)
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hEncodeShared : ComputableInPolyTime p.encodeShared encG encByteList)
    (hKdf : ComputableInPolyTime (fun y : List Byte × List Byte => ks.kdfSAEPK y.1 y.2)
      (encProd encByteList encByteList) (encSAEPKKdfOutput bKck bPmk bKek)) :
    ComputableInPolyTime
      (fun x : G × CommitMsg q G => saePkDeriveSessionKeys p ks variant ctxSTA x.1 secSTA x.2)
      (encProd encG (encCommitMsg encZ encG)) (encSAEPKDerivedKeys bKck bKek) := by
  let encIn := encProd encG (encCommitMsg encZ encG)
  have hCommitComp : ComputableInPolyTime
      (fun x : G × CommitMsg q G => commit x.1 secSTA) encIn (encCommitMsg encZ encG) :=
    hCommit.comp (by fun_prop)
  have hProc : ComputableInPolyTime
      (fun x : G × CommitMsg q G => processCommitGroup x.1 secSTA x.2)
      encIn (encSilentOption encG) := by
    realize_ppt [processCommitGroup]
  have hCtx : ComputableInPolyTime
      (fun x : G × CommitMsg q G => saeKdfContext p variant ctxSTA (commit x.1 secSTA) x.2)
      encIn encByteList :=
    computableInPolyTime_saeKdfContext_comp p variant ctxSTA hEncodeG hCommitComp (by fun_prop)
  have hBody : ComputableInPolyTime
      (fun x : (G × CommitMsg q G) × G =>
        let (kck, _, kek) := ks.kdfSAEPK (p.encodeShared x.2)
          (saeKdfContext p variant ctxSTA (commit x.1.1 secSTA) x.1.2)
        (kck, kek))
      (encProd encIn encG) (encProd (encBitString bKck) (encBitString bKek)) := by
    have hPair : ComputableInPolyTime
        (fun x : (G × CommitMsg q G) × G =>
          (p.encodeShared x.2, saeKdfContext p variant ctxSTA (commit x.1.1 secSTA) x.1.2))
        (encProd encIn encG) (encProd encByteList encByteList) :=
      (hEncodeShared.comp (by fun_prop)).prod (hCtx.comp (by fun_prop))
    have hOut := hKdf.comp hPair
    realize_ppt
  refine (hProc.optionMapWithInput
    (f := fun x kElem =>
      let (kck, _, kek) := ks.kdfSAEPK (p.encodeShared kElem)
        (saeKdfContext p variant ctxSTA (commit x.1 secSTA) x.2)
      (kck, kek)) hBody).of_enc_eq fun x => ?_
  rw [saePkDeriveSessionKeys_eq]

/-- Bit-level full SAE-PK fingerprint digest on byte-aligned inputs: returns `[]` on
non-byte-aligned bit strings, and `(fpHash bs).take (8 * sec + fpBits)` on `bytesToBitsBE bs`,
retaining the full `8 * sec` proof-of-work zero prefix together with the `fpBits` fingerprint. -/
def saePkFullFpBitHash (fpHash : List Byte → List Bool) (sec fpBits : ℕ) (x : List Bool) :
    List Bool :=
  match bitsToBytesBE? x with
  | some bs => (fpHash bs).take (8 * sec + fpBits)
  | none => []

@[simp] theorem saePkFullFpBitHash_bytesToBitsBE (fpHash : List Byte → List Bool)
    (sec fpBits : ℕ) (bs : List Byte) :
    saePkFullFpBitHash fpHash sec fpBits (bytesToBitsBE bs) =
      (fpHash bs).take (8 * sec + fpBits) := by
  simp [saePkFullFpBitHash]

/-- Byte-alignment validity predicate for `CollisionResistantForOn` over `saePkFullFpBitHash`:
admits only byte-aligned bit strings (`(bitsToBytesBE? x).isSome`). -/
def saePkValidFpInput {Param : Type} (_ : ℕ) (_ : Param) (x : List Bool) : Bool :=
  (bitsToBytesBE? x).isSome

@[simp] theorem saePkValidFpInput_bytesToBitsBE {Param : Type} (n : ℕ) (d : Param)
    (bs : List Byte) :
    saePkValidFpInput n d (bytesToBitsBE bs) = true := by
  simp [saePkValidFpInput]

/-- Expected `fpBits`-bit SAE-PK password fingerprint derived from `(ssid, modifier, kAp)`:
`((fpHash (lvCat [ssid, modifier, kAp])).drop (8 * sec)).take fpBits`. -/
def saePkExpectedFp (fpHash : List Byte → List Bool) (sec fpBits : ℕ)
    (ssid modifier kAp : List Byte) : List Bool :=
  ((fpHash (lvCat [ssid, modifier, kAp])).drop (8 * sec)).take fpBits

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem computableInPolyTime_saePkFpDigest {Param α : Type}
    {encParam : Param ↪ List Bool} {encIn : α ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    {d : α → Param} {ssid modifier kAp : α → List Byte}
    (hd : ComputableInPolyTime d encIn encParam)
    (hssid : ComputableInPolyTime ssid encIn encByteList)
    (hmod : ComputableInPolyTime modifier encIn encByteList)
    (hkAp : ComputableInPolyTime kAp encIn encByteList) :
    ComputableInPolyTime
      (fun a => fam.fpHash (d a) (lvCat [ssid a, modifier a, kAp a])) encIn encBits :=
  hFpHash.comp (hd.prod (by realize_ppt))

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Polynomial-time certificate for `saePkExpectedFp` over a `SAEPKHashFamily`, derived from
uniform polynomial-time `fam.sec` (unary), `fam.fpBits` (unary), and `fam.fpHash`. -/
theorem computableInPolyTime_saePkExpectedFp {Param α : Type}
    {encParam : Param ↪ List Bool} {encIn : α ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek)
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    {d : α → Param} {ssid modifier kAp : α → List Byte}
    (hd : ComputableInPolyTime d encIn encParam)
    (hssid : ComputableInPolyTime ssid encIn encByteList)
    (hmod : ComputableInPolyTime modifier encIn encByteList)
    (hkAp : ComputableInPolyTime kAp encIn encByteList) :
    ComputableInPolyTime
      (fun a => saePkExpectedFp (fam.fpHash (d a)) (fam.sec (d a)) (fam.fpBits (d a))
        (ssid a) (modifier a) (kAp a))
      encIn encBits :=
  ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput
      (computableInPolyTime_saePkFpDigest fam hFpHash hd hssid hmod hkAp)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) (hSec.comp hd)))
    (hFpBits.comp hd)

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Polynomial-time certificate for `saePkCheckFingerprint` over a `SAEPKHashFamily`, derived
from uniform polynomial-time `fam.sec` (unary), `fam.fpBits` (unary), and `fam.fpHash`. -/
theorem computableInPolyTime_saePkCheckFingerprint {Param α : Type}
    {encParam : Param ↪ List Bool} {encIn : α ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek)
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    {d : α → Param} {ssid modifier kAp : α → List Byte} {expectedFp : α → List Bool}
    (hd : ComputableInPolyTime d encIn encParam)
    (hssid : ComputableInPolyTime ssid encIn encByteList)
    (hmod : ComputableInPolyTime modifier encIn encByteList)
    (hkAp : ComputableInPolyTime kAp encIn encByteList)
    (hfp : ComputableInPolyTime expectedFp encIn encBits) :
    ComputableInPolyTime
      (fun a => saePkCheckFingerprint (fam.fpHash (d a)) (fam.sec (d a)) (fam.fpBits (d a))
        (ssid a) (modifier a) (kAp a) (expectedFp a))
      encIn encBool := by
  have hdig := computableInPolyTime_saePkFpDigest fam hFpHash hd hssid hmod hkAp
  have h8sec : ComputableInPolyTime (fun a => 8 * fam.sec (d a)) encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) (hSec.comp hd)
  have htot := ComputableInPolyTime.unary_add' h8sec (hFpBits.comp hd)
  have hfpSlice : ComputableInPolyTime
      (fun a => saePkFingerprint (fam.fpHash (d a)) (fam.sec (d a)) (fam.fpBits (d a))
        (ssid a) (modifier a) (kAp a))
      encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hdig htot
  have _ := ComputableInPolyTime.unary_le' htot (ComputableInPolyTime.length_bits_comp hdig)
  have _ := ComputableInPolyTime.bitsAllWithInput (test := fun _ b => b == false)
    (ComputableInPolyTime.bitsTakeWithInput hfpSlice h8sec) (by realize_ppt)
  have _ := ComputableInPolyTime.bitsDropWithInput hfpSlice h8sec
  realize_ppt [saePkCheckFingerprint]

private theorem computableInPolyTime_saePkStaVerify_aux [NeZero q] {Param Payload Plain : Type}
    {encParam : Param ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    {encPayload : Payload ↪ List Bool} {encPlain : Plain ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (fam : SAEPKHashFamily Param bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (wrap : SAEPKWrap bKek Plain) (getConfirm : Payload → BitString bConfirm)
    (getCt : Payload → List Byte) (getMod getKAp : Payload → Plain → List Byte)
    (getSig : Payload → Plain → List Bool)
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hConfirmMac : ComputableInPolyTime
      (fun y : BitString bKck × List Byte => ks.confirmMac y.1 y.2)
      (encProd (encBitString bKck) encByteList) (encBitString bConfirm))
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => wrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encPlain))
    (hConf : ComputableInPolyTime getConfirm encPayload (encBitString bConfirm))
    (hCt : ComputableInPolyTime getCt encPayload encByteList)
    (hMod : ComputableInPolyTime (fun x : Payload × Plain => getMod x.1 x.2)
      (encProd encPayload encPlain) encByteList)
    (hKAp : ComputableInPolyTime (fun x : Payload × Plain => getKAp x.1 x.2)
      (encProd encPayload encPlain) encByteList)
    (hSig : ComputableInPolyTime (fun x : Payload × Plain => getSig x.1 x.2)
      (encProd encPayload encPlain) encBits) :
    ComputableInPolyTime
      (fun x : SAEPKStaVerifyInput Param q bKck bKek G Payload =>
        if !saeVerifyConfirm p ks variant ctxSTA x.kck x.scAP x.staMsg x.apMsg
            (getConfirm x.payload) then false
        else
          match wrap.unwrap x.kek (getCt x.payload) with
          | none => false
          | some w =>
            if !saePkCheckFingerprint (fam.fpHash x.param) (fam.sec x.param) (fam.fpBits x.param)
                ctxSTA.ssid (getMod x.payload w) (getKAp x.payload w) x.expectedFp then false
            else
              fam.sigScheme.verify (bytesToBitsBE (getKAp x.payload w))
                (saePkSigData p x.apMsg x.staMsg (getMod x.payload w) (getKAp x.payload w)
                  ctxSTA.peerMac ctxSTA.ownMac)
                (getSig x.payload w))
      (encSAEPKStaVerifyInput (bKck := bKck) (bKek := bKek) encParam encZ encG encPayload)
      encBool := by
  let encIn := encSAEPKStaVerifyInput (bKck := bKck) (bKek := bKek) encParam encZ encG encPayload
  let encIP := encProd encIn encPlain
  let hfst := ComputableInPolyTime.fst encIn encPlain
  have hPayload : ComputableInPolyTime SAEPKStaVerifyInput.payload encIn encPayload := by fun_prop
  have hMakeConf : ComputableInPolyTime
      (fun x : SAEPKStaVerifyInput Param q bKck bKek G Payload =>
        saeMakeConfirm p ks variant ctxSTA.peerCtx x.kck x.scAP x.apMsg x.staMsg)
      encIn (encBitString bConfirm) :=
    hConfirmMac.comp
      ((by fun_prop : ComputableInPolyTime SAEPKStaVerifyInput.kck encIn (encBitString bKck)).prod
        (computableInPolyTime_saeConfirmInput_comp p variant ctxSTA.peerCtx hEncodeG
          (by fun_prop) (by fun_prop) (by fun_prop)))
  have hVConf : ComputableInPolyTime
      (fun x : SAEPKStaVerifyInput Param q bKck bKek G Payload =>
        saeVerifyConfirm p ks variant ctxSTA x.kck x.scAP x.staMsg x.apMsg
          (getConfirm x.payload)) encIn encBool := by
    have _ := hConf.comp hPayload
    realize_ppt [saeVerifyConfirm]
  have hUnw := hUnwrap.comp
    ((by fun_prop : ComputableInPolyTime SAEPKStaVerifyInput.kek encIn (encBitString bKek)).prod
      (hCt.comp hPayload))
  have hPair : ComputableInPolyTime
      (fun p : SAEPKStaVerifyInput Param q bKck bKek G Payload × Plain => (p.1.payload, p.2))
      encIP (encProd encPayload encPlain) := by fun_prop
  have hMod' := hMod.comp hPair
  have hKAp' := hKAp.comp hPair
  have hCheckFp := computableInPolyTime_saePkCheckFingerprint fam hSec hFpBits hFpHash
    ((by fun_prop : ComputableInPolyTime SAEPKStaVerifyInput.param encIn encParam).comp hfst)
    (ComputableInPolyTime.const ctxSTA.ssid) hMod' hKAp'
    ((by fun_prop : ComputableInPolyTime SAEPKStaVerifyInput.expectedFp encIn encBits).comp hfst)
  have hSigData := computableInPolyTime_saePkSigData_comp p hEncodeG
    ((by fun_prop : ComputableInPolyTime SAEPKStaVerifyInput.apMsg encIn
      (encCommitMsg encZ encG)).comp hfst)
    ((by fun_prop : ComputableInPolyTime SAEPKStaVerifyInput.staMsg encIn
      (encCommitMsg encZ encG)).comp hfst)
    hMod' hKAp' (ComputableInPolyTime.const ctxSTA.peerMac)
    (ComputableInPolyTime.const ctxSTA.ownMac)
  have hVerSig := fam.sigScheme.computableInPolyTime_verify_comp
    (by realize_ppt : ComputableInPolyTime
      (fun p : SAEPKStaVerifyInput Param q bKck bKek G Payload × Plain =>
        bytesToBitsBE (getKAp p.1.payload p.2)) encIP encBits) hSigData (hSig.comp hPair)
  let body (x : SAEPKStaVerifyInput Param q bKck bKek G Payload) (w : Plain) : Bool :=
    if !saePkCheckFingerprint (fam.fpHash x.param) (fam.sec x.param) (fam.fpBits x.param)
        ctxSTA.ssid (getMod x.payload w) (getKAp x.payload w) x.expectedFp then false
    else fam.sigScheme.verify (bytesToBitsBE (getKAp x.payload w))
      (saePkSigData p x.apMsg x.staMsg (getMod x.payload w) (getKAp x.payload w)
        ctxSTA.peerMac ctxSTA.ownMac) (getSig x.payload w)
  have hBranch := hUnw.optionElimWithInput (body := body) (ComputableInPolyTime.const false)
    (by realize_ppt [body] : ComputableInPolyTime
      (fun p : SAEPKStaVerifyInput Param q bKck bKek G Payload × Plain => body p.1 p.2)
      encIP encBool)
  refine (ComputableInPolyTime.ite'
    (by realize_ppt : ComputableInPolyTime
      (fun x : SAEPKStaVerifyInput Param q bKck bKek G Payload =>
        !saeVerifyConfirm p ks variant ctxSTA x.kck x.scAP x.staMsg x.apMsg (getConfirm x.payload))
      encIn encBool)
    (ComputableInPolyTime.const false) hBranch).of_enc_eq fun x => ?_
  by_cases hc : saeVerifyConfirm p ks variant ctxSTA x.kck x.scAP x.staMsg x.apMsg
      (getConfirm x.payload) <;> simp [hc, body]
  cases wrap.unwrap x.kek (getCt x.payload) <;> rfl

/-- Uniform polynomial-time certificate for victim-STA verification `saePkStaVerify` over a
`SAEPKHashFamily`, derived from polynomial-time `(fam.sec, fam.fpBits, fam.fpHash)`,
`ks.confirmMac`, `p.encode`, and `fam.modWrap.unwrap`. -/
theorem computableInPolyTime_saePkStaVerify [NeZero q] {Param : Type}
    {encParam : Param ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (fam : SAEPKHashFamily Param bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hConfirmMac : ComputableInPolyTime
      (fun y : BitString bKck × List Byte => ks.confirmMac y.1 y.2)
      (encProd (encBitString bKck) encByteList) (encBitString bConfirm))
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.modWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encByteList)) :
    ComputableInPolyTime
      (fun x : SAEPKStaVerifyInput Param q bKck bKek G (SAEPKConfirmPayload bConfirm) =>
        saePkStaVerify p ks (fam.configAt x.param) variant ctxSTA x.kck x.kek x.scAP x.staMsg
          x.apMsg x.expectedFp x.payload)
      (encSAEPKStaVerifyInput encParam encZ encG encSAEPKConfirmPayload) encBool :=
  (computableInPolyTime_saePkStaVerify_aux (encZ := encZ) (encPayload := encSAEPKConfirmPayload)
    p ks fam variant ctxSTA fam.modWrap SAEPKConfirmPayload.confirmAP
    SAEPKConfirmPayload.encModifier (fun _ m' => m') (fun pl _ => pl.kAp) (fun pl _ => pl.keyAuth)
    hSec hFpBits hFpHash hConfirmMac hEncodeG hUnwrap (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)).of_enc_eq fun x => by
    simp only [saePkStaVerify, SAEPKHashFamily.configAt]
    split_ifs <;> try rfl
    cases fam.modWrap.unwrap x.kek x.payload.encModifier <;> rfl

/-- Uniform polynomial-time certificate for victim-STA verification `saePkPlusStaVerify` over a
`SAEPKHashFamily`, derived from polynomial-time `(fam.sec, fam.fpBits, fam.fpHash)`,
`ks.confirmMac`, `p.encode`, and `fam.bundleWrap.unwrap`. -/
theorem computableInPolyTime_saePkPlusStaVerify [NeZero q] {Param : Type}
    {encParam : Param ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (fam : SAEPKHashFamily Param bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hConfirmMac : ComputableInPolyTime
      (fun y : BitString bKck × List Byte => ks.confirmMac y.1 y.2)
      (encProd (encBitString bKck) encByteList) (encBitString bConfirm))
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.bundleWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encSAEPKBundle)) :
    ComputableInPolyTime
      (fun x : SAEPKStaVerifyInput Param q bKck bKek G (SAEPKPlusConfirmPayload bConfirm) =>
        saePkPlusStaVerify p ks (fam.configAt x.param) variant ctxSTA x.kck x.kek x.scAP x.staMsg
          x.apMsg x.expectedFp x.payload)
      (encSAEPKStaVerifyInput encParam encZ encG encSAEPKPlusConfirmPayload) encBool :=
  (computableInPolyTime_saePkStaVerify_aux (encZ := encZ) (encPayload := encSAEPKPlusConfirmPayload)
    p ks fam variant ctxSTA fam.bundleWrap SAEPKPlusConfirmPayload.confirmAP
    SAEPKPlusConfirmPayload.encBundle (fun _ b => b.modifier) (fun _ b => b.kAp)
    (fun _ b => b.keyAuth) hSec hFpBits hFpHash hConfirmMac hEncodeG hUnwrap (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).of_enc_eq fun x => by
    simp only [saePkPlusStaVerify, SAEPKHashFamily.configAt]
    split_ifs <;> try rfl
    cases fam.bundleWrap.unwrap x.kek x.payload.encBundle <;> rfl

/-- Honest post-keyGen modifier provisioning invariant: for every supported `(d, keys, modifier)`,
the provisioned modifier passes `saePkCheckFingerprint` (both length `≥ 8 * sec d + fpBits d` and
`8 * sec d` leading zero bits). -/
def SAEPKProvisionValid {Param : Type} (fam : SAEPKHashFamily Param bKek) (ssid : List Byte)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte)) : Prop :=
  ∀ n, ∀ d ∈ (ProbComp.eval (fam.setup n)).support,
    ∀ keys ∈ (ProbComp.eval (fam.sigScheme.keyGen n)).support,
    ∀ kAp, bitsToBytesBE? keys.1 = some kAp →
    ∀ modifier ∈ (ProbComp.eval (provision n d kAp)).support,
      saePkCheckFingerprint (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid modifier kAp
        (saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid modifier kAp) = true

/-- Adaptive standard SAE-PK evil-twin adversary: receives `SAEPKEvilTwinInput` (`secParam`,
`param`, `pkAp`, `modifier`, `expectedFp`, `staMsg`) with adaptive access to the honest AP's
signing oracle and outputs `(apMsg, scAP, payload)`. -/
abbrev SAEPKEvilTwinForger (Param : Type) (q bConfirm : ℕ) (G : Type) :=
  SAEPKEvilTwinInput Param q G → FunctionOracleComp Unit (SAEPKEvilTwinOutput q bConfirm G)

/-- Adaptive `SAE-PK+` evil-twin adversary: receives `SAEPKEvilTwinInput` (`secParam`, `param`,
`pkAp`, `modifier`, `expectedFp`, `staMsg`) with adaptive access to the honest AP's signing oracle
and outputs `(apMsg, scAP, payload)`. -/
abbrev SAEPKPlusEvilTwinForger (Param : Type) (q bConfirm : ℕ) (G : Type) :=
  SAEPKEvilTwinInput Param q G → FunctionOracleComp Unit (SAEPKPlusEvilTwinOutput q bConfirm G)

/-- Deterministic signature-forgery extractor from a standard `SAEPKEvilTwinOutput` using the
session keys derived from `forged.apMsg`. -/
def saePkExtractSig (p : DragonflyParams q G) (modWrap : SAEPKWrap bKek (List Byte))
    (ctxSTA : SAESessionCtx) (staMsg : CommitMsg q G)
    (deriveKeys : CommitMsg q G → Option (BitString bKck × BitString bKek))
    (forged : SAEPKEvilTwinOutput q bConfirm G) : List Bool × List Bool :=
  match deriveKeys forged.apMsg with
  | none => ([], [])
  | some dk =>
    (modWrap.unwrap dk.2 forged.payload.encModifier).elim ([], []) fun m' =>
      (saePkSigData p forged.apMsg staMsg m' forged.payload.kAp ctxSTA.peerMac ctxSTA.ownMac,
        forged.payload.keyAuth)

/-- Deterministic signature-forgery extractor from a hardened `SAEPKPlusEvilTwinOutput` using the
session keys derived from `forged.apMsg`. -/
def saePkPlusExtractSig (p : DragonflyParams q G) (bundleWrap : SAEPKWrap bKek SAEPKBundle)
    (ctxSTA : SAESessionCtx) (staMsg : CommitMsg q G)
    (deriveKeys : CommitMsg q G → Option (BitString bKck × BitString bKek))
    (forged : SAEPKPlusEvilTwinOutput q bConfirm G) : List Bool × List Bool :=
  match deriveKeys forged.apMsg with
  | none => ([], [])
  | some dk =>
    (bundleWrap.unwrap dk.2 forged.payload.encBundle).elim ([], []) fun b =>
      (saePkSigData p forged.apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac, b.keyAuth)

/-- Standard SAE-PK evil-twin impersonation game (Chen-Pan-Sanina, EUROCRYPT 2026 / ePrint
2026/348): samples public parameter `d ← fam.setup n` and AP keys `(pkAp, skAp) ← keyGen n`,
provisions a `kAp`-dependent modifier `modifier ← provision n d kAp`, derives the public
fingerprint `expectedFp` and victim STA commit `staMsg := staMsgOf expectedFp`, gives
`⟨n, d, pkAp, modifier, expectedFp, staMsg⟩` and adaptive signing-oracle access to `E`, derives
session keys `(kck, kek)` via `deriveKeysOf expectedFp forged.apMsg`, and accepts iff `forged`
passes `saePkStaVerify` on an unqueried signature transcript. -/
def saePkEvilTwinGame {Param : Type} (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (fam : SAEPKHashFamily Param bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKEvilTwinForger Param q bConfirm G) (n : ℕ) : Experiment := do
  let d ← fam.setup n
  let keys ← fam.sigScheme.keyGen n
  match bitsToBytesBE? keys.1 with
  | none => return false
  | some kAp =>
    let modifier ← provision n d kAp
    let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
      ctxSTA.ssid modifier kAp
    let staMsg := staMsgOf expectedFp
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fam.sigScheme.signingOracle keys.2))
      (E ⟨n, d, keys.1, modifier, expectedFp, staMsg⟩)).run []
    let forged := out.1
    let log := out.2
    match deriveKeysOf expectedFp forged.apMsg with
    | none => return false
    | some dk =>
      (fam.modWrap.unwrap dk.2 forged.payload.encModifier).elim (return false) fun m' =>
        let sigMsg := saePkSigData p forged.apMsg staMsg m' forged.payload.kAp
          ctxSTA.peerMac ctxSTA.ownMac
        return !log.contains sigMsg &&
          saePkStaVerify p ks (fam.configAt d) variant ctxSTA dk.1 dk.2 forged.scAP staMsg
            forged.apMsg expectedFp forged.payload

/-- Hardened `SAE-PK+` evil-twin impersonation game with post-keyGen modifier provisioning,
`expectedFp`-dependent victim STA commit `staMsgOf expectedFp`, adaptive rogue-AP output
`(apMsg, scAP, payload)`, and commit-dependent session-key derivation
`deriveKeysOf expectedFp forged.apMsg`. -/
def saePkPlusEvilTwinGame {Param : Type} (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (fam : SAEPKHashFamily Param bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G) (n : ℕ) : Experiment := do
  let d ← fam.setup n
  let keys ← fam.sigScheme.keyGen n
  match bitsToBytesBE? keys.1 with
  | none => return false
  | some kAp =>
    let modifier ← provision n d kAp
    let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
      ctxSTA.ssid modifier kAp
    let staMsg := staMsgOf expectedFp
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fam.sigScheme.signingOracle keys.2))
      (E ⟨n, d, keys.1, modifier, expectedFp, staMsg⟩)).run []
    let forged := out.1
    let log := out.2
    match deriveKeysOf expectedFp forged.apMsg with
    | none => return false
    | some dk =>
      (fam.bundleWrap.unwrap dk.2 forged.payload.encBundle).elim (return false) fun b =>
        let sigMsg := saePkSigData p forged.apMsg staMsg b.modifier b.kAp
          ctxSTA.peerMac ctxSTA.ownMac
        return !log.contains sigMsg &&
          saePkPlusStaVerify p ks (fam.configAt d) variant ctxSTA dk.1 dk.2 forged.scAP staMsg
            forged.apMsg expectedFp forged.payload

/-- Explicit `WordSignatureScheme.Forger` reduction extracted from an SAE-PK evil-twin attacker. -/
def saePkEvilTwinToSigForger {Param : Type} (p : DragonflyParams q G)
    (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKEvilTwinForger Param q bConfirm G) : Forger :=
  fun n pkAp => do
    let d ← ProbOracleComp.sample (fam.setup n)
    match bitsToBytesBE? pkAp with
    | none => return ([], [])
    | some kAp =>
      let modifier ← ProbOracleComp.sample (provision n d kAp)
      let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
        ctxSTA.ssid modifier kAp
      let staMsg := staMsgOf expectedFp
      let forged ← E ⟨n, d, pkAp, modifier, expectedFp, staMsg⟩
      return saePkExtractSig p fam.modWrap ctxSTA staMsg (deriveKeysOf expectedFp) forged

/-- Explicit `WordSignatureScheme.Forger` reduction extracted from an `SAE-PK+` evil-twin
attacker. -/
def saePkPlusEvilTwinToSigForger {Param : Type} (p : DragonflyParams q G)
    (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G) : Forger :=
  fun n pkAp => do
    let d ← ProbOracleComp.sample (fam.setup n)
    match bitsToBytesBE? pkAp with
    | none => return ([], [])
    | some kAp =>
      let modifier ← ProbOracleComp.sample (provision n d kAp)
      let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
        ctxSTA.ssid modifier kAp
      let staMsg := staMsgOf expectedFp
      let forged ← E ⟨n, d, pkAp, modifier, expectedFp, staMsg⟩
      return saePkPlusExtractSig p fam.bundleWrap ctxSTA staMsg (deriveKeysOf expectedFp) forged

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem computableInPolyTime_saePkUnwrap {Output Plain : Type}
    {encOut : Output ↪ List Bool} {encPlain : Plain ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (wrap : SAEPKWrap bKek Plain) (getApMsg : Output → CommitMsg q G) (getCt : Output → List Byte)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (hAp : ComputableInPolyTime getApMsg encOut (encCommitMsg encZ encG))
    (hCt : ComputableInPolyTime getCt encOut encByteList)
    (hDeriveKeys : ComputableInPolyTime (fun x : List Bool × CommitMsg q G => deriveKeysOf x.1 x.2)
      (encProd encBits (encCommitMsg encZ encG)) (encSAEPKDerivedKeys bKck bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => wrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encPlain)) :
    ComputableInPolyTime
      (fun x : List Bool × Output =>
        (deriveKeysOf x.1 (getApMsg x.2)).bind fun keys => wrap.unwrap keys.2 (getCt x.2))
      (encProd encBits encOut) (encSilentOption encPlain) := by
  have hdk : ComputableInPolyTime (fun x : List Bool × Output => deriveKeysOf x.1 (getApMsg x.2))
      (encProd encBits encOut) (encSAEPKDerivedKeys bKck bKek) :=
    hDeriveKeys.comp ((by fun_prop : ComputableInPolyTime
      (fun x : List Bool × Output => x.1) (encProd encBits encOut) encBits).prod
      (hAp.comp (by fun_prop)))
  have hbody : ComputableInPolyTime
      (fun x : (List Bool × Output) × (BitString bKck × BitString bKek) =>
        wrap.unwrap x.2.2 (getCt x.1.2))
      (encProd (encProd encBits encOut) (encProd (encBitString bKck) (encBitString bKek)))
      (encSilentOption encPlain) :=
    hUnwrap.comp ((by fun_prop : ComputableInPolyTime
      (fun x : (List Bool × Output) × (BitString bKck × BitString bKek) => x.2.2)
      (encProd (encProd encBits encOut) (encProd (encBitString bKck) (encBitString bKek)))
      (encBitString bKek)).prod (hCt.comp (by fun_prop)))
  refine (hdk.optionElimWithInput (body := fun x keys => wrap.unwrap keys.2 (getCt x.2))
    (ComputableInPolyTime.const none) hbody).of_enc_eq fun x => ?_
  cases deriveKeysOf x.1 (getApMsg x.2) <;> rfl

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem computableInPolyTime_mkSAEPKEvilTwinInput {Param α : Type}
    {encParam : Param ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    {encIn : α ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek) (ssid : List Byte)
    (staMsgOf : List Bool → CommitMsg q G)
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hStaMsg : ComputableInPolyTime staMsgOf encBits (encCommitMsg encZ encG))
    {n : α → ℕ} {d : α → Param} {pkAp : α → List Bool} {modifier kAp : α → List Byte}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn encParam)
    (hpk : ComputableInPolyTime pkAp encIn encBits)
    (hmod : ComputableInPolyTime modifier encIn encByteList)
    (hkAp : ComputableInPolyTime kAp encIn encByteList) :
    ComputableInPolyTime
      (fun a =>
        let fp := saePkExpectedFp (fam.fpHash (d a)) (fam.sec (d a)) (fam.fpBits (d a))
          ssid (modifier a) (kAp a)
        SAEPKEvilTwinInput.mk (n a) (d a) (pkAp a) (modifier a) fp (staMsgOf fp))
      encIn (encSAEPKEvilTwinInput encParam encZ encG) := by
  have hfp := computableInPolyTime_saePkExpectedFp fam hSec hFpBits hFpHash hd
    (ComputableInPolyTime.const ssid) hmod hkAp
  have _ := hStaMsg.comp hfp
  realize_ppt

private theorem isOraclePPT_saePk_sigForger_aux [NeZero q] {Param Output Plain : Type}
    {encParam : Param ↪ List Bool} {encOut : Output ↪ List Bool} {encPlain : Plain ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G) (wrap : SAEPKWrap bKek Plain)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (getApMsg : Output → CommitMsg q G) (getCt : Output → List Byte)
    (getMod getKAp : Output → Plain → List Byte) (getSig : Output → Plain → List Bool)
    (extractSig : List Bool → CommitMsg q G → Output → List Bool × List Bool)
    (hextract_eq : ∀ fp staMsg pl, extractSig fp staMsg pl =
      ((deriveKeysOf fp (getApMsg pl)).bind fun dk => wrap.unwrap dk.2 (getCt pl)).elim ([], [])
        fun w =>
          (saePkSigData p (getApMsg pl) staMsg (getMod pl w) (getKAp pl w) ctxSTA.peerMac
            ctxSTA.ownMac, getSig pl w))
    (E : SAEPKEvilTwinInput Param q G → FunctionOracleComp Unit Output)
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hStaMsg : ComputableInPolyTime staMsgOf encBits (encCommitMsg encZ encG))
    (hDeriveKeys : ComputableInPolyTime (fun x : List Bool × CommitMsg q G => deriveKeysOf x.1 x.2)
      (encProd encBits (encCommitMsg encZ encG)) (encSAEPKDerivedKeys bKck bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => wrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encPlain))
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hAp : ComputableInPolyTime getApMsg encOut (encCommitMsg encZ encG))
    (hCt : ComputableInPolyTime getCt encOut encByteList)
    (hMod : ComputableInPolyTime (fun x : Output × Plain => getMod x.1 x.2)
      (encProd encOut encPlain) encByteList)
    (hKAp : ComputableInPolyTime (fun x : Output × Plain => getKAp x.1 x.2)
      (encProd encOut encPlain) encByteList)
    (hSig : ComputableInPolyTime (fun x : Output × Plain => getSig x.1 x.2)
      (encProd encOut encPlain) encBits)
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG) encOut E) :
    IsOraclePPT (encProd encBits encBits) (fun n pkAp => do
      let d ← ProbOracleComp.sample (fam.setup n)
      match bitsToBytesBE? pkAp with
      | none => return ([], [])
      | some kAp =>
        let modifier ← ProbOracleComp.sample (provision n d kAp)
        let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
          ctxSTA.ssid modifier kAp
        let staMsg := staMsgOf expectedFp
        let forged ← E ⟨n, d, pkAp, modifier, expectedFp, staMsg⟩
        return extractSig expectedFp staMsg forged) := by
  let encIn := encSAEPKEvilTwinInput encParam encZ encG
  have hUnwrapOut : ComputableInPolyTime
      (fun x : SAEPKEvilTwinInput Param q G × Output =>
        (deriveKeysOf x.1.expectedFp (getApMsg x.2)).bind fun dk => wrap.unwrap dk.2 (getCt x.2))
      (encProd encIn encOut) (encSilentOption encPlain) :=
    (computableInPolyTime_saePkUnwrap wrap getApMsg getCt deriveKeysOf hAp hCt hDeriveKeys
      hUnwrap).comp (by fun_prop : ComputableInPolyTime
        (fun x : SAEPKEvilTwinInput Param q G × Output => (x.1.expectedFp, x.2))
        (encProd encIn encOut) (encProd encBits encOut))
  have hOP : ComputableInPolyTime
      (fun x : (SAEPKEvilTwinInput Param q G × Output) × Plain => (x.1.2, x.2))
      (encProd (encProd encIn encOut) encPlain) (encProd encOut encPlain) := by fun_prop
  have hSigPair : ComputableInPolyTime
      (fun x : (SAEPKEvilTwinInput Param q G × Output) × Plain =>
        (saePkSigData p (getApMsg x.1.2) x.1.1.staMsg (getMod x.1.2 x.2) (getKAp x.1.2 x.2)
          ctxSTA.peerMac ctxSTA.ownMac, getSig x.1.2 x.2))
      (encProd (encProd encIn encOut) encPlain) (encProd encBits encBits) :=
    (computableInPolyTime_saePkSigData_comp p hEncodeG
      (hAp.comp (by fun_prop : ComputableInPolyTime
        (fun x : (SAEPKEvilTwinInput Param q G × Output) × Plain => x.1.2)
        (encProd (encProd encIn encOut) encPlain) encOut))
      (by fun_prop : ComputableInPolyTime
        (fun x : (SAEPKEvilTwinInput Param q G × Output) × Plain => x.1.1.staMsg)
        (encProd (encProd encIn encOut) encPlain) (encCommitMsg encZ encG))
      (hMod.comp hOP) (hKAp.comp hOP)
      (ComputableInPolyTime.const ctxSTA.peerMac)
      (ComputableInPolyTime.const ctxSTA.ownMac)).prod (hSig.comp hOP)
  have hExtract : ComputableInPolyTime
      (fun x : SAEPKEvilTwinInput Param q G × Output =>
        extractSig x.1.expectedFp x.1.staMsg x.2)
      (encProd encIn encOut) (encProd encBits encBits) :=
    (hUnwrapOut.optionElimWithInput
      (body := fun x w =>
        (saePkSigData p (getApMsg x.2) x.1.staMsg (getMod x.2 w) (getKAp x.2 w) ctxSTA.peerMac
          ctxSTA.ownMac, getSig x.2 w))
      (ComputableInPolyTime.const ([], [])) hSigPair).of_enc_eq fun x => by
      rw [hextract_eq]
  have hRun : IsOraclePPTOn encIn (encProd encBits encBits)
      (fun inp => do
        let forged ← E inp
        return extractSig inp.expectedFp inp.staMsg forged) :=
    (hE.map_with (f := fun inp pl => extractSig inp.expectedFp inp.staMsg pl) hExtract).of_eq
      fun _ => by simp only [map_eq_bind_pure_comp, Function.comp_def]
  have _ := hRun.preprocess (computableInPolyTime_mkSAEPKEvilTwinInput fam ctxSTA.ssid staMsgOf
    hSec hFpBits hFpHash hStaMsg
    (encIn := encProd (encProd (encProd (encProd encUnary encBits) encParam) encByteList)
      encByteList)
    (n := fun x => x.1.1.1.1) (d := fun x => x.1.1.2) (pkAp := fun x => x.1.1.1.2)
    (modifier := fun x => x.2) (kAp := fun x => x.1.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  realize_ppt

/-- Uniform strict `IsOraclePPT` certificate for `saePkEvilTwinToSigForger`, derived from
component-level polynomial-time `(fam.sec, fam.fpBits, fam.fpHash)`, `staMsgOf`, `deriveKeysOf`,
uniform `(kek, ct) ↦ fam.modWrap.unwrap kek ct`, and `p.encode`. -/
theorem isOraclePPT_saePkEvilTwinToSigForger [NeZero q] {Param : Type}
    {encParam : Param ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    {E : SAEPKEvilTwinForger Param q bConfirm G}
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hStaMsg : ComputableInPolyTime staMsgOf encBits (encCommitMsg encZ encG))
    (hDeriveKeys : ComputableInPolyTime (fun x : List Bool × CommitMsg q G => deriveKeysOf x.1 x.2)
      (encProd encBits (encCommitMsg encZ encG)) (encSAEPKDerivedKeys bKck bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.modWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encByteList))
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG)
      (encSAEPKEvilTwinOutput (bConfirm := bConfirm) encZ encG) E) :
    IsOraclePPT (encProd encBits encBits)
      (saePkEvilTwinToSigForger p fam ctxSTA staMsgOf deriveKeysOf provision E) :=
  isOraclePPT_saePk_sigForger_aux p fam ctxSTA staMsgOf fam.modWrap deriveKeysOf provision
    SAEPKEvilTwinOutput.apMsg (fun pl => pl.payload.encModifier) (fun _ m' => m')
    (fun pl _ => pl.payload.kAp) (fun pl _ => pl.payload.keyAuth)
    (fun fp staMsg => saePkExtractSig p fam.modWrap ctxSTA staMsg (deriveKeysOf fp))
    (fun fp staMsg pl => by
      dsimp only [saePkExtractSig]
      cases deriveKeysOf fp pl.apMsg <;> rfl)
    E hsetup hprov hSec hFpBits hFpHash hStaMsg hDeriveKeys hUnwrap hEncodeG
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hE

/-- Uniform strict `IsOraclePPT` certificate for `saePkPlusEvilTwinToSigForger`, derived from
component-level polynomial-time `(fam.sec, fam.fpBits, fam.fpHash)`, `staMsgOf`, `deriveKeysOf`,
uniform `(kek, ct) ↦ fam.bundleWrap.unwrap kek ct`, and `p.encode`. -/
theorem isOraclePPT_saePkPlusEvilTwinToSigForger [NeZero q] {Param : Type}
    {encParam : Param ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    {E : SAEPKPlusEvilTwinForger Param q bConfirm G}
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hStaMsg : ComputableInPolyTime staMsgOf encBits (encCommitMsg encZ encG))
    (hDeriveKeys : ComputableInPolyTime (fun x : List Bool × CommitMsg q G => deriveKeysOf x.1 x.2)
      (encProd encBits (encCommitMsg encZ encG)) (encSAEPKDerivedKeys bKck bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.bundleWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encSAEPKBundle))
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG)
      (encSAEPKPlusEvilTwinOutput (bConfirm := bConfirm) encZ encG) E) :
    IsOraclePPT (encProd encBits encBits)
      (saePkPlusEvilTwinToSigForger p fam ctxSTA staMsgOf deriveKeysOf provision E) :=
  isOraclePPT_saePk_sigForger_aux p fam ctxSTA staMsgOf fam.bundleWrap deriveKeysOf provision
    SAEPKPlusEvilTwinOutput.apMsg (fun pl => pl.payload.encBundle) (fun _ b => b.modifier)
    (fun _ b => b.kAp) (fun _ b => b.keyAuth)
    (fun fp staMsg => saePkPlusExtractSig p fam.bundleWrap ctxSTA staMsg (deriveKeysOf fp))
    (fun fp staMsg pl => by
      dsimp only [saePkPlusExtractSig]
      cases deriveKeysOf fp pl.apMsg <;> rfl)
    E hsetup hprov hSec hFpBits hFpHash hStaMsg hDeriveKeys hUnwrap hEncodeG
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hE

/-- Explicit keyed fingerprint collision finder extracted from an SAE-PK evil-twin attacker. -/
def saePkEvilTwinToFpCollision {Param : Type} (fam : SAEPKHashFamily Param bKek)
    (ctxSTA : SAESessionCtx) (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKEvilTwinForger Param q bConfirm G) : CollisionFinderFor Param :=
  fun n d => do
    let keys ← fam.sigScheme.keyGen n
    match bitsToBytesBE? keys.1 with
    | none => return ([], [])
    | some kAp =>
      let modifier ← provision n d kAp
      let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
        ctxSTA.ssid modifier kAp
      let staMsg := staMsgOf expectedFp
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fam.sigScheme.signingOracle keys.2))
        (E ⟨n, d, keys.1, modifier, expectedFp, staMsg⟩)).run []
      match deriveKeysOf expectedFp out.1.apMsg with
      | none => return ([], [])
      | some dk =>
        (fam.modWrap.unwrap dk.2 out.1.payload.encModifier).elim (return ([], [])) fun m' =>
          return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
            bytesToBitsBE (lvCat [ctxSTA.ssid, m', out.1.payload.kAp]))

/-- Explicit keyed fingerprint collision finder extracted from an `SAE-PK+` evil-twin attacker. -/
def saePkPlusEvilTwinToFpCollision {Param : Type} (fam : SAEPKHashFamily Param bKek)
    (ctxSTA : SAESessionCtx) (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G) : CollisionFinderFor Param :=
  fun n d => do
    let keys ← fam.sigScheme.keyGen n
    match bitsToBytesBE? keys.1 with
    | none => return ([], [])
    | some kAp =>
      let modifier ← provision n d kAp
      let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
        ctxSTA.ssid modifier kAp
      let staMsg := staMsgOf expectedFp
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fam.sigScheme.signingOracle keys.2))
        (E ⟨n, d, keys.1, modifier, expectedFp, staMsg⟩)).run []
      match deriveKeysOf expectedFp out.1.apMsg with
      | none => return ([], [])
      | some dk =>
        (fam.bundleWrap.unwrap dk.2 out.1.payload.encBundle).elim (return ([], [])) fun b =>
          return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
            bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]))

/-- Pointwise dichotomy for SAE-PK / `SAE-PK+` evil-twin forgery: given honest proof-of-work
validity `hhonestFp` and an accepted forged payload on a fresh transcript, the output yields either
an EUF-CMA signature forgery under `pkAp` or a byte-aligned full-prefix (`8 * sec d + fpBits d`)
collision under `saePkFullFpBitHash`. -/
theorem saePk_evilTwin_cases {Param : Type} (fam : SAEPKHashFamily Param bKek)
    (ssid modifier : List Byte) (pkAp sigMsg sig : List Bool) (log : List (List Bool))
    (kAp m' forgedKAp : List Byte) (n : ℕ) (d : Param)
    (hdec : bitsToBytesBE? pkAp = some kAp) (hfresh : (!log.contains sigMsg) = true)
    (hhonestFp : saePkCheckFingerprint (fam.fpHash d) (fam.sec d) (fam.fpBits d)
      ssid modifier kAp
      (saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid modifier kAp) = true)
    (hforgedFp : saePkCheckFingerprint (fam.fpHash d) (fam.sec d) (fam.fpBits d)
      ssid m' forgedKAp
      (saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid modifier kAp) = true)
    (hvf : fam.sigScheme.verify (bytesToBitsBE forgedKAp) sigMsg sig = true) :
    (!log.contains sigMsg && fam.sigScheme.verify pkAp sigMsg sig) = true ∨
      isCollisionFor
        (fun d' => saePkFullFpBitHash (fam.fpHash d') (fam.sec d') (fam.fpBits d'))
        saePkValidFpInput n d
        (bytesToBitsBE (lvCat [ssid, modifier, kAp]))
        (bytesToBitsBE (lvCat [ssid, m', forgedKAp])) = true := by
  by_cases hpk : bytesToBitsBE forgedKAp = pkAp
  · left
    simp only [hfresh, Bool.true_and, ← hpk, hvf]
  · right
    have hneqK : kAp ≠ forgedKAp := fun heq =>
      hpk (by rw [← heq, bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec])
    have hneqMsg : bytesToBitsBE (lvCat [ssid, modifier, kAp]) ≠
        bytesToBitsBE (lvCat [ssid, m', forgedKAp]) := fun heq => by
      have hlist := lvCat_injective (bytesToBitsBE_injective heq)
      simp only [List.cons.injEq, and_true] at hlist
      exact hneqK hlist.2.2
    have h1 := ((saePkCheckFingerprint_eq_true_iff ..).mp hhonestFp).2
    have h2 := ((saePkCheckFingerprint_eq_true_iff ..).mp hforgedFp).2
    have hdig : saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)
          (bytesToBitsBE (lvCat [ssid, modifier, kAp])) =
        saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)
          (bytesToBitsBE (lvCat [ssid, m', forgedKAp])) := by
      simp only [saePkFullFpBitHash_bytesToBitsBE]
      exact h1.trans h2.symm
    exact isCollisionFor_eq_true_iff.mpr
      ⟨saePkValidFpInput_bytesToBitsBE .., saePkValidFpInput_bytesToBitsBE .., hneqMsg, hdig⟩

private theorem eval_interpret_map_sumHandler {α β State : Type}
    (h : Unit × List Bool → StateT State ProbComp (List Bool))
    (prog : FunctionOracleComp Unit α) (f : α → β) (s : State) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) h)
      (f <$> prog)).run s) =
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) h)
      prog).run s)).map fun out => (f out.1, out.2) := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, pmf_norm, PMF.map]

private theorem eval_interpret_sample_bind {α β State : Type}
    (h : Unit × List Bool → StateT State ProbComp (List Bool))
    (prog : ProbComp α) (cont : α → FunctionOracleComp Unit β) (s : State) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) h)
      (ProbOracleComp.sample prog >>= cont)).run s) =
    (ProbComp.eval prog).bind fun a =>
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) h)
        (cont a)).run s) := by
  simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_sample, StateT.run_bind,
    OracleComp.run_interpret_lift, ProbComp.unifFin, OracleComp.interpret_query_eq_self,
    pmf_norm, PMF.map, Function.comp_def]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem isPPTOn_saePk_fpCollision_aux {Param Output : Type}
    {encParam : Param ↪ List Bool} {encOut : Output ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek) (ssid : List Byte)
    (staMsgOf : List Bool → CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (unwrap : List Bool → Output → Option SAEPKBundle)
    (E : SAEPKEvilTwinInput Param q G → FunctionOracleComp Unit Output)
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hStaMsg : ComputableInPolyTime staMsgOf encBits (encCommitMsg encZ encG))
    (hUnwrap : ComputableInPolyTime (fun x : List Bool × Output => unwrap x.1 x.2)
      (encProd encBits encOut) (encSilentOption encSAEPKBundle))
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG) encOut E) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits) (fun p : ℕ × Param => do
      let keys ← fam.sigScheme.keyGen p.1
      match bitsToBytesBE? keys.1 with
      | none => return ([], [])
      | some kAp =>
        let modifier ← provision p.1 p.2 kAp
        let expectedFp := saePkExpectedFp (fam.fpHash p.2) (fam.sec p.2) (fam.fpBits p.2)
          ssid modifier kAp
        let staMsg := staMsgOf expectedFp
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (fam.sigScheme.signingOracle keys.2))
          (E ⟨p.1, p.2, keys.1, modifier, expectedFp, staMsg⟩)).run []
        match unwrap expectedFp out.1 with
        | some b =>
          return (bytesToBitsBE (lvCat [ssid, modifier, kAp]),
            bytesToBitsBE (lvCat [ssid, b.modifier, b.kAp]))
        | none => return ([], [])) := by
  let encIn := encSAEPKEvilTwinInput encParam encZ encG
  let extractFp (inp : SAEPKEvilTwinInput Param q G) (pl : Output) : Option (List Bool) :=
    (unwrap inp.expectedFp pl).map fun b => bytesToBitsBE (lvCat [ssid, b.modifier, b.kAp])
  have hextract : ComputableInPolyTime (fun x => extractFp x.1 x.2)
      (encProd encIn encOut) (encSilentOption encBits) :=
    (hUnwrap.comp (by fun_prop : ComputableInPolyTime
      (fun x : SAEPKEvilTwinInput Param q G × Output => (x.1.expectedFp, x.2))
      (encProd encIn encOut) (encProd encBits encOut))).optionMapWithInput (by realize_ppt)
  have _ := fam.sigScheme.keyGen_ppt
  have _ := fam.sigScheme.sign_ppt
  have _ := Decoder.byteList.computableInPolyTime
  let encY := encProd (encProd encUnary encParam) (encProd encBits encBits)
  let encCtx := encProd encY encByteList
  let mkInp (c : ((ℕ × Param) × (List Bool × List Bool)) × List Byte) :
      SAEPKEvilTwinInput Param q G :=
    let kAp := Decoder.byteList.decode c.1.2.1
    let fp := saePkExpectedFp (fam.fpHash c.1.1.2) (fam.sec c.1.1.2) (fam.fpBits c.1.1.2)
      ssid c.2 kAp
    ⟨c.1.1.1, c.1.1.2, c.1.2.1, c.2, fp, staMsgOf fp⟩
  let postFn (c : ((ℕ × Param) × (List Bool × List Bool)) × List Byte)
      (out : Option (List Bool) × List (List Bool)) : List Bool × List Bool :=
    out.1.elim ([], []) fun fp2 =>
      (bytesToBitsBE (lvCat [ssid, c.2, Decoder.byteList.decode c.1.2.1]), fp2)
  have hmk : ComputableInPolyTime mkInp encCtx encIn :=
    computableInPolyTime_mkSAEPKEvilTwinInput fam ssid staMsgOf hSec hFpBits hFpHash hStaMsg
      (encIn := encCtx) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by realize_ppt)
  have hrun := (hE.map_with hextract).run_interpret_preprocess_of_cons_le
    (operationEncoding := encFinEnum Unit) (input := encCtx)
    (handler := fun c : ((ℕ × Param) × (List Bool × List Bool)) × List Byte =>
      fam.sigScheme.signingOracle c.1.2.2)
    (prepare := mkInp) (initial := fun _ => []) (entryBound := fun _ query => query.length)
    hmk (by realize_ppt [WordSignatureScheme.signingOracle,
      SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn])
    (by realize_ppt) (by growth_poly) fun _ request _ _ hresult => by
      simp only [WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, ↓reduceIte] at hresult
      supp_cases hresult with ⟨_, _, rfl⟩
      exact Or.inr ⟨request.2, rfl, le_rfl⟩
  have hrunPost := hrun.map_with (f := postFn) (by realize_ppt [postFn])
  have hsim : IsPPTOn (encProd encUnary encParam) (encProd encBits encBits) (fun p : ℕ × Param => do
      let keys ← fam.sigScheme.keyGen p.1
      if (bitsToBytesBE? keys.1).isSome then
        let modifier ← provision p.1 p.2 (Decoder.byteList.decode keys.1)
        postFn ((p, keys), modifier) <$> (OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbComp.unifFin k)) (fam.sigScheme.signingOracle keys.2))
          (extractFp (mkInp ((p, keys), modifier)) <$> E (mkInp ((p, keys), modifier)))).run []
      else return ([], [])) := by realize_ppt
  refine hsim.congr fun p => ?_
  simp only [pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  cases hdec : bitsToBytesBE? keys.1 with
  | none => simp
  | some kAp =>
    have hk : Decoder.byteList.decode keys.1 = kAp := by
      rw [← bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec]
      exact Decoder.byteList_decode_enc kAp
    simp only [Option.isSome_some, ↓reduceIte, hk, pmf_norm, eval_interpret_map_sumHandler,
      PMF.map, Function.comp_def, mkInp]
    refine congrArg _ (funext fun modifier => congrArg _ (funext fun out => ?_))
    cases h2 : unwrap _ out.1 <;> simp [extractFp, postFn, hk, h2, pmf_norm]

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Uniform strict `IsPPTOn` certificate for `saePkEvilTwinToFpCollision`, derived from
component-level polynomial-time `(fam.sec, fam.fpBits, fam.fpHash)`, `staMsgOf`, `deriveKeysOf`,
and uniform `(kek, ct) ↦ fam.modWrap.unwrap kek ct`. -/
theorem isPPTOn_saePkEvilTwinToFpCollision {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    {E : SAEPKEvilTwinForger Param q bConfirm G}
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hStaMsg : ComputableInPolyTime staMsgOf encBits (encCommitMsg encZ encG))
    (hDeriveKeys : ComputableInPolyTime (fun x : List Bool × CommitMsg q G => deriveKeysOf x.1 x.2)
      (encProd encBits (encCommitMsg encZ encG)) (encSAEPKDerivedKeys bKck bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.modWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encByteList))
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG)
      (encSAEPKEvilTwinOutput encZ encG) E) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => saePkEvilTwinToFpCollision fam ctxSTA staMsgOf deriveKeysOf provision E
        p.1 p.2) := by
  let unwrap (fp : List Bool) (pl : SAEPKEvilTwinOutput q bConfirm G) : Option SAEPKBundle :=
    ((deriveKeysOf fp pl.apMsg).bind fun keys =>
      fam.modWrap.unwrap keys.2 pl.payload.encModifier).map fun m' =>
        ⟨m', pl.payload.kAp, pl.payload.keyAuth⟩
  have hUnwrap' : ComputableInPolyTime (fun x : List Bool × SAEPKEvilTwinOutput q bConfirm G =>
      unwrap x.1 x.2) (encProd encBits (encSAEPKEvilTwinOutput encZ encG))
      (encSilentOption encSAEPKBundle) :=
    (computableInPolyTime_saePkUnwrap fam.modWrap SAEPKEvilTwinOutput.apMsg
      (fun pl => pl.payload.encModifier) deriveKeysOf (by fun_prop) (by fun_prop) hDeriveKeys
      hUnwrap).optionMapWithInput (by fun_prop)
  refine (isPPTOn_saePk_fpCollision_aux fam ctxSTA.ssid staMsgOf provision unwrap E hprov
    hSec hFpBits hFpHash hStaMsg hUnwrap' hE).congr fun p => ?_
  simp only [saePkEvilTwinToFpCollision, unwrap, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  cases bitsToBytesBE? keys.1 with
  | none => rfl
  | some kAp =>
    dsimp only
    simp only [pmf_norm]
    refine congrArg _ (funext fun modifier => congrArg _ (funext fun out => ?_))
    rcases deriveKeysOf _ out.1.apMsg with _ | ⟨_, kek⟩
    · rfl
    · simp only [Option.bind_some]
      cases fam.modWrap.unwrap kek out.1.payload.encModifier <;> rfl

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Uniform strict `IsPPTOn` certificate for `saePkPlusEvilTwinToFpCollision`, derived from
component-level polynomial-time `(fam.sec, fam.fpBits, fam.fpHash)`, `staMsgOf`, `deriveKeysOf`,
and uniform `(kek, ct) ↦ fam.bundleWrap.unwrap kek ct`. -/
theorem isPPTOn_saePkPlusEvilTwinToFpCollision {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    {E : SAEPKPlusEvilTwinForger Param q bConfirm G}
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hStaMsg : ComputableInPolyTime staMsgOf encBits (encCommitMsg encZ encG))
    (hDeriveKeys : ComputableInPolyTime (fun x : List Bool × CommitMsg q G => deriveKeysOf x.1 x.2)
      (encProd encBits (encCommitMsg encZ encG)) (encSAEPKDerivedKeys bKck bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.bundleWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encSAEPKBundle))
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG)
      (encSAEPKPlusEvilTwinOutput encZ encG) E) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => saePkPlusEvilTwinToFpCollision fam ctxSTA staMsgOf deriveKeysOf provision E
        p.1 p.2) := by
  let unwrap (fp : List Bool) (pl : SAEPKPlusEvilTwinOutput q bConfirm G) : Option SAEPKBundle :=
    (deriveKeysOf fp pl.apMsg).bind fun keys => fam.bundleWrap.unwrap keys.2 pl.payload.encBundle
  refine (isPPTOn_saePk_fpCollision_aux fam ctxSTA.ssid staMsgOf provision unwrap E hprov
    hSec hFpBits hFpHash hStaMsg
    (computableInPolyTime_saePkUnwrap fam.bundleWrap SAEPKPlusEvilTwinOutput.apMsg
      (fun pl => pl.payload.encBundle) deriveKeysOf (by fun_prop) (by fun_prop) hDeriveKeys
      hUnwrap) hE).congr fun p => ?_
  simp only [saePkPlusEvilTwinToFpCollision, unwrap, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  cases bitsToBytesBE? keys.1 with
  | none => rfl
  | some kAp =>
    dsimp only
    simp only [pmf_norm]
    refine congrArg _ (funext fun modifier => congrArg _ (funext fun out => ?_))
    rcases deriveKeysOf _ out.1.apMsg with _ | ⟨_, kek⟩
    · rfl
    · simp only [Option.bind_some]
      cases fam.bundleWrap.unwrap kek out.1.payload.encBundle <;> rfl

private noncomputable def saePkEvilTwinJoint {Param Output : Type}
    (fam : SAEPKHashFamily Param bKek) (ssid : List Byte)
    (staMsgOf : List Bool → CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKEvilTwinInput Param q G → FunctionOracleComp Unit Output) (n : ℕ) :
    PMF (Param × (List Bool × List Bool) ×
      Option (List Byte × List Byte × Output × List (List Bool))) :=
  (ProbComp.eval (fam.setup n)).bind fun d =>
    (ProbComp.eval (fam.sigScheme.keyGen n)).bind fun k => (bitsToBytesBE? k.1).elim
      (PMF.pure (d, k, none)) fun kAp => (ProbComp.eval (provision n d kAp)).bind fun m =>
        let fp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid m kAp
        (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
          (fun j => StateT.lift (ProbComp.unifFin j)) (fam.sigScheme.signingOracle k.2))
          (E ⟨n, d, k.1, m, fp, staMsgOf fp⟩)).run [])).map fun out => (d, k, some (kAp, m, out))

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem saePk_evilTwin_bind_eq {Param Output Plain Result : Type}
    (fam : SAEPKHashFamily Param bKek) (ssid : List Byte)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (getApMsg : Output → CommitMsg q G) (unwrapAt : BitString bKek → Output → Option Plain)
    (E : SAEPKEvilTwinInput Param q G → FunctionOracleComp Unit Output)
    (dflt : Result)
    (res : Param → List Byte → List Byte → Output × List (List Bool) →
      BitString bKck × BitString bKek → Plain → Result)
    (evalRes : Param → Result → Bool) (hdflt : ∀ d, evalRes d dflt = false) (n : ℕ) :
    ((ProbComp.eval (fam.setup n)).bind fun d =>
      (ProbComp.eval (fam.sigScheme.keyGen n)).bind fun k =>
        (ProbComp.eval (match bitsToBytesBE? k.1 with
          | none => return dflt
          | some kAp => do
            let m ← provision n d kAp
            let fp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid m kAp
            let out ← (OracleComp.interpret (OracleComp.sumHandler
              (fun j => StateT.lift (ProbComp.unifFin j)) (fam.sigScheme.signingOracle k.2))
              (E ⟨n, d, k.1, m, fp, staMsgOf fp⟩)).run []
            match deriveKeysOf fp (getApMsg out.1) with
            | none => return dflt
            | some dk =>
              (unwrapAt dk.2 out.1).elim (return dflt) fun w =>
                return res d kAp m out dk w)).bind fun r => PMF.pure (evalRes d r)) =
    (saePkEvilTwinJoint fam ssid staMsgOf provision E n).bind
      fun ⟨d, _, o⟩ => PMF.pure (o.elim false fun ⟨kAp, m, out⟩ =>
        let fp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid m kAp
        (deriveKeysOf fp (getApMsg out.1)).elim false fun dk =>
          (unwrapAt dk.2 out.1).elim false fun w => evalRes d (res d kAp m out dk w)) := by
  simp only [saePkEvilTwinJoint, pmf_norm, PMF.map, Function.comp_def]
  refine congrArg _ (funext fun d => congrArg _ (funext fun k => ?_))
  cases bitsToBytesBE? k.1 <;> simp only [Option.elim, pmf_norm, hdflt]
  refine congrArg _ (funext fun m => congrArg _ (funext fun out => ?_))
  cases deriveKeysOf _ (getApMsg out.1) with
  | none => simp [pmf_norm, hdflt]
  | some dk => cases hu : unwrapAt dk.2 out.1 <;> simp [hu, pmf_norm, hdflt]

private theorem saePk_evilTwin_unforgeability_aux {Param Output Plain : Type}
    (p : DragonflyParams q G) (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hprov : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (getApMsg : Output → CommitMsg q G) (unwrapAt : BitString bKek → Output → Option Plain)
    (getMod getKAp : Output → Plain → List Byte) (getSig : Output → Plain → List Bool)
    (checkSta : Param → BitString bKck → BitString bKek → CommitMsg q G → List Bool →
      Output → Bool)
    (hcheck : ∀ d kck kek staMsg forged w expectedFp, unwrapAt kek forged = some w →
      checkSta d kck kek staMsg expectedFp forged = true →
      saePkCheckFingerprint (fam.fpHash d) (fam.sec d) (fam.fpBits d) ctxSTA.ssid
          (getMod forged w) (getKAp forged w) expectedFp = true ∧
        fam.sigScheme.verify (bytesToBitsBE (getKAp forged w))
          (saePkSigData p (getApMsg forged) staMsg (getMod forged w) (getKAp forged w)
            ctxSTA.peerMac ctxSTA.ownMac)
          (getSig forged w) = true)
    (E : SAEPKEvilTwinInput Param q G → FunctionOracleComp Unit Output) (n : ℕ) :
    let extractSig (fp : List Bool) (staMsg : CommitMsg q G) (forged : Output) :
        List Bool × List Bool :=
      match deriveKeysOf fp (getApMsg forged) with
      | none => ([], [])
      | some dk =>
        (unwrapAt dk.2 forged).elim ([], []) fun w =>
          (saePkSigData p (getApMsg forged) staMsg (getMod forged w) (getKAp forged w)
            ctxSTA.peerMac ctxSTA.ownMac, getSig forged w)
    let winGame : Experiment := do
      let d ← fam.setup n
      let keys ← fam.sigScheme.keyGen n
      match bitsToBytesBE? keys.1 with
      | none => return false
      | some kAp =>
        let modifier ← provision n d kAp
        let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
          ctxSTA.ssid modifier kAp
        let staMsg := staMsgOf expectedFp
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (fam.sigScheme.signingOracle keys.2))
          (E ⟨n, d, keys.1, modifier, expectedFp, staMsg⟩)).run []
        match deriveKeysOf expectedFp (getApMsg out.1) with
        | none => return false
        | some dk =>
          (unwrapAt dk.2 out.1).elim (return false) fun w =>
            let sigMsg := saePkSigData p (getApMsg out.1) staMsg (getMod out.1 w) (getKAp out.1 w)
              ctxSTA.peerMac ctxSTA.ownMac
            return !out.2.contains sigMsg && checkSta d dk.1 dk.2 staMsg expectedFp out.1
    let sigForger : Forger := fun m pkAp => do
      let d ← ProbOracleComp.sample (fam.setup m)
      match bitsToBytesBE? pkAp with
      | none => return ([], [])
      | some kAp =>
        let modifier ← ProbOracleComp.sample (provision m d kAp)
        let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
          ctxSTA.ssid modifier kAp
        let staMsg := staMsgOf expectedFp
        let forged ← E ⟨m, d, pkAp, modifier, expectedFp, staMsg⟩
        return extractSig expectedFp staMsg forged
    let colFinder : CollisionFinderFor Param := fun m d => do
      let keys ← fam.sigScheme.keyGen m
      match bitsToBytesBE? keys.1 with
      | none => return ([], [])
      | some kAp =>
        let modifier ← provision m d kAp
        let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
          ctxSTA.ssid modifier kAp
        let staMsg := staMsgOf expectedFp
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (fam.sigScheme.signingOracle keys.2))
          (E ⟨m, d, keys.1, modifier, expectedFp, staMsg⟩)).run []
        match deriveKeysOf expectedFp (getApMsg out.1) with
        | none => return ([], [])
        | some dk =>
          (unwrapAt dk.2 out.1).elim (return ([], [])) fun w =>
            return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
              bytesToBitsBE (lvCat [ctxSTA.ssid, getMod out.1 w, getKAp out.1 w]))
    Experiment.succProbability winGame ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame sigForger n) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput colFinder n) := by
  intro extractSig winGame sigForger colFinder
  let fpOf d m kAp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ctxSTA.ssid m kAp
  let sm fp o w :=
    saePkSigData p (getApMsg o) (staMsgOf fp) (getMod o w) (getKAp o w) ctxSTA.peerMac ctxSTA.ownMac
  let ok d kAp m (out : Output × List (List Bool)) (dk : BitString bKck × BitString bKek) w :=
    let fp := fpOf d m kAp
    !out.2.contains (sm fp out.1 w) && checkSta d dk.1 dk.2 (staMsgOf fp) fp out.1
  let isCol d (pair : List Bool × List Bool) := isCollisionFor
    (fun d' => saePkFullFpBitHash (fam.fpHash d') (fam.sec d') (fam.fpBits d'))
    saePkValidFpInput n d pair.1 pair.2
  have hle := Game.succProbability_bind_pure_le_add
    (saePkEvilTwinJoint fam ctxSTA.ssid staMsgOf provision E n)
    (f := fun ⟨d, _, o⟩ => o.elim false fun ⟨kAp, m, out⟩ =>
      (deriveKeysOf (fpOf d m kAp) (getApMsg out.1)).elim false fun dk =>
        (unwrapAt dk.2 out.1).elim false fun w => ok d kAp m out dk w)
    (g₁ := fun ⟨d, k, o⟩ => o.elim (fam.sigScheme.verify k.1 [] []) fun ⟨kAp, m, out⟩ =>
      let ex := extractSig (fpOf d m kAp) (staMsgOf (fpOf d m kAp)) out.1
      !(out.2.contains ex.1) && fam.sigScheme.verify k.1 ex.1 ex.2)
    (g₂ := fun ⟨d, _, o⟩ => o.elim false fun ⟨kAp, m, out⟩ =>
      (deriveKeysOf (fpOf d m kAp) (getApMsg out.1)).elim false fun dk =>
        (unwrapAt dk.2 out.1).elim false fun w => isCol d (bytesToBitsBE (lvCat [ctxSTA.ssid, m,
          kAp]), bytesToBitsBE (lvCat [ctxSTA.ssid, getMod out.1 w, getKAp out.1 w])))
    fun ⟨d, keys, opt⟩ hsupp hwin => by
      rcases opt with _ | ⟨kAp, m, out⟩
      · simp at hwin
      rcases hdk : deriveKeysOf (fpOf d m kAp) (getApMsg out.1) with _ | dk
      · simp [hdk] at hwin
      rcases hunw : unwrapAt dk.2 out.1 with _ | w
      · simp [hdk, hunw] at hwin
      simp only [Option.elim, ok, hdk, hunw, Bool.and_eq_true] at hwin
      dsimp only [saePkEvilTwinJoint] at hsupp
      supp_cases hsupp with ⟨d', hd', keys', hkeys', hrest⟩
      rcases hdec : bitsToBytesBE? keys'.1 with _ | kAp'
      · simp [hdec, Option.elim, Prod.mk.injEq] at hrest
      simp only [hdec, Option.elim] at hrest
      supp_cases hrest with ⟨mod', hmod', out', _, rfl, rfl, rfl, rfl, rfl⟩
      have hc := hcheck d' dk.1 dk.2 (staMsgOf (fpOf d' m kAp)) out.1 w _ hunw hwin.2
      simpa only [Option.elim, extractSig, isCol, hdk, hunw] using
        saePk_evilTwin_cases fam ctxSTA.ssid m keys'.1 (sm (fpOf d' m kAp) out.1 w)
          (getSig out.1 w) out.2 kAp (getMod out.1 w) (getKAp out.1 w) n d' hdec hwin.1
          (hprov n d' hd' keys' hkeys' kAp hdec m hmod') hc.1 hc.2
  simp only [Experiment.succProbability]
  convert hle using 3
  · simpa only [winGame, ok, sm, fpOf, pmf_norm, PMF.map, Function.comp_def] using
      saePk_evilTwin_bind_eq fam ctxSTA.ssid staMsgOf deriveKeysOf provision getApMsg unwrapAt E
        false ok (fun _ b => b) (fun _ => rfl) n
  · simp only [WordSignatureScheme.eufCmaGame, sigForger, saePkEvilTwinJoint, fpOf, pmf_norm,
      PMF.map, Function.comp_def, eval_interpret_sample_bind]
    pmf_swap
    rename_i d k
    cases bitsToBytesBE? k.1 <;>
      (simp only [Option.elim, eval_interpret_sample_bind]
       simp [pmf_norm, PMF.map, Function.comp_def])
  · simpa only [collisionGameFor, Game.withSetup, collisionExperiment, colFinder,
      isCol, fpOf, pmf_norm, PMF.map, Function.comp_def] using
      saePk_evilTwin_bind_eq fam ctxSTA.ssid staMsgOf deriveKeysOf provision getApMsg unwrapAt E
        ([], []) (fun _ kAp m out _ w => (bytesToBitsBE (lvCat [ctxSTA.ssid, m, kAp]),
          bytesToBitsBE (lvCat [ctxSTA.ssid, getMod out.1 w, getKAp out.1 w])))
        isCol (fun d => isCollisionFor_self _ _ n d []) n

/-- Concrete pointwise reduction lemma for `saePkEvilTwinGame`: under honest post-keyGen
proof-of-work provisioning `hprov`, the evil-twin success probability is bounded by the EUF-CMA
forgery probability of `saePkEvilTwinToSigForger` plus the full-prefix byte-aligned collision
probability of `saePkEvilTwinToFpCollision`. See `saepk_evilTwin_unforgeable` for the asymptotic
headline theorem. -/
theorem succProbability_saePkEvilTwinGame_le {Param : Type} (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (fam : SAEPKHashFamily Param bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hprov : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (E : SAEPKEvilTwinForger Param q bConfirm G) (n : ℕ) :
    Experiment.succProbability (saePkEvilTwinGame p ks fam variant ctxSTA staMsgOf deriveKeysOf
        provision E n) ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger p fam ctxSTA staMsgOf deriveKeysOf provision E) n) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkEvilTwinToFpCollision fam ctxSTA staMsgOf deriveKeysOf provision E) n) := by
  delta saePkEvilTwinGame saePkEvilTwinToSigForger saePkEvilTwinToFpCollision
  delta saePkExtractSig
  simpa only using
    saePk_evilTwin_unforgeability_aux p fam ctxSTA staMsgOf deriveKeysOf provision hprov
      SAEPKEvilTwinOutput.apMsg
      (fun kek forged => fam.modWrap.unwrap kek forged.payload.encModifier)
      (fun _ m' => m') (fun forged _ => forged.payload.kAp) (fun forged _ => forged.payload.keyAuth)
      (fun d kck kek staMsg fp forged => saePkStaVerify p ks (fam.configAt d) variant ctxSTA kck
        kek forged.scAP staMsg forged.apMsg fp forged.payload)
      (fun d kck kek staMsg forged m' fp hm' hsta => by
        simp only [saePkStaVerify, SAEPKHashFamily.configAt, hm'] at hsta
        grind)
      E n

/-- Concrete pointwise reduction lemma for `saePkPlusEvilTwinGame`: under honest post-keyGen
proof-of-work provisioning `hprov`, the evil-twin success probability is bounded by the EUF-CMA
forgery probability of `saePkPlusEvilTwinToSigForger` plus the full-prefix byte-aligned collision
probability of `saePkPlusEvilTwinToFpCollision`. See `saepkPlus_evilTwin_unforgeable` for the
asymptotic headline theorem. -/
theorem succProbability_saePkPlusEvilTwinGame_le {Param : Type} (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (fam : SAEPKHashFamily Param bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hprov : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G) (n : ℕ) :
    Experiment.succProbability (saePkPlusEvilTwinGame p ks fam variant ctxSTA staMsgOf deriveKeysOf
        provision E n) ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkPlusEvilTwinToSigForger p fam ctxSTA staMsgOf deriveKeysOf provision E) n) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkPlusEvilTwinToFpCollision fam ctxSTA staMsgOf deriveKeysOf provision E) n) := by
  delta saePkPlusEvilTwinGame saePkPlusEvilTwinToSigForger saePkPlusEvilTwinToFpCollision
  delta saePkPlusExtractSig
  simpa only using
    saePk_evilTwin_unforgeability_aux p fam ctxSTA staMsgOf deriveKeysOf provision hprov
      SAEPKPlusEvilTwinOutput.apMsg
      (fun kek forged => fam.bundleWrap.unwrap kek forged.payload.encBundle)
      (fun _ b => b.modifier) (fun _ b => b.kAp) (fun _ b => b.keyAuth)
      (fun d kck kek staMsg fp forged => saePkPlusStaVerify p ks (fam.configAt d) variant ctxSTA
        kck kek forged.scAP staMsg forged.apMsg fp forged.payload)
      (fun d kck kek staMsg forged b fp hb hsta => by
        simp only [saePkPlusStaVerify, SAEPKHashFamily.configAt, hb] at hsta
        grind)
      E n

/-- **Asymptotic Evil-Twin Unforgeability of Standard WPA3 SAE-PK (EUF-CMA + Full-Prefix
Collision Resistance):** over a keyed setup-parameterized `SAEPKHashFamily` with PPT setup, PPT
honest proof-of-work modifier provisioning (`SAEPKProvisionValid`), uniform polynomial-time
`(fam.sec, fam.fpBits, fam.fpHash)`, polynomial-time `expectedFp`-dependent victim STA commit
`staMsgOf` and session-key derivation `deriveKeysOf`, uniform polynomial-time
`(kek, ct) ↦ fam.modWrap.unwrap kek ct` and `p.encode`, `WordSignatureScheme.EUFCMA`, and
`CollisionResistantForOn` on byte-aligned full `8 * sec d + fpBits d` fingerprints
(`saePkFullFpBitHash` / `saePkValidFpInput`), every oracle-PPT adaptive evil-twin adversary `E`
receiving `SAEPKEvilTwinInput` succeeds in `saePkEvilTwinGame` with negligible probability. -/
theorem saepk_evilTwin_unforgeable [NeZero q] {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (fam : SAEPKHashFamily Param bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hEuf : fam.sigScheme.EUFCMA)
    (hCR : CollisionResistantForOn encParam (fun n => ProbComp.eval (fam.setup n))
      (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)) saePkValidFpInput)
    (hprovValid : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprovPPT : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hStaMsg : ComputableInPolyTime staMsgOf encBits (encCommitMsg encZ encG))
    (hDeriveKeys : ComputableInPolyTime (fun x : List Bool × CommitMsg q G => deriveKeysOf x.1 x.2)
      (encProd encBits (encCommitMsg encZ encG)) (encSAEPKDerivedKeys bKck bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.modWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encByteList))
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (E : SAEPKEvilTwinForger Param q bConfirm G)
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG)
      (encSAEPKEvilTwinOutput encZ encG) E) :
    Negligible (fun n => Experiment.succProbability
      (saePkEvilTwinGame p ks fam variant ctxSTA staMsgOf deriveKeysOf provision E n)) := by
  have _ := hEuf.negligible _
    (isOraclePPT_saePkEvilTwinToSigForger p fam ctxSTA staMsgOf deriveKeysOf provision hsetup
      hprovPPT hSec hFpBits hFpHash hStaMsg hDeriveKeys hUnwrap hEncodeG hE)
  have _ := hCR.negligible _
    (isPPTOn_saePkEvilTwinToFpCollision fam ctxSTA staMsgOf deriveKeysOf provision hprovPPT
      hSec hFpBits hFpHash hStaMsg hDeriveKeys hUnwrap hE)
  negligible using fun n =>
    succProbability_saePkEvilTwinGame_le p ks fam variant ctxSTA staMsgOf deriveKeysOf provision
      hprovValid E n

/-- **Asymptotic Evil-Twin Unforgeability of Hardened `SAE-PK+` (EUF-CMA + Full-Prefix Collision
Resistance):** under the same setup-parameterized `EUFCMA` and full-prefix byte-aligned
`CollisionResistantForOn` assumptions with uniform polynomial-time
`(fam.sec, fam.fpBits, fam.fpHash)`, polynomial-time `expectedFp`-dependent `staMsgOf` and
`deriveKeysOf`, uniform polynomial-time `(kek, ct) ↦ fam.bundleWrap.unwrap kek ct`, and
`p.encode`, every oracle-PPT adaptive evil-twin adversary `E` succeeds in `saePkPlusEvilTwinGame`
with negligible probability. -/
theorem saepkPlus_evilTwin_unforgeable [NeZero q] {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (fam : SAEPKHashFamily Param bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (staMsgOf : List Bool → CommitMsg q G)
    (deriveKeysOf : List Bool → CommitMsg q G → Option (BitString bKck × BitString bKek))
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hEuf : fam.sigScheme.EUFCMA)
    (hCR : CollisionResistantForOn encParam (fun n => ProbComp.eval (fam.setup n))
      (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)) saePkValidFpInput)
    (hprovValid : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprovPPT : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hStaMsg : ComputableInPolyTime staMsgOf encBits (encCommitMsg encZ encG))
    (hDeriveKeys : ComputableInPolyTime (fun x : List Bool × CommitMsg q G => deriveKeysOf x.1 x.2)
      (encProd encBits (encCommitMsg encZ encG)) (encSAEPKDerivedKeys bKck bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.bundleWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encSAEPKBundle))
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G)
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG)
      (encSAEPKPlusEvilTwinOutput encZ encG) E) :
    Negligible (fun n => Experiment.succProbability
      (saePkPlusEvilTwinGame p ks fam variant ctxSTA staMsgOf deriveKeysOf provision E n)) := by
  have _ := hEuf.negligible _
    (isOraclePPT_saePkPlusEvilTwinToSigForger p fam ctxSTA staMsgOf deriveKeysOf provision hsetup
      hprovPPT hSec hFpBits hFpHash hStaMsg hDeriveKeys hUnwrap hEncodeG hE)
  have _ := hCR.negligible _
    (isPPTOn_saePkPlusEvilTwinToFpCollision fam ctxSTA staMsgOf deriveKeysOf provision hprovPPT
      hSec hFpBits hFpHash hStaMsg hDeriveKeys hUnwrap hE)
  negligible using fun n =>
    succProbability_saePkPlusEvilTwinGame_le p ks fam variant ctxSTA staMsgOf deriveKeysOf provision
      hprovValid E n

/-- **Canonical Victim-STA Specialization of Standard WPA3 SAE-PK Evil-Twin Unforgeability:**
instantiates `saepk_evilTwin_unforgeable` with `expectedFp`-derived PWE `pweOfFp expectedFp`,
victim commit `staMsg := commit (pweOfFp expectedFp) secSTA`, and
`deriveKeys := saePkDeriveSessionKeys p ks variant ctxSTA (pweOfFp expectedFp) secSTA`
(`processCommitGroup` + `saeDeriveKeys`) from component-level polynomial-time hash, PWE, group,
and KDF primitives. -/
theorem saepk_evilTwin_unforgeable_sta [NeZero q] [DecidableEq G] {Param : Type}
    {encParam : Param ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (fam : SAEPKHashFamily Param bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (pweOfFp : List Bool → G) (secSTA : CommitSecrets q)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hEuf : fam.sigScheme.EUFCMA)
    (hCR : CollisionResistantForOn encParam (fun n => ProbComp.eval (fam.setup n))
      (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)) saePkValidFpInput)
    (hprovValid : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprovPPT : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hpweOfFp : ComputableInPolyTime pweOfFp encBits encG)
    (hCommit : ComputableInPolyTime (fun pwe : G => commit pwe secSTA)
      encG (encCommitMsg encZ encG))
    (hDeriveShared : ComputableInPolyTime
      (fun x : G × CommitMsg q G => deriveSharedGroup x.1 secSTA.rand x.2)
      (encProd encG (encCommitMsg encZ encG)) encG)
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hEncodeShared : ComputableInPolyTime p.encodeShared encG encByteList)
    (hKdf : ComputableInPolyTime (fun y : List Byte × List Byte => ks.kdfSAEPK y.1 y.2)
      (encProd encByteList encByteList) (encSAEPKKdfOutput bKck bPmk bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.modWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encByteList))
    (E : SAEPKEvilTwinForger Param q bConfirm G)
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG)
      (encSAEPKEvilTwinOutput encZ encG) E) :
    Negligible (fun n => Experiment.succProbability
      (saePkEvilTwinGame p ks fam variant ctxSTA (fun fp => commit (pweOfFp fp) secSTA)
        (fun fp => saePkDeriveSessionKeys p ks variant ctxSTA (pweOfFp fp) secSTA)
        provision E n)) :=
  saepk_evilTwin_unforgeable p ks fam variant ctxSTA (fun fp => commit (pweOfFp fp) secSTA)
    (fun fp => saePkDeriveSessionKeys p ks variant ctxSTA (pweOfFp fp) secSTA) provision hEuf hCR
    hprovValid hsetup hprovPPT hSec hFpBits hFpHash (hCommit.comp hpweOfFp)
    ((computableInPolyTime_saePkDeriveSessionKeys p ks variant ctxSTA secSTA hCommit hDeriveShared
      hEncodeG hEncodeShared hKdf).comp ((hpweOfFp.comp (by fun_prop)).prod (by fun_prop)))
    hUnwrap hEncodeG E hE

/-- **Canonical Victim-STA Specialization of Hardened `SAE-PK+` Evil-Twin Unforgeability:**
instantiates `saepkPlus_evilTwin_unforgeable` with `expectedFp`-derived PWE `pweOfFp expectedFp`,
victim commit `staMsg := commit (pweOfFp expectedFp) secSTA`, and
`deriveKeys := saePkDeriveSessionKeys p ks variant ctxSTA (pweOfFp expectedFp) secSTA`
(`processCommitGroup` + `saeDeriveKeys`) from component-level polynomial-time hash, PWE, group,
and KDF primitives. -/
theorem saepkPlus_evilTwin_unforgeable_sta [NeZero q] [DecidableEq G] {Param : Type}
    {encParam : Param ↪ List Bool} {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (fam : SAEPKHashFamily Param bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (pweOfFp : List Bool → G) (secSTA : CommitSecrets q)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hEuf : fam.sigScheme.EUFCMA)
    (hCR : CollisionResistantForOn encParam (fun n => ProbComp.eval (fam.setup n))
      (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)) saePkValidFpInput)
    (hprovValid : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprovPPT : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hSec : ComputableInPolyTime fam.sec encParam encUnary)
    (hFpBits : ComputableInPolyTime fam.fpBits encParam encUnary)
    (hFpHash : ComputableInPolyTime (fun x : Param × List Byte => fam.fpHash x.1 x.2)
      (encProd encParam encByteList) encBits)
    (hpweOfFp : ComputableInPolyTime pweOfFp encBits encG)
    (hCommit : ComputableInPolyTime (fun pwe : G => commit pwe secSTA)
      encG (encCommitMsg encZ encG))
    (hDeriveShared : ComputableInPolyTime
      (fun x : G × CommitMsg q G => deriveSharedGroup x.1 secSTA.rand x.2)
      (encProd encG (encCommitMsg encZ encG)) encG)
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hEncodeShared : ComputableInPolyTime p.encodeShared encG encByteList)
    (hKdf : ComputableInPolyTime (fun y : List Byte × List Byte => ks.kdfSAEPK y.1 y.2)
      (encProd encByteList encByteList) (encSAEPKKdfOutput bKck bPmk bKek))
    (hUnwrap : ComputableInPolyTime
      (fun x : BitString bKek × List Byte => fam.bundleWrap.unwrap x.1 x.2)
      (encProd (encBitString bKek) encByteList) (encSilentOption encSAEPKBundle))
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G)
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam encZ encG)
      (encSAEPKPlusEvilTwinOutput encZ encG) E) :
    Negligible (fun n => Experiment.succProbability
      (saePkPlusEvilTwinGame p ks fam variant ctxSTA (fun fp => commit (pweOfFp fp) secSTA)
        (fun fp => saePkDeriveSessionKeys p ks variant ctxSTA (pweOfFp fp) secSTA)
        provision E n)) :=
  saepkPlus_evilTwin_unforgeable p ks fam variant ctxSTA (fun fp => commit (pweOfFp fp) secSTA)
    (fun fp => saePkDeriveSessionKeys p ks variant ctxSTA (pweOfFp fp) secSTA) provision hEuf hCR
    hprovValid hsetup hprovPPT hSec hFpBits hFpHash (hCommit.comp hpweOfFp)
    ((computableInPolyTime_saePkDeriveSessionKeys p ks variant ctxSTA secSTA hCommit hDeriveShared
      hEncodeG hEncodeShared hKdf).comp ((hpweOfFp.comp (by fun_prop)).prod (by fun_prop)))
    hUnwrap hEncodeG E hE

/-- Lazy-ROM SAE-PK fingerprint target game: given `sec` leading zero bytes and a target
`fpBits`-bit fingerprint `expectedFp`, an attacker `F` makes at most `qMax` queries to a `w`-bit
random oracle and outputs a candidate preimage `x* : List Bool`; the game checks whether the RO
digest of `x*` passes `saePkCheckFingerprint`. -/
noncomputable def saePkRomFpTargetGame (w sec fpBits : ℕ) (expectedFp : BitString fpBits)
    (F : FunctionOracleComp Unit (List Bool)) : Game :=
  (ProbOracleComp.runWith (roDistHandler w) F []).bind fun (xStar, cache) =>
    ((roDistHandler w ((), xStar)).run cache).map fun (raw, _) =>
      saePkCheckFingerprint (fun _ => raw) sec fpBits [] [] [] (List.ofFn expectedFp)

private theorem ofList_eq_append_of_saePkCheckFingerprint {sec fpBits : ℕ}
    (expectedFp : BitString fpBits) (raw : List Bool)
    (hcheck : saePkCheckFingerprint (fun _ => raw) sec fpBits [] [] []
      (List.ofFn expectedFp) = true) :
    BitString.ofList (8 * sec + fpBits) raw =
      Fin.append (fun _ : Fin (8 * sec) => false) expectedFp := by
  obtain ⟨hlen, hfp⟩ := (saePkCheckFingerprint_eq_true_iff ..).mp hcheck
  simp only [saePkFingerprint] at hfp
  funext i
  have hiRaw : i.val < raw.length := lt_of_lt_of_le i.isLt hlen
  have hget := congrArg (fun l => l[i.val]?) hfp
  rw [List.getElem?_take_of_lt i.isLt, List.getElem?_eq_getElem hiRaw] at hget
  simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiRaw,
    Option.getD_some]
  by_cases hi : i.val < 8 * sec
  · have hidx : Fin.castAdd fpBits (⟨i.val, hi⟩ : Fin (8 * sec)) = i := Fin.ext rfl
    have hrhs : Fin.append (fun _ : Fin (8 * sec) => false) expectedFp i = false := by
      simpa only [hidx] using
        (Fin.append_left (fun _ : Fin (8 * sec) => false) expectedFp ⟨i.val, hi⟩)
    rw [hrhs]
    have hlt : i.val < (List.replicate (8 * sec) false).length := by simp [hi]
    simpa only [List.getElem?_append_left hlt, List.getElem?_replicate, hi, ↓reduceIte,
      Option.some.injEq] using hget
  · have hi' : i.val - 8 * sec < fpBits := by omega
    have hidx : Fin.natAdd (8 * sec) (⟨i.val - 8 * sec, hi'⟩ : Fin fpBits) = i :=
      Fin.ext (by dsimp [Fin.natAdd]; omega)
    have hrhs : Fin.append (fun _ : Fin (8 * sec) => false) expectedFp i =
        expectedFp ⟨i.val - 8 * sec, hi'⟩ := by
      simpa only [hidx] using
        (Fin.append_right (fun _ : Fin (8 * sec) => false) expectedFp ⟨i.val - 8 * sec, hi'⟩)
    rw [hrhs]
    have hge : (List.replicate (8 * sec) false).length ≤ i.val := by
      rw [List.length_replicate]; omega
    rw [List.getElem?_append_right hge, List.length_replicate, List.getElem?_ofFn] at hget
    simpa only [hi', ↓reduceDIte, Option.some.injEq] using hget

/-- **Standalone Lazy-ROM SAE-PK Proof-of-Work First-Preimage Target Bound:** starting from an
empty RO cache (not composed with `saePkEvilTwinGame`), finding any input whose `w`-bit RO digest
has `8 * sec` leading zero bits followed by `expectedFp` in at most `qMax` RO queries succeeds with
probability at most `(qMax + 1) / 2 ^ (8 * sec + fpBits)`. Holds unconditionally for all `w` (when
`w < 8 * sec + fpBits`, every `w`-bit RO digest fails `saePkCheckFingerprint`, giving probability
`0`). -/
theorem saepk_rom_fp_target_le {w sec fpBits : ℕ}
    (expectedFp : BitString fpBits) (F : FunctionOracleComp Unit (List Bool))
    {qMax : ℕ} (hQ : F.IsQueryBounded qMax) :
    Game.succProbability (saePkRomFpTargetGame w sec fpBits expectedFp F) ≤
      ((qMax + 1 : ℕ) : ℝ≥0) / (2 ^ (8 * sec + fpBits) : ℝ≥0) := by
  by_cases hw : 8 * sec + fpBits ≤ w
  · let target : BitString (8 * sec + fpBits) :=
      Fin.append (fun _ : Fin (8 * sec) => false) expectedFp
    refine ENNReal.coe_le_coe.mp ?_
    rw [Game.coe_succProbability_ennreal, coe_nat_div_pow_eq_mul_inv]
    have hmono : saePkRomFpTargetGame w sec fpBits expectedFp F true ≤
        ((ProbOracleComp.runWith (roDistHandler w) F []).bind fun (xStar, cache) =>
          ((roDistHandler w ((), xStar)).run cache).map fun (raw, _) =>
            decide (BitString.ofList (8 * sec + fpBits) raw = target)) true := by
      refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨xStar, cache⟩ _ => ?_
      simp only [PMF.map_apply]
      refine tsum_le_tsum fun ⟨raw, _⟩ => ?_
      by_cases h1 : saePkCheckFingerprint (fun _ => raw) sec fpBits [] [] []
          (List.ofFn expectedFp) = true
      · have h2 := ofList_eq_append_of_saePkCheckFingerprint expectedFp raw h1
        simp [h1, target, h2]
      · simp [h1]
    exact hmono.trans (ro_prefix_target_search_le w (8 * sec + fpBits) hw target hQ [] (by simp))
  · have hstep : ∀ (q : Unit × List Bool) (c : List (List Bool × List Bool)),
        (∀ e ∈ c, e.2.length = w) → ∀ a c', (a, c') ∈ (roDistHandler w q c).support →
        a.length = w ∧ ∀ e ∈ c', e.2.length = w := by
      intro ⟨⟨⟩, x⟩ c hc a c' hmem
      dsimp only [roDistHandler, StateT.run] at hmem
      cases hlk : c.lookup x with
      | some v =>
        rw [Cslib.memoize_of_some _ _ _ v hlk] at hmem
        supp_cases hmem with ⟨rfl, rfl⟩
        exact ⟨hc (x, a) (List.mem_of_lookup_eq_some hlk), hc⟩
      | none =>
        rw [Cslib.memoize_of_none _ _ _ hlk] at hmem
        supp_cases hmem with ⟨v, hv, rfl, rfl⟩
        simp only [BitString.uniformList, PMF.mem_support_map_iff] at hv
        rcases hv with ⟨bs, _, rfl⟩
        exact ⟨List.length_ofFn, fun e he =>
          (List.mem_cons.mp he).elim (fun h => h ▸ List.length_ofFn) (hc e)⟩
    have hzero : saePkRomFpTargetGame w sec fpBits expectedFp F true = 0 := by
      by_contra hne
      have hmem : true ∈ (saePkRomFpTargetGame w sec fpBits expectedFp F).support :=
        (PMF.mem_support_iff _ _).mpr hne
      dsimp only [saePkRomFpTargetGame] at hmem
      supp_cases hmem with ⟨⟨xStar, cache⟩, hrun, ⟨raw, c'⟩, hq, hcheck⟩
      have hinv := ProbOracleComp.runWith_invariant (roDistHandler w)
        (fun c => ∀ e ∈ c, e.2.length = w) (fun q c hc a c' hm => (hstep q c hc a c' hm).2)
        F [] (by simp) xStar cache hrun
      have hraw := (hstep ((), xStar) cache hinv raw c' hq).1
      have hge := ((saePkCheckFingerprint_eq_true_iff ..).mp hcheck).1
      dsimp only at hge
      omega
    have hsucc : Game.succProbability (saePkRomFpTargetGame w sec fpBits expectedFp F) = 0 :=
      ENNReal.coe_injective (by rw [Game.coe_succProbability_ennreal, hzero]; rfl)
    rw [hsucc]
    exact zero_le

end SAEPKEvilTwin

/-! ### Section 2: Standard SAE-PK Plaintext-`KeyAuth` Offline Modifier-Dictionary Vulnerability -/

section SAEPKOfflineAttack

variable {q bKck bPmk bKek bConfirm : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- **0-Online-Query Offline Modifier Test Against Standard SAE-PK:** using ONLY the public
plaintext fields `(staMsg, apMsg, payload.kAp, payload.keyAuth)` captured from a single passive
SAE-PK handshake (zero knowledge of `KCK`, `KEK`, `PMK`, or `skAp`), tests whether `candModifier`
is the AP's secret modifier by verifying `payload.keyAuth`. -/
def saePkOfflineModifierTest (p : DragonflyParams q G) (cfg : SAEPKConfig bKek)
    (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (payload : SAEPKConfirmPayload bConfirm) (candModifier : List Byte) : Bool :=
  cfg.sigScheme.verify (bytesToBitsBE payload.kAp)
    (saePkSigData p apMsg staMsg candModifier payload.kAp ctxSTA.peerMac ctxSTA.ownMac)
    payload.keyAuth

/-- **Completeness of the SAE-PK Offline Modifier Oracle:** on every valid AP key pair and every
confirm payload emitted by honest `saePkApConfirm`, `saePkOfflineModifierTest` returns `true` on
the true `modifier` with probability `1` (giving an offline modifier-testing oracle from plaintext
`KeyAuth`, distinct from password-only PAKE dictionary attacks where `modifier` is unknown). -/
theorem saepk_offline_modifier_test_true (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (n : ℕ) (modifier kAp : List Byte) (skAp : List Bool)
    (hkey : (bytesToBitsBE kAp, skAp) ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support)
    (payload : SAEPKConfirmPayload bConfirm)
    (hmem : payload ∈ (ProbComp.eval (saePkApConfirm p ks cfg variant ctxSTA.peerCtx kck kek scAP
      apMsg staMsg modifier kAp skAp)).support) :
    saePkOfflineModifierTest p cfg ctxSTA staMsg apMsg payload modifier = true := by
  dsimp only [saePkApConfirm] at hmem
  supp_cases hmem with ⟨sig, hsig, rfl⟩
  exact cfg.sigScheme.verify_sign n (bytesToBitsBE kAp) skAp hkey
    (saePkSigData p apMsg staMsg modifier kAp ctxSTA.peerMac ctxSTA.ownMac) sig hsig

/-- Uniform strict `IsPPTOn` efficiency certificate for standard SAE-PK AP Confirm generation
`saePkApConfirm` across all runtime inputs `(kck, kek, scAP, apMsg, staMsg, modifier, kAp, skAp)`,
derived from `cfg.sigScheme.sign_ppt` together with component-level polynomial-time `ks.confirmMac`,
`p.encode`, and `cfg.modWrap.wrap`. -/
theorem isPPTOn_saePkApConfirm [NeZero q] {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxAP : SAESessionCtx)
    (hConfirmMac : ComputableInPolyTime
      (fun y : BitString bKck × List Byte => ks.confirmMac y.1 y.2)
      (encProd (encBitString bKck) encByteList) (encBitString bConfirm))
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hWrap : ComputableInPolyTime
      (fun y : BitString bKek × List Byte => cfg.modWrap.wrap y.1 y.2)
      (encProd (encBitString bKek) encByteList) encByteList) :
    IsPPTOn (encSAEPKApConfirmInput encZ encG) (encSAEPKConfirmPayload (bConfirm := bConfirm))
      (fun x => saePkApConfirm p ks cfg variant ctxAP x.kck x.kek x.scAP x.apMsg x.staMsg
        x.modifier x.kAp x.skAp) := by
  have _ := cfg.sigScheme.sign_ppt
  have hConfirm : ComputableInPolyTime
      (fun x : SAEPKApConfirmInput q bKck bKek G =>
        saeMakeConfirm p ks variant ctxAP x.kck x.scAP x.apMsg x.staMsg)
      (encSAEPKApConfirmInput encZ encG) (encBitString bConfirm) :=
    hConfirmMac.comp ((by fun_prop : ComputableInPolyTime
      (fun x : SAEPKApConfirmInput q bKck bKek G => x.kck)
      (encSAEPKApConfirmInput encZ encG) (encBitString bKck)).prod
      (computableInPolyTime_saeConfirmInput_comp p variant ctxAP hEncodeG
        (by fun_prop) (by fun_prop) (by fun_prop)))
  have hSigData : ComputableInPolyTime
      (fun x : SAEPKApConfirmInput q bKck bKek G =>
        saePkSigData p x.apMsg x.staMsg x.modifier x.kAp ctxAP.ownMac ctxAP.peerMac)
      (encSAEPKApConfirmInput encZ encG) encBits :=
    computableInPolyTime_saePkSigData_comp p hEncodeG (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (ComputableInPolyTime.const ctxAP.ownMac)
      (ComputableInPolyTime.const ctxAP.peerMac)
  have hWrap' : ComputableInPolyTime
      (fun x : SAEPKApConfirmInput q bKck bKek G => cfg.modWrap.wrap x.kek x.modifier)
      (encSAEPKApConfirmInput encZ encG) encByteList :=
    hWrap.comp (show ComputableInPolyTime
      (fun x : SAEPKApConfirmInput q bKck bKek G => (x.kek, x.modifier))
      (encSAEPKApConfirmInput encZ encG) (encProd (encBitString bKek) encByteList) by fun_prop)
  realize_ppt [saePkApConfirm]

/-- Passive offline modifier-dictionary attacker against standard SAE-PK: scans a finite candidate
*modifier* dictionary `dict : List Dict` (mapped via `modOf : Dict → List Byte`) offline using
`saePkOfflineModifierTest` with zero online interaction. -/
def saePkOfflineDictSearch {Dict : Type} (p : DragonflyParams q G) (cfg : SAEPKConfig bKek)
    (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict)
    (payload : SAEPKConfirmPayload bConfirm) : Option Dict :=
  dict.find? fun d => saePkOfflineModifierTest p cfg ctxSTA staMsg apMsg payload (modOf d)

/-- Single-entry passive offline modifier-dictionary recovery game against standard SAE-PK for a
fixed secret entry `d`: generates fresh AP keys `(pkAp, skAp) ← cfg.sigScheme.keyGen n`, derives
`kAp`-dependent session keys `(kckOf kAp, kekOf kAp)` and Dragonfly commits
`(staMsgOf kAp, apMsgOf kAp)`, runs honest `saePkApConfirm` with `modOf d`, hands the plaintext
payload and commits to `saePkOfflineDictSearch`, and accepts iff it outputs `some d`. -/
noncomputable def saePkOfflineModifierRecoverySingleGame {Dict : Type} [DecidableEq Dict]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kckOf : List Byte → BitString bKck) (kekOf : List Byte → BitString bKek)
    (scAP : ℕ) (staMsgOf apMsgOf : List Byte → CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict) (d : Dict) (n : ℕ) : Game :=
  (ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
    match bitsToBytesBE? keys.1 with
    | none => PMF.pure false
    | some kAp =>
      let staMsg := staMsgOf kAp
      let apMsg := apMsgOf kAp
      (ProbComp.eval (saePkApConfirm p ks cfg variant ctxSTA.peerCtx (kckOf kAp) (kekOf kAp)
        scAP apMsg staMsg (modOf d) kAp keys.2)).map fun payload =>
          decide (saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict payload = some d)

/-- Passive offline modifier-dictionary recovery game against standard SAE-PK: draws a uniform
entry `d ← U(Dict)` and runs `saePkOfflineModifierRecoverySingleGame` with `(d, kAp)`-indexed
`(kckOf d, kekOf d, staMsgOf d, apMsgOf d)`. -/
noncomputable def saePkOfflineModifierRecoveryGame {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kckOf : Dict → List Byte → BitString bKck) (kekOf : Dict → List Byte → BitString bKek)
    (scAP : ℕ) (staMsgOf apMsgOf : Dict → List Byte → CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict) (n : ℕ) : Game :=
  (PMF.uniformOfFintype Dict).bind fun d =>
    saePkOfflineModifierRecoverySingleGame p ks cfg variant ctxSTA (kckOf d) (kekOf d)
      scAP (staMsgOf d) (apMsgOf d) modOf dict d n

/-- Scans `dict` for the first entry whose `saePkSigData` message verifies under `(pkAp, sig)`,
returning `(msg', sig)` on a match or `([], [])` if no entry verifies. -/
def saePkOfflineFindSig {Dict : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (kAp : List Byte) (pkAp sig : List Bool) :
    List Dict → List Bool × List Bool
  | [] => ([], [])
  | d' :: tl =>
    let msg' := saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac
    if cfg.sigScheme.verify pkAp msg' sig then (msg', sig)
    else saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf kAp pkAp sig tl

private theorem saePkOfflineFindSig_eq_find? {Dict : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (kAp : List Byte) (pkAp sig : List Bool) :
    ∀ dict : List Dict,
      saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf kAp pkAp sig dict =
        match dict.find? fun d' =>
          cfg.sigScheme.verify pkAp
            (saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac) sig with
        | some d' =>
          (saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac, sig)
        | none => ([], [])
  | [] => rfl
  | d' :: tl => by
    dsimp only [saePkOfflineFindSig, List.find?]
    cases cfg.sigScheme.verify pkAp
      (saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac) sig
    · exact saePkOfflineFindSig_eq_find? p cfg ctxSTA staMsg apMsg modOf kAp pkAp sig tl
    · rfl

/-- Explicit 1-query `WordSignatureScheme.Forger` turning a false-positive match `d' ≠ d` in
`saePkOfflineDictSearch` into an EUF-CMA forgery (making 1 signing query truncated to
`sigBound n sigMsg.length` bits and at most `dict.length` `verify` calls on `kAp`-dependent
Dragonfly commits `(staMsgOf kAp, apMsgOf kAp)`). -/
def saePkOfflineFalseMatchForger {Dict : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf apMsgOf : List Byte → CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict) (sigBound : ℕ → ℕ → ℕ) (d : Dict) : Forger :=
  fun n pkAp =>
    match bitsToBytesBE? pkAp with
    | none => pure ([], [])
    | some kAp => do
      let staMsg := staMsgOf kAp
      let apMsg := apMsgOf kAp
      let sigMsg := saePkSigData p apMsg staMsg (modOf d) kAp ctxSTA.peerMac ctxSTA.ownMac
      let sig ← List.take (sigBound n sigMsg.length) <$> ProbOracleComp.query ((), sigMsg)
      return saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf kAp pkAp sig dict

/-- `saePkOfflineFalseMatchForger` makes at most `1` signing-oracle query on every input. -/
theorem isQueryBounded_saePkOfflineFalseMatchForger {Dict : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf apMsgOf : List Byte → CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict) (sigBound : ℕ → ℕ → ℕ) (d : Dict) (n : ℕ)
    (pkAp : List Bool) :
    (saePkOfflineFalseMatchForger p cfg ctxSTA staMsgOf apMsgOf modOf dict sigBound d n
      pkAp).IsQueryBounded 1 := by
  dsimp only [saePkOfflineFalseMatchForger]
  cases bitsToBytesBE? pkAp with
  | none => exact .pure _ 1
  | some kAp =>
    dsimp only
    rw [bind_map_left]
    exact (ProbOracleComp.isCostBounded_query (fun _ => 1) _).bind fun _ => .pure _ 0

private theorem computableInPolyTime_saePkOfflineFindSig [NeZero q] {Dict : Type}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf apMsgOf : List Byte → CommitMsg q G) (modOf : Dict → List Byte)
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hSta : ComputableInPolyTime staMsgOf encByteList (encCommitMsg encZ encG))
    (hAp : ComputableInPolyTime apMsgOf encByteList (encCommitMsg encZ encG)) :
    ∀ dict : List Dict,
      ComputableInPolyTime
        (fun x : (List Bool × List Byte) × List Bool =>
          saePkOfflineFindSig p cfg ctxSTA (staMsgOf x.1.2) (apMsgOf x.1.2) modOf x.1.2 x.1.1
            x.2 dict)
        (encProd (encProd encBits encByteList) encBits) (encProd encBits encBits)
  | [] => ComputableInPolyTime.const ([], [])
  | d' :: tl => by
    have hmsg : ComputableInPolyTime
        (fun x : (List Bool × List Byte) × List Bool =>
          saePkSigData p (apMsgOf x.1.2) (staMsgOf x.1.2) (modOf d') x.1.2 ctxSTA.peerMac
            ctxSTA.ownMac)
        (encProd (encProd encBits encByteList) encBits) encBits :=
      computableInPolyTime_saePkSigData_comp p hEncodeG (hAp.comp (by fun_prop))
        (hSta.comp (by fun_prop)) (ComputableInPolyTime.const (modOf d')) (by fun_prop)
        (ComputableInPolyTime.const ctxSTA.peerMac) (ComputableInPolyTime.const ctxSTA.ownMac)
    have hcond : ComputableInPolyTime
        (fun x : (List Bool × List Byte) × List Bool =>
          cfg.sigScheme.verify x.1.1
            (saePkSigData p (apMsgOf x.1.2) (staMsgOf x.1.2) (modOf d') x.1.2 ctxSTA.peerMac
              ctxSTA.ownMac) x.2)
        (encProd (encProd encBits encByteList) encBits) encBool :=
      cfg.sigScheme.computableInPolyTime_verify_comp (by fun_prop) hmsg (by fun_prop)
    exact ComputableInPolyTime.ite' hcond (hmsg.prod (by fun_prop))
      (computableInPolyTime_saePkOfflineFindSig p cfg ctxSTA staMsgOf apMsgOf modOf hEncodeG
        hSta hAp tl)

/-- Uniform strict `IsOraclePPT` certificate for `saePkOfflineFalseMatchForger`, assuming
polynomial-time group encoding `p.encode`, polynomial-time `kAp`-indexed commit derivation
`kAp ↦ (staMsgOf kAp, apMsgOf kAp)`, and a polynomial-time signature length bound `sigBound`. -/
theorem isOraclePPT_saePkOfflineFalseMatchForger [NeZero q] {Dict : Type}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (staMsgOf apMsgOf : List Byte → CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict) (sigBound : ℕ → ℕ → ℕ) (d : Dict)
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hCommits : ComputableInPolyTime (fun kAp => (staMsgOf kAp, apMsgOf kAp))
      encByteList (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)))
    (hsigBound : ComputableInPolyTime (fun x : ℕ × ℕ => sigBound x.1 x.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT (encProd encBits encBits)
      (saePkOfflineFalseMatchForger p cfg ctxSTA staMsgOf apMsgOf modOf dict sigBound d) := by
  have hSta : ComputableInPolyTime staMsgOf encByteList (encCommitMsg encZ encG) :=
    (ComputableInPolyTime.fst _ _).comp hCommits
  have hAp : ComputableInPolyTime apMsgOf encByteList (encCommitMsg encZ encG) :=
    (ComputableInPolyTime.snd _ _).comp hCommits
  have _ : ComputableInPolyTime (fun x : ℕ × List Bool => bitsToBytesBE? x.2)
      (encProd encUnary encBits) (encSilentOption encByteList) :=
    computableInPolyTime_bitsToBytesBE?.comp (by fun_prop)
  have _ : ComputableInPolyTime
      (fun kAp : List Byte =>
        saePkSigData p (apMsgOf kAp) (staMsgOf kAp) (modOf d) kAp ctxSTA.peerMac ctxSTA.ownMac)
      encByteList encBits :=
    computableInPolyTime_saePkSigData_comp p hEncodeG hAp hSta
      (ComputableInPolyTime.const (modOf d)) (by fun_prop)
      (ComputableInPolyTime.const ctxSTA.peerMac) (ComputableInPolyTime.const ctxSTA.ownMac)
  have _ := computableInPolyTime_saePkOfflineFindSig p cfg ctxSTA staMsgOf apMsgOf modOf
    hEncodeG hSta hAp dict
  realize_ppt [saePkOfflineFalseMatchForger]

/-- **Fixed-Modifier Offline Recovery Reduction (EUF-CMA):** for a fixed secret entry `d ∈ dict`
with injective `modOf`, byte-aligned `keyGen`, and signature-length bound `sigBound`, either
`saePkOfflineDictSearch` recovers `d` or the 1-query forger `saePkOfflineFalseMatchForger` wins
`cfg.sigScheme.eufCmaGame` (`1 ≤ Pr[recover d] + Pr[eufCmaGame]`). -/
theorem saepk_offline_modifier_recovery_single_ge {Dict : Type} [NeZero q]
    [DecidableEq Dict] (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kckOf : List Byte → BitString bKck) (kekOf : List Byte → BitString bKek) (scAP : ℕ)
    (staMsgOf apMsgOf : List Byte → CommitMsg q G) (modOf : Dict → List Byte) (dict : List Dict)
    (sigBound : ℕ → ℕ → ℕ) (d : Dict) (n : ℕ)
    (hd : d ∈ dict) (hinj : Function.Injective modOf)
    (hbyteAligned : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sigScheme.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    (1 : ℝ≥0) ≤ Game.succProbability (saePkOfflineModifierRecoverySingleGame p ks cfg variant
        ctxSTA kckOf kekOf scAP staMsgOf apMsgOf modOf dict d n) +
      Experiment.succProbability (cfg.sigScheme.eufCmaGame
        (saePkOfflineFalseMatchForger p cfg ctxSTA staMsgOf apMsgOf modOf dict sigBound d) n) := by
  let sm d' kAp :=
    saePkSigData p (apMsgOf kAp) (staMsgOf kAp) (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac
  let joint := (ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
    (bitsToBytesBE? keys.1).elim (PMF.pure (keys, none)) fun kAp =>
      (ProbComp.eval (cfg.sigScheme.sign keys.2 (sm d kAp))).map fun sig => (keys, some (kAp, sig))
  let winRec : (List Bool × List Bool) × Option (List Byte × List Bool) → Bool := fun ⟨keys, opt⟩ =>
    opt.elim false fun ⟨kAp, sig⟩ =>
      decide ((dict.find? fun d' => cfg.sigScheme.verify keys.1 (sm d' kAp) sig) = some d)
  let winEuf : (List Bool × List Bool) × Option (List Byte × List Bool) → Bool := fun ⟨keys, opt⟩ =>
    opt.elim (cfg.sigScheme.verify keys.1 [] []) fun ⟨kAp, sig⟩ =>
      let (msg, s) := saePkOfflineFindSig p cfg ctxSTA (staMsgOf kAp) (apMsgOf kAp) modOf kAp
        keys.1 (List.take (sigBound n (sm d kAp).length) sig) dict
      !(msg == sm d kAp) && cfg.sigScheme.verify keys.1 msg s
  have hrec : saePkOfflineModifierRecoverySingleGame p ks cfg variant ctxSTA kckOf kekOf scAP
      staMsgOf apMsgOf modOf dict d n = joint.bind fun x => PMF.pure (winRec x) := by
    simp only [saePkOfflineModifierRecoverySingleGame, joint, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun keys => ?_)
    cases hdec : bitsToBytesBE? keys.1 with
    | none => simp [Option.elim, winRec, pmf_norm]
    | some kAp => simp only [Option.elim, saePkApConfirm, saePkOfflineDictSearch,
        saePkOfflineModifierTest, SAESessionCtx.peerCtx,
        bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec, winRec, sm, pmf_norm]
  have heuf : ProbComp.eval (cfg.sigScheme.eufCmaGame
      (saePkOfflineFalseMatchForger p cfg ctxSTA staMsgOf apMsgOf modOf dict sigBound d) n) =
      joint.bind fun x => PMF.pure (winEuf x) := by
    simp only [WordSignatureScheme.eufCmaGame, saePkOfflineFalseMatchForger, joint, pmf_norm,
      PMF.map, Function.comp_def]
    refine congrArg _ (funext fun keys => ?_)
    cases bitsToBytesBE? keys.1 with
    | none => simp [Option.elim, OracleComp.interpret_pure, StateT.run_pure, winEuf, pmf_norm]
    | some kAp =>
      simp only [Option.elim, bind_map_left, OracleComp.interpret_bind,
        ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
        StateT.run_pure, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf]
      simp only [StateT.run, SignatureScheme.signingOracleOn, ↓reduceIte, winEuf, Option.elim, sm,
        List.contains_cons, List.contains_nil, Bool.or_false, pmf_norm]
  simp only [Experiment.succProbability, hrec, heuf]
  rw [show (1 : ℝ≥0) = Game.succProbability (joint.bind fun _ => PMF.pure true) by
      simp [PMF.bind_const, Game.succProbability]]
  refine Game.succProbability_bind_pure_le_add joint fun ⟨keys, opt⟩ hsupp _ => ?_
  dsimp only [joint] at hsupp
  supp_cases hsupp with ⟨keys', hkeys', hrest⟩
  cases hdec : bitsToBytesBE? keys'.1 with
  | none => exact absurd (hbyteAligned keys' hkeys') (by simp [hdec])
  | some kAp' =>
    simp only [hdec, Option.elim] at hrest
    supp_cases hrest with ⟨sig, hsig, rfl, rfl⟩
    have htake := List.take_of_length_le (hsigBound keys' hkeys' (sm d kAp') sig hsig)
    have hok := cfg.sigScheme.verify_sign n keys'.1 keys'.2 hkeys' (sm d kAp') sig hsig
    cases hfind : dict.find? (fun d' => cfg.sigScheme.verify keys'.1 (sm d' kAp') sig) with
    | none => exact absurd hok (by simpa using List.find?_eq_none.mp hfind d hd)
    | some d' =>
      by_cases hdd : d' = d
      · exact Or.inl (by simp [winRec, hfind, hdd])
      · exact Or.inr (by
          have hvf' := List.find?_some hfind
          have hne : sm d' kAp' ≠ sm d kAp' := fun h =>
            hdd (hinj (saePkSigData_injective p h).2.2.1)
          simp [winEuf, sm, htake, saePkOfflineFindSig_eq_find?, hfind, hvf', hne])

/-- **Offline Modifier-Dictionary Recovery Bound Against Standard SAE-PK (EUF-CMA Reduction):**
against any finite modifier dictionary `dict` covering `Dict` with injective `modOf : Dict → List
Byte`, `(d, kAp)`-dependent session keys and commits, byte-aligned `keyGen`, and a signature-length
bound `sigBound`, the 0-online-query passive attacker `saePkOfflineDictSearch` recovers the exact
secret modifier entry `d` with probability at least
`1 - |Dict|⁻¹ * ∑ d, Pr[eufCmaGame (saePkOfflineFalseMatchForger ... sigBound d) n]`. Note that
this attack requires candidate modifiers `modOf d` rather than raw SAE-PK passwords alone. -/
theorem saepk_offline_modifier_recovery_ge {Dict : Type} [NeZero q] [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kckOf : Dict → List Byte → BitString bKck) (kekOf : Dict → List Byte → BitString bKek)
    (scAP : ℕ) (staMsgOf apMsgOf : Dict → List Byte → CommitMsg q G) (modOf : Dict → List Byte)
    (dict : List Dict) (sigBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hcover : ∀ d : Dict, d ∈ dict) (hinj : Function.Injective modOf)
    (hbyteAligned : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sigScheme.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    (1 : ℝ≥0) - (Fintype.card Dict : ℝ≥0)⁻¹ *
        ∑ d : Dict, Experiment.succProbability (cfg.sigScheme.eufCmaGame
          (saePkOfflineFalseMatchForger p cfg ctxSTA (staMsgOf d) (apMsgOf d) modOf dict sigBound
            d) n) ≤
      Game.succProbability (saePkOfflineModifierRecoveryGame p ks cfg variant ctxSTA
        kckOf kekOf scAP staMsgOf apMsgOf modOf dict n) := by
  refine tsub_le_iff_right.mpr ?_
  have hcardNe : (Fintype.card Dict : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [saePkOfflineModifierRecoveryGame, Game.succProbability_uniform, div_eq_inv_mul,
    ← mul_add, ← Finset.sum_add_distrib]
  have hsum : (Fintype.card Dict : ℝ≥0) ≤ ∑ d : Dict,
      (Game.succProbability (saePkOfflineModifierRecoverySingleGame p ks cfg variant ctxSTA
          (kckOf d) (kekOf d) scAP (staMsgOf d) (apMsgOf d) modOf dict d n) +
        Experiment.succProbability (cfg.sigScheme.eufCmaGame
          (saePkOfflineFalseMatchForger p cfg ctxSTA (staMsgOf d) (apMsgOf d) modOf dict sigBound
            d) n)) := by
    calc (Fintype.card Dict : ℝ≥0) = ∑ _d : Dict, (1 : ℝ≥0) := by simp
      _ ≤ _ := Finset.sum_le_sum fun d _ =>
          saepk_offline_modifier_recovery_single_ge p ks cfg variant ctxSTA (kckOf d) (kekOf d)
            scAP (staMsgOf d) (apMsgOf d) modOf dict sigBound d n (hcover d) hinj hbyteAligned
            hsigBound
  calc (1 : ℝ≥0) = (Fintype.card Dict : ℝ≥0)⁻¹ * (Fintype.card Dict : ℝ≥0) :=
        (inv_mul_cancel₀ hcardNe).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum zero_le

/-- **Asymptotic Offline Modifier-Dictionary Recovery Against Standard SAE-PK:** under
`cfg.sigScheme.EUFCMA` (with byte-aligned `keyGen`, injective `modOf`, polynomial-time group
encoding `p.encode`, and polynomial-time `kAp`-indexed commit derivation
`kAp ↦ (staMsgOf d kAp, apMsgOf d kAp)` for each `d : Dict`), the failure probability
`1 - Pr[saePkOfflineModifierRecoveryGame]` is negligible in `n`. -/
theorem saepk_offline_modifier_recovery_negligible_fail {Dict : Type} [NeZero q] [Fintype Dict]
    [Nonempty Dict] [DecidableEq Dict] {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kckOf : Dict → List Byte → BitString bKck) (kekOf : Dict → List Byte → BitString bKek)
    (scAP : ℕ) (staMsgOf apMsgOf : Dict → List Byte → CommitMsg q G) (modOf : Dict → List Byte)
    (dict : List Dict) (hEuf : cfg.sigScheme.EUFCMA) (hcover : ∀ d : Dict, d ∈ dict)
    (hinj : Function.Injective modOf)
    (hbyteAligned : ∀ n, ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (hEncodeG : ComputableInPolyTime p.encode encG encByteList)
    (hCommits : ∀ d : Dict, ComputableInPolyTime (fun kAp => (staMsgOf d kAp, apMsgOf d kAp))
      encByteList (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG))) :
    Negligible (fun n => (1 : ℝ≥0) - Game.succProbability (saePkOfflineModifierRecoveryGame p ks cfg
      variant ctxSTA kckOf kekOf scAP staMsgOf apMsgOf modOf dict n)) := by
  obtain ⟨sigBound, hsigBoundPoly, hsigBound⟩ :=
    cfg.sigScheme.toSignatureScheme.exists_sign_length_bound
  have _ : Negligible (fun n => ∑ d : Dict, Experiment.succProbability
      (cfg.sigScheme.eufCmaGame
        (saePkOfflineFalseMatchForger p cfg ctxSTA (staMsgOf d) (apMsgOf d) modOf dict sigBound
          d) n)) := by
    have hfin : ∀ s : Finset Dict, Negligible (fun n => ∑ d ∈ s, Experiment.succProbability
        (cfg.sigScheme.eufCmaGame
          (saePkOfflineFalseMatchForger p cfg ctxSTA (staMsgOf d) (apMsgOf d) modOf dict sigBound
            d) n)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => exact negligible_zero
      | insert a s ha ih =>
        have haNeg := hEuf.negligible _
          (isOraclePPT_saePkOfflineFalseMatchForger p cfg ctxSTA (staMsgOf a) (apMsgOf a) modOf
            dict sigBound a hEncodeG (hCommits a) hsigBoundPoly)
        simpa only [Finset.sum_insert ha] using haNeg.add_fun ih
    exact hfin Finset.univ
  negligible using fun n => tsub_le_iff_left.mpr (tsub_le_iff_right.mp
    (saepk_offline_modifier_recovery_ge p ks cfg variant ctxSTA kckOf kekOf scAP
      staMsgOf apMsgOf modOf dict sigBound n hcover hinj (hbyteAligned n) (hsigBound n)))

/-- **Fingerprint Recovery Corollary:** mapping the offline modifier search result through
`saePkExpectedFp` recovers the AP's `fpBits`-bit fingerprint with probability at least
`1 - |Dict|⁻¹ * ∑ d, Pr[eufCmaGame (forger d) n]`. -/
theorem saepk_offline_modifier_recovery_expectedFp_ge {Dict : Type} [NeZero q] [Fintype Dict]
    [Nonempty Dict] (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kckOf : Dict → List Byte → BitString bKck) (kekOf : Dict → List Byte → BitString bKek)
    (scAP : ℕ) (staMsgOf apMsgOf : Dict → List Byte → CommitMsg q G) (modOf : Dict → List Byte)
    (dict : List Dict) (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (hcover : ∀ d : Dict, d ∈ dict)
    (hinj : Function.Injective modOf)
    (hbyteAligned : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sigScheme.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    (1 : ℝ≥0) - (Fintype.card Dict : ℝ≥0)⁻¹ *
        ∑ d : Dict, Experiment.succProbability (cfg.sigScheme.eufCmaGame
          (saePkOfflineFalseMatchForger p cfg ctxSTA (staMsgOf d) (apMsgOf d) modOf dict sigBound
            d) n) ≤
      Game.succProbability
        ((PMF.uniformOfFintype Dict).bind fun d =>
          (ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
            match bitsToBytesBE? keys.1 with
            | none => PMF.pure false
            | some kAp =>
              let staMsg := staMsgOf d kAp
              let apMsg := apMsgOf d kAp
              (ProbComp.eval (saePkApConfirm p ks cfg variant ctxSTA.peerCtx
                (kckOf d kAp) (kekOf d kAp) scAP apMsg staMsg (modOf d) kAp keys.2)).map
                fun payload =>
                  decide (((saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict
                    payload).map fun d' =>
                      saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid (modOf d')
                        payload.kAp) =
                    some (saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid (modOf d)
                      kAp))) := by
  classical
  refine (saepk_offline_modifier_recovery_ge p ks cfg variant ctxSTA kckOf kekOf scAP
    staMsgOf apMsgOf modOf dict sigBound n hcover hinj hbyteAligned hsigBound).trans ?_
  apply Game.succProbability_mono
  simp only [saePkOfflineModifierRecoveryGame, saePkOfflineModifierRecoverySingleGame]
  refine PMF.bind_apply_mono_on_support _ true fun d _ =>
    PMF.bind_apply_mono_on_support _ true fun keys _ => ?_
  cases bitsToBytesBE? keys.1 with
  | none => exact le_rfl
  | some kAp =>
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_apply_mono_on_support _ true fun payload hpay => ?_
    have hkap : payload.kAp = kAp := by
      dsimp only [saePkApConfirm] at hpay
      supp_cases hpay with ⟨_, _, rfl⟩
      rfl
    rw [hkap]
    by_cases h : saePkOfflineDictSearch p cfg ctxSTA (staMsgOf d kAp) (apMsgOf d kAp) modOf dict
        payload = some d <;>
      simp [h]

end SAEPKOfflineAttack

/-! ### Section 3: Hardened `SAE-PK+` Offline Dictionary-Attack Resistance (DDH + Lazy ROM) -/

/-- Passive eavesdropper transcript view for hardened `SAE-PK+`: canonical
`PAKEView (WPA3SAETranscript q bConfirm G) (BitString bBundle)` pairing the Dragonfly commit and
confirm transcript with the `KEK`-wrapped `(M, K_AP, KeyAuth)` bundle ciphertext. -/
abbrev SAEPKPlusPassiveView (q bConfirm bBundle : ℕ) (G : Type) :=
  PAKEView (WPA3SAETranscript q bConfirm G) (BitString bBundle)

section SAEPKPlusEncodings

variable {q bConfirm bBundle : ℕ} {G : Type}

/-- Framed tuple encoding of `SAEPKPlusPassiveView q bConfirm bBundle G`. -/
abbrev encSAEPKPlusPassiveView (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPKPlusPassiveView q bConfirm bBundle G ↪ List Bool :=
  encPAKEView (encWPA3SAETranscript encZ encG) (encBitString bBundle)

end SAEPKPlusEncodings

section SAEPKPlusOfflineResistance

variable {q bKck bKek bConfirm bBundle w : ℕ} [NeZero q]
  {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Domain-separation tag for `SAE-PK+` `KEK`-keyed bundle-wrapping RO queries `H_wrap(KEK, ctx)`.
Prefix-free and unconditionally disjoint from `tagSaeKdf = [false, false]` and
`tagSaeConfirm = [false, true]` for all bit widths. -/
def tagSaePkWrap : List Bool := [true, false]

/-- Encoded lazy-ROM query key for `H_wrap(KEK, wrapCtx)`. -/
def saePkWrapQueryKey (kek : BitString bKek) (wrapCtx : List Bool) : List Bool :=
  tagSaePkWrap ++ encSAEConfirmQuery ⟨kek, wrapCtx⟩

/-- `saePkWrapQueryKey` is injective in `(kek, wrapCtx)`. -/
theorem saePkWrapQueryKey_inj {kek₁ kek₂ : BitString bKek} {c₁ c₂ : List Bool}
    (h : saePkWrapQueryKey kek₁ c₁ = saePkWrapQueryKey kek₂ c₂) :
    kek₁ = kek₂ ∧ c₁ = c₂ := by
  have heq := (encSAEConfirmQuery (bKck := bKek)).injective (List.append_cancel_left h)
  exact ⟨congrArg SAEConfirmQuery.kck heq, congrArg SAEConfirmQuery.confirmInput heq⟩

variable (p : DragonflyParams q G) (encG : G ↪ List Bool)
  (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ)

/-- Approximate-PPT DDH distinguisher embedded into the real `SAE-PK+` passive transcript game:
draws `scaA, scaB` via fair-coin `ProbComp.sampleModNat sampleWidth q`, embeds the DDH triple
`(u, v, z)` into `H_kdf(encG z, kdfCtx)` and `H_wrap(KEK, inB)`, and runs `A`. -/
noncomputable def saePkPlusDdhDistinguisher (sampleWidth : ℕ) (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    (u v z : G) : ProbComp Bool := do
  let scaANat ← ProbComp.sampleModNat sampleWidth q
  let scaBNat ← ProbComp.sampleModNat sampleWidth q
  let scaA : ZMod q := (scaANat : ZMod q)
  let scaB : ZMod q := (scaBNat : ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let rawWrap ← BitString.sampleList w
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kek : BitString bKek := BitString.ofList bKek (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run initCache
  return out.1

private noncomputable def saePkPlusDdhDistinguisherExact (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    (u v z : G) : ProbComp Bool := do
  let scaA ← ProbComp.uniform (ZMod q)
  let scaB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let rawWrap ← BitString.sampleList w
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kek : BitString bKek := BitString.ofList bKek (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run initCache
  return out.1

/-- Real passive `SAE-PK+` transcript experiment in the lazy ROM: runs unconstrained `commitFull`,
derives `(KCK, KEK)` from `H_kdf(encG K, kdfCtx)` (`"SAE-PK keys"`), computes confirm tags under
`KCK`, and masks the bundle `mkBundle msgA msgB` with the `KEK`-derived pad `H_wrap(KEK, inB)`. -/
noncomputable def saePkPlusPassiveRealGame (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let rA ← ProbComp.uniform (ZMod q)
  let mA ← ProbComp.uniform (ZMod q)
  let rB ← ProbComp.uniform (ZMod q)
  let mB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let rawWrap ← BitString.sampleList w
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kek : BitString bKek := BitString.ofList bKek (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  let initCache := (saeKdfQueryKey encG kElem kdfCtx, rawKdf) ::
    (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run initCache
  return out.1

/-- Ideal passive `SAE-PK+` transcript experiment: uniform commits, fresh confirm tags, and an
independent uniform ciphertext `ct ← sampleBits bBundle` with an empty RO cache — completely
independent of `pwe`, `modifier`, `kAp`, and `keyAuth`. -/
noncomputable def saePkPlusPassiveIdealGame [Fintype G]
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let msgA ← ProbComp.uniform (CommitMsg q G)
  let msgB ← ProbComp.uniform (CommitMsg q G)
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let ct ← sampleBits bBundle
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run []
  return out.1

private def mkPkPlusView (msgA msgB : CommitMsg q G) (rawCA rawCB : List Bool)
    (ct : BitString bBundle) : SAEPKPlusPassiveView q bConfirm bBundle G :=
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩

private noncomputable def saePkPlusDdhInner
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    (msgA msgB : CommitMsg q G) (z : G) : Game :=
  (BitString.sampleList w).eval.bind fun rawKdf =>
  (BitString.sampleList w).eval.bind fun rawCA =>
  (BitString.sampleList w).eval.bind fun rawCB =>
  (BitString.sampleList w).eval.bind fun rawWrap =>
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let ct := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  (((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run
    ((saeKdfQueryKey encG z kdfCtx, rawKdf) ::
      (saePkWrapQueryKey (BitString.ofList bKek (rawKdf.drop bKck)) inB, rawWrap) ::
      saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).eval.bind
    fun out => PMF.pure out.1

private theorem eval_ddhReal_saePkPlusDdhDistinguisherExact (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (ddhRealExperiment q pwe
        (saePkPlusDdhDistinguisherExact (bKck := bKck) (bKek := bKek) (w := w) p encG variant
          ctxSTA scA scB pwe mkBundle A)) =
      ProbComp.eval (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG
        variant ctxSTA scA scB pwe mkBundle A) := by
  simp only [ddhRealExperiment, saePkPlusDdhDistinguisherExact, saePkPlusPassiveRealGame,
    deriveSharedGroup_commitFull, ProbComp.eval_uniform, pmf_norm]
  exact (bind_commitFull_eq_bind_publicShare pwe fun rA msgA rB msgB =>
    saePkPlusDdhInner (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA scA scB mkBundle
      A msgA msgB ((rA * rB) • pwe)).symm

private theorem advantage_saePkPlusDdhDistinguisher_exact_le (sampleWidth : ℕ) (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) (u v z : G) :
    Game.advantage
        (ProbComp.eval (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG
          variant ctxSTA scA scB sampleWidth pwe mkBundle A u v z))
        (ProbComp.eval (saePkPlusDdhDistinguisherExact (bKck := bKck) (bKek := bKek) (w := w) p
          encG variant ctxSTA scA scB pwe mkBundle A u v z)) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  simp only [saePkPlusDdhDistinguisher, saePkPlusDdhDistinguisherExact, ProbComp.eval_uniform,
    pmf_norm]
  exact Game.advantage_sampleModNat_pair_zmod_le sampleWidth fun scaA scaB =>
    saePkPlusDdhInner (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA scA scB mkBundle
      A ⟨scaA, u - scaA • pwe⟩ ⟨scaB, v - scaB • pwe⟩ z

private noncomputable def saePkPlusRun
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    (msgA msgB : CommitMsg q G) (rawCA rawCB rawWrap : List Bool)
    (cache : List (List Bool × List Bool)) : Game :=
  let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  (ProbOracleComp.runWith (roDistHandler w)
    (A (mkPkPlusView p variant ctxSTA scA scB msgA msgB rawCA rawCB ct)) cache).map Prod.fst

private def saePkPlusWrapConfirmCache (msgA msgB : CommitMsg q G)
    (kck : BitString bKck) (kek : BitString bKek) (rawCA rawCB rawWrap : List Bool) :
    List (List Bool × List Bool) :=
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB

private noncomputable def saePkPlusMid1Game (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) : Game :=
  withPubShares pwe fun msgA msgB =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  (BitString.uniformList w).bind fun rawWrap =>
  (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
  (PMF.uniformOfFintype (BitString bKek)).bind fun kek =>
    saePkPlusRun (w := w) p variant ctxSTA scA scB mkBundle A msgA msgB rawCA rawCB rawWrap
      (saePkPlusWrapConfirmCache p variant ctxSTA scA scB msgA msgB kck kek rawCA rawCB rawWrap)

private noncomputable def saePkPlusMid2Game (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) : Game :=
  withPubShares pwe fun msgA msgB =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  (BitString.uniformList w).bind fun rawWrap =>
  (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
    saePkPlusRun (w := w) p variant ctxSTA scA scB mkBundle A msgA msgB rawCA rawCB rawWrap
      (saeConfirmCache kck (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
        (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)) rawCA rawCB)

private theorem bind_splitBits_uniformList {a b w : ℕ} (hab : a + b ≤ w) {α : Type*}
    (f : BitString a → BitString b → PMF α) :
    ((PMF.uniformOfFintype (BitString a)).bind fun x =>
      (PMF.uniformOfFintype (BitString b)).bind fun y => f x y) =
      (BitString.uniformList w).bind fun raw =>
        f (BitString.ofList a raw) (BitString.ofList b (raw.drop a)) := by
  have h := congrArg (fun d => d.bind fun p : BitString a × BitString b => f p.1 p.2)
    (map_splitBits_uniformList (a := a) (b := b) (w := w) hab)
  simpa only [pmf_norm, PMF.map, Function.comp_def] using h.symm

private theorem saePkPlus_hop_drop_kdf [Fact q.Prime]
    {pwe : G} (hpwe : pwe ≠ 0) (hbKdf : bKck + bKek ≤ w)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage (ProbComp.eval (ddhRandomExperiment q pwe
        (saePkPlusDdhDistinguisherExact (bKck := bKck) (bKek := bKek) (w := w) p encG variant
          ctxSTA scA scB pwe mkBundle A)))
        (saePkPlusMid1Game (bKck := bKck) (bKek := bKek) (w := w) p variant ctxSTA scA scB
          pwe mkBundle A) ≤
      (qMax : ℝ≥0) / (q : ℝ≥0) := by
  let auxDist : PMF (List Bool × List Bool × List Bool) :=
    (BitString.uniformList w).bind fun rawCA =>
    (BitString.uniformList w).bind fun rawCB =>
    (BitString.uniformList w).map fun rawWrap => (rawCA, rawCB, rawWrap)
  let mkProg (msgA msgB : CommitMsg q G) (_ : List Bool)
      (aux : List Bool × List Bool × List Bool) : FunctionOracleComp Unit Bool :=
    A (mkPkPlusView p variant ctxSTA scA scB msgA msgB aux.1 aux.2.1
      (mkBundle msgA msgB + BitString.ofList bBundle aux.2.2))
  let mkTail (msgA msgB : CommitMsg q G) (rawKdf : List Bool)
      (aux : List Bool × List Bool × List Bool) : List (List Bool × List Bool) :=
    saePkPlusWrapConfirmCache p variant ctxSTA scA scB msgA msgB (BitString.ofList bKck rawKdf)
      (BitString.ofList bKek (rawKdf.drop bKck)) aux.1 aux.2.1 aux.2.2
  convert saeDdhRandom_drop_kdf_with_tail (w := w) p encG variant ctxSTA hpwe auxDist mkProg mkTail
    (fun _ _ _ _ => hQ _) using 2
  · simp only [ddhRandomExperiment, saePkPlusDdhDistinguisherExact, auxDist, mkProg, mkTail,
      saePkPlusWrapConfirmCache, mkPkPlusView, ProbOracleComp.eval_runState, eval_roHandler,
      BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
  · simp only [saePkPlusMid1Game, withPubShares, auxDist, saePkPlusRun, mkProg, mkTail, pmf_norm,
      PMF.map, Function.comp_def]
    refine congrArg _ (funext fun rA => congrArg _ (funext fun rB =>
      congrArg _ (funext fun scaA => congrArg _ (funext fun scaB => ?_))))
    simp only [bind_splitBits_uniformList hbKdf]
    pmf_swap

private theorem saePkPlus_hop_drop_wrap (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (saePkPlusMid1Game (bKck := bKck) (bKek := bKek) (w := w) p variant ctxSTA scA scB
          pwe mkBundle A)
        (saePkPlusMid2Game (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe mkBundle A) ≤
      (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) := by
  rw [← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
  dsimp only [saePkPlusMid1Game, saePkPlusMid2Game, withPubShares, saePkPlusRun,
    saePkPlusWrapConfirmCache]
  peel_binds rA rB scaA scaB rawCA rawCB rawWrap kck
  have hinj : Function.Injective (fun kek : BitString bKek =>
      saePkWrapQueryKey kek (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB
        ⟨scaB, rB • pwe - scaB • pwe⟩ ⟨scaA, rA • pwe - scaA • pwe⟩))) := fun _ _ h =>
    (saePkWrapQueryKey_inj h).1
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    closeTo_drop_cache_entry w _ hinj rawWrap _ _ (hQ _)

private theorem saePkPlus_hop_drop_confirm [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0) (hbBundle : bBundle ≤ w)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (saePkPlusMid2Game (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe mkBundle A)
        (ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A)) ≤
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  have hideal : ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A) =
      withPubShares pwe fun msgA msgB =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      (BitString.uniformList w).bind fun rawWrap =>
        saePkPlusRun (w := w) p variant ctxSTA scA scB mkBundle A msgA msgB
          rawCA rawCB rawWrap [] := by
    simp only [saePkPlusPassiveIdealGame, ProbOracleComp.eval_runState, eval_roHandler,
      BitString.eval_sampleList, ProbComp.eval_uniform, eval_sampleBits, pmf_norm]
    rw [withPubShares_eq_uniform_commits hcard hpwe]
    refine congrArg (withPubShares pwe) (funext fun msgA => funext fun msgB =>
      congrArg _ (funext fun rawCA => congrArg _ (funext fun rawCB => ?_)))
    let runCt (ct : BitString bBundle) : Game :=
      (ProbOracleComp.runWith (roDistHandler w)
        (A (mkPkPlusView p variant ctxSTA scA scB msgA msgB rawCA rawCB ct)) []).map Prod.fst
    change (PMF.uniformOfFintype (BitString bBundle)).bind runCt = _
    trans ((PMF.uniformOfFintype (BitString bBundle)).bind fun pad =>
      runCt (mkBundle msgA msgB + pad))
    · relabel_uniform ← (Equiv.addLeft (mkBundle msgA msgB)) with pad
    · rw [← map_ofList_uniformList hbBundle]
      simp only [runCt, saePkPlusRun, mkPkPlusView, pmf_norm, PMF.map, Function.comp_def]
  rw [hideal, ← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
  dsimp only [saePkPlusMid2Game, withPubShares, saePkPlusRun]
  peel_binds rA rB scaA scaB rawCA rawCB rawWrap
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, List.append_nil] using
    closeTo_drop_cache_entries (α := BitString bKck) w
      (fun kck => saeConfirmCache kck _ _ rawCA rawCB)
      (saeConfirmCache_subsingleton _ _ rawCA rawCB) [] _ (hQ _)

/-- **Passive `SAE-PK+` Transcript Simulation Bound (DDH + Lazy ROM, RO-Pad Model):** in the
fixed-length deterministic RO-pad model (`ct := mkBundle msgA msgB + H_wrap(KEK, inB)`, rather than
`Protocol.lean`'s `saePkPlusApConfirm` / `SAEPKWrap` (`AES-SIV`) over probabilistic signatures),
encrypting the bundle under `KEK` makes the entire unconstrained passive transcript computationally
indistinguishable from the password-, modifier-, and AP-key-independent ideal transcript
`saePkPlusPassiveIdealGame`, with advantage at most
`ddhAdvantage + 4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek`. -/
theorem saepkPlus_passive_transcript_adv_le [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) {pwe : G} (hpwe : pwe ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
          scA scB pwe mkBundle A)
        (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A) ≤
      ddhAdvantage q pwe
          (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
            scA scB sampleWidth pwe mkBundle A) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) +
        (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) := by
  let D := saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
    scA scB sampleWidth pwe mkBundle A
  let D₀ := saePkPlusDdhDistinguisherExact (bKck := bKck) (bKek := bKek) (w := w) p encG variant
    ctxSTA scA scB pwe mkBundle A
  have hddh : Game.advantage
      (ProbComp.eval (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG
        variant ctxSTA scA scB pwe mkBundle A))
      (ProbComp.eval (ddhRandomExperiment q pwe D₀)) ≤
      ddhAdvantage q pwe D + 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) :=
    (advantage_ddhReal_ddhRandomExact_le pwe _ D D₀ _
      (eval_ddhReal_saePkPlusDdhDistinguisherExact p encG variant ctxSTA scA scB pwe mkBundle A)
      (advantage_saePkPlusDdhDistinguisher_exact_le p encG variant ctxSTA scA scB sampleWidth pwe
        mkBundle A)).trans_eq (by ring)
  have h1 := saePkPlus_hop_drop_kdf (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
    scA scB hpwe hbKdf mkBundle A hQ
  have h2 := saePkPlus_hop_drop_wrap (bKck := bKck) (bKek := bKek) (w := w) p variant ctxSTA
    scA scB pwe mkBundle A hQ
  have h3 := saePkPlus_hop_drop_confirm (bKck := bKck) (w := w) p variant ctxSTA scA scB
    hcard hpwe hbBundle mkBundle A hQ
  simp only [Experiment.advantage]
  game_trans [ProbComp.eval (ddhRandomExperiment q pwe D₀),
    saePkPlusMid1Game (bKck := bKck) (bKek := bKek) (w := w) p variant ctxSTA scA scB pwe
      mkBundle A,
    saePkPlusMid2Game (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe mkBundle A]
    using [hddh, h1, h2, h3]

/-- **Passive Password / Modifier / AP-Key Indistinguishability of `SAE-PK+` (RO-Pad Model):**
in the fixed-length deterministic RO-pad model (`mkBundle msgA msgB + H_wrap(KEK, inB)`, rather
than `Protocol.lean`'s `saePkPlusApConfirm` / `SAEPKWrap` (`AES-SIV`) over probabilistic
signatures), distinguishing any two `(pwe₁, mkBundle₁)` and `(pwe₂, mkBundle₂)` from unconstrained
passive `SAE-PK+` transcripts reduces to approximate-PPT DDH plus
`8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek)`. -/
theorem saepkPlus_passive_offline_dict_pwInd_le [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) {pwe₁ pwe₂ : G} (h₁ : pwe₁ ≠ 0) (h₂ : pwe₂ ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle₁ mkBundle₂ : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
          scA scB pwe₁ mkBundle₁ A)
        (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
          scA scB pwe₂ mkBundle₂ A) ≤
      ddhAdvantage q pwe₁
          (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
            scA scB sampleWidth pwe₁ mkBundle₁ A) +
        ddhAdvantage q pwe₂
          (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
            scA scB sampleWidth pwe₂ mkBundle₂ A) +
        8 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0)) := by
  have hb₁ := saepkPlus_passive_transcript_adv_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    variant ctxSTA scA scB hcard sampleWidth h₁ hbKdf hbBundle mkBundle₁ A hQ
  have hb₂ := saepkPlus_passive_transcript_adv_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    variant ctxSTA scA scB hcard sampleWidth h₂ hbKdf hbBundle mkBundle₂ A hQ
  simp only [Experiment.advantage] at hb₁ hb₂ ⊢
  game_trans [ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A)]
    using [hb₁, hb₂]

/-- Passive offline dictionary recovery game against hardened `SAE-PK+`: draws a uniform secret
`d ← U(Dict)`, runs an honest unconstrained passive `SAE-PK+` session with
`(pweOf d, mkBundleOf d)`, and accepts iff `F` outputs `d`. -/
noncomputable def saePkPlusOfflineDictRecoveryGame {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (pweOf : Dict → G)
    (mkBundleOf : Dict → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (F : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Dict) :
    Experiment := do
  let d ← ProbComp.uniform Dict
  saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA scA scB
    (pweOf d) (mkBundleOf d) fun view => do
      let guess ← F view
      return decide (guess = d)

/-- **Offline Dictionary-Attack Resistance of Hardened `SAE-PK+` (RO-Pad Model):** in the
fixed-length deterministic RO-pad model (`mkBundle msgA msgB + H_wrap(KEK, inB)`, rather than
`Protocol.lean`'s `saePkPlusApConfirm` / `SAEPKWrap` (`AES-SIV`) over probabilistic signatures),
unlike standard SAE-PK (which suffers offline modifier-dictionary recovery via
`saepk_offline_modifier_recovery_ge`), any `qMax`-query passive ROM attacker recovers a uniform
`(pw, modifier)` entry from `Dict` with probability at most `1 / |Dict|` plus the
dictionary-averaged approximate-PPT DDH advantage plus
`4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek`. -/
theorem saepkPlus_offline_dict_recovery_le [Fact q.Prime] [Fintype G]
    {Dict : Type} [Fintype Dict] [Nonempty Dict] [DecidableEq Dict]
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (pweOf : Dict → G) (hpwe : ∀ d, pweOf d ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundleOf : Dict → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (F : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Dict)
    {qMax : ℕ} (hQ : ∀ v, (F v).IsQueryBounded qMax) :
    Experiment.succProbability
        (saePkPlusOfflineDictRecoveryGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant
          ctxSTA scA scB pweOf mkBundleOf F) ≤
      (Fintype.card Dict : ℝ≥0)⁻¹ +
        (Fintype.card Dict : ℝ≥0)⁻¹ *
          ∑ d : Dict, ddhAdvantage q (pweOf d)
            (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
              scA scB sampleWidth (pweOf d) (mkBundleOf d) fun v => do
                let g ← F v; return decide (g = d)) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) +
        (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) := by
  let test (d : Dict) (v : SAEPKPlusPassiveView q bConfirm bBundle G) :
      FunctionOracleComp Unit Bool := do
    let g ← F v
    return decide (g = d)
  have hQt : ∀ d v, (test d v).IsQueryBounded qMax := fun d v => by
    simpa only [test, Nat.add_zero] using (hQ v).bind fun g => .pure (decide (g = d)) 0
  let ddhAdv (d : Dict) : ℝ≥0 :=
    ddhAdvantage q (pweOf d)
      (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
        scA scB sampleWidth (pweOf d) (mkBundleOf d) (test d))
  let c : ℝ≥0 := 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) + (qMax : ℝ≥0) / (q : ℝ≥0) +
    (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0)
  let idealDict : Game :=
    (PMF.uniformOfFintype Dict).bind fun d =>
      ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB (test d))
  have hclose : CloseTo
      (ProbComp.eval (saePkPlusOfflineDictRecoveryGame (bKck := bKck) (bKek := bKek) (w := w) p
        encG variant ctxSTA scA scB pweOf mkBundleOf F))
      idealDict
      (((Fintype.card Dict : ℝ≥0)⁻¹ * ∑ d : Dict, ddhAdv d + c : ℝ≥0) : ℝ≥0∞) := by
    rw [← PMF.tsum_uniformOfFintype_add ddhAdv c]
    simp only [saePkPlusOfflineDictRecoveryGame, idealDict, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine CloseTo.bind_right_tsum (PMF.uniformOfFintype Dict) fun d _ => ?_
    rw [Game.closeTo_iff_advantage_le]
    have hadv := saepkPlus_passive_transcript_adv_le (bKck := bKck) (bKek := bKek) (w := w) p encG
      variant ctxSTA scA scB hcard sampleWidth (hpwe d) hbKdf hbBundle (mkBundleOf d)
      (test d) (hQt d)
    simpa only [ddhAdv, c, add_assoc] using hadv
  have hideal : Game.succProbability idealDict = (Fintype.card Dict : ℝ≥0)⁻¹ := by
    let guessDist : PMF Dict :=
      (ProbComp.eval (do
        let msgA ← ProbComp.uniform (CommitMsg q G)
        let msgB ← ProbComp.uniform (CommitMsg q G)
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let ct ← sampleBits bBundle
        let out ← ((F (mkPkPlusView p variant ctxSTA scA scB msgA msgB rawCA rawCB ct)).runState
          (roHandler w)).run []
        return out.1))
    have heq : idealDict =
        guessDist.bind fun guess =>
          (PMF.uniformOfFintype Dict).bind fun d =>
            (PMF.pure guess).map fun s' => decide (s' = d) := by
      simp only [idealDict, guessDist, saePkPlusPassiveIdealGame, mkPkPlusView, test,
        eval_sampleBits, ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList,
        ProbComp.eval_uniform, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm]
      pmf_swap with d msgA msgB rawCA rawCB ct
      rfl
    rw [heq]
    exact Game.succProbability_bind_uniformOfFintype_decide_eq guessDist PMF.pure
  have hstep :=
    Game.succProbability_le_add_of_advantage_le (Game.closeTo_iff_advantage_le.mp hclose)
  rw [hideal] at hstep
  exact hstep.trans_eq (by dsimp only [ddhAdv, c]; ring)

attribute [local fun_prop] isPPTOn_sampleModNat

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `saePkPlusDdhDistinguisher` on encoded
DDH triples `(u, v, z) : G × G × G` using fair-coin `ProbComp.sampleModNat sampleWidth q`
(assuming only polytime group subtraction, framing, and bundle construction). -/
theorem isPPTOn_saePkPlusDdhDistinguisher (encZ : ZMod q ↪ List Bool) (sampleWidth : ℕ) (pwe : G)
    (hsubSmul : ComputableInPolyTime (fun x : G × ZMod q => x.1 - x.2 • pwe)
      (encProd encG encZ) encG)
    (hkdfCtx : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeKdfContext p variant ctxSTA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinA : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA scA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinB : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB m.2 m.1))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (hmkBundle : ComputableInPolyTime (fun m : CommitMsg q G × CommitMsg q G => mkBundle m.1 m.2)
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) (encBitString bBundle))
    {A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encSAEPKPlusPassiveView encZ encG) encBool A) :
    IsPPTOn (encProd encG (encProd encG encG)) encBool
      (fun t => saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant
        ctxSTA scA scB sampleWidth pwe mkBundle A t.1 t.2.1 t.2.2) := by
  have hrun : IsPPTOn
      (encProd (encSAEPKPlusPassiveView encZ encG) (encMemoCache encBits encBits)) encBool
      (fun x => Prod.fst <$> ((A x.1).runState (roHandler w)).run x.2) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (by fun_prop)).map (by fun_prop)
  have hprep : IsPPTOn (encProd encG (encProd encG encG))
      (encProd (encSAEPKPlusPassiveView encZ encG) (encMemoCache encBits encBits))
      (fun t => do
        let scaANat ← ProbComp.sampleModNat sampleWidth q
        let scaBNat ← ProbComp.sampleModNat sampleWidth q
        let scaA : ZMod q := (scaANat : ZMod q)
        let scaB : ZMod q := (scaBNat : ZMod q)
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let rawWrap ← BitString.sampleList w
        let msgA : CommitMsg q G := ⟨scaA, t.1 - scaA • pwe⟩
        let msgB : CommitMsg q G := ⟨scaB, t.2.1 - scaB • pwe⟩
        let kck : BitString bKck := BitString.ofList bKck rawKdf
        let kek : BitString bKek := BitString.ofList bKek (rawKdf.drop bKck)
        let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
        let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
        let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
        return (⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩,
          (saeKdfQueryKey encG t.2.2 kdfCtx, rawKdf) ::
            (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB)) := by
    realize_ppt [saeKdfQueryKey, tagSaeKdf, saePkWrapQueryKey, tagSaePkWrap]
  exact (hprep.bind hrun).congr fun t => by
    simp only [saePkPlusDdhDistinguisher, pmf_norm, PMF.map, Function.comp_def]

end SAEPKPlusOfflineResistance

/-! ### Section 4: Concrete Non-Vacuity Witnesses (`ZMod 7`, `Fin 4`, `qMax = 1`) -/

section Witnesses

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def encZ7 (x : ZMod 7) : List Byte :=
  [⟨x.val, by have := x.val_lt; omega⟩]

private def decZ7 : List Byte → Option (ZMod 7)
  | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
  | _ => none

private theorem decZ7_encZ7 (x : ZMod 7) : decZ7 (encZ7 x) = some x := by
  simp [encZ7, decZ7, x.val_lt]

private def pkParamsZ7 : DragonflyParams 7 (ZMod 7) where
  encode := encZ7
  encodeShared := encZ7
  decode := decZ7
  decode_encode := decZ7_encZ7
  hashPWE _ _ := 1
  hashToPT _ _ _ := 1
  deriveMacScalar _ := 1

private def pkEncZ7Bits : ZMod 7 ↪ List Bool where
  toFun x := bytesToBitsBE (encZ7 x)
  inj' x y h := by
    have h1 := congrArg bitsToBytesBE? h
    simp only [bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] at h1
    exact Option.some.inj (by rw [← decZ7_encZ7 x, ← decZ7_encZ7 y, h1])

private def pkKeySchedule : SAEKeySchedule 4 4 4 4 where
  kdfSAE shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4))
  kdfSAEPK shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 (b.drop 4), BitString.ofList 4 b, BitString.ofList 4 (b.drop 4))
  confirmMac kck inp :=
    BitString.ofList 4 (List.ofFn kck ++ bytesToBitsBE inp)

private def pkCtxSta : SAESessionCtx :=
  ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [],
    [0x01, 0x02, 0x03, 0x04, 0x05, 0x06], [0x10, 0x20, 0x30, 0x40, 0x50, 0x60], .sta⟩

private def pkSecA : CommitSecrets 7 :=
  ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩⟩

private def pkSecB : CommitSecrets 7 :=
  ⟨⟨5, 3, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩⟩

private def pkSecBAlt (alt : Bool) : CommitSecrets 7 :=
  if alt then ⟨⟨4, 2, by decide, by decide⟩, ⟨2, 4, by decide, by decide⟩⟩ else pkSecB

private def pkDeriveKeys : CommitMsg 7 (ZMod 7) → Option (BitString 4 × BitString 4) :=
  saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta (1 : ZMod 7) pkSecA

private theorem pkDeriveKeys_msgB :
    pkDeriveKeys (commit (1 : ZMod 7) pkSecB) =
      let (kck, _, kek) := pkKeySchedule.kdfSAEPK (encZ7 (3 : ZMod 7))
        (saeKdfContext pkParamsZ7 .saev3 pkCtxSta (commit (1 : ZMod 7) pkSecA)
          (commit (1 : ZMod 7) pkSecB))
      some (kck, kek) := by
  simp only [pkDeriveKeys, saePkDeriveSessionKeys_eq,
    processCommitGroup_honest_eq_some (1 : ZMod 7) pkSecA pkSecB (by decide) (by decide)
      (by decide), Option.map_some]
  rfl

private theorem pkDeriveKeys_msgB2 :
    pkDeriveKeys (commit (1 : ZMod 7) (pkSecBAlt true)) =
      let (kck, _, kek) := pkKeySchedule.kdfSAEPK (encZ7 (1 : ZMod 7))
        (saeKdfContext pkParamsZ7 .saev3 pkCtxSta (commit (1 : ZMod 7) pkSecA)
          (commit (1 : ZMod 7) (pkSecBAlt true)))
      some (kck, kek) := by
  simp only [pkDeriveKeys, saePkDeriveSessionKeys_eq,
    processCommitGroup_honest_eq_some (1 : ZMod 7) pkSecA (pkSecBAlt true) (by decide) (by decide)
      (by decide), Option.map_some]
  rfl

private def pkTrivialWordSig : WordSignatureScheme where
  keyGen _ := pure (bytesToBitsBE [0xaa], [true])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := (ComputableInPolyTime.const (bytesToBitsBE [0xaa], [true])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by fun_prop
  verify_sign _ _ _ _ msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private def pkAlwaysTrueSig : WordSignatureScheme where
  keyGen _ := pure (bytesToBitsBE [0xaa], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const (bytesToBitsBE [0xaa], [])).isPPTOn
  sign_ppt := (ComputableInPolyTime.const []).isPPTOn
  verify_polyTime := ComputableInPolyTime.const true
  verify_sign _ _ _ _ _ _ _ := rfl

private def pkNonConstFpHash (ssid bs : List Byte) : List Bool :=
  match parsePrependLen bs with
  | some (s, r1) =>
    match parsePrependLen r1 with
    | some (m, r2) =>
      match parsePrependLen r2 with
      | some (k, []) =>
        if s == ssid && m == k then
          List.replicate 8 false ++ (bytesToBitsBE k).take 8 ++ List.replicate 8 false
        else List.replicate 16 true
      | _ => List.replicate 16 true
    | none => List.replicate 16 true
  | none => List.replicate 16 true

private theorem pkNonConstFpHash_self (ssid k : List Byte) :
    pkNonConstFpHash ssid (lvCat [ssid, k, k]) =
      List.replicate 8 false ++ (bytesToBitsBE k).take 8 ++ List.replicate 8 false := by
  have hlast : parsePrependLen (prependLen k) = some (k, []) := by
    simpa only [List.append_nil] using parsePrependLen_append k []
  simp only [pkNonConstFpHash, lvCat_cons, lvCat_nil, List.append_nil, parsePrependLen_append,
    hlast, beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem pkTestBundleWrap_unwrap_wrap (b : SAEPKBundle) :
    (do
      let (m, r1) ← parsePrependLen
        (lvCat [b.modifier, b.kAp, b.keyAuth.map fun x => if x then 1 else 0])
      let (k, r2) ← parsePrependLen r1
      let (sigB, _) ← parsePrependLen r2
      some (⟨m, k, sigB.map fun x => x != 0⟩ : SAEPKBundle)) = some b := by
  have hdec : (b.keyAuth.map fun x => if x then (1 : Byte) else 0).map (fun x => x != 0) =
      b.keyAuth := by
    rw [List.map_map]
    have hfn : ((fun x : Byte => x != 0) ∘ fun x : Bool => if x then (1 : Byte) else 0) = id := by
      funext x
      cases x <;> decide
    simp [hfn]
  have hlast : parsePrependLen (prependLen (b.keyAuth.map fun x => if x then 1 else 0)) =
      some (b.keyAuth.map (fun x => if x then 1 else 0), []) := by
    simpa only [List.append_nil] using
      parsePrependLen_append (b.keyAuth.map fun x => if x then 1 else 0) []
  simp only [lvCat_cons, lvCat_nil, List.append_nil, Option.bind_eq_bind,
    parsePrependLen_append, Option.bind_some, hlast, hdec]

private def pkTestBundleWrap : SAEPKWrap 4 SAEPKBundle where
  wrap _ b := lvCat [b.modifier, b.kAp, b.keyAuth.map fun x => if x then 1 else 0]
  unwrap _ c := do
    let (m, r1) ← parsePrependLen c
    let (k, r2) ← parsePrependLen r1
    let (sigB, _) ← parsePrependLen r2
    some ⟨m, k, sigB.map fun x => x != 0⟩
  unwrap_wrap _ := pkTestBundleWrap_unwrap_wrap

private def pkTestConfig : SAEPKConfig 4 where
  sec := 1
  fpBits := 8
  fpHash := pkNonConstFpHash pkCtxSta.ssid
  sigScheme := pkTrivialWordSig
  modWrap := ⟨fun _ m => m, fun _ c => some c, fun _ _ => rfl⟩
  bundleWrap := pkTestBundleWrap

private def pkTestFamily (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true) : SAEPKHashFamily Unit 4 where
  setup _ := pure ()
  sec _ := 1
  fpBits _ := 8
  fpHash _ := pkNonConstFpHash pkCtxSta.ssid
  sigScheme := S
  modWrap := ⟨fun _ m => m, fun _ c => some c, fun _ _ => rfl⟩
  bundleWrap := pkTestBundleWrap
  keyGen_byteAligned := hba

private def pkProvSelf : ℕ → Unit → List Byte → ProbComp (List Byte) :=
  fun _ _ kAp => pure kAp

private theorem pkNonConstFpHash_check (kAp : List Byte) :
    saePkCheckFingerprint (pkNonConstFpHash pkCtxSta.ssid) 1 8 pkCtxSta.ssid kAp kAp
      (saePkExpectedFp (pkNonConstFpHash pkCtxSta.ssid) 1 8 pkCtxSta.ssid kAp kAp) = true := by
  refine (saePkCheckFingerprint_eq_true_iff ..).mpr ⟨?_, ?_⟩
  · rw [pkNonConstFpHash_self]
    simp only [List.length_append, List.length_replicate, List.length_take]
    omega
  · dsimp only [saePkFingerprint, saePkExpectedFp]
    rw [pkNonConstFpHash_self]
    simp

private theorem pkProvSelf_valid (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true) :
    SAEPKProvisionValid (pkTestFamily S hba) pkCtxSta.ssid pkProvSelf := by
  intro n d _ keys _ kAp _ m hm
  simp only [pkProvSelf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
  subst hm
  exact pkNonConstFpHash_check m

/-- Positive evil-twin reduction witness with non-constant `pkNonConstFpHash`, `kAp`-dependent
provisioning `pkProvSelf`, and victim-STA commit-dependent key derivation `pkDeriveKeys`:
concrete reduction RHS is strictly `< 1` (`0 < 1`) even when the adversary proposes a distinct key
`[0xbb] ≠ [0xaa]`, and `saepk_rom_fp_target_le` is `< 1`. -/
private example :
    let fam := pkTestFamily pkTrivialWordSig fun _ _ hk => by
      simp only [pkTrivialWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst hk; simp
    let msgA := commit (1 : ZMod 7) pkSecA
    let msgB := commit (1 : ZMod 7) pkSecB
    let kek : BitString 4 := (pkDeriveKeys msgB).elim (fun _ => false) Prod.snd
    let E : SAEPKEvilTwinForger Unit 7 4 (ZMod 7) :=
      fun _ => pure ⟨msgB, 1, ⟨fun _ => false, [0xbb], [], [0x42]⟩⟩
    let EP : SAEPKPlusEvilTwinForger Unit 7 4 (ZMod 7) :=
      fun _ => pure ⟨msgB, 1, ⟨fun _ => false,
        pkTestBundleWrap.wrap kek ⟨[0x42], [0xbb], []⟩⟩⟩
    let F1 : FunctionOracleComp Unit (List Bool) :=
      ProbOracleComp.query ((), []) >>= fun _ => pure []
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta
        (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf E 1) ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys)
          pkProvSelf E) 1) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkEvilTwinToFpCollision fam pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys)
          pkProvSelf E) 1) ∧
    Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys)
          pkProvSelf E) 1) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkEvilTwinToFpCollision fam pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys)
          pkProvSelf E) 1) < 1 ∧
    Experiment.succProbability (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta
        (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EP 1) ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkPlusEvilTwinToSigForger pkParamsZ7 fam pkCtxSta (fun _ => msgA)
          (fun _ => pkDeriveKeys) pkProvSelf EP) 1) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkPlusEvilTwinToFpCollision fam pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys)
          pkProvSelf EP) 1) ∧
    Game.succProbability (saePkRomFpTargetGame 12 1 4 (fun _ => false) F1) ≤
      ((1 + 1 : ℕ) : ℝ≥0) / (2 ^ (8 * 1 + 4) : ℝ≥0) ∧
    (((1 + 1 : ℕ) : ℝ≥0) / (2 ^ (8 * 1 + 4) : ℝ≥0) < 1) := by
  intro fam msgA msgB kek E EP F1
  have hQ1 : F1.IsQueryBounded 1 :=
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure [] 0
  have heuf0 : Experiment.succProbability (fam.sigScheme.eufCmaGame
      (saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys)
        pkProvSelf E) 1) = 0 := by
    have h0 : ProbComp.eval (fam.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys)
          pkProvSelf E) 1) =
        PMF.pure false := by
      simp only [WordSignatureScheme.eufCmaGame, saePkEvilTwinToSigForger, saePkExtractSig, fam,
        pkTestFamily, pkTrivialWordSig, pkProvSelf, E, OracleComp.interpret_pure, StateT.run_pure,
        pmf_norm, bitsToBytesBE?_bytesToBitsBE, ProbOracleComp.sample_pure, pure_bind, Option.elim]
      congr 1
      decide
    simp [Experiment.succProbability, h0, Game.succProbability]
  have hcol0 : Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
      (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
      saePkValidFpInput
      (saePkEvilTwinToFpCollision fam pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys)
        pkProvSelf E) 1) = 0 := by
    have h0 : collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkEvilTwinToFpCollision fam pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys)
          pkProvSelf E) 1 = PMF.pure false := by
      simp only [collisionGameFor, Game.withSetup, collisionExperiment, saePkEvilTwinToFpCollision,
        fam, pkTestFamily, pkTrivialWordSig, pkProvSelf, E, msgB, pkDeriveKeys_msgB,
        OracleComp.interpret_pure, StateT.run_pure, pmf_norm, bitsToBytesBE?_bytesToBitsBE,
        isCollisionFor, saePkFullFpBitHash_bytesToBitsBE, saePkValidFpInput_bytesToBitsBE,
        pkNonConstFpHash_self, Option.elim]
      congr 1
    simp [h0, Game.succProbability]
  exact ⟨
    succProbability_saePkEvilTwinGame_le pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta
      (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf (pkProvSelf_valid _ _) E 1,
    by
      rw [heuf0, hcol0, add_zero]
      norm_num,
    succProbability_saePkPlusEvilTwinGame_le pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta
      (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf (pkProvSelf_valid _ _) EP 1,
    saepk_rom_fp_target_le (w := 12) (sec := 1) (fpBits := 4) (fun _ => false) F1 hQ1,
    by norm_num⟩

/-- Negative evil-twin witnesses: under `pkAlwaysTrueSig` (`verify := true`) with `kAp`-dependent
modifier provisioning `pkProvSelf` and `pkDeriveKeys`, 0-query evil twins win BOTH
`saePkEvilTwinGame` and `saePkPlusEvilTwinGame` with exact probability `1`; under
`pkTrivialWordSig`, a 1-query replay forger is rejected with exact probability `0`; and a
reflection evil twin returning `msgA` is rejected with probability `0` even under
`pkAlwaysTrueSig`. -/
private example :
    let famTrue := pkTestFamily pkAlwaysTrueSig fun _ _ hk => by
      simp only [pkAlwaysTrueSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst hk
      simp
    let famTriv := pkTestFamily pkTrivialWordSig fun _ _ hk => by
      simp only [pkTrivialWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst hk
      simp
    let msgA := commit (1 : ZMod 7) pkSecA
    let msgB := commit (1 : ZMod 7) pkSecB
    let kck : BitString 4 := (pkDeriveKeys msgB).elim (fun _ => false) Prod.fst
    let kek : BitString 4 := (pkDeriveKeys msgB).elim (fun _ => false) Prod.snd
    let cAP := saeMakeConfirm pkParamsZ7 pkKeySchedule .saev3 pkCtxSta.peerCtx kck 1 msgB msgA
    let EWin : SAEPKEvilTwinForger Unit 7 4 (ZMod 7) :=
      fun inp => pure ⟨msgB, 1, ⟨cAP, [0xaa], [], inp.modifier⟩⟩
    let EPWin : SAEPKPlusEvilTwinForger Unit 7 4 (ZMod 7) :=
      fun inp => pure ⟨msgB, 1, ⟨cAP, pkTestBundleWrap.wrap kek ⟨inp.modifier, [0xaa], []⟩⟩⟩
    let EReplay : SAEPKEvilTwinForger Unit 7 4 (ZMod 7) := fun inp => do
      let sigMsg := saePkSigData pkParamsZ7 msgB inp.staMsg inp.modifier [0xaa] pkCtxSta.peerMac
        pkCtxSta.ownMac
      let sig ← ProbOracleComp.query ((), sigMsg)
      return ⟨msgB, 1, ⟨cAP, [0xaa], sig, inp.modifier⟩⟩
    let EReflect : SAEPKEvilTwinForger Unit 7 4 (ZMod 7) :=
      fun inp => pure ⟨inp.staMsg, 1, ⟨cAP, [0xaa], [], inp.modifier⟩⟩
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3 pkCtxSta
        (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EWin 1) = 1 ∧
    Experiment.succProbability (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3
        pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EPWin 1) = 1 ∧
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTriv .saev3 pkCtxSta
        (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EReplay 1) = 0 ∧
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3 pkCtxSta
        (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EReflect 1) = 0 := by
  intro famTrue famTriv msgA msgB kck kek cAP EWin EPWin EReplay EReflect
  have hdk : pkDeriveKeys msgB = some (kck, kek) := by
    simp only [kck, kek, msgB, pkDeriveKeys_msgB, Option.elim]
  have h1 : ProbComp.eval (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3 pkCtxSta
      (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EWin 1) = PMF.pure true := by
    simp only [saePkEvilTwinGame, famTrue, pkTestFamily, pkAlwaysTrueSig, pkProvSelf, EWin,
      OracleComp.interpret_pure, StateT.run_pure, pmf_norm, bitsToBytesBE?_bytesToBitsBE, hdk,
      saePkStaVerify, saeVerifyConfirm, SAEPKHashFamily.configAt, cAP, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Option.elim]
    congr 1
  have h2 : ProbComp.eval (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3 pkCtxSta
      (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EPWin 1) = PMF.pure true := by
    simp only [saePkPlusEvilTwinGame, famTrue, pkTestFamily, pkAlwaysTrueSig, pkProvSelf, EPWin,
      OracleComp.interpret_pure, StateT.run_pure, pmf_norm, bitsToBytesBE?_bytesToBitsBE, hdk,
      saePkPlusStaVerify, saeVerifyConfirm, SAEPKHashFamily.configAt, pkTestBundleWrap.unwrap_wrap,
      cAP, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.elim]
    congr 1
  have h3 : ProbComp.eval (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTriv .saev3 pkCtxSta
      (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EReplay 1) = PMF.pure false := by
    simp only [saePkEvilTwinGame, famTriv, pkTestFamily, pkTrivialWordSig, pkProvSelf, EReplay,
      OracleComp.interpret_bind, ProbOracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, WordSignatureScheme.signingOracle,
      SignatureScheme.signingOracleOf, pmf_norm, bitsToBytesBE?_bytesToBitsBE, hdk, Option.elim]
    simp [StateT.run, SignatureScheme.signingOracleOn, pmf_norm]
  have h4 : ProbComp.eval (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3 pkCtxSta
      (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EReflect 1) = PMF.pure false := by
    simp [saePkEvilTwinGame, famTrue, pkTestFamily, pkAlwaysTrueSig, pkProvSelf, EReflect,
      OracleComp.interpret_pure, StateT.run_pure, pmf_norm, pkDeriveKeys, msgA]
  exact ⟨by simp [Experiment.succProbability, h1, Game.succProbability],
    by simp [Experiment.succProbability, h2, Game.succProbability],
    by simp [Experiment.succProbability, h3, Game.succProbability],
    by simp [Experiment.succProbability, h4, Game.succProbability]⟩

private def pkSuffixFpHash (ssid bs : List Byte) : List Bool :=
  let pre := prependLen ssid
  if bs.take pre.length == pre then
    List.replicate 8 false ++ bytesToBitsBE (bs.drop pre.length) ++ List.replicate 32 false
  else List.replicate 40 true

private theorem computableInPolyTime_pkSuffixFpHash (ssid : List Byte) :
    ComputableInPolyTime (pkSuffixFpHash ssid) encByteList encBits := by
  have htake : ComputableInPolyTime (fun bs : List Byte => bs.take (prependLen ssid).length)
      encByteList encByteList :=
    ComputableInPolyTime.byteList_take' (by fun_prop) (ComputableInPolyTime.const _)
  have hdrop : ComputableInPolyTime (fun bs : List Byte => bs.drop (prependLen ssid).length)
      encByteList encByteList :=
    ComputableInPolyTime.byteList_drop' (by fun_prop) (ComputableInPolyTime.const _)
  realize_ppt [pkSuffixFpHash]

private def pkPweOfFp (fp : List Bool) : ZMod 7 :=
  if fp.foldl xor false then (2 : ZMod 7) else (1 : ZMod 7)

private theorem computableInPolyTime_pkPweOfFp :
    ComputableInPolyTime pkPweOfFp encBits pkEncZ7Bits := by
  have hpar : ComputableInPolyTime (fun fp : List Bool => fp.foldl xor false) encBits encBool :=
    ComputableInPolyTime.bitsFoldlWithInput xor (by fun_prop) (ComputableInPolyTime.const false)
  exact (ComputableInPolyTime.of_finite fun b : Bool => if b then (2 : ZMod 7) else 1).comp hpar

private def pkSuffixConfig (S : WordSignatureScheme) : SAEPKConfig 4 where
  sec := 1
  fpBits := 32
  fpHash := pkSuffixFpHash pkCtxSta.ssid
  sigScheme := S
  modWrap := ⟨fun _ m => m, fun _ c => some c, fun _ _ => rfl⟩
  bundleWrap := pkTestBundleWrap

private def pkHonestOfflinePwe {Dict : Type} (modOf : Dict → List Byte) (d : Dict)
    (kAp : List Byte) : ZMod 7 :=
  pkPweOfFp (saePkExpectedFp (pkSuffixFpHash pkCtxSta.ssid) 1 32 pkCtxSta.ssid (modOf d) kAp)

private def pkHonestOfflineKck {Dict : Type} (modOf : Dict → List Byte) (d : Dict)
    (kAp : List Byte) : BitString 4 :=
  let pwe := pkHonestOfflinePwe modOf d kAp
  (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta pwe pkSecA
    (commit pwe pkSecB)).elim (fun _ => false) Prod.fst

private def pkHonestOfflineKek {Dict : Type} (modOf : Dict → List Byte) (d : Dict)
    (kAp : List Byte) : BitString 4 :=
  let pwe := pkHonestOfflinePwe modOf d kAp
  (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta pwe pkSecA
    (commit pwe pkSecB)).elim (fun _ => false) Prod.snd

private theorem computableInPolyTime_pkHonestOfflineCommits {Dict : Type}
    (modOf : Dict → List Byte) (d : Dict) :
    ComputableInPolyTime
      (fun kAp : List Byte =>
        (commit (pkHonestOfflinePwe modOf d kAp) pkSecA,
          commit (pkHonestOfflinePwe modOf d kAp) pkSecB))
      encByteList (encProd (encCommitMsg pkEncZ7Bits pkEncZ7Bits)
        (encCommitMsg pkEncZ7Bits pkEncZ7Bits)) := by
  have hfp : ComputableInPolyTime
      (fun kAp : List Byte =>
        saePkExpectedFp (pkSuffixFpHash pkCtxSta.ssid) 1 32 pkCtxSta.ssid (modOf d) kAp)
      encByteList encBits := by
    have hmsg : ComputableInPolyTime
        (fun kAp : List Byte => lvCat [pkCtxSta.ssid, modOf d, kAp]) encByteList encByteList := by
      have _ := computableInPolyTime_lvCat
      realize_ppt
    have hdig := (computableInPolyTime_pkSuffixFpHash pkCtxSta.ssid).comp hmsg
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hdig (ComputableInPolyTime.const 8))
      (ComputableInPolyTime.const 32)
  have hpwe : ComputableInPolyTime (pkHonestOfflinePwe modOf d) encByteList pkEncZ7Bits :=
    computableInPolyTime_pkPweOfFp.comp hfp
  exact (ComputableInPolyTime.of_finite fun pwe : ZMod 7 =>
    (commit pwe pkSecA, commit pwe pkSecB)).comp hpwe

/-- Positive and negative offline modifier-dictionary recovery witnesses on `ZMod 7`:
honest `(d, kAp)`-dependent SAE-PK Dragonfly commits (verified non-constant in both `d` and `kAp`)
achieve probability `1` recovery under `pkTrivialWordSig` via `saepk_offline_modifier_recovery_ge`
on `Fin 4`, while both the colliding verifier `pkAlwaysTrueSig` and non-injective `modOf` under
honest `pkTrivialWordSig` drop recovery probability to `1 / 2 < 1` on `Fin 2`. -/
private example :
    let modOf4 : Fin 4 → List Byte := fun i => [⟨i.val, by omega⟩]
    let dict4 : List (Fin 4) := [0, 1, 2, 3]
    let modOf2 : Fin 2 → List Byte := fun i => [⟨i.val + 1, by omega⟩]
    let modConst : Fin 2 → List Byte := fun _ => [0x42]
    let dict2 : List (Fin 2) := [0, 1]
    let sta4 d kAp := commit (pkHonestOfflinePwe modOf4 d kAp) pkSecA
    let ap4 d kAp := commit (pkHonestOfflinePwe modOf4 d kAp) pkSecB
    let sta2 m d kAp := commit (pkHonestOfflinePwe m d kAp) pkSecA
    let ap2 m d kAp := commit (pkHonestOfflinePwe m d kAp) pkSecB
    sta4 0 [0x00] ≠ sta4 1 [0x00] ∧
    sta4 0 [0x00] ≠ sta4 0 [0x01] ∧
    Game.succProbability (saePkOfflineModifierRecoveryGame pkParamsZ7 pkKeySchedule
        (pkSuffixConfig pkTrivialWordSig) .saev3 pkCtxSta (pkHonestOfflineKck modOf4)
        (pkHonestOfflineKek modOf4) 1 sta4 ap4 modOf4 dict4 1) = 1 ∧
    Game.succProbability (saePkOfflineModifierRecoveryGame pkParamsZ7 pkKeySchedule
        (pkSuffixConfig pkAlwaysTrueSig) .saev3 pkCtxSta (pkHonestOfflineKck modOf2)
        (pkHonestOfflineKek modOf2) 1 (sta2 modOf2) (ap2 modOf2) modOf2 dict2 1) = (2 : ℝ≥0)⁻¹ ∧
    Game.succProbability (saePkOfflineModifierRecoveryGame pkParamsZ7 pkKeySchedule
        (pkSuffixConfig pkTrivialWordSig) .saev3 pkCtxSta (pkHonestOfflineKck modConst)
        (pkHonestOfflineKek modConst) 1 (sta2 modConst) (ap2 modConst) modConst dict2 1) =
      (2 : ℝ≥0)⁻¹ := by
  intro modOf4 dict4 modOf2 modConst dict2 sta4 ap4 sta2 ap2
  have hcover4 : ∀ d : Fin 4, d ∈ dict4 := by intro d; fin_cases d <;> decide
  have hinj4 : Function.Injective modOf4 := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp [modOf4] at h)
  have hba : ∀ keys ∈
      (ProbComp.eval ((pkSuffixConfig pkTrivialWordSig).sigScheme.keyGen 1)).support,
      (bitsToBytesBE? keys.1).isSome = true := by
    intro keys hk
    simp only [pkSuffixConfig, pkTrivialWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
    subst hk; simp
  have heuf0 (d : Fin 4) : Experiment.succProbability
      ((pkSuffixConfig pkTrivialWordSig).sigScheme.eufCmaGame
        (saePkOfflineFalseMatchForger pkParamsZ7 (pkSuffixConfig pkTrivialWordSig) pkCtxSta
          (sta4 d) (ap4 d) modOf4 dict4 (fun _ L => L) d) 1) = 0 := by
    have h0 : ProbComp.eval ((pkSuffixConfig pkTrivialWordSig).sigScheme.eufCmaGame
        (saePkOfflineFalseMatchForger pkParamsZ7 (pkSuffixConfig pkTrivialWordSig) pkCtxSta
          (sta4 d) (ap4 d) modOf4 dict4 (fun _ L => L) d) 1) = PMF.pure false := by
      fin_cases d
      all_goals
        simp only [WordSignatureScheme.eufCmaGame, saePkOfflineFalseMatchForger, pkSuffixConfig,
          pkTrivialWordSig, bind_map_left, OracleComp.interpret_bind,
          ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
          StateT.run_pure, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          pmf_norm, bitsToBytesBE?_bytesToBitsBE]
        simp only [StateT.run, SignatureScheme.signingOracleOn, ↓reduceIte, pmf_norm, dict4,
          modOf4, sta4, ap4, saePkOfflineFindSig, List.take_length, List.contains_eq_mem,
          List.mem_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        congr 1
    simp [Experiment.succProbability, h0, Game.succProbability]
  have hge := saepk_offline_modifier_recovery_ge pkParamsZ7 pkKeySchedule
    (pkSuffixConfig pkTrivialWordSig) .saev3 pkCtxSta (pkHonestOfflineKck modOf4)
    (pkHonestOfflineKek modOf4) 1 sta4 ap4 modOf4 dict4 (fun _ L => L) 1 hcover4 hinj4 hba
    (fun _ _ msg sig hsig => by
      simp only [pkSuffixConfig, pkTrivialWordSig, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hsig
      subst hsig; exact le_rfl)
  simp only [heuf0, Finset.sum_const_zero, mul_zero, tsub_zero] at hge
  refine ⟨by decide, by decide, le_antisymm (Game.succProbability_le_one _) hge,
    ENNReal.coe_injective ?_, ENNReal.coe_injective ?_⟩
  · simp only [Game.coe_succProbability_ennreal, saePkOfflineModifierRecoveryGame,
      saePkOfflineModifierRecoverySingleGame, pkSuffixConfig, pkAlwaysTrueSig, saePkApConfirm,
      saePkOfflineDictSearch, saePkOfflineModifierTest, dict2, List.find?, pmf_norm, PMF.bind_apply,
      tsum_fintype, PMF.uniformOfFintype_apply, Fin.sum_univ_two, Fin.isValue,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
    simp
  · simp only [Game.coe_succProbability_ennreal, saePkOfflineModifierRecoveryGame,
      saePkOfflineModifierRecoverySingleGame, pkSuffixConfig, pkTrivialWordSig, saePkApConfirm,
      saePkOfflineDictSearch, saePkOfflineModifierTest, modConst, dict2, List.find?, pmf_norm,
      PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fin.sum_univ_two, Fin.isValue,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
      bitsToBytesBE?_bytesToBitsBE, SAESessionCtx.peerCtx, beq_self_eq_true]
    simp

/-- Positive `SAE-PK+` passive offline dictionary recovery witness on `ZMod 7`, `Fin 4`: the bound
from `saepkPlus_offline_dict_recovery_le` is strictly `< 1`. -/
private example :
    let pweOf : Fin 4 → ZMod 7 := fun i => ((i.val + 1 : ℕ) : ZMod 7)
    let mkBundleOf : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ _ => fun _ => false
    let F1 : SAEPKPlusPassiveView 7 4 4 (ZMod 7) → FunctionOracleComp Unit (Fin 4) :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure 0
    Experiment.succProbability
        (saePkPlusOfflineDictRecoveryGame (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7 pkEncZ7Bits
          .saev3 pkCtxSta 1 1 pweOf mkBundleOf F1) ≤
      (4 : ℝ≥0)⁻¹ + 4 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + (1 : ℝ≥0) / (7 : ℝ≥0) +
        (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) ∧
    ((4 : ℝ≥0)⁻¹ + 4 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + (1 : ℝ≥0) / (7 : ℝ≥0) +
        (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) < 1) := by
  intro pweOf mkBundleOf F1
  have hpwe : ∀ d : Fin 4, pweOf d ≠ 0 := by intro d; fin_cases d <;> decide
  have hQ1 : ∀ v, (F1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure 0 0
  have hddh (d : Fin 4) : ddhAdvantage 7 (pweOf d)
      (saePkPlusDdhDistinguisher (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7 pkEncZ7Bits .saev3
        pkCtxSta 1 1 8 (pweOf d) (mkBundleOf d) fun v => do
          let g ← F1 v; return decide (g = d)) = 0 := by
    have hfd : (fun v : SAEPKPlusPassiveView 7 4 4 (ZMod 7) =>
        F1 v >>= fun g => pure (decide (g = d))) =
        fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure (decide ((0 : Fin 4) = d)) := by
      funext _; simp [F1]
    rw [hfd]
    simp only [ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saePkPlusDdhDistinguisher, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, eval_roHandler, pmf_norm,
      PMF.bind_const, Game.advantage_self]
  have hsec := saepkPlus_offline_dict_recovery_le (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7
    pkEncZ7Bits .saev3 pkCtxSta 1 1 (ZMod.card 7) 8 pweOf hpwe (by decide) (by decide)
    mkBundleOf F1 hQ1
  simp only [hddh, Finset.sum_const_zero, mul_zero, add_zero, Fintype.card_fin] at hsec
  exact ⟨by simpa only [Nat.cast_one, Nat.cast_ofNat] using hsec, by norm_num⟩

/-- Checked concrete `IsPPTOn` witness on odd prime `ZMod 7` (`sampleWidth = 8`), proving
non-vacuity of `isPPTOn_saePkPlusDdhDistinguisher`. -/
private example :
    let mkB : CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ => fun _ => false
    let A0 : SAEPKPlusPassiveView 7 4 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    IsPPTOn (encProd pkEncZ7Bits (encProd pkEncZ7Bits pkEncZ7Bits)) encBool
      (fun t => saePkPlusDdhDistinguisher (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7 pkEncZ7Bits
        .saev3 pkCtxSta 1 1 8 (1 : ZMod 7) mkB A0 t.1 t.2.1 t.2.2) := by
  intro mkB A0
  exact isPPTOn_saePkPlusDdhDistinguisher (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7 pkEncZ7Bits
    .saev3 pkCtxSta 1 1 pkEncZ7Bits 8 (1 : ZMod 7)
    (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
    mkB (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.const false).isOraclePPTOn

private def pkDecodeSAEPKBundle : Decoder encSAEPKBundle :=
  (Decoder.pair Decoder.byteList (Decoder.pair Decoder.byteList Decoder.bits)).map
    (fun t => ⟨t.1, t.2.1, t.2.2⟩) (fun b => (b.modifier, b.kAp, b.keyAuth))
    (fun _ => rfl) (fun _ => rfl)

private def pkBitsToBytes (w : List Bool) : List Byte :=
  w.map fun bit => if bit then (1 : Byte) else 0

private theorem pkMapNeZero_pkBitsToBytes (w : List Bool) :
    (pkBitsToBytes w).map (fun byte : Byte => byte != 0) = w := by
  rw [pkBitsToBytes, List.map_map]
  have hfn : ((fun byte : Byte => byte != 0) ∘
      fun bit : Bool => if bit then (1 : Byte) else 0) = id := by
    funext bit
    cases bit <;> decide
  simp [hfn]

private theorem bytesToBitsBE_pkBitsToBytes (w : List Bool) :
    bytesToBitsBE (pkBitsToBytes w) =
      w.flatMap fun bit => byteBitsBE (if bit then (1 : Byte) else 0) := by
  induction w with
  | nil => rfl
  | cons bit tl ih =>
    rw [pkBitsToBytes, List.map_cons, bytesToBitsBE, List.flatMap_cons, ← pkBitsToBytes, ih]

private theorem computableInPolyTime_pkBitsToBytes :
    ComputableInPolyTime pkBitsToBytes encBits encByteList := by
  have hbit : ComputableInPolyTime
      (fun p : List Bool × Bool => byteBitsBE (if p.2 then (1 : Byte) else 0))
      (encProd encBits encBool) encBits := by
    realize_ppt
  have hflat := ComputableInPolyTime.flatMapToBitsWithInput
    (f := fun (_ : List Bool) (bit : Bool) => byteBitsBE (if bit then (1 : Byte) else 0))
    ComputableInPolyTime.bitsToList hbit
  exact hflat.of_enc_eq bytesToBitsBE_pkBitsToBytes

private def pkKeyedWrap {Plain : Type} (enc : Plain ↪ List Bool) (dec : Decoder enc) :
    SAEPKWrap 4 Plain where
  wrap kek x := pkBitsToBytes (List.ofFn kek ++ enc x)
  unwrap kek c :=
    let bits := c.map fun byte => byte != 0
    if bits.take 4 == List.ofFn kek then some (dec.decode (bits.drop 4)) else none
  unwrap_wrap kek x := by
    simp only [pkMapNeZero_pkBitsToBytes, List.take_left' (List.length_ofFn (f := kek)),
      List.drop_left' (List.length_ofFn (f := kek)), beq_self_eq_true, ↓reduceIte,
      dec.decode_enc]

private theorem computableInPolyTime_pkKeyedWrap_wrap {Plain : Type}
    (enc : Plain ↪ List Bool) (dec : Decoder enc) :
    ComputableInPolyTime (fun x : BitString 4 × Plain => (pkKeyedWrap enc dec).wrap x.1 x.2)
      (encProd (encBitString 4) enc) encByteList := by
  have _ := computableInPolyTime_pkBitsToBytes
  have _ : ComputableInPolyTime (fun x : Plain => enc x) enc encBits :=
    ComputableInPolyTime.encoding_comp (by realize_ppt : ComputableInPolyTime
      (id : Plain → Plain) enc enc)
  realize_ppt [pkKeyedWrap]

private theorem computableInPolyTime_pkKeyedWrap_unwrap {Plain : Type}
    (enc : Plain ↪ List Bool) (dec : Decoder enc) :
    ComputableInPolyTime (fun x : BitString 4 × List Byte => (pkKeyedWrap enc dec).unwrap x.1 x.2)
      (encProd (encBitString 4) encByteList) (encSilentOption enc) := by
  have _ : ComputableInPolyTime (fun c : List Byte => c.map fun byte => byte != 0)
      encByteList encBits :=
    ComputableInPolyTime.mapToBitsWithInput (f := fun _ (byte : Byte) => byte != 0)
      ComputableInPolyTime.byteListToFramed (by realize_ppt)
  have _ := dec.computableInPolyTime
  realize_ppt [pkKeyedWrap]

private def pkParamFpHash (ssid : List Byte) (d : ℕ) (bs : List Byte) : List Bool :=
  match parsePrependLen bs with
  | some (s, r1) =>
    match parsePrependLen r1 with
    | some (m, r2) =>
      match parsePrependLen r2 with
      | some (k, []) =>
        if s == ssid && m == k ++ leb128Encode d then
          List.replicate 8 false ++ (bytesToBitsBE k).take 8 ++ List.replicate 8 false
        else List.replicate 16 true
      | _ => List.replicate 16 true
    | none => List.replicate 16 true
  | none => List.replicate 16 true

private def pkParamFamily (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true) : SAEPKHashFamily ℕ 4 where
  setup n := pure n
  sec _ := 1
  fpBits _ := 8
  fpHash d := pkParamFpHash pkCtxSta.ssid d
  sigScheme := S
  modWrap := ⟨fun _ m => m, fun _ c => some c, fun _ _ => rfl⟩
  bundleWrap := pkKeyedWrap encSAEPKBundle pkDecodeSAEPKBundle
  keyGen_byteAligned := hba

/-- Negative CRHF witness: the constant-width `pkParamFamily` collapses every byte list failing
three nested `parsePrependLen` parses to `List.replicate 16 true`, so the constant `O(1)` PPT
finder outputting `(bytesToBitsBE [], bytesToBitsBE [0])` wins `collisionGameFor` with exact
probability `1` at every security parameter `n`, refuting `CollisionResistantForOn`. -/
private example (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true) :
    ¬ CollisionResistantForOn encUnary (fun n => ProbComp.eval ((pkParamFamily S hba).setup n))
      (fun d => saePkFullFpBitHash ((pkParamFamily S hba).fpHash d)
        ((pkParamFamily S hba).sec d) ((pkParamFamily S hba).fpBits d))
      saePkValidFpInput := by
  let C : CollisionFinderFor ℕ := fun _ _ => pure (bytesToBitsBE [], bytesToBitsBE [0])
  refine not_collisionResistantForOn_of_le_succProbability (c := 1) one_ne_zero C
    (ComputableInPolyTime.const (bytesToBitsBE [], bytesToBitsBE [0])).isPPTOn fun n => ?_
  have hcol : isCollisionFor (fun d => saePkFullFpBitHash (pkParamFpHash pkCtxSta.ssid d) 1 8)
      saePkValidFpInput n n (bytesToBitsBE []) (bytesToBitsBE [0]) = true := by
    refine isCollisionFor_eq_true_iff.mpr
      ⟨saePkValidFpInput_bytesToBitsBE .., saePkValidFpInput_bytesToBitsBE .., by decide, ?_⟩
    simp only [saePkFullFpBitHash_bytesToBitsBE, pkParamFpHash]
    have h0 : parsePrependLen ([] : List Byte) = none := by decide
    have h1 : parsePrependLen ([0] : List Byte) = some ([], []) := by decide
    simp [h0, h1]
  have hgame : collisionGameFor (fun m => ProbComp.eval ((pkParamFamily S hba).setup m))
      (fun d => saePkFullFpBitHash ((pkParamFamily S hba).fpHash d)
        ((pkParamFamily S hba).sec d) ((pkParamFamily S hba).fpBits d))
      saePkValidFpInput C n = PMF.pure true := by
    simp [collisionGameFor, Game.withSetup, collisionExperiment, pkParamFamily, C, pmf_norm, hcol]
  simp [hgame, Game.succProbability]

private def pkCrhfFpHash (H : List Bool → List Bool → List Bool)
    (ssid : List Byte) (k : List Bool) (bs : List Byte) : List Bool :=
  let pre := prependLen ssid
  if bs.take pre.length == pre then
    List.replicate 8 false ++ H k (bytesToBitsBE bs)
  else List.replicate 8 true ++ H k (bytesToBitsBE bs)

private theorem computableInPolyTime_pkCrhfFpHash {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) (ssid : List Byte) :
    ComputableInPolyTime (fun x : List Bool × List Byte => pkCrhfFpHash H ssid x.1 x.2)
      (encProd encBits encByteList) encBits := by
  have htake : ComputableInPolyTime
      (fun x : List Bool × List Byte => x.2.take (prependLen ssid).length)
      (encProd encBits encByteList) encByteList :=
    ComputableInPolyTime.byteList_take' (by fun_prop) (ComputableInPolyTime.const _)
  have hH' : ComputableInPolyTime (fun x : List Bool × List Byte => H x.1 (bytesToBitsBE x.2))
      (encProd encBits encByteList) encBits :=
    hH.comp ((by fun_prop : ComputableInPolyTime (fun x : List Bool × List Byte => x.1)
      (encProd encBits encByteList) encBits).prod (by realize_ppt))
  realize_ppt [pkCrhfFpHash]

private noncomputable def pkCrhfFamily (H : List Bool → List Bool → List Bool)
    (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true) : SAEPKHashFamily (List Bool) 4 where
  setup n := BitString.sampleList n
  sec _ := 1
  fpBits k := k.length
  fpHash k := pkCrhfFpHash H pkCtxSta.ssid k
  sigScheme := S
  modWrap := pkKeyedWrap encByteList Decoder.byteList
  bundleWrap := pkKeyedWrap encSAEPKBundle pkDecodeSAEPKBundle
  keyGen_byteAligned := hba

private def pkProvCrhf : ℕ → List Bool → List Byte → ProbComp (List Byte) :=
  fun _ k kAp => pure (kAp ++ leb128Encode k.length)

private theorem pkProvCrhf_valid {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true) :
    SAEPKProvisionValid (pkCrhfFamily H S hba) pkCtxSta.ssid pkProvCrhf := by
  intro n k _ keys _ kAp _ m hm
  simp only [pkProvCrhf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
  subst hm
  have hfp : pkCrhfFpHash H pkCtxSta.ssid k
        (lvCat [pkCtxSta.ssid, kAp ++ leb128Encode k.length, kAp]) =
      List.replicate 8 false ++
        H k (bytesToBitsBE (lvCat [pkCtxSta.ssid, kAp ++ leb128Encode k.length, kAp])) := by
    simp [pkCrhfFpHash, lvCat_cons]
  refine (saePkCheckFingerprint_eq_true_iff ..).mpr ⟨?_, ?_⟩
  · dsimp only [pkCrhfFamily]
    rw [hfp, List.length_append, List.length_replicate, hH.length_eq]
  · dsimp only [pkCrhfFamily, saePkFingerprint, saePkExpectedFp]
    have hle :
        (List.replicate 8 false ++
          H k (bytesToBitsBE (lvCat [pkCtxSta.ssid, kAp ++ leb128Encode k.length, kAp]))).length ≤
        8 * 1 + k.length := by
      rw [List.length_append, List.length_replicate, hH.length_eq]
    rw [hfp, List.take_of_length_le hle, List.drop_left' (by simp),
      List.take_of_length_le (by simp [hH.length_eq])]

private theorem isPPTOn_pkProvCrhf :
    IsPPTOn (encSAEPKProvisionInput encBits) encByteList
      (fun x => pkProvCrhf x.1 x.2.1 x.2.2) :=
  (ComputableInPolyTime.byteList_append' (by fun_prop)
    (computableInPolyTime_leb128Encode_unary.comp
      ((ComputableInPolyTime.length encBool).comp
        (show ComputableInPolyTime (fun x : ℕ × List Bool × List Byte => x.2.1)
          (encSAEPKProvisionInput encBits) encBits by fun_prop)))).isPPTOn

private theorem collisionResistantForOn_pkCrhfFamily {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true) :
    CollisionResistantForOn encBits
      (fun n => ProbComp.eval ((pkCrhfFamily H S hba).setup n))
      (fun k => saePkFullFpBitHash ((pkCrhfFamily H S hba).fpHash k)
        ((pkCrhfFamily H S hba).sec k) ((pkCrhfFamily H S hba).fpBits k))
      saePkValidFpInput := by
  have hdrop : ∀ (k : List Bool) (bs : List Byte),
      ((pkCrhfFpHash H pkCtxSta.ssid k bs).take (8 * 1 + k.length)).drop 8 =
        H k (bytesToBitsBE bs) := by
    intro k bs
    dsimp only [pkCrhfFpHash]
    split_ifs <;>
      rw [List.take_of_length_le (by simp [hH.length_eq]; omega), List.drop_left' (by simp)]
  simpa only [PMF.map_id, pkCrhfFamily] using
    hH.collisionResistant.of_map (f := fun _ => id)
      (H₂ := fun k => saePkFullFpBitHash (pkCrhfFpHash H pkCtxSta.ssid k) 1 k.length)
      (valid₂ := saePkValidFpInput) (ComputableInPolyTime.snd encUnary encBits)
      (Filter.Eventually.of_forall fun n k _ m₁ m₂ hm₁ hm₂ hdig => by
        simp only [saePkValidFpInput, Option.isSome_iff_exists] at hm₁ hm₂
        obtain ⟨bs₁, hbs₁⟩ := hm₁
        obtain ⟨bs₂, hbs₂⟩ := hm₂
        have h1 := bytesToBitsBE_of_bitsToBytesBE?_eq_some hbs₁
        have h2 := bytesToBitsBE_of_bitsToBytesBE?_eq_some hbs₂
        rw [← h1, ← h2] at hdig ⊢
        have heq := congrArg (List.drop 8) hdig
        simp only [saePkFullFpBitHash_bytesToBitsBE, hdrop] at heq
        exact ⟨rfl, rfl, heq⟩)

private def pkWitnessEvilTwin : SAEPKEvilTwinForger (List Bool) 7 4 (ZMod 7) :=
  fun inp => do
    let pwe := pkPweOfFp inp.expectedFp
    let apMsg :=
      if inp.pkAp.headD false then commit pwe pkSecB else commit pwe (pkSecBAlt true)
    let kek : BitString 4 :=
      (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta pwe pkSecA apMsg).elim
        (fun _ => false) Prod.snd
    let q := inp.param ++ inp.pkAp ++ bytesToBitsBE inp.modifier ++ inp.expectedFp
    let sig ←
      List.take (inp.secParam + inp.param.length + q.length) <$> ProbOracleComp.query ((), q)
    return ⟨apMsg, inp.param.length,
      ⟨fun _ => false, inp.modifier, sig,
        (pkKeyedWrap encByteList Decoder.byteList).wrap kek inp.modifier⟩⟩

private def pkWitnessPlusEvilTwin : SAEPKPlusEvilTwinForger (List Bool) 7 4 (ZMod 7) :=
  fun inp => do
    let pwe := pkPweOfFp inp.expectedFp
    let apMsg :=
      if inp.pkAp.headD false then commit pwe pkSecB else commit pwe (pkSecBAlt true)
    let kek : BitString 4 :=
      (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta pwe pkSecA apMsg).elim
        (fun _ => false) Prod.snd
    let q := inp.param ++ inp.pkAp ++ bytesToBitsBE inp.modifier ++ inp.expectedFp
    let sig ←
      List.take (inp.secParam + inp.param.length + q.length) <$> ProbOracleComp.query ((), q)
    return ⟨apMsg, inp.param.length, ⟨fun _ => false,
      (pkKeyedWrap encSAEPKBundle pkDecodeSAEPKBundle).wrap kek ⟨inp.modifier, inp.modifier, sig⟩⟩⟩

private theorem isOraclePPTOn_pkWitnessQuery :
    IsOraclePPTOn (Operation := Unit)
      (encSAEPKEvilTwinInput encBits pkEncZ7Bits pkEncZ7Bits) encBits
      (fun inp =>
        let q := inp.param ++ inp.pkAp ++ bytesToBitsBE inp.modifier ++ inp.expectedFp
        List.take (inp.secParam + inp.param.length + q.length) <$>
          ProbOracleComp.query ((), q)) := by
  let encIn := encSAEPKEvilTwinInput encBits pkEncZ7Bits pkEncZ7Bits
  have hreq : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) =>
        inp.param ++ inp.pkAp ++ bytesToBitsBE inp.modifier ++ inp.expectedFp)
      encIn encBits := by
    realize_ppt
  have hlenK : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) => inp.param.length) encIn encUnary :=
    (ComputableInPolyTime.length encBool).comp (by fun_prop)
  have hlim : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) =>
        inp.secParam + inp.param.length +
          (inp.param ++ inp.pkAp ++ bytesToBitsBE inp.modifier ++ inp.expectedFp).length)
      encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (by fun_prop) hlenK)
      ((ComputableInPolyTime.length encBool).comp hreq)
  exact IsOraclePPTOn.query_take () hreq hlim

private theorem isOraclePPTOn_pkWitnessMap {α : Type} {encOut : α ↪ List Bool}
    (f : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) → List Bool → α)
    (hf :
      let encIn := encSAEPKEvilTwinInput encBits pkEncZ7Bits pkEncZ7Bits
      ComputableInPolyTime
        (fun p : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) × List Bool => p.1.param.length)
        (encProd encIn encBits) encNat →
      ComputableInPolyTime
        (fun p : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) × List Bool =>
          if p.1.pkAp.headD false then commit (pkPweOfFp p.1.expectedFp) pkSecB
          else commit (pkPweOfFp p.1.expectedFp) (pkSecBAlt true))
        (encProd encIn encBits) (encCommitMsg pkEncZ7Bits pkEncZ7Bits) →
      ComputableInPolyTime
        (fun p : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) × List Bool =>
          (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta
            (pkPweOfFp p.1.expectedFp) pkSecA
            (if p.1.pkAp.headD false then commit (pkPweOfFp p.1.expectedFp) pkSecB
              else commit (pkPweOfFp p.1.expectedFp) (pkSecBAlt true))).elim
            (fun _ => false) Prod.snd)
        (encProd encIn encBits) (encBitString 4) →
      ComputableInPolyTime
        (fun _ : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) × List Bool =>
          (fun _ => false : BitString 4))
        (encProd encIn encBits) (encBitString 4) →
      ComputableInPolyTime (fun p => f p.1 p.2) (encProd encIn encBits) encOut) :
    IsOraclePPTOn (encSAEPKEvilTwinInput encBits pkEncZ7Bits pkEncZ7Bits) encOut
      (fun inp =>
        let q := inp.param ++ inp.pkAp ++ bytesToBitsBE inp.modifier ++ inp.expectedFp
        List.take (inp.secParam + inp.param.length + q.length) <$> ProbOracleComp.query ((), q) >>=
          fun sig => pure (f inp sig)) := by
  let encIn := encSAEPKEvilTwinInput encBits pkEncZ7Bits pkEncZ7Bits
  have hhead : ComputableInPolyTime
      (fun p : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) × List Bool => p.1.pkAp.headD false)
      (encProd encIn encBits) encBool := by realize_ppt
  have hpwe : ComputableInPolyTime
      (fun p : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) × List Bool => pkPweOfFp p.1.expectedFp)
      (encProd encIn encBits) pkEncZ7Bits :=
    computableInPolyTime_pkPweOfFp.comp (by fun_prop)
  have hap : ComputableInPolyTime
      (fun p : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) × List Bool =>
        if p.1.pkAp.headD false then commit (pkPweOfFp p.1.expectedFp) pkSecB
        else commit (pkPweOfFp p.1.expectedFp) (pkSecBAlt true))
      (encProd encIn encBits) (encCommitMsg pkEncZ7Bits pkEncZ7Bits) :=
    (ComputableInPolyTime.of_finite fun x : Bool × ZMod 7 =>
      if x.1 then commit x.2 pkSecB else commit x.2 (pkSecBAlt true)).comp (hhead.prod hpwe)
  have hkek : ComputableInPolyTime
      (fun p : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) × List Bool =>
        (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta
          (pkPweOfFp p.1.expectedFp) pkSecA
          (if p.1.pkAp.headD false then commit (pkPweOfFp p.1.expectedFp) pkSecB
            else commit (pkPweOfFp p.1.expectedFp) (pkSecBAlt true))).elim
          (fun _ => false) Prod.snd)
      (encProd encIn encBits) (encBitString 4) :=
    (ComputableInPolyTime.of_finite fun x : ZMod 7 × CommitMsg 7 (ZMod 7) =>
      (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta x.1 pkSecA x.2).elim
        (fun _ => false) Prod.snd).comp (hpwe.prod hap)
  have hsc : ComputableInPolyTime
      (fun p : SAEPKEvilTwinInput (List Bool) 7 (ZMod 7) × List Bool => p.1.param.length)
      (encProd encIn encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encBool).comp (by fun_prop))
  exact (isOraclePPTOn_pkWitnessQuery.map_with (f := f)
    (hf hsc hap hkek (ComputableInPolyTime.const _))).of_eq fun _ => by
    simp only [map_eq_bind_pure_comp, Function.comp_def]

private theorem isOraclePPTOn_pkWitnessEvilTwin :
    IsOraclePPTOn (encSAEPKEvilTwinInput encBits pkEncZ7Bits pkEncZ7Bits)
      (encSAEPKEvilTwinOutput (bConfirm := 4) pkEncZ7Bits pkEncZ7Bits) pkWitnessEvilTwin :=
  isOraclePPTOn_pkWitnessMap _ fun _ _ _ _ => by
    have _ := computableInPolyTime_pkKeyedWrap_wrap encByteList Decoder.byteList
    realize_ppt

private theorem isOraclePPTOn_pkWitnessPlusEvilTwin :
    IsOraclePPTOn (encSAEPKEvilTwinInput encBits pkEncZ7Bits pkEncZ7Bits)
      (encSAEPKPlusEvilTwinOutput (bConfirm := 4) pkEncZ7Bits pkEncZ7Bits) pkWitnessPlusEvilTwin :=
  isOraclePPTOn_pkWitnessMap _ fun _ _ _ _ => by
    have _ := computableInPolyTime_pkKeyedWrap_wrap encSAEPKBundle pkDecodeSAEPKBundle
    realize_ppt

private noncomputable def pkTwoKeySig (b0 b1 : Byte) : WordSignatureScheme where
  keyGen _ := do
    let b ← ProbComp.uniform Bool
    return (bytesToBitsBE [if b then b1 else b0], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := by
    have _ : ComputableInPolyTime
        (fun b : Bool => (bytesToBitsBE [if b then b1 else b0], ([] : List Bool)))
        encBool (encProd encBits encBits) := ComputableInPolyTime.of_finite _
    realize_ppt
  sign_ppt := (ComputableInPolyTime.const []).isPPTOn
  verify_polyTime := ComputableInPolyTime.const true
  verify_sign _ _ _ _ _ _ _ := rfl

/-- Adaptive-commit witness where `E`'s chosen `forged.apMsg` varies with `pkAp` (selecting
`commit 1 pkSecB` vs `commit 1 (pkSecBAlt true)` with distinct victim-STA derived `(kck, kek)`):
under `pkTwoKeySig 0x00 0x80`, `E` wins both `saePkEvilTwinGame` and `saePkPlusEvilTwinGame` with
exact probability `1` against dynamic `pkDeriveKeys`, whereas statically fixing `(kck, kek)` to
`msgB`'s keys drops `E`'s success probability to `1 / 2`. -/
private example :
    let fam2 : SAEPKHashFamily Unit 4 :=
      { pkTestFamily (pkTwoKeySig 0x00 0x80) fun _ _ hk => by
          simp only [pkTwoKeySig, pmf_norm, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hk
          obtain ⟨b, _, rfl⟩ := hk
          simp
        with
          modWrap := pkKeyedWrap encByteList Decoder.byteList
          bundleWrap := pkKeyedWrap encSAEPKBundle pkDecodeSAEPKBundle }
    let msgA := commit (1 : ZMod 7) pkSecA
    let msgB := commit (1 : ZMod 7) pkSecB
    let msgB2 := commit (1 : ZMod 7) (pkSecBAlt true)
    let EAdapt : SAEPKEvilTwinForger Unit 7 4 (ZMod 7) := fun inp =>
      let apMsg := if inp.pkAp.headD false then msgB else msgB2
      let dk := (pkDeriveKeys apMsg).getD (fun _ => false, fun _ => false)
      let cAP := saeMakeConfirm pkParamsZ7 pkKeySchedule .saev3 pkCtxSta.peerCtx dk.1 1 apMsg
        inp.staMsg
      let kAp : List Byte := if inp.pkAp.headD false then [0x80] else [0x00]
      pure ⟨apMsg, 1, ⟨cAP, kAp, [],
        (pkKeyedWrap encByteList Decoder.byteList).wrap dk.2 inp.modifier⟩⟩
    let EPAdapt : SAEPKPlusEvilTwinForger Unit 7 4 (ZMod 7) := fun inp =>
      let apMsg := if inp.pkAp.headD false then msgB else msgB2
      let dk := (pkDeriveKeys apMsg).getD (fun _ => false, fun _ => false)
      let cAP := saeMakeConfirm pkParamsZ7 pkKeySchedule .saev3 pkCtxSta.peerCtx dk.1 1 apMsg
        inp.staMsg
      let kAp : List Byte := if inp.pkAp.headD false then [0x80] else [0x00]
      pure ⟨apMsg, 1, ⟨cAP,
        (pkKeyedWrap encSAEPKBundle pkDecodeSAEPKBundle).wrap dk.2 ⟨inp.modifier, kAp, []⟩⟩⟩
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule fam2 .saev3 pkCtxSta
        (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EAdapt 1) = 1 ∧
    Experiment.succProbability (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule fam2 .saev3
        pkCtxSta (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EPAdapt 1) = 1 ∧
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule fam2 .saev3 pkCtxSta
        (fun _ => msgA) (fun _ _ => pkDeriveKeys msgB) pkProvSelf EAdapt 1) = (2 : ℝ≥0)⁻¹ := by
  intro fam2 msgA msgB msgB2 EAdapt EPAdapt
  have h80 : (bytesToBitsBE [(0x80 : Byte)]).head?.getD false = true := by decide
  have h00 : (bytesToBitsBE [(0x00 : Byte)]).head?.getD false = false := by decide
  have h1 : ProbComp.eval (saePkEvilTwinGame pkParamsZ7 pkKeySchedule fam2 .saev3 pkCtxSta
      (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EAdapt 1) = PMF.pure true := by
    simp only [saePkEvilTwinGame, fam2, pkTestFamily, pkTwoKeySig, pkProvSelf, EAdapt,
      OracleComp.interpret_pure, StateT.run_pure, pmf_norm, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)).trans
      (PMF.bind_const _ _)
    cases b with
    | false => simp [h00, msgB2, pkDeriveKeys_msgB2, pmf_norm, saePkStaVerify, saeVerifyConfirm,
        SAEPKHashFamily.configAt, pkNonConstFpHash_check]
    | true => simp [h80, msgB, pkDeriveKeys_msgB, pmf_norm, saePkStaVerify, saeVerifyConfirm,
        SAEPKHashFamily.configAt, pkNonConstFpHash_check]
  have h2 : ProbComp.eval (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule fam2 .saev3 pkCtxSta
      (fun _ => msgA) (fun _ => pkDeriveKeys) pkProvSelf EPAdapt 1) = PMF.pure true := by
    simp only [saePkPlusEvilTwinGame, fam2, pkTestFamily, pkTwoKeySig, pkProvSelf,
      EPAdapt, OracleComp.interpret_pure, StateT.run_pure, pmf_norm, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)).trans
      (PMF.bind_const _ _)
    cases b with
    | false => simp [h00, msgB2, pkDeriveKeys_msgB2, pmf_norm, saePkPlusStaVerify, saeVerifyConfirm,
        SAEPKHashFamily.configAt, pkNonConstFpHash_check]
    | true => simp [h80, msgB, pkDeriveKeys_msgB, pmf_norm, saePkPlusStaVerify, saeVerifyConfirm,
        SAEPKHashFamily.configAt, pkNonConstFpHash_check]
  have h3 : ProbComp.eval (saePkEvilTwinGame pkParamsZ7 pkKeySchedule fam2 .saev3 pkCtxSta
      (fun _ => msgA) (fun _ _ => pkDeriveKeys msgB) pkProvSelf EAdapt 1) =
      PMF.uniformOfFintype Bool := by
    simp only [saePkEvilTwinGame, fam2, pkTestFamily, pkTwoKeySig, pkProvSelf, EAdapt,
      OracleComp.interpret_pure, StateT.run_pure, pmf_norm, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)).trans
      (PMF.bind_pure _)
    cases b with
    | true => simp [h80, msgB, pkDeriveKeys_msgB, pmf_norm, saePkStaVerify, saeVerifyConfirm,
        SAEPKHashFamily.configAt, pkNonConstFpHash_check]
    | false =>
      have hbad : (pkKeyedWrap encByteList Decoder.byteList).unwrap
          (pkKeySchedule.kdfSAEPK (encZ7 (3 : ZMod 7))
            (saeKdfContext pkParamsZ7 .saev3 pkCtxSta (commit (1 : ZMod 7) pkSecA)
              (commit (1 : ZMod 7) pkSecB))).2.2
          ((pkKeyedWrap encByteList Decoder.byteList).wrap
            (pkKeySchedule.kdfSAEPK (encZ7 (1 : ZMod 7))
              (saeKdfContext pkParamsZ7 .saev3 pkCtxSta (commit (1 : ZMod 7) pkSecA)
                (commit (1 : ZMod 7) (pkSecBAlt true)))).2.2 [0x00]) = none := by
        simp only [pkKeyedWrap, pkMapNeZero_pkBitsToBytes,
          List.take_left' (List.length_ofFn (f := _)), beq_iff_eq, ite_eq_right_iff]
        intro h
        have h2 := congrArg (fun f : BitString 4 => f ⟨2, by omega⟩) (List.ofFn_injective h)
        simp only [pkKeySchedule, encZ7, bytesToBitsBE, byteBitsBE, BitString.ofList,
          List.cons_append, List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_drop] at h2
        rw [List.getElem?_append_left (by decide), List.getElem?_append_left (by decide)] at h2
        exact absurd h2 (by decide)
      simp [h00, msgB, msgB2, pkDeriveKeys_msgB, pkDeriveKeys_msgB2, hbad, pmf_norm]
  refine ⟨by simp [Experiment.succProbability, h1, Game.succProbability],
    by simp [Experiment.succProbability, h2, Game.succProbability],
    ENNReal.coe_injective ?_⟩
  simp [Experiment.succProbability, h3, PMF.uniformOfFintype_apply]

private theorem computableInPolyTime_pkKeySchedule_kdfSAEPK :
    ComputableInPolyTime (fun y : List Byte × List Byte => pkKeySchedule.kdfSAEPK y.1 y.2)
      (encProd encByteList encByteList) (encSAEPKKdfOutput 4 4 4) := by
  have _ := (Decoder.bitString 4).computableInPolyTime
  realize_ppt [pkKeySchedule]

private theorem computableInPolyTime_pkDeriveShared :
    ComputableInPolyTime
      (fun x : ZMod 7 × CommitMsg 7 (ZMod 7) => deriveSharedGroup x.1 pkSecA.rand x.2)
      (encProd pkEncZ7Bits (encCommitMsg pkEncZ7Bits pkEncZ7Bits)) pkEncZ7Bits :=
  ComputableInPolyTime.of_finite _

private theorem pkTrivialWordSig_byteAligned :
    ∀ n, ∀ keys ∈ (ProbComp.eval (pkTrivialWordSig.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true := fun _ _ hk => by
  simp only [pkTrivialWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
  subst hk; simp

/-- Non-vacuity witness exercising the keyed `SAEPKHashFamily` (`Param := List Bool`,
`setup := BitString.sampleList`), `expectedFp`-dependent PWE derivation `pkPweOfFp`,
polynomial-time `saePkExpectedFp` / `saePkStaVerify` / `saePkPlusStaVerify`, all four PPT /
oracle-PPT reduction certificates, and both asymptotic victim-STA headlines
(`saepk_evilTwin_unforgeable_sta` and `saepkPlus_evilTwin_unforgeable_sta`) under standard
`S.EUFCMA` and `HashFamily H`. -/
private example :
    let staOf (fp : List Bool) := commit (pkPweOfFp fp) pkSecA
    let dkOf (fp : List Bool) :=
      saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta (pkPweOfFp fp) pkSecA
    let fam := pkCrhfFamily (fun k _ => k) pkTrivialWordSig pkTrivialWordSig_byteAligned
    ComputableInPolyTime
      (fun x : SAEPKStaVerifyInput (List Bool) 7 4 4 (ZMod 7) (SAEPKConfirmPayload 4) =>
        saePkStaVerify pkParamsZ7 pkKeySchedule (fam.configAt x.param) .saev3 pkCtxSta x.kck x.kek
          x.scAP x.staMsg x.apMsg x.expectedFp x.payload)
      (encSAEPKStaVerifyInput encBits pkEncZ7Bits pkEncZ7Bits encSAEPKConfirmPayload) encBool ∧
    ComputableInPolyTime
      (fun x : SAEPKStaVerifyInput (List Bool) 7 4 4 (ZMod 7) (SAEPKPlusConfirmPayload 4) =>
        saePkPlusStaVerify pkParamsZ7 pkKeySchedule (fam.configAt x.param) .saev3 pkCtxSta x.kck
          x.kek x.scAP x.staMsg x.apMsg x.expectedFp x.payload)
      (encSAEPKStaVerifyInput encBits pkEncZ7Bits pkEncZ7Bits encSAEPKPlusConfirmPayload)
      encBool ∧
    IsOraclePPT (encProd encBits encBits)
      (saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta staOf dkOf pkProvCrhf pkWitnessEvilTwin) ∧
    IsOraclePPT (encProd encBits encBits)
      (saePkPlusEvilTwinToSigForger pkParamsZ7 fam pkCtxSta staOf dkOf pkProvCrhf
        pkWitnessPlusEvilTwin) ∧
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => saePkEvilTwinToFpCollision fam pkCtxSta staOf dkOf pkProvCrhf pkWitnessEvilTwin
        p.1 p.2) ∧
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => saePkPlusEvilTwinToFpCollision fam pkCtxSta staOf dkOf pkProvCrhf
        pkWitnessPlusEvilTwin p.1 p.2) ∧
    (∀ (H : List Bool → List Bool → List Bool) (S : WordSignatureScheme)
      (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
        (bitsToBytesBE? keys.1).isSome = true),
      HashFamily H → S.EUFCMA →
      Negligible (fun n => Experiment.succProbability
        (saePkEvilTwinGame pkParamsZ7 pkKeySchedule (pkCrhfFamily H S hba) .saev3 pkCtxSta
          staOf dkOf pkProvCrhf pkWitnessEvilTwin n)) ∧
      Negligible (fun n => Experiment.succProbability
        (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule (pkCrhfFamily H S hba) .saev3 pkCtxSta
          staOf dkOf pkProvCrhf pkWitnessPlusEvilTwin n))) := by
  intro staOf dkOf fam
  have hencG : ComputableInPolyTime pkParamsZ7.encode pkEncZ7Bits encByteList :=
    ComputableInPolyTime.of_finite _
  have hMac : ComputableInPolyTime
      (fun y : BitString 4 × List Byte => pkKeySchedule.confirmMac y.1 y.2)
      (encProd (encBitString 4) encByteList) (encBitString 4) := by
    have _ := (Decoder.bitString 4).computableInPolyTime
    realize_ppt [pkKeySchedule]
  have hModU := computableInPolyTime_pkKeyedWrap_unwrap encByteList Decoder.byteList
  have hBunU := computableInPolyTime_pkKeyedWrap_unwrap encSAEPKBundle pkDecodeSAEPKBundle
  have hSec : ComputableInPolyTime fam.sec encBits encUnary := ComputableInPolyTime.const 1
  have hFpB : ComputableInPolyTime fam.fpBits encBits encUnary :=
    ComputableInPolyTime.length encBool
  have hFpH : ComputableInPolyTime (fun x : List Bool × List Byte => fam.fpHash x.1 x.2)
      (encProd encBits encByteList) encBits :=
    computableInPolyTime_pkCrhfFpHash (H := fun k _ => k)
      (ComputableInPolyTime.fst encBits encBits) pkCtxSta.ssid
  have hSta : ComputableInPolyTime staOf encBits (encCommitMsg pkEncZ7Bits pkEncZ7Bits) :=
    (ComputableInPolyTime.of_finite fun pwe : ZMod 7 => commit pwe pkSecA).comp
      computableInPolyTime_pkPweOfFp
  have hDk : ComputableInPolyTime (fun x : List Bool × CommitMsg 7 (ZMod 7) => dkOf x.1 x.2)
      (encProd encBits (encCommitMsg pkEncZ7Bits pkEncZ7Bits)) (encSAEPKDerivedKeys 4 4) :=
    (ComputableInPolyTime.of_finite fun x : ZMod 7 × CommitMsg 7 (ZMod 7) =>
      saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta x.1 pkSecA x.2).comp
      ((computableInPolyTime_pkPweOfFp.comp (by fun_prop)).prod (by fun_prop))
  exact ⟨
    computableInPolyTime_saePkStaVerify pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta
      hSec hFpB hFpH hMac hencG hModU,
    computableInPolyTime_saePkPlusStaVerify pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta
      hSec hFpB hFpH hMac hencG hBunU,
    isOraclePPT_saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta staOf dkOf pkProvCrhf
      isPPTOn_sampleList isPPTOn_pkProvCrhf hSec hFpB hFpH hSta hDk hModU hencG
      isOraclePPTOn_pkWitnessEvilTwin,
    isOraclePPT_saePkPlusEvilTwinToSigForger pkParamsZ7 fam pkCtxSta staOf dkOf pkProvCrhf
      isPPTOn_sampleList isPPTOn_pkProvCrhf hSec hFpB hFpH hSta hDk hBunU hencG
      isOraclePPTOn_pkWitnessPlusEvilTwin,
    isPPTOn_saePkEvilTwinToFpCollision fam pkCtxSta staOf dkOf pkProvCrhf isPPTOn_pkProvCrhf
      hSec hFpB hFpH hSta hDk hModU isOraclePPTOn_pkWitnessEvilTwin,
    isPPTOn_saePkPlusEvilTwinToFpCollision fam pkCtxSta staOf dkOf pkProvCrhf isPPTOn_pkProvCrhf
      hSec hFpB hFpH hSta hDk hBunU isOraclePPTOn_pkWitnessPlusEvilTwin,
    fun H S hba hH hEuf => ⟨
      saepk_evilTwin_unforgeable_sta pkParamsZ7 pkKeySchedule (pkCrhfFamily H S hba) .saev3
        pkCtxSta pkPweOfFp pkSecA pkProvCrhf hEuf (collisionResistantForOn_pkCrhfFamily hH S hba)
        (pkProvCrhf_valid hH S hba) isPPTOn_sampleList isPPTOn_pkProvCrhf
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.length encBool)
        (computableInPolyTime_pkCrhfFpHash hH.polyTime pkCtxSta.ssid)
        computableInPolyTime_pkPweOfFp (ComputableInPolyTime.of_finite _)
        computableInPolyTime_pkDeriveShared hencG hencG computableInPolyTime_pkKeySchedule_kdfSAEPK
        hModU pkWitnessEvilTwin isOraclePPTOn_pkWitnessEvilTwin,
      saepkPlus_evilTwin_unforgeable_sta pkParamsZ7 pkKeySchedule (pkCrhfFamily H S hba) .saev3
        pkCtxSta pkPweOfFp pkSecA pkProvCrhf hEuf (collisionResistantForOn_pkCrhfFamily hH S hba)
        (pkProvCrhf_valid hH S hba) isPPTOn_sampleList isPPTOn_pkProvCrhf
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.length encBool)
        (computableInPolyTime_pkCrhfFpHash hH.polyTime pkCtxSta.ssid)
        computableInPolyTime_pkPweOfFp (ComputableInPolyTime.of_finite _)
        computableInPolyTime_pkDeriveShared hencG hencG computableInPolyTime_pkKeySchedule_kdfSAEPK
        hBunU pkWitnessPlusEvilTwin isOraclePPTOn_pkWitnessPlusEvilTwin⟩⟩

private def pkLeakyPrefix (ssid : List Byte) (skOf : ℕ → List Byte → List Bool)
    (skLen : ℕ → ℕ) (d : ℕ × List Bool) (bs : List Byte) : List Bool :=
  match parsePrependLen bs with
  | some (s, r1) =>
    match parsePrependLen r1 with
    | some (m, r2) =>
      match parsePrependLen r2 with
      | some (kAp, []) =>
        if s == ssid && m == kAp ++ leb128Encode d.2.length then
          let sk := skOf d.1 kAp
          List.replicate 8 false ++ sk.take (skLen d.1) ++
            List.replicate (skLen d.1 - sk.length) false
        else List.replicate (8 + skLen d.1) true
      | _ => List.replicate (8 + skLen d.1) true
    | none => List.replicate (8 + skLen d.1) true
  | none => List.replicate (8 + skLen d.1) true

private theorem length_pkLeakyPrefix (ssid : List Byte) (skOf : ℕ → List Byte → List Bool)
    (skLen : ℕ → ℕ) (n : ℕ) (k : List Bool) (bs : List Byte) :
    (pkLeakyPrefix ssid skOf skLen (n, k) bs).length = 8 + skLen n := by
  unfold pkLeakyPrefix
  dsimp only
  repeat (first | split | exact List.length_replicate |
    (simp only [List.length_append, List.length_replicate, List.length_take]; omega))

private def pkLeakyFpHash (H : List Bool → List Bool → List Bool)
    (ssid : List Byte) (skOf : ℕ → List Byte → List Bool) (skLen : ℕ → ℕ)
    (d : ℕ × List Bool) (bs : List Byte) : List Bool :=
  pkLeakyPrefix ssid skOf skLen d bs ++ H d.2 (bytesToBitsBE bs)

private noncomputable def pkLeakyFamily (H : List Bool → List Bool → List Bool)
    (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (skOf : ℕ → List Byte → List Bool) (skLen : ℕ → ℕ) : SAEPKHashFamily (ℕ × List Bool) 4 where
  setup n := (n, ·) <$> BitString.sampleList n
  sec _ := 1
  fpBits d := skLen d.1 + d.2.length
  fpHash d := pkLeakyFpHash H pkCtxSta.ssid skOf skLen d
  sigScheme := S
  modWrap := pkKeyedWrap encByteList Decoder.byteList
  bundleWrap := pkKeyedWrap encSAEPKBundle pkDecodeSAEPKBundle
  keyGen_byteAligned := hba

private def pkProvLeaky : ℕ → (ℕ × List Bool) → List Byte → ProbComp (List Byte) :=
  fun _ d kAp => pure (kAp ++ leb128Encode d.2.length)

private theorem pkLeakyFpHash_provisioned (H : List Bool → List Bool → List Bool)
    (skOf : ℕ → List Byte → List Bool) (skLen : ℕ → ℕ) (n : ℕ) (k : List Bool) (kAp : List Byte)
    (hlen : (skOf n kAp).length = skLen n) :
    pkLeakyFpHash H pkCtxSta.ssid skOf skLen (n, k)
        (lvCat [pkCtxSta.ssid, kAp ++ leb128Encode k.length, kAp]) =
      List.replicate 8 false ++ skOf n kAp ++
        H k (bytesToBitsBE (lvCat [pkCtxSta.ssid, kAp ++ leb128Encode k.length, kAp])) := by
  have hlast : parsePrependLen (prependLen kAp) = some (kAp, []) := by
    simpa only [List.append_nil] using parsePrependLen_append kAp []
  simp [pkLeakyFpHash, pkLeakyPrefix, lvCat_cons, lvCat_nil, parsePrependLen_append, hlast, hlen]

private theorem pkProvLeaky_valid {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (skOf : ℕ → List Byte → List Bool) (skLen : ℕ → ℕ)
    (hsk : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ kAp,
      bitsToBytesBE? keys.1 = some kAp → skOf n kAp = keys.2 ∧ keys.2.length = skLen n) :
    SAEPKProvisionValid (pkLeakyFamily H S hba skOf skLen) pkCtxSta.ssid pkProvLeaky := by
  intro n d hd keys hkeys kAp hdec m hm
  simp only [pkLeakyFamily, ProbComp.eval_map, PMF.mem_support_map_iff] at hd
  obtain ⟨k, _, rfl⟩ := hd
  simp only [pkProvLeaky, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
  subst hm
  obtain ⟨hskEq, hskL⟩ := hsk n keys hkeys kAp hdec
  have hfp := pkLeakyFpHash_provisioned H skOf skLen n k kAp (hskEq ▸ hskL)
  refine (saePkCheckFingerprint_eq_true_iff ..).mpr ⟨?_, ?_⟩
  · dsimp only [pkLeakyFamily]
    rw [hfp, List.length_append, List.length_append, List.length_replicate, hskEq, hskL,
      hH.length_eq]
    omega
  · dsimp only [pkLeakyFamily, saePkFingerprint, saePkExpectedFp]
    have hlen : (List.replicate 8 false ++ skOf n kAp ++
        H k (bytesToBitsBE (lvCat [pkCtxSta.ssid, kAp ++ leb128Encode k.length, kAp]))).length =
        8 * 1 + (skLen n + k.length) := by
      simp [hskEq, hskL, hH.length_eq]; omega
    rw [hfp, List.take_of_length_le hlen.le, List.append_assoc, List.drop_left' (by simp),
      List.take_of_length_le (by simp [hskEq, hskL, hH.length_eq])]

private theorem collisionResistantForOn_pkLeakyFamily {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (skOf : ℕ → List Byte → List Bool) (skLen : ℕ → ℕ) :
    CollisionResistantForOn (encProd encUnary encBits)
      (fun n => ProbComp.eval ((pkLeakyFamily H S hba skOf skLen).setup n))
      (fun d => saePkFullFpBitHash ((pkLeakyFamily H S hba skOf skLen).fpHash d)
        ((pkLeakyFamily H S hba skOf skLen).sec d) ((pkLeakyFamily H S hba skOf skLen).fpBits d))
      saePkValidFpInput := by
  have hdrop : ∀ (n : ℕ) (k : List Bool) (bs : List Byte),
      ((pkLeakyFpHash H pkCtxSta.ssid skOf skLen (n, k) bs).take
        (8 * 1 + (skLen n + k.length))).drop (8 + skLen n) = H k (bytesToBitsBE bs) := by
    intro n k bs
    have hplen := length_pkLeakyPrefix pkCtxSta.ssid skOf skLen n k bs
    rw [pkLeakyFpHash, List.take_of_length_le (by simp [hplen, hH.length_eq]; omega),
      List.drop_left' hplen]
  have hsetup : (fun n => ProbComp.eval ((pkLeakyFamily H S hba skOf skLen).setup n)) =
      fun n => (ProbComp.eval (BitString.sampleList n)).map fun k => (n, k) := by
    funext n; simp [pkLeakyFamily]
  rw [hsetup]
  exact hH.collisionResistant.of_map (f := fun n k => (n, k))
    (H₂ := fun d => saePkFullFpBitHash (pkLeakyFpHash H pkCtxSta.ssid skOf skLen d) 1
      (skLen d.1 + d.2.length))
    (valid₂ := saePkValidFpInput)
    ((ComputableInPolyTime.fst encUnary encBits).prod (ComputableInPolyTime.snd encUnary encBits))
    (Filter.Eventually.of_forall fun n k _ m₁ m₂ hm₁ hm₂ hdig => by
      simp only [saePkValidFpInput, Option.isSome_iff_exists] at hm₁ hm₂
      obtain ⟨bs₁, hbs₁⟩ := hm₁
      obtain ⟨bs₂, hbs₂⟩ := hm₂
      have h1 := bytesToBitsBE_of_bitsToBytesBE?_eq_some hbs₁
      have h2 := bytesToBitsBE_of_bitsToBytesBE?_eq_some hbs₂
      rw [← h1, ← h2] at hdig ⊢
      have heq := congrArg (List.drop (8 + skLen n)) hdig
      simp only [saePkFullFpBitHash_bytesToBitsBE, hdrop] at heq
      exact ⟨rfl, rfl, heq⟩)

private def pkLeakyEvilTwin (S : WordSignatureScheme) (skLen : ℕ → ℕ) :
    SAEPKEvilTwinForger (ℕ × List Bool) 7 4 (ZMod 7) :=
  fun inp => do
    let sk := inp.expectedFp.take (skLen inp.secParam)
    let pwe := pkPweOfFp inp.expectedFp
    let apMsg := commit pwe pkSecB
    let dk := (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta pwe pkSecA
      apMsg).getD (fun _ => false, fun _ => false)
    let cAP := saeMakeConfirm pkParamsZ7 pkKeySchedule .saev3 pkCtxSta.peerCtx dk.1 1 apMsg
      inp.staMsg
    let kAp := (bitsToBytesBE? inp.pkAp).getD []
    let sigMsg := saePkSigData pkParamsZ7 apMsg inp.staMsg inp.modifier kAp pkCtxSta.peerMac
      pkCtxSta.ownMac
    let sig ← ProbOracleComp.sample (S.sign sk sigMsg)
    return ⟨apMsg, 1, ⟨cAP, kAp, sig,
      (pkKeyedWrap encByteList Decoder.byteList).wrap dk.2 inp.modifier⟩⟩

private theorem isOraclePPTOn_pkLeakyEvilTwin (S : WordSignatureScheme) (skLen : ℕ → ℕ)
    (hskLen : ComputableInPolyTime skLen encUnary encUnary) :
    IsOraclePPTOn (encSAEPKEvilTwinInput (encProd encUnary encBits) pkEncZ7Bits pkEncZ7Bits)
      (encSAEPKEvilTwinOutput (bConfirm := 4) pkEncZ7Bits pkEncZ7Bits)
      (pkLeakyEvilTwin S skLen) := by
  let encIn := encSAEPKEvilTwinInput (encProd encUnary encBits) pkEncZ7Bits pkEncZ7Bits
  have _ := S.sign_ppt
  have _ := computableInPolyTime_pkKeyedWrap_wrap encByteList Decoder.byteList
  have hsk : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (ℕ × List Bool) 7 (ZMod 7) =>
        inp.expectedFp.take (skLen inp.secParam)) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (hskLen.comp (by fun_prop))
  have hpwe : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (ℕ × List Bool) 7 (ZMod 7) => pkPweOfFp inp.expectedFp)
      encIn pkEncZ7Bits := computableInPolyTime_pkPweOfFp.comp (by fun_prop)
  have hap : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (ℕ × List Bool) 7 (ZMod 7) =>
        commit (pkPweOfFp inp.expectedFp) pkSecB) encIn (encCommitMsg pkEncZ7Bits pkEncZ7Bits) :=
    (ComputableInPolyTime.of_finite fun pwe : ZMod 7 => commit pwe pkSecB).comp hpwe
  have hdk : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (ℕ × List Bool) 7 (ZMod 7) =>
        (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta (pkPweOfFp inp.expectedFp)
          pkSecA (commit (pkPweOfFp inp.expectedFp) pkSecB)).getD
          (fun _ => false, fun _ => false))
      encIn (encProd (encBitString 4) (encBitString 4)) :=
    (ComputableInPolyTime.of_finite fun pwe : ZMod 7 =>
      (saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta pwe pkSecA
        (commit pwe pkSecB)).getD (fun _ => false, fun _ => false)).comp hpwe
  have hMac : ComputableInPolyTime
      (fun y : BitString 4 × List Byte => pkKeySchedule.confirmMac y.1 y.2)
      (encProd (encBitString 4) encByteList) (encBitString 4) := by
    have _ := (Decoder.bitString 4).computableInPolyTime
    realize_ppt [pkKeySchedule]
  have hEncG : ComputableInPolyTime pkParamsZ7.encode pkEncZ7Bits encByteList :=
    ComputableInPolyTime.of_finite _
  have hcAP : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (ℕ × List Bool) 7 (ZMod 7) =>
        saeMakeConfirm pkParamsZ7 pkKeySchedule .saev3 pkCtxSta.peerCtx
          ((saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta
            (pkPweOfFp inp.expectedFp) pkSecA (commit (pkPweOfFp inp.expectedFp) pkSecB)).getD
            (fun _ => false, fun _ => false)).1 1
          (commit (pkPweOfFp inp.expectedFp) pkSecB) inp.staMsg)
      encIn (encBitString 4) :=
    hMac.comp (((ComputableInPolyTime.fst _ _).comp hdk).prod
      (computableInPolyTime_saeConfirmInput_comp pkParamsZ7 .saev3 pkCtxSta.peerCtx hEncG
        (ComputableInPolyTime.const 1) hap (by fun_prop)))
  have hkAp : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (ℕ × List Bool) 7 (ZMod 7) =>
        (bitsToBytesBE? inp.pkAp).getD []) encIn encByteList := by
    have _ := computableInPolyTime_bitsToBytesBE?.comp
      (by fun_prop : ComputableInPolyTime
        (fun inp : SAEPKEvilTwinInput (ℕ × List Bool) 7 (ZMod 7) => inp.pkAp) encIn encBits)
    realize_ppt
  have hSigMsg := computableInPolyTime_saePkSigData_comp pkParamsZ7 hEncG hap
    (by fun_prop : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (ℕ × List Bool) 7 (ZMod 7) => inp.staMsg)
      encIn (encCommitMsg pkEncZ7Bits pkEncZ7Bits))
    (by fun_prop : ComputableInPolyTime
      (fun inp : SAEPKEvilTwinInput (ℕ × List Bool) 7 (ZMod 7) => inp.modifier)
      encIn encByteList)
    hkAp (ComputableInPolyTime.const pkCtxSta.peerMac)
    (ComputableInPolyTime.const pkCtxSta.ownMac)
  realize_ppt [pkLeakyEvilTwin]

private theorem pkDeriveKeys_pweOfFp_some (fp : List Bool) :
    ∃ dk, saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta (pkPweOfFp fp) pkSecA
      (commit (pkPweOfFp fp) pkSecB) = some dk := by
  dsimp only [pkPweOfFp]
  cases h : fp.foldl xor false with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, saePkDeriveSessionKeys_eq,
      processCommitGroup_honest_eq_some (1 : ZMod 7) pkSecA pkSecB (by decide) (by decide)
        (by decide), Option.map_some]
    exact ⟨_, rfl⟩
  | true =>
    simp only [↓reduceIte, saePkDeriveSessionKeys_eq,
      processCommitGroup_honest_eq_some (2 : ZMod 7) pkSecA pkSecB (by decide) (by decide)
        (by decide), Option.map_some]
    exact ⟨_, rfl⟩

private theorem succProbability_pkLeakyEvilTwin_eq_one {H : List Bool → List Bool → List Bool}
    (hH : ∀ k m, (H k m).length = k.length) (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (skOf : ℕ → List Byte → List Bool) (skLen : ℕ → ℕ)
    (hsk : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ kAp,
      bitsToBytesBE? keys.1 = some kAp → skOf n kAp = keys.2 ∧ keys.2.length = skLen n) (n : ℕ) :
    Experiment.succProbability
      (saePkEvilTwinGame pkParamsZ7 pkKeySchedule (pkLeakyFamily H S hba skOf skLen) .saev3
        pkCtxSta (fun fp => commit (pkPweOfFp fp) pkSecA)
        (fun fp => saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta (pkPweOfFp fp)
          pkSecA)
        pkProvLeaky (pkLeakyEvilTwin S skLen) n) = 1 := by
  let g := saePkEvilTwinGame pkParamsZ7 pkKeySchedule (pkLeakyFamily H S hba skOf skLen) .saev3
    pkCtxSta (fun fp => commit (pkPweOfFp fp) pkSecA)
    (fun fp => saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta (pkPweOfFp fp)
      pkSecA) pkProvLeaky (pkLeakyEvilTwin S skLen) n
  have htrue : ∀ x ∈ (ProbComp.eval g).support, x = true := by
    intro x hx
    dsimp only [g, saePkEvilTwinGame, pkLeakyFamily, pkProvLeaky, pkLeakyEvilTwin] at hx
    supp_cases hx with ⟨d, hd, keys, hkeys, hrest⟩
    obtain ⟨k, _, rfl⟩ := hd
    rcases hdec : bitsToBytesBE? keys.1 with _ | kAp
    · exact absurd (hba n keys hkeys) (by simp [hdec])
    obtain ⟨hskEq, hskL⟩ := hsk n keys hkeys kAp hdec
    let fp := keys.2 ++ H k (bytesToBitsBE
      (lvCat [pkCtxSta.ssid, kAp ++ leb128Encode k.length, kAp]))
    have hprov := pkLeakyFpHash_provisioned H skOf skLen n k kAp (hskEq ▸ hskL)
    have hfpEq : saePkExpectedFp (pkLeakyFpHash H pkCtxSta.ssid skOf skLen (n, k)) 1
        (skLen n + k.length) pkCtxSta.ssid (kAp ++ leb128Encode k.length) kAp = fp := by
      rw [saePkExpectedFp, hprov, hskEq, List.append_assoc, List.drop_left' (by simp),
        List.take_of_length_le (by simp [hskL, hH])]
    have hchk : saePkCheckFingerprint (pkLeakyFpHash H pkCtxSta.ssid skOf skLen (n, k)) 1
        (skLen n + k.length) pkCtxSta.ssid (kAp ++ leb128Encode k.length) kAp fp = true := by
      refine (saePkCheckFingerprint_eq_true_iff ..).mpr ⟨?_, ?_⟩
      · rw [hprov]
        simp [hskEq, hskL, hH]
        omega
      · rw [saePkFingerprint, hprov, hskEq, List.append_assoc,
          List.take_of_length_le (by simp [hskL, hH]; omega)]
    obtain ⟨dk, hdk⟩ := pkDeriveKeys_pweOfFp_some fp
    have htake : fp.take (skLen n) = keys.2 := List.take_left' hskL
    simp only [hdec, hfpEq, htake, eval_interpret_sample_bind, Option.getD_some,
      OracleComp.interpret_pure, StateT.run_pure, pmf_norm, PMF.mem_support_bind_iff] at hrest
    obtain ⟨sig, hsig, hrest⟩ := hrest
    simp only [hdk, Option.getD_some, Option.elim, SAEPKWrap.unwrap_wrap] at hrest
    have hvf := S.verify_sign n keys.1 keys.2 hkeys _ sig hsig
    rw [← bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec] at hvf
    simpa only [saePkStaVerify, SAEPKHashFamily.configAt, saeVerifyConfirm, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, SAEPKWrap.unwrap_wrap, hchk, hvf,
      List.contains_nil, Bool.not_false, Bool.true_and, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] using hrest
  have hfalse : (ProbComp.eval g) false = 0 := by
    by_contra hne
    exact absurd (htrue false ((PMF.mem_support_iff _ _).mpr hne)) (by decide)
  have hsum := PMF.tsum_coe (ProbComp.eval g)
  rw [tsum_bool, hfalse, zero_add] at hsum
  exact ENNReal.coe_injective (by
    rw [Experiment.succProbability, Game.coe_succProbability_ennreal, hsum]; rfl)

private theorem isPPTOn_pkProvLeaky :
    IsPPTOn (encSAEPKProvisionInput (encProd encUnary encBits)) encByteList
      (fun x => pkProvLeaky x.1 x.2.1 x.2.2) :=
  (ComputableInPolyTime.byteList_append'
    ((ComputableInPolyTime.snd (encProd encUnary encBits) encByteList).comp
      (ComputableInPolyTime.snd encUnary (encProd (encProd encUnary encBits) encByteList)))
    (computableInPolyTime_leb128Encode_unary.comp
      ((ComputableInPolyTime.length encBool).comp
        ((ComputableInPolyTime.snd encUnary encBits).comp
          ((ComputableInPolyTime.fst (encProd encUnary encBits) encByteList).comp
            (ComputableInPolyTime.snd encUnary
              (encProd (encProd encUnary encBits) encByteList))))))).isPPTOn

private theorem isPPTOn_pkLeakySetup :
    IsPPTOn encUnary (encProd encUnary encBits)
      (fun n => (n, ·) <$> BitString.sampleList n) :=
  isPPTOn_sampleList.map_with (f := fun n k => (n, k))
    ((ComputableInPolyTime.fst encUnary encBits).prod
      (ComputableInPolyTime.snd encUnary encBits))

private theorem not_computableInPolyTime_pkLeakyFpHash {H : List Bool → List Bool → List Bool}
    (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (skOf : ℕ → List Byte → List Bool) (skLen : ℕ → ℕ)
    (hH : HashFamily H) (hEuf : S.EUFCMA)
    (hskLenPoly : ComputableInPolyTime skLen encUnary encUnary)
    (hsk : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ kAp,
      bitsToBytesBE? keys.1 = some kAp → skOf n kAp = keys.2 ∧ keys.2.length = skLen n) :
    ¬ ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Byte =>
        (pkLeakyFamily H S hba skOf skLen).fpHash x.1 x.2)
      (encProd (encProd encUnary encBits) encByteList) encBits := by
  intro hFpH
  have hFpB : ComputableInPolyTime (pkLeakyFamily H S hba skOf skLen).fpBits
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add' (hskLenPoly.comp (ComputableInPolyTime.fst encUnary encBits))
      ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.snd encUnary encBits))
  have hencG : ComputableInPolyTime pkParamsZ7.encode pkEncZ7Bits encByteList :=
    ComputableInPolyTime.of_finite _
  have hCommit : ComputableInPolyTime (fun pwe : ZMod 7 => commit pwe pkSecA)
      pkEncZ7Bits (encCommitMsg pkEncZ7Bits pkEncZ7Bits) := ComputableInPolyTime.of_finite _
  have hNeg := saepk_evilTwin_unforgeable_sta (encZ := pkEncZ7Bits) (encG := pkEncZ7Bits)
    pkParamsZ7 pkKeySchedule (pkLeakyFamily H S hba skOf skLen) .saev3 pkCtxSta pkPweOfFp pkSecA
    pkProvLeaky hEuf (collisionResistantForOn_pkLeakyFamily hH S hba skOf skLen)
    (pkProvLeaky_valid hH S hba skOf skLen hsk) isPPTOn_pkLeakySetup isPPTOn_pkProvLeaky
    (ComputableInPolyTime.const 1) hFpB hFpH computableInPolyTime_pkPweOfFp hCommit
    computableInPolyTime_pkDeriveShared hencG hencG computableInPolyTime_pkKeySchedule_kdfSAEPK
    (computableInPolyTime_pkKeyedWrap_unwrap encByteList Decoder.byteList)
    (pkLeakyEvilTwin S skLen) (isOraclePPTOn_pkLeakyEvilTwin S skLen hskLenPoly)
  exact not_negligible_const one_ne_zero
    (hNeg.congr (succProbability_pkLeakyEvilTwin_eq_one hH.length_eq S hba skOf skLen hsk))

/-- Negative witness for `saepk_evilTwin_unforgeable_sta`: omitting `ComputableInPolyTime` on
`fam.fpHash` lets a collision-resistant, proof-of-work-valid `SAEPKHashFamily` (`pkLeakyFamily`)
embed `sk` in `expectedFp`, so the 0-query strict-PPT adversary `pkLeakyEvilTwin` wins
`saePkEvilTwinGame` with exact probability `1` for every `n` (both concretely on `pkTrivialWordSig`
and uniformly for any `S.EUFCMA` + `HashFamily H`, refuting `ComputableInPolyTime` of `fpHash`). -/
private example :
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule
        (pkLeakyFamily (fun k _ => k) pkTrivialWordSig pkTrivialWordSig_byteAligned
          (fun _ _ => [true]) (fun _ => 1))
        .saev3 pkCtxSta (fun fp => commit (pkPweOfFp fp) pkSecA)
        (fun fp => saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta (pkPweOfFp fp)
          pkSecA)
        pkProvLeaky (pkLeakyEvilTwin pkTrivialWordSig (fun _ => 1)) 1) = 1 ∧
    (∀ (H : List Bool → List Bool → List Bool) (S : WordSignatureScheme)
      (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
        (bitsToBytesBE? keys.1).isSome = true)
      (skOf : ℕ → List Byte → List Bool) (skLen : ℕ → ℕ),
      HashFamily H → S.EUFCMA →
      ComputableInPolyTime skLen encUnary encUnary →
      (∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ kAp,
        bitsToBytesBE? keys.1 = some kAp → skOf n kAp = keys.2 ∧ keys.2.length = skLen n) →
      CollisionResistantForOn (encProd encUnary encBits)
        (fun n => ProbComp.eval ((pkLeakyFamily H S hba skOf skLen).setup n))
        (fun d => saePkFullFpBitHash ((pkLeakyFamily H S hba skOf skLen).fpHash d)
          ((pkLeakyFamily H S hba skOf skLen).sec d)
          ((pkLeakyFamily H S hba skOf skLen).fpBits d))
        saePkValidFpInput ∧
      SAEPKProvisionValid (pkLeakyFamily H S hba skOf skLen) pkCtxSta.ssid pkProvLeaky ∧
      IsOraclePPTOn (encSAEPKEvilTwinInput (encProd encUnary encBits) pkEncZ7Bits pkEncZ7Bits)
        (encSAEPKEvilTwinOutput (bConfirm := 4) pkEncZ7Bits pkEncZ7Bits)
        (pkLeakyEvilTwin S skLen) ∧
      (∀ n, Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule
        (pkLeakyFamily H S hba skOf skLen) .saev3 pkCtxSta
        (fun fp => commit (pkPweOfFp fp) pkSecA)
        (fun fp => saePkDeriveSessionKeys pkParamsZ7 pkKeySchedule .saev3 pkCtxSta (pkPweOfFp fp)
          pkSecA)
        pkProvLeaky (pkLeakyEvilTwin S skLen) n) = 1) ∧
      ¬ ComputableInPolyTime
        (fun x : (ℕ × List Bool) × List Byte =>
          (pkLeakyFamily H S hba skOf skLen).fpHash x.1 x.2)
        (encProd (encProd encUnary encBits) encByteList) encBits) :=
  ⟨succProbability_pkLeakyEvilTwin_eq_one (H := fun k _ => k) (fun _ _ => rfl)
    pkTrivialWordSig pkTrivialWordSig_byteAligned (fun _ _ => [true]) (fun _ => 1)
    (fun _ _ hk _ _ => by
      simp only [pkTrivialWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst hk; exact ⟨rfl, rfl⟩) 1,
    fun H S hba skOf skLen hH hEuf hskLenPoly hsk =>
      ⟨collisionResistantForOn_pkLeakyFamily hH S hba skOf skLen,
        pkProvLeaky_valid hH S hba skOf skLen hsk,
        isOraclePPTOn_pkLeakyEvilTwin S skLen hskLenPoly,
        succProbability_pkLeakyEvilTwin_eq_one (H := H) hH.length_eq S hba skOf skLen hsk,
        not_computableInPolyTime_pkLeakyFpHash S hba skOf skLen hH hEuf hskLenPoly hsk⟩⟩

/-- Non-vacuity witness exercising `encSAEPKApConfirmInput`, `isPPTOn_saePkApConfirm`,
`isOraclePPT_saePkOfflineFalseMatchForger`, `saepk_offline_modifier_recovery_negligible_fail`, and
`saepk_offline_modifier_recovery_single_ge` with honest `(d, kAp)`-dependent SAE-PK Dragonfly
commits and on infinite `Dict := ℕ`. -/
private example :
    let modOf4 : Fin 4 → List Byte := fun i => [⟨i.val, by omega⟩]
    let dict4 : List (Fin 4) := [0, 1, 2, 3]
    let sta4 d kAp := commit (pkHonestOfflinePwe modOf4 d kAp) pkSecA
    let ap4 d kAp := commit (pkHonestOfflinePwe modOf4 d kAp) pkSecB
    let staN d kAp := commit (pkHonestOfflinePwe leb128Encode d kAp) pkSecA
    let apN d kAp := commit (pkHonestOfflinePwe leb128Encode d kAp) pkSecB
    IsPPTOn (encSAEPKApConfirmInput pkEncZ7Bits pkEncZ7Bits)
      (encSAEPKConfirmPayload (bConfirm := 4))
      (fun x : SAEPKApConfirmInput 7 4 4 (ZMod 7) =>
        saePkApConfirm pkParamsZ7 pkKeySchedule pkTestConfig .saev3 pkCtxSta.peerCtx
          x.kck x.kek x.scAP x.apMsg x.staMsg x.modifier x.kAp x.skAp) ∧
    IsOraclePPT (encProd encBits encBits)
      (saePkOfflineFalseMatchForger pkParamsZ7 (pkSuffixConfig pkTrivialWordSig) pkCtxSta
        (sta4 0) (ap4 0) modOf4 dict4 (fun _ L => L) 0) ∧
    (∀ (S : WordSignatureScheme), S.EUFCMA →
      (∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
        (bitsToBytesBE? keys.1).isSome = true) →
      Negligible (fun n => (1 : ℝ≥0) - Game.succProbability
        (saePkOfflineModifierRecoveryGame pkParamsZ7 pkKeySchedule (pkSuffixConfig S) .saev3
          pkCtxSta (pkHonestOfflineKck modOf4) (pkHonestOfflineKek modOf4) 1 sta4 ap4 modOf4
          dict4 n))) ∧
    ((1 : ℝ≥0) ≤ Game.succProbability (saePkOfflineModifierRecoverySingleGame pkParamsZ7
        pkKeySchedule (pkSuffixConfig pkTrivialWordSig) .saev3 pkCtxSta
        (pkHonestOfflineKck leb128Encode 7) (pkHonestOfflineKek leb128Encode 7) 1 (staN 7) (apN 7)
        leb128Encode ([0, 7, 42] : List ℕ) 7 1) +
      Experiment.succProbability ((pkSuffixConfig pkTrivialWordSig).sigScheme.eufCmaGame
        (saePkOfflineFalseMatchForger pkParamsZ7 (pkSuffixConfig pkTrivialWordSig) pkCtxSta
          (staN 7) (apN 7) leb128Encode ([0, 7, 42] : List ℕ) (fun _ L => L) 7) 1)) ∧
    Game.succProbability (saePkOfflineModifierRecoverySingleGame pkParamsZ7 pkKeySchedule
      (pkSuffixConfig pkAlwaysTrueSig) .saev3 pkCtxSta
      (pkHonestOfflineKck leb128Encode 7) (pkHonestOfflineKek leb128Encode 7) 1 (staN 7) (apN 7)
      leb128Encode ([0, 7] : List ℕ) 7 1) = 0 := by
  intro modOf4 dict4 sta4 ap4 staN apN
  have hMac : ComputableInPolyTime
      (fun y : BitString 4 × List Byte => pkKeySchedule.confirmMac y.1 y.2)
      (encProd (encBitString 4) encByteList) (encBitString 4) := by
    have _ := (Decoder.bitString 4).computableInPolyTime
    realize_ppt [pkKeySchedule]
  have hEncG : ComputableInPolyTime pkParamsZ7.encode pkEncZ7Bits encByteList :=
    ComputableInPolyTime.of_finite _
  have hWrap : ComputableInPolyTime
      (fun y : BitString 4 × List Byte => pkTestConfig.modWrap.wrap y.1 y.2)
      (encProd (encBitString 4) encByteList) encByteList := ComputableInPolyTime.snd _ _
  have hcover4 : ∀ d : Fin 4, d ∈ dict4 := by intro d; fin_cases d <;> decide
  have hinj4 : Function.Injective modOf4 := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp [modOf4] at h)
  refine ⟨
    isPPTOn_saePkApConfirm pkParamsZ7 pkKeySchedule pkTestConfig .saev3 pkCtxSta.peerCtx
      hMac hEncG hWrap,
    isOraclePPT_saePkOfflineFalseMatchForger pkParamsZ7 (pkSuffixConfig pkTrivialWordSig) pkCtxSta
      (sta4 0) (ap4 0) modOf4 dict4 (fun _ L => L) 0 hEncG
      (computableInPolyTime_pkHonestOfflineCommits modOf4 0)
      (ComputableInPolyTime.snd encUnary encUnary),
    fun S hEuf hba =>
      saepk_offline_modifier_recovery_negligible_fail pkParamsZ7 pkKeySchedule (pkSuffixConfig S)
        .saev3 pkCtxSta (pkHonestOfflineKck modOf4) (pkHonestOfflineKek modOf4) 1 sta4 ap4 modOf4
        dict4 hEuf hcover4 hinj4 hba hEncG (computableInPolyTime_pkHonestOfflineCommits modOf4),
    saepk_offline_modifier_recovery_single_ge pkParamsZ7 pkKeySchedule
      (pkSuffixConfig pkTrivialWordSig) .saev3 pkCtxSta (pkHonestOfflineKck leb128Encode 7)
      (pkHonestOfflineKek leb128Encode 7) 1 (staN 7) (apN 7) leb128Encode ([0, 7, 42] : List ℕ)
      (fun _ L => L) 7 1 (by decide) leb128Encode_injective
      (fun keys hk => by
        simp only [pkSuffixConfig, pkTrivialWordSig, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hk
        subst hk; simp)
      (fun _ _ msg sig hsig => by
        simp only [pkSuffixConfig, pkTrivialWordSig, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hsig
        subst hsig; exact le_rfl),
    by
      simp [Game.succProbability, saePkOfflineModifierRecoverySingleGame, pkSuffixConfig,
        pkAlwaysTrueSig, saePkApConfirm, saePkOfflineDictSearch, saePkOfflineModifierTest,
        pmf_norm]⟩

end Witnesses

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
