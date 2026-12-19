/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Security
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# WPA3 SAE-PK and SAE-PK+ Evil-Twin Unforgeability and Offline Dictionary Separation

Formalizes the SAE-PK and `SAE-PK+` security analysis motivated by Chen–Pan–Sanina (EUROCRYPT 2026
/ IACR ePrint 2026/348, abstract verified) over the IEEE 802.11 SAE-PK framing (`hostap`
`src/common/sae_pk.c`, formalized in `CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Protocol`) and
the lazy-ROM / DDH framework of `CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Security`:

1. **Evil-twin unforgeability for SAE-PK and `SAE-PK+` (`saepk_evilTwin_unforgeability_le`,
   `saepkPlus_evilTwin_unforgeability_le`):** Even when an adaptive attacker knows the password,
   modifier, `KCK`, and `KEK` and queries the honest AP's signing oracle adaptively, impersonating
   the AP on a fresh transcript reduces to `WordSignatureScheme.eufCmaGame` (with uniform strict
   `IsOraclePPT` reduction certificates `isOraclePPT_saePkEvilTwinToSigForger` and
   `isOraclePPT_saePkPlusEvilTwinToSigForger`) plus a truncated-fingerprint collision on
   `saePkFpBitHash` (with uniform strict `IsPPTOn` reduction certificates
   `isPPTOn_saePkEvilTwinToFpCollision` and `isPPTOn_saePkPlusEvilTwinToFpCollision`).
2. **Proof-of-work fingerprint target bound (`saepk_rom_fp_target_le`):** In the lazy ROM, finding
   any preimage whose digest satisfies `saePkCheckFingerprint` (`8 * sec` leading zero bits
   followed by a target `fpBits`-bit fingerprint) in `qMax` RO queries has probability at most
   `(qMax + 1) / 2 ^ (8 * sec + fpBits)`, certifying the `8 * sec`-bit proof-of-work security
   amplification of IEEE 802.11 SAE-PK (`sae_pk.c` `sae_pk_valid_fingerprint`).
3. **Standard SAE-PK offline dictionary vulnerability (`saepk_offline_modifier_test_true`,
   `saepk_offline_dict_recovery_exact`):** Because standard SAE-PK sends `K_AP` and `KeyAuth` in
   plaintext in `SAEPKConfirmPayload`, a passive observer with zero online queries tests candidate
   modifiers offline via `saePkOfflineModifierTest` and recovers the exact secret modifier (and
   hence password/fingerprint) with probability `1` on unambiguous dictionaries.
4. **Hardened `SAE-PK+` offline dictionary resistance in the RO-pad model
   (`saepkPlus_passive_transcript_adv_le`, `saepkPlus_passive_offline_dict_pwInd_le`,
   `saepkPlus_offline_dict_recovery_le`):** In the fixed-length deterministic RO-pad model
   `ct := mkBundle msgA msgB + H_wrap(KEK, inB)`, encrypting the bundle jointly under `KEK` via a
   domain-separated `H_wrap` pad restores offline dictionary-attack resistance with bound
   `1 / |Dict| + |Dict|⁻¹ * ∑ d, ddhAdv(d) + 4 * (q / 2 ^ sampleWidth) + qMax / q +
   qMax / 2 ^ bKck + qMax / 2 ^ bKek` (with fixed-parameter strict-PPT certificate
   `isPPTOn_saePkPlusDdhDistinguisher` using fair-coin `ProbComp.sampleModNat`).

## Model scope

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

section SAEPKEvilTwin

variable {q bKck bPmk bKek bConfirm : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Bit-level truncated SAE-PK fingerprint digest on byte-aligned inputs: returns `[]` on
non-byte-aligned bit strings, and `((fpHash bs).drop (8 * sec)).take fpBits` on `bytesToBitsBE bs`.
-/
def saePkFpBitHash (fpHash : List Byte → List Bool) (sec fpBits : ℕ) (x : List Bool) :
    List Bool :=
  match bitsToBytesBE? x with
  | some bs => ((fpHash bs).drop (8 * sec)).take fpBits
  | none => []

@[simp] theorem saePkFpBitHash_bytesToBitsBE (fpHash : List Byte → List Bool) (sec fpBits : ℕ)
    (bs : List Byte) :
    saePkFpBitHash fpHash sec fpBits (bytesToBitsBE bs) =
      ((fpHash bs).drop (8 * sec)).take fpBits := by
  simp [saePkFpBitHash]

/-- Expected `fpBits`-bit SAE-PK password fingerprint derived from `(ssid, modifier, kAp)`:
`((fpHash (lvCat [ssid, modifier, kAp])).drop (8 * sec)).take fpBits`. -/
def saePkExpectedFp (fpHash : List Byte → List Bool) (sec fpBits : ℕ)
    (ssid modifier kAp : List Byte) : List Bool :=
  ((fpHash (lvCat [ssid, modifier, kAp])).drop (8 * sec)).take fpBits

/-- Adaptive SAE-PK evil-twin adversary: receives `(n, pkAp)` with adaptive access to the honest
AP's signing oracle and outputs a forged standard `SAEPKConfirmPayload`. -/
abbrev SAEPKEvilTwinForger (bConfirm : ℕ) :=
  ℕ → List Bool → FunctionOracleComp Unit (SAEPKConfirmPayload bConfirm)

/-- Adaptive `SAE-PK+` evil-twin adversary: receives `(n, pkAp)` with adaptive access to the honest
AP's signing oracle and outputs a forged `SAEPKPlusConfirmPayload`. -/
abbrev SAEPKPlusEvilTwinForger (bConfirm : ℕ) :=
  ℕ → List Bool → FunctionOracleComp Unit (SAEPKPlusConfirmPayload bConfirm)

/-- Deterministic signature-forgery extractor from a standard `SAEPKConfirmPayload`. -/
def saePkExtractSig (p : DragonflyParams q G) (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (kek : BitString bKek) (staMsg apMsg : CommitMsg q G)
    (payload : SAEPKConfirmPayload bConfirm) : List Bool × List Bool :=
  match cfg.modWrap.unwrap kek payload.encModifier with
  | some m' =>
    (saePkSigData p apMsg staMsg m' payload.kAp ctxSTA.peerMac ctxSTA.ownMac, payload.keyAuth)
  | none => ([], [])

/-- Deterministic signature-forgery extractor from a hardened `SAEPKPlusConfirmPayload`. -/
def saePkPlusExtractSig (p : DragonflyParams q G) (cfg : SAEPKConfig bKek)
    (ctxSTA : SAESessionCtx) (kek : BitString bKek) (staMsg apMsg : CommitMsg q G)
    (payload : SAEPKPlusConfirmPayload bConfirm) : List Bool × List Bool :=
  match cfg.bundleWrap.unwrap kek payload.encBundle with
  | some b =>
    (saePkSigData p apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac, b.keyAuth)
  | none => ([], [])

/-- Standard SAE-PK evil-twin impersonation game (Chen–Pan–Sanina, EUROCRYPT 2026 / ePrint
2026/348): even with full knowledge of the password, modifier, `KCK`, and `KEK` and adaptive access
to the honest AP's signing oracle, the evil-twin adversary `E` wins if `saePkStaVerify` accepts a
payload whose signed transcript message was never queried to the honest AP's signing oracle. -/
def saePkEvilTwinGame (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (modifier : List Byte)
    (E : SAEPKEvilTwinForger bConfirm) (n : ℕ) : ProbComp Bool := do
  let keys ← cfg.sigScheme.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (cfg.sigScheme.signingOracle keys.2)) (E n keys.1)).run []
  let payload := out.1
  let log := out.2
  match bitsToBytesBE? keys.1, cfg.modWrap.unwrap kek payload.encModifier with
  | some kAp, some m' =>
    let expectedFp := saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid modifier kAp
    let sigMsg := saePkSigData p apMsg staMsg m' payload.kAp ctxSTA.peerMac ctxSTA.ownMac
    return !log.contains sigMsg &&
      saePkStaVerify p ks cfg variant ctxSTA kck kek scAP staMsg apMsg expectedFp payload
  | _, _ => return false

/-- Hardened `SAE-PK+` evil-twin impersonation game. -/
def saePkPlusEvilTwinGame (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (modifier : List Byte)
    (E : SAEPKPlusEvilTwinForger bConfirm) (n : ℕ) : ProbComp Bool := do
  let keys ← cfg.sigScheme.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (cfg.sigScheme.signingOracle keys.2)) (E n keys.1)).run []
  let payload := out.1
  let log := out.2
  match bitsToBytesBE? keys.1, cfg.bundleWrap.unwrap kek payload.encBundle with
  | some kAp, some b =>
    let expectedFp := saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid modifier kAp
    let sigMsg := saePkSigData p apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac
    return !log.contains sigMsg &&
      saePkPlusStaVerify p ks cfg variant ctxSTA kck kek scAP staMsg apMsg expectedFp payload
  | _, _ => return false

/-- Explicit `WordSignatureScheme.Forger` reduction extracted from an SAE-PK evil-twin attacker. -/
def saePkEvilTwinToSigForger (p : DragonflyParams q G) (cfg : SAEPKConfig bKek)
    (ctxSTA : SAESessionCtx) (kek : BitString bKek) (staMsg apMsg : CommitMsg q G)
    (E : SAEPKEvilTwinForger bConfirm) : Forger :=
  fun n pkAp => saePkExtractSig p cfg ctxSTA kek staMsg apMsg <$> E n pkAp

/-- Explicit `WordSignatureScheme.Forger` reduction extracted from an `SAE-PK+` evil-twin
attacker. -/
def saePkPlusEvilTwinToSigForger (p : DragonflyParams q G) (cfg : SAEPKConfig bKek)
    (ctxSTA : SAESessionCtx) (kek : BitString bKek) (staMsg apMsg : CommitMsg q G)
    (E : SAEPKPlusEvilTwinForger bConfirm) : Forger :=
  fun n pkAp => saePkPlusExtractSig p cfg ctxSTA kek staMsg apMsg <$> E n pkAp

/-- Uniform strict `IsOraclePPT` certificate for `saePkEvilTwinToSigForger`. -/
theorem isOraclePPT_saePkEvilTwinToSigForger (p : DragonflyParams q G) (cfg : SAEPKConfig bKek)
    (ctxSTA : SAESessionCtx) (kek : BitString bKek) (staMsg apMsg : CommitMsg q G)
    {encPayload : SAEPKConfirmPayload bConfirm ↪ List Bool}
    {E : SAEPKEvilTwinForger bConfirm} (hE : IsOraclePPT encPayload E)
    (hextract : ComputableInPolyTime (saePkExtractSig p cfg ctxSTA kek staMsg apMsg)
      encPayload (encProd encBits encBits)) :
    IsOraclePPT (encProd encBits encBits)
      (saePkEvilTwinToSigForger p cfg ctxSTA kek staMsg apMsg E) :=
  (hE.on.map hextract).isOraclePPT

/-- Uniform strict `IsOraclePPT` certificate for `saePkPlusEvilTwinToSigForger`. -/
theorem isOraclePPT_saePkPlusEvilTwinToSigForger (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx) (kek : BitString bKek)
    (staMsg apMsg : CommitMsg q G)
    {encPayload : SAEPKPlusConfirmPayload bConfirm ↪ List Bool}
    {E : SAEPKPlusEvilTwinForger bConfirm} (hE : IsOraclePPT encPayload E)
    (hextract : ComputableInPolyTime (saePkPlusExtractSig p cfg ctxSTA kek staMsg apMsg)
      encPayload (encProd encBits encBits)) :
    IsOraclePPT (encProd encBits encBits)
      (saePkPlusEvilTwinToSigForger p cfg ctxSTA kek staMsg apMsg E) :=
  (hE.on.map hextract).isOraclePPT

/-- Explicit fingerprint collision finder extracted from an SAE-PK evil-twin attacker. -/
def saePkEvilTwinToFpCollision (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (kek : BitString bKek) (modifier : List Byte)
    (E : SAEPKEvilTwinForger bConfirm) : CollisionFinderFor Unit :=
  fun n _ => do
    let keys ← cfg.sigScheme.keyGen n
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (cfg.sigScheme.signingOracle keys.2)) (E n keys.1)).run []
    match bitsToBytesBE? keys.1, cfg.modWrap.unwrap kek out.1.encModifier with
    | some kAp, some m' =>
      return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
        bytesToBitsBE (lvCat [ctxSTA.ssid, m', out.1.kAp]))
    | _, _ => return ([], [])

/-- Explicit fingerprint collision finder extracted from an `SAE-PK+` evil-twin attacker. -/
def saePkPlusEvilTwinToFpCollision (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (kek : BitString bKek) (modifier : List Byte)
    (E : SAEPKPlusEvilTwinForger bConfirm) : CollisionFinderFor Unit :=
  fun n _ => do
    let keys ← cfg.sigScheme.keyGen n
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (cfg.sigScheme.signingOracle keys.2)) (E n keys.1)).run []
    match bitsToBytesBE? keys.1, cfg.bundleWrap.unwrap kek out.1.encBundle with
    | some kAp, some b =>
      return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
        bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]))
    | _, _ => return ([], [])

/-- Pointwise dichotomy for SAE-PK / `SAE-PK+` evil-twin forgery: any accepted forged AP Confirm
payload with a fresh signed transcript yields either an EUF-CMA signature forgery under the honest
AP key `pkAp` or a truncated-fingerprint collision under `saePkFpBitHash`. -/
theorem saePk_evilTwin_cases (cfg : SAEPKConfig bKek) (ssid modifier : List Byte)
    (pkAp sigMsg sig : List Bool) (log : List (List Bool)) (kAp m' forgedKAp : List Byte) (n : ℕ)
    (hdec : bitsToBytesBE? pkAp = some kAp) (hfresh : (!log.contains sigMsg) = true)
    (hfp : saePkCheckFingerprint cfg.fpHash cfg.sec cfg.fpBits ssid m' forgedKAp
      (saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ssid modifier kAp) = true)
    (hvf : cfg.sigScheme.verify (bytesToBitsBE forgedKAp) sigMsg sig = true) :
    (!log.contains sigMsg && cfg.sigScheme.verify pkAp sigMsg sig) = true ∨
      isCollisionFor (fun _ => saePkFpBitHash cfg.fpHash cfg.sec cfg.fpBits) (fun _ _ _ => true)
        n () (bytesToBitsBE (lvCat [ssid, modifier, kAp]))
        (bytesToBitsBE (lvCat [ssid, m', forgedKAp])) = true := by
  by_cases hpk : bytesToBitsBE forgedKAp = pkAp
  · left
    simp only [hfresh, Bool.true_and, ← hpk, hvf]
  · right
    have hneqK : kAp ≠ forgedKAp := fun heq =>
      hpk (by rw [← heq, bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec])
    have hneqMsg : bytesToBitsBE (lvCat [ssid, modifier, kAp]) ≠
        bytesToBitsBE (lvCat [ssid, m', forgedKAp]) := fun heq => by
      have h1 := congrArg bitsToBytesBE? heq
      simp only [bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] at h1
      have hlist := lvCat_injective h1
      simp only [List.cons.injEq, and_true] at hlist
      exact hneqK hlist.2.2
    have hdig : saePkFpBitHash cfg.fpHash cfg.sec cfg.fpBits
          (bytesToBitsBE (lvCat [ssid, modifier, kAp])) =
        saePkFpBitHash cfg.fpHash cfg.sec cfg.fpBits
          (bytesToBitsBE (lvCat [ssid, m', forgedKAp])) := by
      simp only [saePkCheckFingerprint, saePkFingerprint, Bool.and_eq_true, decide_eq_true_eq,
        List.drop_take, Nat.add_sub_cancel_left] at hfp
      simpa only [saePkFpBitHash_bytesToBitsBE, saePkExpectedFp] using hfp.2.symm
    exact isCollisionFor_eq_true_iff.mpr ⟨rfl, rfl, hneqMsg, hdig⟩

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

private theorem isPPTOn_saePk_fpCollision_aux {Payload : Type} (cfg : SAEPKConfig bKek)
    (ssid modifier : List Byte) (unwrap : Payload → Option SAEPKBundle)
    {encUnit : Unit ↪ List Bool} {encPayload : Payload ↪ List Bool}
    {E : ℕ → List Bool → FunctionOracleComp Unit Payload} (hE : IsOraclePPT encPayload E)
    (hextract : ComputableInPolyTime
      (fun pl : Payload => match unwrap pl with
        | some b => (bytesToBitsBE (lvCat [ssid, b.modifier, b.kAp]), [true])
        | none => ([], []))
      encPayload (encProd encBits encBits))
    (hframe : ComputableInPolyTime
      (fun pk : List Bool => match bitsToBytesBE? pk with
        | some kAp => (bytesToBitsBE (lvCat [ssid, modifier, kAp]), true)
        | none => ([], false))
      encBits (encProd encBits encBool)) :
    IsPPTOn (encProd encUnary encUnit) (encProd encBits encBits) (fun p : ℕ × Unit => do
      let keys ← cfg.sigScheme.keyGen p.1
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (cfg.sigScheme.signingOracle keys.2)) (E p.1 keys.1)).run []
      match bitsToBytesBE? keys.1, unwrap out.1 with
      | some kAp, some b =>
        return (bytesToBitsBE (lvCat [ssid, modifier, kAp]),
          bytesToBitsBE (lvCat [ssid, b.modifier, b.kAp]))
      | _, _ => return ([], [])) := by
  let extractFp (pl : Payload) : List Bool × List Bool :=
    match unwrap pl with
    | some b => (bytesToBitsBE (lvCat [ssid, b.modifier, b.kAp]), [true])
    | none => ([], [])
  let framePk (pk : List Bool) : List Bool × Bool :=
    match bitsToBytesBE? pk with
    | some kAp => (bytesToBitsBE (lvCat [ssid, modifier, kAp]), true)
    | none => ([], false)
  have hF : IsOraclePPT (encProd encBits encBits) (fun n pk => extractFp <$> E n pk) :=
    (hE.on.map hextract).isOraclePPT
  have hkey : IsPPTOn (encProd encUnary encUnit) (encProd encUnary (encProd encBits encBits))
      (fun p => (p.1, ·) <$> cfg.sigScheme.keyGen p.1) := by
    have h1 := (cfg.sigScheme.keyGen_ppt.preprocess
      (ComputableInPolyTime.fst encUnary encUnit)).keep_input
    exact (h1.map (by fun_prop : ComputableInPolyTime
      (fun x : (ℕ × Unit) × (List Bool × List Bool) => (x.1.1, x.2))
      (encProd (encProd encUnary encUnit) (encProd encBits encBits))
      (encProd encUnary (encProd encBits encBits)))).congr fun p => by
        simp only [pmf_norm, PMF.map, Function.comp_def]
  have hrun := (cfg.sigScheme.isPPTOn_run_signingOracle hF).keep_input
  let State := (ℕ × List Bool × List Bool) × ((List Bool × List Bool) × List (List Bool))
  let encS : State ↪ List Bool :=
    encProd (encProd encUnary (encProd encBits encBits))
      (encProd (encProd encBits encBits) (encList encBits))
  let post : State → List Bool × List Bool := fun x =>
    if (framePk x.1.2.1).2 && (x.2.1.2 == [true]) then ((framePk x.1.2.1).1, x.2.1.1) else ([], [])
  have hpost : ComputableInPolyTime post encS (encProd encBits encBits) := by
    have hfr := hframe.comp (by fun_prop : ComputableInPolyTime (fun x : State => x.1.2.1) encS _)
    have hflag : ComputableInPolyTime (fun x : State => x.2.1.2 == [true]) encS encBool :=
      ComputableInPolyTime.beq (by fun_prop) (ComputableInPolyTime.const [true])
    have hcond : ComputableInPolyTime
        (fun x : State => (framePk x.1.2.1).2 && (x.2.1.2 == [true])) encS encBool := by
      have hfr2 : ComputableInPolyTime (fun x : State => (framePk x.1.2.1).2) encS encBool := by
        fun_prop
      fun_prop
    have hpair : ComputableInPolyTime (fun x : State => ((framePk x.1.2.1).1, x.2.1.1))
        encS (encProd encBits encBits) := by
      have hfr1 : ComputableInPolyTime (fun x : State => (framePk x.1.2.1).1) encS encBits := by
        fun_prop
      fun_prop
    simpa only [post] using ComputableInPolyTime.ite' hcond hpair
      (ComputableInPolyTime.const ([], []))
  exact ((hkey.bind hrun).map hpost).congr fun p => by
    simp only [ProbOracleComp.runState, eval_interpret_map_sumHandler, pmf_norm, PMF.map,
      Function.comp_def]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun out => ?_))
    dsimp only [post, framePk, extractFp]
    rcases Option.eq_none_or_eq_some (bitsToBytesBE? keys.1) with h1 | ⟨kAp, h1⟩ <;>
      rcases Option.eq_none_or_eq_some (unwrap out.1) with h2 | ⟨b, h2⟩ <;>
      simp [h1, h2, pmf_norm]

/-- Uniform strict `IsPPTOn` certificate for `saePkEvilTwinToFpCollision`. -/
theorem isPPTOn_saePkEvilTwinToFpCollision (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (kek : BitString bKek) (modifier : List Byte)
    {encUnit : Unit ↪ List Bool} {encPayload : SAEPKConfirmPayload bConfirm ↪ List Bool}
    {E : SAEPKEvilTwinForger bConfirm} (hE : IsOraclePPT encPayload E)
    (hextract : ComputableInPolyTime
      (fun pl : SAEPKConfirmPayload bConfirm => match cfg.modWrap.unwrap kek pl.encModifier with
        | some m' => (bytesToBitsBE (lvCat [ctxSTA.ssid, m', pl.kAp]), [true])
        | none => ([], []))
      encPayload (encProd encBits encBits))
    (hframe : ComputableInPolyTime
      (fun pk : List Bool => match bitsToBytesBE? pk with
        | some kAp => (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]), true)
        | none => ([], false))
      encBits (encProd encBits encBool)) :
    IsPPTOn (encProd encUnary encUnit) (encProd encBits encBits)
      (fun p => saePkEvilTwinToFpCollision cfg ctxSTA kek modifier E p.1 p.2) := by
  let unwrap (pl : SAEPKConfirmPayload bConfirm) : Option SAEPKBundle :=
    (cfg.modWrap.unwrap kek pl.encModifier).map fun m' => ⟨m', pl.kAp, pl.keyAuth⟩
  have hextract' : ComputableInPolyTime
      (fun pl : SAEPKConfirmPayload bConfirm => match unwrap pl with
        | some b => (bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]), [true])
        | none => ([], []))
      encPayload (encProd encBits encBits) := by
    convert hextract using 1
    funext pl
    simp only [unwrap]
    cases cfg.modWrap.unwrap kek pl.encModifier <;> rfl
  refine (isPPTOn_saePk_fpCollision_aux cfg ctxSTA.ssid modifier unwrap hE hextract' hframe).congr
    fun p => ?_
  simp only [saePkEvilTwinToFpCollision, unwrap, pmf_norm]
  refine congrArg _ (funext fun keys => congrArg _ (funext fun out => ?_))
  cases bitsToBytesBE? keys.1 <;> cases cfg.modWrap.unwrap kek out.1.encModifier <;> rfl

/-- Uniform strict `IsPPTOn` certificate for `saePkPlusEvilTwinToFpCollision`. -/
theorem isPPTOn_saePkPlusEvilTwinToFpCollision (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (kek : BitString bKek) (modifier : List Byte)
    {encUnit : Unit ↪ List Bool} {encPayload : SAEPKPlusConfirmPayload bConfirm ↪ List Bool}
    {E : SAEPKPlusEvilTwinForger bConfirm} (hE : IsOraclePPT encPayload E)
    (hextract : ComputableInPolyTime
      (fun pl : SAEPKPlusConfirmPayload bConfirm =>
        match cfg.bundleWrap.unwrap kek pl.encBundle with
        | some b => (bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]), [true])
        | none => ([], []))
      encPayload (encProd encBits encBits))
    (hframe : ComputableInPolyTime
      (fun pk : List Bool => match bitsToBytesBE? pk with
        | some kAp => (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]), true)
        | none => ([], false))
      encBits (encProd encBits encBool)) :
    IsPPTOn (encProd encUnary encUnit) (encProd encBits encBits)
      (fun p => saePkPlusEvilTwinToFpCollision cfg ctxSTA kek modifier E p.1 p.2) :=
  isPPTOn_saePk_fpCollision_aux cfg ctxSTA.ssid modifier
    (fun pl => cfg.bundleWrap.unwrap kek pl.encBundle) hE hextract hframe

private theorem saePk_evilTwin_unforgeability_aux {Payload : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modifier : List Byte) (unwrap : Payload → Option SAEPKBundle)
    (checkSta : List Bool → Payload → Bool)
    (hcheck : ∀ payload b expectedFp, unwrap payload = some b →
      checkSta expectedFp payload = true →
      saePkCheckFingerprint cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid b.modifier b.kAp
          expectedFp = true ∧
        cfg.sigScheme.verify (bytesToBitsBE b.kAp)
          (saePkSigData p apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac)
          b.keyAuth = true)
    (E : ℕ → List Bool → FunctionOracleComp Unit Payload) (n : ℕ) :
    let extractSig (pl : Payload) : List Bool × List Bool :=
      match unwrap pl with
      | some b =>
        (saePkSigData p apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac, b.keyAuth)
      | none => ([], [])
    let winGame : ProbComp Bool := do
      let keys ← cfg.sigScheme.keyGen n
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (cfg.sigScheme.signingOracle keys.2)) (E n keys.1)).run []
      match bitsToBytesBE? keys.1, unwrap out.1 with
      | some kAp, some b =>
        let expectedFp := saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid modifier kAp
        let sigMsg := saePkSigData p apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac
        return !out.2.contains sigMsg && checkSta expectedFp out.1
      | _, _ => return false
    let colFinder : CollisionFinderFor Unit := fun m _ => do
      let keys ← cfg.sigScheme.keyGen m
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (cfg.sigScheme.signingOracle keys.2)) (E m keys.1)).run []
      match bitsToBytesBE? keys.1, unwrap out.1 with
      | some kAp, some b =>
        return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
          bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]))
      | _, _ => return ([], [])
    Game.succProbability (ProbComp.eval winGame) ≤
      Game.succProbability (ProbComp.eval (cfg.sigScheme.eufCmaGame
        (fun m pk => extractSig <$> E m pk) n)) +
      Game.succProbability (ProbComp.eval (collisionExperiment
        (fun _ => saePkFpBitHash cfg.fpHash cfg.sec cfg.fpBits) (fun _ _ _ => true)
        colFinder n ())) := by
  intro extractSig winGame colFinder
  let joint : PMF ((List Bool × List Bool) × (Payload × List (List Bool))) :=
    (ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (cfg.sigScheme.signingOracle keys.2)) (E n keys.1)).run [])).map fun out => (keys, out)
  have h1 : ProbComp.eval winGame = joint.bind fun ⟨keys, out⟩ => PMF.pure (
      match bitsToBytesBE? keys.1, unwrap out.1 with
      | some kAp, some b =>
        let expectedFp := saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid modifier kAp
        let sigMsg := saePkSigData p apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac
        !out.2.contains sigMsg && checkSta expectedFp out.1
      | _, _ => false) := by
    simp only [winGame, joint, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun out => ?_))
    cases bitsToBytesBE? keys.1 <;> cases unwrap out.1 <;> simp [pmf_norm]
  have h2 : ProbComp.eval (cfg.sigScheme.eufCmaGame (fun m pk => extractSig <$> E m pk) n) =
      joint.bind fun ⟨keys, out⟩ => PMF.pure (
        let (msg, sig) := extractSig out.1
        !out.2.contains msg && cfg.sigScheme.verify keys.1 msg sig) := by
    dsimp only [WordSignatureScheme.eufCmaGame]
    simp only [pmf_norm, eval_interpret_map_sumHandler, joint, PMF.map, Function.comp_def]
  have h3 : ProbComp.eval (collisionExperiment
      (fun _ => saePkFpBitHash cfg.fpHash cfg.sec cfg.fpBits) (fun _ _ _ => true)
      colFinder n ()) =
      joint.bind fun ⟨keys, out⟩ => PMF.pure (
        match bitsToBytesBE? keys.1, unwrap out.1 with
        | some kAp, some b =>
          isCollisionFor (fun _ => saePkFpBitHash cfg.fpHash cfg.sec cfg.fpBits)
            (fun _ _ _ => true) n ()
            (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]))
            (bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]))
        | _, _ => false) := by
    simp only [collisionExperiment, colFinder, joint, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun out => ?_))
    cases bitsToBytesBE? keys.1 <;> cases unwrap out.1 <;> simp [isCollisionFor_self]
  rw [h1, h2, h3]
  refine Game.succProbability_bind_pure_le_add joint fun ⟨keys, out⟩ _ hwin => ?_
  cases hdec : bitsToBytesBE? keys.1 with
  | none => simp [hdec] at hwin
  | some kAp =>
    cases hunw : unwrap out.1 with
    | none => simp [hdec, hunw] at hwin
    | some b =>
      simp only [hdec, hunw, Bool.and_eq_true] at hwin
      simp only [extractSig, hunw]
      obtain ⟨hfp, hvf⟩ := hcheck out.1 b _ hunw hwin.2
      exact saePk_evilTwin_cases cfg ctxSTA.ssid modifier keys.1
        (saePkSigData p apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac) b.keyAuth
        out.2 kAp b.modifier b.kAp n hdec hwin.1 hfp hvf

/-- **Evil-Twin Unforgeability of Standard WPA3 SAE-PK (EUF-CMA + Fingerprint Collision):**
even when an adaptive attacker `E` knows the password, modifier, `KCK`, and `KEK`, its probability
of forging an AP Confirm payload accepted by `saePkStaVerify` is at most the EUF-CMA forgery
probability of `saePkEvilTwinToSigForger` against `cfg.sigScheme` plus the fingerprint collision
probability of `saePkEvilTwinToFpCollision`. -/
theorem saepk_evilTwin_unforgeability_le (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (modifier : List Byte)
    (E : SAEPKEvilTwinForger bConfirm) (n : ℕ) :
    Game.succProbability (ProbComp.eval (saePkEvilTwinGame p ks cfg variant ctxSTA kck kek scAP
        staMsg apMsg modifier E n)) ≤
      Game.succProbability (ProbComp.eval (cfg.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger p cfg ctxSTA kek staMsg apMsg E) n)) +
      Game.succProbability (ProbComp.eval (collisionExperiment
        (fun _ => saePkFpBitHash cfg.fpHash cfg.sec cfg.fpBits) (fun _ _ _ => true)
        (saePkEvilTwinToFpCollision cfg ctxSTA kek modifier E) n ())) := by
  let unwrap (pl : SAEPKConfirmPayload bConfirm) : Option SAEPKBundle :=
    (cfg.modWrap.unwrap kek pl.encModifier).map fun m' => ⟨m', pl.kAp, pl.keyAuth⟩
  have haux := saePk_evilTwin_unforgeability_aux p cfg ctxSTA staMsg apMsg modifier unwrap
    (fun fp pl => saePkStaVerify p ks cfg variant ctxSTA kck kek scAP staMsg apMsg fp pl)
    (fun pl b fp hunw hsta => by
      simp only [unwrap, Option.map_eq_some_iff] at hunw
      obtain ⟨m', hm', rfl⟩ := hunw
      dsimp only [saePkStaVerify] at hsta
      split_ifs at hsta with h1
      rw [hm'] at hsta
      dsimp only at hsta
      split_ifs at hsta with h2
      exact ⟨by simpa using h2, hsta⟩)
    E n
  have heq1 : saePkEvilTwinGame p ks cfg variant ctxSTA kck kek scAP staMsg apMsg modifier E n =
      (do
        let keys ← cfg.sigScheme.keyGen n
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (cfg.sigScheme.signingOracle keys.2)) (E n keys.1)).run []
        match bitsToBytesBE? keys.1, unwrap out.1 with
        | some kAp, some b =>
          let expectedFp := saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid modifier kAp
          let sigMsg := saePkSigData p apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac
          return !out.2.contains sigMsg &&
            saePkStaVerify p ks cfg variant ctxSTA kck kek scAP staMsg apMsg expectedFp out.1
        | _, _ => return false) := by
    simp only [saePkEvilTwinGame, unwrap]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun out => ?_))
    cases bitsToBytesBE? keys.1 <;> cases cfg.modWrap.unwrap kek out.1.encModifier <;> rfl
  have heq2 : saePkEvilTwinToSigForger p cfg ctxSTA kek staMsg apMsg E =
      (fun m pk => (fun pl => match unwrap pl with
        | some b =>
          (saePkSigData p apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac, b.keyAuth)
        | none => ([], [])) <$> E m pk) := by
    funext m pk
    dsimp only [saePkEvilTwinToSigForger]
    refine congrArg (· <$> E m pk) (funext fun pl => ?_)
    simp only [saePkExtractSig, unwrap]
    cases cfg.modWrap.unwrap kek pl.encModifier <;> rfl
  have heq3 : saePkEvilTwinToFpCollision cfg ctxSTA kek modifier E =
      (fun m _ => do
        let keys ← cfg.sigScheme.keyGen m
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (cfg.sigScheme.signingOracle keys.2)) (E m keys.1)).run []
        match bitsToBytesBE? keys.1, unwrap out.1 with
        | some kAp, some b =>
          return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
            bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]))
        | _, _ => return ([], [])) := by
    funext m _
    simp only [saePkEvilTwinToFpCollision, unwrap]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun out => ?_))
    cases bitsToBytesBE? keys.1 <;> cases cfg.modWrap.unwrap kek out.1.encModifier <;> rfl
  rw [heq1, heq2, heq3]
  exact haux

/-- **Evil-Twin Unforgeability of Hardened `SAE-PK+` (EUF-CMA + Fingerprint Collision):**
encrypting `(modifier, kAp, keyAuth)` jointly under `KEK` preserves the exact EUF-CMA + fingerprint
collision evil-twin unforgeability reduction. -/
theorem saepkPlus_evilTwin_unforgeability_le (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (modifier : List Byte)
    (E : SAEPKPlusEvilTwinForger bConfirm) (n : ℕ) :
    Game.succProbability (ProbComp.eval (saePkPlusEvilTwinGame p ks cfg variant ctxSTA kck kek scAP
        staMsg apMsg modifier E n)) ≤
      Game.succProbability (ProbComp.eval (cfg.sigScheme.eufCmaGame
        (saePkPlusEvilTwinToSigForger p cfg ctxSTA kek staMsg apMsg E) n)) +
      Game.succProbability (ProbComp.eval (collisionExperiment
        (fun _ => saePkFpBitHash cfg.fpHash cfg.sec cfg.fpBits) (fun _ _ _ => true)
        (saePkPlusEvilTwinToFpCollision cfg ctxSTA kek modifier E) n ())) :=
  saePk_evilTwin_unforgeability_aux p cfg ctxSTA staMsg apMsg modifier
    (fun pl : SAEPKPlusConfirmPayload bConfirm => cfg.bundleWrap.unwrap kek pl.encBundle)
    (fun fp pl => saePkPlusStaVerify p ks cfg variant ctxSTA kck kek scAP staMsg apMsg fp pl)
    (fun pl b fp hunw hsta => by
      dsimp only [saePkPlusStaVerify] at hsta
      split_ifs at hsta with h1
      rw [hunw] at hsta
      dsimp only at hsta
      split_ifs at hsta with h2
      exact ⟨by simpa using h2, hsta⟩)
    E n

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

/-- **WPA3 SAE-PK Proof-of-Work Fingerprint Target Bound (Lazy ROM):** finding any input whose
`w`-bit random-oracle digest has `8 * sec` leading zero bits followed by `expectedFp` in at most
`qMax` RO queries succeeds with probability at most `(qMax + 1) / 2 ^ (8 * sec + fpBits)`,
directly certifying the `8 * sec`-bit proof-of-work amplification of IEEE 802.11 SAE-PK (`sae_pk.c`
`sae_pk_valid_fingerprint`). Holds unconditionally for all `w` (when `w < 8 * sec + fpBits`, every
`w`-bit RO digest fails `saePkCheckFingerprint`, giving success probability `0`). -/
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

/-! ### Section 2: Standard SAE-PK Plaintext-`KeyAuth` Offline Dictionary Vulnerability -/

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
the true `modifier` with probability `1` — breaking PAKE offline dictionary-attack resistance. -/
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

/-- Passive offline dictionary attacker against standard SAE-PK: scans a finite candidate dictionary
`dict : List Dict` offline using `saePkOfflineModifierTest` with zero online interaction. -/
def saePkOfflineDictSearch {Dict : Type} (p : DragonflyParams q G) (cfg : SAEPKConfig bKek)
    (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict)
    (payload : SAEPKConfirmPayload bConfirm) : Option Dict :=
  dict.find? fun d => saePkOfflineModifierTest p cfg ctxSTA staMsg apMsg payload (modOf d)

/-- Passive offline dictionary recovery game against standard SAE-PK: draws a uniform secret
`d ← U(Dict)`, runs honest `saePkApConfirm` with `modOf d`, hands the plaintext payload to
`saePkOfflineDictSearch`, and accepts iff it outputs `some d`. -/
noncomputable def saePkOfflineRecoveryGame {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (kAp : List Byte) (skAp : List Bool)
    (modOf : Dict → List Byte) (dict : List Dict) : Game :=
  (PMF.uniformOfFintype Dict).bind fun d =>
    (ProbComp.eval (saePkApConfirm p ks cfg variant ctxSTA.peerCtx kck kek scAP
      apMsg staMsg (modOf d) kAp skAp)).map fun payload =>
        decide (saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict payload = some d)

private theorem list_find?_eq_some_of_unique {α : Type*} (f : α → Bool)
    (d : α) (l : List α) (hmem : d ∈ l) (htrue : f d = true)
    (hfalse : ∀ x ∈ l, x ≠ d → f x = false) :
    l.find? f = some d := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    by_cases hhd : hd = d
    · subst hhd; simp [List.find?, htrue]
    · have hf := hfalse hd (List.mem_cons_self ..) hhd
      have htl : d ∈ tl := (List.mem_cons.mp hmem).resolve_left (Ne.symm hhd)
      simp only [List.find?, hf]
      exact ih htl fun x hx => hfalse x (List.mem_cons_of_mem _ hx)

/-- **Exact Probability-1 Offline Dictionary Recovery Against Standard SAE-PK:** whenever `dict`
covers `Dict` and the AP signature does not falsely verify for a wrong modifier `modOf d'`
(`d' ≠ d`), the 0-online-query passive attacker `saePkOfflineDictSearch` recovers the exact secret
`d` (and hence the SAE-PK fingerprint/password) with probability **`1`**, separating standard
SAE-PK from PAKE offline dictionary resistance (`1 / |Dict|`). -/
theorem saepk_offline_dict_recovery_exact {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (n : ℕ) (kAp : List Byte) (skAp : List Bool)
    (hkey : (bytesToBitsBE kAp, skAp) ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support)
    (modOf : Dict → List Byte) (dict : List Dict) (hcover : ∀ d : Dict, d ∈ dict)
    (hbind : ∀ d d' : Dict, d' ≠ d → ∀ payload ∈ (ProbComp.eval (saePkApConfirm p ks cfg variant
      ctxSTA.peerCtx kck kek scAP apMsg staMsg (modOf d) kAp skAp)).support,
      saePkOfflineModifierTest p cfg ctxSTA staMsg apMsg payload (modOf d') = false) :
    Game.succProbability (saePkOfflineRecoveryGame p ks cfg variant ctxSTA kck kek scAP
      staMsg apMsg kAp skAp modOf dict) = 1 := by
  have hall : ∀ d : Dict,
      ((ProbComp.eval (saePkApConfirm p ks cfg variant ctxSTA.peerCtx kck kek scAP
        apMsg staMsg (modOf d) kAp skAp)).map fun payload =>
          decide (saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict payload = some d)) =
        PMF.pure true := fun d => by
    apply PMF.ext; intro b
    simp only [PMF.map_apply, PMF.pure_apply]
    trans (∑' payload, (ProbComp.eval (saePkApConfirm p ks cfg variant ctxSTA.peerCtx kck kek scAP
        apMsg staMsg (modOf d) kAp skAp)) payload * if b = true then 1 else 0)
    · refine tsum_congr fun payload => ?_
      by_cases hmem : payload ∈ (ProbComp.eval (saePkApConfirm p ks cfg variant ctxSTA.peerCtx
          kck kek scAP apMsg staMsg (modOf d) kAp skAp)).support
      · have hfind : saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict payload =
            some d :=
          list_find?_eq_some_of_unique _ d dict (hcover d)
            (saepk_offline_modifier_test_true p ks cfg variant ctxSTA kck kek scAP staMsg apMsg n
              (modOf d) kAp skAp hkey payload hmem)
            (fun x _ hne => hbind d x hne payload hmem)
        simp [hfind]
      · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      split_ifs <;> rfl
  have hgame : saePkOfflineRecoveryGame p ks cfg variant ctxSTA kck kek scAP staMsg apMsg kAp skAp
      modOf dict = PMF.pure true := by
    simp only [saePkOfflineRecoveryGame, hall, PMF.bind_const]
  simp [hgame, Game.succProbability]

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
unlike standard SAE-PK (which suffers probability-1 offline recovery via
`saepk_offline_dict_recovery_exact`), any `qMax`-query passive ROM attacker recovers a uniform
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
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4), BitString.ofList 4 (b.drop 8))
  confirmMac kck inp :=
    BitString.ofList 4 (List.ofFn kck ++ bytesToBitsBE inp)

private def pkCtxSta : SAESessionCtx :=
  ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [],
    [0x01, 0x02, 0x03, 0x04, 0x05, 0x06], [0x10, 0x20, 0x30, 0x40, 0x50, 0x60], .sta⟩

private def pkSecA : CommitSecrets 7 :=
  ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩⟩

private def pkSecB : CommitSecrets 7 :=
  ⟨⟨5, 3, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩⟩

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

private def pkTestConfig : SAEPKConfig 4 where
  sec := 1
  fpBits := 8
  fpHash _ := List.replicate 16 false
  sigScheme := pkTrivialWordSig
  modWrap := ⟨fun _ m => m, fun _ c => some c, fun _ _ => rfl⟩
  bundleWrap :=
    { wrap := fun _ b => lvCat [b.modifier, b.kAp, b.keyAuth.map fun x => if x then 1 else 0]
      unwrap := fun _ c => do
        let (m, r1) ← parsePrependLen c
        let (k, r2) ← parsePrependLen r1
        let (sigB, _) ← parsePrependLen r2
        some ⟨m, k, sigB.map fun x => x != 0⟩
      unwrap_wrap := fun _ b => by
        have hdec : (b.keyAuth.map fun x => if x then (1 : Byte) else 0).map (fun x => x != 0) =
            b.keyAuth := by
          rw [List.map_map]
          have hfn : ((fun x : Byte => x != 0) ∘ fun x : Bool => if x then (1 : Byte) else 0) =
              id := by funext x; cases x <;> decide
          simp [hfn]
        have hlast : parsePrependLen (prependLen (b.keyAuth.map fun x => if x then 1 else 0)) =
            some (b.keyAuth.map (fun x => if x then 1 else 0), []) := by
          simpa only [List.append_nil] using
            parsePrependLen_append (b.keyAuth.map fun x => if x then 1 else 0) []
        simp only [lvCat_cons, lvCat_nil, List.append_nil, Option.bind_eq_bind,
          parsePrependLen_append, Option.bind_some, hlast, hdec] }

private example :
    let msgA := commit (1 : ZMod 7) pkSecA
    let msgB := commit (1 : ZMod 7) pkSecB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    let E : SAEPKEvilTwinForger 4 := fun _ _ => pure ⟨fun _ => false, [], [], []⟩
    let EP : SAEPKPlusEvilTwinForger 4 := fun _ _ => pure ⟨fun _ => false, []⟩
    let F1 : FunctionOracleComp Unit (List Bool) :=
      ProbOracleComp.query ((), []) >>= fun _ => pure []
    Game.succProbability (ProbComp.eval (saePkEvilTwinGame pkParamsZ7 pkKeySchedule pkTestConfig
        .saev3 pkCtxSta kck kek 1 msgA msgB [0x42] E 1)) ≤
      Game.succProbability (ProbComp.eval (pkTestConfig.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger pkParamsZ7 pkTestConfig pkCtxSta kek msgA msgB E) 1)) +
      Game.succProbability (ProbComp.eval (collisionExperiment
        (fun _ => saePkFpBitHash pkTestConfig.fpHash pkTestConfig.sec pkTestConfig.fpBits)
        (fun _ _ _ => true)
        (saePkEvilTwinToFpCollision pkTestConfig pkCtxSta kek [0x42] E) 1 ())) ∧
    Game.succProbability (ProbComp.eval (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule
        pkTestConfig .saev3 pkCtxSta kck kek 1 msgA msgB [0x42] EP 1)) ≤
      Game.succProbability (ProbComp.eval (pkTestConfig.sigScheme.eufCmaGame
        (saePkPlusEvilTwinToSigForger pkParamsZ7 pkTestConfig pkCtxSta kek msgA msgB EP) 1)) +
      Game.succProbability (ProbComp.eval (collisionExperiment
        (fun _ => saePkFpBitHash pkTestConfig.fpHash pkTestConfig.sec pkTestConfig.fpBits)
        (fun _ _ _ => true)
        (saePkPlusEvilTwinToFpCollision pkTestConfig pkCtxSta kek [0x42] EP) 1 ())) ∧
    Game.succProbability (saePkRomFpTargetGame 12 1 4 (fun _ => false) F1) ≤
      ((1 + 1 : ℕ) : ℝ≥0) / (2 ^ (8 * 1 + 4) : ℝ≥0) ∧
    (((1 + 1 : ℕ) : ℝ≥0) / (2 ^ (8 * 1 + 4) : ℝ≥0) < 1) := by
  intro msgA msgB kck kek E EP F1
  have hQ1 : F1.IsQueryBounded 1 :=
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure [] 0
  exact ⟨
    saepk_evilTwin_unforgeability_le pkParamsZ7 pkKeySchedule pkTestConfig .saev3 pkCtxSta
      kck kek 1 msgA msgB [0x42] E 1,
    saepkPlus_evilTwin_unforgeability_le pkParamsZ7 pkKeySchedule pkTestConfig .saev3 pkCtxSta
      kck kek 1 msgA msgB [0x42] EP 1,
    saepk_rom_fp_target_le (w := 12) (sec := 1) (fpBits := 4) (fun _ => false) F1 hQ1,
    by norm_num⟩

/-- Non-vacuous separation witness on `ZMod 7`, `Fin 4`, `sampleWidth = 8`, `qMax = 1`: standard
SAE-PK suffers probability-1 offline recovery while `SAE-PK+` stays strictly below `1`. -/
private example :
    let msgA := commit (1 : ZMod 7) pkSecA
    let msgB := commit (1 : ZMod 7) pkSecB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    let modOf : Fin 4 → List Byte := fun i => [⟨i.val, by omega⟩]
    let dict : List (Fin 4) := [0, 1, 2, 3]
    let pweOf : Fin 4 → ZMod 7 := fun i => ((i.val + 1 : ℕ) : ZMod 7)
    let mkBundleOf : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ _ => fun _ => false
    let F1 : SAEPKPlusPassiveView 7 4 4 (ZMod 7) → FunctionOracleComp Unit (Fin 4) :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure 0
    Game.succProbability (saePkOfflineRecoveryGame pkParamsZ7 pkKeySchedule pkTestConfig .saev3
        pkCtxSta kck kek 1 msgA msgB [0xaa] [true] modOf dict) = 1 ∧
    Experiment.succProbability
        (saePkPlusOfflineDictRecoveryGame (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7 pkEncZ7Bits
          .saev3 pkCtxSta 1 1 pweOf mkBundleOf F1) ≤
      (4 : ℝ≥0)⁻¹ + 4 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + (1 : ℝ≥0) / (7 : ℝ≥0) +
        (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) ∧
    ((4 : ℝ≥0)⁻¹ + 4 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + (1 : ℝ≥0) / (7 : ℝ≥0) +
        (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) < 1) := by
  intro msgA msgB kck kek modOf dict pweOf mkBundleOf F1
  have hkey : (bytesToBitsBE [0xaa], [true]) ∈
      (ProbComp.eval (pkTestConfig.sigScheme.keyGen 1)).support := by
    simp [pkTestConfig, pkTrivialWordSig]
  have hcover : ∀ d : Fin 4, d ∈ dict := by intro d; fin_cases d <;> decide
  have hbind : ∀ d d' : Fin 4, d' ≠ d →
      ∀ payload ∈ (ProbComp.eval (saePkApConfirm pkParamsZ7 pkKeySchedule pkTestConfig .saev3
        pkCtxSta.peerCtx kck kek 1 msgB msgA (modOf d) [0xaa] [true])).support,
      saePkOfflineModifierTest pkParamsZ7 pkTestConfig pkCtxSta msgA msgB payload (modOf d') =
        false := by
    intro d d' hne payload hmem
    dsimp only [saePkApConfirm, pkTestConfig, pkTrivialWordSig] at hmem
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.mem_support_pure_iff] at hmem
    subst hmem
    simp only [saePkOfflineModifierTest, pkTestConfig, pkTrivialWordSig, beq_eq_false_iff_ne]
    intro heq
    have hm := (saePkSigData_injective pkParamsZ7 heq).2.2.1
    have hval : d.val = d'.val := by
      have hhd := congrArg (fun l : List Byte => (l.headD 0).val) hm
      simpa [modOf] using hhd
    exact hne (Fin.ext hval.symm)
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
  exact ⟨
    saepk_offline_dict_recovery_exact pkParamsZ7 pkKeySchedule pkTestConfig .saev3 pkCtxSta
      kck kek 1 msgA msgB 1 [0xaa] [true] hkey modOf dict hcover hbind,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using hsec,
    by norm_num⟩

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

end Witnesses

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
