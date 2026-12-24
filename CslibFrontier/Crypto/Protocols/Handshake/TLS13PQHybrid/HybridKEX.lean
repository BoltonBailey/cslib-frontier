/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridCore
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Active 1-RTT TLS 1.3 PQ/T Hybrid Handshake: Dual-PRF Best-of-Both-Worlds Reductions

Active 1-RTT security experiments and Dual-PRF best-of-both-worlds reductions for the
`TLS13HybridScheme` defined in `HybridCore.lean`:

* **Dual-PRF best-of-both-worlds active forward secrecy**: even when the server's long-term
  signing key `sk` is revealed after the handshake completes, under `δ_pq`-correctness of
  `S.pqKEM` (`S.pqKEM.DeltaCorrect δ_pq`, accommodating FIPS 203 ML-KEM-768/1024 and specializing
  to exact `KEM.Correct` at `δ_pq = 0`), the adversary's real-vs-random advantage on `(cATS, sATS)`
  is bounded in `ℝ≥0` (up to `+ δ_pq` and `+ 6 * δ`) by **either**:
  - the **PQ leg** (`tls13Hybrid_fs_adv_le_pq`): 1-time EUF-CMA, CRHF, `pqKEM` IND-CPA, left-slot
    Dual-PRF `PRF.advantage (S.extractHybrid S.derivedEarly)`, `expand` PRF, and `extractZero`
    KDF, requiring **no** classical DDH assumption or group bijectivity; **or**
  - the **classical leg** (`tls13Hybrid_fs_adv_le_trad`): 1-time EUF-CMA, CRHF, classical DDH
    (with `+ 8 / q` unit-to-`ZMod q` transfer for prime `q`), right-slot Dual-PRF
    `KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)`, `expand` PRF, and `extractZero`
    KDF, requiring **no** PQ KEM security assumption (only `δ_pq`-correctness);
  - yielding the combined best-of-both-worlds minimum bound (`tls13Hybrid_fs_adv_le_min`).
* **Dual-PRF best-of-both-worlds active transcript binding**: under `δ_pq`-correctness of
  `S.pqKEM`, active MITM transcript disagreement probability is bounded (up to `+ δ_pq`, `+ 4 * δ`,
  and `+ 4 / q` on the classical leg) via either the PQ leg
  (`tls13Hybrid_transcriptBinding_adv_le_pq`) or the classical leg
  (`tls13Hybrid_transcriptBinding_adv_le_trad`), plus `Finished` MAC unforgeability.

Uniform `(1^n, d)` strict-PPT and strict oracle-PPT efficiency certificates for every explicit
reduction below live in `CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Efficiency`;
uniform asymptotic best-of-both-worlds key indistinguishability lives in `Asymptotic`.

## Scope

Single-session 1-RTT server-authenticated PQ/T hybrid handshake core using uniform unit scalars
`$ᵗ (ZMod q)ˣ` in the protocol experiments and enforcing traditional DH share and
shared-secret non-zero validation in `serverRespond` and `clientFinish` (`HybridMitm.phase2`
receives `Option (HybridServerFlight ...)` so an active MITM can observe server aborts and still
attempt to fool the client). All reductions are parameterized by an explicit fair-coin scalar
sampler `sampleExp` with `CloseTo` transfer `δ` to uniform units `(ZMod q)ˣ`, and
`S.pqKEM.DeltaCorrect δ_pq` decapsulation-failure bound `δ_pq` (including on the classical `_trad`
leg since client acceptance still runs `S.pqKEM.decaps`). Models `EE`, `Cert`, `CV`, and `Fin` in
plaintext without PSK/0-RTT, client certificates, or concurrent multi-session server oracles.

## Main definitions

* `TLS13HybridScheme.HybridMitm`, `TLS13HybridScheme.HybridFSAdversary`,
  `TLS13HybridScheme.tls13HybridFSExperiment`,
  `TLS13HybridScheme.tls13HybridTranscriptBindingExperiment`: active MITM, forward-secrecy, and
  transcript-binding security experiments.
* Explicit reductions: `hybridToSigForger`, `hybridToCVCRHF`, `hybridToBindCRHF`, `hybridToPQKEM`,
  `hybridToDualPRFLeft`, `hybridToDDH`, `hybridToDualPRFRight`, `hybridToHsExpandPRF`,
  `hybridFSToMsExtractKDF`, `hybridFSToApExpandPRF`, `hybridBindToFkKDF`,
  `hybridBindToMACChoose`, `hybridBindToMACGuess`.

## Main results

* `TLS13HybridScheme.tls13Hybrid_fs_adv_le_pq`, `TLS13HybridScheme.tls13Hybrid_fs_adv_le_trad`,
  `TLS13HybridScheme.tls13Hybrid_fs_adv_le_min`: active forward-secrecy bounds under PQ KEM +
  left Dual-PRF, classical DDH + right Dual-PRF, and their minimum.
* `TLS13HybridScheme.tls13Hybrid_transcriptBinding_adv_le_pq`,
  `TLS13HybridScheme.tls13Hybrid_transcriptBinding_adv_le_trad`,
  `TLS13HybridScheme.tls13Hybrid_transcriptBinding_adv_le_min`: active transcript-binding bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4, 8.1, 10.5, and 11.5.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2.
* Background standards (primary-source section locators not verified in this file):
  RFC 8446 / RFC 9846 (`tls13bis`), RFC 9954 (`draft-ietf-tls-hybrid-design`), RFC 10024
  (`draft-ietf-tls-ecdhe-mlkem`), and Dowling–Fischlin–Günther–Stebila (J. Cryptology 2021).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake Cslib.Probability
open scoped NNReal

namespace TLS13HybridScheme

/-! ### 2. Active Adversaries, Experiments, and Explicit Dual-PRF Reductions -/

/-- Two-phase active MITM adversary against a 1-RTT PQ/T hybrid TLS 1.3 handshake. -/
structure HybridMitm (PQPK PQCT G R Aux Sig K PK St₁ St₂ : Type) where
  /-- Given server public key and honest `ClientHello`, deliver `CH'` to server and save `St₁`. -/
  phase1 : PK → HybridClientHello PQPK G R → ProbComp (HybridClientHello PQPK G R × St₁)
  /-- Given `St₁` and optional honest server flight (`none` if the server aborted on an invalid
  traditional DH share), deliver candidate `flightC` to client and save `St₂`. -/
  phase2 : St₁ → Option (HybridServerFlight PQCT G R Aux Sig K) →
    ProbComp (HybridServerFlight PQCT G R Aux Sig K × St₂)

/-- Active forward-secrecy adversary extending `HybridMitm` with a post-handshake distinguisher
receiving the compromised long-term server signing key `sk` and optional challenge traffic keys. -/
structure HybridFSAdversary (PQPK PQCT G R Aux Sig K PK SK St₁ St₂ : Type)
    extends HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂ where
  /-- Post-handshake distinguisher receiving compromised `sk` and challenge `(cATS, sATS)`. -/
  phase3 : St₂ → SK → Option (K × K) → ProbComp Bool

/-- Post-handshake continuation context once `CH' = CH` and `T_cv_C = T_cv_S` match. -/
structure HybridMatchedInput (PQPK PQCT G R Aux Sig K SK St₂ : Type) where
  /-- Adversary state after `phase2`. -/
  state : St₂
  /-- Compromised server long-term signing key. -/
  sk : SK
  /-- Server full transcript. -/
  serverTranscript : HybridFullTranscript PQPK PQCT G R Aux Sig K
  /-- Client full transcript. -/
  clientTranscript : HybridFullTranscript PQPK PQCT G R Aux Sig K
  /-- Client `CertificateVerify` verification result. -/
  sigValid : Bool
  /-- Shared handshake `serverFinishedKey`. -/
  finishedKey : K
  /-- Shared `derivedHandshake` secret feeding `masterSecret`. -/
  derivedHandshake : K

/-- Saved state between the `choose` and `guess` stages of `oneTimeForgeExperiment` for
hybrid `Finished` MAC unforgeability. -/
structure HybridBindMACState (PQPK PQCT G R Sig St₁ : Type) where
  /-- Honest hybrid `ClientHello`. -/
  ch : HybridClientHello PQPK G R
  /-- Honest hybrid `ServerHello`. -/
  sh : HybridServerHello PQCT G R
  /-- Server `CertificateVerify` signature. -/
  sig : Sig
  /-- Adversary state from `phase1`. -/
  st₁ : St₁

section SecurityDefs

variable {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₁ St₂ : Type}
  {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
  [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
  [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)

/-- Collision-finding experiment for `S.hash`. -/
@[expose] def hybridCollisionExperiment (finder : ProbComp (List Byte × List Byte)) :
    Experiment := do
  let pair ← finder
  return decide (pair.1 ≠ pair.2 ∧ S.hash pair.1 = S.hash pair.2)

/-- Active 1-RTT PQ/T Hybrid Forward Secrecy experiment (`ideal = false`: real application
traffic secrets; `ideal = true`: independent uniform keys). Draws ephemeral DH unit scalars from
`(ZMod q)ˣ` and reveals `sk` post-handshake. -/
@[expose] noncomputable def tls13HybridFSExperiment
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) (ideal : Bool) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let (pqPK, pqSK) ← S.pqKEM.keyGen
  let x ← $ᵗ (ZMod q)ˣ
  let y ← $ᵗ (ZMod q)ˣ
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqPK (x : ZMod q)
  let (ch', st₁) ← A.phase1 pk ch
  let srv ← S.serverRespond sk rS (y : ZMod q) ch'
  let (flightC, st₂) ← A.phase2 st₁ (srv.map Prod.fst)
  match S.clientFinish pk pqSK (x : ZMod q) ch flightC with
  | none => A.phase3 st₂ sk none
  | some (_, ksC) =>
    if ideal then
      let kc ← $ᵗ K
      let ks ← $ᵗ K
      A.phase3 st₂ sk (some (kc, ks))
    else
      A.phase3 st₂ sk (some (ksC.clientAppTrafficSecret, ksC.serverAppTrafficSecret))

/-- Active hybrid transcript-binding break experiment: wins when the honest client accepts on a
full transcript that does not match an accepting honest server transcript (including when the
server aborted on an invalid traditional DH share). -/
@[expose] noncomputable def tls13HybridTranscriptBindingExperiment
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let (pqPK, pqSK) ← S.pqKEM.keyGen
  let x ← $ᵗ (ZMod q)ˣ
  let y ← $ᵗ (ZMod q)ˣ
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqPK (x : ZMod q)
  let (ch', st₁) ← M.phase1 pk ch
  let srv ← S.serverRespond sk rS (y : ZMod q) ch'
  let (flightC, _) ← M.phase2 st₁ (srv.map Prod.fst)
  match S.clientFinish pk pqSK (x : ZMod q) ch flightC with
  | none => return false
  | some (tC, _) => return decide (srv.map (fun (_, tS, _) => tS) ≠ some tC)

/-- Shared post-handshake continuation for Forward Secrecy (real application keys). -/
-- negative-witness: exempt (internal reduction continuation returning Experiment, not a game)
@[expose] def hybridFSCont (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (inp : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂) : Experiment :=
  if inp.sigValid &&
      decide (inp.clientTranscript.finished =
        S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
    let ms := S.extractZero inp.derivedHandshake
    let thAp := S.apHash inp.clientTranscript
    A.phase3 inp.state inp.sk (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
  else
    A.phase3 inp.state inp.sk none

/-- Shared post-handshake continuation for Forward Secrecy (ideal uniform application keys). -/
-- negative-witness: exempt (internal reduction continuation returning Experiment, not a game)
@[expose] noncomputable def hybridFSIdealCont
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (inp : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂) : Experiment :=
  if inp.sigValid &&
      decide (inp.clientTranscript.finished =
        S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
    do
      let kc ← $ᵗ K
      let ks ← $ᵗ K
      A.phase3 inp.state inp.sk (some (kc, ks))
  else
    A.phase3 inp.state inp.sk none

/-- Shared post-handshake continuation for transcript-binding `Finished` MAC forgery. -/
-- negative-witness: exempt (internal reduction continuation returning Experiment, not a game)
@[expose] def hybridBindCont (inp : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂) :
    Experiment :=
  pure (inp.sigValid &&
    decide (S.finHash inp.clientTranscript.fin ≠ S.finHash inp.serverTranscript.fin) &&
    decide (inp.clientTranscript.finished =
      S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)))

/-- **1-time EUF-CMA signature reduction**: runs `M` against at most one signing oracle query
(skipping the signing query and passing `none` to `M.phase2` when the server DH validation check
fails) using exponent sampler `sampleExp`. -/
@[expose] noncomputable def hybridToSigForger (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) (pk : PK) :
    ProbOracleComp (fun _ : List Byte => Sig) (List Byte × Sig) := do
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let ch := S.clientInit rC pqKeys.1 x
  let (ch', st₁) ← ProbOracleComp.sample (M.phase1 pk ch)
  let shTrad := y • S.g
  let dh := y • ch'.tradShare
  let flightOpt ←
    if ch'.tradShare = 0 ∨ shTrad = 0 ∨ dh = 0 then
      pure none
    else do
      let enc ← ProbOracleComp.sample (S.pqKEM.encaps ch'.pqPK)
      let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, shTrad⟩
      let tCV_S : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
      let sig ← ProbOracleComp.query (S.cvSignMsg tCV_S)
      let tFin_S : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_S, sig⟩
      let hs := S.extractHybrid S.derivedEarly enc.2 dh
      let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
      let fk := S.deriveFinishedKey sHTS
      let fin := S.mac fk (S.finHash tFin_S)
      pure (some ⟨sh, S.serverEE, S.serverCert, sig, fin⟩)
  let (flightC, _) ← ProbOracleComp.sample (M.phase2 st₁ flightOpt)
  return (S.cvSignMsg ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩, flightC.certVerify)

/-- **CRHF collision finder for `T_cv`**: runs `M` with `sampleExp` and outputs
`(encodeCV T_cv_C, encodeCV T_cv_S)` when the server accepts (and `([], [])` on server abort). -/
@[expose] noncomputable def hybridToCVCRHF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp (List Byte × List Byte) := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqKeys.1 x
  let (ch', st₁) ← M.phase1 pk ch
  match ← S.serverRespond sk rS y ch' with
  | none =>
    let _ ← M.phase2 st₁ none
    return ([], [])
  | some (flightS, tS, _) =>
    let (flightC, _) ← M.phase2 st₁ (some flightS)
    let tCV_C : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
    return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)

/-- **Unified CRHF collision finder for transcript binding**. -/
@[expose] noncomputable def hybridToBindCRHF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp (List Byte × List Byte) := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqKeys.1 x
  let (ch', st₁) ← M.phase1 pk ch
  match ← S.serverRespond sk rS y ch' with
  | none =>
    let _ ← M.phase2 st₁ none
    return ([], [])
  | some (flightS, tS, _) =>
    let (flightC, _) ← M.phase2 st₁ (some flightS)
    let tCV_C : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
    let tFin_C : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
    if tCV_C ≠ tS.fin.cv then
      return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)
    else
      return (S.wire.encodeFinTranscript tFin_C, S.wire.encodeFinTranscript tS.fin)

/-- Common matched-transcript prefix parameterized by `(pqPK, pqCT, X, Y, fk, dHS)`. Returns
`none` whenever `ch' ≠ ch` or `tCV_C ≠ tCV_S`, and `some inp` otherwise. -/
@[expose] def hybridRunMatchedInput (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (pk : PK) (sk : SK) (rC rS : R) (pqPK : PQPK) (pqCT : PQCT) (X Y : G) (fk dHS : K) :
    ProbComp (Option (HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂)) := do
  let ch : HybridClientHello PQPK G R := ⟨rC, pqPK, X⟩
  let (ch', st₁) ← M.phase1 pk ch
  if ch' ≠ ch then
    return none
  else
    let sh : HybridServerHello PQCT G R := ⟨rS, pqCT, Y⟩
    let tCV_S : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let sig ← S.sigSign sk (S.cvSignMsg tCV_S)
    let tFin_S : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_S, sig⟩
    let fin := S.mac fk (S.finHash tFin_S)
    let tFull_S : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin_S, fin⟩
    let (flightC, st₂) ← M.phase2 st₁ (some ⟨sh, S.serverEE, S.serverCert, sig, fin⟩)
    let tCV_C : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
    if tCV_C ≠ tCV_S then
      return none
    else
      let tFin_C : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      let tFull_C : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin_C, flightC.finished⟩
      let sigOk := S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify
      return some ⟨st₂, sk, tFull_S, tFull_C, sigOk, fk, dHS⟩

/-- Common matched-transcript runner parameterized by `(pqPK, pqCT, X, Y, fk, dHS)` and `cont`. -/
@[expose] def hybridRunMatchedStage (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (pk : PK) (sk : SK) (rC rS : R) (pqPK : PQPK) (pqCT : PQCT) (X Y : G) (fk dHS : K) :
    Experiment := do
  match ← hybridRunMatchedInput S M pk sk rC rS pqPK pqCT X Y fk dHS with
  | none => return false
  | some inp => cont inp

/-- **PQ-leg KEM IND-CPA reduction (`hybridToPQKEM`)**: embeds a `KEM.Challenge PQPK PQCT PQSS`
into `(CH.pqPK, SH.pqCT, ssPQ)` while sampling classical DH scalars locally via `sampleExp`. -/
-- negative-witness: exempt (explicit KEM IND-CPA reduction adversary, not a security game)
@[expose] noncomputable def hybridToPQKEM (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (chal : KEM.Challenge PQPK PQCT PQSS) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let X := x • S.g
  let Y := y • S.g
  let hs := S.extractHybrid S.derivedEarly chal.key ((x * y) • S.g)
  let thHs := S.hsHash ⟨rC, chal.pk, X⟩ ⟨rS, chal.ct, Y⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  hybridRunMatchedStage S M cont pk sk rC rS chal.pk chal.ct X Y
    (S.deriveFinishedKey sHTS) (S.expand hs .derived S.emptyHash)

/-- **PQ-leg Left-Slot Dual-PRF reduction (`hybridToDualPRFLeft`)**: queries the left-keyed
`extractHybrid derivedEarly` oracle once at `ssTrad = (x * y) • S.g` while sampling `pqKEM`
public parameters locally. -/
@[expose] noncomputable def hybridToDualPRFLeft (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    ProbOracleComp (fun _ : G => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let X := x • S.g
  let Y := y • S.g
  let hs ← ProbOracleComp.query ((x * y) • S.g)
  let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  ProbOracleComp.sample (hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 X Y
    (S.deriveFinishedKey sHTS) (S.expand hs .derived S.emptyHash))

/-- **Classical-leg DDH reduction (`hybridToDDH`)**: embeds `(X, Y, Z)` into classical shares and
DH secret while running `S.pqKEM.keyGen` and `S.pqKEM.encaps` locally. -/
-- negative-witness: exempt (explicit DDH reduction adversary, not a security game)
@[expose] noncomputable def hybridToDDH (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (X Y Z : G) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let enc ← S.pqKEM.encaps pqKeys.1
  let hs := S.extractHybrid S.derivedEarly enc.2 Z
  let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 X Y
    (S.deriveFinishedKey sHTS) (S.expand hs .derived S.emptyHash)

/-- **Classical-leg Right-Slot Dual-PRF reduction (`hybridToDualPRFRight`)**: queries the
right-keyed `Function.swap (extractHybrid derivedEarly)` oracle once at `ssPQ = enc.2` while
sampling `x, y ← sampleExp`. -/
@[expose] noncomputable def hybridToDualPRFRight (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    ProbOracleComp (fun _ : PQSS => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let X := x • S.g
  let Y := y • S.g
  let hs ← ProbOracleComp.query enc.2
  let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  ProbOracleComp.sample (hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 X Y
    (S.deriveFinishedKey sHTS) (S.expand hs .derived S.emptyHash))

/-- **HKDF-Expand (`handshakeSecret` stage) PRF reduction**: queries `expand` on the two distinct
labels `(.sHsTraffic, thHs)` and `(.derived, emptyHash)`. -/
@[expose] noncomputable def hybridToHsExpandPRF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    ProbOracleComp (fun _ : TLS13Label × D => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let X := x • S.g
  let Y := y • S.g
  let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
  let sHTS ← ProbOracleComp.query (TLS13Label.sHsTraffic, thHs)
  let dHS ← ProbOracleComp.query (TLS13Label.derived, S.emptyHash)
  ProbOracleComp.sample (hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 X Y
    (S.deriveFinishedKey sHTS) dHS)

/-- **HKDF-Extract (`masterSecret` stage) KDF reduction** for hybrid Forward Secrecy. -/
-- negative-witness: exempt (explicit KDF reduction adversary, not a security game)
@[expose] noncomputable def hybridFSToMsExtractKDF (sampleExp : ProbComp (ZMod q))
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) (ms : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let enc ← S.pqKEM.encaps pqKeys.1
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let sHTS ← $ᵗ K
  hybridRunMatchedStage S A.toHybridMitm
    (fun inp =>
      if inp.sigValid &&
          decide (inp.clientTranscript.finished =
            S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
        let thAp := S.apHash inp.clientTranscript
        A.phase3 inp.state inp.sk
          (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
      else
        A.phase3 inp.state inp.sk none)
    pk sk rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
    (S.deriveFinishedKey sHTS) S.earlySecret

/-- **HKDF-Expand (`masterSecret` stage) PRF reduction** for hybrid Forward Secrecy. -/
@[expose] noncomputable def hybridFSToApExpandPRF (sampleExp : ProbComp (ZMod q))
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    ProbOracleComp (fun _ : TLS13Label × D => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
  let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let sHTS ← ProbOracleComp.sample ($ᵗ K)
  let fk := S.deriveFinishedKey sHTS
  match ← ProbOracleComp.sample (hybridRunMatchedInput S A.toHybridMitm pk sk rC rS
      pqKeys.1 enc.1 (x • S.g) (y • S.g) fk S.earlySecret) with
  | none => return false
  | some inp =>
    if inp.sigValid &&
        decide (inp.clientTranscript.finished =
          S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
      let thAp := S.apHash inp.clientTranscript
      let kc ← ProbOracleComp.query (TLS13Label.cApTraffic, thAp)
      let ks ← ProbOracleComp.query (TLS13Label.sApTraffic, thAp)
      ProbOracleComp.sample (A.phase3 inp.state inp.sk (some (kc, ks)))
    else
      ProbOracleComp.sample (A.phase3 inp.state inp.sk none)

/-- **HKDF-Expand (`serverFinishedKey`) KDF reduction** for hybrid transcript binding. -/
-- negative-witness: exempt (explicit KDF reduction adversary, not a security game)
@[expose] noncomputable def hybridBindToFkKDF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) (fk : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let enc ← S.pqKEM.encaps pqKeys.1
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  hybridRunMatchedStage S M (hybridBindCont S) pk sk rC rS pqKeys.1 enc.1
    (x • S.g) (y • S.g) fk S.earlySecret

/-- **One-time `Finished` MAC reduction (choose stage)** for hybrid transcript binding. -/
@[expose] noncomputable def hybridBindToMACChoose (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp (D × HybridBindMACState PQPK PQCT G R Sig St₁) := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let enc ← S.pqKEM.encaps pqKeys.1
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : HybridClientHello PQPK G R := ⟨rC, pqKeys.1, x • S.g⟩
  let (_, st₁) ← M.phase1 pk ch
  let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, y • S.g⟩
  let tCV_S : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV_S)
  return (S.finHash ⟨tCV_S, sig⟩, ⟨ch, sh, sig, st₁⟩)

/-- **One-time `Finished` MAC reduction (guess stage)** for hybrid transcript binding. -/
@[expose] def hybridBindToMACGuess (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (st : HybridBindMACState PQPK PQCT G R Sig St₁) (fin : K) : ProbComp (D × K) := do
  let (flightC, _) ← M.phase2 st.st₁ (some ⟨st.sh, S.serverEE, S.serverCert, st.sig, fin⟩)
  let tCV_C : HybridCVTranscript PQPK PQCT G R Aux := ⟨st.ch, flightC.sh, flightC.ee, flightC.cert⟩
  return (S.finHash ⟨tCV_C, flightC.certVerify⟩, flightC.finished)

end SecurityDefs

/-! ### 3. Modular Game-Hop Helpers and Headline Dual-PRF Reductions -/

section SecurityProofs

open scoped ENNReal

private structure HybridPrefixOut (PQPK PQSK PQCT G : Type) (q : ℕ)
    (R Aux Sig K PK SK St₂ : Type) where
  pk : PK
  sk : SK
  pqPK : PQPK
  pqSK : PQSK
  x : ZMod q
  y : ZMod q
  rC : R
  rS : R
  ch : HybridClientHello PQPK G R
  tS : Option (HybridFullTranscript PQPK PQCT G R Aux Sig K)
  flightC : HybridServerFlight PQCT G R Aux Sig K
  st₂ : St₂

private def HybridPrefixOut.tCV_C {PQPK PQSK PQCT G R Aux Sig K PK SK St₂ : Type} {q : ℕ}
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) :
    HybridCVTranscript PQPK PQCT G R Aux :=
  ⟨o.ch, o.flightC.sh, o.flightC.ee, o.flightC.cert⟩

private def HybridPrefixOut.tFin_C {PQPK PQSK PQCT G R Aux Sig K PK SK St₂ : Type} {q : ℕ}
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) :
    HybridFinTranscript PQPK PQCT G R Aux Sig :=
  ⟨o.tCV_C, o.flightC.certVerify⟩

private def HybridPrefixOut.sigForged {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₂ : Type}
    {q : ℕ} (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) : Bool :=
  S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify &&
    match o.tS with
    | none => true
    | some tS => decide (S.cvSignMsg o.tCV_C ≠ S.cvSignMsg tS.fin.cv)

private def HybridPrefixOut.badCV {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₂ : Type}
    {q : ℕ} [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
    [DecidableEq Aux] (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) : Bool :=
  S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify &&
    match o.tS with
    | none => true
    | some tS => decide (o.tCV_C ≠ tS.fin.cv)

private def HybridPrefixOut.cvCollision {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₂ : Type}
    {q : ℕ} [DecidableEq D]
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) : Bool :=
  match o.tS with
  | none => false
  | some tS =>
      decide (S.wire.encodeCVTranscript o.tCV_C ≠ S.wire.encodeCVTranscript tS.fin.cv ∧
        S.cvHash o.tCV_C = S.cvHash tS.fin.cv)

private def HybridPrefixOut.bindCollision {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₂ : Type}
    {q : ℕ} [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
    [DecidableEq Aux] [DecidableEq D]
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) : Bool :=
  match o.tS with
  | none => false
  | some tS =>
      if o.tCV_C ≠ tS.fin.cv then o.cvCollision S
      else decide (S.wire.encodeFinTranscript o.tFin_C ≠ S.wire.encodeFinTranscript tS.fin ∧
        S.finHash o.tFin_C = S.finHash tS.fin)

variable {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₁ St₂ : Type}
  {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS]
  [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
  [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig]
  (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)

private noncomputable def uniformUnitVal (q : ℕ) [NeZero q] : ProbComp (ZMod q) :=
  Units.val <$> ($ᵗ (ZMod q)ˣ)

private noncomputable def matchedUnitsGame
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) : Experiment := do
  let x ← uniformUnitVal q
  let y ← uniformUnitVal q
  hybridToDDH S M cont (x • S.g) (y • S.g) ((x * y) • S.g)

private noncomputable def hybridPrefix (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp (HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) := do
  let (pk, sk) ← S.sigKeyGen
  let (pqPK, pqSK) ← S.pqKEM.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqPK x
  let (ch', st₁) ← M.phase1 pk ch
  let srv ← S.serverRespond sk rS y ch'
  let (flightC, st₂) ← M.phase2 st₁ (srv.map Prod.fst)
  return ⟨pk, sk, pqPK, pqSK, x, y, rC, rS, ch, srv.map (fun r => r.2.1), flightC, st₂⟩

private noncomputable def hybridUniformHsStage (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let pqKeys ← S.pqKEM.keyGen
  let enc ← S.pqKEM.encaps pqKeys.1
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let sHTS ← $ᵗ K
  let dHS ← $ᵗ K
  hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
    (S.deriveFinishedKey sHTS) dHS

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype R] [Nonempty R] in
private theorem closeTo_two_exp {α : Type} (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (f : ZMod q → ZMod q → PMF α) :
    CloseTo (((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val).bind fun x =>
        ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val).bind (f x))
      ((ProbComp.eval sampleExp).bind fun x => (ProbComp.eval sampleExp).bind (f x))
      ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
  simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem closeTo_hybridPrefix (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    CloseTo (ProbComp.eval (hybridPrefix S (uniformUnitVal q) M))
      (ProbComp.eval (hybridPrefix S sampleExp M)) ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
  simp only [hybridPrefix, uniformUnitVal, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform]
  peel_binds _ _
  exact closeTo_two_exp sampleExp hExp _

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype PQSS] [Nonempty PQSS]
  [DecidableEq PQSS] [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem eval_hybridRunMatchedStage_congr
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont₁ cont₂ : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (pk : PK) (sk : SK) (rC rS : R) (pqPK : PQPK) (pqCT : PQCT) (X Y : G) (fk d₁ d₂ : K)
    (hcont : ∀ st₂ sk tS tC sigOk fk,
      ProbComp.eval (cont₁ ⟨st₂, sk, tS, tC, sigOk, fk, d₁⟩) =
      ProbComp.eval (cont₂ ⟨st₂, sk, tS, tC, sigOk, fk, d₂⟩)) :
    ProbComp.eval (hybridRunMatchedStage S M cont₁ pk sk rC rS pqPK pqCT X Y fk d₁) =
      ProbComp.eval (hybridRunMatchedStage S M cont₂ pk sk rC rS pqPK pqCT X Y fk d₂) := by
  simp only [hybridRunMatchedStage, hybridRunMatchedInput, pmf_norm]
  peel_binds p₁
  split_ifs
  · simp only [pmf_norm]
  · simp only [pmf_norm]
    peel_binds sig p₂
    split_ifs
    · simp only [pmf_norm]
    · simpa only [pmf_norm] using hcont _ _ _ _ _ _

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [DecidableEq K]
  [Fintype D] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem eval_hybridUniformHsStage_drop_dHS (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hign : ∀ st₂ sk tS tC sigOk fk d,
      ProbComp.eval (cont ⟨st₂, sk, tS, tC, sigOk, fk, d⟩) =
      ProbComp.eval (cont ⟨st₂, sk, tS, tC, sigOk, fk, S.earlySecret⟩)) :
    ProbComp.eval (hybridUniformHsStage S sampleExp M cont) =
      ProbComp.eval (do
        let (pk, sk) ← S.sigKeyGen
        let pqKeys ← S.pqKEM.keyGen
        let enc ← S.pqKEM.encaps pqKeys.1
        let x ← sampleExp
        let y ← sampleExp
        let rC ← $ᵗ R
        let rS ← $ᵗ R
        let sHTS ← $ᵗ K
        hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
          (S.deriveFinishedKey sHTS) S.earlySecret) := by
  simp only [hybridUniformHsStage, ProbComp.eval_uniform, pmf_norm]
  peel_binds keys pqKeys enc x y rC rS sHTS
  exact (congrArg (PMF.bind (PMF.uniformOfFintype K)) (funext fun dHS =>
    eval_hybridRunMatchedStage_congr S M cont cont _ _ _ _ _ _ _ _ _ dHS S.earlySecret
      fun _ _ _ _ _ _ => hign _ _ _ _ _ _ dHS)).trans (PMF.bind_const _ _)

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K]
  [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] in
private theorem eval_forgeExperiment_hybridToSigForger (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp.eval (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
      (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) =
    (ProbComp.eval (hybridPrefix S sampleExp M)).bind fun o => PMF.pure (o.sigForged S) := by
  simp only [forgeExperiment, hybridToSigForger, hybridPrefix, serverRespond,
    HybridPrefixOut.sigForged, HybridPrefixOut.tCV_C, ProbOracleComp.runLogWith,
    ProbOracleComp.eval_runState, ProbOracleComp.logOracle, runWith_norm, pmf_norm]
  peel_binds keys pqKeys x y rC rS p₁
  rcases p₁ with ⟨ch', st₁⟩
  split_ifs
  · simp only [freshMessage, List.map_nil, List.not_mem_nil, not_false_eq_true, decide_true,
      Option.map_none, runWith_norm, pmf_norm]
  · simp only [Signer.oneTime_nil, Signer.ofSign_apply, freshMessage, List.nil_append,
      List.map_cons, List.map_nil, List.mem_singleton, ne_eq, Option.map_some, runWith_norm,
      pmf_norm]
    peel_binds enc sig p₂
    exact congrArg PMF.pure (congrArg _ (decide_eq_decide.mpr Iff.rfl))

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype PQSS] [Nonempty PQSS]
  [DecidableEq PQSS] [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem badCV_dichotomy {tCV_C tCV_S : HybridCVTranscript PQPK PQCT G R Aux}
    (hne : tCV_C ≠ tCV_S) :
    (S.wire.encodeCVTranscript tCV_C ≠ S.wire.encodeCVTranscript tCV_S ∧
      S.cvHash tCV_C = S.cvHash tCV_S) ∨
    S.cvSignMsg tCV_C ≠ S.cvSignMsg tCV_S := by
  by_cases hh : S.cvHash tCV_C = S.cvHash tCV_S
  · exact Or.inl ⟨fun he => hne (S.wire.encodeCVTranscript_injective he), hh⟩
  · exact Or.inr fun hm =>
      hh (S.digestBytes_injective (certVerifyInput_injective (by simpa [cvSignMsg] using hm)))

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype PQSS] [Nonempty PQSS]
  [DecidableEq PQSS] [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq Sig] [Inhabited Sig] in
private theorem badCV_imp_sigForged_or_cvCollision
    {o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂} (h : o.badCV S = true) :
    o.sigForged S = true ∨ o.cvCollision S = true := by
  obtain ⟨hs, hne⟩ := (Bool.and_eq_true _ _).mp h
  cases htS : o.tS with
  | none =>
    exact Or.inl (by simp only [HybridPrefixOut.sigForged, htS, hs, Bool.and_self])
  | some tS =>
    simp only [htS] at hne
    exact (S.badCV_dichotomy (of_decide_eq_true hne)).symm.imp
      (fun hm => by simp only [HybridPrefixOut.sigForged, htS, hs, hm, ne_eq, not_false_eq_true,
        decide_true, Bool.and_self])
      (fun hc => by
        simp only [HybridPrefixOut.cvCollision, htS, decide_eq_true_eq]
        exact hc)

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [DecidableEq K]
  [DecidableEq Sig] [Inhabited Sig] in
/-- Shared Expand-PRF hop: from a uniform `handshakeSecret` (expressed via `PRF.realExperiment`
on `hybridToHsExpandPRF`) to independent uniform `(sHTS, dHS)` in `hybridUniformHsStage`. -/
private theorem eval_hsExpandIdeal_eq_uniformHs (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    ProbComp.eval (PRF.idealExperiment (hybridToHsExpandPRF S sampleExp M cont)) =
      ProbComp.eval (hybridUniformHsStage S sampleExp M cont) := by
  simp only [PRF.idealExperiment, hybridToHsExpandPRF, hybridUniformHsStage,
    ProbComp.eval_uniform, runWith_norm, pmf_norm]
  peel_binds pk pqKeys enc x y rC rS
  exact PRF.eval_ideal_two _ _ (by rintro ⟨⟩) fun sHTS dHS =>
    hybridRunMatchedStage S M cont pk.1 pk.2 rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
      (S.deriveFinishedKey sHTS) dHS

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [DecidableEq K]
  [Fintype D] [DecidableEq D] [DecidableEq Sig] [Inhabited Sig] in
private theorem eval_dualPRFIdeal_eq_hsExpandReal {Dom : Type} [Fintype Dom] [DecidableEq Dom]
    (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (qFn : PQCT × PQSS → ZMod q → ZMod q → Dom) :
    ProbComp.eval (PRF.idealExperiment ((do
      let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
      let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
      let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
      let x ← ProbOracleComp.sample sampleExp
      let y ← ProbOracleComp.sample sampleExp
      let rC ← ProbOracleComp.sample ($ᵗ R)
      let rS ← ProbOracleComp.sample ($ᵗ R)
      let hs ← ProbOracleComp.query (qFn enc x y)
      let thHs := S.hsHash ⟨rC, pqKeys.1, x • S.g⟩ ⟨rS, enc.1, y • S.g⟩
      let sHTS := S.expand hs .sHsTraffic thHs
      ProbOracleComp.sample (hybridRunMatchedStage S M cont pk sk rC rS pqKeys.1 enc.1
        (x • S.g) (y • S.g) (S.deriveFinishedKey sHTS)
        (S.expand hs .derived S.emptyHash))) : ProbOracleComp (fun _ : Dom => K) Bool)) =
      ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
        (hybridToHsExpandPRF S sampleExp M cont)) := by
  simp only [PRF.idealExperiment, PRF.realExperiment, hybridToHsExpandPRF,
    ProbComp.eval_uniform, runWith_norm, pmf_norm]
  pmf_swap with keys pqKeys enc
  pmf_hoist (PMF.uniformOfFintype R)
  pmf_hoist (ProbComp.eval sampleExp)
  peel_binds x y rC rS
  exact PRF.eval_ideal_one (qFn enc x y) fun hs =>
    S.hybridRunMatchedStage M cont keys.1 keys.2 rC rS pqKeys.1 enc.1 (x • S.g) (y • S.g)
      (S.deriveFinishedKey (S.expand hs .sHsTraffic
        (S.hsHash ⟨rC, pqKeys.1, x • S.g⟩ ⟨rS, enc.1, y • S.g⟩)))
      (S.expand hs .derived S.emptyHash)

omit [DecidableEq PQSS] [DecidableEq K] [DecidableEq Sig] [Inhabited Sig] in
/-- **PQ-leg matched-stage transition**: moves `matchedUnitsGame S M cont` to
`hybridUniformHsStage` via `2 * δ` exponent transfer + PQ KEM IND-CPA + Left-Slot Dual-PRF +
`expand` PRF, with **no DDH or group bijectivity hypothesis**. -/
private theorem matchedUnits_to_uniformHs_pq_adv_le
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    Game.advantage
      (ProbComp.eval (matchedUnitsGame S M cont))
      (ProbComp.eval (hybridUniformHsStage S sampleExp M cont)) ≤
    Experiment.advantage
      (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) false)
      (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) true) +
    PRF.advantage (S.extractHybrid S.derivedEarly) (hybridToDualPRFLeft S sampleExp M cont) +
    PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridToHsExpandPRF S sampleExp M cont) +
    2 * δ := by
  have hHop0 : Game.advantage
      (ProbComp.eval (matchedUnitsGame S M cont))
      (ProbComp.eval (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) false)) ≤
      2 * δ := Game.closeTo_iff_advantage_le.mp <| by
    rw [show ProbComp.eval
          (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) false) =
        (ProbComp.eval sampleExp).bind fun x => (ProbComp.eval sampleExp).bind fun y =>
          ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) ((x * y) • S.g)) by
      simp only [KEM.cpaExperiment, hybridToPQKEM, hybridToDDH, Bool.false_eq_true, ↓reduceIte,
        pmf_norm]
      pmf_swap]
    simpa only [matchedUnitsGame, uniformUnitVal, ProbComp.eval_uniform, pmf_norm] using
      closeTo_two_exp sampleExp hExp fun x y =>
        ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) ((x * y) • S.g))
  have hHop1 : ProbComp.eval (S.pqKEM.cpaExperiment ($ᵗ PQSS)
        (hybridToPQKEM S sampleExp M cont) true) =
      ProbComp.eval (PRF.realExperiment (S.extractHybrid S.derivedEarly)
        (hybridToDualPRFLeft S sampleExp M cont)) := by
    simp only [KEM.cpaExperiment, hybridToPQKEM, PRF.realExperiment, hybridToDualPRFLeft,
      ↓reduceIte, ProbComp.eval_uniform, runWith_norm, pmf_norm]
    pmf_swap
  rw [← eval_hsExpandIdeal_eq_uniformHs]
  game_trans [
    ProbComp.eval (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) false),
    ProbComp.eval (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M cont) true),
    ProbComp.eval (PRF.idealExperiment (hybridToDualPRFLeft S sampleExp M cont))]
    using [hHop0, le_rfl, (by rw [hHop1]),
      (by rw [hybridToDualPRFLeft,
        eval_dualPRFIdeal_eq_hsExpandReal S sampleExp M cont (fun _ x y => (x * y) • S.g)])]

omit [Nonempty PQSS] [DecidableEq K] [DecidableEq Sig] [Inhabited Sig] in
/-- **Classical-leg matched-stage transition**: moves `matchedUnitsGame S M cont` to
`hybridUniformHsStage` via `2 / q` unit-to-uniform transfer + DDH + `2 * δ + 2 / q` transfer +
Right-Slot Dual-PRF (`KDF.dualPRFSecondAdv`) + `expand` PRF, with **no PQ KEM security assumption**.
-/
private theorem matchedUnits_to_uniformHs_trad_adv_le [Fact q.Prime]
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    Game.advantage
      (ProbComp.eval (matchedUnitsGame S M cont))
      (ProbComp.eval (hybridUniformHsStage S sampleExp M cont)) ≤
    ddhAdvantage q S.g (hybridToDDH S M cont) +
    KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
      (hybridToDualPRFRight S sampleExp M cont) +
    PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridToHsExpandPRF S sampleExp M cont) +
    2 * δ + 4 / (q : ℝ≥0) := by
  have hUnit : CloseTo (PMF.uniformOfFintype (ZMod q))
      ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (((1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
    simpa only [one_div, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne q)),
      ENNReal.coe_natCast] using closeTo_uniformOfFintype_zmod_units q
  have hHop0 : Game.advantage
      (ProbComp.eval (matchedUnitsGame S M cont))
      (ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S M cont))) ≤ 2 / (q : ℝ≥0) := by
    rw [Game.advantage_comm]
    refine Game.closeTo_iff_advantage_le.mp ?_
    simpa only [ddhRealExperiment, matchedUnitsGame, uniformUnitVal, ProbComp.eval_uniform,
      pmf_norm, div_eq_mul_inv, one_mul, two_mul, ENNReal.coe_add] using
      hUnit.bind (f := fun x => (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) ((x * y) • S.g)))
        (g := fun x => ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val).bind fun y =>
          ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) ((x * y) • S.g)))
        fun _ _ => hUnit.bind_left _
  have hHop1 :
      Game.advantage (ProbComp.eval (ddhRandomExperiment q S.g (hybridToDDH S M cont)))
      (ProbComp.eval (PRF.realExperiment (Function.swap (S.extractHybrid S.derivedEarly))
        (hybridToDualPRFRight S sampleExp M cont))) ≤ 2 * δ + 2 / (q : ℝ≥0) :=
      Game.closeTo_iff_advantage_le.mp <| by
    rw [show ProbComp.eval (ddhRandomExperiment q S.g (hybridToDDH S M cont)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun x => (PMF.uniformOfFintype (ZMod q)).bind fun y =>
          (PMF.uniformOfFintype G).bind fun z =>
            ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) z) by
      simp only [ddhRandomExperiment, ProbComp.eval_uniform, pmf_norm]
      peel_binds x y
      exact uniformOfFintype_bind_smul hg fun z =>
        ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) z),
      show ProbComp.eval (PRF.realExperiment (Function.swap (S.extractHybrid S.derivedEarly))
          (hybridToDualPRFRight S sampleExp M cont)) =
        (ProbComp.eval sampleExp).bind fun x => (ProbComp.eval sampleExp).bind fun y =>
          (PMF.uniformOfFintype G).bind fun z =>
            ProbComp.eval (hybridToDDH S M cont (x • S.g) (y • S.g) z) by
      simp only [PRF.realExperiment, hybridToDualPRFRight, hybridToDDH, Function.swap,
        ProbComp.eval_uniform, runWith_norm, pmf_norm]; pmf_swap]
    have hComb : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp)
        (((δ + 1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
      simpa only [add_comm, ENNReal.coe_add] using hUnit.trans hExp
    have hEq : (((δ + 1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) + (((δ + 1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) =
        ((2 * δ + 2 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add]; exact congrArg ENNReal.ofNNReal (by ring)
    exact hEq ▸ hComb.bind fun _ _ => hComb.bind_left _
  rw [← eval_hsExpandIdeal_eq_uniformHs]
  game_trans [
    ProbComp.eval (ddhRealExperiment q S.g (hybridToDDH S M cont)),
    ProbComp.eval (ddhRandomExperiment q S.g (hybridToDDH S M cont)),
    ProbComp.eval (PRF.realExperiment (Function.swap (S.extractHybrid S.derivedEarly))
      (hybridToDualPRFRight S sampleExp M cont)),
    ProbComp.eval (PRF.idealExperiment (hybridToDualPRFRight S sampleExp M cont))]
    using [hHop0, le_rfl, hHop1, le_rfl,
      (by rw [hybridToDualPRFRight,
        eval_dualPRFIdeal_eq_hsExpandReal S sampleExp M cont (fun enc _ _ => enc.2)])]
  exact le_of_eq (by
    simp only [ddhAdvantage, Experiment.advantage, KDF.dualPRFSecondAdv, PRF.advantage]; ring)

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq PQCT] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
private noncomputable def hybridPrefixPreEnc (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp (HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂ × (PQCT × PQSS)) := do
  let (pk, sk) ← S.sigKeyGen
  let (pqPK, pqSK) ← S.pqKEM.keyGen
  let enc0 ← S.pqKEM.encaps pqPK
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC pqPK x
  let (ch', st₁) ← M.phase1 pk ch
  let shTrad := y • S.g
  let dh := y • ch'.tradShare
  let srvComp : ProbComp (Option (HybridServerFlight PQCT G R Aux Sig K ×
      HybridFullTranscript PQPK PQCT G R Aux Sig K)) :=
    if ch'.tradShare = 0 ∨ shTrad = 0 ∨ dh = 0 then
      pure none
    else do
      let encComp : ProbComp (PQCT × PQSS) :=
        if ch' = ch then pure enc0 else S.pqKEM.encaps ch'.pqPK
      let enc ← encComp
      let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, shTrad⟩
      let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
      let sig ← S.sigSign sk (S.cvSignMsg tCV)
      let tFin : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, sig⟩
      let hs := S.extractHybrid S.derivedEarly enc.2 dh
      let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
      let fin := S.mac (S.deriveFinishedKey sHTS) (S.finHash tFin)
      pure (some (⟨sh, S.serverEE, S.serverCert, sig, fin⟩, ⟨tFin, fin⟩))
  let srv ← srvComp
  let (flightC, st₂) ← M.phase2 st₁ (srv.map Prod.fst)
  return (⟨pk, sk, pqPK, pqSK, x, y, rC, rS, ch, srv.map Prod.snd, flightC, st₂⟩, enc0)

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K]
  [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq PQCT] [DecidableEq Aux] [DecidableEq Sig]
  [DecidableEq D] [Inhabited Sig] in
private theorem map_fst_hybridPrefixPreEnc (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    (ProbComp.eval (hybridPrefixPreEnc S sampleExp M)).map Prod.fst =
      ProbComp.eval (hybridPrefix S sampleExp M) := by
  simp only [hybridPrefixPreEnc, hybridPrefix, serverRespond, pmf_norm]
  peel_binds keys pqKeys
  pmf_swap with x y rC rS p₁
  rcases p₁ with ⟨ch', st₁⟩
  split_ifs with h0 hch
  · simp only [PMF.bind_const, Option.map_none, pmf_norm]
  · subst hch
    simp only [clientInit, Option.map_some, pmf_norm]
  · simp only [PMF.bind_const, Option.map_some, pmf_norm]

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq PQCT] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
private theorem eval_badPQ_hybridPrefixPreEnc (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    (ProbComp.eval (hybridPrefixPreEnc S sampleExp M)).bind
      (fun p => PMF.pure (decide (S.pqKEM.decaps p.1.pqSK p.2.1 ≠ some p.2.2))) =
    ProbComp.eval S.pqKEM.decapsFailExperiment := by
  simp only [hybridPrefixPreEnc, KEM.decapsFailExperiment, pmf_norm]
  refine Cslib.Tactic.UniformRelabel.bind_const_of_eq _ _ _ fun _ => ?_
  peel_binds pqKeys enc0
  repeat refine Cslib.Tactic.UniformRelabel.bind_const_of_eq _ _ _ fun _ => ?_
  rfl

omit [Fintype PQSS] [Nonempty PQSS] [Fintype G] [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [DecidableEq PQCT] [DecidableEq Aux] [DecidableEq Sig] in
private theorem badPrefix_sig_or_pq_le {δ_pq : ℝ≥0} (hPQ : S.pqKEM.DeltaCorrect δ_pq)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (finder : ProbComp (List Byte × List Byte))
    (bad col : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂ → Bool)
    (hfinder : ProbComp.eval (hybridCollisionExperiment S finder) =
      (ProbComp.eval (hybridPrefix S sampleExp M)).bind fun o => PMF.pure (col o))
    (hpt : ∀ o, bad o = true → o.sigForged S = true ∨ col o = true) :
    Game.succProbability ((ProbComp.eval (hybridPrefixPreEnc S (uniformUnitVal q) M)).bind fun p =>
        PMF.pure (bad p.1 || decide (S.pqKEM.decaps p.1.pqSK p.2.1 ≠ some p.2.2))) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
      Experiment.succProbability (hybridCollisionExperiment S finder) +
      2 * δ + δ_pq := by
  have hfst : ((ProbComp.eval (hybridPrefixPreEnc S (uniformUnitVal q) M)).bind fun p =>
      PMF.pure (bad p.1)) =
    (ProbComp.eval (hybridPrefix S (uniformUnitVal q) M)).bind fun o => PMF.pure (bad o) := by
    rw [← map_fst_hybridPrefixPreEnc S (uniformUnitVal q) M, PMF.bind_map]
    rfl
  refine (Game.succProbability_bind_pure_le_add _
    fun _ _ h => (Bool.or_eq_true _ _).mp h).trans (add_le_add ?_ ?_)
  · rw [hfst, Experiment.succProbability, Experiment.succProbability,
      eval_forgeExperiment_hybridToSigForger, hfinder]
    exact (Game.succProbability_le_add_of_advantage_le
      (Game.advantage_bind_le_of_closeTo (closeTo_hybridPrefix S sampleExp hExp M) _)).trans
      (add_le_add (Game.succProbability_bind_pure_le_add _ fun o _ => hpt o) le_rfl)
  · rw [eval_badPQ_hybridPrefixPreEnc]
    exact hPQ

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private noncomputable def hybridMatchedGame
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (p : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂ × (PQCT × PQSS)) : Game :=
  match p.1.tS with
  | none => PMF.pure false
  | some tS =>
    if decide (p.1.tCV_C = tS.fin.cv) then
      let o := p.1
      let hs := S.extractHybrid S.derivedEarly p.2.2 ((o.x * o.y) • S.g)
      let sHTS := S.expand hs .sHsTraffic (S.hsHash o.ch o.flightC.sh)
      let fk := S.deriveFinishedKey sHTS
      let dHS := S.expand hs .derived S.emptyHash
      let sigOk := S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify
      let tC : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨o.tFin_C, o.flightC.finished⟩
      ProbComp.eval (cont ⟨o.st₂, o.sk, tS, tC, sigOk, fk, dHS⟩)
    else
      PMF.pure false

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem matchedPrefixPreEnc_eq_unitsReal (hg : S.g ≠ 0)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    (ProbComp.eval (hybridPrefixPreEnc S (uniformUnitVal q) M)).bind (hybridMatchedGame S cont) =
      ProbComp.eval (matchedUnitsGame S M cont) := by
  simp only [hybridPrefixPreEnc, hybridMatchedGame, matchedUnitsGame, uniformUnitVal, hybridToDDH,
    hybridRunMatchedStage, hybridRunMatchedInput, HybridPrefixOut.tCV_C, HybridPrefixOut.tFin_C,
    clientInit, ProbComp.eval_uniform, pmf_norm]
  pmf_swap with x y keys pqKeys rC rS enc0
  peel_binds p₁
  rcases p₁ with ⟨ch', st₁⟩
  by_cases hch : ch' = ⟨rC, pqKeys.1, (x : ZMod q) • S.g⟩
  · subst hch
    have hdh : (y : ZMod q) • ((x : ZMod q) • S.g) = ((x : ZMod q) * (y : ZMod q)) • S.g := by
      rw [smul_smul, mul_comm]
    have hX : (x : ZMod q) • S.g ≠ 0 := x.isUnit.smul_eq_zero.not.mpr hg
    have hY : (y : ZMod q) • S.g ≠ 0 := y.isUnit.smul_eq_zero.not.mpr hg
    have hXY : ((x : ZMod q) * (y : ZMod q)) • S.g ≠ 0 :=
      (x.isUnit.mul y.isUnit).smul_eq_zero.not.mpr hg
    simp only [hdh, hX, hY, hXY, or_self, ↓reduceIte, ne_eq, not_true_eq_false, Option.map_some,
      pmf_norm]
    peel_binds sig p₂
    rcases p₂ with ⟨⟨shC, eeC, certC, cvC, finC⟩, st₂⟩
    by_cases hcv : (⟨⟨rC, pqKeys.1, (x : ZMod q) • S.g⟩, shC, eeC, certC⟩ :
        HybridCVTranscript PQPK PQCT G R Aux) =
        ⟨⟨rC, pqKeys.1, (x : ZMod q) • S.g⟩, ⟨rS, enc0.1, (y : ZMod q) • S.g⟩,
          S.serverEE, S.serverCert⟩
    · obtain ⟨_, rfl, rfl, rfl⟩ := HybridCVTranscript.mk.inj hcv
      simp only [decide_true, ↓reduceIte, not_true_eq_false, pmf_norm]
    · simp only [hcv, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, pmf_norm]
  · dsimp only
    simp only [hch, ↓reduceIte, ne_eq, not_false_eq_true, pmf_norm]
    split_ifs with h0
    · simp only [Option.map_none, PMF.bind_const, pmf_norm]
    · simp only [Option.map_some, pmf_norm]
      repeat refine Cslib.Tactic.UniformRelabel.bind_const_of_eq _ _ _ fun _ => ?_
      split_ifs with hcv
      · exact absurd (HybridCVTranscript.mk.inj (of_decide_eq_true hcv)).1.symm hch
      · rfl

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem bind_hybridMatchedGame_of_g_zero (hg : S.g = 0)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment) :
    (ProbComp.eval (hybridPrefixPreEnc S (uniformUnitVal q) M)).bind (hybridMatchedGame S cont) =
      PMF.pure false := by
  simp only [hybridPrefixPreEnc, hybridMatchedGame, hg, smul_zero, true_or, or_true, ↓reduceIte,
    Option.map_none, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_const]

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype R]
  [Nonempty R] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
private theorem clientFinish_on_matched
    {pqPK : PQPK} {pqSK : PQSK} {pqCT : PQCT} {ssPQ : PQSS}
    (hdec : S.pqKEM.decaps pqSK pqCT = some ssPQ)
    (pk : PK) {x y : ZMod q} (hsh : y • S.g ≠ 0) (hdh : (x * y) • S.g ≠ 0)
    (rC rS : R) (cvC : Sig) (finC : K) :
    let ch : HybridClientHello PQPK G R := ⟨rC, pqPK, x • S.g⟩
    let sh : HybridServerHello PQCT G R := ⟨rS, pqCT, y • S.g⟩
    let hs := S.extractHybrid S.derivedEarly ssPQ ((x * y) • S.g)
    let sHTS := S.expand hs .sHsTraffic (S.hsHash ch sh)
    let fk := S.deriveFinishedKey sHTS
    let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let tFin : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, cvC⟩
    let tFull : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin, finC⟩
    S.clientFinish pk pqSK x ch ⟨sh, S.serverEE, S.serverCert, cvC, finC⟩ =
      if S.sigVerify pk (S.cvSignMsg tCV) cvC && decide (finC = S.mac fk (S.finHash tFin)) then
        some (tFull, S.deriveKeySchedule ssPQ ((x * y) • S.g) (S.hsHash ch sh) (S.apHash tFull))
      else none := by
  simp only [clientFinish, deriveKeySchedule, smul_smul, hsh, hdh, or_self, ↓reduceIte, hdec]

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype R]
  [Nonempty R] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem clientFinish_eq_none_of_sigVerify_false
    {o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂}
    (hb : S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify = false) :
    S.clientFinish o.pk o.pqSK o.x o.ch o.flightC = none := by
  dsimp only [clientFinish]
  split_ifs with h0
  · rfl
  · cases S.pqKEM.decaps o.pqSK o.flightC.sh.pqCT with
    | none => rfl
    | some ssPQ =>
      simp only [HybridPrefixOut.tCV_C] at hb
      simp only [hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [DecidableEq K] [Fintype D] [DecidableEq PQCT] [DecidableEq Aux] [DecidableEq Sig]
  [DecidableEq D] [Inhabited Sig] in
private theorem matched_of_mem_support_hybridPrefixPreEnc
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    {p : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂ × (PQCT × PQSS)}
    {tS : HybridFullTranscript PQPK PQCT G R Aux Sig K}
    (hp : p ∈ (ProbComp.eval (hybridPrefixPreEnc S (uniformUnitVal q) M)).support)
    (htS : p.1.tS = some tS) (hcv : p.1.tCV_C = tS.fin.cv) :
    p.1.ch = S.clientInit p.1.rC p.1.pqPK p.1.x ∧
      p.1.flightC.sh = ⟨p.1.rS, p.2.1, p.1.y • S.g⟩ ∧
      p.1.flightC.ee = S.serverEE ∧
      p.1.flightC.cert = S.serverCert ∧
      p.1.y • S.g ≠ 0 ∧
      (p.1.x * p.1.y) • S.g ≠ 0 ∧
      tS.finished = S.mac (S.deriveFinishedKey (S.expand
        (S.extractHybrid S.derivedEarly p.2.2 ((p.1.x * p.1.y) • S.g))
        .sHsTraffic (S.hsHash p.1.ch p.1.flightC.sh))) (S.finHash tS.fin) := by
  simp only [hybridPrefixPreEnc, uniformUnitVal, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_uniformOfFintype, PMF.mem_support_pure_iff, true_and] at hp
  rcases hp with ⟨keys, _, pqKeys, _, enc0, _, x, ⟨u, rfl⟩, y, ⟨v, rfl⟩, rC, rS,
    ⟨ch', st₁⟩, _, srv, hsrv, ⟨⟨shC, eeC, certC, cvC, finC⟩, st₂⟩, _, rfl⟩
  dsimp only at htS hcv
  split_ifs at hsrv with h0 hch
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsrv
    subst hsrv
    simp only [Option.map_none, reduceCtorEq] at htS
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hsrv
    rcases hsrv with ⟨enc, rfl, sig, _, rfl⟩
    simp only [Option.map_some, Option.some.injEq] at htS
    subst htS
    simp only [HybridPrefixOut.tCV_C] at hcv
    obtain ⟨_, rfl, rfl, rfl⟩ := HybridCVTranscript.mk.inj hcv
    obtain ⟨_, h0'⟩ := not_or.mp h0
    obtain ⟨hY, hYX⟩ := not_or.mp h0'
    dsimp only at hch
    rw [hch, clientInit, smul_smul, mul_comm (v : ZMod q) (u : ZMod q)] at hYX
    refine ⟨rfl, rfl, rfl, rfl, hY, hYX, ?_⟩
    simp only [hch, clientInit, smul_smul, mul_comm (u : ZMod q) (v : ZMod q)]
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hsrv
    rcases hsrv with ⟨enc, _, sig, _, rfl⟩
    simp only [Option.map_some, Option.some.injEq] at htS
    subst htS
    simp only [HybridPrefixOut.tCV_C] at hcv
    exact absurd (HybridCVTranscript.mk.inj hcv).1.symm hch

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K]
  [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq PQCT] [DecidableEq Aux] [DecidableEq Sig]
  [DecidableEq D] [Inhabited Sig] in
private theorem bind_hybridPrefix_eq_bind_hybridPrefixPreEnc {α : Type}
    (sampleExp : ProbComp (ZMod q)) (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (f : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂ → PMF α) :
    (ProbComp.eval (hybridPrefix S sampleExp M)).bind f =
      (ProbComp.eval (hybridPrefixPreEnc S sampleExp M)).bind fun p => f p.1 := by
  rw [← map_fst_hybridPrefixPreEnc S sampleExp M, PMF.bind_map]
  rfl

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype R]
  [Nonempty R] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq R]
  [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private noncomputable def hybridFSFinish
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) (ideal : Bool)
    (o : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂) : Game :=
  ProbComp.eval <| match S.clientFinish o.pk o.pqSK o.x o.ch o.flightC with
    | none => A.phase3 o.st₂ o.sk none
    | some (_, ksC) => if ideal then $ᵗ K >>= fun kc => $ᵗ K >>= fun ks =>
        A.phase3 o.st₂ o.sk (some (kc, ks))
      else A.phase3 o.st₂ o.sk (some (ksC.clientAppTrafficSecret, ksC.serverAppTrafficSecret))

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [DecidableEq Sig]
  [Inhabited Sig] in
private theorem hybridFS_masterStage_adv_le (sampleExp : ProbComp (ZMod q))
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    Game.advantage
      (ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSCont S A)))
      (ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) ≤
    KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
      (PMF.uniformOfFintype K) (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
    PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A) := by
  refine (Game.advantage_triangle _ _ _).trans
    (add_le_add (le_of_eq (congrArg (Game.advantage · _) ?_))
      (le_of_eq (congrArg₂ Game.advantage ?_ ?_)))
  · simp only [hybridUniformHsStage, KeyDerivation.realOutput, hybridFSToMsExtractKDF,
      ProbComp.eval_uniform, pmf_norm]
    pmf_hoist (occ := 2) (PMF.uniformOfFintype K)
    peel_binds dHS _ _ _ _ _ _ _ _
    exact eval_hybridRunMatchedStage_congr S _ _ _ _ _ _ _ _ _ _ _ _ dHS _ fun _ _ _ _ _ _ => rfl
  · simp only [KeyDerivation.idealOutput, PMF.bind_const, hybridFSToMsExtractKDF,
      hybridRunMatchedStage, PRF.realExperiment, hybridFSToApExpandPRF, ProbComp.eval_uniform,
      runWith_norm, pmf_norm]
    peel_binds ms keys pqKeys enc x y rC rS sHTS mOpt
    cases mOpt <;> simp only [runWith_norm, pmf_norm]
    split_ifs <;> simp [runWith_norm, pmf_norm]
  · rw [eval_hybridUniformHsStage_drop_dHS S sampleExp _ _ fun _ _ _ _ _ _ _ => rfl]
    simp only [PRF.idealExperiment, hybridFSToApExpandPRF, hybridRunMatchedStage,
      hybridFSIdealCont, ProbComp.eval_uniform, runWith_norm, pmf_norm]
    peel_binds keys pqKeys enc x y rC rS sHTS mOpt
    cases mOpt with
    | none => simp [runWith_norm, pmf_norm]
    | some _ =>
      dsimp only
      split_ifs <;> simp only [ProbComp.eval_uniform, runWith_norm, pmf_norm]
      · exact (PRF.eval_ideal_two _ _ (by rintro ⟨⟩) fun c s => A.phase3 _ _ (some (c, s))).symm
      · exact (PMF.bind_const _ _).symm

open Game in
omit [Fintype PQSS] [Nonempty PQSS] [Fintype G] [Fintype D] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
private theorem hybridFS_pointwise_le
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    {p : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂ × (PQCT × PQSS)}
    (hp : p ∈ (ProbComp.eval (hybridPrefixPreEnc S (uniformUnitVal q) A.toHybridMitm)).support) :
    |(succProbability (hybridFSFinish S A false p.1) : ℝ) -
        succProbability (hybridFSFinish S A true p.1) -
      ((succProbability (hybridMatchedGame S (hybridFSCont S A) p) : ℝ) -
        succProbability (hybridMatchedGame S (hybridFSIdealCont S A) p))| ≤
    succProbability (PMF.pure (p.1.badCV S ||
      decide (S.pqKEM.decaps p.1.pqSK p.2.1 ≠ some p.2.2))) := by
  have hsub (g₁ g₂ : Game) : |(succProbability g₁ : ℝ) - succProbability g₂| ≤ 1 :=
    coe_advantage g₁ g₂ ▸ by exact_mod_cast advantage_le_one g₁ g₂
  by_cases hmatch : ∃ tS, p.1.tS = some tS ∧ p.1.tCV_C = tS.fin.cv
  · rcases hmatch with ⟨tS, htS, hcv⟩
    by_cases hdec : S.pqKEM.decaps p.1.pqSK p.2.1 = some p.2.2
    · have hm := matched_of_mem_support_hybridPrefixPreEnc S A.toHybridMitm hp htS hcv
      rcases p with ⟨⟨pk, sk, pqPK, pqSK, x, y, rC, rS, ch, _,
        ⟨shC, eeC, certC, cvC, finC⟩, st₂⟩, enc0⟩
      dsimp only at hm htS hcv hdec
      obtain ⟨rfl, rfl, rfl, rfl, hsh, hdh, _⟩ := hm
      simp only [HybridPrefixOut.tCV_C, clientInit] at hcv
      simp only [hybridFSFinish, hybridMatchedGame, hybridFSCont, hybridFSIdealCont,
        HybridPrefixOut.tCV_C, HybridPrefixOut.tFin_C, htS, hcv, decide_true, ↓reduceIte,
        clientInit, clientFinish_on_matched S hdec _ hsh hdh, deriveKeySchedule]
      split_ifs <;> simp_all [succProbability]
    · rw [show (succProbability (PMF.pure _) : ℝ) = 1 by simp [hdec, succProbability]]
      simp only [hybridMatchedGame, htS, hcv, decide_true, ↓reduceIte, hybridFSCont,
        hybridFSIdealCont]
      cases hcf : S.clientFinish p.1.pk p.1.pqSK p.1.x p.1.ch p.1.flightC <;>
        (split_ifs <;> simp only [hybridFSFinish, hcf, ↓reduceIte, sub_self, sub_zero, zero_sub,
          abs_neg, sub_sub_sub_cancel_right] <;> first | exact hsub _ _ | norm_num)
  · push Not at hmatch
    have hM (cont) : hybridMatchedGame S cont p = PMF.pure false := by
      cases htS : p.1.tS <;> simp [hybridMatchedGame, htS, hmatch]
    simp only [hM, sub_self, sub_zero]
    cases hb : S.sigVerify p.1.pk (S.cvSignMsg p.1.tCV_C) p.1.flightC.certVerify
    · simp [hybridFSFinish, S.clientFinish_eq_none_of_sigVerify_false hb]
    · have hB : p.1.badCV S = true := by
        cases htS : p.1.tS <;> simp [HybridPrefixOut.badCV, htS, hb, hmatch]
      simpa [hB, succProbability] using hsub _ _

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K]
  [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [Inhabited Sig] in
private theorem eval_hybridCollisionExperiment_hybridToCVCRHF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp.eval (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp M)) =
      (ProbComp.eval (hybridPrefix S sampleExp M)).bind fun o => PMF.pure (o.cvCollision S) := by
  simp only [hybridCollisionExperiment, hybridToCVCRHF, hybridPrefix,
    HybridPrefixOut.cvCollision, HybridPrefixOut.tCV_C, TLS13HybridScheme.cvHash, pmf_norm]
  peel_binds keys pqKeys x y rC rS p₁ srv
  cases srv with
  | none =>
    simp only [Option.map_none, ne_eq, not_true_eq_false, false_and, decide_false, pmf_norm]
  | some r =>
    simp only [Option.map_some, pmf_norm]
    peel_binds p₂
    exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype D] [DecidableEq PQCT]
  [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
private theorem eval_tls13HybridFSExperiment_eq_bind
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) (ideal : Bool) :
    ProbComp.eval (tls13HybridFSExperiment S A ideal) =
      (ProbComp.eval (hybridPrefixPreEnc S (uniformUnitVal q) A.toHybridMitm)).bind
        (fun p => hybridFSFinish S A ideal p.1) := by
  rw [← bind_hybridPrefix_eq_bind_hybridPrefixPreEnc]
  simp only [tls13HybridFSExperiment, hybridPrefix, uniformUnitVal, hybridFSFinish,
    ProbComp.eval_uniform, pmf_norm]

omit [Fintype PQSS] [Nonempty PQSS] [Fintype G] [DecidableEq Sig] in
private theorem hybridFS_reduce_to_matched {δ_pq : ℝ≥0} (hPQ : S.pqKEM.DeltaCorrect δ_pq)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    {bReal bIdeal : ℝ≥0}
    (hRealHop : Game.advantage
      (ProbComp.eval (matchedUnitsGame S A.toHybridMitm (hybridFSCont S A)))
      (ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSCont S A))) ≤ bReal)
    (hIdealHop : Game.advantage
      (ProbComp.eval (matchedUnitsGame S A.toHybridMitm (hybridFSIdealCont S A)))
      (ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) ≤
      bIdeal) :
    Experiment.advantage (tls13HybridFSExperiment S A false) (tls13HybridFSExperiment S A true) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
          (hybridToSigForger S sampleExp A.toHybridMitm)) +
      Experiment.succProbability
        (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
      2 * δ + δ_pq + bReal +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
         (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
      bIdeal := by
  rw [Experiment.advantage, eval_tls13HybridFSExperiment_eq_bind S A false,
    eval_tls13HybridFSExperiment_eq_bind S A true]
  refine (Game.advantage_bind_le_bad_add _ _ _ (hybridMatchedGame S (hybridFSCont S A))
    (hybridMatchedGame S (hybridFSIdealCont S A)) _
    (fun _ hp => hybridFS_pointwise_le S A hp)).trans ?_
  rw [add_assoc (_ + _ + 2 * δ + δ_pq), add_assoc (_ + _ + 2 * δ + δ_pq)]
  refine add_le_add (badPrefix_sig_or_pq_le S hPQ sampleExp hExp A.toHybridMitm
    (hybridToCVCRHF S sampleExp A.toHybridMitm) (fun o => o.badCV S) (fun o => o.cvCollision S)
    (eval_hybridCollisionExperiment_hybridToCVCRHF S sampleExp A.toHybridMitm)
    (fun _ => S.badCV_imp_sigForged_or_cvCollision)) ?_
  by_cases hg : S.g = 0
  · rw [bind_hybridMatchedGame_of_g_zero S hg, bind_hybridMatchedGame_of_g_zero S hg,
      Game.advantage_self]
    exact zero_le
  · rw [matchedPrefixPreEnc_eq_unitsReal S hg, matchedPrefixPreEnc_eq_unitsReal S hg]
    game_trans [ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSCont S A)),
      ProbComp.eval (hybridUniformHsStage S sampleExp A.toHybridMitm (hybridFSIdealCont S A))]
      using [hRealHop, hybridFS_masterStage_adv_le S sampleExp A,
        (Game.advantage_comm _ _ ▸ hIdealHop)]

omit [DecidableEq Sig] in
/-- **PQ-Leg Active Forward-Secrecy Bound (`tls13Hybrid_fs_adv_le_pq`)**: active 1-RTT forward
secrecy under **PQ KEM IND-CPA + Left-Slot Dual-PRF** (plus `δ_pq`-correctness of `S.pqKEM`,
1-time Sig, CRHF, Expand PRF, and Master-Secret KDF), with **zero classical DDH assumption** and
no group-bijectivity requirement. Specializes to exact `S.pqKEM.Correct` at `δ_pq = 0`. -/
theorem tls13Hybrid_fs_adv_le_pq {δ_pq : ℝ≥0}
    (hPQ : S.pqKEM.DeltaCorrect δ_pq) (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    Experiment.advantage (tls13HybridFSExperiment S A false) (tls13HybridFSExperiment S A true) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
          (hybridToSigForger S sampleExp A.toHybridMitm)) +
      Experiment.succProbability
        (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
      (Experiment.advantage
         (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
           (hybridFSCont S A)) false)
         (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
           (hybridFSCont S A)) true) +
       PRF.advantage (S.extractHybrid S.derivedEarly)
         (hybridToDualPRFLeft S sampleExp A.toHybridMitm (hybridFSCont S A)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSCont S A))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
         (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
      (Experiment.advantage
         (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
           (hybridFSIdealCont S A)) false)
         (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
           (hybridFSIdealCont S A)) true) +
       PRF.advantage (S.extractHybrid S.derivedEarly)
         (hybridToDualPRFLeft S sampleExp A.toHybridMitm (hybridFSIdealCont S A)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) +
      6 * δ + δ_pq := by
  refine (hybridFS_reduce_to_matched S hPQ sampleExp hExp A
    (matchedUnits_to_uniformHs_pq_adv_le S sampleExp hExp A.toHybridMitm (hybridFSCont S A))
    (matchedUnits_to_uniformHs_pq_adv_le S sampleExp hExp A.toHybridMitm (hybridFSIdealCont S A))
    ).trans_eq ?_
  ring

omit [Nonempty PQSS] [DecidableEq Sig] in
/-- **Classical-Leg Active Forward-Secrecy Bound (`tls13Hybrid_fs_adv_le_trad`)**: active 1-RTT
forward secrecy under **Classical DDH + Right-Slot Dual-PRF (`KDF.dualPRFSecondAdv`)** (plus
`δ_pq`-correctness of `S.pqKEM`, 1-time Sig, CRHF, Expand PRF, and Master-Secret KDF), with
**zero PQ KEM security assumption**. Requires `δ_pq`-correctness (adding `+ δ_pq`) because client
acceptance still decapsulates `SH.pqCT`, and adds `8 / q` from moving between uniform unit
exponents `(ZMod q)ˣ` and `ddhAdvantage` over `ZMod q`. -/
theorem tls13Hybrid_fs_adv_le_trad [Fact q.Prime] {δ_pq : ℝ≥0}
    (hPQ : S.pqKEM.DeltaCorrect δ_pq) (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    Experiment.advantage (tls13HybridFSExperiment S A false) (tls13HybridFSExperiment S A true) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
          (hybridToSigForger S sampleExp A.toHybridMitm)) +
      Experiment.succProbability
        (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
      (ddhAdvantage q S.g (hybridToDDH S A.toHybridMitm (hybridFSCont S A)) +
       KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
         (hybridToDualPRFRight S sampleExp A.toHybridMitm (hybridFSCont S A)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSCont S A))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
         (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
      (ddhAdvantage q S.g (hybridToDDH S A.toHybridMitm (hybridFSIdealCont S A)) +
       KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
         (hybridToDualPRFRight S sampleExp A.toHybridMitm (hybridFSIdealCont S A)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) +
      6 * δ + 8 / (q : ℝ≥0) + δ_pq := by
  refine (hybridFS_reduce_to_matched S hPQ sampleExp hExp A
    (matchedUnits_to_uniformHs_trad_adv_le S hg sampleExp hExp A.toHybridMitm (hybridFSCont S A))
    (matchedUnits_to_uniformHs_trad_adv_le S hg sampleExp hExp A.toHybridMitm
      (hybridFSIdealCont S A))).trans_eq ?_
  ring

omit [DecidableEq Sig] in
/-- **Best-of-Both-Worlds Active Forward-Secrecy Minimum Bound (`tls13Hybrid_fs_adv_le_min`)**:
under `δ_pq`-correctness of `S.pqKEM` (specializing to exact `KEM.Correct` at `δ_pq = 0`),
forward-secrecy advantage is at most the minimum of the PQ-leg bound and the classical-leg bound.
-/
theorem tls13Hybrid_fs_adv_le_min [Fact q.Prime] {δ_pq : ℝ≥0}
    (hPQ : S.pqKEM.DeltaCorrect δ_pq) (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (A : HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂) :
    Experiment.advantage (tls13HybridFSExperiment S A false) (tls13HybridFSExperiment S A true) ≤
      min
        (Experiment.succProbability
          (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
            (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
            (hybridToSigForger S sampleExp A.toHybridMitm)) +
        Experiment.succProbability
          (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
        (Experiment.advantage
           (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
             (hybridFSCont S A)) false)
           (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
             (hybridFSCont S A)) true) +
         PRF.advantage (S.extractHybrid S.derivedEarly)
           (hybridToDualPRFLeft S sampleExp A.toHybridMitm (hybridFSCont S A)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2)
           (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSCont S A))) +
        (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
           (PMF.uniformOfFintype K)
           (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
        (Experiment.advantage
           (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
             (hybridFSIdealCont S A)) false)
           (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp A.toHybridMitm
             (hybridFSIdealCont S A)) true) +
         PRF.advantage (S.extractHybrid S.derivedEarly)
           (hybridToDualPRFLeft S sampleExp A.toHybridMitm (hybridFSIdealCont S A)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2)
           (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) +
        6 * δ + δ_pq)
        (Experiment.succProbability
          (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
            (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
            (hybridToSigForger S sampleExp A.toHybridMitm)) +
        Experiment.succProbability
          (hybridCollisionExperiment S (hybridToCVCRHF S sampleExp A.toHybridMitm)) +
        (ddhAdvantage q S.g (hybridToDDH S A.toHybridMitm (hybridFSCont S A)) +
         KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
           (hybridToDualPRFRight S sampleExp A.toHybridMitm (hybridFSCont S A)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2)
           (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSCont S A))) +
        (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
           (PMF.uniformOfFintype K)
           (fun _ k => ProbComp.eval (hybridFSToMsExtractKDF S sampleExp A k)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2) (hybridFSToApExpandPRF S sampleExp A)) +
        (ddhAdvantage q S.g (hybridToDDH S A.toHybridMitm (hybridFSIdealCont S A)) +
         KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
           (hybridToDualPRFRight S sampleExp A.toHybridMitm (hybridFSIdealCont S A)) +
         PRF.advantage (fun k p => S.expand k p.1 p.2)
           (hybridToHsExpandPRF S sampleExp A.toHybridMitm (hybridFSIdealCont S A))) +
        6 * δ + 8 / (q : ℝ≥0) + δ_pq) :=
  le_min (S.tls13Hybrid_fs_adv_le_pq hPQ sampleExp hExp A)
    (S.tls13Hybrid_fs_adv_le_trad hPQ hg sampleExp hExp A)

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype D]
  [DecidableEq Sig] [Inhabited Sig] in
private theorem hybridBind_fkIdeal_le_macForge (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Game.succProbability (KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
      (PMF.uniformOfFintype K) (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk))) ≤
    Experiment.succProbability
      (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
        (fun fk d tag => decide (tag = S.mac fk d))
        (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) := by
  simp only [Experiment.succProbability, KeyDerivation.idealOutput, PMF.bind_const,
    hybridBindToFkKDF, hybridRunMatchedStage, hybridRunMatchedInput, hybridBindCont,
    oneTimeForgeExperiment, hybridBindToMACChoose, hybridBindToMACGuess,
    ProbComp.eval_uniform, pmf_norm]
  repeat refine Game.succProbability_bind_mono_on_support _ fun _ _ => ?_
  split_ifs
  · simp [Game.succProbability]
  · simp only [pmf_norm]
    repeat refine Game.succProbability_bind_mono_on_support _ fun _ _ => ?_
    split_ifs
    · simp [Game.succProbability]
    · simp only [pmf_norm, Game.succProbability, freshPair, List.mem_singleton, Prod.mk.injEq,
        PMF.pure_apply, eq_comm (a := true)]
      split_ifs <;> simp_all

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K]
  [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq Sig] [Inhabited Sig] in
private theorem eval_hybridCollisionExperiment_hybridToBindCRHF (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp.eval (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) =
      (ProbComp.eval (hybridPrefix S sampleExp M)).bind fun o => PMF.pure (o.bindCollision S) := by
  simp only [hybridCollisionExperiment, hybridToBindCRHF, hybridPrefix,
    HybridPrefixOut.bindCollision, HybridPrefixOut.cvCollision, HybridPrefixOut.tCV_C,
    HybridPrefixOut.tFin_C, TLS13HybridScheme.cvHash, TLS13HybridScheme.finHash, pmf_norm]
  peel_binds keys pqKeys x y rC rS p₁ srv
  cases srv with
  | none =>
    simp only [Option.map_none, ne_eq, not_true_eq_false, false_and, decide_false, pmf_norm]
  | some r =>
    simp only [Option.map_some, pmf_norm]
    peel_binds p₂
    split_ifs with h <;>
      simpa only [ProbComp.eval_pure, PMF.pure_bind, ne_eq, h, not_false_eq_true,
        not_true_eq_false, ↓reduceIte] using congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)

omit [Fintype PQSS] [Nonempty PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [Fintype D] [Inhabited Sig] in
private theorem hybridBind_pointwise_or
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    {p : HybridPrefixOut PQPK PQSK PQCT G q R Aux Sig K PK SK St₂ × (PQCT × PQSS)}
    (hp : p ∈ (ProbComp.eval (hybridPrefixPreEnc S (uniformUnitVal q) M)).support)
    (htrue : (match S.clientFinish p.1.pk p.1.pqSK p.1.x p.1.ch p.1.flightC with
      | none => false | some (tC, _) => decide (p.1.tS ≠ some tC)) = true) :
    ((p.1.sigForged S || p.1.bindCollision S) ||
      decide (S.pqKEM.decaps p.1.pqSK p.2.1 ≠ some p.2.2)) = true ∨
    hybridMatchedGame S (hybridBindCont S) p = PMF.pure true := by
  dsimp only [clientFinish] at htrue
  split_ifs at htrue with hdh
  rcases hdec : S.pqKEM.decaps p.1.pqSK p.1.flightC.sh.pqCT with _ | ssPQ
  · simp only [hdec, Bool.false_eq_true] at htrue
  simp only [hdec] at htrue
  split_ifs at htrue with hok
  obtain ⟨hsig, hfinC⟩ := (Bool.and_eq_true _ _).mp hok
  rcases htS : p.1.tS with _ | tS
  · exact Or.inl (by simp [HybridPrefixOut.sigForged, HybridPrefixOut.tCV_C, htS, hsig])
  · by_cases hcv : p.1.tCV_C = tS.fin.cv
    · have hm := matched_of_mem_support_hybridPrefixPreEnc S M hp htS hcv
      rcases p with ⟨⟨pk, sk, pqPK, pqSK, x, y, rC, rS, ch, tSOpt,
        ⟨shC, eeC, certC, cvC, finC⟩, st₂⟩, enc0⟩
      dsimp only at hm htS hcv hdec hsig hfinC htrue ⊢
      subst htS
      obtain ⟨rfl, rfl, rfl, rfl, _, _, htSFin⟩ := hm
      simp only [HybridPrefixOut.tCV_C] at hcv
      by_cases hgood : S.pqKEM.decaps pqSK enc0.1 = some enc0.2
      · obtain ⟨rfl⟩ := hdec.symm.trans hgood
        rcases S.tls13Hybrid_transcriptBinding_dichotomy
          (by simpa only [deriveKeySchedule, smul_smul] using of_decide_eq_true hfinC) htSFin
          (fun h => (of_decide_eq_true htrue) (congrArg some h.symm)) with hcol | ⟨hh, _⟩
        · simp only [hcv] at hcol
          exact Or.inl (by
            simp [HybridPrefixOut.bindCollision, HybridPrefixOut.tFin_C, HybridPrefixOut.tCV_C,
              hcv, hcol.1, hcol.2, finHash])
        · simp only [deriveKeySchedule, smul_smul, hcv] at hsig hh hfinC
          exact Or.inr (by
            simp [hybridMatchedGame, hybridBindCont, HybridPrefixOut.tFin_C,
              HybridPrefixOut.tCV_C, hcv, hsig, hh, of_decide_eq_true hfinC])
      · exact Or.inl (by simp [hgood])
    · exact Or.inl ((Bool.or_eq_true _ _).mpr (Or.inl (by
        simpa [HybridPrefixOut.bindCollision, htS, hcv, Bool.or_eq_true] using
          S.badCV_imp_sigForged_or_cvCollision (o := p.1)
            (by simp_all [HybridPrefixOut.badCV, HybridPrefixOut.tCV_C]))))

omit [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype K] [Nonempty K]
  [Fintype D] [DecidableEq D] [Inhabited Sig] in
private theorem eval_tls13HybridTranscriptBindingExperiment_eq_bind
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp.eval (tls13HybridTranscriptBindingExperiment S M) =
      (ProbComp.eval (hybridPrefixPreEnc S (uniformUnitVal q) M)).bind fun p =>
        PMF.pure (match S.clientFinish p.1.pk p.1.pqSK p.1.x p.1.ch p.1.flightC with
          | none => false | some (tC, _) => decide (p.1.tS ≠ some tC)) := by
  refine Eq.trans ?_
    (bind_hybridPrefix_eq_bind_hybridPrefixPreEnc S (uniformUnitVal q) M (PMF.pure ∘ fun o =>
      match S.clientFinish o.pk o.pqSK o.x o.ch o.flightC with
      | none => false | some (tC, _) => decide (o.tS ≠ some tC)))
  simp only [tls13HybridTranscriptBindingExperiment, hybridPrefix, uniformUnitVal,
    Function.comp_def, ProbComp.eval_uniform, pmf_norm]
  peel_binds
  cases S.clientFinish _ _ _ _ _ <;> rfl

omit [NeZero q] [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS] [Fintype G] [Fintype D]
  [DecidableEq Sig] [Inhabited Sig] in
private theorem eval_hybridUniformHsStage_bind_eq_fkReal (sampleExp : ProbComp (ZMod q))
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    ProbComp.eval (hybridUniformHsStage S sampleExp M (hybridBindCont S)) =
      KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.deriveFinishedKey
        (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) := by
  rw [eval_hybridUniformHsStage_drop_dHS S sampleExp M _ fun _ _ _ _ _ _ _ => rfl]
  simp only [KeyDerivation.realOutput, hybridBindToFkKDF, ProbComp.eval_uniform, pmf_norm]
  pmf_swap

omit [Fintype PQSS] [Nonempty PQSS] [Fintype G] [Fintype D] in
private theorem hybridBind_reduce_to_matched {δ_pq : ℝ≥0} (hPQ : S.pqKEM.DeltaCorrect δ_pq)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) {bMatch : ℝ≥0}
    (hHop : Game.advantage
      (ProbComp.eval (matchedUnitsGame S M (hybridBindCont S)))
      (ProbComp.eval (hybridUniformHsStage S sampleExp M (hybridBindCont S))) ≤ bMatch) :
    Experiment.succProbability (tls13HybridTranscriptBindingExperiment S M) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
      Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
      2 * δ + δ_pq + bMatch +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        S.deriveFinishedKey (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) := by
  have hBad := badPrefix_sig_or_pq_le S hPQ sampleExp hExp M (hybridToBindCRHF S sampleExp M)
    (fun o => o.sigForged S || o.bindCollision S) (fun o => o.bindCollision S)
    (eval_hybridCollisionExperiment_hybridToBindCRHF S sampleExp M)
    (fun _ h => (Bool.or_eq_true _ _).mp h)
  change Game.succProbability _ ≤ _
  rw [eval_tls13HybridTranscriptBindingExperiment_eq_bind S M,
    add_assoc (_ + _ + 2 * δ + δ_pq), add_assoc (_ + _ + 2 * δ + δ_pq)]
  refine (Game.succProbability_bind_le_add_on_support
    (g₂ := hybridMatchedGame S (hybridBindCont S)) _ fun p hp => ?_).trans
    (add_le_add hBad ?_)
  · cases h : (match S.clientFinish p.1.pk p.1.pqSK p.1.x p.1.ch p.1.flightC with
      | none => false | some (tC, _) => decide (p.1.tS ≠ some tC))
    · simp [Game.succProbability]
    · exact (hybridBind_pointwise_or S M hp h).elim
        (fun hb => hb ▸ le_self_add) (fun hm => hm ▸ le_add_self)
  · by_cases hg : S.g = 0
    · simp [bind_hybridMatchedGame_of_g_zero S hg, Game.succProbability]
    · rw [matchedPrefixPreEnc_eq_unitsReal S hg]
      rw [eval_hybridUniformHsStage_bind_eq_fkReal S sampleExp M] at hHop
      refine ((Game.succProbability_le_add_of_advantage_le
        ((Game.advantage_triangle _ _ _).trans (add_le_add hHop le_rfl))).trans
        (add_le_add (hybridBind_fkIdeal_le_macForge S sampleExp M) le_rfl)).trans_eq ?_
      simp only [KeyDerivation.advantage]
      ac_rfl

/-- **PQ-Leg Active Transcript-Binding Bound (`tls13Hybrid_transcriptBinding_adv_le_pq`)**:
active MITM transcript disagreement probability bounded via PQ KEM IND-CPA + Left-Slot Dual-PRF
(plus `δ_pq`-correctness of `S.pqKEM`, 1-time Sig, CRHF, Expand PRF, `finished_key` KDF, and
1-time `Finished` MAC). Specializes to exact `S.pqKEM.Correct` at `δ_pq = 0`. -/
theorem tls13Hybrid_transcriptBinding_adv_le_pq {δ_pq : ℝ≥0}
    (hPQ : S.pqKEM.DeltaCorrect δ_pq) (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13HybridTranscriptBindingExperiment S M) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
      Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
      Experiment.advantage
        (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M (hybridBindCont S)) false)
        (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M (hybridBindCont S)) true) +
      PRF.advantage (S.extractHybrid S.derivedEarly)
        (hybridToDualPRFLeft S sampleExp M (hybridBindCont S)) +
      PRF.advantage (fun k p => S.expand k p.1 p.2)
        (hybridToHsExpandPRF S sampleExp M (hybridBindCont S)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        S.deriveFinishedKey (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) +
      4 * δ + δ_pq := by
  refine (hybridBind_reduce_to_matched S hPQ sampleExp hExp M
    (matchedUnits_to_uniformHs_pq_adv_le S sampleExp hExp M (hybridBindCont S))).trans_eq ?_
  ring

omit [Nonempty PQSS] in
/-- **Classical-Leg Active Transcript-Binding Bound (`tls13Hybrid_transcriptBinding_adv_le_trad`)**:
active MITM transcript disagreement probability bounded via Classical DDH + Right-Slot Dual-PRF
(plus `δ_pq`-correctness of `S.pqKEM`, 1-time Sig, CRHF, Expand PRF, `finished_key` KDF, and
1-time `Finished` MAC). Requires `δ_pq`-correctness (adding `+ δ_pq`) because client acceptance
still decapsulates `SH.pqCT`, and adds `4 / q` from moving between uniform unit exponents
`(ZMod q)ˣ` and `ddhAdvantage` over `ZMod q`. -/
theorem tls13Hybrid_transcriptBinding_adv_le_trad [Fact q.Prime] {δ_pq : ℝ≥0}
    (hPQ : S.pqKEM.DeltaCorrect δ_pq) (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13HybridTranscriptBindingExperiment S M) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
      Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
      ddhAdvantage q S.g (hybridToDDH S M (hybridBindCont S)) +
      KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
        (hybridToDualPRFRight S sampleExp M (hybridBindCont S)) +
      PRF.advantage (fun k p => S.expand k p.1 p.2)
        (hybridToHsExpandPRF S sampleExp M (hybridBindCont S)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        S.deriveFinishedKey (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) +
      4 * δ + 4 / (q : ℝ≥0) + δ_pq := by
  refine (hybridBind_reduce_to_matched S hPQ sampleExp hExp M
    (matchedUnits_to_uniformHs_trad_adv_le S hg sampleExp hExp M (hybridBindCont S))).trans_eq ?_
  ring

/-- **Best-of-Both-Worlds Active Transcript-Binding Minimum Bound**: under `δ_pq`-correctness of
`S.pqKEM` (specializing to exact `KEM.Correct` at `δ_pq = 0`), transcript-binding failure
probability is at most the minimum of the PQ-leg and classical-leg bounds. -/
theorem tls13Hybrid_transcriptBinding_adv_le_min [Fact q.Prime] {δ_pq : ℝ≥0}
    (hPQ : S.pqKEM.DeltaCorrect δ_pq) (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (ProbComp.eval sampleExp) δ)
    (M : HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13HybridTranscriptBindingExperiment S M) ≤
      min
        (Experiment.succProbability
          (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
            (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
        Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
        Experiment.advantage
          (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M (hybridBindCont S)) false)
          (S.pqKEM.cpaExperiment ($ᵗ PQSS) (hybridToPQKEM S sampleExp M (hybridBindCont S)) true) +
        PRF.advantage (S.extractHybrid S.derivedEarly)
          (hybridToDualPRFLeft S sampleExp M (hybridBindCont S)) +
        PRF.advantage (fun k p => S.expand k p.1 p.2)
          (hybridToHsExpandPRF S sampleExp M (hybridBindCont S)) +
        KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
          S.deriveFinishedKey (PMF.uniformOfFintype K)
          (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
        Experiment.succProbability
          (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
            (fun fk d tag => decide (tag = S.mac fk d))
            (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) +
        4 * δ + δ_pq)
        (Experiment.succProbability
          (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
            (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (hybridToSigForger S sampleExp M)) +
        Experiment.succProbability (hybridCollisionExperiment S (hybridToBindCRHF S sampleExp M)) +
        ddhAdvantage q S.g (hybridToDDH S M (hybridBindCont S)) +
        KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
          (hybridToDualPRFRight S sampleExp M (hybridBindCont S)) +
        PRF.advantage (fun k p => S.expand k p.1 p.2)
          (hybridToHsExpandPRF S sampleExp M (hybridBindCont S)) +
        KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
          S.deriveFinishedKey (PMF.uniformOfFintype K)
          (fun _ fk => ProbComp.eval (hybridBindToFkKDF S sampleExp M fk)) +
        Experiment.succProbability
          (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
            (fun fk d tag => decide (tag = S.mac fk d))
            (hybridBindToMACChoose S sampleExp M) (hybridBindToMACGuess S M)) +
        4 * δ + 4 / (q : ℝ≥0) + δ_pq) :=
  le_min (S.tls13Hybrid_transcriptBinding_adv_le_pq hPQ sampleExp hExp M)
    (S.tls13Hybrid_transcriptBinding_adv_le_trad hPQ hg sampleExp hExp M)

end SecurityProofs

end TLS13HybridScheme

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
