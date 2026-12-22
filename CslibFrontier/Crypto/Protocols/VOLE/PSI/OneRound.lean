/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.PSI.Realization
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Reverse
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Algebra.Field.ZMod -- shake: keep

/-!
# 1-Round (2-Flight) Reverse-Gilboa Hashed VOLE-PSI and Silent-VOLE Instantiation

Decomposes Reverse-Gilboa Silent-VOLE Hashed VOLE-PSI (`CslibFrontier.Crypto.Protocols.VOLE.PSI`)
using 2-message Receiver-first Base-OT (`Cslib.Crypto.Protocols.OT.TwoMsgBaseOTScheme`) into an
explicit **1-round (2-flight)** protocol over any finite commutative ring `F` (with no
`CharP F 2` restriction), and instantiates the generic `VOLERealization` correctness and NPROM
security lifts from `CslibFrontier.Crypto.Protocols.VOLE.PSI.Realization` with both Forward and
Reverse-Gilboa 3-layer Silent-VOLE ([RindalSchoppmann2021];
[BoyleCouteauGilboaIshaiKohlScholl2019]; [BoyleCGIKS2019]):

1. **Flight 1 (PSI Receiver → PSI Sender, `oneRoundVolePSIRecvFlight1`):** depends strictly on the
   PSI Receiver's input `Y`. Encodes `P ← encode Y`, draws regular indices `α` and base weights
   `uBase ← uDist`, runs Layer-1 and Layer-2 `recvFlight1`, computes
   `uVec := Hmat *ᵥ regularSparseVec α uBase` and the masked OKVS commitment
   `A := voleCommitWitness P uVec` **before Flight 1**, and sends `(rgMsg1, spMsg1, A)`.
2. **Flight 2 (PSI Sender → PSI Receiver, `oneRoundVolePSISenderFlight2`):** depends strictly on
   the PSI Sender's input `X` and Flight 1. Draws `(Δ, r, s)`, answers both Base-OTs via
   `sendFlight2`, computes `wVec`, `msgSum`, and `B := voleAdjustReceiver wVec A Δ`, queries the
   key-bound lazy random oracle `H₂` on `X`, shuffles the resulting digests, and sends
   `(rgMsg2, spMsg2, msgSum, tags)`.
3. **Local finalization (PSI Receiver, 0 further messages, `oneRoundVolePSIRecvFinalize`):**
   depends strictly on Receiver state `st` and Flight 2. Runs `recvFinalize` on both Base-OTs,
   reconstructs `vVec`, evaluates `receiverEvalProg` against the lazy random oracle, and outputs
   the intersection alongside the Receiver's declared VOLE trace.

Because `revSilentVoleRealization` determines `corr.u` before Flight 1, the joint distribution
`hashedVolePSIOneRoundTwoFlightExec` coincides identically as a `PMF` with
`hashedVolePSIRealJointOfVole (revSilentVoleRealization ...)` over any finite `[CommRing F]`
(`hashedVolePSI_oneRound_twoFlight_equiv`). Original instantiation and 2-flight decomposition
grounded in [RindalSchoppmann2021], [BoyleCouteauGilboaIshaiKohlScholl2019], and
[BoyleCGIKS2019]; it does not state a numbered theorem of those papers.

## Scope and limitations

* **Corrupt-VOLE-sender (PSI receiver, party 0) privacy at `dPprf ≥ 1` is strictly computational:**
  any `dPprf ≥ 1` GGM PPRF is information-theoretically distinguishable with advantage at least
  `1 / 2`, so a statistical `CloseTo` premise cannot apply in the non-degenerate regime. Asymptotic
  uniform strict-PPT `F_sVOLE` security is proven in
  `CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.UniformReverse` via
  `RevSilentVOLEFamily.negligible_fsVoleCorruptSender_of_sampledOTRecvInd_prg`, and uniform
  `IsOraclePPT` NPROM composition is tracked under #5293 and #13167. The exact view identity
  `hashedVolePSIOneRoundTwoFlightReceiverView_eq` immediately transfers any
  `CslibFrontier.Crypto.Protocols.VOLE.PSI.Realization` receiver-view bound to the explicit
  2-flight protocol.
* **Statistical `hLPN` non-compressive / high-entropy regime:** the corrupt-VOLE-receiver
  (PSI sender, party 1) NPROM bound `hashedVolePSI_oneRound_twoFlight_receiver_nprom_bound`
  discharges the all-distinguisher `VOLERealization` premise of `VOLE.PSI.Realization` via
  `revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo` under statistical (`CloseTo`) bounds
  `εOT1`, `εOT2`, `εLPN`. Statistical dual-LPN (`hLPN`) holds in the non-compressive / high-entropy
  regime (e.g., `t ≥ m`), whereas compressive Silent-VOLE (`t ≪ m`) relies on computational
  dual-LPN (`RevSilentVOLEFamily.negligible_fsVoleCorruptRecv_of_sampledOTSenderInd_lpn`) and
  requires an `IsOraclePPT` random-oracle layer (#5293, #13167).
* **Declared-transcript / declared-state 2-message OT semantics and inherited model/trace
  omissions:** both Base-OTs are embedded via `TwoMsgBaseOTScheme.toBaseOTScheme`, so OT-Sender
  transcripts record only `Msg1` and OT-Receiver transcripts record
  `TwoMsgBaseOTReceiverTranscript Msg1 StR Msg2` (omitting internal `ProbComp` coins of
  `recvFlight1` and `sendFlight2`); `uDist`'s internal sampling coins are omitted from the VOLE
  sender trace (inherited from `CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Reverse`); and fixed
  oracle-independent inputs `(Y, X)`, empty initial lazy-RO caches, uncertified explicit
  simulators, and omitted `rPairs` / `encode` coins are inherited from
  `CslibFrontier.Crypto.Protocols.VOLE.PSI.Hashed`.
* **Algebraic requirements:** the 2-flight equivalence, correctness, zero false negatives, and
  corrupt-sender (receiver-privacy) NPROM bound hold over arbitrary finite `[CommRing F]` (with
  `[NeZero dDelta]` for security); Forward Silent-VOLE correctness requires `[CharP F 2]`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.PSI.OneRoundVolePSIFlight1`,
  `Cslib.Crypto.Protocols.VOLE.PSI.OneRoundVolePSIFlight2`,
  `Cslib.Crypto.Protocols.VOLE.PSI.OneRoundVolePSIRecvState`,
  `Cslib.Crypto.Protocols.VOLE.PSI.OneRoundVolePSISenderFlight2Out`,
  `Cslib.Crypto.Protocols.VOLE.PSI.OneRoundVolePSIRecvFinalizeOut`: named message, state, and
  party-output records for the 1-round (2-flight) protocol.
* `Cslib.Crypto.Protocols.VOLE.PSI.oneRoundVolePSIRecvFlight1`,
  `Cslib.Crypto.Protocols.VOLE.PSI.oneRoundVolePSISenderFlight2`,
  `Cslib.Crypto.Protocols.VOLE.PSI.oneRoundVolePSIRecvFinalize`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIOneRoundTwoFlightExec`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIOneRoundTwoFlightReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIOneRoundTwoFlightSenderView`: explicit 2-flight
  party algorithms, joint execution, and corrupted-party view projections.

## Main results

* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_oneRound_twoFlight_equiv`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIOneRoundTwoFlightReceiverView_eq`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIOneRoundTwoFlightSenderView_eq`: exact `PMF`
  equivalence between `hashedVolePSIOneRoundTwoFlightExec` (and its corrupted-party views) and
  `hashedVolePSIRealJointOfVole` instantiated with `revSilentVoleRealization` over any finite
  `[CommRing F]`.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_forwardSilentVole_correct_le`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_forwardSilentVole_no_false_negatives`:
  correctness and zero false negatives for Forward Silent-VOLE Hashed VOLE-PSI over `[CharP F 2]`.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_oneRound_twoFlight_correct_le`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_oneRound_twoFlight_no_false_negatives`:
  correctness and zero false negatives for 1-round 2-flight Reverse-Gilboa Hashed VOLE-PSI over
  arbitrary finite `[CommRing F]`.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_oneRound_twoFlight_receiver_nprom_bound`:
  composed semi-honest corrupt-sender (receiver-privacy) NPROM security corollary for 1-round
  2-flight Reverse-Gilboa Hashed VOLE-PSI over arbitrary finite `[CommRing F]`.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE.PSI

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.OT Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped BigOperators ENNReal Matrix NNReal

/-! ## 1. Explicit 1-Round (2-Flight) Reverse-Gilboa Hashed VOLE-PSI -/

section TwoFlightDefinitions

/-- Flight 1 (PSI Receiver → PSI Sender): Layer-1 Reverse-Gilboa Base-OT first messages, Layer-2
SPVOLE Base-OT first messages, and the pre-flight-1 masked OKVS commitment `A = P - u`. -/
@[ext] structure OneRoundVolePSIFlight1 (F Msg1RG Msg1SP : Type) (t m : ℕ) where
  /-- Layer-1 Reverse-Gilboa 2-message Base-OT Flight-1 messages (`t` blocks). -/
  rgMsg1 : Fin t → Msg1RG
  /-- Layer-2 SPVOLE 2-message Base-OT Flight-1 messages (`t` trees). -/
  spMsg1 : Fin t → Msg1SP
  /-- Masked OKVS store `A = voleCommitWitness P uVec`, computed before Flight 1. -/
  maskedOkvs : Fin m → F
  deriving DecidableEq

/-- Flight 2 (PSI Sender → PSI Receiver): Layer-1 and Layer-2 Base-OT second messages, SPVOLE
ring sum-corrections, and shuffled key-bound OPRF digests. -/
@[ext] structure OneRoundVolePSIFlight2 (F Digest Msg2RG Msg2SP : Type) (t : ℕ) where
  /-- Layer-1 Reverse-Gilboa 2-message Base-OT Flight-2 replies (`t` blocks). -/
  rgMsg2 : Fin t → Msg2RG
  /-- Layer-2 SPVOLE 2-message Base-OT Flight-2 replies (`t` trees). -/
  spMsg2 : Fin t → Msg2SP
  /-- Layer-2 SPVOLE ring sum-correction messages (`t` trees). -/
  msgSum : Fin t → F
  /-- Uniformly shuffled sender OPRF digests. -/
  tags : List Digest
  deriving DecidableEq

/-- PSI Receiver's local state persisted between Flight 1 and local finalization. -/
@[ext] structure OneRoundVolePSIRecvState (F Msg1RG StR1 Msg1SP StR2 : Type)
    (t dPprf m : ℕ) where
  /-- Receiver's encoded OKVS store `P`. -/
  store : Fin m → F
  /-- Regular-noise SPVOLE punctured indices `α`. -/
  alpha : Fin t → BitString dPprf
  /-- Sampled base weights `uBase`. -/
  uBase : Fin t → F
  /-- Pre-flight-1 compressed VOLE vector `uVec = Hmat *ᵥ regularSparseVec α uBase`. -/
  uVec : Fin m → F
  /-- Layer-1 OT1 Flight-1 messages sent to the PSI Sender. -/
  rgMsg1 : Fin t → Msg1RG
  /-- Layer-1 OT1 declared receiver states for `ot1.recvFinalize`. -/
  rgSt : Fin t → StR1
  /-- Layer-2 OT2 Flight-1 messages sent to the PSI Sender. -/
  spMsg1 : Fin t → Msg1SP
  /-- Layer-2 OT2 declared receiver states for `ot2.recvFinalize`. -/
  spSt : Fin t → StR2
  deriving DecidableEq

/-- PSI Sender's Flight-2 output packaging the wire message `flight2` alongside the sender's local
VOLE key `delta`, compressed tag vector `wVec`, and declared Reverse-Gilboa Silent-VOLE receiver
trace. -/
@[ext] structure OneRoundVolePSISenderFlight2Out
    (F Digest Msg1RG Msg2RG Msg1SP Msg2SP : Type) (dDelta t m κ : ℕ) where
  /-- Flight-2 wire message sent from PSI Sender to PSI Receiver. -/
  flight2 : OneRoundVolePSIFlight2 F Digest Msg2RG Msg2SP t
  /-- PSI Sender's global VOLE MAC key `Δ`. -/
  delta : F
  /-- PSI Sender's compressed VOLE tag vector `w`. -/
  wVec : Fin m → F
  /-- PSI Sender's declared Reverse-Gilboa Silent-VOLE receiver trace. -/
  receiverTranscript : RevSilentVOLEReceiverTrace dDelta t κ F Msg1RG Msg1SP
  deriving DecidableEq

/-- PSI Receiver's local finalization output (0 further messages): reconstructed VOLE mask vector
`vVec`, intersection output `out`, declared Reverse-Gilboa Silent-VOLE sender trace, and final
lazy random-oracle cache. -/
@[ext] structure OneRoundVolePSIRecvFinalizeOut
    (K F Digest Msg1RG StR1 Msg2RG Msg1SP StR2 Msg2SP : Type) (dDelta dPprf t m κ : ℕ) where
  /-- Receiver's reconstructed compressed VOLE mask vector `v`. -/
  vVec : Fin m → F
  /-- Receiver's computed PSI intersection output. -/
  out : Finset K
  /-- Receiver's declared Reverse-Gilboa Silent-VOLE sender trace. -/
  senderTranscript : RevSilentVOLESenderTrace dDelta dPprf t κ F
    (TwoMsgBaseOTReceiverTranscript Msg1RG StR1 Msg2RG)
    (TwoMsgBaseOTReceiverTranscript Msg1SP StR2 Msg2SP)
  /-- Final lazy random-oracle cache after Receiver's `H₂` queries. -/
  cache : List ((K × F) × Digest)

variable {K F Digest Msg1RG StR1 Msg2RG Msg1SP StR2 Msg2SP : Type}
  {dDelta dPprf t m κ nY : ℕ}

/-- **Flight 1 (PSI Receiver → PSI Sender):** depends strictly on the PSI Receiver's input `Y`.
Encodes `P ← encode Y`, draws `(α, uBase)`, generates Layer-1 and Layer-2 2-message OT Flight-1
messages, and masks `P` with `uVec := Hmat *ᵥ regularSparseVec α uBase` before Flight 1. -/
@[expose] noncomputable def oneRoundVolePSIRecvFlight1 [CommRing F]
    (bd : RingBitDecomp F dDelta)
    (ot1 : TwoMsgBaseOTScheme dDelta F Msg1RG StR1 Msg2RG)
    (ot2 : TwoMsgBaseOTScheme dPprf (BitString κ) Msg1SP StR2 Msg2SP)
    (Hmat : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (uDist : ProbComp (Fin t → F))
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) :
    ProbComp (OneRoundVolePSIFlight1 F Msg1RG Msg1SP t m ×
      OneRoundVolePSIRecvState F Msg1RG StR1 Msg1SP StR2 t dPprf m) := do
  let P ← encode Y
  let α ← ProbComp.uniform (Fin t → BitString dPprf)
  let uBase ← uDist
  let rg1 ← OracleComp.pi fun j => ot1.recvFlight1 (bd.bits (uBase j))
  let sp1 ← OracleComp.pi fun i => ot2.recvFlight1 (fun l => !(α i l))
  let uVec := Hmat *ᵥ regularSparseVec α uBase
  let maskedOkvs := voleCommitWitness P uVec
  let rgMsg1 : Fin t → Msg1RG := fun j => (rg1 j).1
  let rgSt : Fin t → StR1 := fun j => (rg1 j).2
  let spMsg1 : Fin t → Msg1SP := fun i => (sp1 i).1
  let spSt : Fin t → StR2 := fun i => (sp1 i).2
  return (⟨rgMsg1, spMsg1, maskedOkvs⟩, ⟨P, α, uBase, uVec, rgMsg1, rgSt, spMsg1, spSt⟩)

/-- **Flight 2 (PSI Sender → PSI Receiver):** depends strictly on the PSI Sender's input `X` and
Flight 1 `f1`. Draws `(Δ, r, s)`, answers both 2-message Base-OTs, computes `wVec`, `msgSum`, and
`B := voleAdjustReceiver wVec f1.maskedOkvs Δ`, queries the lazy random oracle on `X`, and shuffles
the resulting digests. -/
@[expose] noncomputable def oneRoundVolePSISenderFlight2
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
    [Fintype Digest] [Nonempty Digest]
    (bd : RingBitDecomp F dDelta)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot1 : TwoMsgBaseOTScheme dDelta F Msg1RG StR1 Msg2RG)
    (ot2 : TwoMsgBaseOTScheme dPprf (BitString κ) Msg1SP StR2 Msg2SP)
    (Hmat : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (O : LinearOKVS K F m) (H : K → F)
    (X : List K) (f1 : OneRoundVolePSIFlight1 F Msg1RG Msg1SP t m)
    (initCache : List ((K × F) × Digest)) :
    ProbComp (OneRoundVolePSISenderFlight2Out F Digest Msg1RG Msg2RG Msg1SP Msg2SP dDelta t m κ ×
      List ((K × F) × Digest)) :=
  let ro := Cslib.memoize fun _ : K × F => ProbComp.uniform Digest
  do
    let Δ ← ProbComp.uniform F
    let r ← ProbComp.uniform (Fin t → Fin dDelta → F)
    let s ← ProbComp.uniform (Fin t → BitString κ)
    let rg2 ← OracleComp.pi fun j =>
      ot1.sendFlight2 (otMul2BasisPairs bd.pow2 Δ (r j)) (f1.rgMsg1 j)
    let sp2 ← OracleComp.pi fun i =>
      ot2.sendFlight2 (spvoleLevelSums G2 dPprf (s i)) (f1.spMsg1 i)
    let wBase := revGilboaComputeW r
    let wTree : Fin t → BitString dPprf → F := fun i x => leaf (GGM.evalBits G2 (s i) x)
    let msgSum : Fin t → F := fun i => wBase i - ∑ x : BitString dPprf, wTree i x
    let wVec := Hmat *ᵥ packBlocks wTree
    let B := voleAdjustReceiver wVec f1.maskedOkvs Δ
    let sProg : ProbOracleComp (fun _ : K × F => Digest) (List Digest) :=
      (X.map fun x => (x, O.decode B x - Δ * H x)).mapM
        fun q => ProbOracleComp.query (spec := fun _ : K × F => Digest) q
    let ⟨sTags, cache₁⟩ ← (sProg.runState ro).run initCache
    let tags ← shuffleListComp sTags
    let f2 : OneRoundVolePSIFlight2 F Digest Msg2RG Msg2SP t := ⟨rg2, sp2, msgSum, tags⟩
    let recvTr : RevSilentVOLEReceiverTrace dDelta t κ F Msg1RG Msg1SP :=
      ⟨⟨Δ, r, f1.rgMsg1, wBase⟩, fun i => ⟨s i, wBase i, f1.spMsg1 i⟩⟩
    return (⟨f2, Δ, wVec, recvTr⟩, cache₁)

/-- **Local Receiver Finalization (0 further messages):** depends strictly on Receiver state `st`,
Flight 2 `f2`, Receiver input `Y`, and the lazy random-oracle cache `cache₁`. Finalizes both
2-message Base-OTs, reconstructs `vVec`, runs `receiverEvalProg` against the lazy random oracle,
and returns the PSI intersection and declared VOLE sender trace. -/
@[expose] noncomputable def oneRoundVolePSIRecvFinalize
    [DecidableEq K] [CommRing F] [DecidableEq F]
    [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    (bd : RingBitDecomp F dDelta)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot1 : TwoMsgBaseOTScheme dDelta F Msg1RG StR1 Msg2RG)
    (ot2 : TwoMsgBaseOTScheme dPprf (BitString κ) Msg1SP StR2 Msg2SP)
    (Hmat : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (O : LinearOKVS K F m) (Y : Fin nY → K)
    (st : OneRoundVolePSIRecvState F Msg1RG StR1 Msg1SP StR2 t dPprf m)
    (f2 : OneRoundVolePSIFlight2 F Digest Msg2RG Msg2SP t)
    (cache₁ : List ((K × F) × Digest)) :
    ProbComp (OneRoundVolePSIRecvFinalizeOut
      K F Digest Msg1RG StR1 Msg2RG Msg1SP StR2 Msg2SP dDelta dPprf t m κ) :=
  let ro := Cslib.memoize fun _ : K × F => ProbComp.uniform Digest
  do
    let chosen1 : Fin t → Fin dDelta → F :=
      fun j => ot1.recvFinalize (st.rgSt j) (f2.rgMsg2 j)
    let vBase := revGilboaComputeV chosen1
    let chosen2 : Fin t → Fin dPprf → BitString κ :=
      fun i => ot2.recvFinalize (st.spSt i) (f2.spMsg2 i)
    let vTree : Fin t → BitString dPprf → F :=
      fun i => spvoleSenderOut G2 leaf (vBase i) (st.alpha i) (chosen2 i) (f2.msgSum i)
    let vVec := Hmat *ᵥ packBlocks vTree
    -- `receiverEvalProg` depends only on `c.v = vVec`; zero placeholders keep Sender data absent.
    let ⟨rPairs, cache₂⟩ ← ((receiverEvalProg O ⟨st.uVec, vVec, 0, 0⟩ Y).runState ro).run cache₁
    let out := hashedVolePSIReceiverOutput f2.tags rPairs
    let sendTr : RevSilentVOLESenderTrace dDelta dPprf t κ F
        (TwoMsgBaseOTReceiverTranscript Msg1RG StR1 Msg2RG)
        (TwoMsgBaseOTReceiverTranscript Msg1SP StR2 Msg2SP) :=
      ⟨⟨fun j => bd.bits (st.uBase j), chosen1,
          fun j => ⟨st.rgSt j, st.rgMsg1 j, f2.rgMsg2 j⟩, vBase⟩,
        fun i => ⟨st.alpha i, st.uBase i, vBase i, chosen2 i,
          ⟨st.spSt i, st.spMsg1 i, f2.spMsg2 i⟩, f2.msgSum i, vTree i⟩⟩
    return ⟨vVec, out, sendTr, cache₂⟩

section JointExecDefs

variable [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
  (bd : RingBitDecomp F dDelta)
  (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
  (ot1 : TwoMsgBaseOTScheme dDelta F Msg1RG StR1 Msg2RG)
  (ot2 : TwoMsgBaseOTScheme dPprf (BitString κ) Msg1SP StR2 Msg2SP)
  (Hmat : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
  (O : LinearOKVS K F m) (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F))

/-- Joint execution of 1-round (2-flight) Reverse-Gilboa Hashed VOLE-PSI: sequences Flight 1
(Receiver → Sender), Flight 2 (Sender → Receiver), and Receiver local finalization. -/
@[expose] noncomputable def hashedVolePSIOneRoundTwoFlightExec (Y : Fin nY → K) (X : List K) :
    PMF (HashedVolePSIRealizationExec K F Digest
      (RevSilentVOLESenderTrace dDelta dPprf t κ F
        (TwoMsgBaseOTReceiverTranscript Msg1RG StR1 Msg2RG)
        (TwoMsgBaseOTReceiverTranscript Msg1SP StR2 Msg2SP))
      (RevSilentVOLEReceiverTrace dDelta t κ F Msg1RG Msg1SP) m) :=
  ProbComp.eval do
    let ⟨f1, st⟩ ← oneRoundVolePSIRecvFlight1 bd ot1 ot2 Hmat uDist encode Y
    let ⟨sOut, cache₁⟩ ←
      oneRoundVolePSISenderFlight2 (Digest := Digest) bd G2 leaf ot1 ot2 Hmat O H X f1 []
    let rOut ← oneRoundVolePSIRecvFinalize bd G2 leaf ot1 ot2 Hmat O Y st sOut.flight2 cache₁
    let corr : VOLECorrelation F m := ⟨st.uVec, rOut.vVec, sOut.delta, sOut.wVec⟩
    return ⟨⟨st.store, corr, sOut.flight2.tags, rOut.out, rOut.cache⟩,
      rOut.senderTranscript, sOut.receiverTranscript⟩

/-- Corrupted receiver (party 0) view-output-cache distribution for 1-round (2-flight)
Reverse-Gilboa Hashed VOLE-PSI. -/
@[expose] noncomputable def hashedVolePSIOneRoundTwoFlightReceiverView
    (Y : Fin nY → K) (X : List K) :
    PMF ((HashedVolePSIFullReceiverView K F Digest
        (RevSilentVOLESenderTrace dDelta dPprf t κ F
          (TwoMsgBaseOTReceiverTranscript Msg1RG StR1 Msg2RG)
          (TwoMsgBaseOTReceiverTranscript Msg1SP StR2 Msg2SP)) m nY ×
        (Finset K × PUnit)) × List ((K × F) × Digest)) :=
  (hashedVolePSIOneRoundTwoFlightExec (Digest := Digest) bd G2 leaf ot1 ot2 Hmat uDist O H
    encode Y X).map fun e =>
      ((⟨⟨Y, e.base.store, e.base.vole.senderView, e.base.tags⟩, e.senderTranscript⟩,
        (e.base.out, PUnit.unit)), e.base.cache)

/-- Corrupted sender (party 1) view-output-cache distribution for 1-round (2-flight)
Reverse-Gilboa Hashed VOLE-PSI. -/
@[expose] noncomputable def hashedVolePSIOneRoundTwoFlightSenderView
    (Y : Fin nY → K) (X : List K) :
    PMF ((HashedVolePSIFullSenderView K F
        (RevSilentVOLEReceiverTrace dDelta t κ F Msg1RG Msg1SP) m ×
        (Finset K × PUnit)) × List ((K × F) × Digest)) :=
  (hashedVolePSIOneRoundTwoFlightExec (Digest := Digest) bd G2 leaf ot1 ot2 Hmat uDist O H
    encode Y X).map fun e =>
      ((⟨⟨X, e.base.vole.receiverView, voleReceiverMessage e.base.vole e.base.store⟩,
          e.receiverTranscript⟩, (e.base.out, PUnit.unit)), e.base.cache)

end JointExecDefs

end TwoFlightDefinitions

/-! ## 2. Exact `PMF` 2-Flight Equivalence Theorem -/

section TwoFlightEquivalence

variable {K F Digest Msg1RG StR1 Msg2RG Msg1SP StR2 Msg2SP : Type}
  [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
  {dDelta dPprf t m κ nY : ℕ}

private theorem eval_pi_twoMsgOT {d : ℕ} {Msg Msg1 StR Msg2 : Type}
    (ot : TwoMsgBaseOTScheme d Msg Msg1 StR Msg2)
    (ms : Fin t → Fin d → Bool → Msg) (γs : Fin t → Fin d → Bool) :
    ProbComp.eval (OracleComp.pi fun j => ot.toBaseOTScheme.exec (ms j) (γs j)) =
      (ProbComp.eval (OracleComp.pi fun j => ot.recvFlight1 (γs j))).bind fun f1 =>
        (ProbComp.eval (OracleComp.pi fun j => ot.sendFlight2 (ms j) (f1 j).1)).map
          fun f2 j => ⟨(f1 j).1, ot.recvFinalize (f1 j).2 (f2 j),
            ⟨(f1 j).2, (f1 j).1, f2 j⟩⟩ := by
  simp only [TwoMsgBaseOTScheme.toBaseOTScheme, ProbComp.eval_pi_bind, ProbComp.eval_pi_pure,
    pmf_norm, PMF.map]

/-- **Exact 2-Flight Equivalence:** over any finite commutative ring `F` (no `CharP F 2`
restriction), the explicit 1-round (2-flight) Reverse-Gilboa Hashed VOLE-PSI execution
`hashedVolePSIOneRoundTwoFlightExec` has the exact same joint distribution as
`hashedVolePSIRealJointOfVole` instantiated with `revSilentVoleRealization`. -/
theorem hashedVolePSI_oneRound_twoFlight_equiv
    (bd : RingBitDecomp F dDelta)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot1 : TwoMsgBaseOTScheme dDelta F Msg1RG StR1 Msg2RG)
    (ot2 : TwoMsgBaseOTScheme dPprf (BitString κ) Msg1SP StR2 Msg2SP)
    (Hmat : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    hashedVolePSIOneRoundTwoFlightExec (Digest := Digest) bd G2 leaf ot1 ot2 Hmat uDist O H
        encode Y X =
      hashedVolePSIRealJointOfVole (Digest := Digest)
        (revSilentVoleRealization bd ot1.toBaseOTScheme G2 leaf ot2.toBaseOTScheme Hmat uDist)
        O H encode Y X := by
  simp only [hashedVolePSIOneRoundTwoFlightExec, oneRoundVolePSIRecvFlight1,
    oneRoundVolePSISenderFlight2, oneRoundVolePSIRecvFinalize,
    hashedVolePSIRealJointOfVole, hashedVolePSIOfVoleCore, hashedVolePSIOfVoleCoreComp,
    revSilentVoleRealization, revSilentVoleExec, revGilboaBaseVoleExec, spvoleExec,
    ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, eval_pi_twoMsgOT,
    ProbComp.eval_pi_pure, ProbComp.eval_uniform, bd.sum_bits, pmf_norm,
    senderHashProg, senderOPRF, voleSenderKey, voleReceiverMessage]
  pmf_swap

/-- Corrupt-receiver (party 0) view of the 1-round (2-flight) protocol coincides identically with
`hashedVolePSIRealReceiverOfVole` on `revSilentVoleRealization`. -/
theorem hashedVolePSIOneRoundTwoFlightReceiverView_eq
    (bd : RingBitDecomp F dDelta)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot1 : TwoMsgBaseOTScheme dDelta F Msg1RG StR1 Msg2RG)
    (ot2 : TwoMsgBaseOTScheme dPprf (BitString κ) Msg1SP StR2 Msg2SP)
    (Hmat : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) :
    hashedVolePSIOneRoundTwoFlightReceiverView (Digest := Digest) bd G2 leaf ot1 ot2 Hmat uDist
        O H encode =
      hashedVolePSIRealReceiverOfVole (Digest := Digest)
        (revSilentVoleRealization bd ot1.toBaseOTScheme G2 leaf ot2.toBaseOTScheme Hmat uDist)
        O H encode :=
  funext fun Y => funext fun X => congrArg (PMF.map _)
    (hashedVolePSI_oneRound_twoFlight_equiv bd G2 leaf ot1 ot2 Hmat uDist O H encode Y X)

/-- Corrupt-sender (party 1) view of the 1-round (2-flight) protocol coincides identically with
`hashedVolePSIRealSenderOfVole` on `revSilentVoleRealization`. -/
theorem hashedVolePSIOneRoundTwoFlightSenderView_eq
    (bd : RingBitDecomp F dDelta)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot1 : TwoMsgBaseOTScheme dDelta F Msg1RG StR1 Msg2RG)
    (ot2 : TwoMsgBaseOTScheme dPprf (BitString κ) Msg1SP StR2 Msg2SP)
    (Hmat : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) :
    hashedVolePSIOneRoundTwoFlightSenderView (Digest := Digest) bd G2 leaf ot1 ot2 Hmat uDist
        O H encode =
      hashedVolePSIRealSenderOfVole (Digest := Digest)
        (revSilentVoleRealization bd ot1.toBaseOTScheme G2 leaf ot2.toBaseOTScheme Hmat uDist)
        O H encode :=
  funext fun Y => funext fun X => congrArg (PMF.map _)
    (hashedVolePSI_oneRound_twoFlight_equiv bd G2 leaf ot1 ot2 Hmat uDist O H encode Y X)

end TwoFlightEquivalence

/-! ## 3. Instantiation Corollaries (Correctness and Statistical NPROM Security) -/

section ForwardCorollaries

variable {K F Digest Seed1 TrS1 TrR1 TrS2 TrR2 : Type}
  [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] [CharP F 2]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] [Fintype Seed1] [Nonempty Seed1]
  {dDelta dPprf t m κ nY : ℕ}
  (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
  (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
  (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
  (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
  (Hmat : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
  (O : LinearOKVS K F m) (H : K → F)
  (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)

/-- **Forward Silent-VOLE Hashed VOLE-PSI Correctness (`[CharP F 2]`):** intersection recovery
fails with probability at most `ot1.failProb + t * ot2.failProb + nY * X.length / |Digest|`. -/
theorem hashedVolePSI_forwardSilentVole_correct_le
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b)) :
    (hashedVolePSIRealJointOfVole (Digest := Digest)
        (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist) O H encode Y X).toOuterMeasure
        {e | e.base.out ≠ X.toFinset ∩ Finset.univ.image Y} ≤
      ((ot1.failProb + (t : ℝ≥0) * ot2.failProb +
        ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest : ℝ≥0)) := by
  refine (hashedVolePSIRealJointOfVole_correct_le (Digest := Digest)
    (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist) O H encode Y X hEnc).trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simpa only [Nat.cast_mul, ENNReal.coe_mul, ENNReal.coe_natCast] using
    add_le_add (silentVoleRealization_valid_fail_le_ennreal bd G1 ot1 G2 leaf ot2 Hmat uDist) le_rfl

/-- **Forward Silent-VOLE Hashed VOLE-PSI Zero False Negatives (`[CharP F 2]`):** when both
Base-OT failure probabilities vanish, every supported execution recovers the full intersection
`X ∩ Y` inside `e.base.out`. -/
theorem hashedVolePSI_forwardSilentVole_no_false_negatives
    (h01 : ot1.failProb = 0) (h02 : ot2.failProb = 0)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
    {e : HashedVolePSIRealizationExec K F Digest
      (SilentVOLESenderTrace dDelta dPprf t κ F Seed1 TrS1 TrR2)
      (SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2) m}
    (he : e ∈ (hashedVolePSIRealJointOfVole (Digest := Digest)
      (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist) O H encode Y X).support) :
    X.toFinset ∩ Finset.univ.image Y ⊆ e.base.out := by
  have hBad := silentVoleRealization_valid_fail_le_ennreal bd G1 ot1 G2 leaf ot2 Hmat uDist
  simp only [h01, h02, mul_zero, add_zero, ENNReal.coe_zero, nonpos_iff_eq_zero,
    PMF.toOuterMeasure_apply_eq_zero_iff] at hBad
  exact hashedVolePSIRealJointOfVole_no_false_negatives (Digest := Digest) _ O H encode Y X
    (fun _ hout => not_not.mp (Set.disjoint_left.mp hBad hout)) hEnc he

end ForwardCorollaries

section OneRoundRingCorollaries

variable {K F Digest Msg1RG StR1 Msg2RG Msg1SP StR2 Msg2SP : Type}
  [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
  {dDelta dPprf t m κ nY : ℕ}
  (bd : RingBitDecomp F dDelta)
  (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
  (ot1 : TwoMsgBaseOTScheme dDelta F Msg1RG StR1 Msg2RG)
  (ot2 : TwoMsgBaseOTScheme dPprf (BitString κ) Msg1SP StR2 Msg2SP)
  (Hmat : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
  (O : LinearOKVS K F m) (H : K → F)
  (encode : (Fin nY → K) → ProbComp (Fin m → F))

/-- **1-Round (2-Flight) Reverse-Gilboa Hashed VOLE-PSI Correctness:** over any finite commutative
ring `F`, intersection recovery fails with probability at most
`t * ot1.failProb + t * ot2.failProb + nY * X.length / |Digest|`. -/
theorem hashedVolePSI_oneRound_twoFlight_correct_le (Y : Fin nY → K) (X : List K)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b)) :
    (hashedVolePSIOneRoundTwoFlightExec (Digest := Digest) bd G2 leaf ot1 ot2 Hmat uDist O H
        encode Y X).toOuterMeasure {e | e.base.out ≠ X.toFinset ∩ Finset.univ.image Y} ≤
      (((t : ℝ≥0) * ot1.failProb + (t : ℝ≥0) * ot2.failProb +
        ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest : ℝ≥0)) := by
  rw [hashedVolePSI_oneRound_twoFlight_equiv]
  refine (hashedVolePSIRealJointOfVole_correct_le (Digest := Digest) _ O H encode Y X hEnc).trans
    ?_
  rw [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simpa only [TwoMsgBaseOTScheme.toBaseOTScheme, Nat.cast_mul, ENNReal.coe_mul,
    ENNReal.coe_natCast] using
    add_le_add (revSilentVoleRealization_valid_fail_le bd ot1.toBaseOTScheme G2 leaf
      ot2.toBaseOTScheme Hmat uDist) le_rfl

/-- **1-Round (2-Flight) Reverse-Gilboa Hashed VOLE-PSI Zero False Negatives:** over any finite
commutative ring `F`, when both 2-message Base-OTs have `failProb = 0`, every supported execution
includes `X ∩ Y` in `e.base.out`. -/
theorem hashedVolePSI_oneRound_twoFlight_no_false_negatives
    (h01 : ot1.failProb = 0) (h02 : ot2.failProb = 0) (Y : Fin nY → K) (X : List K)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
    {e : HashedVolePSIRealizationExec K F Digest
      (RevSilentVOLESenderTrace dDelta dPprf t κ F
        (TwoMsgBaseOTReceiverTranscript Msg1RG StR1 Msg2RG)
        (TwoMsgBaseOTReceiverTranscript Msg1SP StR2 Msg2SP))
      (RevSilentVOLEReceiverTrace dDelta t κ F Msg1RG Msg1SP) m}
    (he : e ∈ (hashedVolePSIOneRoundTwoFlightExec (Digest := Digest) bd G2 leaf ot1 ot2 Hmat uDist
      O H encode Y X).support) :
    X.toFinset ∩ Finset.univ.image Y ⊆ e.base.out := by
  rw [hashedVolePSI_oneRound_twoFlight_equiv] at he
  have hBad := revSilentVoleRealization_valid_fail_le bd ot1.toBaseOTScheme G2 leaf
    ot2.toBaseOTScheme Hmat uDist
  simp only [TwoMsgBaseOTScheme.toBaseOTScheme, h01, h02, mul_zero, add_zero, ENNReal.coe_zero,
    nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at hBad
  exact hashedVolePSIRealJointOfVole_no_false_negatives (Digest := Digest) _ O H encode Y X
    (fun _ hout => not_not.mp (Set.disjoint_left.mp hBad hout)) hEnc he

/-- **Composed NPROM Receiver Privacy (corrupt PSI sender = corrupt VOLE receiver, party 1)** for
1-round (2-flight) Reverse-Gilboa Hashed VOLE-PSI over any finite commutative ring `F`
(`[NeZero dDelta]`), under declared-transcript / declared-state 2-message OT semantics and
statistical (`CloseTo`) bounds `εOT1`, `εOT2`, `εLPN` (where statistical `hLPN` holds in the
non-compressive / high-entropy regime, e.g., `t ≥ m`). -/
theorem hashedVolePSI_oneRound_twoFlight_receiver_nprom_bound [NeZero dDelta]
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp Msg1RG)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp Msg1SP)
    {εOT1 εOT2 εLPN : ℝ≥0}
    (hOT1 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot1.toBaseOTScheme.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT1S m)).map fun trS => (trS, fun i => m i (γ i))) εOT1)
    (hOT2 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot2.toBaseOTScheme.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT2S m)).map fun trS => (trS, fun i => m i (γ i))) εOT2)
    (hLPN : CloseTo
      ((PMF.uniformOfFintype (Fin t → BitString dPprf)).bind fun α =>
        (ProbComp.eval uDist).map fun uBase => Hmat *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin m → F)) εLPN) :
    MPC.TwoPartyNPROMAdvBound
      (hashedVolePSIOneRoundTwoFlightSenderView (Digest := Digest) bd G2 leaf ot1 ot2 Hmat uDist
        O H encode)
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 1
      (hashedVolePSIFullSenderSim (Digest := Digest) O H
        (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S Hmat))
      (fun Y _ => ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
      (fun _ X _ _ =>
        ((t : ℝ≥0) * εOT1 + (t : ℝ≥0) * εOT2 + εLPN) +
          ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest) :=
  (hashedVolePSIOneRoundTwoFlightSenderView_eq (Digest := Digest) bd G2 leaf ot1 ot2 Hmat uDist
      O H encode).symm ▸
    hashedVolePSI_of_vole_receiver_nprom_bound (Digest := Digest) _ _
      (revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo bd ot1.toBaseOTScheme simOT1S
        G2 leaf ot2.toBaseOTScheme simOT2S Hmat uDist hOT1 hOT2 hLPN) O H encode

end OneRoundRingCorollaries

/-! ## 4. Concrete Non-Vacuity Witnesses (`ZMod 5` and `ZMod 2`) -/

section Witness

private def witnessRecvPrivTwoMsgOT (d : ℕ) (Msg : Type) :
    TwoMsgBaseOTScheme d Msg Unit (Fin d → Bool) (Fin d → Bool → Msg) where
  recvFlight1 γ := pure ((), γ)
  sendFlight2 m _ := pure m
  recvFinalize γ m := fun i => m i (γ i)
  failProb := 0
  correct _ _ := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ENNReal.coe_zero]
    exact CloseTo.refl _

private noncomputable def witnessFailTwoMsgOT2 :
    TwoMsgBaseOTScheme 1 (BitString 1) Unit (Fin 1 → Bool) (Fin 1 → Bool → BitString 1) where
  recvFlight1 γ := pure ((), γ)
  sendFlight2 m _ := do
    let b ← ProbComp.uniform (ZMod 4)
    return fun i c => if b = 0 then fun k => !(m i c k) else m i c
  recvFinalize γ m := fun i => m i (γ i)
  failProb := 1 / 4
  correct m γ := by
    simp only [closeTo_pure_iff, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.sum_eq_single (0 : ZMod 4)]
    · simp only [PMF.toOuterMeasure_pure_apply, PMF.uniformOfFintype_apply,
        ZMod.card, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]
      split_ifs <;> norm_num
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Concrete non-characteristic-2 witness over `ZMod 5` (`dDelta = 3`, `dPprf = 1`, `t = 2`,
`m = 2`, `Y = ![0, 1]`, `X = [1, 2]`, `Digest = Fin 16`): exercises ALL 4 Reverse-Gilboa 1-round
2-flight theorems — `hashedVolePSI_oneRound_twoFlight_equiv`,
`hashedVolePSI_oneRound_twoFlight_correct_le` (`1 / 4 < 1` with ideal 2-message OTs, and
`3 / 4 < 1` with a `1 / 4`-failing Layer-2 OT),
`hashedVolePSI_oneRound_twoFlight_no_false_negatives`, and
`hashedVolePSI_oneRound_twoFlight_receiver_nprom_bound` (`εOT1 = εOT2 = εLPN = 0`, total NPROM
bound `1 / 4 < 1`). -/
private example :
    let bd5 : RingBitDecomp (ZMod 5) 3 := RingBitDecomp.ofZMod (by decide)
    let G2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
      ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
    let leaf5 : BitString 1 → ZMod 5 := fun s => if s 0 then 1 else 0
    let ot1 := witnessRecvPrivTwoMsgOT 3 (ZMod 5)
    let ot2 := witnessRecvPrivTwoMsgOT 1 (BitString 1)
    let Hmat := blockSumMatrix (ZMod 5) 2 1
    let uDist : ProbComp (Fin 2 → ZMod 5) := ProbComp.uniform (Fin 2 → ZMod 5)
    let O : LinearOKVS (ZMod 5) (ZMod 5) 2 := vandermondeOKVS (ZMod 5) 2
    let H : ZMod 5 → ZMod 5 := id
    let encode : (Fin 2 → ZMod 5) → ProbComp (Fin 2 → ZMod 5) := fun _ => pure ![0, 1]
    let Y : Fin 2 → ZMod 5 := ![0, 1]
    let X : List (ZMod 5) := [1, 2]
    ((2 : ZMod 5) ≠ 0) ∧
    (hashedVolePSIOneRoundTwoFlightExec (Digest := Fin 16) bd5 G2 leaf5 ot1 ot2
        Hmat uDist O H encode Y X =
      hashedVolePSIRealJointOfVole (Digest := Fin 16)
        (revSilentVoleRealization bd5 ot1.toBaseOTScheme G2 leaf5 ot2.toBaseOTScheme
          Hmat uDist) O H encode Y X) ∧
    ((hashedVolePSIOneRoundTwoFlightExec (Digest := Fin 16) bd5 G2 leaf5 ot1 ot2
        Hmat uDist O H encode Y X).toOuterMeasure
        {e | e.base.out ≠ X.toFinset ∩ Finset.univ.image Y} ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ e ∈ (hashedVolePSIOneRoundTwoFlightExec (Digest := Fin 16) bd5 G2 leaf5 ot1
        ot2 Hmat uDist O H encode Y X).support,
      X.toFinset ∩ Finset.univ.image Y ⊆ e.base.out) ∧
    ((hashedVolePSIOneRoundTwoFlightExec (Digest := Fin 16) bd5 G2 leaf5 ot1
        witnessFailTwoMsgOT2 Hmat uDist O H encode Y X).toOuterMeasure
        {e | e.base.out ≠ X.toFinset ∩ Finset.univ.image Y} ≤ ((3 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
    ((3 / 4 : ℝ≥0) < 1) ∧
    MPC.TwoPartyNPROMAdvBound
      (hashedVolePSIOneRoundTwoFlightSenderView (Digest := Fin 16) bd5 G2 leaf5 ot1
        ot2 Hmat uDist O H encode)
      (hashedVolePSIFunctionality (K := ZMod 5) (nY := 2)) 1
      (hashedVolePSIFullSenderSim (Digest := Fin 16) O H
        (revSilentVoleFsReceiverSim bd5 (fun _ => pure ()) G2 leaf5
          (fun _ => pure ()) Hmat))
      (fun Y' _ => ∀ P ∈ (ProbComp.eval (encode Y')).support, ∀ b, O.decode P (Y' b) = H (Y' b))
      (fun _ X' _ _ => ((2 * X'.length : ℕ) : ℝ≥0) / Fintype.card (Fin 16)) ∧
    (((2 * X.length : ℕ) : ℝ≥0) / Fintype.card (Fin 16) = (1 / 4 : ℝ≥0) ∧ (1 / 4 : ℝ≥0) < 1) := by
  intro bd5 G2 leaf5 ot1 ot2 Hmat uDist O H encode Y X
  have hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b) := by
    intro P hP b
    simp only [encode, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP
    subst hP
    fin_cases b <;> decide
  have hOT : ∀ {d Msg} (m : Fin d → Bool → Msg) (γ : Fin d → Bool),
      CloseTo
        ((ProbComp.eval ((witnessRecvPrivTwoMsgOT d Msg).toBaseOTScheme.exec m γ)).map
          fun r => (r.senderTranscript, r.chosen))
        ((ProbComp.eval (pure () : ProbComp Unit)).map fun trS => (trS, fun i => m i (γ i)))
        ((0 : ℝ≥0) : ℝ≥0∞) := fun _ _ => by
    simp only [witnessRecvPrivTwoMsgOT, TwoMsgBaseOTScheme.toBaseOTScheme, pmf_norm,
      ENNReal.coe_zero]
    exact CloseTo.refl _
  have hLPN : CloseTo
      ((PMF.uniformOfFintype (Fin 2 → BitString 1)).bind fun α =>
        (ProbComp.eval uDist).map fun uBase => Hmat *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin 2 → ZMod 5)) ((0 : ℝ≥0) : ℝ≥0∞) := by
    simp only [uDist, Hmat, ProbComp.eval_uniform, blockSumMatrix_mulVec_regularSparseVec,
      PMF.bind_const, ENNReal.coe_zero]
    rw [show (fun uBase : Fin 2 → ZMod 5 => uBase) = id from rfl, PMF.map_id]
    exact CloseTo.refl _
  have hPriv := hashedVolePSI_oneRound_twoFlight_receiver_nprom_bound (Digest := Fin 16)
    bd5 G2 leaf5 ot1 ot2 Hmat uDist O H encode
    (fun _ => pure ()) (fun _ => pure ()) hOT hOT hLPN
  refine ⟨by decide,
    hashedVolePSI_oneRound_twoFlight_equiv bd5 G2 leaf5 ot1 ot2 Hmat
      uDist O H encode Y X,
    (hashedVolePSI_oneRound_twoFlight_correct_le (Digest := Fin 16) bd5 G2 leaf5
      ot1 ot2 Hmat uDist O H encode Y X hEnc).trans_eq (congrArg ENNReal.ofNNReal (by
        simp [ot1, ot2, witnessRecvPrivTwoMsgOT, X]
        norm_num)),
    fun _ he => hashedVolePSI_oneRound_twoFlight_no_false_negatives (Digest := Fin 16)
      bd5 G2 leaf5 ot1 ot2 Hmat uDist O H encode rfl rfl Y X hEnc he,
    (hashedVolePSI_oneRound_twoFlight_correct_le (Digest := Fin 16) bd5 G2 leaf5
      ot1 witnessFailTwoMsgOT2 Hmat uDist O H encode Y X hEnc).trans_eq
      (congrArg ENNReal.ofNNReal (by
        simp [ot1, witnessRecvPrivTwoMsgOT, witnessFailTwoMsgOT2, X]
        norm_num)),
    by norm_num,
    by simpa only [mul_zero, add_zero, zero_add] using hPriv,
    ⟨by
      simp [X]
      norm_num, by norm_num⟩⟩

/-- Concrete characteristic-2 witness over `ZMod 2` (`dDelta = 1`, `dPprf = 1`, `t = 2`, `m = 2`,
`Y = ![0, 1]`, `X = [0, 1]`, `Digest = Fin 16`): exercises Forward Silent-VOLE correctness
(`hashedVolePSI_forwardSilentVole_correct_le`, `1 / 4 < 1`) and zero false negatives
(`hashedVolePSI_forwardSilentVole_no_false_negatives`). -/
private example :
    let bd : RingBitDecomp (ZMod 2) 1 := RingBitDecomp.ofZMod (by decide)
    let G1 : PRG.Generator (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) := ⟨id⟩
    let G2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
      ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
    let leaf2 : BitString 1 → ZMod 2 := fun s => if s 0 then 1 else 0
    let ot1 : BaseOTScheme 1 (Fin 2 → ZMod 2) Unit Unit := idealBaseOTScheme 1 () ()
    let ot2 : BaseOTScheme 1 (BitString 1) Unit Unit := idealBaseOTScheme 1 () ()
    let Hmat := blockSumMatrix (ZMod 2) 2 1
    let uDist : ProbComp (Fin 2 → ZMod 2) := ProbComp.uniform (Fin 2 → ZMod 2)
    let O : LinearOKVS (ZMod 2) (ZMod 2) 2 := vandermondeOKVS (ZMod 2) 2
    let H : ZMod 2 → ZMod 2 := id
    let encode : (Fin 2 → ZMod 2) → ProbComp (Fin 2 → ZMod 2) := fun _ => pure ![0, 1]
    let Y : Fin 2 → ZMod 2 := ![0, 1]
    let X : List (ZMod 2) := [0, 1]
    ((hashedVolePSIRealJointOfVole (Digest := Fin 16)
        (silentVoleRealization bd G1 ot1 G2 leaf2 ot2 Hmat uDist) O H encode Y X).toOuterMeasure
        {e | e.base.out ≠ X.toFinset ∩ Finset.univ.image Y} ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
    ((1 / 4 : ℝ≥0) < 1) ∧
    (∀ e ∈ (hashedVolePSIRealJointOfVole (Digest := Fin 16)
        (silentVoleRealization bd G1 ot1 G2 leaf2 ot2 Hmat uDist) O H encode Y X).support,
      X.toFinset ∩ Finset.univ.image Y ⊆ e.base.out) := by
  intro bd G1 G2 leaf2 ot1 ot2 Hmat uDist O H encode Y X
  have hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b) := by
    intro P hP b
    simp only [encode, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP
    subst hP
    fin_cases b <;> decide
  exact ⟨(hashedVolePSI_forwardSilentVole_correct_le (Digest := Fin 16) bd G1 ot1 G2 leaf2 ot2
      Hmat uDist O H encode Y X hEnc).trans_eq (congrArg ENNReal.ofNNReal (by
        simp [ot1, ot2, idealBaseOTScheme, X]
        norm_num)),
    by norm_num,
    fun _ he => hashedVolePSI_forwardSilentVole_no_false_negatives (Digest := Fin 16) bd G1 ot1
      G2 leaf2 ot2 Hmat uDist O H encode Y X rfl rfl hEnc he⟩

end Witness

end Cslib.Crypto.Protocols.VOLE.PSI
