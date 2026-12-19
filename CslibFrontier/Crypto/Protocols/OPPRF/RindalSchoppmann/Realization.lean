/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann
public import CslibFrontier.Crypto.Protocols.VOLE.Realization
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Algebra.Field.ZMod -- shake: keep

/-!
# Generic `VOLERealization` and `F_sVOLE` Composition for Two-Stage RS-OPPRF

Composes the two-stage Rindal–Schoppmann VOLE-based OPPRF
(`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann`, motivated by [RindalSchoppmann2021] and
[GarimellaPinkasRosulekTrieuYanai2021]) with an arbitrary transcript-emitting VOLE realization
`V : VOLERealization F mBase TrS TrR` and the ideal silent-VOLE (`F_sVOLE`) dealers
`fsVoleCorruptReceiverIdeal` and `fsVoleCorruptSenderIdeal` from
`CslibFrontier.Crypto.Protocols.VOLE.Realization` ([BoyleCouteauGilboaIshaiKohlScholl2019];
[BoyleCGIKS2019]). This is an original formalization composing the library's existing RS-OPPRF and
VOLE realization interfaces; no correspondence to a numbered theorem of the cited papers is
claimed.

Party-role alignment follows `Cslib.Crypto.Protocols.VOLE.VOLECorrelation` (`w i = u i * Δ + v i`):

* **OPPRF sender (party 0) = VOLE receiver** (holds `sIn`, VOLE key and tags `(Δ, w)`, and VOLE
  receiver transcript `TrR`): marginal corrupt-sender (receiver-privacy) NPROM security composes
  against `fsVoleCorruptReceiverIdeal F simR` and `fsVoleCorruptReceiverAdvantage V simR` over any
  finite commutative ring `[CommRing F]`, using the exact one-time-pad hiding law
  `fsVoleCorruptReceiverIdeal_otp_mask`.
* **OPPRF receiver (party 1) = VOLE sender** (holds `rIn`, VOLE vectors `(u, v)`, and VOLE sender
  transcript `TrS`): full joint corrupt-receiver (sender-privacy) PROM security composes against
  `fsVoleCorruptSenderIdeal F simS` and `fsVoleCorruptSenderAdvantage V simS` over any finite field
  `[Field F]`. Because `rsOpprf_realReceiver_ofVole_closeTo_clean` and
  `rsOpprf_cleanHybridOfVole_fixedUV_closeTo_sim` average only over the uniform global key `Δ` for
  arbitrary fixed `(u, v)`, there is **zero marginal-`v` uniformity penalty**.

For any VOLE realization `V` with correlation-validity failure probability
`badProb := (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid}`, statistical TV output
correctness holds within `badProb + rsOpprfCorrectBound C baseOkvs progOkvs` over any
`[CommRing F]` (`rsOpprfOfVoleCore_correct_closeTo`, `rsOpprf_correct_closeTo_of_vole`).

## Scope and limitations

* **Statistical `VOLERealization` composition premise (`hV`):** The generic composition lifts
  `rsOpprf_of_vole_sender_marginal_privacy_nprom_bound` and
  `rsOpprf_of_vole_receiver_privacy_prom_bound` quantify over arbitrary `ProbComp Bool`
  distinguishers `D'` in `hV`, so statistical or information-theoretic VOLE realizations discharge
  `hV` directly. Instantiating `hV` with a computationally secure PPT VOLE protocol (such as
  Silent-VOLE / PCG) requires an `IsOraclePPT` random-oracle distinguisher layer and
  complexity-preserving reduction certificates (tracked under #5293 and #13167).
* **Algebraic requirements and assumptions:** Output correctness and corrupt-sender marginal NPROM
  security hold over any finite commutative ring `[CommRing F]`; corrupt-receiver joint PROM
  security requires a finite field `[Field F]`. No new computational hardness assumptions are
  introduced.
* **Inherited OPPRF boundaries:** Marginal view simulation for corrupt sender (party 0), fixed
  injective inputs `(sIn.keys, rIn)`, empty initial lazy-RO cache, uncertified explicit simulators,
  and omitted deterministic RO-recomputable fields are inherited from
  `CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Basic`, augmented here with the declared
  VOLE transcript fields `TrR` and `TrS`.

## Main definitions

* `Cslib.Crypto.Protocols.OPPRF.RsOpprfFullSenderView`,
  `Cslib.Crypto.Protocols.OPPRF.RsOpprfFullReceiverView`,
  `Cslib.Crypto.Protocols.OPPRF.RsOpprfRealizationExec`: transcript-preserving corrupted party
  views and realization-parameterized execution record.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprfOfVoleCore`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfRealJointOfVole`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfRealOutputsOfVole`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfRealSenderViewOfVole`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfRealReceiverOfVole`: fixed-VOLE core and concrete
  `VOLERealization` protocol executions.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprfFsReceiverDealerSenderView`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfFsSenderDealerRealReceiver`: ideal `F_sVOLE`-dealer hybrid
  executions.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprfFullSimSender`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfFullSimReceiver`: explicit transcript-preserving NPROM and
  PROM simulators.

## Main results

* `Cslib.Crypto.Protocols.OPPRF.rsOpprfOfVoleCore_correct_closeTo`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprf_correct_closeTo_of_vole`: pure statistical TV output
  correctness for any valid correlation and any `VOLERealization` over `[CommRing F]`.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprf_fsVoleReceiver_marginal_privacy_nprom_bound`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprf_fsVoleSender_privacy_prom_bound`: exact
  `F_sVOLE`-ideal-dealer marginal NPROM and joint PROM security bounds.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprf_of_vole_sender_marginal_privacy_nprom_bound`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprf_of_vole_receiver_privacy_prom_bound`: generic statistical
  `VOLERealization` composition lifts.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021]
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019]
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019]
-/

public section

namespace Cslib.Crypto.Protocols.OPPRF

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE
open Cslib.Crypto.Protocols.VOLE.PSI Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Realization-parameterized protocol, transcript views, and explicit simulators -/

section Definitions

/-- Corrupted sender (party 0) view in two-stage RS-OPPRF instantiated over a concrete VOLE
realization, pairing `RsOpprfSenderView` with the VOLE receiver transcript `TrR`. -/
@[ext]
structure RsOpprfFullSenderView (K F SeedBase SeedProg TrR : Type)
    (C nS mBase mProg : ℕ) where
  /-- Base ideal-VOLE sender view `(sIn, (Δ, w), seedBase, seedProg, maskedBase, cosetMask)`. -/
  base : RsOpprfSenderView K F SeedBase SeedProg C nS mBase mProg
  /-- Declared VOLE receiver transcript observed by the OPPRF sender. -/
  voleTranscript : TrR

/-- Corrupted receiver (party 1) view in two-stage RS-OPPRF instantiated over a concrete VOLE
realization, pairing `RsOpprfReceiverView` with the VOLE sender transcript `TrS`. -/
@[ext]
structure RsOpprfFullReceiverView (K F SeedBase SeedProg TrS : Type)
    (C nR mBase mProg : ℕ) where
  /-- Base ideal-VOLE receiver view `(rIn, (u, v), seedBase, seedProg, progTable)`. -/
  base : RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg
  /-- Declared VOLE sender transcript observed by the OPPRF receiver. -/
  voleTranscript : TrS

/-- Outcome of one joint execution of two-stage RS-OPPRF instantiated over a transcript-emitting
VOLE realization. -/
@[ext]
structure RsOpprfRealizationExec (F SeedBase SeedProg TrS TrR : Type)
    (C nR mBase mProg : ℕ) where
  /-- Base RS-OPPRF execution outcome. -/
  base : RsOpprfExec F SeedBase SeedProg C nR mBase mProg
  /-- Declared VOLE sender transcript (held by the OPPRF receiver, party 1). -/
  senderTranscript : TrS
  /-- Declared VOLE receiver transcript (held by the OPPRF sender, party 0). -/
  receiverTranscript : TrR

/-- Core lazy-RO execution of two-stage RS-OPPRF conditioned on a fixed VOLE correlation `c`:
samples `(seedBase, seedProg)` from the OKVS seed distributions and runs `rsOpprfCoreProg`. -/
@[expose] noncomputable def rsOpprfOfVoleCore {K F SeedBase SeedProg : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (c : VOLECorrelation F mBase) :
    PMF (RsOpprfExec F SeedBase SeedProg C nR mBase mProg ×
      List (RsOpprfQuery K F × F)) :=
  baseOkvs.seedDist.bind fun seedBase =>
    progOkvs.seedDist.bind fun seedProg =>
      ProbOracleComp.runWith
        (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
        (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn c seedBase seedProg) []

/-- Joint real execution of two-stage RS-OPPRF over an arbitrary `VOLERealization V`. -/
@[expose] noncomputable def rsOpprfRealJointOfVole {K F SeedBase SeedProg TrS TrR : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (V : VOLERealization F mBase TrS TrR)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF (RsOpprfRealizationExec F SeedBase SeedProg TrS TrR C nR mBase mProg ×
      List (RsOpprfQuery K F × F)) :=
  (ProbComp.eval V.exec).bind fun out =>
    (rsOpprfOfVoleCore C baseOkvs progOkvs sIn rIn out.corr).map fun ⟨exec, cache⟩ =>
      (⟨exec, out.senderTranscript, out.receiverTranscript⟩, cache)

/-- Real receiver output distribution `(PUnit.unit, outR)` over a concrete `VOLERealization V`. -/
@[expose] noncomputable def rsOpprfRealOutputsOfVole {K F SeedBase SeedProg TrS TrR : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (V : VOLERealization F mBase TrS TrR)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF (PUnit.{1} × (Fin nR → Fin C → F)) :=
  (rsOpprfRealJointOfVole C V baseOkvs progOkvs sIn rIn).map fun ⟨r, _⟩ =>
    (PUnit.unit, r.base.outR)

/-- Real marginal `(fullSenderView, cache)` distribution for corrupt sender (party 0) over a
concrete `VOLERealization V`, preserving `receiverTranscript : TrR`. -/
@[expose] noncomputable def rsOpprfRealSenderViewOfVole {K F SeedBase SeedProg TrS TrR : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (V : VOLERealization F mBase TrS TrR)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF (RsOpprfFullSenderView K F SeedBase SeedProg TrR C nS mBase mProg ×
      List (RsOpprfQuery K F × F)) :=
  (rsOpprfRealJointOfVole C V baseOkvs progOkvs sIn rIn).map fun ⟨r, cache⟩ =>
    (⟨⟨sIn, r.base.vole.receiverView, r.base.seedBase, r.base.seedProg, r.base.maskedBase,
      r.base.cosetMask⟩, r.receiverTranscript⟩, cache)

/-- Real joint `((fullReceiverView, (PUnit.unit, outR)), cache)` distribution for corrupt receiver
(party 1) over a concrete `VOLERealization V`, preserving `senderTranscript : TrS`. -/
@[expose] noncomputable def rsOpprfRealReceiverOfVole {K F SeedBase SeedProg TrS TrR : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (V : VOLERealization F mBase TrS TrR)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF ((RsOpprfFullReceiverView K F SeedBase SeedProg TrS C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F))) ×
      List (RsOpprfQuery K F × F)) :=
  (rsOpprfRealJointOfVole C V baseOkvs progOkvs sIn rIn).map fun ⟨r, cache⟩ =>
    ((⟨⟨rIn, r.base.vole.senderView, r.base.seedBase, r.base.seedProg, r.base.progTable⟩,
      r.senderTranscript⟩, (PUnit.unit, r.base.outR)), cache)

/-- Hybrid corrupt-sender (party 0) marginal view distribution using the ideal `F_sVOLE`
corrupted-receiver dealer `fsVoleCorruptReceiverIdeal F simR`. -/
@[expose] noncomputable def rsOpprfFsReceiverDealerSenderView
    {K F SeedBase SeedProg TrR : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR))
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF (RsOpprfFullSenderView K F SeedBase SeedProg TrR C nS mBase mProg ×
      List (RsOpprfQuery K F × F)) :=
  (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)).bind fun ⟨c, trR⟩ =>
    (rsOpprfOfVoleCore C baseOkvs progOkvs sIn rIn c).map fun ⟨exec, cache⟩ =>
      (⟨⟨sIn, exec.vole.receiverView, exec.seedBase, exec.seedProg, exec.maskedBase,
        exec.cosetMask⟩, trR⟩, cache)

/-- Hybrid corrupt-receiver (party 1) joint view-output-cache distribution using the ideal
`F_sVOLE` corrupted-sender dealer `fsVoleCorruptSenderIdeal F simS`. -/
@[expose] noncomputable def rsOpprfFsSenderDealerRealReceiver
    {K F SeedBase SeedProg TrS : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (simS : ProbComp (VOLESenderSimOut F mBase TrS))
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF ((RsOpprfFullReceiverView K F SeedBase SeedProg TrS C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F))) ×
      List (RsOpprfQuery K F × F)) :=
  (ProbComp.eval (fsVoleCorruptSenderIdeal F simS)).bind fun ⟨c, trS⟩ =>
    (rsOpprfOfVoleCore C baseOkvs progOkvs sIn rIn c).map fun ⟨exec, cache⟩ =>
      ((⟨⟨rIn, exec.vole.senderView, exec.seedBase, exec.seedProg, exec.progTable⟩, trS⟩,
        (PUnit.unit, exec.outR)), cache)

/-- Explicit 0-query transcript-preserving NPROM marginal view simulator for corrupt sender
(party 0): samples uniform `delta`, runs `simR delta` to obtain `(w, trR)`, samples OKVS seeds, a
uniform masked Stage-1 commitment, and a uniform Stage-2 coset mask. -/
@[expose] noncomputable def rsOpprfFullSimSender {K F SeedBase SeedProg TrR : Type}
    [Fintype F] [Nonempty F] (C nS mBase mProg : ℕ)
    (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR))
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg) :
    MPC.NPROMSimulator (RsOpprfSenderInput K F C nS) PUnit PUnit
      (RsOpprfFullSenderView K F SeedBase SeedProg TrR C nS mBase mProg)
      (RsOpprfQuery K F) F where
  sim sIn _ _ := ProbOracleComp.sample do
    let delta ← ProbComp.uniform F
    let out ← simR delta
    let seedBase ← baseSeedComp
    let seedProg ← progSeedComp
    let maskedBase ← ProbComp.uniform (Fin mBase → F)
    let cosetMask ← ProbComp.uniform (Fin C → Fin mProg → F)
    return ⟨⟨sIn, (delta, out.w), seedBase, seedProg, some maskedBase, cosetMask⟩,
      out.transcript⟩

/-- Explicit 0-query transcript-preserving non-adaptive PROM simulator for corrupt receiver
(party 1): runs `simS` to obtain `(u, v, trS)`, samples OKVS seeds, `T`, and `oprfR`, and programs
the receiver patch with `out.v`. -/
@[expose] noncomputable def rsOpprfFullSimReceiver {K F SeedBase SeedProg TrS : Type}
    [Ring F] [Fintype F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (simS : ProbComp (VOLESenderSimOut F mBase TrS))
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg) :
    MPC.PROMSimulator (Fin nR → K) (Fin nR → Fin C → F) PUnit
      (RsOpprfFullReceiverView K F SeedBase SeedProg TrS C nR mBase mProg)
      (RsOpprfQuery K F) F where
  sim rIn outR _ := ProbOracleComp.sample do
    let out ← simS
    let seedBase ← baseSeedComp
    let seedProg ← progSeedComp
    let T ← ProbComp.uniform (Fin C → Fin mProg → F)
    let oprfR ← ProbComp.uniform (Fin nR → F)
    let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR out.v seedBase seedProg T oprfR
    return (⟨⟨rIn, (out.u, out.v), seedBase, seedProg, some T⟩, out.transcript⟩, patch)

end Definitions

/-! ### 2. Pure statistical TV correctness for arbitrary `VOLERealization` -/

section Correctness

variable {K F SeedBase SeedProg : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  {C nS nR mBase mProg : ℕ}

/-- **Core statistical TV correctness for any valid VOLE correlation:** whenever `c.Valid` holds and
`sIn.keys`, `rIn` are injective, `rsOpprfOfVoleCore` produces outputs within `rsOpprfCorrectBound`
of `rsOpprfFunctionality` over any finite commutative ring `F`. -/
theorem rsOpprfOfVoleCore_correct_closeTo
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    {c : VOLECorrelation F mBase} (hc : c.Valid) :
    CloseTo
      ((rsOpprfOfVoleCore C baseOkvs progOkvs sIn rIn c).map fun ⟨exec, _⟩ =>
        (PUnit.unit, exec.outR))
      ((ProbComp.eval (rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁))
      (rsOpprfCorrectBound C baseOkvs progOkvs) := by
  have hceq : c = voleSample c.u c.v c.delta := VOLECorrelation.ext rfl rfl rfl (funext hc)
  have hclean := (rsOpprf_realReceiver_ofVole_closeTo_clean baseOkvs progOkvs sIn rIn hsInj hrInj
    c.u c.v c.delta).map fun ⟨⟨_, out⟩, _⟩ => out
  have hlhs :
      ((baseOkvs.seedDist.bind fun seedBase =>
          progOkvs.seedDist.bind fun seedProg =>
            (ProbOracleComp.runWith
              (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
              (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn (voleSample c.u c.v c.delta)
                seedBase seedProg) []).map fun r =>
              ((RsOpprfReceiverView.mk rIn r.1.vole.senderView r.1.seedBase r.1.seedProg
                r.1.progTable, (PUnit.unit, r.1.outR)), RandomOracle.ofList r.2)).map
        fun ⟨⟨_, out⟩, _⟩ => out) =
      (rsOpprfOfVoleCore C baseOkvs progOkvs sIn rIn c).map fun ⟨exec, _⟩ =>
        (PUnit.unit, exec.outR) := by
    rw [hceq]
    simp only [rsOpprfOfVoleCore, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  have hrhs :
      ((rsOpprfCleanHybridOfVole baseOkvs progOkvs sIn rIn c.u c.v c.delta).map
        fun ⟨⟨_, out⟩, _⟩ => out) =
      (ProbComp.eval (rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁) := by
    simp only [rsOpprfCleanHybridOfVole, rsOpprfCleanHybridPoint, rsOpprfFunctionality,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.map_comp,
      PMF.pure_map, Function.comp_def, PMF.bind_const]
    rw [← PMF.bind_pure_comp]
    rfl
  rwa [hlhs, hrhs] at hclean

/-- **Statistical TV output correctness for an arbitrary VOLE realization:** for any
`V : VOLERealization F mBase TrS TrR` with correlation-validity failure probability `badProb`,
`rsOpprfRealOutputsOfVole` is `(badProb + rsOpprfCorrectBound C baseOkvs progOkvs)`-close in total
variation to `rsOpprfFunctionality` over any finite commutative ring `F`. -/
theorem rsOpprf_correct_closeTo_of_vole {TrS TrR : Type}
    (V : VOLERealization F mBase TrS TrR)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    let badProb := (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid}
    CloseTo
      (rsOpprfRealOutputsOfVole C V baseOkvs progOkvs sIn rIn)
      ((ProbComp.eval (rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁))
      (badProb + rsOpprfCorrectBound C baseOkvs progOkvs) := by
  intro badProb
  have hlhs : rsOpprfRealOutputsOfVole C V baseOkvs progOkvs sIn rIn =
      (ProbComp.eval V.exec).bind fun out =>
        (rsOpprfOfVoleCore C baseOkvs progOkvs sIn rIn out.corr).map fun ⟨exec, _⟩ =>
          (PUnit.unit, exec.outR) := by
    simp only [rsOpprfRealOutputsOfVole, rsOpprfRealJointOfVole, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  have hrhs :
      ((ProbComp.eval (rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁)) =
      (ProbComp.eval V.exec).bind fun _ =>
        (ProbComp.eval (rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁) :=
    (PMF.bind_const _ _).symm
  rw [hlhs, hrhs]
  exact CloseTo.bind_of_bad (ProbComp.eval V.exec) {out | ¬ out.corr.Valid} fun out _ hgood =>
    rsOpprfOfVoleCore_correct_closeTo baseOkvs progOkvs sIn rIn hsInj hrInj (not_not.mp hgood)

end Correctness

/-! ### 3. Exact `F_sVOLE`-ideal-dealer security -/

section FsVoleReceiverPrivacy

variable {K F SeedBase SeedProg : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  {C nS nR mBase mProg : ℕ}

/-- **Exact `F_sVOLE`-ideal-dealer marginal NPROM receiver privacy (corrupt OPPRF sender = corrupt
VOLE receiver, party 0):** over any finite commutative ring `F`, for injective `rIn` and any
distinguisher `D`, `rsOpprfFullSimSender` simulates `rsOpprfFsReceiverDealerSenderView` within
`(min baseOkvs.failBound 1).toNNReal` (independent of `qD`). -/
theorem rsOpprf_fsVoleReceiver_marginal_privacy_nprom_bound {TrR : Type}
    (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR))
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (hrInj : Function.Injective rIn) :
    Game.OracleAdvBound
      (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
      (ProbOracleComp.runWith (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
        ((rsOpprfFullSimSender C nS mBase mProg simR baseSeedComp progSeedComp).sim
          sIn PUnit.unit PUnit.unit) [])
      (rsOpprfFsReceiverDealerSenderView C simR baseOkvs progOkvs sIn rIn)
      (fun _ _ => (min baseOkvs.failBound 1).toNNReal) := by
  intro qD D _
  let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
  let hReal (b : Bool) :=
    (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)).bind fun ⟨c, trR⟩ =>
      baseOkvs.seedDist.bind fun seedBase => progOkvs.seedDist.bind fun seedProg =>
        (ProbOracleComp.runWith (Cslib.memoize dist)
          (rsOpprfSenderRunProg (mProg := mProg) baseOkvs sIn rIn c seedBase seedProg b) []).map
          fun ⟨v, cache⟩ => (RsOpprfFullSenderView.mk v trR, cache)
  have hreal_eq : rsOpprfFsReceiverDealerSenderView C simR baseOkvs progOkvs sIn rIn =
      hReal true := by
    simp only [rsOpprfFsReceiverDealerSenderView, rsOpprfOfVoleCore, hReal, rsOpprfCoreProg,
      rsOpprfStage2Prog, rsOpprfSenderRunProg, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm, ↓reduceIte]
    rfl
  have hclose : CloseTo (hReal true) (hReal false) baseOkvs.failBound := by
    simp only [hReal]
    rw [PMF.bind_comm (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)) baseOkvs.seedDist,
      PMF.bind_comm (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)) baseOkvs.seedDist,
      ← add_zero baseOkvs.failBound]
    refine baseOkvs.closeTo_seedDist_bind_le_failBound rIn hrInj _ _ 0 fun seedBase hok => ?_
    peel_binds p seedProg
    rcases p with ⟨c, trR⟩
    convert CloseTo.refl _ using 1
    refine congrArg (PMF.map _) ?_
    simp only [rsOpprfSenderRunProg, rsOpprfStage1Prog, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨hsR, _⟩ _ => ?_
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp
      ((baseOkvs.detEncode_isSome_indep seedBase rIn fun j => hsR.getD j.val 0).mpr hok)
    simp only [hP, Option.map_some, Option.getD_some, ↓reduceIte, Bool.false_eq_true]
  have hsim : Game.runOracleDistinguisher (Cslib.memoize dist) (hReal false) D =
      Game.runOracleDistinguisher (Cslib.memoize dist)
        (ProbOracleComp.runWith (Cslib.memoize dist)
          ((rsOpprfFullSimSender C nS mBase mProg simR baseSeedComp progSeedComp).sim
            sIn PUnit.unit PUnit.unit) []) D := by
    simp only [Game.runOracleDistinguisher, hReal, pmf_norm, Function.comp_def]
    refine (congrArg (PMF.bind (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)))
      (funext fun p => congrArg (PMF.bind baseOkvs.seedDist) (funext fun sb =>
        congrArg (PMF.bind progOkvs.seedDist) (funext fun sp =>
          runWith_memoize_rsOpprfSenderRunProg_false_eq dist baseOkvs sIn rIn p.1 sb sp
            (fun v => D ⟨v, p.2⟩))))).trans ?_
    simp only [rsOpprfFullSimSender, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
      hbaseSeed, hprogSeed, pmf_norm]
    pmf_swap with seedBase seedProg
    rw [PMF.bind_comm (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR))]
    have hotp (b : List F × List (RsOpprfQuery K F × F)) :=
      congrArg (·.bind fun ⟨rv, trR, mask⟩ =>
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cosetMask =>
          (ProbOracleComp.runWith (Cslib.memoize dist)
            (D ⟨⟨sIn, rv, seedBase, seedProg, some mask, cosetMask⟩, trR⟩) b.2).map Prod.fst)
        (fsVoleCorruptReceiverIdeal_otp_mask simR
          ((baseOkvs.detEncode seedBase rIn fun j => b.1.getD j.val 0).getD 0))
    simp only [PMF.bind_map, Function.comp_def, pmf_norm] at hotp
    simp_rw [voleReceiverMessage, hotp]
    pmf_swap with delta out mask cosetMask
    exact RandomOracle.runWith_memoize_discard_prog dist _ _ []
  rw [Game.oracleDistAdvantage, hreal_eq, ← hsim]
  exact Game.advantage_le_min_one_toNNReal (CloseTo.bind_left hclose.symm (fun r =>
    (ProbOracleComp.runWith (Cslib.memoize dist) (D r.1) r.2).map Prod.fst))

end FsVoleReceiverPrivacy

section FsVoleSenderPrivacy

variable {K F SeedBase SeedProg : Type} [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
  {C nS nR mBase mProg : ℕ}

/-- **Exact `F_sVOLE`-ideal-dealer joint PROM sender privacy (corrupt OPPRF receiver = corrupt VOLE
sender, party 1):** over any finite field `F`, for injective `sIn.keys` and `rIn` and any
`qD`-query-bounded distinguisher `D`, `rsOpprfFullSimReceiver` achieves concrete PROM advantage at
most `rsOpprfReceiverBound C baseOkvs progOkvs qD` with zero marginal-`v` uniformity penalty. -/
theorem rsOpprf_fsVoleSender_privacy_prom_bound {TrS : Type}
    (simS : ProbComp (VOLESenderSimOut F mBase TrS))
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist) :
    MPC.TwoPartyPROMAdvBound
      (fun sIn rIn => rsOpprfFsSenderDealerRealReceiver C simS baseOkvs progOkvs sIn rIn)
      (rsOpprfFunctionality C nS nR) 1
      (rsOpprfFullSimReceiver C simS baseOkvs progOkvs baseSeedComp progSeedComp)
      (fun sIn rIn => Function.Injective sIn.keys ∧ Function.Injective rIn)
      (fun _ _ qD _ => rsOpprfReceiverBound C baseOkvs progOkvs qD) := by
  intro sIn rIn ⟨hsInj, hrInj⟩ qD D hD
  let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
  let D' : TrS → (RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
      (PUnit.{1} × (Fin nR → Fin C → F))) →
      ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool :=
    fun trS ⟨v, out⟩ => D (⟨v, trS⟩, out)
  dsimp only
  rw [Game.oracleDistAdvantage]
  refine (Game.advantage_le_min_one_toNNReal (CloseTo.symm ?_)).trans
    (rsOpprf_correctBound_add_sim_le_receiverBound baseOkvs progOkvs qD)
  have hgoal :
      CloseTo
        ((ProbComp.eval simS).bind fun out =>
          (PMF.uniformOfFintype F).bind fun delta =>
            (baseOkvs.seedDist.bind fun seedBase =>
              progOkvs.seedDist.bind fun seedProg =>
                (ProbOracleComp.runWith (Cslib.memoize dist)
                  (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn (voleSample out.u out.v delta)
                    seedBase seedProg) []).map fun r =>
                  ((⟨rIn, r.1.vole.senderView, r.1.seedBase, r.1.seedProg, r.1.progTable⟩,
                    (PUnit.unit, r.1.outR)), RandomOracle.ofList r.2)).bind fun r =>
              (ProbOracleComp.runWith (RandomOracle.answer dist) (D' out.transcript r.1) r.2).map
                Prod.fst)
        ((ProbComp.eval simS).bind fun out =>
          baseOkvs.seedDist.bind fun seedBase =>
            progOkvs.seedDist.bind fun seedProg =>
              (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
                (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
                  (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun fresh =>
                    let outR := rsOpprfIdealOut sIn rIn fresh
                    let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR out.v seedBase
                      seedProg T oprfR
                    (ProbOracleComp.runWith (RandomOracle.answer dist)
                      (D' out.transcript (⟨rIn, (out.u, out.v), seedBase, seedProg, some T⟩,
                        (PUnit.unit, outR)))
                      (RandomOracle.ofList patch)).map Prod.fst)
        (rsOpprfCorrectBound C baseOkvs progOkvs +
          (((nS + qD + if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F)) := by
    peel_binds out
    game_trans using [
      (by
        peel_binds delta
        exact CloseTo.bind_left
          (rsOpprf_realReceiver_ofVole_closeTo_clean baseOkvs progOkvs sIn rIn hsInj hrInj
            out.u out.v delta) _),
      rsOpprf_cleanHybridOfVole_fixedUV_closeTo_sim baseOkvs progOkvs sIn rIn hsInj hrInj
        out.u out.v (D' out.transcript) fun _ => hD _]
  convert hgoal using 1
  · simp only [Game.runOracleDistinguisher, rsOpprfFsSenderDealerRealReceiver, rsOpprfOfVoleCore,
      fsVoleCorruptSenderIdeal, ProbComp.eval_uniform, D', pmf_norm, Function.comp_def]
    simp_rw [RandomOracle.runWith_memoize_map_fst_eq_answer
      (fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)]
    rfl
  · simp only [Game.runOracleDistinguisher, MPC.twoPartyIdealPROM, rsOpprfFunctionality,
      rsOpprfFullSimReceiver, MPC.twoPartyTuple_one, Fin.isValue, ProbComp.eval_uniform,
      ProbOracleComp.runWith_sample, hbaseSeed, hprogSeed, D', pmf_norm, List.nil_append]
    simp_rw [RandomOracle.runWith_memoize_map_fst_eq_answer
      (fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)]
    pmf_swap

end FsVoleSenderPrivacy

/-! ### 4. Generic statistical `VOLERealization` composition lifts -/

section VoleRealizationLifts

private noncomputable def rsOpprfVoleDistTail {K F SeedBase SeedProg Tr View : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (proj : RsOpprfExec F SeedBase SeedProg C nR mBase mProg → Tr → View)
    (D : View → ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool) :
    VOLECorrelation F mBase × Tr → ProbComp Bool := fun ⟨c, tr⟩ => do
  let memo := Cslib.memoize fun _ : RsOpprfQuery K F => ProbComp.uniform F
  let seedBase ← baseSeedComp
  let seedProg ← progSeedComp
  let ⟨exec, cache⟩ ←
    ((rsOpprfCoreProg C baseOkvs progOkvs sIn rIn c seedBase seedProg).runState memo).run []
  let ⟨b, _⟩ ← ((D (proj exec tr)).runState memo).run cache
  return b

private theorem eval_rsOpprfVoleDistTail {α K F SeedBase SeedProg Tr View : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (proj : RsOpprfExec F SeedBase SeedProg C nR mBase mProg → Tr → View)
    (D : View → ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool)
    (μ : ProbComp α) (f : α → VOLECorrelation F mBase × Tr) :
    ProbComp.eval (μ >>= fun a =>
        rsOpprfVoleDistTail C baseOkvs progOkvs baseSeedComp progSeedComp sIn rIn proj D (f a)) =
      Game.runOracleDistinguisher
        (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
        ((ProbComp.eval μ).bind fun a =>
          let ⟨c, tr⟩ := f a
          (rsOpprfOfVoleCore C baseOkvs progOkvs sIn rIn c).map fun ⟨exec, cache⟩ =>
            (proj exec tr, cache)) D := by
  simp only [rsOpprfVoleDistTail, rsOpprfOfVoleCore, Game.runOracleDistinguisher, pmf_norm,
    ProbOracleComp.eval_runState, ProbComp.eval_memoize, ProbComp.eval_uniform, hbaseSeed,
    hprogSeed, Function.comp_def, PMF.map]

/-- **Statistical (all-distinguisher) corrupt-sender (receiver-privacy) marginal NPROM composition
for any `VOLERealization`:** over any finite commutative ring `F`, replacing ideal `F_sVOLE` with
any `V : VOLERealization F mBase TrS TrR` whose `fsVoleCorruptReceiverAdvantage` against `simR` is
at most `εV` for all `ProbComp Bool` distinguishers yields concrete marginal NPROM distinguishing
advantage at most `εV + (min baseOkvs.failBound 1).toNNReal`. -/
theorem rsOpprf_of_vole_sender_marginal_privacy_nprom_bound
    {K F SeedBase SeedProg TrS TrR : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] {C nS nR mBase mProg : ℕ}
    (V : VOLERealization F mBase TrS TrR)
    (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR)) {εV : ℝ≥0}
    (hV : ∀ D', fsVoleCorruptReceiverAdvantage V simR D' ≤ εV)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (hrInj : Function.Injective rIn) :
    Game.OracleAdvBound
      (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
      (ProbOracleComp.runWith (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
        ((rsOpprfFullSimSender C nS mBase mProg simR baseSeedComp progSeedComp).sim
          sIn PUnit.unit PUnit.unit) [])
      (rsOpprfRealSenderViewOfVole C V baseOkvs progOkvs sIn rIn)
      (fun _ _ => εV + (min baseOkvs.failBound 1).toNNReal) := by
  intro qD D hD
  let proj : RsOpprfExec F SeedBase SeedProg C nR mBase mProg → TrR →
      RsOpprfFullSenderView K F SeedBase SeedProg TrR C nS mBase mProg :=
    fun exec trR => ⟨⟨sIn, exec.vole.receiverView, exec.seedBase, exec.seedProg, exec.maskedBase,
      exec.cosetMask⟩, trR⟩
  let exp := rsOpprfVoleDistTail C baseOkvs progOkvs baseSeedComp progSeedComp sIn rIn proj D
  rw [Game.oracleDistAdvantage, Game.advantage_comm]
  simpa only [exp, eval_rsOpprfVoleDistTail C baseOkvs progOkvs baseSeedComp progSeedComp hbaseSeed
      hprogSeed sIn rIn proj D V.exec (fun o => (o.corr, o.receiverTranscript)),
    rsOpprfRealSenderViewOfVole, rsOpprfRealJointOfVole, PMF.map_bind, PMF.map_comp,
    Function.comp_def, proj] using
    (fsVoleHybrid_corruptReceiver_le V simR exp _).trans (add_le_add (hV exp) (by
      rw [show (fsVoleCorruptReceiverIdeal F simR >>= exp).eval = _ from
          eval_rsOpprfVoleDistTail C baseOkvs progOkvs baseSeedComp progSeedComp hbaseSeed
            hprogSeed sIn rIn proj D (fsVoleCorruptReceiverIdeal F simR) id,
        Game.advantage_comm]
      exact rsOpprf_fsVoleReceiver_marginal_privacy_nprom_bound simR baseOkvs progOkvs
        baseSeedComp progSeedComp hbaseSeed hprogSeed sIn rIn hrInj qD D hD))

/-- **Statistical (all-distinguisher) corrupt-receiver (sender-privacy) joint PROM composition for
any `VOLERealization`:** over any finite field `F`, replacing ideal `F_sVOLE` with any
`V : VOLERealization F mBase TrS TrR` whose `fsVoleCorruptSenderAdvantage` against `simS` is at
most `εV` for all `ProbComp Bool` distinguishers yields concrete PROM distinguishing advantage at
most `εV + rsOpprfReceiverBound C baseOkvs progOkvs qD` (with zero marginal-`v` uniformity
penalty). -/
theorem rsOpprf_of_vole_receiver_privacy_prom_bound
    {K F SeedBase SeedProg TrS TrR : Type}
    [DecidableEq K] [Field F] [Fintype F] [DecidableEq F] {C nS nR mBase mProg : ℕ}
    (V : VOLERealization F mBase TrS TrR)
    (simS : ProbComp (VOLESenderSimOut F mBase TrS)) {εV : ℝ≥0}
    (hV : ∀ D', fsVoleCorruptSenderAdvantage V simS D' ≤ εV)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist) :
    MPC.TwoPartyPROMAdvBound
      (fun sIn rIn => rsOpprfRealReceiverOfVole C V baseOkvs progOkvs sIn rIn)
      (rsOpprfFunctionality C nS nR) 1
      (rsOpprfFullSimReceiver C simS baseOkvs progOkvs baseSeedComp progSeedComp)
      (fun sIn rIn => Function.Injective sIn.keys ∧ Function.Injective rIn)
      (fun _ _ qD _ => εV + rsOpprfReceiverBound C baseOkvs progOkvs qD) := by
  intro sIn rIn hInj qD D hD
  let proj : RsOpprfExec F SeedBase SeedProg C nR mBase mProg → TrS →
      RsOpprfFullReceiverView K F SeedBase SeedProg TrS C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F)) :=
    fun exec trS => (⟨⟨rIn, exec.vole.senderView, exec.seedBase, exec.seedProg, exec.progTable⟩,
      trS⟩, (PUnit.unit, exec.outR))
  let exp := rsOpprfVoleDistTail C baseOkvs progOkvs baseSeedComp progSeedComp sIn rIn proj D
  rw [Game.oracleDistAdvantage, Game.advantage_comm]
  simpa only [exp, eval_rsOpprfVoleDistTail C baseOkvs progOkvs baseSeedComp progSeedComp hbaseSeed
      hprogSeed sIn rIn proj D V.exec (fun o => (o.corr, o.senderTranscript)),
    rsOpprfRealReceiverOfVole, rsOpprfRealJointOfVole, PMF.map_bind, PMF.map_comp,
    Function.comp_def, proj] using
    (fsVoleHybrid_corruptSender_le V simS exp _).trans (add_le_add (hV exp) (by
      rw [show (fsVoleCorruptSenderIdeal F simS >>= exp).eval = _ from
          eval_rsOpprfVoleDistTail C baseOkvs progOkvs baseSeedComp progSeedComp hbaseSeed
            hprogSeed sIn rIn proj D (fsVoleCorruptSenderIdeal F simS) id,
        Game.advantage_comm]
      exact rsOpprf_fsVoleSender_privacy_prom_bound (C := C) simS baseOkvs progOkvs baseSeedComp
        progSeedComp hbaseSeed hprogSeed sIn rIn hInj qD D hD))

end VoleRealizationLifts

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete `C = 2` non-vacuity witness over `ZMod 17` (`nS = 2, nR = 2, qD = 1`) instantiated
with the exact `voleIdealComp` realization (`εV = 0`): verifies TV correctness (`6 / 17 < 1`),
marginal NPROM receiver privacy (`0`), and joint PROM sender privacy (`11 / 17 < 1`). -/
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let okvs := SeededLinearOKVS.ofVandermonde (ZMod 17) (le_refl 2)
    let sIn : RsOpprfSenderInput (ZMod 17) (ZMod 17) 2 2 :=
      ⟨fun i => (i.val : ZMod 17), fun i col => ((i.val + col.val + 1 : ℕ) : ZMod 17)⟩
    let rIn : Fin 2 → ZMod 17 := fun j => ((j.val + 1 : ℕ) : ZMod 17)
    let V : VOLERealization (ZMod 17) 2 PUnit PUnit :=
      ⟨do let c ← voleIdealComp (ZMod 17) 2; return ⟨c, PUnit.unit, PUnit.unit⟩⟩
    let simR : ZMod 17 → ProbComp (VOLEReceiverSimOut (ZMod 17) 2 PUnit) :=
      fun _ => do let w ← ProbComp.uniform (Fin 2 → ZMod 17); return ⟨w, PUnit.unit⟩
    let simS : ProbComp (VOLESenderSimOut (ZMod 17) 2 PUnit) := do
      let u ← ProbComp.uniform (Fin 2 → ZMod 17)
      let v ← ProbComp.uniform (Fin 2 → ZMod 17)
      return ⟨u, v, PUnit.unit⟩
    CloseTo (rsOpprfRealOutputsOfVole 2 V okvs okvs sIn rIn)
      ((ProbComp.eval (rsOpprfFunctionality 2 2 2 sIn rIn)).map fun r => (r.out₀, r.out₁))
      (rsOpprfCorrectBound 2 okvs okvs) ∧
    rsOpprfCorrectBound 2 okvs okvs < 1 ∧
    Game.OracleAdvBound
      (Cslib.memoize fun _ : RsOpprfQuery (ZMod 17) (ZMod 17) => PMF.uniformOfFintype (ZMod 17))
      (ProbOracleComp.runWith
        (Cslib.memoize fun _ : RsOpprfQuery (ZMod 17) (ZMod 17) => PMF.uniformOfFintype (ZMod 17))
        ((rsOpprfFullSimSender 2 2 2 2 simR (pure ()) (pure ())).sim sIn PUnit.unit PUnit.unit) [])
      (rsOpprfRealSenderViewOfVole 2 V okvs okvs sIn rIn) (fun _ _ => 0) ∧
    MPC.TwoPartyPROMAdvBound
      (fun s r => rsOpprfRealReceiverOfVole 2 V okvs okvs s r)
      (rsOpprfFunctionality 2 2 2) 1
      (rsOpprfFullSimReceiver 2 simS okvs okvs (pure ()) (pure ()))
      (fun s r => Function.Injective s.keys ∧ Function.Injective r)
      (fun _ _ qD _ => 0 + rsOpprfReceiverBound 2 okvs okvs qD) ∧
    rsOpprfReceiverBound 2 okvs okvs 1 < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro okvs sIn rIn V simR simS
  have hsInj : Function.Injective sIn.keys := by decide
  have hrInj : Function.Injective rIn := by decide
  have hsd : ProbComp.eval (pure () : ProbComp Unit) = okvs.seedDist := by
    simp [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]
  have hBad : (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid} = 0 :=
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <| Set.disjoint_left.mpr fun out hmem
      (h : ¬ out.corr.Valid) => by
        supp_cases hmem [V, eval_voleIdealComp] with ⟨c, hc, rfl⟩
        exact h (valid_of_mem_support_voleIdealDist hc)
  have hV_R : ∀ D', fsVoleCorruptReceiverAdvantage V simR D' ≤ 0 := fun D' => by
    rw [fsVoleCorruptReceiverAdvantage]
    have heq : ProbComp.eval (do let out ← V.exec; D' (out.corr, out.receiverTranscript)) =
        ProbComp.eval (fsVoleCorruptReceiverIdeal (ZMod 17) simR >>= D') := by
      simp only [V, simR, fsVoleCorruptReceiverIdeal, eval_voleIdealComp, ProbComp.eval_uniform,
        pmf_norm]
      rw [voleIdealDist_receiver_indep_u (ZMod 17) 2]
      simp only [pmf_norm]
    rw [heq, Game.advantage_self]
  have hV_S : ∀ D', fsVoleCorruptSenderAdvantage V simS D' ≤ 0 := fun D' => by
    rw [fsVoleCorruptSenderAdvantage]
    have heq : ProbComp.eval (do let out ← V.exec; D' (out.corr, out.senderTranscript)) =
        ProbComp.eval (fsVoleCorruptSenderIdeal (ZMod 17) simS >>= D') := by
      simp only [V, simS, fsVoleCorruptSenderIdeal, eval_voleIdealComp, voleIdealDist,
        ProbComp.eval_uniform, pmf_norm]
    rw [heq, Game.advantage_self]
  have hcorr := rsOpprf_correct_closeTo_of_vole (C := 2) V okvs okvs sIn rIn hsInj hrInj
  have hnprom := rsOpprf_of_vole_sender_marginal_privacy_nprom_bound (C := 2) V simR hV_R okvs okvs
    (pure ()) (pure ()) hsd hsd sIn rIn hrInj
  refine ⟨by simpa only [hBad, zero_add] using hcorr, ?_,
    by simpa [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound] using hnprom,
    rsOpprf_of_vole_receiver_privacy_prom_bound (C := 2) V simS hV_S okvs okvs (pure ()) (pure ())
      hsd hsd, ?_⟩
  · simp only [rsOpprfCorrectBound, okvs, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, zero_add, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, ZMod.card]
    rw [show Nat.choose (2 + 2) 2 = 6 by decide,
      ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  · simp only [rsOpprfReceiverBound, okvs, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, min_eq_left zero_le_one, ENNReal.toNNReal_zero, zero_add,
      show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, ZMod.card]
    rw [show Nat.choose (2 + 2) 2 = 6 by decide]
    norm_num

/-- Concrete `C = 2` non-vacuity witness exercising a genuinely failing `VOLERealization` over
`ZMod 17` (`nS = 2, nR = 2`): corrupts coordinate `0` of `w` with probability `1 / 4`, yielding
`0 < badProb ≤ 1 / 4` and TV correctness bound `1 / 4 + 6 / 17 = 41 / 68 < 1`. -/
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let okvs := SeededLinearOKVS.ofVandermonde (ZMod 17) (le_refl 2)
    let sIn : RsOpprfSenderInput (ZMod 17) (ZMod 17) 2 2 :=
      ⟨fun i => (i.val : ZMod 17), fun i col => ((i.val + col.val + 1 : ℕ) : ZMod 17)⟩
    let rIn : Fin 2 → ZMod 17 := fun j => ((j.val + 1 : ℕ) : ZMod 17)
    let corruptCorr : VOLECorrelation (ZMod 17) 2 → VOLECorrelation (ZMod 17) 2 :=
      fun c => { c with w := fun i => if i = 0 then c.w 0 + 1 else c.w i }
    let V : VOLERealization (ZMod 17) 2 PUnit PUnit :=
      ⟨do
        let c ← voleIdealComp (ZMod 17) 2
        let r ← ProbComp.uniform (Fin 4)
        return ⟨if r = 0 then corruptCorr c else c, PUnit.unit, PUnit.unit⟩⟩
    let badProb := (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid}
    0 < badProb ∧ badProb ≤ 1 / 4 ∧
      CloseTo (rsOpprfRealOutputsOfVole 2 V okvs okvs sIn rIn)
        ((ProbComp.eval (rsOpprfFunctionality 2 2 2 sIn rIn)).map fun r => (r.out₀, r.out₁))
        (41 / 68 : ℝ≥0∞) ∧
      (41 / 68 : ℝ≥0∞) < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro okvs sIn rIn corruptCorr V badProb
  have hsInj : Function.Injective sIn.keys := by decide
  have hrInj : Function.Injective rIn := by decide
  have hBad : badProb = (1 : ℝ≥0∞) / 4 := by
    simp only [badProb, V, eval_voleIdealComp, ProbComp.eval_uniform, pmf_norm]
    rw [PMF.toOuterMeasure_bind_apply]
    refine (tsum_congr fun c => ?_).trans (by
      rw [ENNReal.tsum_mul_right, (voleIdealDist (ZMod 17) 2).tsum_coe, one_mul, one_div])
    by_cases hcs : c ∈ (voleIdealDist (ZMod 17) 2).support
    · have hc : c.Valid := valid_of_mem_support_voleIdealDist hcs
      have hnc : ¬ (corruptCorr c).Valid := fun h => by
        have h0 := h 0
        simp only [corruptCorr, ↓reduceIte, hc 0, add_eq_left, one_ne_zero] at h0
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single (0 : Fin 4)]
      · simp [PMF.uniformOfFintype_apply, hnc]
      · intro r hr
        simp [hr, hc]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hcs]
  have h14 : (1 : ℝ≥0∞) / 4 = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have h41 : (41 : ℝ≥0∞) / 68 = ((41 / 68 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have h617 : ((6 : ℕ) : ℝ≥0∞) / (17 : ℕ) = ((6 / 17 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have hsum : (1 : ℝ≥0∞) / 4 + rsOpprfCorrectBound 2 okvs okvs = 41 / 68 := by
    simp only [rsOpprfCorrectBound, okvs, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, zero_add, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, ZMod.card]
    rw [show Nat.choose (2 + 2) 2 = 6 by decide, h14, h41, h617, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 4 : ℝ≥0) + 6 / 17 = 41 / 68)
  have htv := rsOpprf_correct_closeTo_of_vole (C := 2) V okvs okvs sIn rIn hsInj hrInj
  dsimp only at htv
  rw [show (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid} = badProb from rfl,
    hBad, hsum] at htv
  refine ⟨?_, by rw [hBad], htv, ?_⟩
  · rw [hBad, h14, ← ENNReal.coe_zero, ENNReal.coe_lt_coe]
    norm_num
  · rw [h41, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num

end Witnesses

end Cslib.Crypto.Protocols.OPPRF
