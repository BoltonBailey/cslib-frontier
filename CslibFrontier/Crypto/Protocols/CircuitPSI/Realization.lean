/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.CircuitPSI.VOLE
public import CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Realization
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.HashFamily.Uniform
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.NormNum.Prime -- shake: keep

/-!
# Generic `VOLERealization` and `F_sVOLE` Composition for VOLE Circuit-PSI

Composes `(F_VOLE, PROM, F_EQ)`-hybrid Circuit-PSI
(`CslibFrontier.Crypto.Protocols.CircuitPSI.VOLE`, [RindalSchoppmann2021];
[GarimellaPinkasRosulekTrieuYanai2021]) with any `VOLERealization` and the `F_sVOLE` dealers from
`CslibFrontier.Crypto.Protocols.VOLE.Realization` ([BoyleCouteauGilboaIshaiKohlScholl2019];
[BoyleCGIKS2019]), black-box over
`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Realization`. This is an original
formalization composing the library's existing Circuit-PSI and VOLE realization interfaces; no
correspondence to a numbered theorem of the cited papers is claimed.

Party-role alignment (`w i = u i * Δ + v i`):
* **Circuit-PSI sender (party 0) = VOLE receiver** (`(Δ, w)`, `TrR`): full joint corrupt-sender
  NPROM security composes against `fsVoleCorruptReceiverIdeal` over `[CommRing F]`.
* **Circuit-PSI receiver (party 1) = VOLE sender** (`(u, v)`, `TrS`): full joint corrupt-receiver
  PROM security composes against `fsVoleCorruptSenderIdeal` over `[Field F]`, with **zero
  marginal-`v` uniformity penalty**.

For any `V` with validity failure probability `badProb`, TV output correctness holds within
`badProb + circuitPSIVoleCorrectBound` over `[CommRing F]`.

## Scope and limitations

* **Statistical `VOLERealization` premise (`hV`):** `circuitPSIVole_of_vole_sender_nprom_bound` and
  `circuitPSIVole_of_vole_receiver_prom_bound` quantify over arbitrary `ProbComp Bool`
  distinguishers `D'`, so statistical realizations discharge `hV` directly; computationally secure
  PPT VOLE requires an `IsOraclePPT` random-oracle distinguisher layer and reduction certificates
  (tracked under #5293 and #13167).
* **Ideal `F_EQ` and algebraic requirements:** `idealEqMuxDist` remains an ideal `PMF` gate
  (#13167). Correctness and corrupt-sender NPROM hold over `[CommRing F]`; corrupt-receiver PROM
  requires `[Field F]`. No new computational hardness assumptions are introduced.
* **Inherited boundaries:** `CircuitPSIVoleValid`, explicit seed leakage, uncertified simulators,
  query-bounded unbounded-time distinguishers, double `baseOkvs.failBound` in corrupt-sender NPROM,
  and omitted RO-recomputable RS-OPPRF fields are inherited from
  `CslibFrontier.Crypto.Protocols.CircuitPSI.VOLE`, augmented with `TrR` and `TrS`.

## Main definitions

* `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSIVoleFullSenderView`,
  `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSIVoleFullReceiverView`,
  `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSIVoleRealizationExec`: transcript-preserving views
  and realization execution record.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleOfVoleCore`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleRealJointOfVole`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleRealOutputsOfVole`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleRealSenderOfVole`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleRealReceiverOfVole`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleFsReceiverDealerRealSender`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleFsSenderDealerRealReceiver`: fixed-VOLE core,
  concrete `VOLERealization`, and `F_sVOLE`-dealer executions.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleFullSimSender`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleFullSimReceiver`: transcript-preserving NPROM
  and PROM simulators.

## Main results

* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleOfVoleCore_correct_closeTo`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_correct_closeTo_of_vole`: statistical TV joint
  outcome correctness (`⟨out₀, out₁, senderView.seed, receiverView.seed⟩` against
  `circuitPSIFunctionality`) over `[CommRing F]`.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_fsVoleReceiver_sender_nprom_bound`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_fsVoleSender_receiver_prom_bound`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_of_vole_sender_nprom_bound`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_of_vole_receiver_prom_bound`: exact
  `F_sVOLE`-dealer bounds and generic statistical `VOLERealization` composition lifts.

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

namespace Cslib.Crypto.Protocols.CircuitPSI

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols Cslib.Crypto.Protocols.VOLE
open Cslib.DataStructure.Dictionary.CuckooHashing Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Realization-parameterized protocol, transcript views, and explicit simulators -/

section Definitions

/-- Corrupted sender (party 0) view in VOLE Circuit-PSI over a concrete VOLE realization. -/
@[ext]
structure CircuitPSIVoleFullSenderView (ID F CSeed SeedBase SeedProg TrR : Type)
    (p : CuckooParams) (C' mBase mProg : ℕ) where
  /-- Base ideal-VOLE Circuit-PSI sender view. -/
  base : CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase mProg
  /-- Declared VOLE receiver transcript observed by the Circuit-PSI sender. -/
  voleTranscript : TrR

/-- Corrupted receiver (party 1) view in VOLE Circuit-PSI over a concrete VOLE realization. -/
@[ext]
structure CircuitPSIVoleFullReceiverView (ID F CSeed SeedBase SeedProg TrS : Type)
    (p : CuckooParams) (C' mBase mProg : ℕ) where
  /-- Base ideal-VOLE Circuit-PSI receiver view. -/
  base : CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg
  /-- Declared VOLE sender transcript observed by the Circuit-PSI receiver. -/
  voleTranscript : TrS

/-- Joint execution outcome of VOLE Circuit-PSI over a transcript-emitting VOLE realization. -/
@[ext]
structure CircuitPSIVoleRealizationExec (ID F CSeed SeedBase SeedProg TrS TrR : Type)
    (p : CuckooParams) (C' mBase mProg : ℕ) where
  /-- Base Circuit-PSI execution outcome. -/
  base : CircuitPSIVoleExec ID F CSeed SeedBase SeedProg p C' mBase mProg
  /-- Declared VOLE sender transcript (held by the Circuit-PSI receiver, party 1). -/
  senderTranscript : TrS
  /-- Declared VOLE receiver transcript (held by the Circuit-PSI sender, party 0). -/
  receiverTranscript : TrR

variable {ID F CSeed SeedBase SeedProg : Type} [CommRing F] [Fintype F] [DecidableEq F]
  {p : CuckooParams} (S : CuckooScheme ID CSeed p)
  (deriveQueryKey : CSeed → Fin p.numHashes → ID → F) (nS C' : ℕ) {mBase mProg : ℕ}
  (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
  (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)

/-- Core execution of composed VOLE Circuit-PSI conditioned on a fixed VOLE correlation `c`. -/
@[expose] noncomputable def circuitPSIVoleOfVoleCore (senderIn : List (ID × (Fin C' → F)))
    (recvIn : List ID) (c : VOLECorrelation F mBase) :
    PMF (CircuitPSIVoleExec ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      List (OPPRF.RsOpprfQuery F F × F)) :=
  S.seedDist.bind fun seed =>
    (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies =>
      (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
        (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
          let sIn := circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay
          let rIn := opprfReceiverQueries S deriveQueryKey seed recvIn dummies
          (OPPRF.rsOpprfOfVoleCore (C' + 1) baseOkvs progOkvs sIn rIn c).bind
            fun ⟨opExec, cache⟩ =>
              let ans := unpackOpprfBinAns opExec.outR
              (idealEqMuxDist p rTag rPay ans).map fun ⟨out₀, out₁⟩ =>
                let sView : CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase
                    mProg :=
                  ⟨senderIn, seed, rTag, rPay, opExec.vole.receiverView, opExec.seedBase,
                    opExec.seedProg, opExec.maskedBase, opExec.cosetMask, out₀⟩
                let rView : CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase
                    mProg :=
                  ⟨recvIn, seed, dummies, opExec.vole.senderView, opExec.seedBase, opExec.seedProg,
                    opExec.progTable, ans, out₁⟩
                (⟨sView, rView, out₀, out₁⟩, cache)

section RealizationDefs

variable {TrS TrR : Type} (V : VOLERealization F mBase TrS TrR)
  (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)

/-- Joint real execution of composed VOLE Circuit-PSI over an arbitrary `VOLERealization V`. -/
@[expose] noncomputable def circuitPSIVoleRealJointOfVole :
    PMF (CircuitPSIVoleRealizationExec ID F CSeed SeedBase SeedProg TrS TrR p C' mBase mProg ×
      List (OPPRF.RsOpprfQuery F F × F)) :=
  (ProbComp.eval V.exec).bind fun out =>
    (circuitPSIVoleOfVoleCore S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn
      out.corr).map fun ⟨exec, cache⟩ =>
      (⟨exec, out.senderTranscript, out.receiverTranscript⟩, cache)

/-- Real joint outcome distribution `⟨out₀, out₁, senderView.seed, receiverView.seed⟩` over a
concrete `VOLERealization V`, retaining both parties' observed Cuckoo seeds alongside their output
shares. -/
@[expose] noncomputable def circuitPSIVoleRealOutputsOfVole :
    PMF (MPC.TwoPartyOutcome (Fin p.numBins → Bool × (Fin C' → F))
      (Fin p.numBins → Bool × (Fin C' → F)) CSeed CSeed) :=
  (circuitPSIVoleRealJointOfVole S deriveQueryKey nS C' baseOkvs progOkvs V senderIn recvIn).map
    fun ⟨r, _⟩ => ⟨r.base.out₀, r.base.out₁, r.base.senderView.seed, r.base.receiverView.seed⟩

/-- Real joint corrupt-sender (party 0) distribution over `V`, preserving `TrR`. -/
@[expose] noncomputable def circuitPSIVoleRealSenderOfVole :
    PMF ((CircuitPSIVoleFullSenderView ID F CSeed SeedBase SeedProg TrR p C' mBase mProg ×
        ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F)))) ×
      List (OPPRF.RsOpprfQuery F F × F)) :=
  (circuitPSIVoleRealJointOfVole S deriveQueryKey nS C' baseOkvs progOkvs V senderIn recvIn).map
    fun ⟨r, cache⟩ => ((⟨r.base.senderView, r.receiverTranscript⟩, (r.base.out₀, r.base.out₁)),
      cache)

/-- Real joint corrupt-receiver (party 1) distribution over `V`, preserving `TrS`. -/
@[expose] noncomputable def circuitPSIVoleRealReceiverOfVole :
    PMF ((CircuitPSIVoleFullReceiverView ID F CSeed SeedBase SeedProg TrS p C' mBase mProg ×
        ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F)))) ×
      List (OPPRF.RsOpprfQuery F F × F)) :=
  (circuitPSIVoleRealJointOfVole S deriveQueryKey nS C' baseOkvs progOkvs V senderIn recvIn).map
    fun ⟨r, cache⟩ => ((⟨r.base.receiverView, r.senderTranscript⟩, (r.base.out₀, r.base.out₁)),
      cache)

end RealizationDefs

/-- Hybrid corrupt-sender (party 0) joint distribution using `fsVoleCorruptReceiverIdeal`. -/
@[expose] noncomputable def circuitPSIVoleFsReceiverDealerRealSender {TrR : Type}
    (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR))
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID) :
    PMF ((CircuitPSIVoleFullSenderView ID F CSeed SeedBase SeedProg TrR p C' mBase mProg ×
        ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F)))) ×
      List (OPPRF.RsOpprfQuery F F × F)) :=
  (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)).bind fun ⟨c, trR⟩ =>
    (circuitPSIVoleOfVoleCore S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn c).map
      fun ⟨exec, cache⟩ => ((⟨exec.senderView, trR⟩, (exec.out₀, exec.out₁)), cache)

/-- Hybrid corrupt-receiver (party 1) joint distribution using `fsVoleCorruptSenderIdeal`. -/
@[expose] noncomputable def circuitPSIVoleFsSenderDealerRealReceiver {TrS : Type}
    (simS : ProbComp (VOLESenderSimOut F mBase TrS))
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID) :
    PMF ((CircuitPSIVoleFullReceiverView ID F CSeed SeedBase SeedProg TrS p C' mBase mProg ×
        ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F)))) ×
      List (OPPRF.RsOpprfQuery F F × F)) :=
  (ProbComp.eval (fsVoleCorruptSenderIdeal F simS)).bind fun ⟨c, trS⟩ =>
    (circuitPSIVoleOfVoleCore S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn c).map
      fun ⟨exec, cache⟩ => ((⟨exec.receiverView, trS⟩, (exec.out₀, exec.out₁)), cache)

end Definitions

section Simulators

/-- Explicit 0-query transcript-preserving NPROM joint simulator for corrupt sender (party 0). -/
@[expose] noncomputable def circuitPSIVoleFullSimSender {ID F CSeed SeedBase SeedProg TrR : Type}
    [Fintype F] [Nonempty F] (p : CuckooParams) (C' mBase mProg : ℕ)
    (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR))
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg) :
    MPC.NPROMSimulator (List (ID × (Fin C' → F))) (Fin p.numBins → Bool × (Fin C' → F)) CSeed
      (CircuitPSIVoleFullSenderView ID F CSeed SeedBase SeedProg TrR p C' mBase mProg)
      (OPPRF.RsOpprfQuery F F) F where
  sim senderIn out₀ seed := ProbOracleComp.sample do
    let rTag ← ProbComp.uniform (Fin p.numBins → F)
    let rPay ← ProbComp.uniform (Fin p.numBins → Fin C' → F)
    let delta ← ProbComp.uniform F
    let out ← simR delta
    let seedBase ← baseSeedComp
    let seedProg ← progSeedComp
    let maskedBase ← ProbComp.uniform (Fin mBase → F)
    let cosetMask ← ProbComp.uniform (Fin (C' + 1) → Fin mProg → F)
    return ⟨⟨senderIn, seed, rTag, rPay, (delta, out.w), seedBase, seedProg, some maskedBase,
      cosetMask, out₀⟩, out.transcript⟩

/-- Explicit 0-query transcript-preserving non-adaptive PROM joint simulator for corrupt receiver
(party 1), composing uniform `(dummies, opprfAns)` and `simS` with `OPPRF.rsOpprfReceiverPatch`. -/
@[expose] noncomputable def circuitPSIVoleFullSimReceiver
    {ID F CSeed SeedBase SeedProg TrS : Type} [Ring F] [Fintype F] {p : CuckooParams} {mBase : ℕ}
    (simS : ProbComp (VOLESenderSimOut F mBase TrS)) (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F) (nS C' : ℕ) {mProg : ℕ}
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg) :
    MPC.PROMSimulator (List ID) (Fin p.numBins → Bool × (Fin C' → F)) CSeed
      (CircuitPSIVoleFullReceiverView ID F CSeed SeedBase SeedProg TrS p C' mBase mProg)
      (OPPRF.RsOpprfQuery F F) F where
  sim recvIn out₁ seed := ProbOracleComp.sample do
    let dummies ← ProbComp.uniform (Fin p.numBins → F)
    let opprfAns ← ProbComp.uniform (Fin p.numBins → F × (Fin C' → F))
    let out ← simS
    let seedBase ← baseSeedComp
    let seedProg ← progSeedComp
    let T ← ProbComp.uniform (Fin (C' + 1) → Fin mProg → F)
    let oprfR ← ProbComp.uniform (Fin p.numBins → F)
    let patch := OPPRF.rsOpprfReceiverPatch (C' + 1) baseOkvs progOkvs
      (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) (packOpprfBinAns opprfAns)
      out.v seedBase seedProg T oprfR
    return (⟨⟨recvIn, seed, dummies, (out.u, out.v), seedBase, seedProg, some T, opprfAns, out₁⟩,
      out.transcript⟩, patch)

end Simulators

/-! ### 2. Pure statistical TV correctness and `F_sVOLE` corrupt-sender NPROM security -/

section RingTheorems

variable {ID F CSeed SeedBase SeedProg : Type} [DecidableEq ID] [CommRing F] [Fintype F]
  [DecidableEq F] {p : CuckooParams} {nS C' mBase mProg : ℕ}
  (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
  (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
  (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)

omit [DecidableEq ID] in
private theorem rsOpprfOfVoleCore_outR_closeTo
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hSNd : (senderIn.map Prod.fst).Nodup) (hSLen : senderIn.length = nS)
    (seed : CSeed) (table : Fin p.numBins → Option (BinEntry p.numHashes))
    (hPlace : S.cuckooPlace seed recvIn = some table)
    (hInj : Set.InjOn (Function.uncurry (deriveQueryKey seed))
      (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}))
    (dummies : Fin p.numBins → F)
    (hrBinInj : Function.Injective
      (receiverQueryKeys (deriveQueryKey seed) recvIn table dummies))
    (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F)
    {c : VOLECorrelation F mBase} (hc : c.Valid) :
    CloseTo
      ((OPPRF.rsOpprfOfVoleCore (C' + 1) baseOkvs progOkvs
        (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
        (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) c).map fun ⟨exec, _⟩ =>
        exec.outR)
      ((PMF.uniformOfFintype (Fin p.numBins → Fin (C' + 1) → F)).map fun fresh =>
        OPPRF.rsOpprfIdealOut
          (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
          (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) fresh)
      (OPPRF.rsOpprfCorrectBound (C' + 1) baseOkvs progOkvs) := by
  simpa only [OPPRF.rsOpprfFunctionality, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
    (OPPRF.rsOpprfOfVoleCore_correct_closeTo (C := C' + 1) baseOkvs progOkvs
      (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
      (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
      (circuitPSIVoleSenderIn_keys_injective S deriveQueryKey seed senderIn recvIn hSNd hSLen
        hInj rTag rPay) (by simpa only [opprfReceiverQueries, hPlace]) hc).map Prod.snd

/-- **Core statistical TV joint outcome correctness for any valid VOLE correlation:** whenever
`c.Valid` holds, `circuitPSIVoleOfVoleCore` produces `⟨out₀, out₁, senderView.seed,
receiverView.seed⟩` within `circuitPSIVoleCorrectBound` of `circuitPSIFunctionality` over any
finite commutative ring `F`. -/
theorem circuitPSIVoleOfVoleCore_correct_closeTo
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hValid : CircuitPSIVoleValid S nS senderIn recvIn) {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr)
    {c : VOLECorrelation F mBase} (hc : c.Valid) :
    CloseTo
      ((circuitPSIVoleOfVoleCore S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn c).map
        fun ⟨exec, _⟩ =>
          MPC.TwoPartyOutcome.mk exec.out₀ exec.out₁ exec.senderView.seed exec.receiverView.seed)
      (circuitPSIFunctionality (Fin C' → F) S senderIn recvIn)
      (circuitPSIVoleCorrectBound F S keyCollErr nS C' baseOkvs progOkvs) := by
  have ⟨hSNd, hSLen, hRNd, hRLen⟩ := hValid
  have hpeel := peel_good_cuckoo_closeTo S deriveQueryKey senderIn recvIn hRNd hRLen hColl
    (fun seed dummies => (PMF.uniformOfFintype _).bind fun rTag => (PMF.uniformOfFintype _).bind
      fun rPay => (OPPRF.rsOpprfOfVoleCore (C' + 1) baseOkvs progOkvs
        (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
        (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) c).bind fun ⟨exec, _⟩ =>
        (PMF.uniformOfFintype _).bind fun out₀ =>
          PMF.pure (MPC.TwoPartyOutcome.mk out₀
            (eqMuxOut1Fn p rTag rPay (unpackOpprfBinAns exec.outR) out₀) seed seed))
    (fun seed dummies => (PMF.uniformOfFintype _).bind fun rTag => (PMF.uniformOfFintype _).bind
      fun rPay => (OPPRF.rsOpprfOfVoleCore (C' + 1) baseOkvs progOkvs
        (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
        (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) c).bind fun ⟨_, _⟩ =>
        (PMF.uniformOfFintype _).bind fun out₀ =>
          PMF.pure (MPC.TwoPartyOutcome.mk out₀
            (idealOut1Fn S seed senderIn recvIn out₀) seed seed))
    fun seed table hPlace hInj dummies hDum hrBinInj =>
      circuitPSIVole_eqMux_closeTo_idealOut1_of_opprf S deriveQueryKey senderIn recvIn hRNd hSLen
        seed table hPlace hInj dummies hDum
        (fun rTag rPay => OPPRF.rsOpprfOfVoleCore (C' + 1) baseOkvs progOkvs
          (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
          (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) c)
        (fun ⟨exec, _⟩ => exec.outR)
        (fun rTag rPay => rsOpprfOfVoleCore_outR_closeTo S deriveQueryKey baseOkvs progOkvs senderIn
          recvIn hSNd hSLen seed table hPlace hInj dummies hrBinInj rTag rPay hc)
        fun _ _ _ out₀ out₁ => PMF.pure (MPC.TwoPartyOutcome.mk out₀ out₁ seed seed)
  convert hpeel using 1
  · simp only [circuitPSIVoleOfVoleCore, idealEqMuxDist, pmf_norm]
    rfl
  · simp only [circuitPSIFunctionality, PMF.bind_const, pmf_norm]
    rfl
  · simp only [circuitPSIVoleCorrectBound, circuitPSIHybridBound, hSLen]
    ac_rfl

/-- **Statistical TV joint outcome correctness for an arbitrary VOLE realization:** for any
`V : VOLERealization F mBase TrS TrR` with correlation-validity failure probability `badProb`,
`circuitPSIVoleRealOutputsOfVole` (`⟨out₀, out₁, senderView.seed, receiverView.seed⟩`) is
`(badProb + circuitPSIVoleCorrectBound ...)`-close in total variation to `circuitPSIFunctionality`
over any finite commutative ring `F`. -/
theorem circuitPSIVole_correct_closeTo_of_vole {TrS TrR : Type}
    (V : VOLERealization F mBase TrS TrR)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hValid : CircuitPSIVoleValid S nS senderIn recvIn) {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr) :
    let badProb := (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid}
    CloseTo
      (circuitPSIVoleRealOutputsOfVole S deriveQueryKey nS C' baseOkvs progOkvs V senderIn recvIn)
      (circuitPSIFunctionality (Fin C' → F) S senderIn recvIn)
      (badProb + circuitPSIVoleCorrectBound F S keyCollErr nS C' baseOkvs progOkvs) := by
  intro badProb
  convert CloseTo.bind_of_bad (ProbComp.eval V.exec) {out | ¬ out.corr.Valid} fun out _ hgood =>
    circuitPSIVoleOfVoleCore_correct_closeTo S deriveQueryKey baseOkvs progOkvs senderIn recvIn
      hValid hColl (not_not.mp hgood) using 1
  · simp only [circuitPSIVoleRealOutputsOfVole, circuitPSIVoleRealJointOfVole, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
  · exact (PMF.bind_const _ _).symm

private def fullSenderViewOfRs {TrR : Type} (senderIn : List (ID × (Fin C' → F))) (seed : CSeed)
    (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F)
    (out₀ : Fin p.numBins → Bool × (Fin C' → F))
    (v : OPPRF.RsOpprfFullSenderView F F SeedBase SeedProg TrR (C' + 1) (nS * p.numHashes)
      mBase mProg) :
    CircuitPSIVoleFullSenderView ID F CSeed SeedBase SeedProg TrR p C' mBase mProg :=
  ⟨⟨senderIn, seed, rTag, rPay, v.base.voleReceiver, v.base.seedBase, v.base.seedProg,
    v.base.maskedBase, v.base.cosetMask, out₀⟩, v.voleTranscript⟩

section SenderHelpers

variable {TrR : Type} (senderIn : List (ID × (Fin C' → F)))
  (D : CircuitPSIVoleFullSenderView ID F CSeed SeedBase SeedProg TrR p C' mBase mProg ×
    ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
    ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)

private noncomputable def fullSenderPost (seed : CSeed) (rTag : Fin p.numBins → F)
    (rPay : Fin p.numBins → Fin C' → F)
    (exec : OPPRF.RsOpprfExec F SeedBase SeedProg (C' + 1) p.numBins mBase mProg)
    (cache : List (OPPRF.RsOpprfQuery F F × F)) (trR : TrR)
    (out₀ out₁ : Fin p.numBins → Bool × (Fin C' → F)) : Game :=
  (ProbOracleComp.runWith (Cslib.memoize fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F)
    (D (fullSenderViewOfRs senderIn seed rTag rPay out₀
      ⟨⟨circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay,
        exec.vole.receiverView, exec.seedBase, exec.seedProg, exec.maskedBase, exec.cosetMask⟩,
        trR⟩, (out₀, out₁))) cache).map Prod.fst

private noncomputable def fullSenderRealGame (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR))
    (recvIn : List ID) (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)).bind fun ⟨c, trR⟩ =>
    (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
      (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
        (OPPRF.rsOpprfOfVoleCore (C' + 1) baseOkvs progOkvs
          (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
          (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) c).bind fun ⟨exec, cache⟩ =>
          (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
            fullSenderPost (nS := nS) S deriveQueryKey senderIn D seed rTag rPay exec cache trR out₀
              (eqMuxOut1Fn p rTag rPay (unpackOpprfBinAns exec.outR) out₀)

private noncomputable def fullSenderGame (recvIn : List ID)
    (opView : CSeed → (Fin p.numBins → F) → (Fin p.numBins → F) → (Fin p.numBins → Fin C' → F) →
      PMF (OPPRF.RsOpprfFullSenderView F F SeedBase SeedProg TrR (C' + 1) (nS * p.numHashes)
        mBase mProg × List (OPPRF.RsOpprfQuery F F × F)))
    (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
    (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
      (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
        Game.runOracleDistinguisher
          (Cslib.memoize fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F)
          (opView seed dummies rTag rPay) fun v =>
          D (fullSenderViewOfRs senderIn seed rTag rPay out₀ v,
            (out₀, idealOut1Fn S seed senderIn recvIn out₀))

private noncomputable def fullSenderIdealGame
    (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR))
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (recvIn : List ID) (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  fullSenderGame S senderIn D recvIn (fun s _ rTag rPay =>
    ProbOracleComp.runWith
      (Cslib.memoize fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F)
      ((OPPRF.rsOpprfFullSimSender (C' + 1) (nS * p.numHashes) mBase mProg simR baseSeedComp
        progSeedComp).sim (circuitPSIVoleSenderIn S deriveQueryKey nS C' s senderIn rTag rPay)
        PUnit.unit PUnit.unit) []) seed dummies

end SenderHelpers

/-- **Exact `F_sVOLE`-ideal-dealer full joint NPROM corrupt-sender (receiver-privacy) security:**
over any finite commutative ring `F`, for every distinguisher (regardless of query budget `qD`),
`circuitPSIVoleFullSimSender` simulates `circuitPSIVoleFsReceiverDealerRealSender` within
`circuitPSIVoleSenderBound`. -/
theorem circuitPSIVole_fsVoleReceiver_sender_nprom_bound {TrR : Type}
    (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR))
    (cseedComp : ProbComp CSeed) (baseSeedComp : ProbComp SeedBase)
    (progSeedComp : ProbComp SeedProg) (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (keyCollErr : List (ID × (Fin C' → F)) → List ID → ℝ≥0∞)
    (hColl : ∀ senderIn recvIn, CircuitPSIVoleValid S nS senderIn recvIn →
      S.seedDist.toOuterMeasure
        {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
          (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤
        keyCollErr senderIn recvIn) :
    MPC.TwoPartyNPROMAdvBound
      (circuitPSIVoleFsReceiverDealerRealSender S deriveQueryKey nS C' baseOkvs progOkvs simR)
      (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 0
      (circuitPSIVoleFullSimSender (ID := ID) (F := F) (CSeed := CSeed) p C' mBase mProg
        simR baseSeedComp progSeedComp)
      (CircuitPSIVoleValid S nS)
      (fun senderIn recvIn _ _ =>
        circuitPSIVoleSenderBound F S (keyCollErr senderIn recvIn) nS C' baseOkvs progOkvs) := by
  intro senderIn recvIn hValid qD D hD
  have ⟨hSNd, hSLen, hRNd, hRLen⟩ := hValid
  let rG := fullSenderRealGame S deriveQueryKey baseOkvs progOkvs senderIn D simR recvIn
  let h1G := fullSenderGame S senderIn D recvIn fun seed dummies rTag rPay =>
    OPPRF.rsOpprfFsReceiverDealerSenderView (C' + 1) simR baseOkvs progOkvs
      (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
      (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
  let iG := fullSenderIdealGame (nS := nS) S deriveQueryKey senderIn D simR baseSeedComp
    progSeedComp recvIn
  rw [Game.oracleDistAdvantage]
  refine Game.advantage_le_min_one_toNNReal (CloseTo.symm ?_)
  have hpeel := peel_good_cuckoo_closeTo S deriveQueryKey senderIn recvIn hRNd hRLen
    (hColl senderIn recvIn hValid) rG iG
    (ε := ((p.numBins : ℝ≥0∞) / Fintype.card F +
      OPPRF.rsOpprfCorrectBound (C' + 1) baseOkvs progOkvs) + baseOkvs.failBound)
    fun seed table hPlace hInj dummies hDum hrBinInj => by
      refine CloseTo.trans (ν := h1G seed dummies) ?_ ?_
      · convert CloseTo.bind_right (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR))
          (fun ct hc =>
            circuitPSIVole_eqMux_closeTo_idealOut1_of_opprf S deriveQueryKey senderIn recvIn hRNd
              hSLen seed table hPlace hInj dummies hDum
              (fun rTag rPay => OPPRF.rsOpprfOfVoleCore (C' + 1) baseOkvs progOkvs
                (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
                (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) (Prod.fst ct))
              (fun ⟨exec, _⟩ => exec.outR)
              (fun rTag rPay => rsOpprfOfVoleCore_outR_closeTo S deriveQueryKey baseOkvs progOkvs
                senderIn recvIn hSNd hSLen seed table hPlace hInj dummies hrBinInj rTag rPay
                (valid_of_mem_support_fsVoleCorruptReceiverIdeal hc))
              fun rTag rPay ⟨exec, cache⟩ out₀ out₁ =>
                fullSenderPost (nS := nS) S deriveQueryKey senderIn D seed rTag rPay exec cache
                  (Prod.snd ct) out₀ out₁) using 1
        · simp only [rG, fullSenderRealGame]
        · simp only [h1G, fullSenderGame, fullSenderPost, Game.runOracleDistinguisher,
            OPPRF.rsOpprfFsReceiverDealerSenderView, pmf_norm]
          pmf_swap
      · dsimp only [h1G, iG, fullSenderIdealGame, fullSenderGame]
        peel_binds rTag rPay out₀
        refine (Game.closeTo_iff_coe_advantage_le.mpr ((ENNReal.coe_le_coe.mpr
          (OPPRF.rsOpprf_fsVoleReceiver_marginal_privacy_nprom_bound (C := C' + 1) simR baseOkvs
            progOkvs baseSeedComp progSeedComp hbaseSeed hprogSeed _ _
            (by simpa only [opprfReceiverQueries, hPlace]) qD
            (fun v => D (fullSenderViewOfRs senderIn seed rTag rPay out₀ v,
              (out₀, idealOut1Fn S seed senderIn recvIn out₀))) (fun _ => hD _))).trans
          ((ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne).le.trans
            (min_le_left _ _)))).symm
  convert hpeel using 1
  · simp only [Game.runOracleDistinguisher, circuitPSIVoleFsReceiverDealerRealSender,
      circuitPSIVoleOfVoleCore, idealEqMuxDist, rG, fullSenderRealGame,
      fullSenderPost, fullSenderViewOfRs, pmf_norm]
    pmf_swap
  · simp only [Game.runOracleDistinguisher, MPC.twoPartyIdealPROM,
      MPC.NPROMSimulator.toPROM, circuitPSIFunctionalityComp_eval S cseedComp hcseed,
      circuitPSIFunctionality, circuitPSIVoleFullSimSender, OPPRF.rsOpprfFullSimSender, iG,
      fullSenderIdealGame, fullSenderGame, fullSenderViewOfRs, MPC.twoPartyTuple_zero, Fin.isValue,
      Prod.map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, List.append_nil, pmf_norm, PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    pmf_swap
  · simp only [circuitPSIVoleCorrectBound, circuitPSIHybridBound, hSLen]
    ac_rfl

end RingTheorems

/-! ### 3. Exact `F_sVOLE`-ideal-dealer corrupt-receiver PROM security -/

section FieldTheorems

variable {ID F CSeed SeedBase SeedProg : Type} [DecidableEq ID] [Field F] [Fintype F]
  [DecidableEq F] {p : CuckooParams} {nS C' mBase mProg : ℕ}
  (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
  (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
  (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)

section ReceiverHelpers

variable {TrS : Type} (simS : ProbComp (VOLESenderSimOut F mBase TrS))
  (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg) (recvIn : List ID)
  (D : CircuitPSIVoleFullReceiverView ID F CSeed SeedBase SeedProg TrS p C' mBase mProg ×
    ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
    ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)

private noncomputable def fullReceiverPost (seed : CSeed) (dummies : Fin p.numBins → F)
    (vo : CircuitPSIReceiverView ID F CSeed F (Fin C' → F) p ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F)))) : Game :=
  let dist := fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F
  (ProbOracleComp.runWith (Cslib.memoize dist)
    ((OPPRF.rsOpprfFullSimReceiver (C' + 1) simS baseOkvs progOkvs baseSeedComp progSeedComp).sim
      (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
      (packOpprfBinAns vo.1.opprfAns) PUnit.unit) []).bind fun ⟨⟨rsView, patch⟩, cache⟩ =>
    (ProbOracleComp.runWith (Cslib.memoize dist)
      (D (⟨⟨recvIn, seed, dummies, rsView.base.voleSender, rsView.base.seedBase,
        rsView.base.seedProg, rsView.base.progTable, vo.1.opprfAns, vo.1.out₁⟩,
        rsView.voleTranscript⟩, vo.2)) (cache ++ patch)).map Prod.fst

private noncomputable def fullReceiverWrapDist (seed : CSeed) (dummies rTag : Fin p.numBins → F)
    (rPay : Fin p.numBins → Fin C' → F) :
    OPPRF.RsOpprfFullReceiverView F F SeedBase SeedProg TrS (C' + 1) p.numBins mBase mProg ×
      (PUnit.{1} × (Fin p.numBins → Fin (C' + 1) → F)) →
    ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool := fun ⟨rsView, ⟨_, outR⟩⟩ => do
  let opprfAns := unpackOpprfBinAns outR
  let out₀ ← ProbOracleComp.sample (ProbComp.uniform (Fin p.numBins → Bool × (Fin C' → F)))
  let out₁ := eqMuxOut1Fn p rTag rPay opprfAns out₀
  D (⟨⟨recvIn, seed, dummies, rsView.base.voleSender, rsView.base.seedBase, rsView.base.seedProg,
    rsView.base.progTable, opprfAns, out₁⟩, rsView.voleTranscript⟩, (out₀, out₁))

private noncomputable def fullReceiverOpprfGame
    (opDist : CSeed → (Fin p.numBins → F) → (Fin p.numBins → F) → (Fin p.numBins → Fin C' → F) →
      PMF ((OPPRF.RsOpprfFullReceiverView F F SeedBase SeedProg TrS (C' + 1) p.numBins
        mBase mProg × (PUnit.{1} × (Fin p.numBins → Fin (C' + 1) → F))) ×
        List (OPPRF.RsOpprfQuery F F × F)))
    (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
    (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
      Game.runOracleDistinguisher
        (Cslib.memoize fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F)
        (opDist seed dummies rTag rPay) (fullReceiverWrapDist recvIn D seed dummies rTag rPay)

private noncomputable def fullReceiverIdealGame (senderIn : List (ID × (Fin C' → F)))
    (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  ((PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
    (PMF.uniformOfFintype ((Fin p.numBins → F) × (Fin p.numBins → Fin C' → F) ×
      (Fin p.numBins → F × (Fin C' → F)))).map fun ⟨_, _, opprfAns⟩ =>
      (CircuitPSIReceiverView.mk recvIn seed dummies opprfAns
        (idealOut1Fn S seed senderIn recvIn out₀),
        (out₀, idealOut1Fn S seed senderIn recvIn out₀))).bind
    (fullReceiverPost S deriveQueryKey baseOkvs progOkvs simS baseSeedComp progSeedComp recvIn D
      seed dummies)

end ReceiverHelpers

/-- **Exact `F_sVOLE`-ideal-dealer full joint PROM corrupt-receiver (sender-privacy) security:**
over any finite field `F`, against any `qD`-query distinguisher, `circuitPSIVoleFullSimReceiver`
simulates `circuitPSIVoleFsSenderDealerRealReceiver` within `circuitPSIVoleReceiverBound` (with
zero marginal-`v` uniformity penalty). -/
theorem circuitPSIVole_fsVoleSender_receiver_prom_bound {TrS : Type}
    (simS : ProbComp (VOLESenderSimOut F mBase TrS))
    (cseedComp : ProbComp CSeed) (baseSeedComp : ProbComp SeedBase)
    (progSeedComp : ProbComp SeedProg) (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (keyCollErr : List (ID × (Fin C' → F)) → List ID → ℝ≥0∞)
    (hColl : ∀ senderIn recvIn, CircuitPSIVoleValid S nS senderIn recvIn →
      S.seedDist.toOuterMeasure
        {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
          (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤
        keyCollErr senderIn recvIn) :
    MPC.TwoPartyPROMAdvBound
      (circuitPSIVoleFsSenderDealerRealReceiver S deriveQueryKey nS C' baseOkvs progOkvs simS)
      (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 1
      (circuitPSIVoleFullSimReceiver simS S deriveQueryKey nS C' baseOkvs progOkvs
        baseSeedComp progSeedComp)
      (CircuitPSIVoleValid S nS)
      (fun senderIn recvIn qD _ =>
        circuitPSIVoleReceiverBound F S (keyCollErr senderIn recvIn)
          nS C' baseOkvs progOkvs qD) := by
  intro senderIn recvIn hValid qD D hD
  have ⟨hSNd, hSLen, hRNd, hRLen⟩ := hValid
  let rG := fullReceiverOpprfGame recvIn D fun seed dummies rTag rPay =>
    OPPRF.rsOpprfFsSenderDealerRealReceiver (C' + 1) simS baseOkvs progOkvs
      (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
      (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
  let h1G := fullReceiverOpprfGame recvIn D fun seed dummies rTag rPay =>
    MPC.twoPartyIdealPROM (OPPRF.rsOpprfFunctionality (C' + 1) (nS * p.numHashes) p.numBins) 1
      (OPPRF.rsOpprfFullSimReceiver (C' + 1) simS baseOkvs progOkvs baseSeedComp progSeedComp)
      (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
      (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
  let iG := fullReceiverIdealGame S deriveQueryKey baseOkvs progOkvs simS baseSeedComp progSeedComp
    recvIn D senderIn
  rw [Game.oracleDistAdvantage]
  refine Game.advantage_le_min_one_toNNReal (CloseTo.symm ?_)
  have hpeel := peel_good_cuckoo_closeTo S deriveQueryKey senderIn recvIn hRNd hRLen
    (hColl senderIn recvIn hValid) rG iG
    (ε := (OPPRF.rsOpprfReceiverBound (C' + 1) baseOkvs progOkvs qD : ℝ≥0∞) +
      (p.numBins : ℝ≥0∞) / Fintype.card F)
    fun seed table hPlace hInj dummies hDum hrBinInj => by
      refine CloseTo.trans (ν := h1G seed dummies) ?_ ?_
      · dsimp only [rG, h1G, fullReceiverOpprfGame]
        peel_binds rTag rPay
        exact (Game.closeTo_iff_coe_advantage_le.mpr (ENNReal.coe_le_coe.mpr
          (OPPRF.rsOpprf_fsVoleSender_privacy_prom_bound (C := C' + 1) simS baseOkvs progOkvs
            baseSeedComp progSeedComp hbaseSeed hprogSeed _ _
            ⟨circuitPSIVoleSenderIn_keys_injective S deriveQueryKey seed senderIn recvIn hSNd hSLen
              hInj rTag rPay, by simpa only [opprfReceiverQueries, hPlace]⟩ qD _
            fun ⟨_, ⟨_, _⟩⟩ => by simpa only [fullReceiverWrapDist, zero_add] using
              (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => hD _))).symm
      · dsimp only [iG, fullReceiverIdealGame]
        convert (receiverJoint_good_closeTo S deriveQueryKey senderIn recvIn hRNd seed table
          hPlace hInj dummies hDum).bind_left
          (fullReceiverPost S deriveQueryKey baseOkvs progOkvs simS baseSeedComp progSeedComp
            recvIn D seed dummies) using 1
        simp only [h1G, fullReceiverOpprfGame, fullReceiverPost, fullReceiverWrapDist,
          Game.runOracleDistinguisher, MPC.twoPartyIdealPROM, OPPRF.rsOpprfFunctionality,
          MPC.twoPartyTuple, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ← PMF.uniformOfFintype_prod,
          uniform_packOpprfBinAns, pmf_norm]
        simp_rw [unpack_rsOpprfIdealOut_eq_opprfAnsFn S deriveQueryKey seed senderIn recvIn hSLen
          dummies, packOpprfBinAns_opprfAnsFn S deriveQueryKey seed senderIn recvIn hSLen dummies]
        pmf_swap
  convert hpeel using 1
  · simp only [Game.runOracleDistinguisher, circuitPSIVoleFsSenderDealerRealReceiver,
      circuitPSIVoleOfVoleCore, OPPRF.rsOpprfFsSenderDealerRealReceiver,
      idealEqMuxDist, rG, fullReceiverOpprfGame, fullReceiverWrapDist, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_uniform, pmf_norm]
    pmf_swap
  · simp only [Game.runOracleDistinguisher, MPC.twoPartyIdealPROM,
      circuitPSIFunctionalityComp_eval S cseedComp hcseed, circuitPSIFunctionality,
      circuitPSIVoleFullSimReceiver, OPPRF.rsOpprfFullSimReceiver, iG, fullReceiverIdealGame,
      fullReceiverPost, MPC.twoPartyTuple_one, Fin.isValue, ProbOracleComp.runWith_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, List.nil_append,
      ← PMF.uniformOfFintype_prod, pmf_norm, PMF.bind_const]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
  · simp only [circuitPSIHybridBound, hSLen]
    ac_rfl

end FieldTheorems

/-! ### 4. Generic statistical `VOLERealization` composition lifts -/

section VoleRealizationLifts

variable {ID F CSeed SeedBase SeedProg : Type} [CommRing F] [Fintype F] [DecidableEq F]
  {p : CuckooParams}

section TailHelpers

variable {Tr View : Type} (S : CuckooScheme ID CSeed p)
  (deriveQueryKey : CSeed → Fin p.numHashes → ID → F) (nS C' : ℕ) {mBase mProg : ℕ}
  (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
  (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
  (cseedComp : ProbComp CSeed) (baseSeedComp : ProbComp SeedBase)
  (progSeedComp : ProbComp SeedProg) (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
  (proj : CircuitPSIVoleExec ID F CSeed SeedBase SeedProg p C' mBase mProg → Tr → View)
  (D : View × ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
    ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)

private noncomputable def circuitPSIVoleDistTail :
    VOLECorrelation F mBase × Tr → ProbComp Bool := fun ⟨c, tr⟩ => do
  let memo := Cslib.memoize fun _ : OPPRF.RsOpprfQuery F F => ProbComp.uniform F
  let seed ← cseedComp
  let dummies ← ProbComp.uniform (Fin p.numBins → F)
  let rTag ← ProbComp.uniform (Fin p.numBins → F)
  let rPay ← ProbComp.uniform (Fin p.numBins → Fin C' → F)
  let seedBase ← baseSeedComp
  let seedProg ← progSeedComp
  let ⟨opExec, cache⟩ ← ((OPPRF.rsOpprfCoreProg (C' + 1) baseOkvs progOkvs
    (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
    (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) c seedBase seedProg).runState
      memo).run []
  let out₀ ← ProbComp.uniform (Fin p.numBins → Bool × (Fin C' → F))
  let out₁ := eqMuxOut1Fn p rTag rPay (unpackOpprfBinAns opExec.outR) out₀
  let exec : CircuitPSIVoleExec ID F CSeed SeedBase SeedProg p C' mBase mProg :=
    ⟨⟨senderIn, seed, rTag, rPay, opExec.vole.receiverView, opExec.seedBase, opExec.seedProg,
        opExec.maskedBase, opExec.cosetMask, out₀⟩,
     ⟨recvIn, seed, dummies, opExec.vole.senderView, opExec.seedBase, opExec.seedProg,
        opExec.progTable, unpackOpprfBinAns opExec.outR, out₁⟩, out₀, out₁⟩
  let ⟨b, _⟩ ← ((D (proj exec tr, (exec.out₀, exec.out₁))).runState memo).run cache
  return b

private theorem eval_circuitPSIVoleDistTail {α : Type}
    (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (μ : ProbComp α) (f : α → VOLECorrelation F mBase × Tr) :
    ProbComp.eval (μ >>= fun a =>
        circuitPSIVoleDistTail S deriveQueryKey nS C' baseOkvs progOkvs cseedComp baseSeedComp
          progSeedComp senderIn recvIn proj D (f a)) =
      Game.runOracleDistinguisher
        (Cslib.memoize fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F)
        ((ProbComp.eval μ).bind fun a =>
          let ⟨c, tr⟩ := f a
          (circuitPSIVoleOfVoleCore S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn
            c).map fun ⟨exec, cache⟩ => ((proj exec tr, (exec.out₀, exec.out₁)), cache)) D := by
  simp only [circuitPSIVoleDistTail, circuitPSIVoleOfVoleCore, OPPRF.rsOpprfOfVoleCore,
    idealEqMuxDist, Game.runOracleDistinguisher, pmf_norm, ProbOracleComp.eval_runState,
    ProbComp.eval_memoize, ProbComp.eval_uniform, hcseed, hbaseSeed, hprogSeed,
    Function.comp_def, PMF.map]
  rfl

end TailHelpers

/-- **Statistical (all-distinguisher) corrupt-sender full joint NPROM composition for any
`VOLERealization`:** over `[CommRing F]`, composing `V` (`fsVoleCorruptReceiverAdvantage ≤ εV` for
all `ProbComp Bool` distinguishers) with `simR` gives NPROM bound `εV + circuitPSIVoleSenderBound`.
-/
theorem circuitPSIVole_of_vole_sender_nprom_bound [DecidableEq ID] {TrS TrR : Type}
    {nS C' mBase mProg : ℕ} (V : VOLERealization F mBase TrS TrR)
    (simR : F → ProbComp (VOLEReceiverSimOut F mBase TrR)) {εV : ℝ≥0}
    (hV : ∀ D', fsVoleCorruptReceiverAdvantage V simR D' ≤ εV) (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (cseedComp : ProbComp CSeed) (baseSeedComp : ProbComp SeedBase)
    (progSeedComp : ProbComp SeedProg) (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (keyCollErr : List (ID × (Fin C' → F)) → List ID → ℝ≥0∞)
    (hColl : ∀ senderIn recvIn, CircuitPSIVoleValid S nS senderIn recvIn →
      S.seedDist.toOuterMeasure
        {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
          (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤
        keyCollErr senderIn recvIn) :
    MPC.TwoPartyNPROMAdvBound
      (circuitPSIVoleRealSenderOfVole S deriveQueryKey nS C' baseOkvs progOkvs V)
      (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 0
      (circuitPSIVoleFullSimSender (ID := ID) (F := F) (CSeed := CSeed) p C' mBase mProg
        simR baseSeedComp progSeedComp)
      (CircuitPSIVoleValid S nS)
      (fun senderIn recvIn _ _ =>
        εV + circuitPSIVoleSenderBound F S (keyCollErr senderIn recvIn) nS C' baseOkvs progOkvs) :=
  by
  intro senderIn recvIn hValid qD D hD
  let proj (exec : CircuitPSIVoleExec ID F CSeed SeedBase SeedProg p C' mBase mProg) (trR : TrR) :
      CircuitPSIVoleFullSenderView ID F CSeed SeedBase SeedProg TrR p C' mBase mProg :=
    ⟨exec.senderView, trR⟩
  let exp := circuitPSIVoleDistTail S deriveQueryKey nS C' baseOkvs progOkvs cseedComp
    baseSeedComp progSeedComp senderIn recvIn proj D
  rw [Game.oracleDistAdvantage, Game.advantage_comm]
  simpa only [exp, eval_circuitPSIVoleDistTail S deriveQueryKey nS C' baseOkvs progOkvs cseedComp
      baseSeedComp progSeedComp senderIn recvIn proj D hcseed hbaseSeed hprogSeed V.exec
      (fun o => (o.corr, o.receiverTranscript)),
    circuitPSIVoleRealSenderOfVole, circuitPSIVoleRealJointOfVole, PMF.map_bind, PMF.map_comp,
    Function.comp_def, proj] using
    (fsVoleHybrid_corruptReceiver_le V simR exp _).trans (add_le_add (hV exp) (by
      rw [show (fsVoleCorruptReceiverIdeal F simR >>= exp).eval = _ from
          eval_circuitPSIVoleDistTail S deriveQueryKey nS C' baseOkvs progOkvs cseedComp
            baseSeedComp progSeedComp senderIn recvIn proj D hcseed hbaseSeed hprogSeed
            (fsVoleCorruptReceiverIdeal F simR) id,
        Game.advantage_comm]
      exact circuitPSIVole_fsVoleReceiver_sender_nprom_bound S deriveQueryKey baseOkvs progOkvs
        simR cseedComp baseSeedComp progSeedComp hcseed hbaseSeed hprogSeed keyCollErr hColl
        senderIn recvIn hValid qD D hD))

end VoleRealizationLifts

section VoleRealizationFieldLift

/-- **Statistical (all-distinguisher) corrupt-receiver full joint PROM composition for any
`VOLERealization`:** over `[Field F]`, composing `V` (`fsVoleCorruptSenderAdvantage ≤ εV` for all
`ProbComp Bool` distinguishers) with `simS` gives PROM bound `εV + circuitPSIVoleReceiverBound`
(zero marginal-`v` penalty). -/
theorem circuitPSIVole_of_vole_receiver_prom_bound {ID F CSeed SeedBase SeedProg TrS TrR : Type}
    [DecidableEq ID] [Field F] [Fintype F] [DecidableEq F] {p : CuckooParams}
    {nS C' mBase mProg : ℕ} (V : VOLERealization F mBase TrS TrR)
    (simS : ProbComp (VOLESenderSimOut F mBase TrS)) {εV : ℝ≥0}
    (hV : ∀ D', fsVoleCorruptSenderAdvantage V simS D' ≤ εV) (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (cseedComp : ProbComp CSeed) (baseSeedComp : ProbComp SeedBase)
    (progSeedComp : ProbComp SeedProg) (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (keyCollErr : List (ID × (Fin C' → F)) → List ID → ℝ≥0∞)
    (hColl : ∀ senderIn recvIn, CircuitPSIVoleValid S nS senderIn recvIn →
      S.seedDist.toOuterMeasure
        {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
          (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤
        keyCollErr senderIn recvIn) :
    MPC.TwoPartyPROMAdvBound
      (circuitPSIVoleRealReceiverOfVole S deriveQueryKey nS C' baseOkvs progOkvs V)
      (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 1
      (circuitPSIVoleFullSimReceiver simS S deriveQueryKey nS C' baseOkvs progOkvs
        baseSeedComp progSeedComp)
      (CircuitPSIVoleValid S nS)
      (fun senderIn recvIn qD _ =>
        εV + circuitPSIVoleReceiverBound F S (keyCollErr senderIn recvIn)
          nS C' baseOkvs progOkvs qD) := by
  intro senderIn recvIn hValid qD D hD
  let proj (exec : CircuitPSIVoleExec ID F CSeed SeedBase SeedProg p C' mBase mProg) (trS : TrS) :
      CircuitPSIVoleFullReceiverView ID F CSeed SeedBase SeedProg TrS p C' mBase mProg :=
    ⟨exec.receiverView, trS⟩
  let exp := circuitPSIVoleDistTail S deriveQueryKey nS C' baseOkvs progOkvs cseedComp
    baseSeedComp progSeedComp senderIn recvIn proj D
  rw [Game.oracleDistAdvantage, Game.advantage_comm]
  simpa only [exp, eval_circuitPSIVoleDistTail S deriveQueryKey nS C' baseOkvs progOkvs cseedComp
      baseSeedComp progSeedComp senderIn recvIn proj D hcseed hbaseSeed hprogSeed V.exec
      (fun o => (o.corr, o.senderTranscript)),
    circuitPSIVoleRealReceiverOfVole, circuitPSIVoleRealJointOfVole, PMF.map_bind, PMF.map_comp,
    Function.comp_def, proj] using
    (fsVoleHybrid_corruptSender_le V simS exp _).trans (add_le_add (hV exp) (by
      rw [show (fsVoleCorruptSenderIdeal F simS >>= exp).eval = _ from
          eval_circuitPSIVoleDistTail S deriveQueryKey nS C' baseOkvs progOkvs cseedComp
            baseSeedComp progSeedComp senderIn recvIn proj D hcseed hbaseSeed hprogSeed
            (fsVoleCorruptSenderIdeal F simS) id,
        Game.advantage_comm]
      exact circuitPSIVole_fsVoleSender_receiver_prom_bound S deriveQueryKey baseOkvs progOkvs simS
        cseedComp baseSeedComp progSeedComp hcseed hbaseSeed hprogSeed keyCollErr hColl senderIn
        recvIn hValid qD D hD))

end VoleRealizationFieldLift

/-! ### 5. Concrete `ZMod 199` (`C' = 1`, `C = 2`) non-vacuity witnesses -/

section Witnesses

private noncomputable def witness199Scheme :
    CuckooScheme (Fin 3) (Fin 2 × Fin 3 → ZMod 199) ⟨2, 2 + 2⟩ :=
  CuckooScheme.ofCuckooHashPair (isCuckooHashPair_le_two
    (PMF.uniformOfFintype (Fin 2 × Fin 3 → ZMod 199))
    (fun _ x => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩)
    (fun _ x => ⟨(x.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) le_rfl Nat.zero_lt_one)
private def witness199Derive : (Fin 2 × Fin 3 → ZMod 199) → Fin 2 → Fin 3 → ZMod 199 :=
  fun f l x => f (l, x)
private noncomputable def witness199BaseOkvs :=
  letI : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  SeededLinearOKVS.ofVandermonde (ZMod 199) (le_refl (2 + 2))
private noncomputable def witness199ProgOkvs :=
  letI : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  SeededLinearOKVS.ofVandermonde (ZMod 199) (le_refl (1 * 2))
private def witness199SenderIn : List (Fin 3 × (Fin 1 → ZMod 199)) := [(0, fun _ => 5)]
private def witness199RecvIn : List (Fin 3) := [0, 1]
private noncomputable def witness199KColl (s : List (Fin 3 × (Fin 1 → ZMod 199)))
    (r : List (Fin 3)) : ℝ≥0∞ :=
  ((Nat.choose (2 * (s.length + r.length)) 2 : ℕ) : ℝ≥0∞) * (199 : ℝ≥0∞)⁻¹

private theorem witness199_hColl (s : List (Fin 3 × (Fin 1 → ZMod 199))) (r : List (Fin 3)) :
    witness199Scheme.seedDist.toOuterMeasure
      {θ | ¬ Set.InjOn (Function.uncurry (witness199Derive θ))
        (Set.univ ×ˢ {x | x ∈ s.map Prod.fst ∨ x ∈ r})} ≤ witness199KColl s r := by
  simpa only [witness199KColl, List.length_map, ZMod.card, Nat.cast_ofNat] using
    toOuterMeasure_not_queryKeyInjOn_le (p := ⟨2, 2 + 2⟩) (by
      rw [witness199Scheme, CuckooScheme.ofCuckooHashPair_seedDist,
        show (fun θ => Function.uncurry (witness199Derive θ)) = id by funext θ ⟨l, x⟩; rfl]
      exact (isDeltaUniversalHash_uniformOfFintype (X := Fin 2 × Fin 3)
        (G := ZMod 199)).isUniversalHash) (s.map Prod.fst) r

private theorem witness199_valid :
    CircuitPSIVoleValid witness199Scheme 1 witness199SenderIn witness199RecvIn :=
  ⟨by decide, rfl, by decide, by rw [witness199Scheme, CuckooScheme.ofCuckooHashPair_maxItems]
                                 decide⟩

private theorem witness199_bounds :
    circuitPSIVoleCorrectBound (ZMod 199) witness199Scheme
        (witness199KColl witness199SenderIn witness199RecvIn) 1 1
        witness199BaseOkvs witness199ProgOkvs = ((295 / 398 : ℝ≥0) : ℝ≥0∞) ∧
      circuitPSIVoleReceiverBound (ZMod 199) witness199Scheme
        (witness199KColl witness199SenderIn witness199RecvIn) 1 1
        witness199BaseOkvs witness199ProgOkvs 1 < 1 := by
  have : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  have h199 : (199 : ℝ≥0) ≠ 0 := by norm_num
  have h2 : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hcorr : circuitPSIVoleCorrectBound (ZMod 199) witness199Scheme
      (witness199KColl witness199SenderIn witness199RecvIn) 1 1
      witness199BaseOkvs witness199ProgOkvs = ((295 / 398 : ℝ≥0) : ℝ≥0∞) := by
    simp only [circuitPSIVoleCorrectBound, circuitPSIHybridBound, OPPRF.rsOpprfCorrectBound,
      witness199KColl, witness199SenderIn, witness199RecvIn, witness199Scheme, witness199BaseOkvs,
      witness199ProgOkvs, CuckooScheme.ofCuckooHashPair_failBound, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, List.length_cons, List.length_nil, ZMod.card,
      show ¬ (1 + 1 : ℕ) ≤ 1 by decide, ↓reduceIte, zero_add]
    rw [show Nat.choose (2 * (0 + 1 + (0 + 1 + 1))) 2 = 15 by decide,
      show (2 + 2) * (1 * 2) = 8 by decide, show (2 + 2 : ℕ) = 4 by decide,
      show Nat.choose 4 2 = 6 by decide]
    simpa only [div_eq_mul_inv, one_mul, ENNReal.coe_add, ENNReal.coe_mul,
      ENNReal.coe_inv h2, ENNReal.coe_inv h199, ENNReal.coe_ofNat, Nat.cast_ofNat] using
      (show (((2 : ℝ≥0)⁻¹ + 15 * 199⁻¹ + 8 * 199⁻¹ + 4 * 199⁻¹ + 6 * 199⁻¹ + 15 * 199⁻¹ : ℝ≥0) :
          ℝ≥0∞) = ((295 / 398 : ℝ≥0) : ℝ≥0∞) by exact_mod_cast (by norm_num :
        (2 : ℝ≥0)⁻¹ + 15 * 199⁻¹ + 8 * 199⁻¹ + 4 * 199⁻¹ + 6 * 199⁻¹ + 15 * 199⁻¹ = 295 / 398))
  refine ⟨hcorr, ?_⟩
  have hraw : circuitPSIHybridBound (ZMod 199) (ZMod 199) witness199Scheme
      (witness199KColl witness199SenderIn witness199RecvIn) 1 +
      (Nat.choose (2 + 2) 2 : ℝ≥0∞) / Fintype.card (ZMod 199) +
      (OPPRF.rsOpprfReceiverBound (1 + 1) witness199BaseOkvs witness199ProgOkvs 1 : ℝ≥0∞) < 1 := by
    rw [show (OPPRF.rsOpprfReceiverBound (1 + 1) witness199BaseOkvs witness199ProgOkvs 1 : ℝ≥0∞) =
        OPPRF.rsOpprfCorrectBound (1 + 1) witness199BaseOkvs witness199ProgOkvs +
          ((5 / 199 : ℝ≥0) : ℝ≥0∞) by
      simp only [OPPRF.rsOpprfReceiverBound, OPPRF.rsOpprfCorrectBound, witness199BaseOkvs,
        witness199ProgOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound, ZMod.card,
        show ¬ (1 + 1 : ℕ) ≤ 1 by decide, ↓reduceIte, min_eq_left zero_le_one,
        ENNReal.toNNReal_zero, zero_add, Nat.cast_ofNat, ENNReal.coe_add, ENNReal.coe_div h199,
        ENNReal.coe_natCast, ENNReal.coe_ofNat]
      rw [show 1 * 2 + 1 + 1 * (1 * 2) = 5 by decide, Nat.cast_ofNat],
      ← add_assoc, ← circuitPSIVoleCorrectBound, hcorr, ← ENNReal.coe_add, ← ENNReal.coe_one,
      ENNReal.coe_lt_coe]
    norm_num
  rw [circuitPSIVoleReceiverBound, min_eq_left hraw.le]
  exact (ENNReal.toNNReal_lt_toNNReal (ne_top_of_lt hraw) ENNReal.one_ne_top).mpr hraw

/-- Concrete `C' = 1` (`C = 2`) witness over `ZMod 199` on `voleIdealComp` (`εV = 0`): TV and
sender NPROM `295 / 398 < 1`, receiver PROM `305 / 398 < 1` at `qD = 1`. -/
private example :
    letI : Fact (Nat.Prime 199) := ⟨by norm_num⟩
    let V : VOLERealization (ZMod 199) (2 + 2) PUnit PUnit :=
      ⟨voleIdealComp (ZMod 199) (2 + 2) >>= fun c => pure ⟨c, PUnit.unit, PUnit.unit⟩⟩
    let simR : ZMod 199 → ProbComp (VOLEReceiverSimOut (ZMod 199) (2 + 2) PUnit) :=
      fun _ => ProbComp.uniform (Fin (2 + 2) → ZMod 199) >>= fun w => pure ⟨w, PUnit.unit⟩
    let simS : ProbComp (VOLESenderSimOut (ZMod 199) (2 + 2) PUnit) :=
      ProbComp.uniform (Fin (2 + 2) → ZMod 199) >>= fun u =>
        ProbComp.uniform (Fin (2 + 2) → ZMod 199) >>= fun v => pure ⟨u, v, PUnit.unit⟩
    let k0 := witness199KColl witness199SenderIn witness199RecvIn
    let εC := circuitPSIVoleCorrectBound (ZMod 199) witness199Scheme k0 1 1 witness199BaseOkvs
      witness199ProgOkvs
    εC < 1 ∧ circuitPSIVoleSenderBound (ZMod 199) witness199Scheme k0 1 1 witness199BaseOkvs
        witness199ProgOkvs < 1 ∧
      circuitPSIVoleReceiverBound (ZMod 199) witness199Scheme k0 1 1 witness199BaseOkvs
        witness199ProgOkvs 1 < 1 ∧
      CloseTo (circuitPSIVoleRealOutputsOfVole witness199Scheme witness199Derive 1 1
          witness199BaseOkvs witness199ProgOkvs V witness199SenderIn witness199RecvIn)
        (circuitPSIFunctionality (Fin 1 → ZMod 199) witness199Scheme witness199SenderIn
          witness199RecvIn) εC ∧
      MPC.TwoPartyNPROMAdvBound (circuitPSIVoleRealSenderOfVole witness199Scheme witness199Derive 1
          1 witness199BaseOkvs witness199ProgOkvs V)
        (circuitPSIFunctionalityComp (F := ZMod 199) witness199Scheme 1
          (ProbComp.uniform (Fin 2 × Fin 3 → ZMod 199))) 0
        (circuitPSIVoleFullSimSender (ID := Fin 3) (F := ZMod 199)
          (CSeed := Fin 2 × Fin 3 → ZMod 199) ⟨2, 2 + 2⟩ 1 (2 + 2) (1 * 2) simR (pure ()) (pure ()))
        (CircuitPSIVoleValid witness199Scheme 1)
        (fun s r _ _ => 0 + circuitPSIVoleSenderBound (ZMod 199) witness199Scheme
          (witness199KColl s r) 1 1 witness199BaseOkvs witness199ProgOkvs) ∧
      MPC.TwoPartyPROMAdvBound (circuitPSIVoleRealReceiverOfVole witness199Scheme witness199Derive 1
          1 witness199BaseOkvs witness199ProgOkvs V)
        (circuitPSIFunctionalityComp (F := ZMod 199) witness199Scheme 1
          (ProbComp.uniform (Fin 2 × Fin 3 → ZMod 199))) 1
        (circuitPSIVoleFullSimReceiver simS witness199Scheme witness199Derive 1 1
          witness199BaseOkvs witness199ProgOkvs (pure ()) (pure ()))
        (CircuitPSIVoleValid witness199Scheme 1)
        (fun s r qD _ => 0 + circuitPSIVoleReceiverBound (ZMod 199) witness199Scheme
          (witness199KColl s r) 1 1 witness199BaseOkvs witness199ProgOkvs qD) := by
  have : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  intro V simR simS k0 εC
  obtain ⟨hCorrEq, hRecvLt⟩ := witness199_bounds
  have hCorrLt : εC < 1 := by
    rw [show εC = ((295 / 398 : ℝ≥0) : ℝ≥0∞) from hCorrEq, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num
  have hBad : (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid} = 0 :=
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <| Set.disjoint_left.mpr fun out hmem
      (h : ¬ out.corr.Valid) => by
        supp_cases hmem [V, eval_voleIdealComp] with ⟨c, hc, rfl⟩
        exact h (valid_of_mem_support_voleIdealDist hc)
  have hV_R : ∀ D', fsVoleCorruptReceiverAdvantage V simR D' ≤ 0 := fun D' => by
    rw [fsVoleCorruptReceiverAdvantage, show ProbComp.eval (V.exec >>= fun out =>
        D' (out.corr, out.receiverTranscript)) =
        ProbComp.eval (fsVoleCorruptReceiverIdeal (ZMod 199) simR >>= D') by
      simp only [V, simR, fsVoleCorruptReceiverIdeal, eval_voleIdealComp, ProbComp.eval_uniform,
        pmf_norm]
      rw [voleIdealDist_receiver_indep_u (ZMod 199) (2 + 2)]
      simp only [pmf_norm], Game.advantage_self]
  have hV_S : ∀ D', fsVoleCorruptSenderAdvantage V simS D' ≤ 0 := fun D' => by
    rw [fsVoleCorruptSenderAdvantage, show ProbComp.eval (V.exec >>= fun out =>
        D' (out.corr, out.senderTranscript)) =
        ProbComp.eval (fsVoleCorruptSenderIdeal (ZMod 199) simS >>= D') by
      simp only [V, simS, fsVoleCorruptSenderIdeal, eval_voleIdealComp, voleIdealDist,
        ProbComp.eval_uniform, pmf_norm], Game.advantage_self]
  have hcs : ProbComp.eval (ProbComp.uniform (Fin 2 × Fin 3 → ZMod 199)) =
      witness199Scheme.seedDist := by
    rw [ProbComp.eval_uniform, witness199Scheme, CuckooScheme.ofCuckooHashPair_seedDist]
  exact ⟨hCorrLt, by
      rw [circuitPSIVoleSenderBound, show witness199BaseOkvs.failBound = 0 from rfl, add_zero,
        min_eq_left hCorrLt.le]
      exact (ENNReal.toNNReal_lt_toNNReal (ne_top_of_lt hCorrLt) ENNReal.one_ne_top).mpr hCorrLt,
    hRecvLt, by
      simpa only [hBad, zero_add] using circuitPSIVole_correct_closeTo_of_vole witness199Scheme
        witness199Derive witness199BaseOkvs witness199ProgOkvs V witness199SenderIn
        witness199RecvIn witness199_valid (witness199_hColl witness199SenderIn witness199RecvIn),
    circuitPSIVole_of_vole_sender_nprom_bound V simR hV_R witness199Scheme witness199Derive
      witness199BaseOkvs witness199ProgOkvs _ _ _ hcs
      (by simp [witness199BaseOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
      (by simp [witness199ProgOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
      witness199KColl (fun s r _ => witness199_hColl s r),
    circuitPSIVole_of_vole_receiver_prom_bound V simS hV_S witness199Scheme witness199Derive
      witness199BaseOkvs witness199ProgOkvs _ _ _ hcs
      (by simp [witness199BaseOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
      (by simp [witness199ProgOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
      witness199KColl (fun s r _ => witness199_hColl s r)⟩

/-- Concrete `C' = 1` (`C = 2`) witness on a `1 / 16`-failing `VOLERealization` over `ZMod 199`:
`0 < badProb ≤ 1 / 16` and TV correctness bound `1 / 16 + 295 / 398 = 2559 / 3184 < 1`. -/
private example :
    let corruptCorr : VOLECorrelation (ZMod 199) (2 + 2) → VOLECorrelation (ZMod 199) (2 + 2) :=
      fun c => { c with w := fun i => if i = 0 then c.w 0 + 1 else c.w i }
    let V : VOLERealization (ZMod 199) (2 + 2) PUnit PUnit :=
      ⟨voleIdealComp (ZMod 199) (2 + 2) >>= fun c => ProbComp.uniform (Fin 16) >>= fun r =>
        pure ⟨if r = 0 then corruptCorr c else c, PUnit.unit, PUnit.unit⟩⟩
    let badProb := (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid}
    0 < badProb ∧ badProb ≤ 1 / 16 ∧
      CloseTo (circuitPSIVoleRealOutputsOfVole witness199Scheme witness199Derive 1 1
          witness199BaseOkvs witness199ProgOkvs V witness199SenderIn witness199RecvIn)
        (circuitPSIFunctionality (Fin 1 → ZMod 199) witness199Scheme witness199SenderIn
          witness199RecvIn) (2559 / 3184 : ℝ≥0∞) ∧
      (2559 / 3184 : ℝ≥0∞) < 1 := by
  intro corruptCorr V badProb
  have hBad : badProb = (1 : ℝ≥0∞) / 16 := by
    simp only [badProb, V, eval_voleIdealComp, ProbComp.eval_uniform, pmf_norm]
    rw [PMF.toOuterMeasure_bind_apply]
    refine (tsum_congr fun c => ?_).trans (by
      rw [ENNReal.tsum_mul_right, (voleIdealDist (ZMod 199) (2 + 2)).tsum_coe, one_mul, one_div])
    by_cases hcs : c ∈ (voleIdealDist (ZMod 199) (2 + 2)).support
    · have hc := valid_of_mem_support_voleIdealDist hcs
      have hnc : ¬ (corruptCorr c).Valid := fun h =>
        absurd (by simpa only [corruptCorr, ↓reduceIte, hc 0, add_eq_left] using h 0 :
          (1 : ZMod 199) = 0) (by decide)
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single (0 : Fin 16)]
      · simp [PMF.uniformOfFintype_apply, hnc]
      · intro r hr
        simp [hr, hc]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hcs]
  have h116 : (1 : ℝ≥0∞) / 16 = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  have h2559 : (2559 : ℝ≥0∞) / 3184 = ((2559 / 3184 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  have htv := circuitPSIVole_correct_closeTo_of_vole witness199Scheme witness199Derive
    witness199BaseOkvs witness199ProgOkvs V witness199SenderIn witness199RecvIn witness199_valid
    (witness199_hColl witness199SenderIn witness199RecvIn)
  dsimp only at htv
  rw [show (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid} = badProb from rfl,
    hBad, witness199_bounds.1, h116, ← ENNReal.coe_add,
    show ((1 / 16 + 295 / 398 : ℝ≥0) : ℝ≥0∞) = (2559 / 3184 : ℝ≥0∞) by
      rw [h2559]
      exact_mod_cast (by norm_num : (1 / 16 : ℝ≥0) + 295 / 398 = 2559 / 3184)] at htv
  refine ⟨by rw [hBad, h116, ← ENNReal.coe_zero, ENNReal.coe_lt_coe]; norm_num, by rw [hBad],
    htv, by rw [h2559, ← ENNReal.coe_one, ENNReal.coe_lt_coe]; norm_num⟩

end Witnesses

end Cslib.Crypto.Protocols.CircuitPSI
