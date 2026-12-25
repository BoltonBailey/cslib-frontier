/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.CircuitPSI.Hybrid
public import CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.HashFamily.Uniform
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.NormNum.Prime -- shake: keep

/-!
# Composed `(F_VOLE, PROM, F_EQ)`-Hybrid Semi-Honest Circuit-PSI

Instantiates the `F_OPPRF` sub-functionality of `(F_OPPRF, F_EQ)`-hybrid Circuit-PSI
(`CslibFrontier.Crypto.Protocols.CircuitPSI.Hybrid`) with the two-stage Rindal–Schoppmann
ideal-VOLE OPPRF (`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann`), motivated by the
VOLE-based Circuit-PSI construction of [RindalSchoppmann2021] and
[GarimellaPinkasRosulekTrieuYanai2021]. This is an original formalization; no correspondence to a
numbered theorem of the cited papers is claimed.

Given a stash-0 Cuckoo hashing scheme `S : CuckooScheme ID CSeed p`, a domain-separated query-key
derivation `deriveQueryKey : CSeed → Fin p.numHashes → ID → F`, a Stage-1 base OKVS
`baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase`, and a Stage-2 programmed OKVS
`progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg`:

1. A shared Cuckoo seed `seed ← S.seedDist` is sampled; the sender (party 0) samples uniform
   per-bin equality tags `rTag : Fin p.numBins → F` and additive payload masks
   `rPay : Fin p.numBins → Fin C' → F`, while the receiver (party 1) samples uniform empty-bin
   dummy keys `dummies : Fin p.numBins → F`.
2. The sender packs its `nS * p.numHashes` simple-hash `(queryKey, (rTag b, v - rPay b))` entries
   into a `(C' + 1)`-column `OPPRF.RsOpprfSenderInput` (`circuitPSIVoleSenderIn`), and both parties
   execute `OPPRF.rsOpprfRealJoint (C' + 1) baseOkvs progOkvs` against a fresh lazy random oracle
   on the receiver's `p.numBins` Cuckoo query keys `opprfReceiverQueries`.
3. Both parties unpack the `(C' + 1)`-column OPPRF output into per-bin `(tag, payload)` pairs
   (`unpackOpprfBinAns`) and invoke the ideal equality-mux gate `idealEqMuxDist` to obtain
   XOR/additive secret shares `(out₀, out₁)` of `(1[y_b ∈ senderIn], payload(y_b))` per bin.

All three headline bounds are proved by black-box composition of `OPPRF.RindalSchoppmann` and
`CircuitPSI.Hybrid` under a single peel of the Cuckoo/query-key/dummy/bin-injectivity setup event
(no double-counting of `S.failBound`, `keyCollErr`, or dummy collisions).

## Scope and limitations

* **Hybrid `(F_VOLE, PROM, F_EQ)` model:** Ideal VOLE (`voleIdealDist`) and ideal equality-mux
  (`idealEqMuxDist`) are modeled as ideal `PMF` gates; instantiating `F_VOLE` with Silent-VOLE /
  Gilboa Base-VOLE and instantiating `F_EQ` are separate downstream compositions (tracked under
  #13167).
* **Ring vs. field hypotheses:** Definitions, TV output correctness
  (`circuitPSIVole_correct_closeTo`), and full joint corrupt-sender NPROM security
  (`circuitPSIVole_sender_nprom_bound`) hold over any finite `[CommRing F]`. Full joint
  corrupt-receiver PROM security (`circuitPSIVole_receiver_prom_bound`) requires `[Field F]`,
  inherited from `OPPRF.rsOpprf_ideal_sender_privacy_prom_bound`.
* **Black-box `baseOkvs.failBound` factor in corrupt-sender NPROM security:**
  `circuitPSIVole_sender_nprom_bound` composes `OPPRF.rsOpprf_correct_closeTo` (to decouple `out₁`
  from the OPPRF output) with `OPPRF.rsOpprf_ideal_receiver_marginal_privacy_nprom_bound` (to
  simulate `maskedBase`), incurring `baseOkvs.failBound` once in each step (zero for zero-failure
  OKVSes such as `SeededLinearOKVS.ofVandermonde`).
* **Omitted deterministic RO-derived RS-OPPRF view fields:** `CircuitPSIVoleSenderView` and
  `CircuitPSIVoleReceiverView` inherit the omitted RO-recomputable intermediate fields documented
  in `CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Basic` (recomputable from the view
  plus the random oracle).
* **Fixed valid inputs and concrete query-bounded security:** Sender items must satisfy
  `(senderIn.map Prod.fst).Nodup` and `senderIn.length = nS` (matching `progOkvs` capacity
  `nS * p.numHashes`; `nS` is a public protocol parameter), and receiver items must satisfy
  `recvIn.Nodup` and `recvIn.length ≤ S.maxItems` (`CircuitPSIVoleValid`). Both parties receive
  explicit leakage `seed : CSeed` from `circuitPSIFunctionalityComp`. Distinguishers are
  query-bounded (`IsQueryBounded qD`) but computationally unbounded, simulators carry no
  `IsOraclePPT` certificate, and bounds are concrete rather than asymptotic `Negligible`
  (efficiency tracking under #5293).

## Main definitions

* `Cslib.Crypto.Protocols.CircuitPSI.binAnsEquiv`,
  `Cslib.Crypto.Protocols.CircuitPSI.packOpprfBinAns`,
  `Cslib.Crypto.Protocols.CircuitPSI.unpackOpprfBinAns`: bijection packing per-bin `(tag, payload)`
  pairs into `(C' + 1)`-column OPPRF vectors.
* `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSIVoleValid`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleSenderIn`: input validity predicate and sender
  query-table packing into `OPPRF.RsOpprfSenderInput`.
* `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSIVoleSenderView`,
  `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSIVoleReceiverView`,
  `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSIVoleExec`: party views and full protocol execution
  record.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleRealJoint`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleRealOutputs`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleRealSender`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleRealReceiver`: composed lazy-RO real execution
  and output/corrupt-party projections.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIFunctionalityComp`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleSimSender`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleSimReceiver`: `ProbComp`-backed ideal
  functionality and explicit semi-honest NPROM/PROM simulators.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleCorrectBound`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleSenderBound`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVoleReceiverBound`: concrete TV correctness,
  corrupt-sender NPROM, and corrupt-receiver PROM error bounds.

## Main results

* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIFunctionalityComp_eval`: distributional agreement
  of `circuitPSIFunctionalityComp` with `circuitPSIFunctionality` when
  `ProbComp.eval cseedComp = S.seedDist`.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_correct_closeTo`: pure statistical TV joint
  outcome correctness (`⟨out₀, out₁, senderView.seed, receiverView.seed⟩` against
  `circuitPSIFunctionality`) over `[CommRing F]` within `circuitPSIVoleCorrectBound`.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_sender_nprom_bound`: full joint semi-honest
  corrupt-sender (receiver privacy) NPROM security over `[CommRing F]` within
  `circuitPSIVoleSenderBound` (independent of `qD`).
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_receiver_prom_bound`: full joint semi-honest
  corrupt-receiver (sender privacy) PROM security over `[Field F]` within
  `circuitPSIVoleReceiverBound`.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021].
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021].
-/

public section

namespace Cslib.Crypto.Protocols.CircuitPSI

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols
open Cslib.DataStructure.Dictionary.CuckooHashing Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Packing, views, composed execution, simulators, and error bounds -/

section Definitions

/-- Equivalence packing a per-bin `(tag, payload)` pair in `F × (Fin C' → F)` into a
`(C' + 1)`-column vector `Fin (C' + 1) → F` with tag in column `0`. -/
@[expose] def binAnsEquiv (F : Type) (C' : ℕ) : (F × (Fin C' → F)) ≃ (Fin (C' + 1) → F) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun c => f c.succ)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv f := by
    funext c
    cases c using Fin.cases with
    | zero => rfl
    | succ c' => rfl

/-- Pack per-bin `(tag, payload)` pairs into `(C' + 1)`-column OPPRF outputs. -/
@[expose] def packOpprfBinAns {F : Type} {C' m : ℕ}
    (ans : Fin m → F × (Fin C' → F)) : Fin m → Fin (C' + 1) → F :=
  fun b => binAnsEquiv F C' (ans b)

/-- Unpack `(C' + 1)`-column OPPRF outputs back into per-bin `(tag, payload)` pairs. -/
@[expose] def unpackOpprfBinAns {F : Type} {C' m : ℕ}
    (raw : Fin m → Fin (C' + 1) → F) : Fin m → F × (Fin C' → F) :=
  fun b => (binAnsEquiv F C').symm (raw b)

/-- Input validity for composed VOLE Circuit-PSI: sender items have unique keys and exact count
`nS` matching `progOkvs` capacity `nS * p.numHashes`; receiver items are duplicate-free and within
`S.maxItems`. -/
@[expose] def CircuitPSIVoleValid {ID CSeed Payload : Type} {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (nS : ℕ)
    (senderIn : List (ID × Payload)) (recvIn : List ID) : Prop :=
  (senderIn.map Prod.fst).Nodup ∧ senderIn.length = nS ∧
    recvIn.Nodup ∧ recvIn.length ≤ S.maxItems

/-- Pack the sender's simple-hash points and `(rTag, rPay)` masks into an
`OPPRF.RsOpprfSenderInput` of length `nS * p.numHashes` and width `C' + 1`. -/
@[expose] def circuitPSIVoleSenderIn {ID F CSeed : Type} [Zero F] [Sub F] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (nS C' : ℕ) (seed : CSeed) (senderIn : List (ID × (Fin C' → F)))
    (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F) :
    OPPRF.RsOpprfSenderInput F F (C' + 1) (nS * p.numHashes) :=
  let pts := opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay
  { keys := fun idx => (pts[idx.val]?.map Prod.fst).getD 0
    vals := fun idx =>
      match pts[idx.val]? with
      | some (_, pair) => binAnsEquiv F C' pair
      | none => 0 }

/-- Corrupted sender (party 0) view in composed `(F_VOLE, PROM, F_EQ)`-hybrid Circuit-PSI. -/
structure CircuitPSIVoleSenderView (ID F CSeed SeedBase SeedProg : Type)
    (p : CuckooParams) (C' mBase mProg : ℕ) where
  /-- Sender key-payload input list. -/
  items : List (ID × (Fin C' → F))
  /-- Shared Cuckoo seed. -/
  seed : CSeed
  /-- Per-bin equality tag masks drawn by the sender. -/
  rTag : Fin p.numBins → F
  /-- Per-bin additive payload masks drawn by the sender. -/
  rPay : Fin p.numBins → Fin C' → F
  /-- Sender's VOLE-receiver share `(Δ, w)` (`VOLECorrelation.receiverView`). -/
  voleReceiver : F × (Fin mBase → F)
  /-- Stage-1 base OKVS seed. -/
  seedBase : SeedBase
  /-- Stage-2 programmed OKVS seed. -/
  seedProg : SeedProg
  /-- Receiver's masked Stage-1 OKVS commitment (`none` on base OKVS failure). -/
  maskedBase : Option (Fin mBase → F)
  /-- Sender's Stage-2 uniform coset mask. -/
  cosetMask : Fin (C' + 1) → Fin mProg → F
  /-- Sender output share returned from `F_EQ`. -/
  out₀ : Fin p.numBins → Bool × (Fin C' → F)

/-- Corrupted receiver (party 1) view in composed `(F_VOLE, PROM, F_EQ)`-hybrid Circuit-PSI. -/
structure CircuitPSIVoleReceiverView (ID F CSeed SeedBase SeedProg : Type)
    (p : CuckooParams) (C' mBase mProg : ℕ) where
  /-- Receiver key list. -/
  items : List ID
  /-- Shared Cuckoo seed. -/
  seed : CSeed
  /-- Empty-bin dummy query keys drawn by the receiver. -/
  dummies : Fin p.numBins → F
  /-- Receiver's VOLE-sender share `(u, v)` (`VOLECorrelation.senderView`). -/
  voleSender : (Fin mBase → F) × (Fin mBase → F)
  /-- Stage-1 base OKVS seed. -/
  seedBase : SeedBase
  /-- Stage-2 programmed OKVS seed. -/
  seedProg : SeedProg
  /-- Sender's Stage-2 programmed OKVS table (`none` on encoder failure). -/
  progTable : Option (Fin (C' + 1) → Fin mProg → F)
  /-- Decoded per-bin `(tag, payload)` pairs passed into `F_EQ`. -/
  opprfAns : Fin p.numBins → F × (Fin C' → F)
  /-- Receiver output share returned from `F_EQ`. -/
  out₁ : Fin p.numBins → Bool × (Fin C' → F)

/-- Full execution outcome of composed `(F_VOLE, PROM, F_EQ)`-hybrid Circuit-PSI. -/
structure CircuitPSIVoleExec (ID F CSeed SeedBase SeedProg : Type)
    (p : CuckooParams) (C' mBase mProg : ℕ) where
  /-- Corrupted sender (party 0) view. -/
  senderView : CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase mProg
  /-- Corrupted receiver (party 1) view. -/
  receiverView : CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg
  /-- Sender primary output share. -/
  out₀ : Fin p.numBins → Bool × (Fin C' → F)
  /-- Receiver primary output share. -/
  out₁ : Fin p.numBins → Bool × (Fin C' → F)

/-- `ProbComp`-backed ideal Circuit-PSI functionality matching `circuitPSIFunctionality` when
`ProbComp.eval cseedComp = S.seedDist`. -/
@[expose] noncomputable def circuitPSIFunctionalityComp {ID F CSeed : Type} [DecidableEq ID]
    [AddCommGroup F] [Fintype F] {p : CuckooParams} (S : CuckooScheme ID CSeed p) (C' : ℕ)
    (cseedComp : ProbComp CSeed) :
    MPC.TwoPartyFunctionality (List (ID × (Fin C' → F))) (List ID)
      (Fin p.numBins → Bool × (Fin C' → F)) (Fin p.numBins → Bool × (Fin C' → F))
      CSeed CSeed :=
  fun senderIn recvIn => do
    let seed ← cseedComp
    let out₀ ← ProbComp.uniform (Fin p.numBins → Bool × (Fin C' → F))
    return
      { out₀ := out₀
        out₁ := idealOut1Fn S seed senderIn recvIn out₀
        leak₀ := seed
        leak₁ := seed }

/-- Evaluating `circuitPSIFunctionalityComp` reproduces `circuitPSIFunctionality` whenever
`ProbComp.eval cseedComp = S.seedDist`. -/
theorem circuitPSIFunctionalityComp_eval {ID F CSeed : Type} [DecidableEq ID] [AddCommGroup F]
    [Fintype F] {p : CuckooParams} {C' : ℕ} (S : CuckooScheme ID CSeed p)
    (cseedComp : ProbComp CSeed) (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID) :
    ProbComp.eval (circuitPSIFunctionalityComp (F := F) S C' cseedComp senderIn recvIn) =
      circuitPSIFunctionality (Fin C' → F) S senderIn recvIn := by
  simp only [circuitPSIFunctionalityComp, circuitPSIFunctionality, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, hcseed]
  rfl

/-- Full joint real execution of composed `(F_VOLE, PROM, F_EQ)`-hybrid Circuit-PSI against a
fresh lazy uniform random oracle. -/
@[expose] noncomputable def circuitPSIVoleRealJoint {ID F CSeed SeedBase SeedProg : Type}
    [CommRing F] [Fintype F] [DecidableEq F] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (nS C' : ℕ) {mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID) :
    PMF (CircuitPSIVoleExec ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      List (OPPRF.RsOpprfQuery F F × F)) :=
  S.seedDist.bind fun seed =>
    (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies =>
      (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
        (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
          let sIn := circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay
          let rIn := opprfReceiverQueries S deriveQueryKey seed recvIn dummies
          (OPPRF.rsOpprfRealJoint (C' + 1) baseOkvs progOkvs sIn rIn).bind fun ⟨opExec, cache⟩ =>
            let opprfAns := unpackOpprfBinAns opExec.outR
            (idealEqMuxDist p rTag rPay opprfAns).map fun ⟨out₀, out₁⟩ =>
              ({ senderView := ⟨senderIn, seed, rTag, rPay, opExec.vole.receiverView,
                   opExec.seedBase, opExec.seedProg, opExec.maskedBase, opExec.cosetMask, out₀⟩
                 receiverView := ⟨recvIn, seed, dummies, opExec.vole.senderView,
                   opExec.seedBase, opExec.seedProg, opExec.progTable, opprfAns, out₁⟩
                 out₀ := out₀
                 out₁ := out₁ }, cache)

/-- Real joint outcome distribution `⟨out₀, out₁, senderView.seed, receiverView.seed⟩` of composed
VOLE Circuit-PSI, retaining both parties' observed Cuckoo seeds alongside their output shares. -/
@[expose] noncomputable def circuitPSIVoleRealOutputs {ID F CSeed SeedBase SeedProg : Type}
    [CommRing F] [Fintype F] [DecidableEq F] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (nS C' : ℕ) {mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID) :
    PMF (MPC.TwoPartyOutcome (Fin p.numBins → Bool × (Fin C' → F))
      (Fin p.numBins → Bool × (Fin C' → F)) CSeed CSeed) :=
  (circuitPSIVoleRealJoint S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn).map
    fun r => ⟨r.1.out₀, r.1.out₁, r.1.senderView.seed, r.1.receiverView.seed⟩

/-- Real joint `((senderView, (out₀, out₁)), cache)` distribution for a corrupted sender
(party 0). -/
@[expose] noncomputable def circuitPSIVoleRealSender {ID F CSeed SeedBase SeedProg : Type}
    [CommRing F] [Fintype F] [DecidableEq F] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (nS C' : ℕ) {mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID) :
    PMF ((CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
        ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F)))) ×
      List (OPPRF.RsOpprfQuery F F × F)) :=
  (circuitPSIVoleRealJoint S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn).map
    fun r => ((r.1.senderView, (r.1.out₀, r.1.out₁)), r.2)

/-- Real joint `((receiverView, (out₀, out₁)), cache)` distribution for a corrupted receiver
(party 1). -/
@[expose] noncomputable def circuitPSIVoleRealReceiver {ID F CSeed SeedBase SeedProg : Type}
    [CommRing F] [Fintype F] [DecidableEq F] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (nS C' : ℕ) {mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID) :
    PMF ((CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
        ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F)))) ×
      List (OPPRF.RsOpprfQuery F F × F)) :=
  (circuitPSIVoleRealJoint S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn).map
    fun r => ((r.1.receiverView, (r.1.out₀, r.1.out₁)), r.2)

/-- Explicit 0-query NPROM joint simulator for a corrupted sender (party 0). -/
@[expose] noncomputable def circuitPSIVoleSimSender {ID F CSeed SeedBase SeedProg : Type}
    [Fintype F] [Nonempty F] (p : CuckooParams) (C' mBase mProg : ℕ)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg) :
    MPC.NPROMSimulator (List (ID × (Fin C' → F))) (Fin p.numBins → Bool × (Fin C' → F)) CSeed
      (CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase mProg)
      (OPPRF.RsOpprfQuery F F) F where
  sim senderIn out₀ seed := ProbOracleComp.sample do
    let rTag ← ProbComp.uniform (Fin p.numBins → F)
    let rPay ← ProbComp.uniform (Fin p.numBins → Fin C' → F)
    let delta ← ProbComp.uniform F
    let w ← ProbComp.uniform (Fin mBase → F)
    let seedBase ← baseSeedComp
    let seedProg ← progSeedComp
    let maskedBase ← ProbComp.uniform (Fin mBase → F)
    let cosetMask ← ProbComp.uniform (Fin (C' + 1) → Fin mProg → F)
    return ⟨senderIn, seed, rTag, rPay, (delta, w), seedBase, seedProg, some maskedBase,
      cosetMask, out₀⟩

/-- Explicit 0-query non-adaptive PROM joint simulator for a corrupted receiver (party 1),
composing uniform `(dummies, opprfAns)` with `OPPRF.rsOpprfReceiverPatch`. -/
@[expose] noncomputable def circuitPSIVoleSimReceiver {ID F CSeed SeedBase SeedProg : Type}
    [Ring F] [Fintype F] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (nS C' : ℕ) {mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg) :
    MPC.PROMSimulator (List ID) (Fin p.numBins → Bool × (Fin C' → F)) CSeed
      (CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg)
      (OPPRF.RsOpprfQuery F F) F where
  sim recvIn out₁ seed := ProbOracleComp.sample do
    let dummies ← ProbComp.uniform (Fin p.numBins → F)
    let opprfAns ← ProbComp.uniform (Fin p.numBins → F × (Fin C' → F))
    let u ← ProbComp.uniform (Fin mBase → F)
    let v ← ProbComp.uniform (Fin mBase → F)
    let seedBase ← baseSeedComp
    let seedProg ← progSeedComp
    let T ← ProbComp.uniform (Fin (C' + 1) → Fin mProg → F)
    let oprfR ← ProbComp.uniform (Fin p.numBins → F)
    let rIn := opprfReceiverQueries S deriveQueryKey seed recvIn dummies
    let patch := OPPRF.rsOpprfReceiverPatch (C' + 1) baseOkvs progOkvs rIn
      (packOpprfBinAns opprfAns) v seedBase seedProg T oprfR
    return (⟨recvIn, seed, dummies, (u, v), seedBase, seedProg, some T, opprfAns, out₁⟩, patch)

/-- Concrete TV output correctness bound (in `ℝ≥0∞`) for composed VOLE Circuit-PSI:
hybrid bound + receiver bin-injectivity guard + RS-OPPRF correctness bound. -/
@[expose] noncomputable def circuitPSIVoleCorrectBound (F : Type)
    {ID CSeed SeedBase SeedProg : Type}
    [Ring F] [Fintype F] {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (keyCollErr : ℝ≥0∞) (nS C' : ℕ) {mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg) : ℝ≥0∞ :=
  circuitPSIHybridBound F F S keyCollErr nS +
    (Nat.choose p.numBins 2 : ℝ≥0∞) / Fintype.card F +
    OPPRF.rsOpprfCorrectBound (C' + 1) baseOkvs progOkvs

/-- Concrete corrupt-sender joint NPROM advantage bound (in `ℝ≥0`, independent of `qD`, clamped at
`1` before `.toNNReal` so `⊤` yields `1`). -/
@[expose] noncomputable def circuitPSIVoleSenderBound (F : Type) {ID CSeed SeedBase SeedProg : Type}
    [Ring F] [Fintype F] {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (keyCollErr : ℝ≥0∞) (nS C' : ℕ) {mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg) : ℝ≥0 :=
  (min (circuitPSIVoleCorrectBound F S keyCollErr nS C' baseOkvs progOkvs +
    baseOkvs.failBound) 1).toNNReal

/-- Concrete corrupt-receiver joint PROM advantage bound (in `ℝ≥0`, for `qD`-query distinguishers,
clamped at `1` before `.toNNReal`). -/
@[expose] noncomputable def circuitPSIVoleReceiverBound (F : Type)
    {ID CSeed SeedBase SeedProg : Type} [Ring F] [Fintype F] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (keyCollErr : ℝ≥0∞) (nS C' : ℕ) {mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg) (qD : ℕ) : ℝ≥0 :=
  (min (circuitPSIHybridBound F F S keyCollErr nS +
    (Nat.choose p.numBins 2 : ℝ≥0∞) / Fintype.card F +
    (OPPRF.rsOpprfReceiverBound (C' + 1) baseOkvs progOkvs qD : ℝ≥0∞)) 1).toNNReal

end Definitions

/-! ### 2. Setup peel and OPPRF packing bridges -/

section Helpers

open Cslib.Probability.PMF (bind_pure_decide_apply_true eval_uniformOfFintype_pi_eq_const
  eval_uniformOfFintype_pi_eq_pair toOuterMeasure_bind_le toOuterMeasure_exists_pair_le)

variable {ID F CSeed SeedBase SeedProg : Type} [DecidableEq ID] [CommRing F] [Fintype F]
  [DecidableEq F] {p : CuckooParams} {nS C' mBase mProg : ℕ}

omit [DecidableEq ID] [Fintype F] in
/-- Unpacking `OPPRF.rsOpprfIdealOut` on `circuitPSIVoleSenderIn` and packed fallback values
recovers `opprfAnsFn`. -/
theorem unpack_rsOpprfIdealOut_eq_opprfAnsFn
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (seed : CSeed) (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hLen : senderIn.length = nS) (dummies : Fin p.numBins → F)
    (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F)
    (fresh : Fin p.numBins → F × (Fin C' → F)) :
    unpackOpprfBinAns
      (OPPRF.rsOpprfIdealOut
        (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
        (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
        (packOpprfBinAns fresh)) =
      opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh := by
  have hPtsLen : (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).length =
      nS * p.numHashes := by
    simp only [opprfSenderQueries, List.length_map, simpleHashSender_length, hLen]
  have hlist : opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay =
      (List.finRange (nS * p.numHashes)).map fun i =>
        (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay)[i.val]'(hPtsLen.symm ▸
          i.isLt) :=
    List.ext_getElem (by simp only [List.length_map, List.length_finRange, hPtsLen]) fun k _ _ => by
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  funext b
  have hpred : (fun i : Fin (nS * p.numHashes) =>
        decide ((circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay).keys i =
          opprfReceiverQueries S deriveQueryKey seed recvIn dummies b)) =
      (fun i : Fin (nS * p.numHashes) =>
        decide (((opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay)[i.val]'(
          hPtsLen.symm ▸ i.isLt)).1 =
          opprfReceiverQueries S deriveQueryKey seed recvIn dummies b)) := by
    funext i
    have hi : i.val < (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).length :=
      hPtsLen.symm ▸ i.isLt
    simp only [circuitPSIVoleSenderIn, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some]
  simp only [unpackOpprfBinAns, packOpprfBinAns, OPPRF.rsOpprfIdealOut, OPPRF.rsOpprfMatchR,
    opprfAnsFn]
  rw [hpred]
  conv_rhs => rw [hlist, List.find?_map]
  simp only [Function.comp_def]
  cases hf : (List.finRange (nS * p.numHashes)).find? (fun i : Fin (nS * p.numHashes) =>
      decide (((opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay)[i.val]'(
        hPtsLen.symm ▸ i.isLt)).1 =
        opprfReceiverQueries S deriveQueryKey seed recvIn dummies b)) with
  | none => simp only [Option.map_none, Option.getD_none, Equiv.symm_apply_apply]
  | some i =>
      have hi : i.val < (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).length :=
        hPtsLen.symm ▸ i.isLt
      simp only [circuitPSIVoleSenderIn, List.getElem?_eq_getElem hi, Option.map_some,
        Option.getD_some, Equiv.symm_apply_apply]

omit [DecidableEq ID] [Fintype F] [DecidableEq F] in
/-- Under duplicate-free sender keys and query-key injectivity on `senderIn ∪ recvIn`, the packed
OPPRF sender keys `circuitPSIVoleSenderIn.keys` are injective. -/
theorem circuitPSIVoleSenderIn_keys_injective
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (seed : CSeed) (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hNodup : (senderIn.map Prod.fst).Nodup) (hLen : senderIn.length = nS)
    (hInj : Set.InjOn (Function.uncurry (deriveQueryKey seed))
      (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}))
    (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F) :
    Function.Injective
      (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay).keys := by
  have hPtsLen : (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).length =
      nS * p.numHashes := by
    simp only [opprfSenderQueries, List.length_map, simpleHashSender_length, hLen]
  let pairs : List (Fin p.numHashes × ID) :=
    (List.finRange (senderIn.map Prod.fst).length).flatMap fun j =>
      (List.finRange p.numHashes).map fun l => (l, (senderIn.map Prod.fst)[j])
  have hpairsNd : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => (List.nodup_finRange _).map fun _ _ h => (Prod.mk.inj h).1, ?_⟩
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun j₁ _ j₂ _ hne =>
      List.disjoint_left.mpr fun a ha₁ ha₂ => ?_
    rcases List.mem_map.mp ha₁ with ⟨l₁, _, rfl⟩
    rcases List.mem_map.mp ha₂ with ⟨l₂, _, hEq⟩
    exact hne (List.nodup_iff_injective_getElem.mp hNodup (Prod.mk.inj hEq).2.symm)
  have hnd : ((opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).map Prod.fst).Nodup :=
    by
      have hmap : (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).map Prod.fst =
          pairs.map (Function.uncurry (deriveQueryKey seed)) := by
        simp only [opprfSenderQueries, simpleHashSender, pairs, List.map_map, List.map_flatMap,
          Function.comp_def, Function.uncurry]
      rw [hmap]
      refine hpairsNd.map_on fun a ha b hb hab => hInj ?_ ?_ hab
      · rcases List.mem_flatMap.mp ha with ⟨j, _, ha'⟩
        rcases List.mem_map.mp ha' with ⟨l, _, rfl⟩
        exact ⟨trivial, Or.inl (List.getElem_mem _)⟩
      · rcases List.mem_flatMap.mp hb with ⟨j, _, hb'⟩
        rcases List.mem_map.mp hb' with ⟨l, _, rfl⟩
        exact ⟨trivial, Or.inl (List.getElem_mem _)⟩
  intro i j hij
  have hi : i.val < (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).length :=
    hPtsLen.symm ▸ i.isLt
  have hj : j.val < (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).length :=
    hPtsLen.symm ▸ j.isLt
  simp only [circuitPSIVoleSenderIn, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some] at hij
  have hidx := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i.val, by simp [hi]⟩)
    (a₂ := ⟨j.val, by simp [hj]⟩) (by simpa only [List.getElem_map] using hij)
  exact Fin.ext (by simpa using congrArg Fin.val hidx)

omit [DecidableEq ID] [DecidableEq F] in
private theorem toOuterMeasure_receiverQueryKeys_not_injective_le
    (hashBin : Fin p.numHashes → ID → Fin p.numBins)
    (deriveQueryKey : Fin p.numHashes → ID → F) (recvIn : List ID)
    (table : Fin p.numBins → Option (BinEntry p.numHashes))
    (hrNodup : recvIn.Nodup) (htValid : CuckooPlacementValid hashBin recvIn table)
    (hInj : Set.InjOn (Function.uncurry deriveQueryKey) (Set.univ ×ˢ {y | y ∈ recvIn})) :
    (PMF.uniformOfFintype (Fin p.numBins → F)).toOuterMeasure
        {d | ¬ Function.Injective (receiverQueryKeys deriveQueryKey recvIn table d)} ≤
      (Nat.choose p.numBins 2 : ℝ≥0∞) / Fintype.card F := by
  classical
  rw [div_eq_mul_inv]
  let q := receiverQueryKeys deriveQueryKey recvIn table
  refine (MeasureTheory.measure_mono fun d hd => ?_).trans
    ((toOuterMeasure_exists_pair_le (PMF.uniformOfFintype (Fin p.numBins → F)) Finset.univ
      (fun d b₁ b₂ => q d b₁ = q d b₂) (ε := (Fintype.card F : ℝ≥0∞)⁻¹)
      (fun _ _ _ => Eq.symm) fun b₁ _ b₂ _ hne => ?_).trans_eq (by simp))
  · simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hd ⊢
    obtain ⟨b₁, b₂, heq, hne⟩ := hd
    exact ⟨b₁, Finset.mem_univ b₁, b₂, Finset.mem_univ b₂, hne, heq⟩
  · rcases h₁ : table b₁ with _ | e₁ <;> rcases h₂ : table b₂ with _ | e₂
    · simpa only [q, receiverQueryKeys, h₁, h₂, ← bind_pure_decide_apply_true] using
        (eval_uniformOfFintype_pi_eq_pair hne).le
    · have hi₂ := htValid.index_lt b₂ e₂ h₂
      simpa only [q, receiverQueryKeys, h₁, h₂, List.getElem?_eq_getElem hi₂,
        ← bind_pure_decide_apply_true, eq_comm] using
        (eval_uniformOfFintype_pi_eq_const b₁ (deriveQueryKey e₂.hashIndex recvIn[e₂.itemIndex])).le
    · have hi₁ := htValid.index_lt b₁ e₁ h₁
      simpa only [q, receiverQueryKeys, h₁, h₂, List.getElem?_eq_getElem hi₁,
        ← bind_pure_decide_apply_true] using
        (eval_uniformOfFintype_pi_eq_const b₂ (deriveQueryKey e₁.hashIndex recvIn[e₁.itemIndex])).le
    · have hi₁ := htValid.index_lt b₁ e₁ h₁
      have hi₂ := htValid.index_lt b₂ e₂ h₂
      have hneVal : deriveQueryKey e₁.hashIndex recvIn[e₁.itemIndex] ≠
          deriveQueryKey e₂.hashIndex recvIn[e₂.itemIndex] := fun heq =>
        hne (htValid.unique_bin_per_item b₁ b₂ e₁ e₂ h₁ h₂ (congrArg Fin.val
          (List.nodup_iff_injective_getElem.mp hrNodup
            (a₁ := ⟨e₁.itemIndex, hi₁⟩) (a₂ := ⟨e₂.itemIndex, hi₂⟩)
            (Prod.mk.inj (hInj (x₁ := (e₁.hashIndex, _)) (x₂ := (e₂.hashIndex, _))
              ⟨trivial, List.getElem_mem hi₁⟩ ⟨trivial, List.getElem_mem hi₂⟩ heq)).2)))
      simp only [q, receiverQueryKeys, h₁, h₂, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, hneVal, Set.ofPred_false, MeasureTheory.measure_empty,
        zero_le]

omit [DecidableEq ID] [DecidableEq F] in
/-- Peels the shared Cuckoo placement, query-key injectivity, empty-bin dummy disjointness, and
receiver bin-injectivity setup events in one union bound. -/
theorem peel_good_cuckoo_closeTo {β : Type}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hrNodup : recvIn.Nodup) (hrLen : recvIn.length ≤ S.maxItems) {keyCollErr ε : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr)
    (f g : CSeed → (Fin p.numBins → F) → PMF β)
    (hgood : ∀ seed table, S.cuckooPlace seed recvIn = some table →
      Set.InjOn (Function.uncurry (deriveQueryKey seed))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}) →
      ∀ dummies,
        DummiesDisjointFrom table dummies
          (simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)) →
        Function.Injective (receiverQueryKeys (deriveQueryKey seed) recvIn table dummies) →
        CloseTo (f seed dummies) (g seed dummies) ε) :
    CloseTo
      (S.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies => f seed dummies)
      (S.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies => g seed dummies)
      (S.failBound + keyCollErr +
        ((p.numBins * (senderIn.length * p.numHashes) : ℕ) : ℝ≥0∞) / Fintype.card F +
        (Nat.choose p.numBins 2 : ℝ≥0∞) / Fintype.card F + ε) := by
  refine (CloseTo.bind_of_bad S.seedDist
    ({s | S.cuckooPlace s recvIn = none} ∪
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})})
    (δ := ((p.numBins * (senderIn.length * p.numHashes) : ℕ) : ℝ≥0∞) / Fintype.card F +
      (Nat.choose p.numBins 2 : ℝ≥0∞) / Fintype.card F + ε) fun seed _ hseed => ?_).mono ?_
  · obtain ⟨table, hPlace⟩ := Option.ne_none_iff_exists'.mp fun h => hseed (Or.inl h)
    have hInj := not_not.mp fun h => hseed (Or.inr h)
    let pts := simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)
    refine (CloseTo.bind_of_bad (PMF.uniformOfFintype (Fin p.numBins → F))
      ({d | ¬ DummiesDisjointFrom table d pts} ∪
        {d | ¬ Function.Injective (receiverQueryKeys (deriveQueryKey seed) recvIn table d)})
      (δ := ε) fun dummies _ hdum => hgood seed table hPlace hInj dummies
        (not_not.mp fun h => hdum (Or.inl h)) (not_not.mp fun h => hdum (Or.inr h))).mono ?_
    refine add_le_add ((MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_)) le_rfl
    · simpa only [pts, simpleHashSender_length, List.length_map] using
        toOuterMeasure_not_dummiesDisjointFrom_le (F := F) table pts
    · exact toOuterMeasure_receiverQueryKeys_not_injective_le (S.hashBin seed)
        (deriveQueryKey seed) recvIn table hrNodup (S.cuckooPlace_spec seed recvIn table hrNodup
          hPlace) (hInj.mono (Set.prod_mono_right fun _ hy => Or.inr hy))
  · simpa only [← add_assoc] using add_le_add (add_le_add (add_le_add
      ((MeasureTheory.measure_union_le _ _).trans
        (add_le_add (S.cuckooPlace_fail_le recvIn hrNodup hrLen) hColl)) le_rfl) le_rfl) le_rfl

omit [DecidableEq ID] [CommRing F] [DecidableEq F] in
/-- Packing a uniform per-bin `(tag, payload)` table yields a uniform `(C' + 1)`-column table. -/
theorem uniform_packOpprfBinAns [Nonempty F] :
    PMF.uniformOfFintype (Fin p.numBins → Fin (C' + 1) → F) =
      (PMF.uniformOfFintype (Fin p.numBins → F × (Fin C' → F))).map packOpprfBinAns :=
  (PMF.uniformOfFintype_map_equiv
    (Equiv.piCongrRight fun _ : Fin p.numBins => binAnsEquiv F C')).symm

omit [DecidableEq ID] [Fintype F] in
/-- Packing `opprfAnsFn` agrees with `OPPRF.rsOpprfIdealOut` on `circuitPSIVoleSenderIn`. -/
theorem packOpprfBinAns_opprfAnsFn
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (seed : CSeed) (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hLen : senderIn.length = nS) (dummies : Fin p.numBins → F)
    (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F)
    (fresh : Fin p.numBins → F × (Fin C' → F)) :
    packOpprfBinAns (opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh) =
      OPPRF.rsOpprfIdealOut
        (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
        (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
        (packOpprfBinAns fresh) := by
  rw [← unpack_rsOpprfIdealOut_eq_opprfAnsFn S deriveQueryKey seed senderIn recvIn hLen dummies
    rTag rPay fresh]
  funext b
  exact (binAnsEquiv F C').apply_symm_apply _

private def badEqMuxOut (S : CuckooScheme ID CSeed p) (seed : CSeed)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F)
    (outR : Fin p.numBins → Fin (C' + 1) → F) : Prop :=
  ∃ b : Fin p.numBins,
    let a := unpackOpprfBinAns outR b
    let tgt := idealBinTarget S seed senderIn recvIn b
    decide (a.1 = rTag b) ≠ tgt.1 ∨ (tgt.1 = true ∧ rPay b + a.2 ≠ tgt.2)

omit [Fintype F] in
private theorem eqMuxOut1Fn_eq_idealOut1Fn_of_not_bad
    (S : CuckooScheme ID CSeed p) (seed : CSeed)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F)
    (outR : Fin p.numBins → Fin (C' + 1) → F)
    (hgood : ¬ badEqMuxOut S seed senderIn recvIn rTag rPay outR)
    (out₀ : Fin p.numBins → Bool × (Fin C' → F)) :
    eqMuxOut1Fn p rTag rPay (unpackOpprfBinAns outR) out₀ =
      idealOut1Fn S seed senderIn recvIn out₀ := by
  funext b
  simp only [badEqMuxOut, not_exists, not_or, not_not, not_and] at hgood
  obtain ⟨heq, hpay⟩ := hgood b
  unfold eqMuxOut1Fn idealOut1Fn
  dsimp only
  rw [heq]
  cases htgt : (idealBinTarget S seed senderIn recvIn b).1
  · simp only [Bool.false_eq_true, ↓reduceIte,
      idealBinTarget_false_snd S seed senderIn recvIn b htgt]
  · simp only [↓reduceIte, hpay htgt]

private structure EqMuxRunSample (F OpOut : Type) (p : CuckooParams) (C' : ℕ) where
  rTag : Fin p.numBins → F
  rPay : Fin p.numBins → Fin C' → F
  opOut : OpOut

private structure EqMuxOutSample (F : Type) (p : CuckooParams) (C' : ℕ) where
  rTag : Fin p.numBins → F
  rPay : Fin p.numBins → Fin C' → F
  outR : Fin p.numBins → Fin (C' + 1) → F

/-- General EqMux-to-`idealOut1Fn` coupling for any OPPRF execution kernel `opprfRun` whose
projected `(C' + 1)`-column output `getOutR` is `εOpprf`-close to `OPPRF.rsOpprfIdealOut`: replaces
`eqMuxOut1Fn` with `idealOut1Fn` inside any post-processing `post` at cost
`p.numBins / |F| + εOpprf`. -/
theorem circuitPSIVole_eqMux_closeTo_idealOut1_of_opprf {OpOut β : Type}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hRNd : recvIn.Nodup) (hSLen : senderIn.length = nS)
    (seed : CSeed) (table : Fin p.numBins → Option (BinEntry p.numHashes))
    (hPlace : S.cuckooPlace seed recvIn = some table)
    (hInj : Set.InjOn (Function.uncurry (deriveQueryKey seed))
      (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}))
    (dummies : Fin p.numBins → F)
    (hDum : DummiesDisjointFrom table dummies
      (simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)))
    (opprfRun : (Fin p.numBins → F) → (Fin p.numBins → Fin C' → F) → PMF OpOut)
    (getOutR : OpOut → Fin p.numBins → Fin (C' + 1) → F) {εOpprf : ℝ≥0∞}
    (hOpprf : ∀ rTag rPay,
      CloseTo
        ((opprfRun rTag rPay).map getOutR)
        ((PMF.uniformOfFintype (Fin p.numBins → Fin (C' + 1) → F)).map fun fresh =>
          OPPRF.rsOpprfIdealOut
            (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
            (opprfReceiverQueries S deriveQueryKey seed recvIn dummies) fresh)
        εOpprf)
    (post : (Fin p.numBins → F) → (Fin p.numBins → Fin C' → F) → OpOut →
      (Fin p.numBins → Bool × (Fin C' → F)) →
      (Fin p.numBins → Bool × (Fin C' → F)) → PMF β) :
    CloseTo
      ((PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
        (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
          (opprfRun rTag rPay).bind fun r =>
            (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
              post rTag rPay r out₀
                (eqMuxOut1Fn p rTag rPay (unpackOpprfBinAns (getOutR r)) out₀))
      ((PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
        (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
          (opprfRun rTag rPay).bind fun r =>
            (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
              post rTag rPay r out₀ (idealOut1Fn S seed senderIn recvIn out₀))
      ((p.numBins : ℝ≥0∞) / Fintype.card F + εOpprf) := by
  let ans rTag rPay fresh :=
    packOpprfBinAns (opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh)
  let μ : PMF (EqMuxRunSample F OpOut p C') :=
    (PMF.uniformOfFintype _).bind fun rTag => (PMF.uniformOfFintype _).bind fun rPay =>
      (opprfRun rTag rPay).map fun r => ⟨rTag, rPay, r⟩
  let idealμ : PMF (EqMuxOutSample F p C') :=
    (PMF.uniformOfFintype (Fin p.numBins → F × (Fin C' → F))).bind fun fresh =>
      (PMF.uniformOfFintype _).bind fun rPay => (PMF.uniformOfFintype _).map fun rTag =>
        ⟨rTag, rPay, ans rTag rPay fresh⟩
  have hcb := CloseTo.bind_of_bad μ
    {s | badEqMuxOut S seed senderIn recvIn s.rTag s.rPay (getOutR s.opOut)}
    (f := fun s => (PMF.uniformOfFintype _).bind fun out₀ => post s.rTag s.rPay s.opOut out₀
      (eqMuxOut1Fn p s.rTag s.rPay (unpackOpprfBinAns (getOutR s.opOut)) out₀))
    (g := fun s => (PMF.uniformOfFintype _).bind fun out₀ =>
      post s.rTag s.rPay s.opOut out₀ (idealOut1Fn S seed senderIn recvIn out₀))
    (δ := 0) fun s _ hs => by
      simp_rw [eqMuxOut1Fn_eq_idealOut1Fn_of_not_bad S seed senderIn recvIn s.rTag s.rPay
        (getOutR s.opOut) hs]
      exact CloseTo.refl _
  have hclose : CloseTo (μ.map fun s => (⟨s.rTag, s.rPay, getOutR s.opOut⟩ : EqMuxOutSample F p C'))
      idealμ εOpprf := by
    rw [show idealμ = (PMF.uniformOfFintype _).bind fun rTag => (PMF.uniformOfFintype _).bind
        fun rPay => (PMF.uniformOfFintype _).map fun fresh => ⟨rTag, rPay, ans rTag rPay fresh⟩ by
      dsimp only [idealμ]
      pmf_swap]
    simp only [μ, ans, pmf_norm]
    peel_binds rTag rPay
    simpa only [uniform_packOpprfBinAns,
      ← packOpprfBinAns_opprfAnsFn S deriveQueryKey seed senderIn recvIn hSLen dummies,
      PMF.map, Function.comp_def, pmf_norm] using
      (hOpprf rTag rPay).bind_left fun outR => PMF.pure (⟨rTag, rPay, outR⟩ : EqMuxOutSample F p C')
  have hideal : idealμ.toOuterMeasure {s | badEqMuxOut S seed senderIn recvIn s.rTag s.rPay s.outR}
      ≤ (p.numBins : ℝ≥0∞) / Fintype.card F := by
    refine toOuterMeasure_bind_le _ _ _ fun fresh => toOuterMeasure_bind_le _ _ _ fun rPay => ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine ((PMF.uniformOfFintype _).toOuterMeasure.mono ?_).trans
      (prob_tag_hit_le p fun b => (fresh b).1)
    intro rTag ⟨b, hb⟩
    dsimp only [ans, unpackOpprfBinAns, packOpprfBinAns] at hb
    rw [opprfAns_eq_of_good S deriveQueryKey senderIn recvIn hRNd seed table hPlace hInj dummies
      hDum] at hb
    cases htgt : (idealBinTarget S seed senderIn recvIn b).1
    · exact ⟨b, by simpa only [htgt, Bool.false_eq_true, ↓reduceIte, false_and, or_false, ne_eq,
        decide_eq_false_iff_not, not_not, Equiv.symm_apply_apply] using hb⟩
    · simp [htgt, Equiv.symm_apply_apply] at hb
  rw [add_zero] at hcb
  simpa only [μ, pmf_norm] using hcb.mono (((PMF.toOuterMeasure_map_apply _ _ _).symm.le.trans
    (hclose {s | badEqMuxOut S seed senderIn recvIn s.rTag s.rPay s.outR})).trans
    (add_le_add hideal le_rfl))

private theorem realJoint_eqMux_closeTo_idealOut1 {β : Type}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hValid : CircuitPSIVoleValid S nS senderIn recvIn)
    (seed : CSeed) (table : Fin p.numBins → Option (BinEntry p.numHashes))
    (hPlace : S.cuckooPlace seed recvIn = some table)
    (hInj : Set.InjOn (Function.uncurry (deriveQueryKey seed))
      (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}))
    (dummies : Fin p.numBins → F)
    (hDum : DummiesDisjointFrom table dummies
      (simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)))
    (hrBinInj : Function.Injective
      (receiverQueryKeys (deriveQueryKey seed) recvIn table dummies))
    (post : (Fin p.numBins → F) → (Fin p.numBins → Fin C' → F) →
      OPPRF.RsOpprfExec F SeedBase SeedProg (C' + 1) p.numBins mBase mProg ×
        List (OPPRF.RsOpprfQuery F F × F) →
      (Fin p.numBins → Bool × (Fin C' → F)) →
      (Fin p.numBins → Bool × (Fin C' → F)) → PMF β) :
    CloseTo
      ((PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
        (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
          (OPPRF.rsOpprfRealJoint (C' + 1) baseOkvs progOkvs
            (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
            (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)).bind fun r =>
              (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
                post rTag rPay r out₀ (eqMuxOut1Fn p rTag rPay (unpackOpprfBinAns r.1.outR) out₀))
      ((PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
        (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
          (OPPRF.rsOpprfRealJoint (C' + 1) baseOkvs progOkvs
            (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
            (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)).bind fun r =>
              (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
                post rTag rPay r out₀ (idealOut1Fn S seed senderIn recvIn out₀))
      ((p.numBins : ℝ≥0∞) / Fintype.card F +
        OPPRF.rsOpprfCorrectBound (C' + 1) baseOkvs progOkvs) := by
  have ⟨hSNd, hSLen, hRNd, _⟩ := hValid
  refine circuitPSIVole_eqMux_closeTo_idealOut1_of_opprf S deriveQueryKey senderIn recvIn hRNd hSLen
    seed table hPlace hInj dummies hDum
    (fun rTag rPay => OPPRF.rsOpprfRealJoint (C' + 1) baseOkvs progOkvs
      (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
      (opprfReceiverQueries S deriveQueryKey seed recvIn dummies))
    (fun ⟨exec, _⟩ => exec.outR) (fun rTag rPay => ?_) post
  simpa only [OPPRF.rsOpprfRealOutputs, OPPRF.rsOpprfFunctionality, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def] using
    (OPPRF.rsOpprf_correct_closeTo (C := C' + 1) baseOkvs progOkvs
      (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
      (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
      (circuitPSIVoleSenderIn_keys_injective S deriveQueryKey seed senderIn recvIn hSNd hSLen
        hInj rTag rPay)
      (by simpa only [opprfReceiverQueries, hPlace])).map Prod.snd

end Helpers

/-! ### 3. Main correctness, corrupt-sender NPROM, and corrupt-receiver PROM theorems -/

section RingTheorems

variable {ID F CSeed SeedBase SeedProg : Type} [DecidableEq ID] [CommRing F] [Fintype F]
  [DecidableEq F] {p : CuckooParams} {nS C' mBase mProg : ℕ}

/-- **Statistical TV joint outcome correctness** of composed `(F_VOLE, PROM, F_EQ)`-hybrid
Circuit-PSI over any finite `[CommRing F]`: the joint outcome distribution
`⟨out₀, out₁, senderView.seed, receiverView.seed⟩` of `circuitPSIVoleRealOutputs` is within
`circuitPSIVoleCorrectBound` of `circuitPSIFunctionality`, aligning reconstructed bin shares with
both parties' observed Cuckoo seed. -/
theorem circuitPSIVole_correct_closeTo
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hValid : CircuitPSIVoleValid S nS senderIn recvIn)
    {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr) :
    CloseTo
      (circuitPSIVoleRealOutputs S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn)
      (circuitPSIFunctionality (Fin C' → F) S senderIn recvIn)
      (circuitPSIVoleCorrectBound F S keyCollErr nS C' baseOkvs progOkvs) := by
  let outStep (f : CSeed → (Fin p.numBins → F) → (Fin p.numBins → Fin C' → F) →
      OPPRF.RsOpprfExec F SeedBase SeedProg (C' + 1) p.numBins mBase mProg →
      (Fin p.numBins → Bool × (Fin C' → F)) → Fin p.numBins → Bool × (Fin C' → F))
      (seed : CSeed) (dummies : Fin p.numBins → F) :=
    (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
      (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
        (OPPRF.rsOpprfRealJoint (C' + 1) baseOkvs progOkvs
          (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
          (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)).bind fun r =>
            (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
              PMF.pure (MPC.TwoPartyOutcome.mk out₀ (f seed rTag rPay r.1 out₀) seed seed)
  have hreal : circuitPSIVoleRealOutputs S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn =
      S.seedDist.bind fun seed => (PMF.uniformOfFintype (Fin p.numBins → F)).bind
        (outStep (fun _ rTag rPay ex out₀ => eqMuxOut1Fn p rTag rPay (unpackOpprfBinAns ex.outR)
          out₀) seed) := by
    simp only [outStep, circuitPSIVoleRealOutputs, circuitPSIVoleRealJoint, idealEqMuxDist,
      pmf_norm]
    rfl
  have hideal :
      circuitPSIFunctionality (Fin C' → F) S senderIn recvIn =
      S.seedDist.bind fun seed => (PMF.uniformOfFintype (Fin p.numBins → F)).bind
        (outStep (fun seed _ _ _ out₀ => idealOut1Fn S seed senderIn recvIn out₀) seed) := by
    simp only [outStep, circuitPSIFunctionality, PMF.bind_const, pmf_norm]
    rfl
  rw [hreal, hideal]
  refine (peel_good_cuckoo_closeTo S deriveQueryKey senderIn recvIn hValid.2.2.1 hValid.2.2.2 hColl
    _ _ fun seed table hPlace hInj dummies hDum hrBinInj =>
    realJoint_eqMux_closeTo_idealOut1 S deriveQueryKey baseOkvs progOkvs senderIn recvIn hValid
      seed table hPlace hInj dummies hDum hrBinInj
      fun _ _ _ out₀ out₁ => PMF.pure (MPC.TwoPartyOutcome.mk out₀ out₁ seed seed)).mono
    (le_of_eq (by
      simp only [circuitPSIVoleCorrectBound, circuitPSIHybridBound, hValid.2.1]; ac_rfl))

private def senderViewOfRs (senderIn : List (ID × (Fin C' → F))) (seed : CSeed)
    (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F)
    (out₀ : Fin p.numBins → Bool × (Fin C' → F))
    (v : OPPRF.RsOpprfSenderView F F SeedBase SeedProg (C' + 1) (nS * p.numHashes) mBase mProg) :
    CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase mProg :=
  ⟨senderIn, seed, rTag, rPay, v.voleReceiver, v.seedBase, v.seedProg, v.maskedBase, v.cosetMask,
    out₀⟩

private noncomputable def senderRealGame (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (D : CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  let dist := fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F
  (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
    (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
      (OPPRF.rsOpprfRealJoint (C' + 1) baseOkvs progOkvs
        (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
        (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)).bind fun ⟨opExec, cache⟩ =>
          (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
            let v := senderViewOfRs senderIn seed rTag rPay out₀
              ⟨circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay,
                opExec.vole.receiverView, opExec.seedBase, opExec.seedProg, opExec.maskedBase,
                opExec.cosetMask⟩
            (ProbOracleComp.runWith (Cslib.memoize dist)
              (D (v, (out₀, eqMuxOut1Fn p rTag rPay (unpackOpprfBinAns opExec.outR) out₀)))
              cache).map Prod.fst

private noncomputable def senderHop1Game (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (D : CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  let dist := fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F
  (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
    (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
      (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
        Game.runOracleDistinguisher (Cslib.memoize dist)
          (OPPRF.rsOpprfRealSenderView (C' + 1) baseOkvs progOkvs
            (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
            (opprfReceiverQueries S deriveQueryKey seed recvIn dummies))
          fun v => D (senderViewOfRs senderIn seed rTag rPay out₀ v,
            (out₀, idealOut1Fn S seed senderIn recvIn out₀))

private noncomputable def senderIdealGame (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (D : CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (seed : CSeed) (_ : Fin p.numBins → F) : Game :=
  let dist := fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F
  (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
    (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
      (PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
        Game.runOracleDistinguisher (Cslib.memoize dist)
          (ProbOracleComp.runWith (Cslib.memoize dist)
            ((OPPRF.rsOpprfSimSender (C' + 1) (nS * p.numHashes) mBase mProg
              baseSeedComp progSeedComp).sim
                (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
                PUnit.unit PUnit.unit) [])
          fun v => D (senderViewOfRs senderIn seed rTag rPay out₀ v,
            (out₀, idealOut1Fn S seed senderIn recvIn out₀))

private noncomputable def senderDistPost (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F) (senderIn : List (ID × (Fin C' → F)))
    (D : CircuitPSIVoleSenderView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (seed : CSeed) (rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F)
    (r : OPPRF.RsOpprfExec F SeedBase SeedProg (C' + 1) p.numBins mBase mProg ×
      List (OPPRF.RsOpprfQuery F F × F))
    (out₀ out₁ : Fin p.numBins → Bool × (Fin C' → F)) : Game :=
  let dist := fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F
  (ProbOracleComp.runWith (Cslib.memoize dist)
    (D (senderViewOfRs senderIn seed rTag rPay out₀
      ⟨circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay,
        r.1.vole.receiverView, r.1.seedBase, r.1.seedProg, r.1.maskedBase, r.1.cosetMask⟩,
      (out₀, out₁))) r.2).map Prod.fst

/-- **Full joint semi-honest corrupt-sender (receiver privacy) NPROM security** of composed
`(F_VOLE, PROM, F_EQ)`-hybrid Circuit-PSI over any finite `[CommRing F]`: for every distinguisher
(regardless of query budget `qD`), `(senderView, (out₀, out₁), cache)` is within
`circuitPSIVoleSenderBound` of `circuitPSIFunctionalityComp` composed with the 0-query NPROM
simulator `circuitPSIVoleSimSender`. -/
theorem circuitPSIVole_sender_nprom_bound
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (cseedComp : ProbComp CSeed) (baseSeedComp : ProbComp SeedBase)
    (progSeedComp : ProbComp SeedProg)
    (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (keyCollErr : List (ID × (Fin C' → F)) → List ID → ℝ≥0∞)
    (hColl : ∀ senderIn recvIn, CircuitPSIVoleValid S nS senderIn recvIn →
      S.seedDist.toOuterMeasure
        {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
          (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤
        keyCollErr senderIn recvIn) :
    MPC.TwoPartyNPROMAdvBound
      (circuitPSIVoleRealSender S deriveQueryKey nS C' baseOkvs progOkvs)
      (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 0
      (circuitPSIVoleSimSender (ID := ID) (F := F) (CSeed := CSeed) p C' mBase mProg
        baseSeedComp progSeedComp)
      (CircuitPSIVoleValid S nS)
      (fun senderIn recvIn _ _ =>
        circuitPSIVoleSenderBound F S (keyCollErr senderIn recvIn) nS C' baseOkvs progOkvs) := by
  intro senderIn recvIn hValid qD D hD
  let rG := senderRealGame S deriveQueryKey baseOkvs progOkvs senderIn recvIn D
  let iG := senderIdealGame (nS := nS) (mBase := mBase) (mProg := mProg) S deriveQueryKey
    baseSeedComp progSeedComp senderIn recvIn D
  have hreal_eq : Game.runOracleDistinguisher (Cslib.memoize fun _ => PMF.uniformOfFintype F)
      (circuitPSIVoleRealSender S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn) D =
      S.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies => rG seed dummies := by
    simp only [Game.runOracleDistinguisher, circuitPSIVoleRealSender, circuitPSIVoleRealJoint,
      idealEqMuxDist, rG, senderRealGame, senderViewOfRs, pmf_norm]
    rfl
  have hideal_eq : Game.runOracleDistinguisher (Cslib.memoize fun _ => PMF.uniformOfFintype F)
      (MPC.twoPartyIdealNPROM (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 0
        (circuitPSIVoleSimSender (ID := ID) (F := F) (CSeed := CSeed) p C' mBase mProg
          baseSeedComp progSeedComp) senderIn recvIn) D =
      S.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies => iG seed dummies := by
    simp only [Game.runOracleDistinguisher, MPC.twoPartyIdealNPROM, MPC.twoPartyIdealPROM,
      MPC.NPROMSimulator.toPROM, circuitPSIFunctionalityComp_eval S cseedComp hcseed,
      circuitPSIFunctionality, circuitPSIVoleSimSender, OPPRF.rsOpprfSimSender, iG,
      senderIdealGame, senderViewOfRs, MPC.twoPartyTuple_zero, Fin.isValue, Prod.map,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, List.append_nil, pmf_norm, PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun seed => ?_)
    pmf_swap
  rw [Game.oracleDistAdvantage, hreal_eq, hideal_eq]
  refine Game.advantage_le_min_one_toNNReal (CloseTo.symm ?_)
  refine (peel_good_cuckoo_closeTo S deriveQueryKey senderIn recvIn hValid.2.2.1 hValid.2.2.2
    (hColl senderIn recvIn hValid) rG iG
    (ε := ((p.numBins : ℝ≥0∞) / Fintype.card F +
      OPPRF.rsOpprfCorrectBound (C' + 1) baseOkvs progOkvs) + baseOkvs.failBound)
    fun seed table hPlace hInj dummies hDum hrBinInj => ?_).mono (le_of_eq (by
      simp only [circuitPSIVoleCorrectBound, circuitPSIHybridBound, hValid.2.1]
      ac_rfl))
  refine CloseTo.trans (ν := senderHop1Game S deriveQueryKey baseOkvs progOkvs senderIn recvIn D
      seed dummies) ?_ ?_
  · have hcore := realJoint_eqMux_closeTo_idealOut1 S deriveQueryKey baseOkvs progOkvs senderIn
      recvIn hValid seed table hPlace hInj dummies hDum hrBinInj
      (senderDistPost (nS := nS) S deriveQueryKey senderIn D seed)
    refine Eq.mpr (congrArg (CloseTo (rG seed dummies) · _) ?_) hcore
    simp only [senderHop1Game, senderDistPost, Game.runOracleDistinguisher,
      OPPRF.rsOpprfRealSenderView, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun rTag =>
      congrArg (PMF.bind _) (funext fun rPay => by rw [PMF.bind_comm]))
  · dsimp only [iG, senderHop1Game, senderIdealGame]
    peel_binds rTag rPay out₀
    refine (Game.closeTo_iff_coe_advantage_le.mpr ((ENNReal.coe_le_coe.mpr
      (OPPRF.rsOpprf_ideal_receiver_marginal_privacy_nprom_bound (C := C' + 1) baseOkvs progOkvs
        baseSeedComp progSeedComp hbaseSeed hprogSeed
        (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
        (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
        (by simpa only [opprfReceiverQueries, hPlace]) qD
        (fun v => D (senderViewOfRs senderIn seed rTag rPay out₀ v,
          (out₀, idealOut1Fn S seed senderIn recvIn out₀))) (fun _ => hD _))).trans
      ((ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne).le.trans
        (min_le_left _ _)))).symm

end RingTheorems

section FieldTheorems

variable {ID F CSeed SeedBase SeedProg : Type} [DecidableEq ID] [Field F] [Fintype F]
  [DecidableEq F] {p : CuckooParams} {nS C' mBase mProg : ℕ}

private noncomputable def receiverPost (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (recvIn : List ID)
    (D : CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (seed : CSeed) (dummies : Fin p.numBins → F)
    (vo : CircuitPSIReceiverView ID F CSeed F (Fin C' → F) p ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F)))) : Game :=
  let dist := fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F
  (ProbOracleComp.runWith (Cslib.memoize dist)
    ((OPPRF.rsOpprfSimReceiver (C' + 1) baseOkvs progOkvs baseSeedComp progSeedComp).sim
      (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)
      (packOpprfBinAns vo.1.opprfAns) PUnit.unit) []).bind fun ⟨⟨rsView, patch⟩, cache⟩ =>
    (ProbOracleComp.runWith (Cslib.memoize dist)
      (D (⟨recvIn, seed, dummies, rsView.voleSender, rsView.seedBase, rsView.seedProg,
        rsView.progTable, vo.1.opprfAns, vo.1.out₁⟩, vo.2)) (cache ++ patch)).map Prod.fst

private noncomputable def receiverWrapDist (recvIn : List ID) (seed : CSeed)
    (dummies rTag : Fin p.numBins → F) (rPay : Fin p.numBins → Fin C' → F)
    (D : CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (x : OPPRF.RsOpprfReceiverView F F SeedBase SeedProg (C' + 1) p.numBins mBase mProg ×
      (PUnit.{1} × (Fin p.numBins → Fin (C' + 1) → F))) :
    ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool := do
  let opprfAns := unpackOpprfBinAns x.2.2
  let out₀ ← ProbOracleComp.sample (ProbComp.uniform (Fin p.numBins → Bool × (Fin C' → F)))
  let out₁ := eqMuxOut1Fn p rTag rPay opprfAns out₀
  D (⟨recvIn, seed, dummies, x.1.voleSender, x.1.seedBase, x.1.seedProg,
    x.1.progTable, opprfAns, out₁⟩, (out₀, out₁))

private noncomputable def receiverRealGame (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (D : CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  let dist := fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F
  (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
    (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
      Game.runOracleDistinguisher (Cslib.memoize dist)
        (OPPRF.rsOpprfRealReceiver (C' + 1) baseOkvs progOkvs
          (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
          (opprfReceiverQueries S deriveQueryKey seed recvIn dummies))
        (receiverWrapDist recvIn seed dummies rTag rPay D)

private noncomputable def receiverIdealOpprfGame (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (D : CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  let dist := fun _ : OPPRF.RsOpprfQuery F F => PMF.uniformOfFintype F
  (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun rTag =>
    (PMF.uniformOfFintype (Fin p.numBins → Fin C' → F)).bind fun rPay =>
      Game.runOracleDistinguisher (Cslib.memoize dist)
        (MPC.twoPartyIdealPROM
          (OPPRF.rsOpprfFunctionality (C' + 1) (nS * p.numHashes) p.numBins) 1
          (OPPRF.rsOpprfSimReceiver (C' + 1) baseOkvs progOkvs baseSeedComp progSeedComp)
          (circuitPSIVoleSenderIn S deriveQueryKey nS C' seed senderIn rTag rPay)
          (opprfReceiverQueries S deriveQueryKey seed recvIn dummies))
        (receiverWrapDist recvIn seed dummies rTag rPay D)

private noncomputable def receiverHop1Game (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (D : CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  ((PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
    (PMF.uniformOfFintype ((Fin p.numBins → F) × (Fin p.numBins → Fin C' → F) ×
      (Fin p.numBins → F × (Fin C' → F)))).map fun ⟨rTag, rPay, fresh⟩ =>
      let opprfAns := opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh
      let out₁ := eqMuxOut1Fn p rTag rPay opprfAns out₀
      (CircuitPSIReceiverView.mk recvIn seed dummies opprfAns out₁, (out₀, out₁))).bind
    (receiverPost S deriveQueryKey baseOkvs progOkvs baseSeedComp progSeedComp recvIn D seed
      dummies)

private noncomputable def receiverIdealGame (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (D : CircuitPSIVoleReceiverView ID F CSeed SeedBase SeedProg p C' mBase mProg ×
      ((Fin p.numBins → Bool × (Fin C' → F)) × (Fin p.numBins → Bool × (Fin C' → F))) →
      ProbOracleComp (fun _ : OPPRF.RsOpprfQuery F F => F) Bool)
    (seed : CSeed) (dummies : Fin p.numBins → F) : Game :=
  ((PMF.uniformOfFintype (Fin p.numBins → Bool × (Fin C' → F))).bind fun out₀ =>
    (PMF.uniformOfFintype ((Fin p.numBins → F) × (Fin p.numBins → Fin C' → F) ×
      (Fin p.numBins → F × (Fin C' → F)))).map fun ⟨_, _, opprfAns⟩ =>
      let out₁ := idealOut1Fn S seed senderIn recvIn out₀
      (CircuitPSIReceiverView.mk recvIn seed dummies opprfAns out₁, (out₀, out₁))).bind
    (receiverPost S deriveQueryKey baseOkvs progOkvs baseSeedComp progSeedComp recvIn D seed
      dummies)

/-- **Full joint semi-honest corrupt-receiver (sender privacy) PROM security** of composed
`(F_VOLE, PROM, F_EQ)`-hybrid Circuit-PSI over any finite `[Field F]`: against any `qD`-query
distinguisher, `(receiverView, (out₀, out₁), cache)` is within `circuitPSIVoleReceiverBound` of
`circuitPSIFunctionalityComp` composed with the explicit non-adaptive PROM simulator
`circuitPSIVoleSimReceiver`. -/
theorem circuitPSIVole_receiver_prom_bound
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
    (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)
    (cseedComp : ProbComp CSeed) (baseSeedComp : ProbComp SeedBase)
    (progSeedComp : ProbComp SeedProg)
    (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (keyCollErr : List (ID × (Fin C' → F)) → List ID → ℝ≥0∞)
    (hColl : ∀ senderIn recvIn, CircuitPSIVoleValid S nS senderIn recvIn →
      S.seedDist.toOuterMeasure
        {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
          (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤
        keyCollErr senderIn recvIn) :
    MPC.TwoPartyPROMAdvBound
      (circuitPSIVoleRealReceiver S deriveQueryKey nS C' baseOkvs progOkvs)
      (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 1
      (circuitPSIVoleSimReceiver S deriveQueryKey nS C' baseOkvs progOkvs baseSeedComp progSeedComp)
      (CircuitPSIVoleValid S nS)
      (fun senderIn recvIn qD _ =>
        circuitPSIVoleReceiverBound F S (keyCollErr senderIn recvIn)
          nS C' baseOkvs progOkvs qD) := by
  intro senderIn recvIn hValid qD D hD
  let rG := receiverRealGame S deriveQueryKey baseOkvs progOkvs senderIn recvIn D
  let iG := receiverIdealGame S deriveQueryKey baseOkvs progOkvs baseSeedComp progSeedComp
    senderIn recvIn D
  have hreal_eq : Game.runOracleDistinguisher (Cslib.memoize fun _ => PMF.uniformOfFintype F)
      (circuitPSIVoleRealReceiver S deriveQueryKey nS C' baseOkvs progOkvs senderIn recvIn) D =
      S.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies => rG seed dummies := by
    simp only [Game.runOracleDistinguisher, circuitPSIVoleRealReceiver, circuitPSIVoleRealJoint,
      OPPRF.rsOpprfRealReceiver, idealEqMuxDist, rG, receiverRealGame, receiverWrapDist,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform, pmf_norm]
    rfl
  have hideal_eq : Game.runOracleDistinguisher (Cslib.memoize fun _ => PMF.uniformOfFintype F)
      (MPC.twoPartyIdealPROM (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 1
        (circuitPSIVoleSimReceiver S deriveQueryKey nS C' baseOkvs progOkvs
          baseSeedComp progSeedComp) senderIn recvIn) D =
      S.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies => iG seed dummies := by
    simp only [Game.runOracleDistinguisher, MPC.twoPartyIdealPROM,
      circuitPSIFunctionalityComp_eval S cseedComp hcseed, circuitPSIFunctionality,
      circuitPSIVoleSimReceiver, OPPRF.rsOpprfSimReceiver, iG, receiverIdealGame, receiverPost,
      MPC.twoPartyTuple_one, Fin.isValue, ProbOracleComp.runWith_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, List.nil_append, ← PMF.uniformOfFintype_prod,
      pmf_norm, PMF.bind_const]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
  rw [Game.oracleDistAdvantage, hreal_eq, hideal_eq]
  refine Game.advantage_le_min_one_toNNReal (CloseTo.symm ?_)
  refine (peel_good_cuckoo_closeTo S deriveQueryKey senderIn recvIn hValid.2.2.1 hValid.2.2.2
    (hColl senderIn recvIn hValid) rG iG
    (ε := (OPPRF.rsOpprfReceiverBound (C' + 1) baseOkvs progOkvs qD : ℝ≥0∞) +
      (p.numBins : ℝ≥0∞) / Fintype.card F)
    fun seed table hPlace hInj dummies hDum hrBinInj => ?_).mono
    (le_of_eq (by
      simp only [circuitPSIHybridBound, hValid.2.1]
      ac_rfl))
  let h1 := receiverHop1Game S deriveQueryKey baseOkvs progOkvs baseSeedComp progSeedComp
    senderIn recvIn D seed dummies
  refine CloseTo.trans (ν := h1) ?_ ((receiverJoint_good_closeTo S deriveQueryKey senderIn recvIn
    hValid.2.2.1 seed table hPlace hInj dummies hDum).bind_left _)
  rw [show h1 = receiverIdealOpprfGame S deriveQueryKey baseOkvs progOkvs baseSeedComp progSeedComp
      senderIn recvIn D seed dummies by
    simp only [h1, receiverHop1Game, receiverIdealOpprfGame, receiverPost, receiverWrapDist,
      Game.runOracleDistinguisher, MPC.twoPartyIdealPROM, OPPRF.rsOpprfFunctionality,
      MPC.twoPartyTuple, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ← PMF.uniformOfFintype_prod,
      uniform_packOpprfBinAns, pmf_norm]
    simp_rw [unpack_rsOpprfIdealOut_eq_opprfAnsFn S deriveQueryKey seed senderIn recvIn hValid.2.1
      dummies, packOpprfBinAns_opprfAnsFn S deriveQueryKey seed senderIn recvIn hValid.2.1 dummies]
    pmf_swap]
  dsimp only [rG, receiverRealGame, receiverIdealOpprfGame]
  peel_binds rTag rPay
  exact (Game.closeTo_iff_coe_advantage_le.mpr (ENNReal.coe_le_coe.mpr
    (OPPRF.rsOpprf_ideal_sender_privacy_prom_bound (C := C' + 1) baseOkvs progOkvs baseSeedComp
      progSeedComp hbaseSeed hprogSeed _ _
      ⟨circuitPSIVoleSenderIn_keys_injective S deriveQueryKey seed senderIn recvIn hValid.1
        hValid.2.1 hInj rTag rPay, by simpa only [opprfReceiverQueries, hPlace]⟩ qD _
      fun _ => by simpa only [receiverWrapDist, zero_add] using
        (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => hD _))).symm

end FieldTheorems

/-! ### 4. Concrete non-degenerate `C' = 1` (`C = 2`) witness over `ZMod 199` -/

section Witness

private local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩

/-- Concrete non-vacuity witness instantiating `CuckooScheme.ofCuckooHashPair` (`2` hashes,
`4` bins) and Vandermonde OKVSes over `ZMod 199` with `C' = 1` (`C = 2` multi-column PRG
expansion), overlapping `senderIn = [(0, fun _ => 5)]`, `recvIn = [0, 1]`, and `qD = 1`: verifies
TV output correctness (`295 / 398 < 1`), full joint corrupt-sender NPROM security
(`295 / 398 < 1`), and full joint corrupt-receiver PROM security (`305 / 398 < 1`). -/
private example :
    let seedDist := PMF.uniformOfFintype (Fin 2 × Fin 3 → ZMod 199)
    let h₁ : (Fin 2 × Fin 3 → ZMod 199) → Fin 3 → Fin 2 :=
      fun _ x => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
    let h₂ : (Fin 2 × Fin 3 → ZMod 199) → Fin 3 → Fin 2 :=
      fun _ x => ⟨(x.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
    let S := CuckooScheme.ofCuckooHashPair
      (isCuckooHashPair_le_two seedDist h₁ h₂ le_rfl Nat.zero_lt_one)
    let derive : (Fin 2 × Fin 3 → ZMod 199) → Fin 2 → Fin 3 → ZMod 199 := fun f l x => f (l, x)
    let baseOkvs := SeededLinearOKVS.ofVandermonde (ZMod 199) (le_refl (2 + 2))
    let progOkvs := SeededLinearOKVS.ofVandermonde (ZMod 199) (le_refl (1 * 2))
    let senderIn : List (Fin 3 × (Fin 1 → ZMod 199)) := [(0, fun _ => 5)]
    let recvIn : List (Fin 3) := [0, 1]
    let kColl (s : List (Fin 3 × (Fin 1 → ZMod 199))) (r : List (Fin 3)) : ℝ≥0∞ :=
      ((Nat.choose (2 * (s.length + r.length)) 2 : ℕ) : ℝ≥0∞) * (199 : ℝ≥0∞)⁻¹
    let εCorr := circuitPSIVoleCorrectBound (ZMod 199) S (kColl senderIn recvIn) 1 1
      baseOkvs progOkvs
    let εSend := circuitPSIVoleSenderBound (ZMod 199) S (kColl senderIn recvIn) 1 1
      baseOkvs progOkvs
    let εRecv := circuitPSIVoleReceiverBound (ZMod 199) S (kColl senderIn recvIn) 1 1
      baseOkvs progOkvs 1
    εCorr < 1 ∧ εSend < 1 ∧ εRecv < 1 ∧
      CloseTo
        (circuitPSIVoleRealOutputs S derive 1 1 baseOkvs progOkvs senderIn recvIn)
        (circuitPSIFunctionality (Fin 1 → ZMod 199) S senderIn recvIn) εCorr ∧
      MPC.TwoPartyNPROMAdvBound
        (circuitPSIVoleRealSender S derive 1 1 baseOkvs progOkvs)
        (circuitPSIFunctionalityComp (F := ZMod 199) S 1
          (ProbComp.uniform (Fin 2 × Fin 3 → ZMod 199))) 0
        (circuitPSIVoleSimSender (ID := Fin 3) (F := ZMod 199)
          (CSeed := Fin 2 × Fin 3 → ZMod 199) ⟨2, 2 + 2⟩ 1 (2 + 2) (1 * 2) (pure ()) (pure ()))
        (CircuitPSIVoleValid S 1)
        (fun s r _ _ => circuitPSIVoleSenderBound (ZMod 199) S (kColl s r) 1 1 baseOkvs progOkvs) ∧
      MPC.TwoPartyPROMAdvBound
        (circuitPSIVoleRealReceiver S derive 1 1 baseOkvs progOkvs)
        (circuitPSIFunctionalityComp (F := ZMod 199) S 1
          (ProbComp.uniform (Fin 2 × Fin 3 → ZMod 199))) 1
        (circuitPSIVoleSimReceiver S derive 1 1 baseOkvs progOkvs (pure ()) (pure ()))
        (CircuitPSIVoleValid S 1)
        (fun s r qD _ =>
          circuitPSIVoleReceiverBound (ZMod 199) S (kColl s r) 1 1 baseOkvs progOkvs qD) := by
  intro seedDist h₁ h₂ S derive baseOkvs progOkvs senderIn recvIn kColl εCorr εSend εRecv
  have hColl : ∀ s r, CircuitPSIVoleValid S 1 s r → S.seedDist.toOuterMeasure
      {θ | ¬ Set.InjOn (Function.uncurry (derive θ))
        (Set.univ ×ˢ {x | x ∈ s.map Prod.fst ∨ x ∈ r})} ≤ kColl s r := fun s r _ => by
    simpa only [kColl, List.length_map, ZMod.card, Nat.cast_ofNat] using
      toOuterMeasure_not_queryKeyInjOn_le (p := ⟨2, 2 + 2⟩)
        (by
          rw [CuckooScheme.ofCuckooHashPair_seedDist,
            show (fun θ => Function.uncurry (derive θ)) = id by funext θ ⟨l, x⟩; rfl]
          exact (isDeltaUniversalHash_uniformOfFintype
            (X := Fin 2 × Fin 3) (G := ZMod 199)).isUniversalHash) (s.map Prod.fst) r
  have hVal : CircuitPSIVoleValid S 1 senderIn recvIn :=
    ⟨by decide, rfl, by decide, by rw [CuckooScheme.ofCuckooHashPair_maxItems]; decide⟩
  have h199 : (199 : ℝ≥0) ≠ 0 := by norm_num
  let rawRecv : ℝ≥0∞ := circuitPSIHybridBound (ZMod 199) (ZMod 199) S (kColl senderIn recvIn) 1 +
    (Nat.choose (2 + 2) 2 : ℝ≥0∞) / Fintype.card (ZMod 199) +
    (OPPRF.rsOpprfReceiverBound (1 + 1) baseOkvs progOkvs 1 : ℝ≥0∞)
  have hRecvUnnLt : rawRecv < 1 := by
    simp only [rawRecv, circuitPSIHybridBound, OPPRF.rsOpprfReceiverBound, kColl, S, baseOkvs,
      progOkvs, CuckooScheme.ofCuckooHashPair_failBound, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, senderIn, recvIn, List.length_cons, List.length_nil, ZMod.card,
      show ¬ (1 + 1 : ℕ) ≤ 1 by decide, ↓reduceIte, min_eq_left zero_le_one,
      ENNReal.toNNReal_zero, zero_add]
    rw [show Nat.choose (2 * (0 + 1 + (0 + 1 + 1))) 2 = 15 by decide,
      show (2 + 2) * (1 * 2) = 8 by decide, show (2 + 2 : ℕ) = 4 by decide,
      show Nat.choose 4 2 = 6 by decide, show 1 * 2 + 1 + 1 * (1 * 2) = 5 by decide]
    simpa only [div_eq_mul_inv, one_mul, ENNReal.coe_add, ENNReal.coe_mul,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_inv h199, ENNReal.coe_ofNat,
      Nat.cast_ofNat] using (show (((2 : ℝ≥0)⁻¹ + 15 * 199⁻¹ + 8 * 199⁻¹ + 4 * 199⁻¹ +
        6 * 199⁻¹ + (15 * 199⁻¹ + 5 * 199⁻¹) : ℝ≥0) : ℝ≥0∞) < 1 by exact_mod_cast (by norm_num :
        (2 : ℝ≥0)⁻¹ + 15 * 199⁻¹ + 8 * 199⁻¹ + 4 * 199⁻¹ + 6 * 199⁻¹ +
          (15 * 199⁻¹ + 5 * 199⁻¹) < 1))
  have hCorrLt : εCorr < 1 := lt_of_le_of_lt (add_le_add le_rfl (by
    simp only [OPPRF.rsOpprfCorrectBound, OPPRF.rsOpprfReceiverBound, baseOkvs, progOkvs,
      SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound, ZMod.card,
      show ¬ (1 + 1 : ℕ) ≤ 1 by decide, ↓reduceIte, min_eq_left zero_le_one,
      ENNReal.toNNReal_zero, zero_add, ENNReal.coe_add]
    exact le_add_right (by
      simp only [Nat.cast_ofNat, ENNReal.coe_div h199, ENNReal.coe_natCast, ENNReal.coe_ofNat,
        le_rfl]))) hRecvUnnLt
  have toNN : ∀ {x : ℝ≥0∞}, x < 1 → (min x 1).toNNReal < 1 := fun hx => by
    rw [min_eq_left hx.le]
    exact (ENNReal.toNNReal_lt_toNNReal (ne_top_of_lt hx) ENNReal.one_ne_top).mpr hx
  have hcs : ProbComp.eval (ProbComp.uniform (Fin 2 × Fin 3 → ZMod 199)) = S.seedDist := by
    rw [ProbComp.eval_uniform, CuckooScheme.ofCuckooHashPair_seedDist]
  have hsb : ProbComp.eval (pure () : ProbComp Unit) = baseOkvs.seedDist := by
    simp [baseOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]
  have hsp : ProbComp.eval (pure () : ProbComp Unit) = progOkvs.seedDist := by
    simp [progOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]
  exact ⟨hCorrLt, by simpa only [εSend, circuitPSIVoleSenderBound,
      show baseOkvs.failBound = 0 from rfl, add_zero] using toNN hCorrLt,
    toNN hRecvUnnLt,
    circuitPSIVole_correct_closeTo S derive baseOkvs progOkvs senderIn recvIn hVal
      (hColl senderIn recvIn hVal),
    circuitPSIVole_sender_nprom_bound S derive baseOkvs progOkvs _ _ _ hcs hsb hsp kColl hColl,
    circuitPSIVole_receiver_prom_bound S derive baseOkvs progOkvs _ _ _ hcs hsb hsp kColl hColl⟩

private def twoBinXorPlace (s : Bool) (items : List Bool) :
    Fin 2 → Option (BinEntry 1) :=
  fun b => (items.idxOf? (xor s (decide (b = 1)))).map fun i => ⟨i, 0⟩

private theorem twoBinXorPlace_valid (s : Bool) (items : List Bool) (hnd : items.Nodup) :
    CuckooPlacementValid (p := ⟨1, 2⟩) (fun _ x => if xor s x then 1 else 0) items
      (twoBinXorPlace s items) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b e htb
    rcases Option.map_eq_some_iff.mp htb with ⟨i, hi, rfl⟩
    exact (List.idxOf?_eq_some_iff.mp hi).1
  · intro b e htb
    rcases Option.map_eq_some_iff.mp htb with ⟨i, hi, rfl⟩
    rcases List.idxOf?_eq_some_iff.mp hi with ⟨hlt, heq, _⟩
    have hx : xor s (items[i]'hlt) = decide (b = 1) := by
      rw [heq]; cases s <;> cases decide (b = 1) <;> rfl
    fin_cases b <;> simp [hx]
  · intro i
    refine ⟨if xor s items[i] then 1 else 0, 0, ?_⟩
    have hx : xor s (decide ((if xor s items[i] then (1 : Fin 2) else 0) = 1)) = items[i] := by
      cases s <;> cases items[i] <;> decide
    rw [twoBinXorPlace, hx, Option.map_eq_some_iff]
    refine ⟨i.val, List.idxOf?_eq_some_iff.mpr ⟨i.isLt, rfl, fun j hj => ?_⟩, rfl⟩
    exact fun heq => Nat.ne_of_lt hj
      (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨j, hj.trans i.isLt⟩)
        (a₂ := i) heq))
  · intro b₁ b₂ e₁ e₂ h₁ h₂ hij
    rcases Option.map_eq_some_iff.mp h₁ with ⟨i₁, hi₁, rfl⟩
    rcases Option.map_eq_some_iff.mp h₂ with ⟨i₂, hi₂, rfl⟩
    dsimp only at hij
    subst hij
    rcases List.idxOf?_eq_some_iff.mp hi₁ with ⟨_, heq₁, _⟩
    rcases List.idxOf?_eq_some_iff.mp hi₂ with ⟨_, heq₂, _⟩
    have h12 := heq₁.symm.trans heq₂
    fin_cases b₁ <;> fin_cases b₂ <;> cases s <;> simp at h12 ⊢

private noncomputable def twoBinXorCuckoo : CuckooScheme Bool Bool ⟨1, 2⟩ where
  seedDist := PMF.uniformOfFintype Bool
  maxItems := 2
  hashBin s _ x := if xor s x then 1 else 0
  cuckooPlace s items := some (twoBinXorPlace s items)
  failBound := 0
  cuckooPlace_spec s items _ hnd h := Option.some.inj h ▸ twoBinXorPlace_valid s items hnd
  cuckooPlace_fail_le _ _ _ := by
    simp only [reduceCtorEq, Set.ofPred_false, MeasureTheory.measure_empty, le_rfl]

/-- Positive joint-outcome witness over `ZMod 11` composing `circuitPSIVole_correct_closeTo` with
`circuitPSIFunctionality_shares_reconstruct`: the probability that either parties disagree on the
Cuckoo seed or reconstructed bin shares disagree with `idealBinTarget` at their observed seed is
at most `8 / 11 < 1`. -/
private example :
    letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let derive : Bool → Fin 1 → Bool → ZMod 11 := fun _ _ x => if x then 1 else 0
    let baseOkvs := SeededLinearOKVS.ofVandermonde (ZMod 11) (le_refl 2)
    let progOkvs := SeededLinearOKVS.ofVandermonde (ZMod 11) (le_refl (1 * 1))
    let senderIn : List (Bool × (Fin 1 → ZMod 11)) := [(false, fun _ => 1)]
    let recvIn : List Bool := [false, true]
    let badRecon : Set (MPC.TwoPartyOutcome (Fin 2 → Bool × (Fin 1 → ZMod 11))
        (Fin 2 → Bool × (Fin 1 → ZMod 11)) Bool Bool) :=
      {o | o.leak₀ ≠ o.leak₁ ∨ ∃ b : Fin 2,
        ¬ (Bool.xor (o.out₀ b).1 (o.out₁ b).1 =
            (idealBinTarget twoBinXorCuckoo o.leak₀ senderIn recvIn b).1 ∧
          (o.out₀ b).2 + (o.out₁ b).2 =
            (idealBinTarget twoBinXorCuckoo o.leak₀ senderIn recvIn b).2)}
    (circuitPSIVoleRealOutputs twoBinXorCuckoo derive 1 1 baseOkvs progOkvs senderIn
        recvIn).toOuterMeasure badRecon ≤ ((8 / 11 : ℝ≥0) : ℝ≥0∞) ∧
      ((8 / 11 : ℝ≥0) : ℝ≥0∞) < 1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro derive baseOkvs progOkvs senderIn recvIn badRecon
  have hVal : CircuitPSIVoleValid twoBinXorCuckoo 1 senderIn recvIn :=
    ⟨by decide, rfl, by decide, by decide⟩
  have hColl : twoBinXorCuckoo.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (derive s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ 0 := by
    have hInj : ∀ s, Set.InjOn (Function.uncurry (derive s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}) := by
      intro s ⟨l₁, x₁⟩ _ ⟨l₂, x₂⟩ _ h
      have hl : l₁ = l₂ := Subsingleton.elim l₁ l₂
      have hx : x₁ = x₂ := by cases x₁ <;> cases x₂ <;> simp [derive] at h ⊢
      exact Prod.ext hl hx
    rw [show {s | ¬ Set.InjOn (Function.uncurry (derive s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun s hs => hs (hInj s)]
    simp only [MeasureTheory.measure_empty, le_rfl]
  have hBound : circuitPSIVoleCorrectBound (ZMod 11) twoBinXorCuckoo 0 1 1 baseOkvs progOkvs =
      ((8 / 11 : ℝ≥0) : ℝ≥0∞) := by
    simp only [circuitPSIVoleCorrectBound, circuitPSIHybridBound, OPPRF.rsOpprfCorrectBound,
      twoBinXorCuckoo, baseOkvs, progOkvs, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, ZMod.card, show ¬ (1 + 1 : ℕ) ≤ 1 by decide, ↓reduceIte,
      zero_add, Nat.reduceAdd, Nat.reduceMul, show Nat.choose 2 2 = 1 by decide,
      show Nat.choose 3 2 = 3 by decide, Nat.cast_ofNat, Nat.cast_one, ← ENNReal.coe_ofNat,
      ← ENNReal.coe_one, ← ENNReal.coe_div (by norm_num : (11 : ℝ≥0) ≠ 0)]
    exact_mod_cast (by norm_num : (2 : ℝ≥0) / 11 + 2 / 11 + 1 / 11 + 3 / 11 = 8 / 11)
  have hIdealZero :
      (circuitPSIFunctionality (Fin 1 → ZMod 11) twoBinXorCuckoo senderIn recvIn).toOuterMeasure
        badRecon = 0 := by
    refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
      Set.disjoint_left.mpr fun o hmem hbad => ?_
    rcases hbad with hneq | ⟨b, hb⟩
    · simp only [circuitPSIFunctionality, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
        Set.mem_image] at hmem
      rcases hmem with ⟨_, _, _, _, rfl⟩
      exact hneq rfl
    · exact hb (circuitPSIFunctionality_shares_reconstruct (Fin 1 → ZMod 11) twoBinXorCuckoo
        senderIn recvIn hmem b)
  have htv := circuitPSIVole_correct_closeTo twoBinXorCuckoo derive baseOkvs progOkvs senderIn
    recvIn hVal hColl badRecon
  rw [hIdealZero, zero_add, hBound] at htv
  exact ⟨htv, by rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]; norm_num⟩

/-- Negative witness for seed-marginalized correctness: swapping output bins `0` and `1` while
keeping `leak₀ = leak₁ = seed` has TV distance `0` marginally on `(out₀, out₁)` from
`circuitPSIFunctionality`, yet fails `CloseTo` on full `MPC.TwoPartyOutcome` for every `ε < 1`
(joint TV distance `1`). -/
private example :
    let senderIn : List (Bool × (Fin 1 → ZMod 7)) := [(false, fun _ => 1)]
    let recvIn : List Bool := [false, true]
    let ideal := circuitPSIFunctionality (Fin 1 → ZMod 7) twoBinXorCuckoo senderIn recvIn
    let swapF (f : Fin 2 → Bool × (Fin 1 → ZMod 7)) (b : Fin 2) := f (if b = 0 then 1 else 0)
    let buggy := ideal.map fun o => { o with out₀ := swapF o.out₀, out₁ := swapF o.out₁ }
    CloseTo (buggy.map fun o => (o.out₀, o.out₁)) (ideal.map fun o => (o.out₀, o.out₁)) 0 ∧
      ∀ ε < (1 : ℝ≥0∞), ¬ CloseTo buggy ideal ε := by
  intro senderIn recvIn ideal swapF buggy
  have hSwapTarget : ∀ s b,
      idealBinTarget twoBinXorCuckoo s senderIn recvIn (if b = 0 then 1 else 0) =
        idealBinTarget twoBinXorCuckoo (!s) senderIn recvIn b := by
    intro s b; cases s <;> fin_cases b <;> rfl
  refine ⟨?_, ?_⟩
  · have hEq : buggy.map (fun o => (o.out₀, o.out₁)) = ideal.map (fun o => (o.out₀, o.out₁)) := by
      let eSeed : Equiv.Perm Bool := Function.Involutive.toPerm Bool.not Bool.not_not
      let eOut : Equiv.Perm (Fin 2 → Bool × (Fin 1 → ZMod 7)) :=
        Equiv.piCongrLeft' (fun _ => Bool × (Fin 1 → ZMod 7))
          (Equiv.swap (0 : Fin 2) 1)
      simp only [buggy, ideal, circuitPSIFunctionality, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
      conv_rhs => rw [show twoBinXorCuckoo.seedDist = (PMF.uniformOfFintype Bool).map eSeed from
        (PMF.uniformOfFintype_map_equiv eSeed).symm, PMF.bind_map]
      rw [show twoBinXorCuckoo.seedDist = PMF.uniformOfFintype Bool from rfl]
      refine congrArg (PMF.bind _) (funext fun s => ?_)
      dsimp only [Function.comp_def]
      conv_rhs => rw [← PMF.uniformOfFintype_map_equiv eOut, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun out₀ => Prod.ext ?_ ?_)
      · funext b; fin_cases b <;> rfl
      · funext b
        simp only [swapF, eOut, eSeed, Function.Involutive.toPerm, Equiv.coe_fn_mk,
          Equiv.piCongrLeft'_apply, hSwapTarget, Function.comp_def]
        fin_cases b <;> rfl
    rw [hEq]
    exact CloseTo.refl _
  · intro ε hε hClose
    let badE : Set (MPC.TwoPartyOutcome (Fin 2 → Bool × (Fin 1 → ZMod 7))
        (Fin 2 → Bool × (Fin 1 → ZMod 7)) Bool Bool) :=
      {o | Bool.xor (o.out₀ 0).1 (o.out₁ 0).1 ≠
        (idealBinTarget twoBinXorCuckoo o.leak₀ senderIn recvIn 0).1}
    have hId : ideal.toOuterMeasure badE = 0 :=
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <| Set.disjoint_left.mpr fun o hmem hbad =>
        hbad (circuitPSIFunctionality_shares_reconstruct (Fin 1 → ZMod 7) twoBinXorCuckoo
          senderIn recvIn hmem 0).1
    have hBug : buggy.toOuterMeasure badE = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun o hmem => by
        simp only [buggy, PMF.support_map, Set.mem_image] at hmem
        rcases hmem with ⟨o', ho', rfl⟩
        have hrec := (circuitPSIFunctionality_shares_reconstruct (Fin 1 → ZMod 7) twoBinXorCuckoo
          senderIn recvIn ho' 1).1
        have hneq : (idealBinTarget twoBinXorCuckoo o'.leak₀ senderIn recvIn 1).1 ≠
            (idealBinTarget twoBinXorCuckoo o'.leak₀ senderIn recvIn 0).1 := by
          cases o'.leak₀ <;> decide
        simpa only [badE, Set.mem_ofPred_eq, swapF, ↓reduceIte, hrec] using hneq
    have hle := hClose badE
    rw [hBug, hId, zero_add] at hle
    exact not_le_of_gt hε hle

end Witness

end Cslib.Crypto.Protocols.CircuitPSI
