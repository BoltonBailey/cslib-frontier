/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.OKVS.Seeded
public import CslibFrontier.Crypto.Protocols.MPC.RandomOracle
public import CslibFrontier.Crypto.Protocols.OPPRF.OKVS
public import CslibFrontier.Crypto.Protocols.VOLE.PSI
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Two-Stage Rindal–Schoppmann VOLE-Based OPPRF: Definitions and Receiver Privacy

Core definitions, lazy random-oracle execution, explicit simulators, error bounds, and marginal
corrupt-sender (receiver privacy) NPROM security for the two-stage ideal-VOLE oblivious
programmable pseudorandom function (OPPRF) motivated by [RindalSchoppmann2021] and
[GarimellaPinkasRosulekTrieuYanai2021], built directly on `Cslib.Crypto.OKVS.SeededLinearOKVS`,
`Cslib.Crypto.Protocols.VOLE.PSI`, and `Cslib.Crypto.Protocols.OPPRF.opprfEval`. This is an
original formalization; no correspondence to a numbered theorem of the cited papers is claimed.

TV output correctness is proved in
`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Hybrid`, and full joint corrupt-receiver
(sender privacy) PROM security is proved in
`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann`.

## Scope and limitations

* **Ideal VOLE model:** The protocol samples `(u, v, Δ, w)` from `voleIdealDist F mBase`; replacing
  ideal VOLE with Silent-VOLE / Gilboa Base-VOLE is a separate composition layer (tracked under
  #13167).
* **Receiver privacy (corrupt sender, party 0) is marginal view simulation:** In any OPRF/OPPRF, the
  sender holds the PRF key `(Δ, B, progTable)` and can evaluate the function on arbitrary keys `y`
  via the random oracle, so a distinguisher that knows `rIn` and sees both the corrupt sender's view
  and the honest receiver's output `outR` can check consistency on unprogrammed queries `y ∉ keys`.
  Accordingly, `rsOpprf_ideal_receiver_marginal_privacy_nprom_bound` proves marginal semi-honest
  NPROM view simulation (`Game.OracleAdvBound` on `(view₀, cache)` within
  `(min baseOkvs.failBound 1).toNNReal`, independent of `qD`), matching
  `VOLE.PSI.volePSI_ideal_receiver_private`; a key-revealing OPPRF functionality supporting joint
  corrupt-sender simulation is tracked under #13167.
* **Omitted deterministic RO-derived view fields:** `RsOpprfSenderView` omits `hValS`, `oprfS`,
  `padS`, `progTable` (recomputable from the view + RO with zero bound loss since receiver privacy
  is independent of `qD`). `RsOpprfReceiverView` omits `hValR`, `oprfR`, `padR`, `maskedBase`
  (recomputable from `(rIn, voleSender, seedBase)` + RO at up to
  `(2 + if C ≤ 1 then 0 else C) * nR` queries of `D`'s `qD` budget; `rsOpprfReceiverPatch` keeps all
  receiver `.finalize` and `.prgExpand` queries consistent).
* **Fixed injective inputs and concrete unbounded-time bounds:** Inputs `(sIn, rIn)` are fixed
  independently of the random oracle and require `Function.Injective rIn` (and
  `Function.Injective sIn.keys` for correctness and sender privacy). Distinguishers are
  query-bounded (`IsQueryBounded qD`) but computationally unbounded, simulators carry no
  `IsOraclePPT` certificate, and bounds are concrete rather than asymptotic `Negligible` (efficiency
  tracking under #5293).

## Main definitions

* `Cslib.Crypto.Protocols.OPPRF.RsOpprfQuery`: domain-separated random-oracle query type
  (`okvsVal`, `finalize`, `prgExpand`).
* `Cslib.Crypto.Protocols.OPPRF.RsOpprfSenderInput`,
  `Cslib.Crypto.Protocols.OPPRF.RsOpprfSenderView`,
  `Cslib.Crypto.Protocols.OPPRF.RsOpprfReceiverView`,
  `Cslib.Crypto.Protocols.OPPRF.RsOpprfStage1Out`,
  `Cslib.Crypto.Protocols.OPPRF.RsOpprfExec`: protocol input, party views, Stage-1 record, and
  execution record.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprfMatchR`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfIdealOut`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfFunctionality`: receiver key-matching lookup, ideal output
  map, and explicit-leakage (`PUnit, PUnit`) two-party OPPRF functionality.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprfPrgExpandQueries`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfExtractPads`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfStage1Prog`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfStage2Prog`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfCoreProg`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfRealJoint`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfRealOutputs`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfRealSenderView`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfRealReceiver`: lazy-RO protocol execution and projections.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprfSimSender`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfReceiverPatch`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfSimReceiver`: explicit NPROM sender-view simulator and PROM
  receiver simulator.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprfCorrectBound`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfReceiverBound`: concrete TV correctness and PROM security
  error bounds.

## Main results

* `Cslib.Crypto.Protocols.OPPRF.rsOpprf_ideal_receiver_marginal_privacy_nprom_bound`: marginal
  semi-honest corrupt-sender (receiver privacy) NPROM bound within
  `(min baseOkvs.failBound 1).toNNReal` for all `qD`.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021].
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021].
-/

public section

namespace Cslib.Crypto.Protocols.OPPRF

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE
open Cslib.Crypto.Protocols.VOLE.PSI Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Domain-separated random oracle, protocol, views, functionality, and simulators -/

section Definitions

/-- Domain-separated random-oracle query type for two-stage Rindal–Schoppmann OPPRF. -/
inductive RsOpprfQuery (K F : Type) : Type where
  /-- Stage-1 OKVS target hash `H₁(k)`. -/
  | okvsVal (k : K)
  /-- Stage-1 key-bound OPRF finalization hash `H₂(k, u)`. -/
  | finalize (k : K) (u : F)
  /-- Stage-2 multi-column PRG expansion hash `H₃(key, col)` (used when `C ≥ 2`). -/
  | prgExpand (key : F) (col : ℕ)
  deriving DecidableEq

/-- Sender input to a `C`-column OPPRF: `nS` programmed keys and multi-column payloads. -/
structure RsOpprfSenderInput (K F : Type) (C nS : ℕ) where
  /-- Programmed keys. -/
  keys : Fin nS → K
  /-- Programmed `C`-column payloads. -/
  vals : Fin nS → Fin C → F

/-- Corrupted sender (party 0) view in two-stage RS-OPPRF. Deterministically RO-recomputable fields
(`hValS`, `oprfS`, `padS`, `progTable`) are omitted with zero bound loss since receiver privacy is
independent of the distinguisher's query budget `qD`. -/
structure RsOpprfSenderView (K F SeedBase SeedProg : Type) (C nS mBase mProg : ℕ) where
  /-- Sender programmed `(keys, vals)` input. -/
  input : RsOpprfSenderInput K F C nS
  /-- OPPRF sender's VOLE-receiver share `(Δ, w)` (`VOLECorrelation.receiverView`). -/
  voleReceiver : F × (Fin mBase → F)
  /-- Stage-1 base OKVS seed. -/
  seedBase : SeedBase
  /-- Stage-2 programmed OKVS seed. -/
  seedProg : SeedProg
  /-- Receiver's masked Stage-1 OKVS commitment `A = P_base - u` (`none` on base OKVS failure). -/
  maskedBase : Option (Fin mBase → F)
  /-- Sender's uniform Stage-2 coset mask. -/
  cosetMask : Fin C → Fin mProg → F

/-- Corrupted receiver (party 1) view in two-stage RS-OPPRF. Deterministically RO-recomputable
fields (`hValR`, `oprfR`, `padR`, `maskedBase`) are omitted; recomputing them costs at most
`(2 + if C ≤ 1 then 0 else C) * nR` queries of `D`'s `qD` budget. -/
structure RsOpprfReceiverView (K F SeedBase SeedProg : Type) (C nR mBase mProg : ℕ) where
  /-- Receiver query keys. -/
  input : Fin nR → K
  /-- OPPRF receiver's VOLE-sender share `(u, v)` (`VOLECorrelation.senderView`). -/
  voleSender : (Fin mBase → F) × (Fin mBase → F)
  /-- Stage-1 base OKVS seed. -/
  seedBase : SeedBase
  /-- Stage-2 programmed OKVS seed. -/
  seedProg : SeedProg
  /-- Sender's Stage-2 coset-masked programmed OKVS table (`none` on encoder failure). -/
  progTable : Option (Fin C → Fin mProg → F)

/-- Stage-1 outputs of two-stage RS-OPPRF passed into Stage-2 PRG expansion and table encoding. -/
structure RsOpprfStage1Out (F : Type) (nS nR mBase : ℕ) where
  /-- Receiver's Stage-1 OKVS target hashes `H₁(rIn j)`. -/
  hValR : Fin nR → F
  /-- Receiver's unmasked Stage-1 base OKVS encoding (`none` on base OKVS failure). -/
  encBase : Option (Fin mBase → F)
  /-- Receiver's masked Stage-1 OKVS commitment `A = P_base - u`. -/
  maskedBase : Option (Fin mBase → F)
  /-- Receiver's Stage-1 OPRF outputs `H₂(rIn j, uR j)`. -/
  oprfR : Fin nR → F
  /-- Sender's Stage-1 OKVS target hashes `H₁(sIn.keys i)`. -/
  hValS : Fin nS → F
  /-- Sender's Stage-1 OPRF outputs `H₂(sIn.keys i, uS i)`. -/
  oprfS : Fin nS → F

/-- Full outcome of one joint execution of two-stage RS-OPPRF against the lazy random oracle. -/
structure RsOpprfExec (F SeedBase SeedProg : Type) (C nR mBase mProg : ℕ) where
  /-- Ideal VOLE correlation `(u, v, Δ, w)`. -/
  vole : VOLECorrelation F mBase
  /-- Stage-1 base OKVS seed. -/
  seedBase : SeedBase
  /-- Stage-2 programmed OKVS seed. -/
  seedProg : SeedProg
  /-- Receiver's masked Stage-1 base OKVS commitment. -/
  maskedBase : Option (Fin mBase → F)
  /-- Sender's Stage-2 uniform coset mask. -/
  cosetMask : Fin C → Fin mProg → F
  /-- Sender's Stage-2 programmed OKVS table. -/
  progTable : Option (Fin C → Fin mProg → F)
  /-- Receiver's computed OPPRF output. -/
  outR : Fin nR → Fin C → F

/-- Index of the unique sender key matching `rIn j`, if any. -/
@[expose] def rsOpprfMatchR {K F : Type} [DecidableEq K] {C nS nR : ℕ}
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (j : Fin nR) : Option (Fin nS) :=
  (List.finRange nS).find? fun i => decide (sIn.keys i = rIn j)

/-- Ideal OPPRF receiver output computed from `sIn`, `rIn`, and fresh uniform outputs `fresh`. -/
@[expose] def rsOpprfIdealOut {K F : Type} [DecidableEq K] {C nS nR : ℕ}
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (fresh : Fin nR → Fin C → F) : Fin nR → Fin C → F :=
  fun j => match rsOpprfMatchR sIn rIn j with
    | some i => sIn.vals i
    | none => fresh j

/-- Explicit-leakage (`PUnit, PUnit`) two-party OPPRF ideal functionality: returns the first
programmed payload `sIn.vals i` when `rIn j = sIn.keys i`, and an independent uniform vector
`Fin C → F` otherwise. -/
@[expose] noncomputable def rsOpprfFunctionality {K F : Type} [DecidableEq K]
    [Fintype F] [Nonempty F] (C nS nR : ℕ) :
    MPC.TwoPartyFunctionality (RsOpprfSenderInput K F C nS) (Fin nR → K)
      PUnit (Fin nR → Fin C → F) PUnit PUnit :=
  fun sIn rIn => do
    let fresh ← ProbComp.uniform (Fin nR → Fin C → F)
    return ⟨PUnit.unit, rsOpprfIdealOut sIn rIn fresh, PUnit.unit, PUnit.unit⟩

/-- Flatten `n * C` PRG expansion queries (`[]` when `C ≤ 1`, row-major `(i, col)` when `C ≥ 2`). -/
@[expose] def rsOpprfPrgExpandQueries {K F : Type} (C : ℕ) {n : ℕ} (oprfs : Fin n → F) :
    List (RsOpprfQuery K F) :=
  if C ≤ 1 then []
  else (List.finRange n).flatMap fun i =>
    (List.finRange C).map fun col => RsOpprfQuery.prgExpand (oprfs i) col.val

/-- Extract `n × C` expanded pads from base OPRF outputs `oprfs` and batch PRG answers `rawPads`. -/
@[expose] def rsOpprfExtractPads {F : Type} [Zero F] (C : ℕ) {n : ℕ} (oprfs : Fin n → F)
    (rawPads : List F) : Fin n → Fin C → F :=
  fun i col => if C ≤ 1 then oprfs i else rawPads.getD (i.val * C + col.val) 0

/-- Stage-1 lazy-RO program for two-stage RS-OPPRF: queries `okvsVal` and `finalize` for receiver
and sender and computes `encBase` and `maskedBase`. -/
@[expose] noncomputable def rsOpprfStage1Prog {K F SeedBase : Type}
    [CommRing F] {C nS nR mBase : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase) :
    ProbOracleComp (fun _ : RsOpprfQuery K F => F) (RsOpprfStage1Out F nS nR mBase) := do
  let hsR ← ((List.finRange nR).map fun j => RsOpprfQuery.okvsVal (rIn j)).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let hValR : Fin nR → F := fun j => hsR.getD j.val 0
  let encBase := baseOkvs.detEncode seedBase rIn hValR
  let maskedBase := encBase.map (voleReceiverMessage c)
  let osR ← ((List.finRange nR).map fun j =>
      RsOpprfQuery.finalize (rIn j) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j))).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let oprfR : Fin nR → F := fun j => osR.getD j.val 0
  let hsS ← ((List.finRange nS).map fun i => RsOpprfQuery.okvsVal (sIn.keys i)).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let hValS : Fin nS → F := fun i => hsS.getD i.val 0
  let osS ← (match maskedBase with
    | none => []
    | some A => (List.finRange nS).map fun i =>
        RsOpprfQuery.finalize (sIn.keys i)
          ((baseOkvs.okvsOfSeed seedBase).decode (voleSenderKey c A) (sIn.keys i) -
            c.delta * hValS i)).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let oprfS : Fin nS → F := fun i => osS.getD i.val 0
  return ⟨hValR, encBase, maskedBase, oprfR, hValS, oprfS⟩

/-- Stage-2 lazy-RO program for two-stage RS-OPPRF: expands PRG pads, samples `cosetMask`, encodes
`progTable`, and evaluates the receiver output `outR`. -/
@[expose] noncomputable def rsOpprfStage2Prog {K F SeedBase SeedProg : Type}
    [CommRing F] [Fintype F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase) (seedProg : SeedProg)
    (maskedBase : Option (Fin mBase → F)) (oprfR : Fin nR → F) (oprfS : Fin nS → F) :
    ProbOracleComp (fun _ : RsOpprfQuery K F => F)
      (RsOpprfExec F SeedBase SeedProg C nR mBase mProg) := do
  let psS ← (if maskedBase.isSome then rsOpprfPrgExpandQueries C oprfS else []).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let padS := rsOpprfExtractPads C oprfS psS
  let cosetMask ← ProbOracleComp.sample (ProbComp.uniform (Fin C → Fin mProg → F))
  let progTable :=
    if maskedBase.isSome then
      progOkvs.cosetEncodeMat seedProg sIn.keys (fun col i => sIn.vals i col + padS i col) cosetMask
    else none
  let psR ← (rsOpprfPrgExpandQueries C oprfR).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let padR := rsOpprfExtractPads C oprfR psR
  let outR : Fin nR → Fin C → F := fun j =>
    (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
  return ⟨c, seedBase, seedProg, maskedBase, cosetMask, progTable, outR⟩

/-- Core lazy-RO program for two-stage RS-OPPRF given fixed `(c, seedBase, seedProg)`, obtained by
composing `rsOpprfStage1Prog` and `rsOpprfStage2Prog`. -/
@[expose] noncomputable def rsOpprfCoreProg {K F SeedBase SeedProg : Type}
    [CommRing F] [Fintype F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase) (seedProg : SeedProg) :
    ProbOracleComp (fun _ : RsOpprfQuery K F => F)
      (RsOpprfExec F SeedBase SeedProg C nR mBase mProg) := do
  let st ← rsOpprfStage1Prog baseOkvs sIn rIn c seedBase
  rsOpprfStage2Prog C progOkvs sIn rIn c seedBase seedProg st.maskedBase st.oprfR st.oprfS

/-- Full joint real execution of two-stage RS-OPPRF against a fresh lazy uniform random oracle. -/
@[expose] noncomputable def rsOpprfRealJoint {K F SeedBase SeedProg : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF (RsOpprfExec F SeedBase SeedProg C nR mBase mProg ×
      List (RsOpprfQuery K F × F)) :=
  (voleIdealDist F mBase).bind fun c =>
    baseOkvs.seedDist.bind fun seedBase =>
      progOkvs.seedDist.bind fun seedProg =>
        ProbOracleComp.runWith
          (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
          (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn c seedBase seedProg) []

/-- Real receiver output distribution `(PUnit.unit, outR)` of two-stage RS-OPPRF. -/
@[expose] noncomputable def rsOpprfRealOutputs {K F SeedBase SeedProg : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF (PUnit.{1} × (Fin nR → Fin C → F)) :=
  (rsOpprfRealJoint C baseOkvs progOkvs sIn rIn).map fun r => (PUnit.unit, r.1.outR)

/-- Real marginal `(view₀, cache)` distribution for a corrupted sender (party 0). -/
@[expose] noncomputable def rsOpprfRealSenderView {K F SeedBase SeedProg : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF (RsOpprfSenderView K F SeedBase SeedProg C nS mBase mProg ×
      List (RsOpprfQuery K F × F)) :=
  (rsOpprfRealJoint C baseOkvs progOkvs sIn rIn).map fun r =>
    (⟨sIn, r.1.vole.receiverView, r.1.seedBase, r.1.seedProg, r.1.maskedBase,
      r.1.cosetMask⟩, r.2)

/-- Real joint `((view₁, (PUnit.unit, outR)), cache)` distribution for a corrupted receiver
(party 1). -/
@[expose] noncomputable def rsOpprfRealReceiver {K F SeedBase SeedProg : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF ((RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F))) ×
      List (RsOpprfQuery K F × F)) :=
  (rsOpprfRealJoint C baseOkvs progOkvs sIn rIn).map fun r =>
    ((⟨rIn, r.1.vole.senderView, r.1.seedBase, r.1.seedProg, r.1.progTable⟩,
      (PUnit.unit, r.1.outR)), r.2)

/-- Explicit 0-query NPROM marginal view simulator for a corrupted sender (party 0). -/
@[expose] noncomputable def rsOpprfSimSender {K F SeedBase SeedProg : Type}
    [Fintype F] [Nonempty F] (C nS mBase mProg : ℕ)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg) :
    MPC.NPROMSimulator (RsOpprfSenderInput K F C nS) PUnit PUnit
      (RsOpprfSenderView K F SeedBase SeedProg C nS mBase mProg) (RsOpprfQuery K F) F where
  sim sIn _ _ := ProbOracleComp.sample do
    let delta ← ProbComp.uniform F
    let w ← ProbComp.uniform (Fin mBase → F)
    let seedBase ← baseSeedComp
    let seedProg ← progSeedComp
    let maskedBase ← ProbComp.uniform (Fin mBase → F)
    let cosetMask ← ProbComp.uniform (Fin C → Fin mProg → F)
    return ⟨sIn, (delta, w), seedBase, seedProg, some maskedBase, cosetMask⟩

/-- Non-adaptive PROM cache patch programmed by `rsOpprfSimReceiver` on all `nR` receiver queries
(independent of `sIn.keys` and `rIn \ sIn.keys`). -/
@[expose] def rsOpprfReceiverPatch {K F SeedBase SeedProg : Type} [Ring F]
    (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (rIn : Fin nR → K) (outR : Fin nR → Fin C → F)
    (v : Fin mBase → F) (seedBase : SeedBase) (seedProg : SeedProg)
    (T : Fin C → Fin mProg → F) (oprfR : Fin nR → F) :
    List (RsOpprfQuery K F × F) :=
  let uR : Fin nR → F := fun j => (baseOkvs.okvsOfSeed seedBase).decode v (rIn j)
  let dR : Fin nR → Fin C → F := fun j col => (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j)
  if C ≤ 1 then
    (List.finRange nR).map fun j =>
      (RsOpprfQuery.finalize (rIn j) (uR j),
        if hpos : 0 < C then dR j ⟨0, hpos⟩ - outR j ⟨0, hpos⟩ else oprfR j)
  else
    let patchFin := (List.finRange nR).map fun j =>
      (RsOpprfQuery.finalize (rIn j) (uR j), oprfR j)
    let patchPrg := (List.finRange nR).flatMap fun j =>
      (List.finRange C).map fun col =>
        (RsOpprfQuery.prgExpand (oprfR j) col.val, dR j col - outR j col)
    patchFin ++ patchPrg

/-- Explicit 0-query non-adaptive PROM simulator for a corrupted receiver (party 1). -/
@[expose] noncomputable def rsOpprfSimReceiver {K F SeedBase SeedProg : Type}
    [Ring F] [Fintype F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg) :
    MPC.PROMSimulator (Fin nR → K) (Fin nR → Fin C → F) PUnit
      (RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg) (RsOpprfQuery K F) F where
  sim rIn outR _ := ProbOracleComp.sample do
    let u ← ProbComp.uniform (Fin mBase → F)
    let v ← ProbComp.uniform (Fin mBase → F)
    let seedBase ← baseSeedComp
    let seedProg ← progSeedComp
    let T ← ProbComp.uniform (Fin C → Fin mProg → F)
    let oprfR ← ProbComp.uniform (Fin nR → F)
    let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase seedProg T oprfR
    return (⟨rIn, (u, v), seedBase, seedProg, some T⟩, patch)

/-- Concrete TV output correctness error bound for two-stage RS-OPPRF (in `ℝ≥0∞`). -/
@[expose] noncomputable def rsOpprfCorrectBound {K F SeedBase SeedProg : Type}
    [Ring F] [Fintype F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) : ℝ≥0∞ :=
  baseOkvs.failBound + progOkvs.failBound +
    ((if C ≤ 1 then 0 else Nat.choose (nR + nS) 2 : ℕ) : ℝ≥0∞) / Fintype.card F

/-- Concrete PROM corrupt-receiver advantage bound for `qD`-query-bounded distinguishers (in
`ℝ≥0`, matching `MPC.TwoPartyPROMAdvBound`). Failure bounds are clamped at `1` before `.toNNReal`
so `failBound = ⊤` yields `1` rather than `0`. -/
@[expose] noncomputable def rsOpprfReceiverBound {K F SeedBase SeedProg : Type}
    [Ring F] [Fintype F] (C : ℕ) {nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (qD : ℕ) : ℝ≥0 :=
  (min baseOkvs.failBound 1).toNNReal + (min progOkvs.failBound 1).toNNReal +
    ((if C ≤ 1 then 0 else Nat.choose (nR + nS) 2 : ℕ) : ℝ≥0) / Fintype.card F +
    ((nS + qD + if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0) / Fintype.card F

end Definitions

/-! ### 2. Semi-honest corrupt-sender (receiver privacy) NPROM simulation -/

section ReceiverPrivacy

variable {K F SeedBase SeedProg : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  {C nS nR mBase mProg : ℕ}

/-- Sender-view lazy-RO run of two-stage RS-OPPRF for fixed `(c, seedBase, seedProg)`: returns
`st.maskedBase` when `useActual = true`, and `some (voleReceiverMessage c (st.encBase.getD 0))`
when `useActual = false`. -/
@[expose] noncomputable def rsOpprfSenderRunProg
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase) (seedProg : SeedProg)
    (useActual : Bool) :
    ProbOracleComp (fun _ : RsOpprfQuery K F => F)
      (RsOpprfSenderView K F SeedBase SeedProg C nS mBase mProg) := do
  let st ← rsOpprfStage1Prog baseOkvs sIn rIn c seedBase
  let _ ← (if st.maskedBase.isSome then rsOpprfPrgExpandQueries C st.oprfS else []).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let cosetMask ← ProbOracleComp.sample (ProbComp.uniform (Fin C → Fin mProg → F))
  let _ ← (rsOpprfPrgExpandQueries C st.oprfR).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let retMask :=
    if useActual then st.maskedBase else some (voleReceiverMessage c (st.encBase.getD 0))
  return ⟨sIn, c.receiverView, seedBase, seedProg, retMask, cosetMask⟩

/-- Discards all unused post-Stage-1 RO queries in `rsOpprfSenderRunProg ... false`, leaving only
the receiver's initial `okvsVal` queries and an independent uniform `cosetMask`. -/
theorem runWith_memoize_rsOpprfSenderRunProg_false_eq
    (dist : RsOpprfQuery K F → PMF F)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase) (seedProg : SeedProg)
    (D : RsOpprfSenderView K F SeedBase SeedProg C nS mBase mProg →
      ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool) :
    ((ProbOracleComp.runWith (Cslib.memoize dist)
        (rsOpprfSenderRunProg baseOkvs sIn rIn c seedBase seedProg false) []).bind fun rc =>
      (ProbOracleComp.runWith (Cslib.memoize dist) (D rc.1) rc.2).map Prod.fst) =
    (ProbOracleComp.runWith (Cslib.memoize dist)
        (((List.finRange nR).map fun j => RsOpprfQuery.okvsVal (rIn j)).mapM
          fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q) []).bind
      fun rc =>
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cosetMask =>
          (ProbOracleComp.runWith (Cslib.memoize dist)
            (D ⟨sIn, c.receiverView, seedBase, seedProg,
              some (voleReceiverMessage c ((baseOkvs.detEncode seedBase rIn
                fun j => rc.1.getD j.val 0).getD 0)), cosetMask⟩) rc.2).map Prod.fst := by
  simp only [rsOpprfSenderRunProg, rsOpprfStage1Prog, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine congrArg (PMF.bind _) (funext fun ⟨hsR, c₁⟩ => ?_)
  let tail : (Fin C → Fin mProg → F) → ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool :=
    fun cm => D ⟨sIn, c.receiverView, seedBase, seedProg,
      some (voleReceiverMessage c ((baseOkvs.detEncode seedBase rIn
        fun j => hsR.getD j.val 0).getD 0)), cm⟩
  have hdrop : ∀ {α : Type} (p : ProbOracleComp (fun _ : RsOpprfQuery K F => F) α)
      (k : α × List (RsOpprfQuery K F × F) → PMF Bool)
      (c' : List (RsOpprfQuery K F × F)),
      (∀ r, k r = (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cm =>
        (ProbOracleComp.runWith (Cslib.memoize dist) (tail cm) r.2).map Prod.fst) →
      ((ProbOracleComp.runWith (Cslib.memoize dist) p c').bind k) =
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cm =>
          (ProbOracleComp.runWith (Cslib.memoize dist) (tail cm) c').map Prod.fst := by
    intro α p k c' hk
    calc ((ProbOracleComp.runWith (Cslib.memoize dist) p c').bind k)
        = (ProbOracleComp.runWith (Cslib.memoize dist) p c').bind fun r =>
            (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cm =>
              (ProbOracleComp.runWith (Cslib.memoize dist) (tail cm) r.2).map Prod.fst :=
          congrArg (PMF.bind _) (funext fun r => hk r)
      _ = (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cm =>
            (ProbOracleComp.runWith (Cslib.memoize dist) (tail cm) c').map Prod.fst := by
          pmf_swap with cm
          exact RandomOracle.runWith_memoize_discard_prog dist p (tail cm) c'
  refine hdrop _ _ _ fun _ => hdrop _ _ _ fun _ => hdrop _ _ _ fun _ => hdrop _ _ _ fun _ => ?_
  rw [ProbOracleComp.runWith_sample, ProbComp.eval_uniform, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun cosetMask => ?_)
  exact RandomOracle.runWith_memoize_discard_prog dist _ (tail cosetMask) _

private theorem rsOpprf_sender_false_eq_sim
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (D : RsOpprfSenderView K F SeedBase SeedProg C nS mBase mProg →
      ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    Game.runOracleDistinguisher (Cslib.memoize dist)
      ((voleIdealDist F mBase).bind fun c =>
        baseOkvs.seedDist.bind fun seedBase =>
          progOkvs.seedDist.bind fun seedProg =>
            ProbOracleComp.runWith (Cslib.memoize dist)
              (rsOpprfSenderRunProg baseOkvs sIn rIn c seedBase seedProg false) []) D =
    Game.runOracleDistinguisher (Cslib.memoize dist)
      (ProbOracleComp.runWith (Cslib.memoize dist)
        ((rsOpprfSimSender C nS mBase mProg baseSeedComp progSeedComp).sim sIn PUnit.unit
          PUnit.unit) []) D := by
  intro dist
  simp only [Game.runOracleDistinguisher, PMF.bind_bind]
  simp_rw [runWith_memoize_rsOpprfSenderRunProg_false_eq]
  rw [PMF.bind_comm (voleIdealDist F mBase)]
  have hsim :
      (baseOkvs.seedDist.bind fun seedBase =>
        (voleIdealDist F mBase).bind fun c =>
          progOkvs.seedDist.bind fun seedProg =>
            (ProbOracleComp.runWith (Cslib.memoize dist)
              (((List.finRange nR).map fun j => RsOpprfQuery.okvsVal (rIn j)).mapM
                fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q) []).bind
              fun rc =>
                (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cosetMask =>
                  (ProbOracleComp.runWith (Cslib.memoize dist)
                    (D ⟨sIn, c.receiverView, seedBase, seedProg,
                      some (voleReceiverMessage c ((baseOkvs.detEncode seedBase rIn
                        fun j => rc.1.getD j.val 0).getD 0)), cosetMask⟩) rc.2).map Prod.fst) =
      (baseOkvs.seedDist.bind fun seedBase =>
        progOkvs.seedDist.bind fun seedProg =>
          (PMF.uniformOfFintype ((F × (Fin mBase → F)) × (Fin mBase → F))).bind fun swa =>
            (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cosetMask =>
              (ProbOracleComp.runWith (Cslib.memoize dist)
                (D ⟨sIn, swa.1, seedBase, seedProg, some swa.2, cosetMask⟩) []).map Prod.fst) := by
    refine congrArg (PMF.bind _) (funext fun seedBase => ?_)
    rw [PMF.bind_comm (voleIdealDist F mBase)]
    refine congrArg (PMF.bind _) (funext fun seedProg => ?_)
    rw [PMF.bind_comm (voleIdealDist F mBase)]
    have hbody : ∀ rc : List F × List (RsOpprfQuery K F × F),
        ((voleIdealDist F mBase).bind fun c =>
          (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cosetMask =>
            (ProbOracleComp.runWith (Cslib.memoize dist)
              (D ⟨sIn, c.receiverView, seedBase, seedProg,
                some (voleReceiverMessage c ((baseOkvs.detEncode seedBase rIn
                  fun j => rc.1.getD j.val 0).getD 0)), cosetMask⟩) rc.2).map Prod.fst) =
        (PMF.uniformOfFintype ((F × (Fin mBase → F)) × (Fin mBase → F))).bind fun swa =>
          (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cosetMask =>
            (ProbOracleComp.runWith (Cslib.memoize dist)
              (D ⟨sIn, swa.1, seedBase, seedProg, some swa.2, cosetMask⟩) rc.2).map Prod.fst :=
      fun rc => by
        rw [← voleIdealDist_map_psiSenderView
          ((baseOkvs.detEncode seedBase rIn fun j => rc.1.getD j.val 0).getD 0), PMF.bind_map]
        rfl
    simp_rw [hbody]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun swa => ?_)
    pmf_swap with cosetMask
    have hdisc := RandomOracle.runWith_memoize_discard_prog dist
      (((List.finRange nR).map fun j => RsOpprfQuery.okvsVal (rIn j)).mapM
        fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q)
      (D ⟨sIn, swa.1, seedBase, seedProg, some swa.2, cosetMask⟩) []
    simpa only [ProbOracleComp.runWith_bind, PMF.map_bind] using hdisc
  rw [hsim]
  simp only [rsOpprfSimSender, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
    hbaseSeed, hprogSeed, pmf_norm]
  pmf_swap with seedBase
  pmf_swap with seedProg
  have hprod : (PMF.uniformOfFintype ((F × (Fin mBase → F)) × (Fin mBase → F))) =
      (PMF.uniformOfFintype F).bind fun delta =>
        (PMF.uniformOfFintype (Fin mBase → F)).bind fun w =>
          (PMF.uniformOfFintype (Fin mBase → F)).map fun a => ((delta, w), a) := by
    simp only [PMF.uniformOfFintype_bind_map]
    relabel_uniform (Equiv.prodAssoc F (Fin mBase → F) (Fin mBase → F)).symm with p
  rw [hprod]
  simp only [pmf_norm, Function.comp_def]

/-- Marginal semi-honest corrupt-sender (receiver privacy) NPROM bound: for every injective receiver
query tuple `rIn` and every distinguisher `D` (regardless of query budget `qD`), the corrupt
sender's marginal view and post-protocol RO cache are `(min baseOkvs.failBound 1).toNNReal`-close
to the 0-query NPROM simulator `rsOpprfSimSender` (a key-revealing ideal OPPRF functionality with
joint corrupt-sender simulation is tracked under #13167). -/
theorem rsOpprf_ideal_receiver_marginal_privacy_nprom_bound
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (hrInj : Function.Injective rIn) :
    Game.OracleAdvBound
      (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
      (ProbOracleComp.runWith (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
        ((rsOpprfSimSender C nS mBase mProg baseSeedComp progSeedComp).sim sIn PUnit.unit
          PUnit.unit) [])
      (rsOpprfRealSenderView C baseOkvs progOkvs sIn rIn)
      (fun _ _ => (min baseOkvs.failBound 1).toNNReal) := by
  intro qD D _
  let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
  let hReal := fun useActual : Bool =>
    (voleIdealDist F mBase).bind fun c =>
      baseOkvs.seedDist.bind fun seedBase =>
        progOkvs.seedDist.bind fun seedProg =>
          ProbOracleComp.runWith (Cslib.memoize dist)
            (rsOpprfSenderRunProg (mProg := mProg) baseOkvs sIn rIn c seedBase seedProg
              useActual) []
  have hreal_eq : rsOpprfRealSenderView C baseOkvs progOkvs sIn rIn = hReal true := by
    simp only [rsOpprfRealSenderView, rsOpprfRealJoint, hReal, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _) (funext fun sb =>
      congrArg (PMF.bind _) (funext fun sp => ?_)))
    simp only [rsOpprfCoreProg, rsOpprfStage2Prog, rsOpprfSenderRunProg,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.pure_map, ↓reduceIte]
    rfl
  have hclose : CloseTo (hReal true) (hReal false) baseOkvs.failBound := by
    have hcomm : ∀ b : Bool, hReal b = baseOkvs.seedDist.bind fun seedBase =>
        (voleIdealDist F mBase).bind fun c => progOkvs.seedDist.bind fun seedProg =>
          ProbOracleComp.runWith (Cslib.memoize dist)
            (rsOpprfSenderRunProg (mProg := mProg) baseOkvs sIn rIn c seedBase seedProg b) [] :=
      fun _ => by dsimp only [hReal]; pmf_swap
    rw [hcomm true, hcomm false, ← add_zero baseOkvs.failBound]
    refine baseOkvs.closeTo_seedDist_bind_le_failBound rIn hrInj _ _ 0 fun seedBase hok => ?_
    have heq :
        ((voleIdealDist F mBase).bind fun c => progOkvs.seedDist.bind fun seedProg =>
          ProbOracleComp.runWith (Cslib.memoize dist)
            (rsOpprfSenderRunProg (mProg := mProg) baseOkvs sIn rIn c seedBase seedProg
              true) []) =
        ((voleIdealDist F mBase).bind fun c => progOkvs.seedDist.bind fun seedProg =>
          ProbOracleComp.runWith (Cslib.memoize dist)
            (rsOpprfSenderRunProg (mProg := mProg) baseOkvs sIn rIn c seedBase seedProg
              false) []) := by
      refine congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _) (funext fun sp => ?_))
      simp only [rsOpprfSenderRunProg, rsOpprfStage1Prog, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨hsR, c₁⟩ _ => ?_
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp
        ((baseOkvs.detEncode_isSome_indep seedBase rIn fun j => hsR.getD j.val 0).mpr hok)
      simp only [hP, Option.map_some, Option.getD_some, ↓reduceIte, Bool.false_eq_true]
    rw [heq]
    exact CloseTo.refl _
  rw [hreal_eq]
  simp only [Game.oracleDistAdvantage]
  rw [← rsOpprf_sender_false_eq_sim baseOkvs progOkvs baseSeedComp progSeedComp
    hbaseSeed hprogSeed sIn rIn D]
  exact Game.advantage_le_min_one_toNNReal (CloseTo.bind_left hclose.symm (fun r =>
    (ProbOracleComp.runWith (Cslib.memoize dist) (D r.1) r.2).map Prod.fst))

end ReceiverPrivacy

end Cslib.Crypto.Protocols.OPPRF
