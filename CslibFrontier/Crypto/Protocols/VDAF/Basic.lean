/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Verifiable Distributed Aggregation Functions (VDAF)

Intermediate formalization of the abstract syntax, execution semantics, and information-theoretic
security definitions for Verifiable Distributed Aggregation Functions (VDAFs), motivated by the
IRTF CFRG Internet-Draft `draft-irtf-cfrg-vdaf` (background context only; locator not verified;
tracking issue `#18077`):

* `Cslib.Crypto.Protocols.VDAF`: an `s`-aggregator VDAF parameterized by its protocol data types,
  verification-key sampler `sampleVerifyKey`, probabilistic client sharding algorithm `shard`,
  preparation lifecycle (`prepInit`, `prepSharesToPrep`, `prepNext`, `prepRounds`), per-aggregator
  `aggregate`, and collector `unshard`.
* Execution semantics: `sequenceFin`, `runPrepSteps`, `runPrep`, `runHonestBatch`, and
  `realBatchView` execute preparation, full honest batch aggregation, and the joint view observed by
  a static semi-honest coalition `I : Finset (Fin s)` together with all aggregators' final aggregate
  shares.
* Security notions:
  - `VDAF.IsCorrect`: honest sharding, preparation, aggregation, and unsharding of valid reports
    recovers the target aggregate function `aggFn` with exact probability `1`.
  - `VDAF.IsRobust`: against arbitrary malformed client submissions, honest aggregators disagree
    (`disagreementGame`) or accept an invalid report (`invalidAcceptGame`) with probability at most
    `ε : ℝ≥0`.
  - `VDAF.IsTPrivate`: any coalition `I` of at most `t` corrupted aggregators (even together with
    all aggregators' final aggregate shares and full preparation transcripts) has a joint view
    perfectly simulatable from the aggregation parameter, report nonces, and aggregate output alone.

## Scope

This module is an intermediate interface and information-theoretic security layer (`#18077`); no
primary-source draft revision, section/page locators, or `CslibFrontierResults/` entries are
claimed, and `draft-irtf-cfrg-vdaf` is cited only as background context (locator not verified).

## Main definitions

* `Cslib.Crypto.Protocols.VDAF.ShardOutput`, `Cslib.Crypto.Protocols.VDAF.PrepInitOutput`,
  `Cslib.Crypto.Protocols.VDAF.PrepStep`, `Cslib.Crypto.Protocols.VDAF.PrepRound`,
  `Cslib.Crypto.Protocols.VDAF.PrepTranscript`, `Cslib.Crypto.Protocols.VDAF.Report`,
  `Cslib.Crypto.Protocols.VDAF.ReportCoalitionView`,
  `Cslib.Crypto.Protocols.VDAF.BatchCoalitionView`: structured VDAF protocol records.
* `Cslib.Crypto.Protocols.VDAF`: abstract `s`-aggregator VDAF interface (`shard`, `prepInit`,
  `prepSharesToPrep`, `prepNext`, `aggregate`, `unshard`).
* `Cslib.Crypto.Protocols.VDAF.runPrep`, `Cslib.Crypto.Protocols.VDAF.runHonestBatch`,
  `Cslib.Crypto.Protocols.VDAF.realBatchView`: preparation, end-to-end honest batch execution, and
  coalition view experiments.
* `Cslib.Crypto.Protocols.VDAF.disagreementGame`,
  `Cslib.Crypto.Protocols.VDAF.invalidAcceptGame`: Boolean robustness games.
* `Cslib.Crypto.Protocols.VDAF.IsCorrect`, `Cslib.Crypto.Protocols.VDAF.IsRobust`,
  `Cslib.Crypto.Protocols.VDAF.IsTPrivate`: VDAF correctness, robustness, and `t`-privacy.

## Main results

* `Cslib.Crypto.Protocols.VDAF.sequenceFin_eq_some_iff`: characterization of option sequencing
  over `Fin s`.
* `Cslib.Crypto.Protocols.VDAF.IsTPrivate.exists_sim_advantage_eq_zero`: exact `t`-privacy implies
  zero distinguishing advantage against the simulator for every Boolean distinguisher.

## References

* R. Barnes, D. Cook, C. Patton, P. Schoppmann,
  *Verifiable Distributed Aggregation Functions* (`draft-irtf-cfrg-vdaf`, background context;
  locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols

open Cslib.Crypto Cslib.Probability
open scoped NNReal

namespace VDAF

/-- Sequence a finite tuple of optional values into an optional tuple, returning `none` if any
coordinate is `none`. -/
@[expose] def sequenceFin {α : Type} : {s : ℕ} → (Fin s → Option α) → Option (Fin s → α)
  | 0, _ => some Fin.elim0
  | _ + 1, f => do
      let a ← f 0
      let rest ← sequenceFin (fun i => f i.succ)
      pure (Fin.cons a rest)

/-- `sequenceFin f = some g` holds if and only if every coordinate `f i` equals `some (g i)`. -/
theorem sequenceFin_eq_some_iff {α : Type} :
    ∀ {s : ℕ} (f : Fin s → Option α) (g : Fin s → α),
      sequenceFin f = some g ↔ ∀ i : Fin s, f i = some (g i)
  | 0, _, _ => by
      simp only [sequenceFin, Option.some.injEq]
      exact ⟨fun _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i⟩
  | s + 1, f, g => by
      constructor
      · intro h
        simp only [sequenceFin, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h
        rcases h with ⟨a, ha, rest, hrest, rfl⟩
        have htail := (sequenceFin_eq_some_iff (fun i => f i.succ) rest).mp hrest
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa only [Fin.cons_zero] using ha
        · intro j
          simpa only [Fin.cons_succ] using htail j
      · intro h
        have h0 : f 0 = some (g 0) := h 0
        have htail : sequenceFin (fun i => f i.succ) = some (fun i => g i.succ) :=
          (sequenceFin_eq_some_iff (fun i => f i.succ) (fun i => g i.succ)).mpr
            (fun i => h i.succ)
        simp only [sequenceFin, Option.bind_eq_bind, h0, Option.bind_some, htail,
          Option.pure_def, Option.some.injEq]
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
        · intro j
          simp only [Fin.cons_succ]

/-- Applying `sequenceFin` to a tuple of `some` values returns the underlying function. -/
@[simp] theorem sequenceFin_some {α : Type} {s : ℕ} (g : Fin s → α) :
    sequenceFin (fun i => some (g i)) = some g :=
  (sequenceFin_eq_some_iff _ _).mpr fun _ => rfl

/-- Output of a client's `shard` invocation: a broadcast public share and one private input share
per aggregator. -/
structure ShardOutput (PublicShare InputShare : Type) (s : ℕ) where
  /-- Public share broadcast to all aggregators. -/
  publicShare : PublicShare
  /-- Private input shares, one per aggregator. -/
  inputShares : Fin s → InputShare

/-- Output of a single aggregator's `prepInit` call: its initial preparation state and first
preparation share. -/
structure PrepInitOutput (PrepState PrepShare : Type) where
  /-- Local preparation state retained for `prepNext`. -/
  state : PrepState
  /-- Preparation share broadcast to peer aggregators. -/
  share : PrepShare

/-- Transition returned by an aggregator's `prepNext` call. -/
inductive PrepStep (PrepState PrepShare OutShare : Type) where
  /-- Continue preparation for another round with updated state and broadcast share. -/
  | continue (state : PrepState) (share : PrepShare)
  /-- Finish preparation and emit the aggregator's output share. -/
  | finish (outShare : OutShare)
  /-- Reject the report as invalid. -/
  | reject

/-- Extract the continuation state and share from a `PrepStep`, or `none` if finished/rejected. -/
@[expose] def PrepStep.toContinue? {PrepState PrepShare OutShare : Type} :
    PrepStep PrepState PrepShare OutShare → Option (PrepInitOutput PrepState PrepShare)
  | .continue st sh => some ⟨st, sh⟩
  | .finish _ => none
  | .reject => none

/-- Extract the output share from a `PrepStep`, or `none` if continuing/rejected. -/
@[expose] def PrepStep.toFinish? {PrepState PrepShare OutShare : Type} :
    PrepStep PrepState PrepShare OutShare → Option OutShare
  | .finish out => some out
  | .continue _ _ => none
  | .reject => none

/-- Broadcast transcript of one preparation round: each aggregator's `PrepShare` together with the
combined `PrepMessage` produced by `prepSharesToPrep` (if valid). -/
structure PrepRound (PrepShare PrepMessage : Type) (s : ℕ) where
  /-- Preparation shares emitted by all `s` aggregators in this round. -/
  shares : Fin s → PrepShare
  /-- Combined preparation message returned by `prepSharesToPrep`, or `none` on failure. -/
  message : Option PrepMessage

/-- Full outcome of running preparation on a single report across all `s` aggregators: the list of
round transcripts and each aggregator's optional output share (`none` on rejection). -/
structure PrepTranscript (PrepShare PrepMessage OutShare : Type) (s : ℕ) where
  /-- Broadcast round transcripts in execution order. -/
  rounds : List (PrepRound PrepShare PrepMessage s)
  /-- Per-aggregator preparation output (`some out` on acceptance, `none` on rejection). -/
  outShares : Fin s → Option OutShare

/-- `true` iff every aggregator accepted and produced an output share. -/
@[expose] def PrepTranscript.allAccepted {PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (tr : PrepTranscript PrepShare PrepMessage OutShare s) : Bool :=
  decide (∀ j : Fin s, (tr.outShares j).isSome)

/-- `true` iff at least one aggregator accepted and produced an output share. -/
@[expose] def PrepTranscript.anyAccepted {PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (tr : PrepTranscript PrepShare PrepMessage OutShare s) : Bool :=
  decide (∃ j : Fin s, (tr.outShares j).isSome)

/-- `true` iff all aggregators agree on acceptance versus rejection. -/
@[expose] def PrepTranscript.consistent {PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (tr : PrepTranscript PrepShare PrepMessage OutShare s) : Bool :=
  tr.allAccepted || !tr.anyAccepted

/-- A single client report input consisting of a measurement and its per-report nonce. -/
structure Report (Measurement Nonce : Type) where
  /-- The client's private measurement. -/
  measurement : Measurement
  /-- Public per-report nonce. -/
  nonce : Nonce

/-- View of a single report observed by a static coalition `I : Finset (Fin s)` of aggregators: the
public share, the coalition's input shares, and the broadcast preparation round transcripts. -/
structure ReportCoalitionView (PublicShare InputShare PrepShare PrepMessage : Type)
    (s : ℕ) (I : Finset (Fin s)) where
  /-- Broadcast public share of the report. -/
  publicShare : PublicShare
  /-- Private input shares received by the corrupted aggregators in `I`. -/
  inputShares : (j : I) → InputShare
  /-- Broadcast preparation shares and messages exchanged during preparation. -/
  prepRounds : List (PrepRound PrepShare PrepMessage s)

/-- Joint batch view observed by a static coalition `I : Finset (Fin s)` of aggregators together
with all aggregators' final aggregate shares (modeling collusion with the collector). -/
structure BatchCoalitionView
    (VerifyKey PublicShare InputShare PrepShare PrepMessage AggShare : Type)
    (s : ℕ) (I : Finset (Fin s)) where
  /-- Shared verification key sampled for the aggregation task. -/
  verifyKey : VerifyKey
  /-- Per-report views observed during sharding and preparation. -/
  reportViews : List (ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I)
  /-- Final aggregate shares submitted by all `s` aggregators to the collector. -/
  aggShares : Fin s → AggShare

/-- Result of sharding and preparing a batch of honest client reports for a fixed verification key:
the per-report coalition views together with each aggregator's list of accepted output shares. -/
structure BatchPrepTrace
    (PublicShare InputShare PrepShare PrepMessage OutShare : Type)
    (s : ℕ) (I : Finset (Fin s)) where
  /-- Per-report coalition views in report order. -/
  reportViews : List (ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I)
  /-- Output shares collected by each aggregator (appended whenever that aggregator accepts). -/
  outShares : Fin s → List OutShare
  /-- `true` iff every report in the batch was accepted by all `s` aggregators. -/
  allReportsAccepted : Bool

end VDAF

/-- Abstract `s`-aggregator Verifiable Distributed Aggregation Function (motivated by
`draft-irtf-cfrg-vdaf`, locator not verified) parameterized by its protocol data types. -/
structure VDAF (s : ℕ)
    (Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type) where
  /-- Maximum number of preparation rounds (`1` for `Prio3`). -/
  prepRounds : ℕ
  /-- Sampler for the shared verification key. -/
  sampleVerifyKey : ProbComp VerifyKey
  /-- Probabilistic client sharding algorithm. -/
  shard : Measurement → Nonce → ProbComp (VDAF.ShardOutput PublicShare InputShare s)
  /-- Per-aggregator preparation initialization. -/
  prepInit : VerifyKey → Fin s → AggParam → Nonce → PublicShare → InputShare →
    Option (VDAF.PrepInitOutput PrepState PrepShare)
  /-- Combine all `s` preparation shares into a preparation message. -/
  prepSharesToPrep : AggParam → (Fin s → PrepShare) → Option PrepMessage
  /-- Per-aggregator preparation transition function. -/
  prepNext : PrepState → PrepMessage → VDAF.PrepStep PrepState PrepShare OutShare
  /-- Per-aggregator accumulation of output shares into an aggregate share. -/
  aggregate : AggParam → List OutShare → AggShare
  /-- Collector reconstruction of the final aggregate from all `s` aggregate shares and report
  count. -/
  unshard : AggParam → (Fin s → AggShare) → ℕ → Option Aggregate

namespace VDAF

variable {s : ℕ}
variable {Measurement AggParam VerifyKey Nonce PublicShare InputShare
  PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type}

/-- Execute up to `fuel` rounds of `prepSharesToPrep` and `prepNext` from initial per-aggregator
states and preparation shares. -/
@[expose] def runPrepSteps
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate) :
    ℕ → AggParam → (Fin s → PrepState) → (Fin s → PrepShare) →
      PrepTranscript PrepShare PrepMessage OutShare s
  | 0, _, _, _ => ⟨[], fun _ => none⟩
  | 1, aggParam, states, shares =>
      let msg? := v.prepSharesToPrep aggParam shares
      let rd : PrepRound PrepShare PrepMessage s := ⟨shares, msg?⟩
      match msg? with
      | none => ⟨[rd], fun _ => none⟩
      | some msg => ⟨[rd], fun j => (v.prepNext (states j) msg).toFinish?⟩
  | k + 2, aggParam, states, shares =>
      let msg? := v.prepSharesToPrep aggParam shares
      let rd : PrepRound PrepShare PrepMessage s := ⟨shares, msg?⟩
      match msg? with
      | none => ⟨[rd], fun _ => none⟩
      | some msg =>
          let steps := fun j => v.prepNext (states j) msg
          match sequenceFin (fun j => (steps j).toContinue?) with
          | some nexts =>
              let tail := v.runPrepSteps (k + 1) aggParam
                (fun j => (nexts j).state) (fun j => (nexts j).share)
              ⟨rd :: tail.rounds, tail.outShares⟩
          | none => ⟨[rd], fun j => (steps j).toFinish?⟩

/-- Run full preparation across all `s` aggregators on a report `(pubShare, inShares)`. -/
@[expose] def runPrep
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (vk : VerifyKey) (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) :
    PrepTranscript PrepShare PrepMessage OutShare s :=
  match sequenceFin (fun j => v.prepInit vk j aggParam nonce pubShare (inShares j)) with
  | none => ⟨[], fun _ => none⟩
  | some inits =>
      v.runPrepSteps v.prepRounds aggParam (fun j => (inits j).state) (fun j => (inits j).share)

/-- Shard and prepare a list of honest client reports under a fixed verification key `vk`,
recording both the coalition `I`'s report views and each aggregator's accepted output shares. -/
@[expose] def runBatchPrep
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin s)) (vk : VerifyKey) (aggParam : AggParam) :
    List (Report Measurement Nonce) →
      ProbComp (BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare s I)
  | [] => pure ⟨[], fun _ => [], true⟩
  | rep :: rest => do
      let sh ← v.shard rep.measurement rep.nonce
      let tr := v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares
      let tail ← v.runBatchPrep I vk aggParam rest
      let rv : ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let outs : Fin s → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tail.outShares j
        | none => tail.outShares j
      pure ⟨rv :: tail.reportViews, outs, tr.allAccepted && tail.allReportsAccepted⟩

/-- Full honest end-to-end VDAF execution on a batch of client reports: sample `vk`, shard and
prepare each report, accumulate each aggregator's output shares via `aggregate`, and combine via
`unshard` (returning `none` if any report failed preparation). -/
@[expose] def runHonestBatch
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (aggParam : AggParam) (reports : List (Report Measurement Nonce)) :
    ProbComp (Option Aggregate) := do
  let vk ← v.sampleVerifyKey
  let trace ← v.runBatchPrep ∅ vk aggParam reports
  if trace.allReportsAccepted then
    pure (v.unshard aggParam (fun j => v.aggregate aggParam (trace.outShares j)) reports.length)
  else
    pure none

/-- Exact VDAF correctness: on any batch of valid reports, honest sharding, preparation,
aggregation, and unsharding recovers `aggFn` with probability `1`. -/
@[expose] def IsCorrect
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate) : Prop :=
  ∀ (aggParam : AggParam) (reports : List (Report Measurement Nonce)),
    (∀ r ∈ reports, valid aggParam r.measurement) →
    ProbComp.eval (v.runHonestBatch aggParam reports) =
      PMF.pure (some (aggFn aggParam (reports.map Report.measurement)))

/-- Boolean game testing whether a client submission causes honest aggregators to disagree on
acceptance versus rejection during preparation. -/
@[expose] noncomputable def disagreementGame
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) : Game :=
  ProbComp.eval do
    let vk ← v.sampleVerifyKey
    pure !(v.runPrep vk aggParam nonce pubShare inShares).consistent

/-- Boolean game testing whether a client submission is accepted by at least one honest aggregator
during preparation. -/
@[expose] noncomputable def invalidAcceptGame
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) : Game :=
  ProbComp.eval do
    let vk ← v.sampleVerifyKey
    pure (v.runPrep vk aggParam nonce pubShare inShares).anyAccepted

/-- Single-report non-adaptive information-theoretic VDAF robustness with soundness error
`ε : ℝ≥0` against a malicious client submitting arbitrary malformed shares:
1. No submission causes honest aggregators to disagree with probability exceeding `ε`.
2. No submission violating `validReport` is accepted by any honest aggregator with probability
   exceeding `ε`. -/
structure IsRobust
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → PublicShare → (Fin s → InputShare) → Prop)
    (ε : ℝ≥0) : Prop where
  /-- Probability that honest aggregators disagree on acceptance is at most `ε`. -/
  disagreement_le : ∀ aggParam nonce pubShare inShares,
    Game.succProbability (v.disagreementGame aggParam nonce pubShare inShares) ≤ ε
  /-- Probability that any honest aggregator accepts an invalid submission is at most `ε`. -/
  invalidAccept_le : ∀ aggParam nonce pubShare inShares,
    ¬ validReport aggParam pubShare inShares →
    Game.succProbability (v.invalidAcceptGame aggParam nonce pubShare inShares) ≤ ε

/-- Real batch view observed by a static coalition `I : Finset (Fin s)` of corrupted aggregators
together with all aggregators' final aggregate shares. -/
@[expose] def realBatchView
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin s)) (aggParam : AggParam)
    (reports : List (Report Measurement Nonce)) :
    ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
      PrepShare PrepMessage AggShare s I) := do
  let vk ← v.sampleVerifyKey
  let trace ← v.runBatchPrep I vk aggParam reports
  pure ⟨vk, trace.reportViews, fun j => v.aggregate aggParam (trace.outShares j)⟩

/-- Information-theoretic static semi-honest `t`-privacy: for every static coalition `I` of at most
`t` corrupted aggregators, there exists a simulator that reproduces the exact joint distribution
of the verification key, all per-report coalition views (including full preparation transcripts),
and all aggregators' final aggregate shares from `aggParam`, the report nonces, and the aggregate
output alone. -/
@[expose] def IsTPrivate
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (t : ℕ) (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate) : Prop :=
  ∀ (I : Finset (Fin s)), I.card ≤ t →
    ∃ sim : AggParam → List Nonce → Aggregate →
        ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I),
      ∀ (aggParam : AggParam) (reports : List (Report Measurement Nonce)),
        (∀ r ∈ reports, valid aggParam r.measurement) →
        ProbComp.eval (v.realBatchView I aggParam reports) =
          ProbComp.eval (sim aggParam (reports.map Report.nonce)
            (aggFn aggParam (reports.map Report.measurement)))

/-- Any `t`-private VDAF gives zero distinguishing advantage against the simulator for every
coalition `I` of size at most `t` and every Boolean distinguisher `D`. -/
theorem IsTPrivate.exists_sim_advantage_eq_zero
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {t : ℕ} {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    (hpriv : v.IsTPrivate t valid aggFn) {I : Finset (Fin s)} (hI : I.card ≤ t) :
    ∃ sim : AggParam → List Nonce → Aggregate →
        ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I),
      ∀ (aggParam : AggParam) (reports : List (Report Measurement Nonce))
        (D : BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I → ProbComp Bool),
        (∀ r ∈ reports, valid aggParam r.measurement) →
        Game.advantage
          (ProbComp.eval (v.realBatchView I aggParam reports >>= D))
          (ProbComp.eval (sim aggParam (reports.map Report.nonce)
            (aggFn aggParam (reports.map Report.measurement)) >>= D)) = 0 := by
  obtain ⟨sim, hsim⟩ := hpriv I hI
  refine ⟨sim, fun aggParam reports D hvalid => ?_⟩
  simp only [pmf_norm, hsim aggParam reports hvalid]
  exact Game.advantage_self _

end VDAF

end Cslib.Crypto.Protocols
