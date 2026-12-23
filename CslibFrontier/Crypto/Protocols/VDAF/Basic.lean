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
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Mathlib.Data.Finset.Card
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform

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
  - `VDAF.IsSingleReportPrepRobust`: single-report non-adaptive preparation-only robustness against
    arbitrary malformed client submissions, bounding aggregator disagreement (`disagreementGame`)
    and acceptance of submissions violating a nonce-aware `validReport` (`invalidAcceptGame`) by
    `ε : ℝ≥0`. This component predicate omits correctness, aggregation refinement, and multi-report
    shared-key adaptive soundness (`#18077`).
  - `VDAF.HasBatchRefinement`: aggregation-integrity / refinement property tying every accepted
    batch of `validReport`-satisfying `ClientSubmission`s through `aggregate` and `unshard` to
    `some (aggFn aggParam ...)` on valid refined measurements.
  - `VDAF.IsSingleReportRobust`: combines `IsCorrect`, `IsSingleReportPrepRobust`, and
    `HasBatchRefinement` for single-report fresh-`vk` non-adaptive submissions (ruling out
    reject-all schemes, while still falling short of multi-report shared-`vk` adaptive soundness).
  - `VDAF.IsAdaptiveRobust`: multi-report adaptive shared-`vk` VDAF robustness for up to `Q`
    distinct-nonce queries to `adaptivePrepOracle` (`adaptivePrepRobustGame`), combining
    `IsCorrect`, nonce-space capacity for `Q` distinct nonces, the adaptive `Q`-query preparation
    bound, and `HasBatchRefinement` (ruling out both reject-all schemes and `vk`-leaking schemes
    vulnerable to cross-report adaptive forgery).
  - `VDAF.IsTPrivate`: static semi-honest `t`-privacy (view simulatability alone) for any coalition
    `I` of at most `t` corrupted aggregators together with all aggregators' final aggregate shares
    and full preparation transcripts (including shares emitted prior to partial aborts). Standalone
    `IsTPrivate` does not assert `IsCorrect`; pair with `IsCorrect` and `IsAdaptiveRobust` via
    `VDAF.IsSecure`.
  - `VDAF.IsSecure`: combined VDAF security bundling `IsAdaptiveRobust` (including `IsCorrect` and
    `HasBatchRefinement`) with `IsTPrivate`.

## Scope

This module is an intermediate interface and information-theoretic security layer (`#18077`); no
primary-source draft revision, section/page locators, or `CslibFrontierResults/` entries are
claimed, and `draft-irtf-cfrg-vdaf` is cited only as background context (locator not verified).
Computational PPT/XOF reductions and full CFRG `Prio3` / `Poplar1` instantiations remain open under
`#18077`.

## Main definitions

* `Cslib.Crypto.Protocols.VDAF.ShardOutput`, `Cslib.Crypto.Protocols.VDAF.PrepInitOutput`,
  `Cslib.Crypto.Protocols.VDAF.PrepStep`, `Cslib.Crypto.Protocols.VDAF.PrepRound`,
  `Cslib.Crypto.Protocols.VDAF.PrepTranscript`, `Cslib.Crypto.Protocols.VDAF.Report`,
  `Cslib.Crypto.Protocols.VDAF.ClientSubmission`,
  `Cslib.Crypto.Protocols.VDAF.PrepOracleQuery`,
  `Cslib.Crypto.Protocols.VDAF.PrepOracleResponse`,
  `Cslib.Crypto.Protocols.VDAF.PrepOracleState`,
  `Cslib.Crypto.Protocols.VDAF.PrepOracleSpec`,
  `Cslib.Crypto.Protocols.VDAF.ReportCoalitionView`,
  `Cslib.Crypto.Protocols.VDAF.BatchCoalitionView`: structured VDAF protocol records.
* `Cslib.Crypto.Protocols.VDAF`: abstract `s`-aggregator VDAF interface (`shard`, `prepInit`,
  `prepSharesToPrep`, `prepNext`, `aggregate`, `unshard`).
* `Cslib.Crypto.Protocols.VDAF.runPrep`, `Cslib.Crypto.Protocols.VDAF.runSubmissionsOutShares`,
  `Cslib.Crypto.Protocols.VDAF.runHonestBatch`, `Cslib.Crypto.Protocols.VDAF.realBatchView`,
  `Cslib.Crypto.Protocols.VDAF.prepQueryBad`, `Cslib.Crypto.Protocols.VDAF.adaptivePrepOracle`:
  preparation, batch submission output collection, end-to-end honest batch execution, coalition
  view experiments, per-query bad-event indicator, and the adaptive shared-key preparation oracle.
* `Cslib.Crypto.Protocols.VDAF.disagreementGame`,
  `Cslib.Crypto.Protocols.VDAF.invalidAcceptGame`,
  `Cslib.Crypto.Protocols.VDAF.adaptivePrepRobustGame`: single-report and adaptive multi-report
  robustness games.
* `Cslib.Crypto.Protocols.VDAF.IsCorrect`, `Cslib.Crypto.Protocols.VDAF.IsSingleReportPrepRobust`,
  `Cslib.Crypto.Protocols.VDAF.HasBatchRefinement`,
  `Cslib.Crypto.Protocols.VDAF.IsSingleReportRobust`,
  `Cslib.Crypto.Protocols.VDAF.IsAdaptiveRobust`, `Cslib.Crypto.Protocols.VDAF.IsTPrivate`,
  `Cslib.Crypto.Protocols.VDAF.IsSecure`: VDAF correctness, robustness, `t`-privacy, and combined
  security predicates.

## Main results

* `Cslib.Crypto.Protocols.VDAF.sequenceFin_eq_some_iff`: characterization of option sequencing
  over `Fin s`.
* `Cslib.Crypto.Protocols.VDAF.prepQueryBad_succProbability_le`: union bound on the single-query
  bad-event probability from disagreement and invalid-acceptance bounds.
* `Cslib.Crypto.Protocols.VDAF.IsAdaptiveRobust.toSingleReportRobust`: adaptive multi-report
  robustness for `Q ≥ 1` queries implies single-report robustness with the same error.
* `Cslib.Crypto.Protocols.VDAF.IsAdaptiveRobust.of_perNonceUniform`: any correct, batch-refining
  VDAF with uniform per-nonce independent verification keys `Nonce → K` whose preparation depends
  only on `vk nonce` lifts single-report error bounds `(εd, εi)` to `Q`-query adaptive multi-report
  robustness with error `Q * (εd + εi)`.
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

/-- Broadcast transcript of one preparation round: each aggregator's optional `PrepShare` (`none`
if that aggregator aborted before emitting a share in this round) together with the combined
`PrepMessage` produced by `prepSharesToPrep` (if all aggregators emitted shares and
`prepSharesToPrep` succeeded). -/
structure PrepRound (PrepShare PrepMessage : Type) (s : ℕ) where
  /-- Per-aggregator preparation shares emitted in this round (`none` if that aggregator did not
  emit a share). -/
  shares : Fin s → Option PrepShare
  /-- Combined preparation message returned by `prepSharesToPrep`, or `none` on failure or partial
  abort. -/
  message : Option PrepMessage

/-- Trailing preparation round recording any `.continue` shares emitted by aggregators when
preparation terminates (at the round limit or because another aggregator finished or rejected), or
`[]` if no aggregator returned `.continue`. -/
@[expose] def trailingContinueRounds {PrepState PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (steps : Fin s → PrepStep PrepState PrepShare OutShare) :
    List (PrepRound PrepShare PrepMessage s) :=
  if ∃ j : Fin s, (steps j).toContinue?.isSome then
    [⟨fun j => (steps j).toContinue?.map PrepInitOutput.share, none⟩]
  else
    []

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

/-- A single (possibly malformed) client submission to preparation: a nonce, a broadcast public
share, and one input share per aggregator. -/
structure ClientSubmission (Nonce PublicShare InputShare : Type) (s : ℕ) where
  /-- Public per-report nonce. -/
  nonce : Nonce
  /-- Broadcast public share. -/
  publicShare : PublicShare
  /-- Input shares delivered to the `s` aggregators. -/
  inputShares : Fin s → InputShare

/-- A single query submitted to the adaptive VDAF preparation oracle: an aggregation parameter and a
(possibly malformed) client submission. -/
structure PrepOracleQuery (AggParam Nonce PublicShare InputShare : Type) (s : ℕ) where
  /-- Aggregation parameter for this preparation run. -/
  aggParam : AggParam
  /-- Client submission to prepare under the task verification key. -/
  submission : ClientSubmission Nonce PublicShare InputShare s

/-- Public response returned by the adaptive VDAF preparation oracle on a fresh-nonce query: the
broadcast preparation round transcripts and each aggregator's acceptance bit (without exposing
private output shares). -/
structure PrepOracleResponse (PrepShare PrepMessage : Type) (s : ℕ) where
  /-- Broadcast preparation round transcripts emitted during preparation. -/
  rounds : List (PrepRound PrepShare PrepMessage s)
  /-- Per-aggregator acceptance indicator (`true` iff aggregator `j` produced an output share). -/
  accepted : Fin s → Bool

/-- State maintained by the adaptive multi-report VDAF preparation oracle under a fixed
verification key: previously prepared nonces (enforcing distinct-nonce queries) and whether any
fresh-nonce query has already caused aggregator disagreement or accepted an invalid submission. -/
structure PrepOracleState (Nonce : Type) where
  /-- Nonces already submitted to the preparation oracle. -/
  usedNonces : List Nonce
  /-- `true` once any fresh-nonce query triggers disagreement or invalid acceptance. -/
  won : Bool

/-- Oracle specification for adaptive multi-report VDAF preparation queries; duplicate nonces return
`none`, while fresh-nonce queries return `some` broadcast transcript and acceptance bits. -/
abbrev PrepOracleSpec (AggParam Nonce PublicShare InputShare PrepShare PrepMessage : Type)
    (s : ℕ) : PrepOracleQuery AggParam Nonce PublicShare InputShare s → Type :=
  fun _ => Option (PrepOracleResponse PrepShare PrepMessage s)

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
states and preparation shares, preserving every broadcast `PrepShare` emitted before termination or
partial abort. -/
@[expose] def runPrepSteps
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate) :
    ℕ → AggParam → (Fin s → PrepState) → (Fin s → PrepShare) →
      PrepTranscript PrepShare PrepMessage OutShare s
  | 0, _, _, shares => ⟨[⟨fun j => some (shares j), none⟩], fun _ => none⟩
  | 1, aggParam, states, shares =>
      let msg? := v.prepSharesToPrep aggParam shares
      let rd : PrepRound PrepShare PrepMessage s := ⟨fun j => some (shares j), msg?⟩
      match msg? with
      | none => ⟨[rd], fun _ => none⟩
      | some msg =>
          let steps := fun j => v.prepNext (states j) msg
          ⟨rd :: trailingContinueRounds steps, fun j => (steps j).toFinish?⟩
  | k + 2, aggParam, states, shares =>
      let msg? := v.prepSharesToPrep aggParam shares
      let rd : PrepRound PrepShare PrepMessage s := ⟨fun j => some (shares j), msg?⟩
      match msg? with
      | none => ⟨[rd], fun _ => none⟩
      | some msg =>
          let steps := fun j => v.prepNext (states j) msg
          match sequenceFin (fun j => (steps j).toContinue?) with
          | some nexts =>
              let tail := v.runPrepSteps (k + 1) aggParam
                (fun j => (nexts j).state) (fun j => (nexts j).share)
              ⟨rd :: tail.rounds, tail.outShares⟩
          | none =>
              ⟨rd :: trailingContinueRounds steps, fun j => (steps j).toFinish?⟩

/-- Run full preparation across all `s` aggregators on a report `(pubShare, inShares)`, retaining
any `PrepShare`s emitted by non-failing aggregators even when another aggregator aborts in
`prepInit` or `prepNext`. -/
@[expose] def runPrep
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (vk : VerifyKey) (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) :
    PrepTranscript PrepShare PrepMessage OutShare s :=
  let inits? := fun j => v.prepInit vk j aggParam nonce pubShare (inShares j)
  match sequenceFin inits? with
  | none => ⟨[⟨fun j => (inits? j).map PrepInitOutput.share, none⟩], fun _ => none⟩
  | some inits =>
      v.runPrepSteps v.prepRounds aggParam (fun j => (inits j).state) (fun j => (inits j).share)

/-- Run preparation on a batch of client submissions under `(vk, aggParam)` and collect each
aggregator's accepted output shares in submission order, returning `none` if any aggregator rejects
any submission. -/
@[expose] def runSubmissionsOutShares
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (vk : VerifyKey) (aggParam : AggParam) :
    List (ClientSubmission Nonce PublicShare InputShare s) → Option (Fin s → List OutShare)
  | [] => some (fun _ => [])
  | sub :: rest => do
      let outs ← sequenceFin
        (v.runPrep vk aggParam sub.nonce sub.publicShare sub.inputShares).outShares
      let tail ← v.runSubmissionsOutShares vk aggParam rest
      pure (fun j => outs j :: tail j)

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

/-- Intermediate single-report non-adaptive preparation-only robustness predicate (`#18077`),
falling short of full VDAF robustness (`draft-irtf-cfrg-vdaf`, locator not verified) in three ways:
it does not require `IsCorrect` (so an abort-all scheme passes vacuously), it does not constrain
how accepted output shares aggregate/unshard to `aggFn` on valid measurements (see
`HasBatchRefinement` and `IsSingleReportRobust`), and its games draw a fresh `sampleVerifyKey` per
single non-adaptive submission rather than modeling multi-report adaptive batches under a shared
verification key (see `IsAdaptiveRobust`).

Against any client submission `(aggParam, nonce, pubShare, inShares)`:
1. Honest aggregators disagree on acceptance with probability at most `ε`.
2. Any submission violating `validReport aggParam nonce pubShare inShares` is accepted by at least
   one honest aggregator with probability at most `ε`. -/
structure IsSingleReportPrepRobust
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (ε : ℝ≥0) : Prop where
  /-- Probability that honest aggregators disagree on acceptance is at most `ε`. -/
  disagreement_le : ∀ aggParam nonce pubShare inShares,
    Game.succProbability (v.disagreementGame aggParam nonce pubShare inShares) ≤ ε
  /-- Probability that any honest aggregator accepts an invalid submission is at most `ε`. -/
  invalidAccept_le : ∀ aggParam nonce pubShare inShares,
    ¬ validReport aggParam nonce pubShare inShares →
    Game.succProbability (v.invalidAcceptGame aggParam nonce pubShare inShares) ≤ ε

/-- Batch aggregation-integrity / refinement property for a VDAF relative to `validReport` and a
per-submission refinement map `refine`:
1. Every submission satisfying `validReport` refines to a `valid` measurement.
2. Under every verification key `vk` in the support of `v.sampleVerifyKey`, whenever every
   submission in a batch `subs` satisfies `validReport` and all aggregators accept every submission
   in `subs` (collecting output shares `outLists`), aggregating and unsharding `outLists` recovers
   `some (aggFn aggParam ...)` applied to the refined measurements. -/
structure HasBatchRefinement
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement) : Prop where
  /-- Every submission satisfying `validReport` refines to a `valid` measurement. -/
  refine_valid : ∀ aggParam nonce pubShare inShares,
    validReport aggParam nonce pubShare inShares →
    valid aggParam (refine aggParam nonce pubShare inShares)
  /-- Aggregating and unsharding any accepted batch of `validReport`-satisfying submissions
  recovers `some (aggFn aggParam ...)` on the refined measurements. -/
  unshard_eq : ∀ vk ∈ (ProbComp.eval v.sampleVerifyKey).support,
    ∀ aggParam (subs : List (ClientSubmission Nonce PublicShare InputShare s))
      (outLists : Fin s → List OutShare),
      (∀ sub ∈ subs, validReport aggParam sub.nonce sub.publicShare sub.inputShares) →
      v.runSubmissionsOutShares vk aggParam subs = some outLists →
      v.unshard aggParam (fun j => v.aggregate aggParam (outLists j)) subs.length =
        some (aggFn aggParam
          (subs.map fun sub => refine aggParam sub.nonce sub.publicShare sub.inputShares))

/-- Intermediate single-report non-adaptive VDAF robustness with correctness and aggregation
refinement (`#18077`): combines `IsCorrect` (excluding reject-all schemes),
`IsSingleReportPrepRobust`, and `HasBatchRefinement`, tying accepted output shares through
`aggregate` and `unshard` to `aggFn` on valid refined measurements. This predicate still falls
short of full multi-report adaptive VDAF robustness (`IsAdaptiveRobust`) because
`disagreementGame` and `invalidAcceptGame` evaluate a single non-adaptive submission under a fresh
`sampleVerifyKey` draw rather than an adaptive multi-report batch under a shared verification
key. -/
structure IsSingleReportRobust
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement)
    (ε : ℝ≥0) : Prop where
  /-- Honest batches of valid measurements are accepted and unshard to `aggFn` with probability `1`
  (ruling out reject-all schemes). -/
  correct : v.IsCorrect valid aggFn
  /-- Single-report preparation agreement and invalid-submission rejection bound. -/
  prepRobust : v.IsSingleReportPrepRobust validReport ε
  /-- Accepted valid submissions refine to valid measurements and unshard to `aggFn`. -/
  refinement : v.HasBatchRefinement valid aggFn validReport refine

/-- Boolean failure indicator for a single preparation oracle query under verification key `vk`:
`true` iff honest aggregators disagree or any aggregator accepts a submission violating
`validReport`. -/
@[expose] noncomputable def prepQueryBad
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (vk : VerifyKey) (q : PrepOracleQuery AggParam Nonce PublicShare InputShare s) : Bool :=
  let tr := v.runPrep vk q.aggParam q.submission.nonce q.submission.publicShare
    q.submission.inputShares
  !tr.consistent ||
    (open Classical in
      decide (¬ validReport q.aggParam q.submission.nonce q.submission.publicShare
        q.submission.inputShares) && tr.anyAccepted)

/-- Stateful preparation oracle for adaptive multi-report VDAF robustness under a fixed shared
verification key `vk`. Duplicate nonces are rejected with `none` without updating `won`; fresh
nonces run `v.runPrep`, return the full broadcast transcript and per-aggregator acceptance bits,
and latch `won := true` if `prepQueryBad` triggers. -/
@[expose] noncomputable def adaptivePrepOracle
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (vk : VerifyKey)
    (q : PrepOracleQuery AggParam Nonce PublicShare InputShare s)
    (st : PrepOracleState Nonce) :
    PMF (Option (PrepOracleResponse PrepShare PrepMessage s) × PrepOracleState Nonce) :=
  open Classical in
  if q.submission.nonce ∈ st.usedNonces then
    PMF.pure (none, st)
  else
    let tr := v.runPrep vk q.aggParam q.submission.nonce q.submission.publicShare
      q.submission.inputShares
    PMF.pure
      (some ⟨tr.rounds, fun j => (tr.outShares j).isSome⟩,
        ⟨q.submission.nonce :: st.usedNonces, st.won || v.prepQueryBad validReport vk q⟩)

/-- Boolean game for adaptive multi-report shared-key VDAF preparation robustness: sample a single
verification key `vk ← v.sampleVerifyKey`, run the adaptive adversary `A` against
`v.adaptivePrepOracle validReport vk`, and return whether any fresh-nonce query triggered
aggregator disagreement or accepted a submission violating `validReport`. -/
@[expose] noncomputable def adaptivePrepRobustGame
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (A : ProbOracleComp
      (PrepOracleSpec AggParam Nonce PublicShare InputShare PrepShare PrepMessage s) Unit) :
    Game :=
  (ProbComp.eval v.sampleVerifyKey).bind fun vk =>
    (ProbOracleComp.runWith (v.adaptivePrepOracle validReport vk) A ⟨[], false⟩).map
      fun res => res.2.won

/-- Multi-report adaptive shared-key VDAF robustness for up to `Q` distinct-nonce preparation
queries with failure probability at most `ε : ℝ≥0` (novel to this library; motivated as
background context by `draft-irtf-cfrg-vdaf` under `#18077`, with computationally unbounded
query-bounded `ProbOracleComp` adversaries and abstract `(validReport, refine)` in place of
PPT/XOF adversaries; implies `IsSingleReportRobust` for `1 ≤ Q` via
`IsAdaptiveRobust.toSingleReportRobust`):
1. `correct`: honest valid batches succeed and recover `aggFn` with exact probability `1`
   (excluding reject-all schemes).
2. `distinctNonces`: the nonce type supports at least `Q` distinct nonces (excluding `Nonce = Unit`
   collapse of the distinct-nonce preparation oracle).
3. `adaptivePrepRobust`: every adaptive `Q`-query adversary observing broadcast `PrepRound`
   transcripts and acceptance bits under a single shared `vk ← v.sampleVerifyKey` triggers
   disagreement or invalid acceptance with probability at most `ε`.
4. `refinement`: every accepted batch of `validReport`-satisfying submissions refines to valid
   measurements and unshards to `aggFn`. -/
structure IsAdaptiveRobust
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement)
    (Q : ℕ) (ε : ℝ≥0) : Prop where
  /-- Honest valid batches are accepted and unshard to `aggFn` with probability `1`. -/
  correct : v.IsCorrect valid aggFn
  /-- The nonce space supports at least `Q` distinct report nonces. -/
  distinctNonces : ∃ nonces : Fin Q → Nonce, Function.Injective nonces
  /-- Every `Q`-query adaptive adversary against the shared-`vk` preparation oracle wins with
  probability at most `ε`. -/
  adaptivePrepRobust :
    ∀ (A : ProbOracleComp
        (PrepOracleSpec AggParam Nonce PublicShare InputShare PrepShare PrepMessage s) Unit),
      A.IsQueryBounded Q →
      Game.succProbability (v.adaptivePrepRobustGame validReport A) ≤ ε
  /-- Accepted valid submissions refine to valid measurements and unshard to `aggFn`. -/
  refinement : v.HasBatchRefinement valid aggFn validReport refine

/-- Shrinking the query budget preserves `IsAdaptiveRobust`. -/
theorem IsAdaptiveRobust.mono_queries
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    {validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop}
    {refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement}
    {Q₁ Q₂ : ℕ} {ε : ℝ≥0} (hQ : Q₁ ≤ Q₂)
    (h : v.IsAdaptiveRobust valid aggFn validReport refine Q₂ ε) :
    v.IsAdaptiveRobust valid aggFn validReport refine Q₁ ε where
  correct := h.correct
  distinctNonces :=
    let ⟨f, hf⟩ := h.distinctNonces
    ⟨fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hQ⟩, fun _ _ heq =>
      Fin.ext (congrArg (Fin.val : Fin Q₂ → ℕ) (hf heq))⟩
  adaptivePrepRobust A hA := h.adaptivePrepRobust A (hA.mono hQ)
  refinement := h.refinement

/-- Weakening the error bound preserves `IsAdaptiveRobust`. -/
theorem IsAdaptiveRobust.mono_err
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    {validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop}
    {refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement}
    {Q : ℕ} {ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂)
    (h : v.IsAdaptiveRobust valid aggFn validReport refine Q ε₁) :
    v.IsAdaptiveRobust valid aggFn validReport refine Q ε₂ where
  correct := h.correct
  distinctNonces := h.distinctNonces
  adaptivePrepRobust A hA := (h.adaptivePrepRobust A hA).trans hε
  refinement := h.refinement

/-- Adaptive multi-report robustness for `Q ≥ 1` queries implies single-report robustness with the
same soundness error `ε`. -/
theorem IsAdaptiveRobust.toSingleReportRobust
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    {validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop}
    {refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement}
    {Q : ℕ} {ε : ℝ≥0} (hQ : 1 ≤ Q)
    (h : v.IsAdaptiveRobust valid aggFn validReport refine Q ε) :
    v.IsSingleReportRobust valid aggFn validReport refine ε where
  correct := h.correct
  refinement := h.refinement
  prepRobust :=
    let mkAdv (aggParam : AggParam) (nonce : Nonce) (pubShare : PublicShare)
        (inShares : Fin s → InputShare) :
        ProbOracleComp
          (PrepOracleSpec AggParam Nonce PublicShare InputShare PrepShare PrepMessage s) Unit := do
      let _ ← ProbOracleComp.query ⟨aggParam, ⟨nonce, pubShare, inShares⟩⟩
      pure ()
    have hBound (aggParam : AggParam) (nonce : Nonce) (pubShare : PublicShare)
        (inShares : Fin s → InputShare) :
        (mkAdv aggParam nonce pubShare inShares).IsQueryBounded Q :=
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure () 0).mono hQ
    have hGame (aggParam : AggParam) (nonce : Nonce) (pubShare : PublicShare)
        (inShares : Fin s → InputShare) :
        v.adaptivePrepRobustGame validReport (mkAdv aggParam nonce pubShare inShares) =
          (ProbComp.eval v.sampleVerifyKey).bind fun vk =>
            PMF.pure (v.prepQueryBad validReport vk ⟨aggParam, ⟨nonce, pubShare, inShares⟩⟩) := by
      simp only [adaptivePrepRobustGame, mkAdv, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, adaptivePrepOracle,
        List.not_mem_nil, ↓reduceIte, Bool.false_or, PMF.pure_bind, PMF.pure_map]
    { disagreement_le := fun aggParam nonce pubShare inShares => by
        rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
        have hle : v.disagreementGame aggParam nonce pubShare inShares true ≤
            v.adaptivePrepRobustGame validReport (mkAdv aggParam nonce pubShare inShares) true := by
          rw [hGame, disagreementGame, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun vk => mul_le_mul_right ?_ _
          simp only [ProbComp.eval_pure, PMF.pure_apply, prepQueryBad]
          cases !(v.runPrep vk aggParam nonce pubShare inShares).consistent <;> simp
        exact hle.trans (by
          rw [← Game.coe_succProbability_ennreal, ENNReal.coe_le_coe]
          exact h.adaptivePrepRobust _ (hBound aggParam nonce pubShare inShares))
      invalidAccept_le := fun aggParam nonce pubShare inShares hinv => by
        rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
        have hle : v.invalidAcceptGame aggParam nonce pubShare inShares true ≤
            v.adaptivePrepRobustGame validReport (mkAdv aggParam nonce pubShare inShares) true := by
          rw [hGame, invalidAcceptGame, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun vk => mul_le_mul_right ?_ _
          have hd : (open Classical in
              decide (¬ validReport aggParam nonce pubShare inShares)) = true := by
            classical exact decide_eq_true hinv
          simp only [ProbComp.eval_pure, PMF.pure_apply, prepQueryBad, hd, Bool.true_and]
          cases (v.runPrep vk aggParam nonce pubShare inShares).anyAccepted <;> simp
        exact hle.trans (by
          rw [← Game.coe_succProbability_ennreal, ENNReal.coe_le_coe]
          exact h.adaptivePrepRobust _ (hBound aggParam nonce pubShare inShares)) }

/-! ### Per-Nonce Uniform Verification Key Lifting -/

/-- For any VDAF and any single preparation query `q`, the probability over `sampleVerifyKey` that
`prepQueryBad` triggers is at most the sum of the single-report disagreement bound `εd` and
invalid-acceptance bound `εi` at `q`. -/
theorem prepQueryBad_succProbability_le
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    {εd εi : ℝ≥0} (q : PrepOracleQuery AggParam Nonce PublicShare InputShare s)
    (hdis : Game.succProbability (v.disagreementGame q.aggParam q.submission.nonce
      q.submission.publicShare q.submission.inputShares) ≤ εd)
    (hinv : ¬ validReport q.aggParam q.submission.nonce q.submission.publicShare
        q.submission.inputShares →
      Game.succProbability (v.invalidAcceptGame q.aggParam q.submission.nonce
        q.submission.publicShare q.submission.inputShares) ≤ εi) :
    Game.succProbability
      ((ProbComp.eval v.sampleVerifyKey).map fun vk => v.prepQueryBad validReport vk q) ≤
      εd + εi := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  have hdis' : ((ProbComp.eval v.sampleVerifyKey).map fun vk => !(v.runPrep vk q.aggParam
        q.submission.nonce q.submission.publicShare q.submission.inputShares).consistent) true ≤
      εd := by
    simpa only [disagreementGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def, ← Game.coe_succProbability_ennreal, ENNReal.coe_le_coe] using hdis
  by_cases hvr : validReport q.aggParam q.submission.nonce q.submission.publicShare
      q.submission.inputShares
  · have hd : (open Classical in decide (¬ validReport q.aggParam q.submission.nonce
        q.submission.publicShare q.submission.inputShares)) = false := by
      classical exact decide_eq_false (not_not.mpr hvr)
    simp only [prepQueryBad, hd, Bool.false_and, Bool.or_false]
    exact hdis'.trans (ENNReal.coe_le_coe.mpr le_self_add)
  · have hinv' : ((ProbComp.eval v.sampleVerifyKey).map fun vk => (v.runPrep vk q.aggParam
          q.submission.nonce q.submission.publicShare q.submission.inputShares).anyAccepted) true ≤
        εi := by
      simpa only [invalidAcceptGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        Function.comp_def, ← Game.coe_succProbability_ennreal, ENNReal.coe_le_coe] using hinv hvr
    have hd : (open Classical in decide (¬ validReport q.aggParam q.submission.nonce
        q.submission.publicShare q.submission.inputShares)) = true := by
      classical exact decide_eq_true hvr
    simp only [prepQueryBad, hd, Bool.true_and, ENNReal.coe_add, PMF.map_apply]
    rw [PMF.map_apply] at hdis' hinv'
    refine (tsum_le_tsum fun vk => ?_).trans ((Summable.tsum_add CompleteLattice.summable
      CompleteLattice.summable).trans_le (add_le_add hdis' hinv'))
    cases !(v.runPrep vk q.aggParam q.submission.nonce q.submission.publicShare
      q.submission.inputShares).consistent <;>
    cases (v.runPrep vk q.aggParam q.submission.nonce q.submission.publicShare
      q.submission.inputShares).anyAccepted <;> simp

open Cslib.Probability.PMF in
/-- Generic per-nonce uniform lifting theorem: if a correct, batch-refining VDAF samples an
independent uniform key `Nonce → K` (`Fintype Nonce`, `DecidableEq Nonce`, `Fintype K`,
`Nonempty K`), preparation on a submission with nonce `n` depends on `vk` only through `vk n`, and
single-report disagreement and invalid-acceptance probabilities are bounded by `εd` and `εi`, then
the VDAF achieves `Q`-query adaptive multi-report shared-key robustness with error
`Q * (εd + εi)`. -/
theorem IsAdaptiveRobust.of_perNonceUniform
    {K : Type} [Fintype Nonce] [DecidableEq Nonce] [Fintype K] [Nonempty K]
    {v : VDAF s Measurement AggParam (Nonce → K) Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    {validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop}
    {refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement}
    {Q : ℕ} {εd εi : ℝ≥0}
    (hcorr : v.IsCorrect valid aggFn)
    (href : v.HasBatchRefinement valid aggFn validReport refine)
    (hnonces : ∃ nonces : Fin Q → Nonce, Function.Injective nonces)
    (hsample : ProbComp.eval v.sampleVerifyKey = PMF.uniformOfFintype (Nonce → K))
    (hlocal : ∀ vk₁ vk₂ aggParam nonce pubShare inShares,
      vk₁ nonce = vk₂ nonce →
      v.runPrep vk₁ aggParam nonce pubShare inShares =
        v.runPrep vk₂ aggParam nonce pubShare inShares)
    (hdis : ∀ aggParam nonce pubShare inShares,
      Game.succProbability (v.disagreementGame aggParam nonce pubShare inShares) ≤ εd)
    (hinv : ∀ aggParam nonce pubShare inShares,
      ¬ validReport aggParam nonce pubShare inShares →
      Game.succProbability (v.invalidAcceptGame aggParam nonce pubShare inShares) ≤ εi) :
    v.IsAdaptiveRobust valid aggFn validReport refine Q (Q * (εd + εi)) := by
  refine ⟨hcorr, hnonces, fun A hA => ?_, href⟩
  let ε : ENNReal := ((εd + εi : ℝ≥0) : ENNReal)
  let run (tab : Nonce → Option K) (used : List Nonce) (B : ProbOracleComp _ Unit) :=
    ((PMF.uniformOfFintype (Nonce → K)).bind fun vk₀ =>
      (ProbOracleComp.runWith (v.adaptivePrepOracle validReport fun x => (tab x).getD (vk₀ x))
        B ⟨used, false⟩).map (·.2.won)) true
  have hmain {n : ℕ} {B} (hB : B.IsQueryBounded n) : ∀ tab used,
      (∀ x, x ∈ used ↔ (tab x).isSome) → run tab used B ≤ (n : ENNReal) * ε := by
    induction hB with
    | pure _ _ => exact fun _ _ _ => by simp only [run, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    | liftBind q cont m _ ih =>
      intro tab used htab
      rcases q with k | ⟨ap, ⟨nq, pub, ins⟩⟩
      · change run tab used (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) ≤ ↑m * ε
        simp only [run, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
        rw [PMF.bind_comm, PMF.bind_apply]
        exact (tsum_le_tsum fun i => mul_le_mul_right (ih i tab used htab) _).trans_eq
          (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
      · change run tab used (ProbOracleComp.query ⟨ap, ⟨nq, pub, ins⟩⟩ >>= cont) ≤ ↑(m + 1) * ε
        by_cases hmem : nq ∈ used
        · simp only [run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            adaptivePrepOracle, hmem, ↓reduceIte, PMF.pure_bind]
          exact (ih none tab used htab).trans (mul_le_mul_left (Nat.cast_le.mpr m.le_succ) _)
        have hnone := Option.not_isSome_iff_eq_none.mp fun h => hmem ((htab _).mpr h)
        dsimp only [run]
        rw [← uniformOfFintype_bind_bind_adaptiveUpdate
          (fun _ => nq) (fun _ _ => rfl), PMF.bind_comm, PMF.bind_apply]
        let bad (k : K) := v.prepQueryBad validReport (fun _ => k) ⟨ap, ⟨nq, pub, ins⟩⟩
        refine (tsum_le_tsum fun k => mul_le_mul_right (?_ : _ ≤
            PMF.pure (bad k) true + (m : ENNReal) * ε) _).trans ?_
        · cases hb : bad k
          · let tab' := Function.update tab nq (some k)
            have hupd (vk₀ : Nonce → K) : (fun x => (tab x).getD (Function.update vk₀ nq k x)) =
                fun x => (tab' x).getD (vk₀ x) := funext fun x => by
              by_cases hx : x = nq <;> simp [tab', hx, hnone]
            have hrun (vk₀ : Nonce → K) := hlocal (fun x => (tab' x).getD (vk₀ x)) (fun _ => k)
              ap nq pub ins (by simp [tab'])
            simp only [bad, prepQueryBad] at hb
            simp only [hupd, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              adaptivePrepOracle, hmem, ↓reduceIte, Bool.false_or, prepQueryBad, hrun, hb,
              PMF.pure_bind, PMF.pure_apply, Bool.true_eq_false, zero_add]
            exact ih _ tab' (nq :: used) fun x => by by_cases h : x = nq <;> simp [tab', h, htab x]
          · exact (PMF.coe_le_one _ _).trans (by simp only [PMF.pure_apply_self, le_self_add])
        simp only [mul_add, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
          ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Nat.cast_add, Nat.cast_one, add_mul]
        refine (add_le_add ?_ le_rfl).trans_eq (add_comm _ _)
        have hmap : ((PMF.uniformOfFintype K).bind fun k => PMF.pure (bad k)) =
            (ProbComp.eval v.sampleVerifyKey).map
              (fun vk => v.prepQueryBad validReport vk ⟨ap, ⟨nq, pub, ins⟩⟩) := by
          rw [hsample, ← uniformOfFintype_pi_map_eval (π := fun _ => K) nq, PMF.bind_map]
          exact congrArg _ (funext fun vk => by simp only [Function.comp_def, bad, prepQueryBad,
            hlocal vk (fun _ => vk nq) ap nq pub ins rfl])
        rw [← PMF.bind_apply, hmap, ← Game.coe_succProbability_ennreal]
        exact ENNReal.coe_le_coe.mpr (v.prepQueryBad_succProbability_le validReport _
          (hdis _ _ _ _) (hinv _ _ _ _))
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_mul,
    ENNReal.coe_natCast, adaptivePrepRobustGame, hsample]
  simpa only [run, Option.getD_none] using hmain hA (fun _ => none) [] (by simp)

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

/-- Information-theoretic static semi-honest `t`-privacy (view simulatability alone): for every
static coalition `I` of at most `t` corrupted aggregators, there exists a simulator that reproduces
the exact joint distribution of the verification key, all per-report coalition views (including
full preparation transcripts), and all aggregators' final aggregate shares from `aggParam`, the
report nonces, and the aggregate output alone. Because standalone view simulatability does not
assert `IsCorrect` (allowing abort-all schemes to be trivially private), pair with `IsCorrect` and
`IsAdaptiveRobust` via `IsSecure`. -/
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

/-- Combined VDAF security bundling `Q`-query adaptive multi-report shared-key robustness
(including `IsCorrect` and `HasBatchRefinement`) with static semi-honest `t`-privacy. -/
structure IsSecure
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (t Q : ℕ)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement)
    (ε : ℝ≥0) : Prop where
  /-- Adaptive multi-report shared-key robustness (including `IsCorrect` and
  `HasBatchRefinement`). -/
  robust : v.IsAdaptiveRobust valid aggFn validReport refine Q ε
  /-- Static semi-honest `t`-privacy of the joint coalition batch view. -/
  tPrivate : v.IsTPrivate t valid aggFn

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

/-! ### Partial-Abort Transcript Retention Negative Witnesses -/

/-- Negative witness for partial-abort preparation transcripts: an `s = 2` VDAF where aggregator `0`
aborts in `prepInit` while aggregator `1` broadcasts its raw secret share `xor m r` retains
aggregator `1`'s share in `runPrep.rounds`, allowing coalition `I = {0}` to recover `m` and
refuting `IsTPrivate 1`. -/
private example :
    let vAbort : VDAF 2 Bool Unit Unit Unit Unit Bool Unit Bool Unit Unit Unit Unit :=
      { prepRounds := 1
        sampleVerifyKey := pure ()
        shard := fun m _ => do
          let r ← ProbComp.uniform Bool
          pure ⟨(), fun j => if j = 0 then r else xor m r⟩
        prepInit := fun _ j _ _ _ sh => if j = 0 then none else some ⟨(), sh⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun _ _ => .reject
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    (∀ m r : Bool,
      ((vAbort.runPrep () () () () (fun j => if j = 0 then r else xor m r)).rounds.head?.bind
        (fun rd => rd.shares 1)) = some (xor m r)) ∧
    ¬ vAbort.IsTPrivate 1 (fun _ _ => True) (fun _ _ => ()) := by
  intro vAbort
  refine ⟨fun m r => by cases m <;> cases r <;> rfl, ?_⟩
  intro hPriv
  obtain ⟨sim, hSim⟩ := hPriv {0} (by simp only [Finset.card_singleton, le_refl])
  let extract : VDAF.BatchCoalitionView Unit Unit Bool Bool Unit Unit 2 {0} → Bool :=
    fun bv =>
      match bv.reportViews with
      | rv :: _ =>
          xor (rv.inputShares ⟨0, Finset.mem_singleton_self 0⟩)
            ((rv.prepRounds.head?.bind (fun rd => rd.shares 1)).getD false)
      | [] => false
  have hReal (m : Bool) :
      (ProbComp.eval (vAbort.realBatchView {0} () [⟨m, ()⟩])).map extract = PMF.pure m := by
    have hpt (r : Bool) :
        extract ⟨(), [⟨(), ({0} : Finset (Fin 2)).restrict (fun j => if j = 0 then r else xor m r),
          (vAbort.runPrep () () () () (fun j => if j = 0 then r else xor m r)).rounds⟩],
          fun _ => ()⟩ = m := by
      cases m <;> cases r <;> rfl
    simp only [VDAF.realBatchView, VDAF.runBatchPrep, vAbort, pmf_norm, PMF.map, hpt,
      PMF.bind_const]
  have hEq : PMF.pure false = PMF.pure true := by
    rw [← hReal false, ← hReal true,
      hSim () [⟨false, ()⟩] (fun _ _ => trivial),
      hSim () [⟨true, ()⟩] (fun _ _ => trivial)]
    rfl
  have hFalse : (PMF.pure false : PMF Bool) false = (PMF.pure true : PMF Bool) false :=
    congrArg (fun p => p false) hEq
  simp only [PMF.pure_apply, ↓reduceIte, Bool.false_eq_true, one_ne_zero] at hFalse

/-- Boundary witness checking that `runPrepSteps` also retains emitted preparation shares in the
`prepRounds = 0`, `prepRounds = 1` (`.continue`), and `prepRounds = 2` (mixed `.reject`/`.continue`)
branches. -/
private example (sh : Bool) :
    let v0 : VDAF 2 Bool Unit Unit Unit Unit Bool Unit Bool Unit Unit Unit Unit :=
      { prepRounds := 0
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨(), fun _ => m⟩
        prepInit := fun _ _ _ _ _ s => some ⟨(), s⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun _ _ => .reject
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    let v1 : VDAF 2 Bool Unit Unit Unit Unit Bool Bool Bool Unit Unit Unit Unit :=
      { prepRounds := 1
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨(), fun _ => m⟩
        prepInit := fun _ _ _ _ _ s => some ⟨s, false⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun st _ => .continue st st
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    let v2 : VDAF 2 Bool Unit Unit Unit Unit Bool (Fin 2 × Bool) Bool Unit Unit Unit Unit :=
      { prepRounds := 2
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨(), fun _ => m⟩
        prepInit := fun _ j _ _ _ s => some ⟨(j, s), false⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun st _ => if st.1 = 0 then .reject else .continue st st.2
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    ((v0.runPrep () () () () (fun _ => sh)).rounds.head?.bind (fun rd => rd.shares 1)) = some sh ∧
    ((v1.runPrep () () () () (fun _ => sh)).rounds.getLast?.bind (fun rd => rd.shares 1)) =
      some sh ∧
    ((v2.runPrep () () () () (fun _ => sh)).rounds.getLast?.bind (fun rd => rd.shares 1)) =
      some sh := by
  cases sh <;> exact ⟨rfl, rfl, rfl⟩

/-! ### Positive and Negative Witnesses for Correctness, Adaptive Robustness, and `IsSecure` -/

private noncomputable def perNonceZeroCheckVDAF :
    VDAF 2 (ZMod 5 × ZMod 5) Unit (Fin 2 → ZMod 5) (Fin 2) Unit (ZMod 5 × ZMod 5)
      (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) where
  prepRounds := 1
  sampleVerifyKey := ProbComp.uniform (Fin 2 → ZMod 5)
  shard p _ := do
    let r ← ProbComp.uniform (ZMod 5 × ZMod 5)
    pure ⟨(), fun j => if j = 0 then r else p - r⟩
  prepInit vk _ _ n _ sh := some ⟨sh.1, vk n * sh.2⟩
  prepSharesToPrep _ ps := some (ps 0 + ps 1)
  prepNext st msg := if msg = 0 then .finish st else .reject
  aggregate _ outs := outs.sum
  unshard _ aggs _ := some (aggs 0 + aggs 1)

private theorem perNonceZeroCheckVDAF_runPrep (vk : Fin 2 → ZMod 5) (n : Fin 2)
    (ins : Fin 2 → ZMod 5 × ZMod 5) :
    perNonceZeroCheckVDAF.runPrep vk () n () ins =
      ⟨[⟨fun j => some (vk n * (ins j).2), some (vk n * ((ins 0).2 + (ins 1).2))⟩],
        fun j => if vk n * ((ins 0).2 + (ins 1).2) = 0 then some (ins j).1 else none⟩ := by
  have hmul : vk n * (ins 0).2 + vk n * (ins 1).2 = vk n * ((ins 0).2 + (ins 1).2) := by ring
  simp only [VDAF.runPrep, VDAF.runPrepSteps, perNonceZeroCheckVDAF, sequenceFin_some,
    hmul]
  by_cases h0 : vk n * ((ins 0).2 + (ins 1).2) = 0 <;>
    simp only [trailingContinueRounds, h0, ↓reduceIte, PrepStep.toContinue?, Option.isSome_none,
      Bool.false_eq_true, exists_false, PrepStep.toFinish?]

private theorem perNonceZeroCheckVDAF_runBatchPrep_support (I : Finset (Fin 2))
    (vk : Fin 2 → ZMod 5) (rs : List (Report (ZMod 5 × ZMod 5) (Fin 2)))
    (hrs : ∀ r ∈ rs, r.measurement.2 = 0)
    (tr : BatchPrepTrace Unit (ZMod 5 × ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) 2 I)
    (htr : tr ∈ (ProbComp.eval (perNonceZeroCheckVDAF.runBatchPrep I vk () rs)).support) :
    tr.allReportsAccepted = true ∧
      (tr.outShares 0).sum + (tr.outShares 1).sum =
        (rs.map fun r => r.measurement.1).sum := by
  have hsh (p : ZMod 5 × ZMod 5) (n : Fin 2) : perNonceZeroCheckVDAF.shard p n = (do
      let r ← ProbComp.uniform (ZMod 5 × ZMod 5)
      pure ⟨(), fun j => if j = 0 then r else p - r⟩) := rfl
  induction rs generalizing tr with
  | nil =>
    simp only [runBatchPrep, pmf_norm, PMF.mem_support_pure_iff] at htr; subst htr
    simp only [List.sum_nil, add_zero, List.map_nil, and_self]
  | cons r rest ih =>
    simp only [runBatchPrep, hsh, pmf_norm, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at htr
    rcases htr with ⟨x, _, tail, htail, rfl⟩
    have hr : r.measurement.2 = 0 := hrs r List.mem_cons_self
    have ⟨hacc, hsum⟩ := ih (fun r' h => hrs r' (List.mem_cons_of_mem _ h)) tail htail
    have hz : x.2 + (r.measurement - x).2 = 0 := by simp only [Prod.snd_sub, hr]; ring
    rw [perNonceZeroCheckVDAF_runPrep]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hz, mul_zero,
      PrepTranscript.allAccepted, Option.isSome_some, implies_true, decide_true, hacc,
      Bool.and_self, List.sum_cons, List.map_cons, Prod.fst_sub, true_and]
    linear_combination hsum

private theorem perNonceZeroCheckVDAF_isCorrect :
    perNonceZeroCheckVDAF.IsCorrect (fun _ p => p.2 = 0) (fun _ ms => (ms.map Prod.fst).sum) := by
  intro ⟨⟩ reports hvalid
  simp only [runHonestBatch, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun vk _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun tr htr => ?_
  have ⟨hacc, hsum⟩ := perNonceZeroCheckVDAF_runBatchPrep_support ∅ vk reports hvalid tr htr
  simp only [hacc, ↓reduceIte, perNonceZeroCheckVDAF, hsum, List.map_map, Function.comp_def,
    ProbComp.eval_pure]

private theorem perNonceZeroCheckVDAF_isAdaptiveRobust :
    perNonceZeroCheckVDAF.IsAdaptiveRobust (fun _ p => p.2 = 0) (fun _ ms => (ms.map Prod.fst).sum)
      (fun _ _ _ ins => (ins 0).2 + (ins 1).2 = 0)
      (fun _ _ _ ins => ((ins 0).1 + (ins 1).1, (ins 0).2 + (ins 1).2))
      2 (2 * (0 + (5 : ℝ≥0)⁻¹)) := by
  have hsvk : perNonceZeroCheckVDAF.sampleVerifyKey = ProbComp.uniform (Fin 2 → ZMod 5) := rfl
  refine IsAdaptiveRobust.of_perNonceUniform perNonceZeroCheckVDAF_isCorrect
    ⟨fun _ _ _ _ h => h, ?_⟩ ⟨id, Function.injective_id⟩ (ProbComp.eval_uniform _)
    (fun _ _ _ _ _ _ h => by
      rw [perNonceZeroCheckVDAF_runPrep, perNonceZeroCheckVDAF_runPrep, h]) ?_ ?_
  · intro vk _ _ subs outLists hval hout
    induction subs generalizing outLists with
    | nil =>
      simp only [runSubmissionsOutShares, Option.some.injEq] at hout; subst hout
      simp only [perNonceZeroCheckVDAF, List.sum_nil, add_zero, List.map_nil]
    | cons sub rest ih =>
      have hsub : (sub.inputShares 0).2 + (sub.inputShares 1).2 = 0 := hval sub List.mem_cons_self
      rw [runSubmissionsOutShares, perNonceZeroCheckVDAF_runPrep] at hout
      simp only [hsub, mul_zero, ↓reduceIte, sequenceFin_some, Option.bind_eq_bind,
        Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hout
      rcases hout with ⟨tail, htail, rfl⟩
      have hih := ih tail (fun s hs => hval s (List.mem_cons_of_mem _ hs)) htail
      simp only [perNonceZeroCheckVDAF, List.sum_cons, List.map_cons, Option.some.injEq] at hih ⊢
      linear_combination hih
  · intro _ n _ ins
    have hconst (vk : Fin 2 → ZMod 5) :
        (perNonceZeroCheckVDAF.runPrep vk () n () ins).consistent = true := by
      rw [perNonceZeroCheckVDAF_runPrep]
      by_cases h0 : vk n * ((ins 0).2 + (ins 1).2) = 0
      · simp only [PrepTranscript.consistent, PrepTranscript.allAccepted, h0, ↓reduceIte,
          Option.isSome_some, implies_true, decide_true, Bool.true_or]
      · simp only [PrepTranscript.consistent, PrepTranscript.anyAccepted, h0, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, exists_false, decide_false, Bool.not_false,
          Bool.or_true]
    simp only [disagreementGame, pmf_norm, hconst, Bool.not_true, PMF.bind_const,
      Game.succProbability_pure_false, le_refl]
  · intro _ n _ ins hinv
    have hmul : ∀ y k : ZMod 5, y ≠ 0 → (k * y = 0 ↔ k = 0) := by decide
    have hpt (vk : Fin 2 → ZMod 5) :
        (perNonceZeroCheckVDAF.runPrep vk () n () ins).anyAccepted = decide (vk n = 0) := by
      rw [perNonceZeroCheckVDAF_runPrep]
      by_cases h0 : vk n = 0
      · simp only [h0, zero_mul, ↓reduceIte, PrepTranscript.anyAccepted, Option.isSome_some,
          exists_const, decide_true]
      · have hnz : vk n * ((ins 0).2 + (ins 1).2) ≠ 0 := mt (hmul _ (vk n) hinv).mp h0
        simp only [hnz, ↓reduceIte, PrepTranscript.anyAccepted, Option.isSome_none,
          Bool.false_eq_true, exists_false, decide_false, h0]
    have heval : (PMF.uniformOfFintype (Fin 2 → ZMod 5)).map (fun vk => vk n) =
        PMF.uniformOfFintype (ZMod 5) := Cslib.Probability.PMF.uniformOfFintype_pi_map_eval n
    have hgame : perNonceZeroCheckVDAF.invalidAcceptGame () n () ins =
        (PMF.uniformOfFintype (ZMod 5)).map (fun k => decide (k = 0)) := by
      rw [invalidAcceptGame, ProbComp.eval_bind, hsvk, ProbComp.eval_uniform, ← heval, PMF.map_comp]
      simp only [ProbComp.eval_pure, hpt, PMF.map, Function.comp_def]
    rw [hgame, ← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, PMF.map_apply,
      tsum_eq_single (0 : ZMod 5)]
    · simp only [decide_true, ↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat,
        ENNReal.coe_inv (by norm_num : (5 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, le_refl]
    · intro a ha; simp only [decide_eq_false ha, Bool.true_eq_false, ↓reduceIte]

private noncomputable def perNonceSimBatch (I : Finset (Fin 2)) (j₀ : Fin 2)
    (vk : Fin 2 → ZMod 5) : List (Fin 2) →
    ProbComp (List (ReportCoalitionView Unit (ZMod 5 × ZMod 5) (ZMod 5) (ZMod 5) 2 I) × ZMod 5)
  | [] => pure ([], 0)
  | n :: rest => do
    let u ← ProbComp.uniform (ZMod 5 × ZMod 5)
    let tail ← perNonceSimBatch I j₀ vk rest
    pure (⟨(), fun _ => u, [⟨fun j => some (if j = j₀ then -(vk n * u.2) else vk n * u.2),
      some 0⟩]⟩ :: tail.1, u.1 + tail.2)

private theorem perNonceZeroCheckVDAF_isTPrivate :
    perNonceZeroCheckVDAF.IsTPrivate 1 (fun _ p => p.2 = 0)
      (fun _ ms => (ms.map Prod.fst).sum) := by
  have hsvk : perNonceZeroCheckVDAF.sampleVerifyKey = ProbComp.uniform (Fin 2 → ZMod 5) := rfl
  have hsh (p : ZMod 5 × ZMod 5) (n : Fin 2) : perNonceZeroCheckVDAF.shard p n = (do
      let r ← ProbComp.uniform (ZMod 5 × ZMod 5)
      pure ⟨(), fun j => if j = 0 then r else p - r⟩) := rfl
  intro I hI
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, j₀ ∉ I := by
    by_contra! hall
    exact absurd (Finset.eq_univ_iff_forall.mpr hall ▸ hI) (by decide)
  refine ⟨fun _ nonces agg => do
      let vk ← ProbComp.uniform (Fin 2 → ZMod 5)
      let res ← perNonceSimBatch I j₀ vk nonces
      pure ⟨vk, res.1, fun j => if j = j₀ then agg - res.2 else res.2⟩,
    fun ⟨⟩ reports hvalid => ?_⟩
  simp only [realBatchView, hsvk, pmf_norm]
  refine congrArg _ (funext fun vk => ?_)
  have hbatch (rs : List (Report (ZMod 5 × ZMod 5) (Fin 2)))
      (hrs : ∀ r ∈ rs, r.measurement.2 = 0) :
      (ProbComp.eval (perNonceZeroCheckVDAF.runBatchPrep I vk () rs)).map
        (fun tr => (tr.reportViews, (tr.outShares (1 - j₀)).sum)) =
      ProbComp.eval (perNonceSimBatch I j₀ vk (rs.map Report.nonce)) := by
    induction rs with
    | nil => simp only [runBatchPrep, perNonceSimBatch, List.map_nil, pmf_norm, List.sum_nil]
    | cons r rest ih =>
      let e := if j₀ = 0 then Equiv.subLeft r.measurement else Equiv.refl _
      simp only [runBatchPrep, perNonceSimBatch, List.map_cons, hsh, pmf_norm,
        ProbComp.eval_uniform]
      rw [← ih fun r' h => hrs r' (List.mem_cons_of_mem _ h),
        ← Cslib.Probability.PMF.uniformOfFintype_bind_equiv e]
      simp only [pmf_norm]
      refine congrArg _ (funext fun u => congrArg _ (funext fun tr => ?_))
      have hstep : perNonceZeroCheckVDAF.runPrep vk () r.nonce ()
          (fun j : Fin 2 => if j = 0 then e u else r.measurement - e u) =
          ⟨[⟨fun j => some (if j = j₀ then -(vk r.nonce * u.2) else vk r.nonce * u.2), some 0⟩],
            fun j => some (if j = j₀ then r.measurement.1 - u.1 else u.1)⟩ := by
        rw [perNonceZeroCheckVDAF_runPrep]
        have hz : (e u).2 + (r.measurement - e u).2 = 0 := by
          simp only [Prod.snd_sub, hrs r List.mem_cons_self]
          ring
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hz, mul_zero]
        refine PrepTranscript.mk.injEq .. |>.mpr ⟨List.cons.injEq .. |>.mpr
          ⟨PrepRound.mk.injEq .. |>.mpr ⟨funext fun j => ?_, rfl⟩, rfl⟩, funext fun j => ?_⟩
        · fin_cases j₀ <;> fin_cases j <;> simp [e, hrs r List.mem_cons_self]
        · fin_cases j₀ <;> fin_cases j <;> simp [e]
      have hres : I.restrict (fun j : Fin 2 => if j = 0 then e u else r.measurement - e u) =
          fun _ => u := funext fun ⟨j, hj⟩ => by
        have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
        fin_cases j₀ <;> fin_cases j <;> simp_all [e, Finset.restrict]
      simp only [hstep, hres, show (1 - j₀ : Fin 2) ≠ j₀ by fin_cases j₀ <;> decide,
        ↓reduceIte, List.sum_cons]
  rw [← hbatch reports hvalid, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun tr htr => ?_
  apply congrArg PMF.pure
  simp only [perNonceZeroCheckVDAF, List.map_map, Function.comp_def, BatchCoalitionView.mk.injEq,
    true_and]
  funext j
  fin_cases j₀ <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.zero_ne_one,
      show (1 : Fin 2) ≠ 0 by decide, sub_zero, sub_self] <;>
    linear_combination (perNonceZeroCheckVDAF_runBatchPrep_support I vk reports hvalid tr htr).2

/-- Positive witness: `perNonceZeroCheckVDAF` over `ZMod 5` (`s = 2`, `Nonce = Fin 2`, non-trivial
valid and invalid measurements) simultaneously satisfies `IsCorrect`, `IsAdaptiveRobust` for
`Q = 2` distinct-nonce queries with error `2 / 5 < 1`, `IsTPrivate 1`, and full `IsSecure`. -/
private example :
    let valid : Unit → ZMod 5 × ZMod 5 → Prop := fun _ p => p.2 = 0
    let aggFn : Unit → List (ZMod 5 × ZMod 5) → ZMod 5 := fun _ ms => (ms.map Prod.fst).sum
    let validReport : Unit → Fin 2 → Unit → (Fin 2 → ZMod 5 × ZMod 5) → Prop :=
      fun _ _ _ ins => (ins 0).2 + (ins 1).2 = 0
    let refine : Unit → Fin 2 → Unit → (Fin 2 → ZMod 5 × ZMod 5) → ZMod 5 × ZMod 5 :=
      fun _ _ _ ins => ((ins 0).1 + (ins 1).1, (ins 0).2 + (ins 1).2)
    let ε : ℝ≥0 := 2 * (0 + (5 : ℝ≥0)⁻¹)
    valid () (1, 0) ∧ ¬ valid () (1, 1) ∧ (ε : ℝ) < 1 ∧
    perNonceZeroCheckVDAF.IsCorrect valid aggFn ∧
    perNonceZeroCheckVDAF.IsAdaptiveRobust valid aggFn validReport refine 2 ε ∧
    perNonceZeroCheckVDAF.IsTPrivate 1 valid aggFn ∧
    perNonceZeroCheckVDAF.IsSecure 1 2 valid aggFn validReport refine ε := by
  exact ⟨rfl, by decide, by norm_num, perNonceZeroCheckVDAF_isCorrect,
    perNonceZeroCheckVDAF_isAdaptiveRobust, perNonceZeroCheckVDAF_isTPrivate,
    ⟨perNonceZeroCheckVDAF_isAdaptiveRobust, perNonceZeroCheckVDAF_isTPrivate⟩⟩

/-- Negative witness (`rejectAllVDAF`): a VDAF that always aborts in `prepInit` satisfies
standalone `IsSingleReportPrepRobust _ 0`, yet fails `IsCorrect`, `IsSingleReportRobust`,
`IsAdaptiveRobust`, and `IsSecure` for every choice of `validReport`, `refine`, `Q`, `t`, and
`ε`. -/
private example :
    let vRej : VDAF 2 Bool Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Bool :=
      { prepRounds := 1, sampleVerifyKey := pure (), shard := fun _ _ => pure ⟨(), fun _ => ()⟩
        prepInit := fun _ _ _ _ _ _ => none, prepSharesToPrep := fun _ _ => none
        prepNext := fun _ _ => .reject, aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some false }
    vRej.IsSingleReportPrepRobust (fun _ _ _ _ => True) 0 ∧
    ¬ vRej.IsCorrect (fun _ _ => True) (fun _ _ => false) ∧
    (∀ validReport refine ε,
      ¬ vRej.IsSingleReportRobust (fun _ _ => True) (fun _ _ => false) validReport refine ε) ∧
    (∀ validReport refine Q ε,
      ¬ vRej.IsAdaptiveRobust (fun _ _ => True) (fun _ _ => false) validReport refine Q ε) ∧
    (∀ t Q validReport refine ε,
      ¬ vRej.IsSecure t Q (fun _ _ => True) (fun _ _ => false) validReport refine ε) := by
  intro vRej
  have hprep (ap n pub : Unit) (ins : Fin 2 → Unit) :
      vRej.runPrep () ap n pub ins = ⟨[⟨fun _ => none, none⟩], fun _ => none⟩ := by
    simp only [VDAF.runPrep, vRej, sequenceFin, Option.bind_eq_bind, Option.bind_none,
      Option.map_none]
  have hnotCorr : ¬ vRej.IsCorrect (fun _ _ => True) (fun _ _ => false) := by
    intro hcorr
    have hsvk : vRej.sampleVerifyKey = pure () := rfl
    have hsh : vRej.shard true () = pure ⟨(), fun _ => ()⟩ := rfl
    have hnone : ¬ ∀ j : Fin 2, (none : Option Unit).isSome = true := fun h => by
      have h0 := h 0; simp only [Option.isSome_none, Bool.false_eq_true] at h0
    have h1 := hcorr () [⟨true, ()⟩] (fun _ _ => trivial)
    simp only [runHonestBatch, runBatchPrep, hsvk, hsh, pmf_norm, hprep,
      PrepTranscript.allAccepted, hnone, decide_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at h1
    have h2 := congrArg (fun p => p none) h1
    simp only [PMF.pure_apply, ↓reduceIte, reduceCtorEq, one_ne_zero] at h2
  refine ⟨⟨fun ap n pub ins => ?_, fun _ _ _ _ h => absurd trivial h⟩,
    hnotCorr, fun _ _ _ h => hnotCorr h.correct, fun _ _ _ _ h => hnotCorr h.correct,
    fun _ _ _ _ _ h => hnotCorr h.robust.correct⟩
  have hsvk : vRej.sampleVerifyKey = pure () := rfl
  simp only [disagreementGame, hsvk, pmf_norm, hprep, PrepTranscript.consistent,
    PrepTranscript.anyAccepted, Option.isSome_none, Bool.false_eq_true, exists_false,
    decide_false, Bool.not_false, Bool.or_true, Bool.not_true, Game.succProbability_pure_false,
    le_refl]

private noncomputable def backdooredVDAF (Nonce : Type) :
    VDAF 2 (ZMod 5) Unit (ZMod 5) Nonce (Option (ZMod 5)) (ZMod 5)
      (ZMod 5 × Option (ZMod 5) × ZMod 5) (ZMod 5 × ZMod 5) (ZMod 5 × ZMod 5)
      (ZMod 5) (ZMod 5) (ZMod 5) where
  prepRounds := 1
  sampleVerifyKey := ProbComp.uniform (ZMod 5)
  shard m _ := do
    let r ← ProbComp.uniform (ZMod 5)
    pure ⟨none, fun j => if j = 0 then r else m - r⟩
  prepInit vk _ _ _ pub sh := some ⟨(vk, pub, sh), (vk, sh)⟩
  prepSharesToPrep _ ps := some ((ps 0).1, (ps 0).2 + (ps 1).2)
  prepNext st msg := if msg.2 = 0 ∨ st.2.1 = some st.1 then .finish st.2.2 else .reject
  aggregate _ outs := outs.sum
  unshard _ aggs _ := some (aggs 0 + aggs 1)

private theorem backdooredVDAF_runPrep {Nonce : Type} (vk : ZMod 5) (n : Nonce)
    (pub : Option (ZMod 5)) (ins : Fin 2 → ZMod 5) :
    (backdooredVDAF Nonce).runPrep vk () n pub ins =
      ⟨[⟨fun j => some (vk, ins j), some (vk, ins 0 + ins 1)⟩],
        fun j => if ins 0 + ins 1 = 0 ∨ pub = some vk then some (ins j) else none⟩ := by
  simp only [VDAF.runPrep, VDAF.runPrepSteps, backdooredVDAF, sequenceFin_some]
  by_cases h : ins 0 + ins 1 = 0 ∨ pub = some vk <;>
    simp only [trailingContinueRounds, h, ↓reduceIte, PrepStep.toContinue?, Option.isSome_none,
      Bool.false_eq_true, exists_false, PrepStep.toFinish?]

private theorem backdooredVDAF_isCorrect (Nonce : Type) :
    (backdooredVDAF Nonce).IsCorrect (fun _ m => m = 0) (fun _ ms => ms.sum) := by
  have hsh (m : ZMod 5) (n : Nonce) : (backdooredVDAF Nonce).shard m n = (do
      let r ← ProbComp.uniform (ZMod 5); pure ⟨none, fun j => if j = 0 then r else m - r⟩) := rfl
  have hsupp (vk : ZMod 5) (rs : List (Report (ZMod 5) Nonce))
      (hrs : ∀ r ∈ rs, r.measurement = 0)
      (tr : BatchPrepTrace (Option (ZMod 5)) (ZMod 5) (ZMod 5 × ZMod 5) (ZMod 5 × ZMod 5)
        (ZMod 5) 2 ∅)
      (htr : tr ∈ (ProbComp.eval ((backdooredVDAF Nonce).runBatchPrep ∅ vk () rs)).support) :
      tr.allReportsAccepted = true ∧
        (tr.outShares 0).sum + (tr.outShares 1).sum = (rs.map Report.measurement).sum := by
    induction rs generalizing tr with
    | nil =>
      simp only [runBatchPrep, pmf_norm, PMF.mem_support_pure_iff] at htr; subst htr
      simp only [List.sum_nil, add_zero, List.map_nil, and_self]
    | cons r rest ih =>
      simp only [runBatchPrep, hsh, pmf_norm, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at htr
      rcases htr with ⟨x, _, tail, htail, rfl⟩
      have hr : r.measurement = 0 := hrs r List.mem_cons_self
      have ⟨hacc, hsum⟩ := ih (fun r' h => hrs r' (List.mem_cons_of_mem _ h)) tail htail
      rw [backdooredVDAF_runPrep]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hr, zero_sub, add_neg_cancel, true_or,
        PrepTranscript.allAccepted, Option.isSome_some, implies_true, decide_true, hacc,
        Bool.and_self, List.sum_cons, List.map_cons, true_and]
      linear_combination hsum
  intro ⟨⟩ reports hvalid
  simp only [runHonestBatch, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun vk _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun tr htr => ?_
  have ⟨hacc, hsum⟩ := hsupp vk reports hvalid tr htr
  simp only [hacc, ↓reduceIte, backdooredVDAF, hsum, ProbComp.eval_pure]

private theorem backdooredVDAF_singleReportRobust (Nonce : Type) :
    (backdooredVDAF Nonce).IsSingleReportRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
      (fun _ _ _ ins => ins 0 + ins 1 = 0) (fun _ _ _ ins => ins 0 + ins 1) (5 : ℝ≥0)⁻¹ := by
  have hsvk : (backdooredVDAF Nonce).sampleVerifyKey = ProbComp.uniform (ZMod 5) := rfl
  refine ⟨backdooredVDAF_isCorrect Nonce, ⟨?_, ?_⟩, ⟨fun _ _ _ _ h => h, ?_⟩⟩
  · intro _ n pub ins
    have hconst (vk : ZMod 5) :
        ((backdooredVDAF Nonce).runPrep vk () n pub ins).consistent = true := by
      rw [backdooredVDAF_runPrep]
      by_cases h : ins 0 + ins 1 = 0 ∨ pub = some vk
      · simp only [PrepTranscript.consistent, PrepTranscript.allAccepted, h, ↓reduceIte,
          Option.isSome_some, implies_true, decide_true, Bool.true_or]
      · simp only [PrepTranscript.consistent, PrepTranscript.anyAccepted, h, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, exists_false, decide_false, Bool.not_false,
          Bool.or_true]
    simp only [disagreementGame, pmf_norm, hconst, Bool.not_true, PMF.bind_const,
      Game.succProbability_pure_false, zero_le]
  · intro _ n pub ins hinv
    have hany (vk : ZMod 5) :
        ((backdooredVDAF Nonce).runPrep vk () n pub ins).anyAccepted = decide (pub = some vk) := by
      rw [backdooredVDAF_runPrep]
      by_cases hp : pub = some vk
      · simp only [hp, or_true, ↓reduceIte, PrepTranscript.anyAccepted, Option.isSome_some,
          exists_const, decide_true]
      · simp only [PrepTranscript.anyAccepted, hinv, hp, or_self, ↓reduceIte, Option.isSome_none,
          Bool.false_eq_true, exists_false, decide_false]
    cases pub with
    | none =>
      simp only [invalidAcceptGame, pmf_norm, hany, reduceCtorEq, decide_false, PMF.bind_const,
        Game.succProbability_pure_false, zero_le]
    | some v =>
      rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
      simp only [invalidAcceptGame, hsvk, pmf_norm, ProbComp.eval_uniform, hany, Option.some.injEq,
        PMF.bind_apply, PMF.pure_apply]
      rw [tsum_eq_single v]
      · simp only [decide_true, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply, ZMod.card,
          Nat.cast_ofNat, ENNReal.coe_inv (by norm_num : (5 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
          le_refl]
      · intro a ha
        simp only [decide_eq_false (Ne.symm ha), Bool.true_eq_false, ↓reduceIte, mul_zero]
  · intro vk _ _ subs outLists hval hout
    induction subs generalizing outLists with
    | nil =>
      simp only [runSubmissionsOutShares, Option.some.injEq] at hout; subst hout
      simp only [backdooredVDAF, List.sum_nil, add_zero, List.map_nil]
    | cons sub rest ih =>
      have hsub : sub.inputShares 0 + sub.inputShares 1 = 0 := hval sub List.mem_cons_self
      rw [runSubmissionsOutShares, backdooredVDAF_runPrep] at hout
      simp only [hsub, true_or, ↓reduceIte, sequenceFin_some, Option.bind_eq_bind,
        Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hout
      rcases hout with ⟨tail, htail, rfl⟩
      have hih := ih tail (fun s hs => hval s (List.mem_cons_of_mem _ hs)) htail
      simp only [backdooredVDAF, List.sum_cons, List.map_cons, Option.some.injEq] at hih ⊢
      linear_combination hih

private def backdoorForgeAdv :
    ProbOracleComp
      (PrepOracleSpec Unit Bool (Option (ZMod 5)) (ZMod 5) (ZMod 5 × ZMod 5) (ZMod 5 × ZMod 5) 2)
      Unit := do
  let r1 ← ProbOracleComp.query ⟨(), ⟨false, none, fun _ => 0⟩⟩
  let leakedVk := (r1.bind fun resp =>
    (resp.rounds.head?.bind fun rd => rd.shares 0).map Prod.fst).getD 0
  let _ ← ProbOracleComp.query ⟨(), ⟨true, some leakedVk, fun j => if j = 0 then 1 else 0⟩⟩
  pure ()

private theorem backdoorForgeAdv_isQueryBounded : backdoorForgeAdv.IsQueryBounded 2 :=
  ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure () 0)

private theorem backdoorForgeAdv_succ_one
    (validReport : Unit → Bool → Option (ZMod 5) → (Fin 2 → ZMod 5) → Prop)
    (hnotVR : ∀ vk : ZMod 5, ¬ validReport () true (some vk) (fun j => if j = 0 then 1 else 0)) :
    Game.succProbability
      ((backdooredVDAF Bool).adaptivePrepRobustGame validReport backdoorForgeAdv) = 1 := by
  have hwin (vk : ZMod 5) :
      (ProbOracleComp.runWith ((backdooredVDAF Bool).adaptivePrepOracle validReport vk)
          backdoorForgeAdv ⟨[], false⟩).map (fun res => res.2.won) = PMF.pure true := by
    have hq1 : (backdooredVDAF Bool).adaptivePrepOracle validReport vk
        ⟨(), ⟨false, none, fun _ => 0⟩⟩ ⟨[], false⟩ =
        PMF.pure
          (some ⟨[⟨fun _ => some (vk, 0), some (vk, 0 + 0)⟩], fun _ => true⟩,
            ⟨[false], (backdooredVDAF Bool).prepQueryBad validReport vk
              ⟨(), ⟨false, none, fun _ => 0⟩⟩⟩) := by
      simp only [adaptivePrepOracle, backdooredVDAF_runPrep, List.not_mem_nil, ↓reduceIte,
        add_zero, true_or, Option.isSome_some, Bool.false_or]
    have hbad2 : (backdooredVDAF Bool).prepQueryBad validReport vk
        ⟨(), ⟨true, some vk, fun j => if j = 0 then 1 else 0⟩⟩ = true := by
      have hd : (open Classical in
          decide (¬ validReport () true (some vk) (fun j => if j = 0 then 1 else 0))) = true := by
        classical exact decide_eq_true (hnotVR vk)
      simp only [prepQueryBad, backdooredVDAF_runPrep, or_true, ↓reduceIte,
        PrepTranscript.anyAccepted, Option.isSome_some, exists_const, decide_true, hd,
        Bool.true_and, Bool.or_true]
    rw [backdoorForgeAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq1,
      PMF.pure_bind]
    simp only [Option.bind_some, List.head?_cons, Option.map_some, Option.getD_some,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      adaptivePrepOracle, List.mem_singleton, Bool.true_eq_false, ↓reduceIte, hbad2,
      Bool.or_true, PMF.pure_bind, PMF.pure_map]
  simp only [adaptivePrepRobustGame, hwin, PMF.bind_const, Game.succProbability_pure_true]

/-- Boundary + negative witness (`backdooredVDAF Unit`): broadcasting `vk` in round-1 `PrepShare`
still passes `IsCorrect` and single-report `IsSingleReportRobust` at `1 / 5 < 1`, yet fails
`IsAdaptiveRobust` for `Q = 2` because `Nonce = Unit` cannot supply two distinct nonces. -/
private example :
    (backdooredVDAF Unit).IsCorrect (fun _ m => m = 0) (fun _ ms => ms.sum) ∧
    (backdooredVDAF Unit).IsSingleReportRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
      (fun _ _ _ ins => ins 0 + ins 1 = 0) (fun _ _ _ ins => ins 0 + ins 1) (5 : ℝ≥0)⁻¹ ∧
    ∀ validReport refine ε,
      ¬ (backdooredVDAF Unit).IsAdaptiveRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
        validReport refine 2 ε := by
  refine ⟨backdooredVDAF_isCorrect Unit, backdooredVDAF_singleReportRobust Unit, fun _ _ _ h => ?_⟩
  rcases h.distinctNonces with ⟨f, hf⟩
  have h01 : (0 : Fin 2) = 1 := hf (Subsingleton.elim _ _)
  exact absurd h01 (by decide)

/-- Checked attack witness on `adaptivePrepRobustGame`: the 2-query adaptive adversary
`backdoorForgeAdv` reads `vk` from report 1's broadcast `PrepShare` (`nonce = false`) and forges
an invalid measurement `1 ≠ 0` on report 2 (`nonce = true`), winning `adaptivePrepRobustGame` with
exact probability `1`. -/
private example :
    Game.succProbability ((backdooredVDAF Bool).adaptivePrepRobustGame
      (fun _ _ _ ins => ins 0 + ins 1 = 0) backdoorForgeAdv) = 1 :=
  backdoorForgeAdv_succ_one _ fun _ => by decide

/-- Negative witness (`backdooredVDAF Bool`): even with multi-report nonces (`Bool`) and passing
`IsSingleReportRobust` at `1 / 5 < 1`, `backdooredVDAF Bool` fails `IsAdaptiveRobust` for `Q = 2`
under EVERY `validReport`, `refine`, and `(ε : ℝ) < 1`. -/
private example :
    (backdooredVDAF Bool).IsSingleReportRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
      (fun _ _ _ ins => ins 0 + ins 1 = 0) (fun _ _ _ ins => ins 0 + ins 1) (5 : ℝ≥0)⁻¹ ∧
    ∀ validReport refine (ε : ℝ≥0), (ε : ℝ) < 1 →
      ¬ (backdooredVDAF Bool).IsAdaptiveRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
        validReport refine 2 ε := by
  refine ⟨backdooredVDAF_singleReportRobust Bool, fun validReport refine ε hε hRob => ?_⟩
  let insBad : Fin 2 → ZMod 5 := fun j => if j = 0 then 1 else 0
  have hnotVR (vk : ZMod 5) : ¬ validReport () true (some vk) insBad := by
    intro hvr
    have hsupp : vk ∈ (ProbComp.eval (backdooredVDAF Bool).sampleVerifyKey).support := by
      simp only [backdooredVDAF, ProbComp.eval_uniform]
      exact Cslib.Probability.PMF.mem_support_uniformOfFintype vk
    have hrun : (backdooredVDAF Bool).runSubmissionsOutShares vk () [⟨true, some vk, insBad⟩] =
        some (fun j => [insBad j]) := by
      simp only [runSubmissionsOutShares, backdooredVDAF_runPrep, or_true, ↓reduceIte,
        sequenceFin_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have hun := hRob.refinement.unshard_eq vk hsupp () [⟨true, some vk, insBad⟩]
      (fun j => [insBad j]) (fun s hs => (List.mem_singleton.mp hs) ▸ hvr) hrun
    have href : refine () true (some vk) insBad = 0 :=
      hRob.refinement.refine_valid () true (some vk) insBad hvr
    simp only [backdooredVDAF, insBad, List.sum_cons, List.sum_nil, add_zero, List.map_cons,
      List.map_nil, href, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Option.some.injEq] at hun
    exact absurd hun (by decide)
  have hone := backdoorForgeAdv_succ_one validReport hnotVR
  have hle : (1 : ℝ) ≤ (ε : ℝ) := by
    exact_mod_cast hone ▸ hRob.adaptivePrepRobust backdoorForgeAdv backdoorForgeAdv_isQueryBounded
  linarith

end VDAF

end Cslib.Crypto.Protocols
