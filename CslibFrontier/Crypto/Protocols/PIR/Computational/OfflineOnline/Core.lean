/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Unified Offline-Online Single-Server Computational PIR Core Interface

Core interface for multi-query offline-online single-server computational Private Information
Retrieval (cPIR), tracked under `#12909`. This module unifies stateless schemes, offline-hint
preprocessing schemes (such as SimplePIR), zero-hint server-preprocessing schemes (such as
HintlessPIR and ReInsPIRe), and stateful bounded-epoch schemes (such as EpochPIR) under one
concrete-wire `OfflineOnlineCPIR` record.

## Anti-cheating wire architecture

Offline preprocessing is factored into four explicit stages:

1. `sampleCRS`: samples a database-independent public CRS `crs : CRS κ`.
2. `clientSetup`: runs on `crs` alone (no database access), producing `(cst0, setupUploadWire)`.
3. `serverPreprocess`: deterministically computes `(sst0, hintWire)` from `(D, crs,
   setupUploadWire)`.
4. `clientInit`: deterministically initializes online client state from `(cst0, crs, hintWire)`.

Consequently, `hintWire : List Bool` is the **only** channel carrying database-dependent
information from `D` to `ClientState`, and `serverPreprocess` introduces no hidden unrecorded
randomness. When `HasHintBound 0` holds, every supported `hintWire` is `[]`, so `clientInit`
is provably independent of `D` (`clientInit_db_indep_of_hintBound_zero`). Furthermore, `ServerView`
includes `hintWire` alongside `(crs, setupUploadWire, queryWires)`, blocking hint-pad smuggling.

## Shared-distribution guarantee

Both `runQueries` (correctness) and `multiQueryServerView` (multi-query adaptive privacy) are
projections of a single execution trace `runAdaptiveTrace`, ensuring that correctness and privacy
reason about the exact same samplers and state transitions.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR`: unified offline-online cPIR
  protocol record with deterministic `serverPreprocess`, `κ`-indexed state types, and concrete
  `List Bool` wires.
* `Cslib.Crypto.Protocols.PIR.Computational.AdaptiveQueryStrategy`: adaptive `Q`-query index
  strategy observing `(crs, setupUploadWire, hintWire)` and prior query wires.
* `Cslib.Crypto.Protocols.PIR.Computational.ExecutionTrace`,
  `Cslib.Crypto.Protocols.PIR.Computational.ServerView`: full wire/output transcript and
  server-observable view `(crs, setupUploadWire, hintWire, queryWires)`.
* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.runAdaptiveTrace`,
  `runTrace`, `runQueries`, `runSingle`, `multiQueryServerView`: shared-distribution execution
  and server-view laws.
* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.IsCorrectFor`, `IsCorrectForOn`,
  `IsStatCorrectFor`, `IsCorrect`: multi-query perfect and `δ`-statistical correctness.
* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.HasSetupUploadBound`,
  `HasHintBound`, `HasUploadBound`, `HasDownloadBound`: concrete worst-case wire bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.multiQueryAdvantage`,
  `IsMultiQueryCompPrivate`: concrete and uniform strict-PPT multi-query adaptive privacy.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.closeTo_runQueries_of_stepFailure_le`:
  `Q * ε`-statistical `Q`-query correctness from an invariant and a per-round failure bound `ε`
  (union bound through the shared execution trace).
* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.totalComm_le_of_bounds`: exact
  amortized total wire bound `B_setup κ + B_hint κ + Q * (B_up κ + B_down κ)`.
* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.multiQueryAdvantage_ideal_le_sum`,
  `stateless_multiQueryAdvantage_le`, `closeTo_runStatelessSuffix_approx`: generic stateless
  `Q`-query adaptive hybrid lifting and adaptive suffix `CloseTo` bound.

## Scope and modeling boundaries

* **Security model**: Models an honest-but-curious (semi-honest) server observing
  `(crs, setupUploadWire, hintWire, queryWires)`; malicious servers and verifiable PIR are outside
  scope. `AdaptiveQueryStrategy` chooses each index deterministically from `(crs, setupUploadWire,
  hintWire, priorQueryWires)` without shared randomness/state with the word-level distinguisher.
* **Fixed database shape and query count**: Database index and entry types `(ι, β)` and query
  count `Q` are fixed constants outside `κ`; growing families and honest-party machine runtime
  certificates remain tracked under `#12909`.
* **Original formalization**: This module provides an original Lean interface and generic hybrid
  lifting framework (no specific internal theorem locators from external papers are claimed).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Core Unified Interface -/

/-- A unified offline-online single-server computational PIR protocol for databases `ι → β`,
parameterized by security parameter `κ : ℕ`. Offline setup is factored into `(sampleCRS,
clientSetup, serverPreprocess, clientInit)` so that `hintWire : List Bool` is the sole channel from
the database `D` to `ClientState`. -/
structure OfflineOnlineCPIR (ι : Type) (β : Type := Bool) where
  /-- Database-independent public CRS type at security parameter `κ`. -/
  CRS : ℕ → Type
  /-- Database-independent client offline secret state type. -/
  ClientSetupState : ℕ → Type
  /-- Server preprocessed state type (may evolve across queries in stateful epochs). -/
  ServerState : ℕ → Type
  /-- Client online state type (initialized only from `(ClientSetupState, CRS, hintWire)`). -/
  ClientState : ℕ → Type
  /-- Per-query ephemeral client state type. -/
  QueryState : ℕ → Type
  /-- Sample the database-independent public CRS. -/
  sampleCRS : (κ : ℕ) → ProbComp (CRS κ)
  /-- Database-independent client offline setup returning `(cst0, setupUploadWire)`. -/
  clientSetup : (κ : ℕ) → CRS κ → ProbComp (ClientSetupState κ × List Bool)
  /-- Deterministic server offline preprocessing on `(D, crs, setupUploadWire)`, returning
  `(sst0, hintWire)`. -/
  serverPreprocess : (κ : ℕ) → (ι → β) → CRS κ → List Bool → ServerState κ × List Bool
  /-- Deterministic client online state initialization from `(cst0, crs, hintWire)`. -/
  clientInit : (κ : ℕ) → ClientSetupState κ → CRS κ → List Bool → ClientState κ
  /-- Online client query generation returning `(cst', qst, queryWire)`. -/
  query : (κ : ℕ) → ClientState κ → ι →
    ProbComp (ClientState κ × QueryState κ × List Bool)
  /-- Deterministic online server answer returning `(sst', answerWire)`. -/
  answer : (κ : ℕ) → (ι → β) → ServerState κ → List Bool → ServerState κ × List Bool
  /-- Deterministic client reconstruction from `(i, cst, qst, answerWire)`. -/
  reconstruct : (κ : ℕ) → ι → ClientState κ → QueryState κ → List Bool → β

/-- Deterministic adaptive `Q`-query index selection strategy for an `OfflineOnlineCPIR` protocol
at security parameter `κ`: chooses the `k`-th queried index from `(crs, setupUploadWire, hintWire)`
and the previous `k` online query wires (with no coins shared with the distinguisher). -/
structure AdaptiveQueryStrategy {ι β : Type} (P : OfflineOnlineCPIR ι β) (κ Q : ℕ) where
  /-- Select the `k`-th target index from the CRS, setup upload wire, hint wire, and prior query
  wires. -/
  choose : (k : Fin Q) → P.CRS κ → List Bool → List Bool → (Fin k.val → List Bool) → ι

/-- Lift a fixed static query sequence `is : Fin Q → ι` to an `AdaptiveQueryStrategy`. -/
@[expose] def AdaptiveQueryStrategy.ofStatic {ι β : Type} {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (is : Fin Q → ι) : AdaptiveQueryStrategy P κ Q where
  choose k _ _ _ _ := is k

/-- Complete concrete wire and output transcript of a `Q`-query execution of `P`. -/
structure ExecutionTrace {ι β : Type} (P : OfflineOnlineCPIR ι β) (κ Q : ℕ) where
  /-- Sampled database-independent public CRS. -/
  crs : P.CRS κ
  /-- Client-to-server offline setup upload wire. -/
  setupUploadWire : List Bool
  /-- Server-to-client offline database hint wire. -/
  hintWire : List Bool
  /-- Online client-to-server query wires for steps `0, …, Q - 1`. -/
  queryWires : Fin Q → List Bool
  /-- Online server-to-client answer wires for steps `0, …, Q - 1`. -/
  answerWires : Fin Q → List Bool
  /-- Reconstructed database entries for steps `0, …, Q - 1`. -/
  outputs : Fin Q → β

/-- Server-observable execution view `(crs, setupUploadWire, hintWire, queryWires)` across `Q`
adaptive queries. -/
structure ServerView {ι β : Type} (P : OfflineOnlineCPIR ι β) (κ Q : ℕ) where
  /-- Sampled database-independent public CRS. -/
  crs : P.CRS κ
  /-- Client-to-server offline setup upload wire. -/
  setupUploadWire : List Bool
  /-- Server-to-client offline database hint wire. -/
  hintWire : List Bool
  /-- Online client-to-server query wires sent in steps `0, …, Q - 1`. -/
  queryWires : Fin Q → List Bool

/-- Total concrete wire communication (in bits) across offline setup, hint download, and `Q` online
query-answer rounds. -/
@[expose] def ExecutionTrace.totalComm {ι β : Type} {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (tr : ExecutionTrace P κ Q) : ℕ :=
  tr.setupUploadWire.length + tr.hintWire.length +
    ∑ k : Fin Q, ((tr.queryWires k).length + (tr.answerWires k).length)

/-- Intermediate online execution state after `k` adaptive queries. -/
structure LoopState {ι β : Type} (P : OfflineOnlineCPIR ι β) (κ k : ℕ) where
  /-- Current client online state. -/
  clientState : P.ClientState κ
  /-- Current server state. -/
  serverState : P.ServerState κ
  /-- Online query wires sent in steps `0, …, k - 1`. -/
  queryWires : Fin k → List Bool
  /-- Online answer wires received in steps `0, …, k - 1`. -/
  answerWires : Fin k → List Bool
  /-- Reconstructed client outputs in steps `0, …, k - 1`. -/
  outputs : Fin k → β

namespace OfflineOnlineCPIR

variable {ι β : Type}

/-! ### 2. Execution, Shared Distribution, and Correctness -/

/-- Execute the first `k ≤ Q` online query-answer-reconstruct rounds under adaptive strategy
`strat`, threading `(clientState, serverState)` and accumulating all concrete wires and outputs. -/
@[expose] def runAdaptiveLoop (P : OfflineOnlineCPIR ι β) (κ : ℕ) (D : ι → β)
    (crs : P.CRS κ) (setupWire hintWire : List Bool)
    (cst0 : P.ClientState κ) (sst0 : P.ServerState κ)
    {Q : ℕ} (strat : AdaptiveQueryStrategy P κ Q) :
    (k : ℕ) → k ≤ Q → ProbComp (LoopState P κ k)
  | 0, _ => pure ⟨cst0, sst0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  | k + 1, hk => do
      let st ← P.runAdaptiveLoop κ D crs setupWire hintWire cst0 sst0 strat k
        (Nat.le_of_succ_le hk)
      let idx := strat.choose ⟨k, hk⟩ crs setupWire hintWire st.queryWires
      let (cst', qst, qW) ← P.query κ st.clientState idx
      let (sst', aW) := P.answer κ D st.serverState qW
      let out := P.reconstruct κ idx st.clientState qst aW
      return ⟨cst', sst', Fin.snoc st.queryWires qW, Fin.snoc st.answerWires aW,
        Fin.snoc st.outputs out⟩

/-- Full `Q`-query adaptive execution trace: runs `sampleCRS → clientSetup → serverPreprocess →
clientInit`, followed by `Q` online rounds of `runAdaptiveLoop`. -/
@[expose] def runAdaptiveTrace (P : OfflineOnlineCPIR ι β) (κ : ℕ) (D : ι → β) (Q : ℕ)
    (strat : AdaptiveQueryStrategy P κ Q) : ProbComp (ExecutionTrace P κ Q) := do
  let crs ← P.sampleCRS κ
  let (cst0, setupWire) ← P.clientSetup κ crs
  let (sst0, hintWire) := P.serverPreprocess κ D crs setupWire
  let cst := P.clientInit κ cst0 crs hintWire
  let st ← P.runAdaptiveLoop κ D crs setupWire hintWire cst sst0 strat Q le_rfl
  return ⟨crs, setupWire, hintWire, st.queryWires, st.answerWires, st.outputs⟩

/-- Full `Q`-query execution trace for a static query vector `is : Fin Q → ι`. -/
@[expose] def runTrace (P : OfflineOnlineCPIR ι β) (κ : ℕ) (D : ι → β) (Q : ℕ) (is : Fin Q → ι) :
    ProbComp (ExecutionTrace P κ Q) :=
  P.runAdaptiveTrace κ D Q (.ofStatic is)

/-- Execute `Q` queries `is : Fin Q → ι` against database `D` and return the `Q` reconstructed
entries. -/
@[expose] def runQueries (P : OfflineOnlineCPIR ι β) (κ : ℕ) (D : ι → β) (Q : ℕ)
    (is : Fin Q → ι) : ProbComp (Fin Q → β) :=
  ExecutionTrace.outputs <$> P.runTrace κ D Q is

/-- Single-query (`Q = 1`) specialization of `runQueries`. -/
@[expose] def runSingle (P : OfflineOnlineCPIR ι β) (κ : ℕ) (D : ι → β) (i : ι) : ProbComp β :=
  (fun out => out 0) <$> P.runQueries κ D 1 (fun _ => i)

/-- Query-only adaptive online loop tracking `(clientState, queryWires)` without computing server
answers or client reconstructions. -/
@[expose] def runQueryLoop (P : OfflineOnlineCPIR ι β) (κ : ℕ)
    (crs : P.CRS κ) (setupWire hintWire : List Bool) (cst0 : P.ClientState κ)
    {Q : ℕ} (strat : AdaptiveQueryStrategy P κ Q) :
    (k : ℕ) → k ≤ Q → ProbComp (P.ClientState κ × (Fin k → List Bool))
  | 0, _ => pure (cst0, Fin.elim0)
  | k + 1, hk => do
      let (cst, qs) ← P.runQueryLoop κ crs setupWire hintWire cst0 strat k (Nat.le_of_succ_le hk)
      let idx := strat.choose ⟨k, hk⟩ crs setupWire hintWire qs
      let (cst', _, qW) ← P.query κ cst idx
      return (cst', Fin.snoc qs qW)

/-- Server's view `⟨crs, setupUploadWire, hintWire, queryWires⟩` across `Q` adaptive queries under
`strat`, defined directly as a projection of `runAdaptiveTrace`. -/
@[expose] def multiQueryServerView (P : OfflineOnlineCPIR ι β) (κ : ℕ) (D : ι → β) (Q : ℕ)
    (strat : AdaptiveQueryStrategy P κ Q) : ProbComp (ServerView P κ Q) :=
  (fun tr => ⟨tr.crs, tr.setupUploadWire, tr.hintWire, tr.queryWires⟩) <$>
    P.runAdaptiveTrace κ D Q strat

private theorem eval_map_runAdaptiveLoop_eq_runQueryLoop (P : OfflineOnlineCPIR ι β) (κ : ℕ)
    (D : ι → β) (crs : P.CRS κ) (setupWire hintWire : List Bool)
    (cst0 : P.ClientState κ) (sst0 : P.ServerState κ)
    {Q : ℕ} (strat : AdaptiveQueryStrategy P κ Q) (k : ℕ) (hk : k ≤ Q) :
    (ProbComp.eval (P.runAdaptiveLoop κ D crs setupWire hintWire cst0 sst0 strat k hk)).map
        (fun st => (st.clientState, st.queryWires)) =
      ProbComp.eval (P.runQueryLoop κ crs setupWire hintWire cst0 strat k hk) := by
  induction k with
  | zero => simp [runAdaptiveLoop, runQueryLoop, pmf_norm]
  | succ k ih =>
    simp only [runAdaptiveLoop, runQueryLoop, pmf_norm]
    rw [← ih (Nat.le_of_succ_le hk), PMF.bind_map]
    rfl

/-- Simplified law of `multiQueryServerView`: drops pure `answer`/`reconstruct` while preserving
the exact shared `sampleCRS → clientSetup → serverPreprocess → clientInit → query` distribution. -/
theorem eval_multiQueryServerView (P : OfflineOnlineCPIR ι β) (κ : ℕ) (D : ι → β) (Q : ℕ)
    (strat : AdaptiveQueryStrategy P κ Q) :
    ProbComp.eval (P.multiQueryServerView κ D Q strat) =
      ProbComp.eval (do
        let crs ← P.sampleCRS κ
        let (cst0, setupWire) ← P.clientSetup κ crs
        let (_, hintWire) := P.serverPreprocess κ D crs setupWire
        let cst := P.clientInit κ cst0 crs hintWire
        let (_, qs) ← P.runQueryLoop κ crs setupWire hintWire cst strat Q le_rfl
        return ⟨crs, setupWire, hintWire, qs⟩) := by
  simp only [multiQueryServerView, runAdaptiveTrace, pmf_norm]
  refine congrArg (ProbComp.eval (P.sampleCRS κ)).bind (funext fun crs => ?_)
  refine congrArg (ProbComp.eval (P.clientSetup κ crs)).bind (funext fun ⟨cst0, setupWire⟩ => ?_)
  rw [← P.eval_map_runAdaptiveLoop_eq_runQueryLoop κ D crs setupWire
    (P.serverPreprocess κ D crs setupWire).2
    (P.clientInit κ cst0 crs (P.serverPreprocess κ D crs setupWire).2)
    (P.serverPreprocess κ D crs setupWire).1 strat Q le_rfl, PMF.bind_map]
  rfl

/-- Perfect `Q`-query correctness: for every `κ`, database `D`, and query sequence `is : Fin Q → ι`,
`runQueries` returns `fun k => D (is k)` with probability `1`. -/
@[expose] def IsCorrectFor (P : OfflineOnlineCPIR ι β) (Q : ℕ) : Prop :=
  ∀ κ D (is : Fin Q → ι), ProbComp.eval (P.runQueries κ D Q is) = PMF.pure (fun k => D (is k))

/-- Per-database perfect `Q`-query correctness on a fixed database `D`. -/
@[expose] def IsCorrectForOn (P : OfflineOnlineCPIR ι β) (D : ι → β) (Q : ℕ) : Prop :=
  ∀ κ (is : Fin Q → ι), ProbComp.eval (P.runQueries κ D Q is) = PMF.pure (fun k => D (is k))

/-- `δ`-statistical `Q`-query correctness (over static sequences `is : Fin Q → ι` in `runTrace`):
for every `κ`, `D`, and `is`, the output distribution of `runQueries` is within statistical
distance `δ κ` of `PMF.pure (fun k => D (is k))`. -/
@[expose] def IsStatCorrectFor (P : OfflineOnlineCPIR ι β) (Q : ℕ) (δ : ℕ → ℝ≥0) : Prop :=
  ∀ κ D (is : Fin Q → ι),
    CloseTo (ProbComp.eval (P.runQueries κ D Q is)) (PMF.pure (fun k => D (is k))) (δ κ)

/-- Unbounded-query perfect correctness: `IsCorrectFor Q` holds for every query count `Q`. -/
@[expose] def IsCorrect (P : OfflineOnlineCPIR ι β) : Prop :=
  ∀ Q, P.IsCorrectFor Q

/-- Global `IsCorrectFor` implies per-database `IsCorrectForOn`. -/
theorem IsCorrectFor.isCorrectForOn {P : OfflineOnlineCPIR ι β} {Q : ℕ}
    (h : P.IsCorrectFor Q) (D : ι → β) : P.IsCorrectForOn D Q :=
  fun κ is => h κ D is

/-- Perfect `Q`-query correctness implies `0`-statistical correctness. -/
theorem IsCorrectFor.isStatCorrectFor_zero {P : OfflineOnlineCPIR ι β} {Q : ℕ}
    (h : P.IsCorrectFor Q) : P.IsStatCorrectFor Q 0 := by
  intro κ D is
  rw [h κ D is]
  exact CloseTo.refl _

/-- Enlarging the statistical error bound preserves `IsStatCorrectFor`. -/
theorem IsStatCorrectFor.mono {P : OfflineOnlineCPIR ι β} {Q : ℕ} {δ δ' : ℕ → ℝ≥0}
    (h : P.IsStatCorrectFor Q δ) (hle : ∀ κ, δ κ ≤ δ' κ) : P.IsStatCorrectFor Q δ' :=
  fun κ D is => (h κ D is).mono (ENNReal.coe_le_coe.mpr (hle κ))

/-- Support characterization of `IsCorrectFor`: every supported `Q`-query trace reconstructs
`D (is k)` at every slot `k : Fin Q`. -/
theorem isCorrectFor_iff_forall_mem_support {P : OfflineOnlineCPIR ι β} {Q : ℕ} :
    P.IsCorrectFor Q ↔
      ∀ κ D (is : Fin Q → ι), ∀ tr ∈ (ProbComp.eval (P.runTrace κ D Q is)).support,
        tr.outputs = fun k => D (is k) := by
  refine forall₃_congr fun κ D is => ?_
  rw [runQueries, ProbComp.eval_map]
  exact Cslib.Probability.PMF.map_eq_pure_iff

/-- Loop-invariant induction helper for proving multi-query correctness (both stateless and
stateful schemes): if an invariant `Inv k cst sst` holds after `clientInit`/`serverPreprocess` and
is preserved by every supported query-answer step while reconstructing `D idx`, then every
supported `LoopState` at step `k` satisfies `Inv` and reconstructs `D (is j)` for every
`j : Fin k`. -/
theorem mem_support_runAdaptiveLoop_invariant {P : OfflineOnlineCPIR ι β} {κ Q : ℕ} {D : ι → β}
    {crs : P.CRS κ} {setupWire hintWire : List Bool}
    {cst0 : P.ClientState κ} {sst0 : P.ServerState κ}
    {strat : AdaptiveQueryStrategy P κ Q}
    (Inv : ℕ → P.ClientState κ → P.ServerState κ → Prop)
    (hinit : Inv 0 cst0 sst0)
    (hstep : ∀ k (hk : k < Q) cst sst (qs : Fin k → List Bool),
      Inv k cst sst →
      let idx := strat.choose ⟨k, hk⟩ crs setupWire hintWire qs
      ∀ cst' qst qW, (cst', qst, qW) ∈ (ProbComp.eval (P.query κ cst idx)).support →
        let (sst', aW) := P.answer κ D sst qW
        Inv (k + 1) cst' sst' ∧ P.reconstruct κ idx cst qst aW = D idx)
    (k : ℕ) (hk : k ≤ Q) (st : LoopState P κ k)
    (hst : st ∈
      (ProbComp.eval (P.runAdaptiveLoop κ D crs setupWire hintWire cst0 sst0 strat k hk)).support) :
    Inv k st.clientState st.serverState ∧
      ∀ j : Fin k, st.outputs j =
        D (strat.choose ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ crs setupWire hintWire
          (fun m : Fin j.val => st.queryWires ⟨m.val, lt_trans m.isLt j.isLt⟩)) := by
  induction k with
  | zero =>
    simp only [runAdaptiveLoop, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact ⟨hinit, fun j => j.elim0⟩
  | succ k ih =>
    simp only [runAdaptiveLoop] at hst
    supp_cases hst with ⟨stPrev, hPrev, qres, hq, rfl⟩
    rcases qres with ⟨cst', qst, qW⟩
    obtain ⟨hInvPrev, hOutPrev⟩ := ih (Nat.le_of_succ_le hk) stPrev hPrev
    obtain ⟨hInvNext, hOutCurr⟩ := hstep k hk stPrev.clientState stPrev.serverState
      stPrev.queryWires hInvPrev cst' qst qW hq
    refine ⟨hInvNext, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.snoc_last, Fin.val_last]
      convert hOutCurr using 3
      funext m
      exact Fin.snoc_castSucc (α := fun _ => List Bool) qW stPrev.queryWires m
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      convert hOutPrev j' using 3
      funext m
      exact Fin.snoc_castSucc (α := fun _ => List Bool) qW stPrev.queryWires
        ⟨m.val, lt_trans m.isLt j'.isLt⟩

/-- Good loop states after `k` of the static queries `is`: the invariant holds and every output so
far is the queried database entry. -/
private def staticLoopGood (P : OfflineOnlineCPIR ι β) {κ Q : ℕ} (D : ι → β) (is : Fin Q → ι)
    (Inv : ℕ → P.CRS κ → P.ClientState κ → P.ServerState κ → Prop) (crs : P.CRS κ)
    (k : ℕ) (hk : k ≤ Q) : Set (LoopState P κ k) :=
  {st | Inv k crs st.clientState st.serverState ∧
    ∀ j : Fin k, st.outputs j = D (is ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)}

/-- Union bound through the first `k` static online rounds: a loop state is bad with probability at
most `k * ε` when every round from a good state preserves the invariant on its support and
misreconstructs with probability at most `ε`. -/
private theorem toOuterMeasure_runAdaptiveLoop_compl_staticLoopGood_le {P : OfflineOnlineCPIR ι β}
    {κ Q : ℕ} {D : ι → β} {is : Fin Q → ι} {ε : ℝ≥0∞}
    {Inv : ℕ → P.CRS κ → P.ClientState κ → P.ServerState κ → Prop}
    {crs : P.CRS κ} {setupWire hintWire : List Bool}
    {cst0 : P.ClientState κ} {sst0 : P.ServerState κ} (hinit : Inv 0 crs cst0 sst0)
    (hpres : ∀ k (hk : k < Q) cst sst, Inv k crs cst sst →
      ∀ cst' qst qW, (cst', qst, qW) ∈ (ProbComp.eval (P.query κ cst (is ⟨k, hk⟩))).support →
        Inv (k + 1) crs cst' (P.answer κ D sst qW).1)
    (hfail : ∀ k (hk : k < Q) cst sst, Inv k crs cst sst →
      ((ProbComp.eval (P.query κ cst (is ⟨k, hk⟩))).map fun (_, qst, qW) =>
        P.reconstruct κ (is ⟨k, hk⟩) cst qst (P.answer κ D sst qW).2).toOuterMeasure
          {D (is ⟨k, hk⟩)}ᶜ ≤ ε)
    (k : ℕ) (hk : k ≤ Q) :
    (ProbComp.eval (P.runAdaptiveLoop κ D crs setupWire hintWire cst0 sst0
        (.ofStatic is) k hk)).toOuterMeasure (P.staticLoopGood D is Inv crs k hk)ᶜ ≤ k * ε := by
  induction k with
  | zero =>
    rw [runAdaptiveLoop, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
      ite_eq_right (show _ ∉ (P.staticLoopGood D is Inv crs 0 hk)ᶜ from
        not_not.mpr ⟨hinit, fun j => j.elim0⟩)]
    exact zero_le
  | succ k ih =>
    rw [runAdaptiveLoop, ProbComp.eval_bind]
    refine (PMF.toOuterMeasure_bind_failure_le _ _ (P.staticLoopGood D is Inv crs k
      (Nat.le_of_succ_le hk)) _ ε fun st _ hst => ?_).trans ?_
    · obtain ⟨hInv, hOut⟩ := hst
      rw [ProbComp.eval_bind]
      let out : P.ClientState κ × P.QueryState κ × List Bool → β := fun (_, qst, qW) =>
        P.reconstruct κ (is ⟨k, hk⟩) st.clientState qst (P.answer κ D st.serverState qW).2
      refine (PMF.toOuterMeasure_bind_failure_le _ _ (out ⁻¹' {D (is ⟨k, hk⟩)}) _ 0
        fun x hx hok => ?_).trans ?_
      · rcases x with ⟨cst', qst, qW⟩
        rw [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
          ite_eq_right (show _ ∉ (P.staticLoopGood D is Inv crs (k + 1) hk)ᶜ from not_not.mpr
            ⟨hpres k hk _ _ hInv cst' qst qW hx, fun j => Fin.lastCases ?_ (fun j' => ?_) j⟩)]
        · exact (Fin.snoc_last (α := fun _ => β) _ _).trans hok
        · exact (Fin.snoc_castSucc (α := fun _ => β) _ _ _).trans (hOut j')
      · rw [add_zero, ← Set.preimage_compl, ← PMF.toOuterMeasure_map_apply]
        exact hfail k hk _ _ hInv
    · rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih (Nat.le_of_succ_le hk)) le_rfl

/-- **Statistical `Q`-query correctness from a per-round failure bound**: the statistical analogue
of `mem_support_runAdaptiveLoop_invariant` for static query sequences. If an invariant
`Inv k crs cst sst` holds after offline setup on its support, every supported round preserves it,
and from every invariant state round `k` misreconstructs `D (is k)` with probability at most `ε`,
then `runQueries` is within statistical distance `Q * ε` of the correct answers (union bound over
the `Q` rounds). The invariant may depend on the round and on the CRS, so stateful protocols are
covered. -/
theorem closeTo_runQueries_of_stepFailure_le {P : OfflineOnlineCPIR ι β} {κ Q : ℕ} {D : ι → β}
    {is : Fin Q → ι} {ε : ℝ≥0∞}
    (Inv : ℕ → P.CRS κ → P.ClientState κ → P.ServerState κ → Prop)
    (hinit : ∀ crs ∈ (ProbComp.eval (P.sampleCRS κ)).support, ∀ cst0 setupWire,
      (cst0, setupWire) ∈ (ProbComp.eval (P.clientSetup κ crs)).support →
        Inv 0 crs (P.clientInit κ cst0 crs (P.serverPreprocess κ D crs setupWire).2)
          (P.serverPreprocess κ D crs setupWire).1)
    (hpres : ∀ crs k (hk : k < Q) cst sst, Inv k crs cst sst →
      ∀ cst' qst qW, (cst', qst, qW) ∈ (ProbComp.eval (P.query κ cst (is ⟨k, hk⟩))).support →
        Inv (k + 1) crs cst' (P.answer κ D sst qW).1)
    (hfail : ∀ crs k (hk : k < Q) cst sst, Inv k crs cst sst →
      ((ProbComp.eval (P.query κ cst (is ⟨k, hk⟩))).map fun (_, qst, qW) =>
        P.reconstruct κ (is ⟨k, hk⟩) cst qst (P.answer κ D sst qW).2).toOuterMeasure
          {D (is ⟨k, hk⟩)}ᶜ ≤ ε) :
    CloseTo (ProbComp.eval (P.runQueries κ D Q is)) (PMF.pure fun k => D (is k)) (Q * ε) := by
  have hsupp {α : Type} (p : PMF α) : p.toOuterMeasure p.supportᶜ = 0 :=
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr disjoint_compl_right
  rw [closeTo_pure_iff, runQueries, runTrace, runAdaptiveTrace, ProbComp.eval_map,
    PMF.toOuterMeasure_map_apply, ProbComp.eval_bind]
  refine (PMF.toOuterMeasure_bind_failure_le _ _ (ProbComp.eval (P.sampleCRS κ)).support _ (Q * ε)
    fun crs hcrs _ => ?_).trans_eq (by rw [hsupp, zero_add])
  rw [ProbComp.eval_bind]
  refine (PMF.toOuterMeasure_bind_failure_le _ _ (ProbComp.eval (P.clientSetup κ crs)).support _
    (Q * ε) fun ⟨cst0, setupWire⟩ hcs _ => ?_).trans_eq (by rw [hsupp, zero_add])
  rw [ProbComp.eval_bind]
  refine (PMF.toOuterMeasure_bind_failure_le _ _ (P.staticLoopGood D is Inv crs Q le_rfl) _ 0
    fun st _ hst => ?_).trans (by
      rw [add_zero]
      exact toOuterMeasure_runAdaptiveLoop_compl_staticLoopGood_le (hinit crs hcrs cst0 setupWire
        hcs) (hpres crs) (hfail crs) Q le_rfl)
  rw [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
    ite_eq_right fun hbad => hbad (funext fun k => hst.2 k)]

/-! ### 3. Uncheatable Concrete Wire Bounds & Anti-Smuggling -/

/-- Worst-case client-to-server offline setup upload bound `B : ℕ → ℕ`: every supported
`setupUploadWire` has bit length at most `B κ`. -/
@[expose] def HasSetupUploadBound (P : OfflineOnlineCPIR ι β) (B : ℕ → ℕ) : Prop :=
  ∀ κ crs cst0 setupWire,
    crs ∈ (ProbComp.eval (P.sampleCRS κ)).support →
    (cst0, setupWire) ∈ (ProbComp.eval (P.clientSetup κ crs)).support →
    setupWire.length ≤ B κ

/-- Worst-case server-to-client offline database hint bound `B : ℕ → ℕ`: `hintWire` returned by
`serverPreprocess` has bit length at most `B κ` on every supported `(crs, setupUploadWire)`. -/
@[expose] def HasHintBound (P : OfflineOnlineCPIR ι β) (B : ℕ → ℕ) : Prop :=
  ∀ κ D crs cst0 setupWire,
    crs ∈ (ProbComp.eval (P.sampleCRS κ)).support →
    (cst0, setupWire) ∈ (ProbComp.eval (P.clientSetup κ crs)).support →
    (P.serverPreprocess κ D crs setupWire).2.length ≤ B κ

/-- Worst-case per-query online upload bound `B : ℕ → ℕ` across `Q` static queries (`runTrace`):
every supported execution trace has `(tr.queryWires k).length ≤ B κ` for all `k : Fin Q`. -/
@[expose] def HasUploadBound (P : OfflineOnlineCPIR ι β) (Q : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ κ D (is : Fin Q → ι) tr, tr ∈ (ProbComp.eval (P.runTrace κ D Q is)).support →
    ∀ k : Fin Q, (tr.queryWires k).length ≤ B κ

/-- Worst-case per-query online download bound `B : ℕ → ℕ` across `Q` static queries (`runTrace`):
every supported execution trace has `(tr.answerWires k).length ≤ B κ` for all `k : Fin Q`. -/
@[expose] def HasDownloadBound (P : OfflineOnlineCPIR ι β) (Q : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ κ D (is : Fin Q → ι) tr, tr ∈ (ProbComp.eval (P.runTrace κ D Q is)).support →
    ∀ k : Fin Q, (tr.answerWires k).length ≤ B κ

/-- Loop-invariant wire-length helper for `runAdaptiveLoop`: if every supported query wire has
length `≤ B_up` and every corresponding answer wire has length `≤ B_down`, then every supported
`LoopState` satisfies both bounds coordinatewise. -/
theorem mem_support_runAdaptiveLoop_wireBounds {P : OfflineOnlineCPIR ι β} {κ Q B_up B_down : ℕ}
    {D : ι → β} {crs : P.CRS κ} {setupWire hintWire : List Bool} {cst0 : P.ClientState κ}
    {sst0 : P.ServerState κ} {strat : AdaptiveQueryStrategy P κ Q}
    (hstep : ∀ k (hk : k < Q) cst sst (qs : Fin k → List Bool),
      let idx := strat.choose ⟨k, hk⟩ crs setupWire hintWire qs
      ∀ cst' qst qW, (cst', qst, qW) ∈ (ProbComp.eval (P.query κ cst idx)).support →
        qW.length ≤ B_up ∧ (P.answer κ D sst qW).2.length ≤ B_down)
    (k : ℕ) (hk : k ≤ Q) (st : LoopState P κ k)
    (hst : st ∈
      (ProbComp.eval (P.runAdaptiveLoop κ D crs setupWire hintWire cst0 sst0 strat k hk)).support) :
    (∀ j : Fin k, (st.queryWires j).length ≤ B_up) ∧
      (∀ j : Fin k, (st.answerWires j).length ≤ B_down) := by
  induction k with
  | zero =>
    simp only [runAdaptiveLoop, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact ⟨fun j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    simp only [runAdaptiveLoop] at hst
    supp_cases hst with ⟨stPrev, hPrev, qres, hq, rfl⟩
    rcases qres with ⟨cst', qst, qW⟩
    obtain ⟨hUpPrev, hDownPrev⟩ := ih (Nat.le_of_succ_le hk) stPrev hPrev
    obtain ⟨hUpCurr, hDownCurr⟩ := hstep k hk stPrev.clientState stPrev.serverState
      stPrev.queryWires cst' qst qW hq
    refine ⟨fun j => Fin.lastCases ?_ (fun j' => ?_) j,
      fun j => Fin.lastCases ?_ (fun j' => ?_) j⟩
    · simpa only [Fin.snoc_last] using hUpCurr
    · simpa only [Fin.snoc_castSucc] using hUpPrev j'
    · simpa only [Fin.snoc_last] using hDownCurr
    · simpa only [Fin.snoc_castSucc] using hDownPrev j'

/-- Exact amortized total communication bound over `Q` queries: setup upload + DB hint +
`Q * (online upload + online download)`. -/
theorem totalComm_le_of_bounds {P : OfflineOnlineCPIR ι β} {Q : ℕ}
    {B_setup B_hint B_up B_down : ℕ → ℕ}
    (hSetup : P.HasSetupUploadBound B_setup) (hHint : P.HasHintBound B_hint)
    (hUp : P.HasUploadBound Q B_up) (hDown : P.HasDownloadBound Q B_down)
    (κ : ℕ) (D : ι → β) (is : Fin Q → ι) (tr : ExecutionTrace P κ Q)
    (htr : tr ∈ (ProbComp.eval (P.runTrace κ D Q is)).support) :
    tr.totalComm ≤ B_setup κ + B_hint κ + Q * (B_up κ + B_down κ) := by
  have htr' := htr
  simp only [runTrace, runAdaptiveTrace] at htr'
  supp_cases htr' with ⟨crs, hcrs, cs, hcs, st, _, rfl⟩
  rcases cs with ⟨cst0, setupWire⟩
  have h1 : setupWire.length ≤ B_setup κ := hSetup κ crs cst0 setupWire hcrs hcs
  have h2 : (P.serverPreprocess κ D crs setupWire).2.length ≤ B_hint κ :=
    hHint κ D crs cst0 setupWire hcrs hcs
  have h3 : ∑ k : Fin Q, ((st.queryWires k).length + (st.answerWires k).length) ≤
      Q * (B_up κ + B_down κ) := by
    calc ∑ k : Fin Q, ((st.queryWires k).length + (st.answerWires k).length)
        ≤ ∑ _k : Fin Q, (B_up κ + B_down κ) :=
          Finset.sum_le_sum fun k _ =>
            Nat.add_le_add (hUp κ D is _ htr k) (hDown κ D is _ htr k)
      _ = Q * (B_up κ + B_down κ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold ExecutionTrace.totalComm
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

/-- **Anti-smuggling theorem**: if `P.HasHintBound 0`, `hintWire` is `[]`, so
`P.clientInit κ cst0 crs hintWire` equals `P.clientInit κ cst0 crs []` and is provably independent
of the database `D`. -/
theorem clientInit_db_indep_of_hintBound_zero {P : OfflineOnlineCPIR ι β}
    (hHint : P.HasHintBound 0) {κ : ℕ} {D : ι → β} {crs : P.CRS κ}
    {cst0 : P.ClientSetupState κ} {setupWire : List Bool}
    (hcrs : crs ∈ (ProbComp.eval (P.sampleCRS κ)).support)
    (hsetup : (cst0, setupWire) ∈ (ProbComp.eval (P.clientSetup κ crs)).support) :
    P.clientInit κ cst0 crs (P.serverPreprocess κ D crs setupWire).2 =
      P.clientInit κ cst0 crs [] := by
  have hlen : (P.serverPreprocess κ D crs setupWire).2.length ≤ 0 :=
    hHint κ D crs cst0 setupWire hcrs hsetup
  rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)]

/-! ### 4. Multi-Query Adaptive Privacy (Concrete and Asymptotic) -/

/-- Concrete multi-query adaptive distinguishing advantage between two `Q`-query strategies
`strat₀` and `strat₁` for distinguisher `Adv` observing
`ServerView P κ Q = ⟨crs, setupUploadWire, hintWire, queryWires⟩`. -/
@[expose] noncomputable def multiQueryAdvantage (P : OfflineOnlineCPIR ι β)
    (κ : ℕ) (D : ι → β) (Q : ℕ)
    (strat₀ strat₁ : AdaptiveQueryStrategy P κ Q)
    (Adv : ServerView P κ Q → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    ((ProbComp.eval (P.multiQueryServerView κ D Q strat₀)).bind fun v => ProbComp.eval (Adv v))
    ((ProbComp.eval (P.multiQueryServerView κ D Q strat₁)).bind fun v => ProbComp.eval (Adv v))

/-- Encodes a serialized offline-online server view
`(crsWord, setupUploadWire, hintWire, queryWires)`: framed `crsWord`, framed `setupUploadWire`,
framed `hintWire`, followed by the length-framed list of query wires. -/
abbrev encServerViewWords : List Bool × List Bool × List Bool × List (List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits (encProd encBits (encList encBits)))

/-- Encodes the input `(κ, crsWord, setupUploadWire, hintWire, priorQueryWires)` to an adaptive
strategy: framed unary `κ`, framed `crsWord`, framed `setupUploadWire`, framed `hintWire`, followed
by the list of prior query wires. -/
abbrev encAdaptiveInput : ℕ × List Bool × List Bool × List Bool × List (List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits (encProd encBits (encList encBits))))

/-- Canonical word encoding of a `Q`-query `ServerView P κ Q`. -/
@[expose] def encodeMultiQueryServerView {P : OfflineOnlineCPIR ι β}
    (encCRS : ∀ κ, P.CRS κ ↪ List Bool) {κ Q : ℕ}
    (view : ServerView P κ Q) : List Bool :=
  encServerViewWords (encCRS κ view.crs, view.setupUploadWire, view.hintWire,
    List.ofFn view.queryWires)

/-- Uniform polynomial-time realizability of a `Q`-query adaptive strategy family under
`(encCRS, encIdx)`: for each slot `k : Fin Q`, a uniform polynomial-time function on
`encAdaptiveInput` outputs the chosen index `ι` (encoded under `encIdx`) on all canonical inputs. -/
@[expose] def AdaptiveQueryStrategy.IsPolyTime {P : OfflineOnlineCPIR ι β} {Q : ℕ}
    (encCRS : ∀ κ, P.CRS κ ↪ List Bool) (encIdx : ι ↪ List Bool)
    (strat : ∀ κ, AdaptiveQueryStrategy P κ Q) : Prop :=
  ∀ k : Fin Q, ∃ f : ℕ × List Bool × List Bool × List Bool × List (List Bool) → ι,
    ComputableInPolyTime f encAdaptiveInput encIdx ∧
    ∀ κ (crs : P.CRS κ) (setupWire hintWire : List Bool) (hist : Fin k.val → List Bool),
      f (κ, encCRS κ crs, setupWire, hintWire, List.ofFn hist) =
        (strat κ).choose k crs setupWire hintWire hist

/-- Every static query sequence `is : Fin Q → ι` induces a polynomial-time adaptive strategy. -/
theorem AdaptiveQueryStrategy.isPolyTime_ofStatic {P : OfflineOnlineCPIR ι β} {Q : ℕ}
    (encCRS : ∀ κ, P.CRS κ ↪ List Bool) (encIdx : ι ↪ List Bool) (is : Fin Q → ι) :
    AdaptiveQueryStrategy.IsPolyTime encCRS encIdx (fun _ => AdaptiveQueryStrategy.ofStatic is) :=
  fun k => ⟨fun _ => is k, ComputableInPolyTime.const (is k), fun _ _ _ _ _ => rfl⟩

/-- Asymptotic uniform strict-PPT multi-query adaptive computational privacy, novel to this
library (registered in `assumptions.md`): for fixed `(ι, β)`, fixed database `D`, and constant
query count `Q` (outside `κ`), any two polynomial-time deterministic adaptive strategy families
`strat₀, strat₁` (observing `(crs, setupUploadWire, hintWire, priorQueryWires)` without shared
coins/state with the distinguisher) induce `ComputationallyIndistinguishable` encoded server-view
ensembles `ServerView P κ Q` against uniform strict-PPT distinguishers.

*Relation to standard assumptions.* Unlike `Q`-query static cPIR security for growing databases,
this definition fixes `(ι, β)`, database `D`, and query count `Q` outside `κ` while letting
queries be chosen adaptively via deterministic uniform PPT maps `(crs, setupUploadWire, hintWire,
priorQueryWires) → ι`. For `Q = 1` on stateless protocols (`P.toOfflineOnline`), it implies
`SingleServerCPIR.IsCompPrivate` (`isCompPrivate_of_toOfflineOnline_isMultiQueryCompPrivate_one`),
and conversely `SingleServerCPIR.IsCompPrivate` implies it for every constant `Q` when
`P.serverQuery` is uniform PPT (`toOfflineOnline_isMultiQueryCompPrivate_of_isCompPrivate`).
*Plausibility.* Unconditionally satisfied by downloading all `|ι|` entries, implied by
`SingleServerCPIR.IsChosenIndexPrivate`/`IsCompPrivate` via `toOfflineOnline`, satisfied by
`simplePIROfflineOnline` under `DecisionLWE` and by `hintlessPIROfflineOnline` under
`DecisionLWE` and rank-1 `DecisionModuleLWE`, and refuted by schemes whose queries or hint pads
leak the queried index (`not_isMultiQueryCompPrivate_*`). -/
@[expose] def IsMultiQueryCompPrivate (P : OfflineOnlineCPIR ι β)
    (encCRS : ∀ κ, P.CRS κ ↪ List Bool) (encIdx : ι ↪ List Bool)
    (D : ι → β) (Q : ℕ) : Prop :=
  ∀ strat₀ strat₁ : ∀ κ, AdaptiveQueryStrategy P κ Q,
    AdaptiveQueryStrategy.IsPolyTime encCRS encIdx strat₀ →
    AdaptiveQueryStrategy.IsPolyTime encCRS encIdx strat₁ →
    ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (P.multiQueryServerView κ D Q (strat₀ κ))).map
        (encodeMultiQueryServerView encCRS))
      (fun κ => (ProbComp.eval (P.multiQueryServerView κ D Q (strat₁ κ))).map
        (encodeMultiQueryServerView encCRS))

/-! ### 5. Generic Stateless `Q`-Query Adaptive Hybrid Lifting -/

/-- Stateless adaptive query loop driven by a per-query wire distribution `qLaw : ι → ProbComp
(List Bool)` depending only on the chosen index (with CRS fixed in the environment). -/
@[expose] def runStatelessLoop {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (crs : P.CRS κ) (setupWire hintWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (qLaw : ι → ProbComp (List Bool)) :
    (k : ℕ) → k ≤ Q → ProbComp (Fin k → List Bool)
  | 0, _ => pure Fin.elim0
  | k + 1, hk => do
      let qs ← runStatelessLoop crs setupWire hintWire strat qLaw k (Nat.le_of_succ_le hk)
      let qW ← qLaw (strat.choose ⟨k, hk⟩ crs setupWire hintWire qs)
      return Fin.snoc qs qW

/-- Ideal `k`-query loop drawing `k` independent query wires from an index-independent simulator
`sim`. -/
@[expose] def runIdealLoop (sim : ProbComp (List Bool)) : (k : ℕ) → ProbComp (Fin k → List Bool)
  | 0 => pure Fin.elim0
  | k + 1 => do
      let qs ← runIdealLoop sim k
      let qW ← sim
      return Fin.snoc qs qW

private def runHybridLoop {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (crs : P.CRS κ) (setupWire hintWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (qLaw : ι → ProbComp (List Bool)) (sim : ProbComp (List Bool)) (t : ℕ) :
    (k : ℕ) → k ≤ Q → ProbComp (Fin k → List Bool)
  | 0, _ => pure Fin.elim0
  | k + 1, hk => do
      let qs ← runHybridLoop crs setupWire hintWire strat qLaw sim t k (Nat.le_of_succ_le hk)
      let qW ← if k < t then sim else qLaw (strat.choose ⟨k, hk⟩ crs setupWire hintWire qs)
      return Fin.snoc qs qW

/-- Stateless adaptive suffix loop starting from an `m`-query history `hist` and executing `rem`
additional queries (`m + rem ≤ Q`) under `strat` and `qLaw`. -/
@[expose] def runStatelessSuffix {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (crs : P.CRS κ) (setupWire hintWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (qLaw : ι → ProbComp (List Bool)) :
    (m rem : ℕ) → m + rem ≤ Q → (Fin m → List Bool) → ProbComp (Fin (m + rem) → List Bool)
  | _, 0, _, hist => pure hist
  | m, rem + 1, hle, hist => do
      let qs ← runStatelessSuffix crs setupWire hintWire strat qLaw m rem (by omega) hist
      let qW ← qLaw (strat.choose ⟨m + rem, hle⟩ crs setupWire hintWire qs)
      return Fin.snoc qs qW

/-- Ideal multi-query server view keeping honest `(crs, setupUploadWire, hintWire)` and replacing
all `Q` online queries by i.i.d. draws from `sim crs`. -/
@[expose] def idealMultiQueryView (P : OfflineOnlineCPIR ι β) (κ : ℕ) (D : ι → β) (Q : ℕ)
    (sim : P.CRS κ → ProbComp (List Bool)) : ProbComp (ServerView P κ Q) := do
  let crs ← P.sampleCRS κ
  let (_, setupWire) ← P.clientSetup κ crs
  let (_, hintWire) := P.serverPreprocess κ D crs setupWire
  let qs ← runIdealLoop (sim crs) Q
  return ⟨crs, setupWire, hintWire, qs⟩

/-- Single-slot hybrid game at index `t : Fin Q`: slots `< t` use `sim`, slot `t` uses `sim` when
`useSim = true` and real `qLaw` when `useSim = false`, and slots `> t` use real `qLaw`. -/
@[expose] noncomputable def hybridStepGame (P : OfflineOnlineCPIR ι β)
    (κ : ℕ) (D : ι → β) (Q : ℕ)
    (strat : AdaptiveQueryStrategy P κ Q)
    (qLaw : P.CRS κ → ι → ProbComp (List Bool))
    (sim : P.CRS κ → ProbComp (List Bool))
    (Adv : ServerView P κ Q → ProbComp Bool)
    (t : Fin Q) (useSim : Bool) : Game :=
  ProbComp.eval do
    let crs ← P.sampleCRS κ
    let (_, setupWire) ← P.clientSetup κ crs
    let (_, hintWire) := P.serverPreprocess κ D crs setupWire
    let hist ← runIdealLoop (sim crs) t.val
    let q_t ← if useSim then sim crs else qLaw crs (strat.choose t crs setupWire hintWire hist)
    let qs ← runStatelessSuffix crs setupWire hintWire strat (qLaw crs)
      (t.val + 1) (Q - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
    Adv ⟨crs, setupWire, hintWire, fun k => qs (Fin.cast (by omega) k)⟩

/-- If `P.query κ cst i` leaves `cst` unchanged and has query-wire marginal `qLaw i`, then
`runQueryLoop` factors as `(cst, runStatelessLoop)`. -/
private theorem eval_runQueryLoop_eq_runStatelessLoop {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    {crs : P.CRS κ} {setupWire hintWire : List Bool} {cst : P.ClientState κ}
    {strat : AdaptiveQueryStrategy P κ Q} {qLaw : ι → ProbComp (List Bool)}
    (hq : ∀ i, (ProbComp.eval (P.query κ cst i)).map (fun (cst', _, qW) => (cst', qW)) =
      (ProbComp.eval (qLaw i)).map (fun qW => (cst, qW)))
    (k : ℕ) (hk : k ≤ Q) :
    ProbComp.eval (P.runQueryLoop κ crs setupWire hintWire cst strat k hk) =
      (ProbComp.eval (runStatelessLoop crs setupWire hintWire strat qLaw k hk)).map
        (fun qs => (cst, qs)) := by
  induction k with
  | zero => simp [runQueryLoop, runStatelessLoop, pmf_norm]
  | succ k ih =>
    simp only [runQueryLoop, runStatelessLoop, pmf_norm]
    rw [ih (Nat.le_of_succ_le hk), PMF.bind_map]
    refine congrArg (ProbComp.eval _).bind (funext fun qs => ?_)
    have hq' := congrArg
      (PMF.map fun p : P.ClientState κ × List Bool =>
        (p.1, Fin.snoc (α := fun _ => List Bool) qs p.2))
      (hq (strat.choose ⟨k, hk⟩ crs setupWire hintWire qs))
    simpa only [pmf_norm, PMF.map, Function.comp_def] using hq'

/-- For a query-stateless `OfflineOnlineCPIR` protocol whose `query` at `clientInit κ cst0 crs
hintWire` depends only on `(crs, i)`, `multiQueryServerView` simplifies to `sampleCRS → clientSetup
→ serverPreprocess → runStatelessLoop` (retaining `hintWire` while dropping `cst0`). -/
theorem eval_multiQueryServerView_of_stateless {P : OfflineOnlineCPIR ι β} {κ Q : ℕ} {D : ι → β}
    {strat : AdaptiveQueryStrategy P κ Q} {qLaw : P.CRS κ → ι → ProbComp (List Bool)}
    (hstateless : ∀ crs cst0 (_setupWire hintWire : List Bool) i,
      let cst := P.clientInit κ cst0 crs hintWire
      (ProbComp.eval (P.query κ cst i)).map (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (qLaw crs i)).map (fun qW => (cst, qW))) :
    ProbComp.eval (P.multiQueryServerView κ D Q strat) =
      ProbComp.eval (do
        let crs ← P.sampleCRS κ
        let (_, setupWire) ← P.clientSetup κ crs
        let (_, hintWire) := P.serverPreprocess κ D crs setupWire
        let qs ← runStatelessLoop crs setupWire hintWire strat (qLaw crs) Q le_rfl
        return ⟨crs, setupWire, hintWire, qs⟩) := by
  rw [eval_multiQueryServerView]
  simp only [pmf_norm]
  refine congrArg (ProbComp.eval (P.sampleCRS κ)).bind (funext fun crs => ?_)
  refine congrArg (ProbComp.eval (P.clientSetup κ crs)).bind (funext fun ⟨cst0, setupWire⟩ => ?_)
  rw [eval_runQueryLoop_eq_runStatelessLoop
      (hstateless crs cst0 setupWire (P.serverPreprocess κ D crs setupWire).2), PMF.bind_map]
  rfl

private theorem runHybridLoop_zero {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (crs : P.CRS κ) (setupWire hintWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (qLaw : ι → ProbComp (List Bool)) (sim : ProbComp (List Bool)) (k : ℕ) (hk : k ≤ Q) :
    runHybridLoop crs setupWire hintWire strat qLaw sim 0 k hk =
      runStatelessLoop crs setupWire hintWire strat qLaw k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runHybridLoop, runStatelessLoop, Nat.not_lt_zero, ↓reduceIte,
      ih (Nat.le_of_succ_le hk)]

private theorem runHybridLoop_of_le {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (crs : P.CRS κ) (setupWire hintWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (qLaw : ι → ProbComp (List Bool)) (sim : ProbComp (List Bool))
    (t k : ℕ) (hkt : k ≤ t) (hk : k ≤ Q) :
    runHybridLoop crs setupWire hintWire strat qLaw sim t k hk = runIdealLoop sim k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < t := hkt
    simp only [runHybridLoop, runIdealLoop, hlt, ↓reduceIte,
      ih (Nat.le_of_succ_le hkt) (Nat.le_of_succ_le hk)]

private theorem eval_runHybridLoop_split {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (crs : P.CRS κ) (setupWire hintWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (qLaw : ι → ProbComp (List Bool)) (sim : ProbComp (List Bool))
    (t : Fin Q) (useSim : Bool) (rem : ℕ) (hle : t.val + 1 + rem ≤ Q) :
    ProbComp.eval (runHybridLoop crs setupWire hintWire strat qLaw sim
        (if useSim then t.val + 1 else t.val) (t.val + 1 + rem) hle) =
      ProbComp.eval (do
        let hist ← runIdealLoop sim t.val
        let q_t ← if useSim then sim else qLaw (strat.choose t crs setupWire hintWire hist)
        runStatelessSuffix crs setupWire hintWire strat qLaw (t.val + 1) rem hle
          (Fin.snoc hist q_t)) := by
  have ht : t.val < Q := t.isLt
  induction rem with
  | zero =>
    have hlt : t.val < t.val + 1 := Nat.lt_succ_self t.val
    have hnlt : ¬ (t.val < t.val) := lt_irrefl t.val
    cases useSim <;>
      simp only [Nat.add_zero, Bool.false_eq_true, ↓reduceIte, runHybridLoop, runStatelessSuffix,
        hlt, hnlt, Fin.eta, pmf_norm]
    · rw [runHybridLoop_of_le _ _ _ _ _ _ _ _ le_rfl (Nat.le_of_lt ht)]
    · rw [runHybridLoop_of_le _ _ _ _ _ _ _ _ (Nat.le_succ _) (Nat.le_of_lt ht)]
  | succ rem ih =>
    have hnot : ¬ (t.val + 1 + rem < if useSim then t.val + 1 else t.val) := by
      cases useSim <;> dsimp <;> omega
    have ih' := ih (by omega)
    change ProbComp.eval (runHybridLoop crs setupWire hintWire strat qLaw sim
      (if useSim then t.val + 1 else t.val) ((t.val + 1 + rem) + 1) hle) = _
    simp only [runHybridLoop, hnot, ↓reduceIte, runStatelessSuffix, pmf_norm]
    rw [ih']
    cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]

/-- **Generic stateless adaptive hybrid telescope (`multiQueryAdvantage_ideal_le_sum`)**: for any
query-stateless `OfflineOnlineCPIR` protocol and index-independent query simulator `sim`, the
advantage of distinguishing `multiQueryServerView strat` from `idealMultiQueryView sim` is at most
the sum of the `Q` single-slot hybrid advantages `hybridStepGame ... t false` vs `... t true`. -/
theorem multiQueryAdvantage_ideal_le_sum {P : OfflineOnlineCPIR ι β} {κ Q : ℕ} {D : ι → β}
    {strat : AdaptiveQueryStrategy P κ Q}
    {qLaw : P.CRS κ → ι → ProbComp (List Bool)}
    {sim : P.CRS κ → ProbComp (List Bool)}
    {Adv : ServerView P κ Q → ProbComp Bool}
    (hstateless : ∀ crs cst0 (_setupWire hintWire : List Bool) i,
      let cst := P.clientInit κ cst0 crs hintWire
      (ProbComp.eval (P.query κ cst i)).map (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (qLaw crs i)).map (fun qW => (cst, qW))) :
    Game.advantage
        ((ProbComp.eval (P.multiQueryServerView κ D Q strat)).bind fun v => ProbComp.eval (Adv v))
        ((ProbComp.eval (P.idealMultiQueryView κ D Q sim)).bind fun v => ProbComp.eval (Adv v)) ≤
      ∑ t : Fin Q,
        Game.advantage
          (P.hybridStepGame κ D Q strat qLaw sim Adv t false)
          (P.hybridStepGame κ D Q strat qLaw sim Adv t true) := by
  let hyb (t : ℕ) : Game := ProbComp.eval do
    let crs ← P.sampleCRS κ
    let (_, setupWire) ← P.clientSetup κ crs
    let (_, hintWire) := P.serverPreprocess κ D crs setupWire
    let qs ← runHybridLoop crs setupWire hintWire strat (qLaw crs) (sim crs) t Q le_rfl
    Adv ⟨crs, setupWire, hintWire, qs⟩
  have h0 : hyb 0 = (ProbComp.eval (P.multiQueryServerView κ D Q strat)).bind
      (fun v => ProbComp.eval (Adv v)) := by
    rw [eval_multiQueryServerView_of_stateless hstateless]
    simp only [hyb, runHybridLoop_zero, pmf_norm]
  have hQ : hyb Q = (ProbComp.eval (P.idealMultiQueryView κ D Q sim)).bind
      (fun v => ProbComp.eval (Adv v)) := by
    simp only [hyb, idealMultiQueryView, runHybridLoop_of_le _ _ _ _ _ _ Q Q le_rfl le_rfl,
      pmf_norm]
  have hstep (t : Fin Q) (b : Bool) :
      hyb (if b then t.val + 1 else t.val) = P.hybridStepGame κ D Q strat qLaw sim Adv t b := by
    have hEq : t.val + 1 + (Q - (t.val + 1)) = Q := by omega
    simp only [hyb, hybridStepGame, pmf_norm]
    refine congrArg (ProbComp.eval (P.sampleCRS κ)).bind (funext fun crs => ?_)
    refine congrArg (ProbComp.eval (P.clientSetup κ crs)).bind (funext fun ⟨_, setupWire⟩ => ?_)
    let hintWire := (P.serverPreprocess κ D crs setupWire).2
    have hsp := eval_runHybridLoop_split crs setupWire hintWire strat (qLaw crs) (sim crs) t b
      (Q - (t.val + 1)) hEq.le
    have hcast : ∀ (n : ℕ) (hn : n = Q) (hle : n ≤ Q) (m : ℕ),
        (ProbComp.eval
            (runHybridLoop crs setupWire hintWire strat (qLaw crs) (sim crs) m n hle)).bind
          (fun qs => ProbComp.eval (Adv ⟨crs, setupWire, hintWire,
            fun k => qs (Fin.cast hn.symm k)⟩)) =
        (ProbComp.eval
            (runHybridLoop crs setupWire hintWire strat (qLaw crs) (sim crs) m Q le_rfl)).bind
          (fun qs => ProbComp.eval (Adv ⟨crs, setupWire, hintWire, qs⟩)) := by
      intro n hn _ m
      subst hn
      rfl
    rw [← hcast _ hEq hEq.le _, hsp]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, hintWire]
  rw [← h0, ← hQ]
  hybrid_step
  intro t
  rw [← hstep t false, ← hstep t true]
  exact le_rfl

/-- **Generic stateless `Q`-query adaptive privacy lifting (`stateless_multiQueryAdvantage_le`)**:
triangle inequality through `idealMultiQueryView sim` bounds `multiQueryAdvantage` by the sum of
the `Q` single-slot advantages for `strat₀` plus the `Q` single-slot advantages for `strat₁`. -/
theorem stateless_multiQueryAdvantage_le {P : OfflineOnlineCPIR ι β} {κ Q : ℕ} {D : ι → β}
    {strat₀ strat₁ : AdaptiveQueryStrategy P κ Q}
    {qLaw : P.CRS κ → ι → ProbComp (List Bool)}
    {sim : P.CRS κ → ProbComp (List Bool)}
    {Adv : ServerView P κ Q → ProbComp Bool}
    (hstateless : ∀ crs cst0 (_setupWire hintWire : List Bool) i,
      let cst := P.clientInit κ cst0 crs hintWire
      (ProbComp.eval (P.query κ cst i)).map (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (qLaw crs i)).map (fun qW => (cst, qW))) :
    P.multiQueryAdvantage κ D Q strat₀ strat₁ Adv ≤
      (∑ t : Fin Q,
        Game.advantage
          (P.hybridStepGame κ D Q strat₀ qLaw sim Adv t false)
          (P.hybridStepGame κ D Q strat₀ qLaw sim Adv t true)) +
      (∑ t : Fin Q,
        Game.advantage
          (P.hybridStepGame κ D Q strat₁ qLaw sim Adv t false)
          (P.hybridStepGame κ D Q strat₁ qLaw sim Adv t true)) := by
  unfold multiQueryAdvantage
  refine (Game.advantage_triangle _
    ((ProbComp.eval (P.idealMultiQueryView κ D Q sim)).bind fun v => ProbComp.eval (Adv v)) _).trans
    (add_le_add (multiQueryAdvantage_ideal_le_sum hstateless) ?_)
  rw [Game.advantage_comm]
  exact multiQueryAdvantage_ideal_le_sum hstateless

/-- Adaptive stateless-suffix statistical closeness bound under per-query `CloseTo` distance `δ`. -/
theorem closeTo_runStatelessSuffix_approx {P : OfflineOnlineCPIR ι β}
    {κ numQueries : ℕ} (crs : P.CRS κ) (setupWire hintWire : List Bool)
    (strat : AdaptiveQueryStrategy P κ numQueries)
    (qLaw₁ qLaw₂ : ι → ProbComp (List Bool)) {δ : ℝ≥0}
    (hq : ∀ i, CloseTo (ProbComp.eval (qLaw₁ i)) (ProbComp.eval (qLaw₂ i)) δ)
    (m rem : ℕ) (hle : m + rem ≤ numQueries) (hist : Fin m → List Bool) :
    CloseTo
      (ProbComp.eval (runStatelessSuffix crs setupWire hintWire strat qLaw₁ m rem hle hist))
      (ProbComp.eval (runStatelessSuffix crs setupWire hintWire strat qLaw₂ m rem hle hist))
      (((rem : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by
  induction rem with
  | zero => simp [runStatelessSuffix, CloseTo.refl]
  | succ rem ih =>
    simp only [runStatelessSuffix, pmf_norm]
    refine ((ih (by omega)).bind fun qs _ =>
      (hq (strat.choose ⟨m + rem, hle⟩ crs setupWire hintWire qs)).map _).mono ?_
    push_cast [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact le_rfl

end OfflineOnlineCPIR

end Cslib.Crypto.Protocols.PIR.Computational
