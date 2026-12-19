/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Notation

import CslibFrontier.Probability.PMF.Support

/-!
# Dynamic Searchable Symmetric Encryption: Model, Forward Privacy, and Backward Privacy

This module defines dynamic Searchable Symmetric Encryption (`DynamicSSEScheme`) over exact
inverted-index semantics (`Database`), adaptive simulation-based `L`-security (`sseRealGame`,
`sseIdealGame`, `LAdaptiveSecureWithError`, `LAdaptiveSecure`), forward privacy
(`IsForwardPrivateLeakage`, `ForwardPrivate`), deterministic leakage refinement (`LeakageRefines`),
and the Type I, Type II, and Type III backward-privacy leakage profiles (`bpILeakage`,
`bpIILeakage`, `bpIIILeakage`) together with their strict hierarchy and well-formed deletion
timestamp recovery.

## Main definitions

* `Cslib.Crypto.Protocols.SSE.UpdateKind`, `SSEOp`, `Database`, `Database.evalDatabase`,
  `Database.evalResults`, `numUpdates`: dynamic inverted-index operations and plaintext semantics.
* `Cslib.Crypto.Protocols.SSE.DynamicSSEScheme`, `SetupOut`, `UpdateOut`, `SearchOut`,
  `DynamicSSEScheme.IsCorrectOn`, `DynamicSSEScheme.correctnessGame`: stateful dynamic SSE schemes
  and functional correctness.
* `Cslib.Crypto.Protocols.SSE.StepView`, `SSETranscript`, `SSEAdversary`, `LeakageProfile`,
  `SSESimulator`, `sseRealGame`, `sseIdealGame`, `LAdaptiveSecureWithError`, `LAdaptiveSecure`:
  adaptive simulation-based `L`-security ([CurtmolaGarayKamaraOstrovsky2006], [Bost2016]).
* `Cslib.Crypto.Protocols.SSE.IsForwardPrivateLeakage`, `ForwardPrivate`, `LeakageRefines`:
  forward-private update leakage and deterministic leakage refinement.
* `Cslib.Crypto.Protocols.SSE.UpdateRecord`, `histUpdateRecords`, `TimeDBEntry`, `DelPair`,
  `timeDB`, `updatesOn`, `updateCountOn`, `delHist`, `BPLeakageI`, `BPLeakageII`, `BPLeakageIII`,
  `StepLeakage`, `LeakageProfile.evalStream`, `bpILeakage`, `bpIILeakage`, `bpIIILeakage`: Type I,
  Type II, and Type III backward-privacy leakage profiles ([BostMinaudOhrimenko2017]).

## Main results

* `Cslib.Crypto.Protocols.SSE.isForwardPrivateLeakage_iff_exists_factor`: forward-private update
  leakage is equivalent to factoring solely through `(kind, ind)`.
* `Cslib.Crypto.Protocols.SSE.LAdaptiveSecure.of_refines`,
  `Cslib.Crypto.Protocols.SSE.LAdaptiveSecureWithError.of_refines`: deterministic leakage
  refinement preserves `L`-adaptive security via simulator pushforward.
* `Cslib.Crypto.Protocols.SSE.toFinset_timeDB_eq_docs_evalDatabase`: document identifiers in
  `timeDB hist w` coincide with the plaintext inverted-index lookup `(empty.evalDatabase hist).docs
  w`.
* `Cslib.Crypto.Protocols.SSE.bpI_refines_bpII`, `Cslib.Crypto.Protocols.SSE.bpII_refines_bpIII`,
  `Cslib.Crypto.Protocols.SSE.bpI_refines_bpIII`, `bpI_stream_eq_bpII_ne`, `not_bpII_refines_bpI`,
  `bpII_stream_eq_bpIII_ne`, `not_bpIII_refines_bpII`: exact strict backward-privacy hierarchy
  `Type I < Type II < Type III`, including full stateful leakage-stream separation.
* `Cslib.Crypto.Protocols.SSE.updatesOn_mem_iff_of_wellFormedDeletions`: on histories with
  well-formed deletions, `updatesOn hist w` is recovered from `timeDB hist w` and `delHist hist w`.

## Scope

* `SSEAdversary` models single-entry inverted-index updates (`add` / `del`) and keyword searches
  with deterministic adaptive query selection (`nextOp`) and `ProbComp Bool` distinguishers.
* `bpILeakage`, `bpIILeakage`, and `bpIIILeakage` follow [BostMinaudOhrimenko2017]'s empty-setup
  dynamic SSE convention (`db₀ = Database.empty`; `lSearch` depends on the update history `hist`
  only, ignoring `db₀`), emit only the update kind `UpdateKind` on updates (`lUpdate _ _ kind _ _ :=
  kind`, hiding both `w` and `ind`), and omit search-pattern leakage `sp(w)` (the list of prior
  search timestamps on `w`) so the hierarchy isolates update-history backward-privacy leakage.

## References

* [CurtmolaGarayKamaraOstrovsky2006] Reza Curtmola, Juan Garay, Seny Kamara, and Rafail Ostrovsky,
  *Searchable Symmetric Encryption: Improved Definitions and Efficient Constructions*, ACM CCS 2006.
* [Bost2016] Raphaël Bost, *Σoφoς: Forward Secure Searchable Encryption*, ACM CCS 2016.
* [BostMinaudOhrimenko2017] Raphaël Bost, Brice Minaud, and Olga Ohrimenko, *Forward and Backward
  Private Searchable Encryption from Constrained Cryptographic Primitives*, ACM CCS 2017.
-/

public section

namespace Cslib.Crypto.Protocols.SSE

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Dynamic SSE Operations and Plaintext Inverted-Index Semantics -/

/-- Kind of dynamic SSE update: insertion (`add`) or deletion (`del`). -/
inductive UpdateKind where
  /-- Insert a `(keyword, docId)` association into the inverted index. -/
  | add
  /-- Remove a `(keyword, docId)` association from the inverted index. -/
  | del
  deriving DecidableEq, Repr, Inhabited

/-- A single dynamic SSE operation: an update (`add`/`del`) or a keyword search. -/
inductive SSEOp (W Id : Type) where
  /-- Update operation modifying the `(kw, ind)` entry according to `kind`. -/
  | update (kind : UpdateKind) (kw : W) (ind : Id)
  /-- Search query requesting all document identifiers currently matching `kw`. -/
  | search (kw : W)
  deriving DecidableEq, Repr

/-- Convenience constructor for an insertion operation `SSEOp.update .add kw ind`. -/
abbrev SSEOp.add {W Id : Type} (kw : W) (ind : Id) : SSEOp W Id :=
  SSEOp.update .add kw ind

/-- Convenience constructor for a deletion operation `SSEOp.update .del kw ind`. -/
abbrev SSEOp.del {W Id : Type} (kw : W) (ind : Id) : SSEOp W Id :=
  SSEOp.update .del kw ind

/-- Plaintext dynamic inverted-index database storing its finite set of active `(keyword, docId)`
pairs. -/
@[ext]
structure Database (W Id : Type) where
  /-- Active `(keyword, docId)` pairs currently stored in the database. -/
  entries : Finset (W × Id)
  deriving DecidableEq

/-- The empty dynamic database containing no `(keyword, docId)` pairs. -/
@[expose] def Database.empty {W Id : Type} : Database W Id :=
  ⟨∅⟩

/-- Total number of active `(keyword, docId)` entries in the database. -/
@[expose] def Database.size {W Id : Type} (db : Database W Id) : ℕ :=
  db.entries.card

/-- The finite set of document identifiers currently matching keyword `w` in `db`. -/
@[expose] def Database.docs {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db : Database W Id) (w : W) : Finset Id :=
  (db.entries.filter fun p => p.1 = w).image Prod.snd

/-- Membership in `db.docs w` is equivalent to `(w, ind) ∈ db.entries`. -/
@[simp, scoped grind =]
theorem Database.mem_docs_iff {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db : Database W Id) (w : W) (ind : Id) :
    ind ∈ db.docs w ↔ (w, ind) ∈ db.entries := by
  simp [Database.docs]

/-- The empty database matches no document for any keyword. -/
@[simp, scoped grind =]
theorem Database.docs_empty {W Id : Type} [DecidableEq W] [DecidableEq Id] (w : W) :
    (Database.empty : Database W Id).docs w = ∅ := by
  ext ind
  simp [Database.empty]

/-- The empty database has size `0`. -/
@[simp, scoped grind =]
theorem Database.size_empty {W Id : Type} :
    (Database.empty : Database W Id).size = 0 := rfl

/-- Apply a single dynamic SSE operation to a plaintext database. -/
@[expose] def Database.applyOp {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db : Database W Id) : SSEOp W Id → Database W Id
  | .update .add w ind => ⟨insert (w, ind) db.entries⟩
  | .update .del w ind => ⟨db.entries.erase (w, ind)⟩
  | .search _ => db

/-- Searching leaves the plaintext database unchanged. -/
@[simp, scoped grind =]
theorem Database.applyOp_search {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db : Database W Id) (w : W) :
    db.applyOp (.search w) = db := rfl

/-- Document set for `w'` after inserting `(w, ind)`. -/
@[simp, scoped grind =]
theorem Database.docs_applyOp_add {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db : Database W Id) (w w' : W) (ind : Id) :
    (db.applyOp (.add w ind)).docs w' =
      if w' = w then insert ind (db.docs w') else db.docs w' := by
  ext x
  split_ifs with h
  · subst h
    simp [Database.applyOp]
  · simp [Database.applyOp, h]

/-- Document set for `w'` after deleting `(w, ind)`. -/
@[simp, scoped grind =]
theorem Database.docs_applyOp_del {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db : Database W Id) (w w' : W) (ind : Id) :
    (db.applyOp (.del w ind)).docs w' =
      if w' = w then (db.docs w').erase ind else db.docs w' := by
  ext x
  split_ifs with h
  · subst h
    simp [Database.applyOp]
  · simp [Database.applyOp, h]

/-- Evaluate the final plaintext database after executing a chronological operation list `ops`
starting from `db₀`. -/
@[expose] def Database.evalDatabase {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) (ops : List (SSEOp W Id)) : Database W Id :=
  ops.foldl Database.applyOp db₀

/-- Evaluating an empty operation list leaves the database unchanged. -/
@[simp, scoped grind =]
theorem Database.evalDatabase_nil {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) :
    db₀.evalDatabase [] = db₀ := rfl

/-- Evaluating a nonempty operation list applies the head operation then evaluates the tail. -/
@[simp, scoped grind =]
theorem Database.evalDatabase_cons {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) (op : SSEOp W Id) (ops : List (SSEOp W Id)) :
    db₀.evalDatabase (op :: ops) = (db₀.applyOp op).evalDatabase ops := rfl

/-- Evaluating concatenated operation lists composes `evalDatabase`. -/
@[simp, scoped grind =]
theorem Database.evalDatabase_append {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) (ops₁ ops₂ : List (SSEOp W Id)) :
    db₀.evalDatabase (ops₁ ++ ops₂) = (db₀.evalDatabase ops₁).evalDatabase ops₂ :=
  List.foldl_append

/-- Exact plaintext search outputs (`some (db.docs w)` on searches, `none` on updates) along a
chronological operation list `ops` starting from `db₀`. -/
@[expose] def Database.evalResults {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) : List (SSEOp W Id) → List (Option (Finset Id))
  | [] => []
  | .search w :: rest => some (db₀.docs w) :: db₀.evalResults rest
  | .update kind w ind :: rest => none :: (db₀.applyOp (.update kind w ind)).evalResults rest

/-- Plaintext results of an empty operation list. -/
@[simp, scoped grind =]
theorem Database.evalResults_nil {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) :
    db₀.evalResults [] = [] := rfl

/-- Plaintext results starting with a search step. -/
@[simp, scoped grind =]
theorem Database.evalResults_cons_search {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) (w : W) (rest : List (SSEOp W Id)) :
    db₀.evalResults (.search w :: rest) = some (db₀.docs w) :: db₀.evalResults rest := rfl

/-- Plaintext results starting with an update step. -/
@[simp, scoped grind =]
theorem Database.evalResults_cons_update {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) (kind : UpdateKind) (w : W) (ind : Id) (rest : List (SSEOp W Id)) :
    db₀.evalResults (.update kind w ind :: rest) =
      none :: (db₀.applyOp (.update kind w ind)).evalResults rest := rfl

/-- `evalResults` preserves the operation list length. -/
@[simp, scoped grind =]
theorem Database.length_evalResults {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) (ops : List (SSEOp W Id)) :
    (db₀.evalResults ops).length = ops.length := by
  induction ops generalizing db₀ with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [ih]

/-- Count of update operations (`add` or `del`) in an operation list `ops`. -/
@[expose] def numUpdates {W Id : Type} : List (SSEOp W Id) → ℕ
  | [] => 0
  | .update _ _ _ :: rest => numUpdates rest + 1
  | .search _ :: rest => numUpdates rest

/-- An empty operation list has zero updates. -/
@[simp, scoped grind =]
theorem numUpdates_nil {W Id : Type} : numUpdates ([] : List (SSEOp W Id)) = 0 := rfl

/-- Prepending an update increases `numUpdates` by one. -/
@[simp, scoped grind =]
theorem numUpdates_cons_update {W Id : Type} (kind : UpdateKind) (w : W) (ind : Id)
    (rest : List (SSEOp W Id)) :
    numUpdates (.update kind w ind :: rest) = numUpdates rest + 1 := rfl

/-- Prepending a search leaves `numUpdates` unchanged. -/
@[simp, scoped grind =]
theorem numUpdates_cons_search {W Id : Type} (w : W) (rest : List (SSEOp W Id)) :
    numUpdates (.search w :: rest) = numUpdates rest := rfl

/-- The number of updates in `ops` never exceeds `ops.length`. -/
theorem numUpdates_le_length {W Id : Type} (ops : List (SSEOp W Id)) :
    numUpdates ops ≤ ops.length := by
  induction ops with
  | nil => simp
  | cons op rest ih =>
    cases op <;> simp <;> omega

scoped grind_pattern numUpdates_le_length => numUpdates ops

/-! ### Dynamic SSE Scheme Interface and Adaptive `L`-Security -/

/-- Output of `DynamicSSEScheme.setup`: initial client/server states and server-observed setup
view. -/
structure SetupOut (ClientState ServerState SetupMsg : Type) where
  /-- Initial secret client state. -/
  clientState : ClientState
  /-- Initial server encrypted-database state. -/
  serverState : ServerState
  /-- Setup message observed by the server. -/
  setupView : SetupMsg

/-- Output of `DynamicSSEScheme.update`: updated states and server-observed update message. -/
structure UpdateOut (ClientState ServerState UpdateMsg : Type) where
  /-- Updated client state after the update. -/
  clientState : ClientState
  /-- Updated server state after the update. -/
  serverState : ServerState
  /-- Update token/ciphertext observed by the server. -/
  updateView : UpdateMsg

/-- Output of `DynamicSSEScheme.search`: search result, updated states, and server-observed search
message. -/
structure SearchOut (Id ClientState ServerState SearchMsg : Type) where
  /-- Document identifiers returned by the search protocol. -/
  result : Finset Id
  /-- Updated client state after the search. -/
  clientState : ClientState
  /-- Updated server state after the search. -/
  serverState : ServerState
  /-- Search token/transcript observed by the server. -/
  searchView : SearchMsg

/-- A dynamic searchable symmetric encryption scheme over keywords `W`, document IDs `Id`, and
server-visible setup/update/search message types `(SetupMsg, UpdateMsg, SearchMsg)`. -/
structure DynamicSSEScheme (W Id SetupMsg UpdateMsg SearchMsg : Type) where
  /-- Client-side secret state type. -/
  ClientState : Type
  /-- Server-side encrypted database state type. -/
  ServerState : Type
  /-- Randomized setup initializing client/server state from plaintext database `db₀`. -/
  setup : Database W Id → PMF (SetupOut ClientState ServerState SetupMsg)
  /-- Randomized update protocol for `(kind, kw, ind)`. -/
  update : ClientState → ServerState → UpdateKind → W → Id →
    PMF (UpdateOut ClientState ServerState UpdateMsg)
  /-- Randomized search protocol for keyword `kw`. -/
  search : ClientState → ServerState → W →
    PMF (SearchOut Id ClientState ServerState SearchMsg)

/-- Execute a fixed chronological list of operations `ops` from `(cSt, sSt)`, returning the
distribution of search answers (`some res` for searches, `none` for updates). -/
@[expose] noncomputable def DynamicSSEScheme.evalOps {W Id SetupMsg UpdateMsg SearchMsg : Type}
    (scheme : DynamicSSEScheme W Id SetupMsg UpdateMsg SearchMsg) :
    scheme.ClientState → scheme.ServerState → List (SSEOp W Id) →
      PMF (List (Option (Finset Id)))
  | _, _, [] => PMF.pure []
  | cSt, sSt, .update kind w ind :: rest =>
    (scheme.update cSt sSt kind w ind).bind fun out =>
      (scheme.evalOps out.clientState out.serverState rest).map (none :: ·)
  | cSt, sSt, .search w :: rest =>
    (scheme.search cSt sSt w).bind fun out =>
      (scheme.evalOps out.clientState out.serverState rest).map (some out.result :: ·)

/-- Distribution of search answers obtained by running `scheme.setup db₀` followed by `ops`. -/
@[expose] noncomputable def DynamicSSEScheme.runResults {W Id SetupMsg UpdateMsg SearchMsg : Type}
    (scheme : DynamicSSEScheme W Id SetupMsg UpdateMsg SearchMsg)
    (db₀ : Database W Id) (ops : List (SSEOp W Id)) : PMF (List (Option (Finset Id))) :=
  (scheme.setup db₀).bind fun init => scheme.evalOps init.clientState init.serverState ops

/-- Exact functional correctness of `scheme` on initial database `db₀`: every execution in the
support of `scheme.runResults db₀ ops` returns the exact plaintext search results
`db₀.evalResults ops`. -/
@[expose] def DynamicSSEScheme.IsCorrectOn {W Id SetupMsg UpdateMsg SearchMsg : Type}
    [DecidableEq W] [DecidableEq Id]
    (scheme : DynamicSSEScheme W Id SetupMsg UpdateMsg SearchMsg) (db₀ : Database W Id) : Prop :=
  ∀ ops : List (SSEOp W Id), ∀ res ∈ (scheme.runResults db₀ ops).support,
    res = db₀.evalResults ops

/-- Boolean experiment outputting `true` iff every search in `ops` matches `db₀.evalResults ops`. -/
@[expose] noncomputable def DynamicSSEScheme.correctnessGame
    {W Id SetupMsg UpdateMsg SearchMsg : Type} [DecidableEq W] [DecidableEq Id]
    (scheme : DynamicSSEScheme W Id SetupMsg UpdateMsg SearchMsg)
    (db₀ : Database W Id) (ops : List (SSEOp W Id)) : Game :=
  (scheme.runResults db₀ ops).map fun res => decide (res = db₀.evalResults ops)

/-- Exact correctness implies probability-`1` correctness on every operation sequence. -/
theorem DynamicSSEScheme.IsCorrectOn.probability_correctnessGame
    {W Id SetupMsg UpdateMsg SearchMsg : Type} [DecidableEq W] [DecidableEq Id]
    {scheme : DynamicSSEScheme W Id SetupMsg UpdateMsg SearchMsg} {db₀ : Database W Id}
    (hcorr : scheme.IsCorrectOn db₀) (ops : List (SSEOp W Id)) :
    Pr[scheme.correctnessGame db₀ ops] = 1 := by
  have hpure : scheme.correctnessGame db₀ ops = PMF.pure true :=
    Probability.PMF.map_eq_pure_iff.mpr fun res hres => decide_eq_true (hcorr ops res hres)
  simp [hpure]

/-- A single step's server-visible transcript entry. -/
inductive StepView (UpdateMsg SearchMsg : Type) where
  /-- Server view observed during an update step. -/
  | update (msg : UpdateMsg)
  /-- Server view observed during a search step. -/
  | search (msg : SearchMsg)
  deriving DecidableEq, Repr

/-- Complete server-visible transcript of an adaptive SSE execution. -/
@[ext]
structure SSETranscript (SetupMsg UpdateMsg SearchMsg : Type) where
  /-- Server view emitted during setup. -/
  setupView : SetupMsg
  /-- Chronological list of server views emitted during query steps. -/
  stepViews : List (StepView UpdateMsg SearchMsg)
  deriving DecidableEq, Repr

/-- Adaptive dynamic SSE adversary choosing an initial database `initDB`, a step budget `numSteps`,
an adaptive next-operation map `nextOp` observing all prior server views, and a randomized
Boolean distinguisher `distinguish`. -/
structure SSEAdversary (W Id SetupMsg UpdateMsg SearchMsg : Type) where
  /-- Initial plaintext database selected by the adversary. -/
  initDB : Database W Id
  /-- Number of adaptive query steps issued by the adversary. -/
  numSteps : ℕ
  /-- Adaptive choice of the next operation from the setup view and chronological prior views. -/
  nextOp : SetupMsg → List (StepView UpdateMsg SearchMsg) → SSEOp W Id
  /-- Randomized Boolean distinguisher applied to the full server transcript. -/
  distinguish : SSETranscript SetupMsg UpdateMsg SearchMsg → ProbComp Bool

/-- Leakage profile `(L_setup, L_search, L_update)` specifying the information revealed to the
server during setup, search, and update ([CurtmolaGarayKamaraOstrovsky2006], [Bost2016]). -/
structure LeakageProfile (W Id LSetup LSearch LUpdate : Type) where
  /-- Information leaked during setup on initial database `db₀`. -/
  lSetup : Database W Id → LSetup
  /-- Information leaked during `search kw` given initial database `db₀` and chronological prior
  history `hist`. -/
  lSearch : Database W Id → List (SSEOp W Id) → W → LSearch
  /-- Information leaked during `update kind kw ind` given initial database `db₀` and chronological
  prior history `hist`. -/
  lUpdate : Database W Id → List (SSEOp W Id) → UpdateKind → W → Id → LUpdate

/-- Output of `SSESimulator.simSetup`: initial simulator state and simulated setup view. -/
structure SimSetupOut (SimState SetupMsg : Type) where
  /-- Initial internal simulator state. -/
  simState : SimState
  /-- Simulated setup view sent to the distinguisher. -/
  setupView : SetupMsg

/-- Output of `SSESimulator.simUpdate` or `SSESimulator.simSearch`. -/
structure SimStepOut (SimState Msg : Type) where
  /-- Updated internal simulator state. -/
  simState : SimState
  /-- Simulated server-visible step message. -/
  msgView : Msg

/-- Stateful randomized simulator for a leakage profile `(LSetup, LSearch, LUpdate)`. -/
structure SSESimulator (LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg : Type) where
  /-- Internal simulator state type. -/
  SimState : Type
  /-- Simulate setup given only setup leakage. -/
  simSetup : LSetup → PMF (SimSetupOut SimState SetupMsg)
  /-- Simulate an update step given simulator state and update leakage. -/
  simUpdate : SimState → LUpdate → PMF (SimStepOut SimState UpdateMsg)
  /-- Simulate a search step given simulator state and search leakage. -/
  simSearch : SimState → LSearch → PMF (SimStepOut SimState SearchMsg)

/-- Execute `remaining` adaptive real-world SSE steps starting from `(cSt, sSt)` and chronological
transcript prefix `views`. -/
@[expose] noncomputable def sseRealSteps {W Id SetupMsg UpdateMsg SearchMsg : Type}
    (scheme : DynamicSSEScheme W Id SetupMsg UpdateMsg SearchMsg)
    (nextOp : SetupMsg → List (StepView UpdateMsg SearchMsg) → SSEOp W Id)
    (setupView : SetupMsg) :
    ℕ → scheme.ClientState → scheme.ServerState → List (StepView UpdateMsg SearchMsg) →
      PMF (SSETranscript SetupMsg UpdateMsg SearchMsg)
  | 0, _, _, views => PMF.pure ⟨setupView, views⟩
  | remaining + 1, cSt, sSt, views =>
    match nextOp setupView views with
    | .update kind w ind =>
      (scheme.update cSt sSt kind w ind).bind fun out =>
        sseRealSteps scheme nextOp setupView remaining out.clientState out.serverState
          (views ++ [.update out.updateView])
    | .search w =>
      (scheme.search cSt sSt w).bind fun out =>
        sseRealSteps scheme nextOp setupView remaining out.clientState out.serverState
          (views ++ [.search out.searchView])

/-- Transcript distribution of the real-world adaptive SSE experiment. -/
@[expose] noncomputable def sseRealTranscript {W Id SetupMsg UpdateMsg SearchMsg : Type}
    (scheme : DynamicSSEScheme W Id SetupMsg UpdateMsg SearchMsg)
    (A : SSEAdversary W Id SetupMsg UpdateMsg SearchMsg) :
    PMF (SSETranscript SetupMsg UpdateMsg SearchMsg) :=
  (scheme.setup A.initDB).bind fun init =>
    sseRealSteps scheme A.nextOp init.setupView A.numSteps init.clientState init.serverState []

/-- Real-world adaptive SSE Boolean security game `SSEReal_A(scheme)`. -/
@[expose] noncomputable def sseRealGame {W Id SetupMsg UpdateMsg SearchMsg : Type}
    (scheme : DynamicSSEScheme W Id SetupMsg UpdateMsg SearchMsg)
    (A : SSEAdversary W Id SetupMsg UpdateMsg SearchMsg) : Game :=
  (sseRealTranscript scheme A).bind fun tr => ProbComp.eval (A.distinguish tr)

/-- Execute `remaining` adaptive ideal-world SSE steps driven by leakage profile `L` and simulator
`S`, tracking chronological operation history `hist` and transcript prefix `views`. -/
@[expose] noncomputable def sseIdealSteps
    {W Id LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg : Type}
    (L : LeakageProfile W Id LSetup LSearch LUpdate)
    (S : SSESimulator LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg)
    (db₀ : Database W Id)
    (nextOp : SetupMsg → List (StepView UpdateMsg SearchMsg) → SSEOp W Id)
    (setupView : SetupMsg) :
    ℕ → S.SimState → List (SSEOp W Id) → List (StepView UpdateMsg SearchMsg) →
      PMF (SSETranscript SetupMsg UpdateMsg SearchMsg)
  | 0, _, _, views => PMF.pure ⟨setupView, views⟩
  | remaining + 1, simSt, hist, views =>
    let op := nextOp setupView views
    match op with
    | .update kind w ind =>
      (S.simUpdate simSt (L.lUpdate db₀ hist kind w ind)).bind fun out =>
        sseIdealSteps L S db₀ nextOp setupView remaining out.simState
          (hist ++ [op]) (views ++ [.update out.msgView])
    | .search w =>
      (S.simSearch simSt (L.lSearch db₀ hist w)).bind fun out =>
        sseIdealSteps L S db₀ nextOp setupView remaining out.simState
          (hist ++ [op]) (views ++ [.search out.msgView])

/-- Transcript distribution of the ideal-world adaptive SSE experiment. -/
@[expose] noncomputable def sseIdealTranscript
    {W Id LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg : Type}
    (L : LeakageProfile W Id LSetup LSearch LUpdate)
    (S : SSESimulator LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg)
    (A : SSEAdversary W Id SetupMsg UpdateMsg SearchMsg) :
    PMF (SSETranscript SetupMsg UpdateMsg SearchMsg) :=
  (S.simSetup (L.lSetup A.initDB)).bind fun init =>
    sseIdealSteps L S A.initDB A.nextOp init.setupView A.numSteps init.simState [] []

/-- Ideal-world adaptive SSE Boolean security game `SSEIdeal_{A, S, L}`. -/
@[expose] noncomputable def sseIdealGame
    {W Id LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg : Type}
    (L : LeakageProfile W Id LSetup LSearch LUpdate)
    (S : SSESimulator LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg)
    (A : SSEAdversary W Id SetupMsg UpdateMsg SearchMsg) : Game :=
  (sseIdealTranscript L S A).bind fun tr => ProbComp.eval (A.distinguish tr)

/-- Concrete `L`-adaptive security with error schedule `ε : ℕ → ℝ≥0`: there exists a simulator
family `S` achieving `Game.IndistinguishableWithError` between `sseRealGame` and `sseIdealGame`
against every admissible adversary family. -/
@[expose] def LAdaptiveSecureWithError
    {W Id LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg : ℕ → Type}
    (scheme : ∀ n, DynamicSSEScheme (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n))
    (L : ∀ n, LeakageProfile (W n) (Id n) (LSetup n) (LSearch n) (LUpdate n))
    (Admissible :
      (∀ n, SSEAdversary (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n)) → Prop)
    (ε : ℕ → ℝ≥0) : Prop :=
  ∃ S : ∀ n, SSESimulator (LSetup n) (LSearch n) (LUpdate n)
      (SetupMsg n) (UpdateMsg n) (SearchMsg n),
    Game.IndistinguishableWithError
      (fun A n => sseRealGame (scheme n) (A n))
      (fun A n => sseIdealGame (L n) (S n) (A n))
      Admissible ε

/-- Asymptotic `L`-adaptive security ([CurtmolaGarayKamaraOstrovsky2006], [Bost2016]): there exists
a simulator family `S` such that `sseRealGame` and `sseIdealGame` are `Game.Indistinguishable`
against every admissible adversary family. -/
@[expose] def LAdaptiveSecure
    {W Id LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg : ℕ → Type}
    (scheme : ∀ n, DynamicSSEScheme (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n))
    (L : ∀ n, LeakageProfile (W n) (Id n) (LSetup n) (LSearch n) (LUpdate n))
    (Admissible :
      (∀ n, SSEAdversary (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n)) → Prop) :
    Prop :=
  ∃ S : ∀ n, SSESimulator (LSetup n) (LSearch n) (LUpdate n)
      (SetupMsg n) (UpdateMsg n) (SearchMsg n),
    Game.Indistinguishable
      (fun A n => sseRealGame (scheme n) (A n))
      (fun A n => sseIdealGame (L n) (S n) (A n))
      Admissible

/-- Concrete `L`-adaptive security with a negligible error schedule implies asymptotic
`L`-adaptive security. -/
theorem LAdaptiveSecureWithError.lAdaptiveSecure
    {W Id LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg : ℕ → Type}
    {scheme : ∀ n, DynamicSSEScheme (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n)}
    {L : ∀ n, LeakageProfile (W n) (Id n) (LSetup n) (LSearch n) (LUpdate n)}
    {Admissible : (∀ n, SSEAdversary (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n)) → Prop}
    {ε : ℕ → ℝ≥0} (h : LAdaptiveSecureWithError scheme L Admissible ε) (hε : Negligible ε) :
    LAdaptiveSecure scheme L Admissible :=
  let ⟨S, hS⟩ := h
  ⟨S, hS.indistinguishable hε⟩

/-! ### Forward Privacy and Deterministic Leakage Refinement -/

/-- A leakage profile `L` is **forward-private** ([Bost2016]) when its update leakage `L.lUpdate`
depends solely on `(kind, ind)`, independent of the keyword `w`, the initial database `db₀`, and
all prior operations `hist`. -/
@[expose] def IsForwardPrivateLeakage {W Id LSetup LSearch LUpdate : Type}
    (L : LeakageProfile W Id LSetup LSearch LUpdate) : Prop :=
  ∀ db₁ db₂ hist₁ hist₂ kind w₁ w₂ ind,
    L.lUpdate db₁ hist₁ kind w₁ ind = L.lUpdate db₂ hist₂ kind w₂ ind

/-- Forward privacy of a leakage profile is equivalent to `L.lUpdate` factoring through a function
of `(kind, ind)` alone. -/
theorem isForwardPrivateLeakage_iff_exists_factor {W Id LSetup LSearch LUpdate : Type} [Nonempty W]
    (L : LeakageProfile W Id LSetup LSearch LUpdate) :
    IsForwardPrivateLeakage L ↔
      ∃ f : UpdateKind → Id → LUpdate, ∀ db hist kind w ind,
        L.lUpdate db hist kind w ind = f kind ind := by
  constructor
  · intro h
    obtain ⟨w₀⟩ := ‹Nonempty W›
    exact ⟨fun kind ind => L.lUpdate Database.empty [] kind w₀ ind,
      fun db hist kind w ind => h db Database.empty hist [] kind w w₀ ind⟩
  · rintro ⟨f, hf⟩ db₁ db₂ hist₁ hist₂ kind w₁ w₂ ind
    rw [hf, hf]

/-- Forward privacy of a dynamic SSE scheme family `scheme` with respect to leakage profile family
`L` and adversary class `Admissible` ([Bost2016]). -/
@[expose] def ForwardPrivate
    {W Id LSetup LSearch LUpdate SetupMsg UpdateMsg SearchMsg : ℕ → Type}
    (scheme : ∀ n, DynamicSSEScheme (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n))
    (L : ∀ n, LeakageProfile (W n) (Id n) (LSetup n) (LSearch n) (LUpdate n))
    (Admissible :
      (∀ n, SSEAdversary (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n)) → Prop) :
    Prop :=
  (∀ n, IsForwardPrivateLeakage (L n)) ∧ LAdaptiveSecure scheme L Admissible

/-- Deterministic leakage refinement (`L₁ ≤ L₂`): `L₁` leaks no more than `L₂` when each
component of `L₁` factors deterministically through the corresponding component of `L₂`. -/
structure LeakageRefines {W Id LSetup₁ LSearch₁ LUpdate₁ LSetup₂ LSearch₂ LUpdate₂ : Type}
    (L₁ : LeakageProfile W Id LSetup₁ LSearch₁ LUpdate₁)
    (L₂ : LeakageProfile W Id LSetup₂ LSearch₂ LUpdate₂) : Prop where
  /-- Setup leakage of `L₁` is a deterministic function of `L₂.lSetup`. -/
  setup_factor : ∃ f : LSetup₂ → LSetup₁, ∀ db, L₁.lSetup db = f (L₂.lSetup db)
  /-- Search leakage of `L₁` is a deterministic function of `L₂.lSearch`. -/
  search_factor : ∃ f : LSearch₂ → LSearch₁, ∀ db hist w,
    L₁.lSearch db hist w = f (L₂.lSearch db hist w)
  /-- Update leakage of `L₁` is a deterministic function of `L₂.lUpdate`. -/
  update_factor : ∃ f : LUpdate₂ → LUpdate₁, ∀ db hist kind w ind,
    L₁.lUpdate db hist kind w ind = f (L₂.lUpdate db hist kind w ind)

/-- Leakage refinement is reflexive. -/
theorem LeakageRefines.refl {W Id LSetup LSearch LUpdate : Type}
    (L : LeakageProfile W Id LSetup LSearch LUpdate) :
    LeakageRefines L L :=
  ⟨⟨id, fun _ => rfl⟩, ⟨id, fun _ _ _ => rfl⟩, ⟨id, fun _ _ _ _ _ => rfl⟩⟩

/-- Leakage refinement is transitive. -/
theorem LeakageRefines.trans
    {W Id LS₁ LQ₁ LU₁ LS₂ LQ₂ LU₂ LS₃ LQ₃ LU₃ : Type}
    {L₁ : LeakageProfile W Id LS₁ LQ₁ LU₁}
    {L₂ : LeakageProfile W Id LS₂ LQ₂ LU₂}
    {L₃ : LeakageProfile W Id LS₃ LQ₃ LU₃}
    (h₁₂ : LeakageRefines L₁ L₂) (h₂₃ : LeakageRefines L₂ L₃) :
    LeakageRefines L₁ L₃ := by
  rcases h₁₂ with ⟨⟨fs₁, hfs₁⟩, ⟨fq₁, hfq₁⟩, ⟨fu₁, hfu₁⟩⟩
  rcases h₂₃ with ⟨⟨fs₂, hfs₂⟩, ⟨fq₂, hfq₂⟩, ⟨fu₂, hfu₂⟩⟩
  refine ⟨⟨fs₁ ∘ fs₂, fun db => by rw [hfs₁, hfs₂]; rfl⟩,
    ⟨fq₁ ∘ fq₂, fun db hist w => by rw [hfq₁, hfq₂]; rfl⟩,
    ⟨fu₁ ∘ fu₂, fun db hist kind w ind => by rw [hfu₁, hfu₂]; rfl⟩⟩

/-- Push a simulator for `L₁` forward along componentwise leakage translations `(fs, fq, fu)` to
obtain a simulator for `L₂`. -/
@[expose] def SSESimulator.comap
    {LS₁ LQ₁ LU₁ LS₂ LQ₂ LU₂ SetupMsg UpdateMsg SearchMsg : Type}
    (S : SSESimulator LS₁ LQ₁ LU₁ SetupMsg UpdateMsg SearchMsg)
    (fs : LS₂ → LS₁) (fq : LQ₂ → LQ₁) (fu : LU₂ → LU₁) :
    SSESimulator LS₂ LQ₂ LU₂ SetupMsg UpdateMsg SearchMsg where
  SimState := S.SimState
  simSetup l := S.simSetup (fs l)
  simUpdate st l := S.simUpdate st (fu l)
  simSearch st l := S.simSearch st (fq l)

private lemma sseIdealSteps_comap
    {W Id LS₁ LQ₁ LU₁ LS₂ LQ₂ LU₂ SetupMsg UpdateMsg SearchMsg : Type}
    {L₁ : LeakageProfile W Id LS₁ LQ₁ LU₁} {L₂ : LeakageProfile W Id LS₂ LQ₂ LU₂}
    (S : SSESimulator LS₁ LQ₁ LU₁ SetupMsg UpdateMsg SearchMsg)
    (fs : LS₂ → LS₁) (fq : LQ₂ → LQ₁) (fu : LU₂ → LU₁)
    (hfq : ∀ db hist w, L₁.lSearch db hist w = fq (L₂.lSearch db hist w))
    (hfu : ∀ db hist kind w ind,
      L₁.lUpdate db hist kind w ind = fu (L₂.lUpdate db hist kind w ind))
    (db₀ : Database W Id)
    (nextOp : SetupMsg → List (StepView UpdateMsg SearchMsg) → SSEOp W Id)
    (setupView : SetupMsg) (remaining : ℕ) (simSt : S.SimState)
    (hist : List (SSEOp W Id)) (views : List (StepView UpdateMsg SearchMsg)) :
    sseIdealSteps L₂ (S.comap fs fq fu) db₀ nextOp setupView remaining simSt hist views =
      sseIdealSteps L₁ S db₀ nextOp setupView remaining simSt hist views := by
  induction remaining generalizing simSt hist views with
  | zero => rfl
  | succ m ih =>
    dsimp only [sseIdealSteps]
    cases nextOp setupView views with
    | update kind w ind =>
      simp only [SSESimulator.comap, ← hfu]
      exact congrArg (PMF.bind _) (funext fun out => ih out.simState _ _)
    | search w =>
      simp only [SSESimulator.comap, ← hfq]
      exact congrArg (PMF.bind _) (funext fun out => ih out.simState _ _)

/-- Translating a simulator along a leakage refinement `L₁ ≤ L₂` preserves the exact ideal-world
game distribution. -/
theorem sseIdealGame_comap_eq
    {W Id LS₁ LQ₁ LU₁ LS₂ LQ₂ LU₂ SetupMsg UpdateMsg SearchMsg : Type}
    {L₁ : LeakageProfile W Id LS₁ LQ₁ LU₁} {L₂ : LeakageProfile W Id LS₂ LQ₂ LU₂}
    (S : SSESimulator LS₁ LQ₁ LU₁ SetupMsg UpdateMsg SearchMsg)
    (fs : LS₂ → LS₁) (fq : LQ₂ → LQ₁) (fu : LU₂ → LU₁)
    (hfs : ∀ db, L₁.lSetup db = fs (L₂.lSetup db))
    (hfq : ∀ db hist w, L₁.lSearch db hist w = fq (L₂.lSearch db hist w))
    (hfu : ∀ db hist kind w ind,
      L₁.lUpdate db hist kind w ind = fu (L₂.lUpdate db hist kind w ind))
    (A : SSEAdversary W Id SetupMsg UpdateMsg SearchMsg) :
    sseIdealGame L₂ (S.comap fs fq fu) A = sseIdealGame L₁ S A := by
  simp only [sseIdealGame, sseIdealTranscript, SSESimulator.comap, ← hfs]
  congr 1
  exact congrArg (PMF.bind _) (funext fun init =>
    sseIdealSteps_comap S fs fq fu hfq hfu A.initDB A.nextOp init.setupView A.numSteps
      init.simState [] [])

/-- Leakage monotonicity for concrete `L`-adaptive security: if `L₁` refines `L₂` at every security
parameter, then `L₁`-adaptive security implies `L₂`-adaptive security with the exact same error
schedule. -/
theorem LAdaptiveSecureWithError.of_refines
    {W Id LS₁ LQ₁ LU₁ LS₂ LQ₂ LU₂ SetupMsg UpdateMsg SearchMsg : ℕ → Type}
    {scheme : ∀ n, DynamicSSEScheme (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n)}
    {L₁ : ∀ n, LeakageProfile (W n) (Id n) (LS₁ n) (LQ₁ n) (LU₁ n)}
    {L₂ : ∀ n, LeakageProfile (W n) (Id n) (LS₂ n) (LQ₂ n) (LU₂ n)}
    {Admissible : (∀ n, SSEAdversary (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n)) → Prop}
    {ε : ℕ → ℝ≥0} (hsec : LAdaptiveSecureWithError scheme L₁ Admissible ε)
    (href : ∀ n, LeakageRefines (L₁ n) (L₂ n)) :
    LAdaptiveSecureWithError scheme L₂ Admissible ε := by
  choose S hS using hsec
  choose fs hfs using fun n => (href n).setup_factor
  choose fq hfq using fun n => (href n).search_factor
  choose fu hfu using fun n => (href n).update_factor
  refine ⟨fun n => (S n).comap (fs n) (fq n) (fu n), fun A hA n => ?_⟩
  dsimp only
  rw [sseIdealGame_comap_eq (S n) (fs n) (fq n) (fu n) (hfs n) (hfq n) (hfu n)]
  exact hS A hA n

/-- Leakage monotonicity for asymptotic `L`-adaptive security: if `L₁` refines `L₂` at every
security parameter, then `L₁`-adaptive security implies `L₂`-adaptive security. -/
theorem LAdaptiveSecure.of_refines
    {W Id LS₁ LQ₁ LU₁ LS₂ LQ₂ LU₂ SetupMsg UpdateMsg SearchMsg : ℕ → Type}
    {scheme : ∀ n, DynamicSSEScheme (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n)}
    {L₁ : ∀ n, LeakageProfile (W n) (Id n) (LS₁ n) (LQ₁ n) (LU₁ n)}
    {L₂ : ∀ n, LeakageProfile (W n) (Id n) (LS₂ n) (LQ₂ n) (LU₂ n)}
    {Admissible : (∀ n, SSEAdversary (W n) (Id n) (SetupMsg n) (UpdateMsg n) (SearchMsg n)) → Prop}
    (hsec : LAdaptiveSecure scheme L₁ Admissible) (href : ∀ n, LeakageRefines (L₁ n) (L₂ n)) :
    LAdaptiveSecure scheme L₂ Admissible := by
  choose S hS using hsec
  choose fs hfs using fun n => (href n).setup_factor
  choose fq hfq using fun n => (href n).search_factor
  choose fu hfu using fun n => (href n).update_factor
  refine ⟨fun n => (S n).comap (fs n) (fq n) (fu n), fun A hA => ?_⟩
  refine (hS A hA).congr fun n => ?_
  dsimp only
  rw [sseIdealGame_comap_eq (S n) (fs n) (fq n) (fu n) (hfs n) (hfq n) (hfu n)]

/-! ### Backward Privacy Leakage Profiles (Type I, Type II, Type III) and Exact Hierarchy -/

/-- A timestamped update record for a fixed keyword extracted from a query history. -/
@[ext]
structure UpdateRecord (Id : Type) where
  /-- Global chronological step index of the update. -/
  timestamp : ℕ
  /-- Kind of update (`add` or `del`). -/
  kind : UpdateKind
  /-- Target document identifier. -/
  docId : Id
  deriving DecidableEq, Repr

/-- Helper extracting all timestamped updates targeting keyword `w` starting at offset `t0`. -/
@[expose] def histUpdateRecordsAux {W Id : Type} [DecidableEq W] (w : W) :
    ℕ → List (SSEOp W Id) → List (UpdateRecord Id)
  | _, [] => []
  | t, .update kind w' ind :: rest =>
    if w' = w then ⟨t, kind, ind⟩ :: histUpdateRecordsAux w (t + 1) rest
    else histUpdateRecordsAux w (t + 1) rest
  | t, .search _ :: rest => histUpdateRecordsAux w (t + 1) rest

/-- Append law for `histUpdateRecordsAux`. -/
@[scoped grind =]
theorem histUpdateRecordsAux_append {W Id : Type} [DecidableEq W] (w : W) (t : ℕ)
    (h₁ h₂ : List (SSEOp W Id)) :
    histUpdateRecordsAux w t (h₁ ++ h₂) =
      histUpdateRecordsAux w t h₁ ++ histUpdateRecordsAux w (t + h₁.length) h₂ := by
  induction h₁ generalizing t with
  | nil => simp [histUpdateRecordsAux]
  | cons op rest ih =>
    cases op with
    | update kind w' ind =>
      simp only [List.cons_append, histUpdateRecordsAux, List.length_cons]
      split_ifs
      · simp [ih (t + 1), Nat.add_assoc, Nat.add_comm 1]
      · simp [ih (t + 1), Nat.add_assoc, Nat.add_comm 1]
    | search w' =>
      simp only [List.cons_append, histUpdateRecordsAux, List.length_cons]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (t + 1)

/-- Chronological list of all timestamped update records targeting keyword `w` in `hist`. -/
@[expose] def histUpdateRecords {W Id : Type} [DecidableEq W]
    (hist : List (SSEOp W Id)) (w : W) : List (UpdateRecord Id) :=
  histUpdateRecordsAux w 0 hist

/-- An empty history has no update records. -/
@[simp, scoped grind =]
theorem histUpdateRecords_nil {W Id : Type} [DecidableEq W] (w : W) :
    histUpdateRecords ([] : List (SSEOp W Id)) w = [] := rfl

/-- Appending a search leaves `histUpdateRecords` unchanged. -/
@[simp, scoped grind =]
theorem histUpdateRecords_append_search {W Id : Type} [DecidableEq W]
    (hist : List (SSEOp W Id)) (w w' : W) :
    histUpdateRecords (hist ++ [.search w']) w = histUpdateRecords hist w := by
  simp [histUpdateRecords, histUpdateRecordsAux_append, histUpdateRecordsAux]

/-- Appending an update appends a timestamped record iff the keyword matches. -/
@[simp, scoped grind =]
theorem histUpdateRecords_append_update {W Id : Type} [DecidableEq W]
    (hist : List (SSEOp W Id)) (kind : UpdateKind) (w w' : W) (ind : Id) :
    histUpdateRecords (hist ++ [.update kind w' ind]) w =
      histUpdateRecords hist w ++ if w' = w then [⟨hist.length, kind, ind⟩] else [] := by
  simp [histUpdateRecords, histUpdateRecordsAux_append, histUpdateRecordsAux]

private lemma mem_histUpdateRecordsAux_bounds {W Id : Type} [DecidableEq W] (w : W) (t : ℕ)
    (hist : List (SSEOp W Id)) {r : UpdateRecord Id} (hr : r ∈ histUpdateRecordsAux w t hist) :
    t ≤ r.timestamp ∧ r.timestamp < t + hist.length := by
  induction hist generalizing t with
  | nil => simp [histUpdateRecordsAux] at hr
  | cons op rest ih =>
    cases op with
    | update kind w' ind =>
      simp only [histUpdateRecordsAux] at hr
      split_ifs at hr with hw
      · rcases List.mem_cons.mp hr with rfl | hrest
        · simp
        · obtain ⟨h1, h2⟩ := ih (t + 1) hrest
          simp only [List.length_cons]
          omega
      · obtain ⟨h1, h2⟩ := ih (t + 1) hr
        simp only [List.length_cons]
        omega
    | search w' =>
      simp only [histUpdateRecordsAux] at hr
      obtain ⟨h1, h2⟩ := ih (t + 1) hr
      simp only [List.length_cons]
      omega

/-- Every record in `histUpdateRecords hist w` has timestamp strictly below `hist.length`. -/
theorem timestamp_lt_length_of_mem_histUpdateRecords {W Id : Type} [DecidableEq W]
    {hist : List (SSEOp W Id)} {w : W} {r : UpdateRecord Id}
    (hr : r ∈ histUpdateRecords hist w) :
    r.timestamp < hist.length := by
  simpa using (mem_histUpdateRecordsAux_bounds w 0 hist hr).2

scoped grind_pattern timestamp_lt_length_of_mem_histUpdateRecords =>
  r ∈ histUpdateRecords hist w

/-- An active document identifier paired with the timestamp of its uncancelled insertion
(`TimeDB` in [BostMinaudOhrimenko2017]). -/
@[ext]
structure TimeDBEntry (Id : Type) where
  /-- Timestamp of the uncancelled insertion. -/
  timestamp : ℕ
  /-- Document identifier currently matching the keyword. -/
  docId : Id
  deriving DecidableEq, Repr

/-- A deletion cancellation pair `(addTime, delTime)` recording that the deletion at `delTime`
removed the insertion at `addTime` (`DelHist` in [BostMinaudOhrimenko2017]). -/
@[ext]
structure DelPair where
  /-- Timestamp of the cancelled insertion. -/
  addTime : ℕ
  /-- Timestamp of the cancelling deletion. -/
  delTime : ℕ
  deriving DecidableEq, Repr

/-- Accumulator tracking active insertions (`TimeDB`) and cancellation pairs (`DelHist`). -/
@[ext]
structure HistoryTrack (Id : Type) where
  /-- Currently uncancelled insertions. -/
  active : List (TimeDBEntry Id)
  /-- Pairs `(addTime, delTime)` of cancelled insertions and their cancelling deletions. -/
  deletions : List DelPair
  deriving DecidableEq, Repr

/-- Advance `HistoryTrack` by a single timestamped update record for a fixed keyword. -/
@[expose] def HistoryTrack.step {Id : Type} [DecidableEq Id]
    (st : HistoryTrack Id) (rec : UpdateRecord Id) : HistoryTrack Id :=
  match rec.kind with
  | .add =>
    { active := st.active ++ [⟨rec.timestamp, rec.docId⟩]
      deletions := st.deletions }
  | .del =>
    let cancelled := st.active.filter fun e => e.docId == rec.docId
    let remaining := st.active.filter fun e => !(e.docId == rec.docId)
    { active := remaining
      deletions := st.deletions ++ cancelled.map fun e => DelPair.mk e.timestamp rec.timestamp }

/-- Run `HistoryTrack` over all updates targeting keyword `w` in `hist`. -/
@[expose] def trackHistory {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (hist : List (SSEOp W Id)) (w : W) : HistoryTrack Id :=
  (histUpdateRecords hist w).foldl HistoryTrack.step ⟨[], []⟩

/-- `TimeDB(w)`: chronological list of currently matching `(timestamp, docId)` entries. -/
@[expose] def timeDB {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (hist : List (SSEOp W Id)) (w : W) : List (TimeDBEntry Id) :=
  (trackHistory hist w).active

/-- `Updates(w)`: chronological list of all update timestamps (both `add` and `del`) on `w`. -/
@[expose] def updatesOn {W Id : Type} [DecidableEq W]
    (hist : List (SSEOp W Id)) (w : W) : List ℕ :=
  (histUpdateRecords hist w).map UpdateRecord.timestamp

/-- Total number of updates `a_w` on keyword `w`. -/
@[expose] def updateCountOn {W Id : Type} [DecidableEq W]
    (hist : List (SSEOp W Id)) (w : W) : ℕ :=
  (updatesOn hist w).length

/-- `DelHist(w)`: list of `(addTime, delTime)` pairs linking each deletion to the insertion it
cancelled. -/
@[expose] def delHist {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (hist : List (SSEOp W Id)) (w : W) : List DelPair :=
  (trackHistory hist w).deletions

/-- Total update count `a_w` equals `(updatesOn hist w).length`. -/
@[simp, scoped grind =]
theorem updateCountOn_eq_length {W Id : Type} [DecidableEq W]
    (hist : List (SSEOp W Id)) (w : W) :
    updateCountOn hist w = (updatesOn hist w).length := rfl

/-- The set of document IDs in `timeDB hist w` matches the plaintext database `(empty.evalDatabase
hist).docs w`. -/
theorem toFinset_timeDB_eq_docs_evalDatabase {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (hist : List (SSEOp W Id)) (w : W) :
    ((timeDB hist w).map TimeDBEntry.docId).toFinset =
      (Database.empty.evalDatabase hist).docs w := by
  induction hist using List.reverseRecOn with
  | nil => simp [timeDB, trackHistory]
  | append_singleton hist op ih =>
    cases op with
    | search w' =>
      simpa [timeDB, trackHistory] using ih
    | update kind w' ind =>
      simp only [timeDB, trackHistory, histUpdateRecords_append_update, List.foldl_append,
        Database.evalDatabase_append, Database.evalDatabase_cons, Database.evalDatabase_nil]
      split_ifs with hw
      · subst hw
        cases kind with
        | add =>
          ext x
          simp only [List.foldl_cons, List.foldl_nil, HistoryTrack.step, List.map_append,
            List.map_singleton, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Database.docs_applyOp_add, ↓reduceIte,
            Finset.mem_insert]
          rw [← ih, timeDB, trackHistory]
          simp [or_comm]
        | del =>
          ext x
          simp only [List.foldl_cons, List.foldl_nil, HistoryTrack.step, List.mem_toFinset,
            List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
            beq_eq_false_iff_ne, Database.docs_applyOp_del, ↓reduceIte, Finset.mem_erase]
          rw [← ih, timeDB, trackHistory]
          simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨e, ⟨he, hne⟩, rfl⟩
            exact ⟨hne, e, he, rfl⟩
          · rintro ⟨hne, e, he, rfl⟩
            exact ⟨e, ⟨he, hne⟩, rfl⟩
      · cases kind <;> simp [← ih, timeDB, trackHistory, Ne.symm hw]

/-- Type I backward-privacy search leakage ([BostMinaudOhrimenko2017]): active `(timestamp, docId)`
pairs `TimeDB(w)` and total update count `a_w`. -/
@[ext]
structure BPLeakageI (Id : Type) where
  /-- Currently active `(timestamp, docId)` entries. -/
  timeDB : List (TimeDBEntry Id)
  /-- Total number of updates on the searched keyword. -/
  updateCount : ℕ
  deriving DecidableEq, Repr

/-- Type II backward-privacy search leakage ([BostMinaudOhrimenko2017]): `TimeDB(w)` together with
the chronological list `Updates(w)` of all update timestamps on `w`. -/
@[ext]
structure BPLeakageII (Id : Type) where
  /-- Currently active `(timestamp, docId)` entries. -/
  timeDB : List (TimeDBEntry Id)
  /-- All update timestamps on the searched keyword. -/
  updates : List ℕ
  deriving DecidableEq, Repr

/-- Type III backward-privacy search leakage ([BostMinaudOhrimenko2017]): `TimeDB(w)` and
`Updates(w)` together with `DelHist(w)` linking each deletion to the insertion it cancelled. -/
@[ext]
structure BPLeakageIII (Id : Type) where
  /-- Currently active `(timestamp, docId)` entries. -/
  timeDB : List (TimeDBEntry Id)
  /-- All update timestamps on the searched keyword. -/
  updates : List ℕ
  /-- Cancellation pairs `(addTime, delTime)` on the searched keyword. -/
  delHist : List DelPair
  deriving DecidableEq, Repr

/-- Step-level leakage record emitted during a query execution. -/
inductive StepLeakage (LUpdate LSearch : Type) where
  /-- Leakage emitted on an update step. -/
  | update (leak : LUpdate)
  /-- Leakage emitted on a search step. -/
  | search (leak : LSearch)
  deriving DecidableEq, Repr

/-- Helper computing the step-by-step leakage list produced by `L` from initial database `db₀`,
accumulated operation history `hist`, and remaining operations `ops`. -/
@[expose] def LeakageProfile.evalStreamAux {W Id LSetup LSearch LUpdate : Type}
    (L : LeakageProfile W Id LSetup LSearch LUpdate) (db₀ : Database W Id) :
    List (SSEOp W Id) → List (SSEOp W Id) → List (StepLeakage LUpdate LSearch)
  | _, [] => []
  | hist, .update kind w ind :: rest =>
    .update (L.lUpdate db₀ hist kind w ind) ::
      L.evalStreamAux db₀ (hist ++ [.update kind w ind]) rest
  | hist, .search w :: rest =>
    .search (L.lSearch db₀ hist w) ::
      L.evalStreamAux db₀ (hist ++ [.search w]) rest

/-- Full stateful leakage stream `(lSetup db₀, stepLeakages)` produced by `L` on initial database
`db₀` and operation sequence `ops`. -/
@[expose] def LeakageProfile.evalStream {W Id LSetup LSearch LUpdate : Type}
    (L : LeakageProfile W Id LSetup LSearch LUpdate) (db₀ : Database W Id)
    (ops : List (SSEOp W Id)) : LSetup × List (StepLeakage LUpdate LSearch) :=
  (L.lSetup db₀, L.evalStreamAux db₀ [] ops)

/-- Type I backward-private (and forward-private) leakage profile in [BostMinaudOhrimenko2017]'s
empty-setup convention (`db₀ = Database.empty`; omits search-pattern `sp(w)`): updates leak only
`UpdateKind`, and searches leak `(TimeDB(w), a_w)`. -/
@[expose] def bpILeakage (W Id : Type) [DecidableEq W] [DecidableEq Id] :
    LeakageProfile W Id ℕ (BPLeakageI Id) UpdateKind where
  lSetup db := db.size
  lSearch _ hist w := ⟨timeDB hist w, updateCountOn hist w⟩
  lUpdate _ _ kind _ _ := kind

/-- Type II backward-private (and forward-private) leakage profile in [BostMinaudOhrimenko2017]'s
empty-setup convention (`db₀ = Database.empty`; omits search-pattern `sp(w)`): updates leak only
`UpdateKind`, and searches leak `(TimeDB(w), Updates(w))`. -/
@[expose] def bpIILeakage (W Id : Type) [DecidableEq W] [DecidableEq Id] :
    LeakageProfile W Id ℕ (BPLeakageII Id) UpdateKind where
  lSetup db := db.size
  lSearch _ hist w := ⟨timeDB hist w, updatesOn hist w⟩
  lUpdate _ _ kind _ _ := kind

/-- Type III backward-private (and forward-private) leakage profile in [BostMinaudOhrimenko2017]'s
empty-setup convention (`db₀ = Database.empty`; omits search-pattern `sp(w)`): updates leak only
`UpdateKind`, and searches leak `(TimeDB(w), Updates(w), DelHist(w))`. -/
@[expose] def bpIIILeakage (W Id : Type) [DecidableEq W] [DecidableEq Id] :
    LeakageProfile W Id ℕ (BPLeakageIII Id) UpdateKind where
  lSetup db := db.size
  lSearch _ hist w := ⟨timeDB hist w, updatesOn hist w, delHist hist w⟩
  lUpdate _ _ kind _ _ := kind

/-- `bpILeakage` is forward-private. -/
theorem isForwardPrivate_bpI (W Id : Type) [DecidableEq W] [DecidableEq Id] :
    IsForwardPrivateLeakage (bpILeakage W Id) :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- `bpIILeakage` is forward-private. -/
theorem isForwardPrivate_bpII (W Id : Type) [DecidableEq W] [DecidableEq Id] :
    IsForwardPrivateLeakage (bpIILeakage W Id) :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- `bpIIILeakage` is forward-private. -/
theorem isForwardPrivate_bpIII (W Id : Type) [DecidableEq W] [DecidableEq Id] :
    IsForwardPrivateLeakage (bpIIILeakage W Id) :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- **Backward-privacy hierarchy (`Type I ≤ Type II`)**: Type I search leakage factors
deterministically through Type II via `(timeDB, updates) ↦ (timeDB, updates.length)`. -/
theorem bpI_refines_bpII (W Id : Type) [DecidableEq W] [DecidableEq Id] :
    LeakageRefines (bpILeakage W Id) (bpIILeakage W Id) :=
  ⟨⟨id, fun _ => rfl⟩, ⟨fun b => ⟨b.timeDB, b.updates.length⟩, fun _ _ _ => rfl⟩,
    ⟨id, fun _ _ _ _ _ => rfl⟩⟩

/-- **Backward-privacy hierarchy (`Type II ≤ Type III`)**: Type II search leakage factors
deterministically through Type III by forgetting `delHist`. -/
theorem bpII_refines_bpIII (W Id : Type) [DecidableEq W] [DecidableEq Id] :
    LeakageRefines (bpIILeakage W Id) (bpIIILeakage W Id) :=
  ⟨⟨id, fun _ => rfl⟩, ⟨fun b => ⟨b.timeDB, b.updates⟩, fun _ _ _ => rfl⟩,
    ⟨id, fun _ _ _ _ _ => rfl⟩⟩

/-- **Backward-privacy hierarchy (`Type I ≤ Type III`)** by transitivity. -/
theorem bpI_refines_bpIII (W Id : Type) [DecidableEq W] [DecidableEq Id] :
    LeakageRefines (bpILeakage W Id) (bpIIILeakage W Id) :=
  (bpI_refines_bpII W Id).trans (bpII_refines_bpIII W Id)

/-- **Full stateful leakage-stream separation (`Type II` vs. `Type I`)**: the sequences
`[.add w₀ ind₀, .add w₁ ind₀, .del w₀ ind₀, .search w₀]` and
`[.add w₁ ind₀, .add w₀ ind₀, .del w₀ ind₀, .search w₀]` produce identical full stateful
`bpILeakage` streams (`lSetup`, all `lUpdate`, and `lSearch`) yet distinct `bpIILeakage`
streams (`[0, 2]` vs. `[1, 2]`). -/
theorem bpI_stream_eq_bpII_ne {W Id : Type} [DecidableEq W] [DecidableEq Id]
    {w₀ w₁ : W} (hw : w₀ ≠ w₁) (ind₀ : Id) :
    (bpILeakage W Id).evalStream Database.empty
        [.add w₀ ind₀, .add w₁ ind₀, .del w₀ ind₀, .search w₀] =
      (bpILeakage W Id).evalStream Database.empty
        [.add w₁ ind₀, .add w₀ ind₀, .del w₀ ind₀, .search w₀] ∧
    (bpIILeakage W Id).evalStream Database.empty
        [.add w₀ ind₀, .add w₁ ind₀, .del w₀ ind₀, .search w₀] ≠
      (bpIILeakage W Id).evalStream Database.empty
        [.add w₁ ind₀, .add w₀ ind₀, .del w₀ ind₀, .search w₀] := by
  constructor
  · simp [LeakageProfile.evalStream, LeakageProfile.evalStreamAux, bpILeakage, timeDB,
      trackHistory, updateCountOn, updatesOn, histUpdateRecords, histUpdateRecordsAux,
      HistoryTrack.step, hw.symm]
  · simp [LeakageProfile.evalStream, LeakageProfile.evalStreamAux, bpIILeakage, updatesOn,
      histUpdateRecords, histUpdateRecordsAux, hw.symm]

/-- **Strictness (`Type II ≰ Type I`)**: whenever there are two distinct keywords and a document
identifier, Type II update timestamps cannot be recovered from Type I leakage (witnessed on
histories with identical full `bpILeakage` update and search streams). -/
theorem not_bpII_refines_bpI {W Id : Type} [DecidableEq W] [DecidableEq Id]
    {w₀ w₁ : W} (hw : w₀ ≠ w₁) (ind₀ : Id) :
    ¬ LeakageRefines (bpIILeakage W Id) (bpILeakage W Id) := by
  rintro ⟨_, ⟨f, hf⟩, _⟩
  let h₁ : List (SSEOp W Id) := [.add w₀ ind₀, .add w₁ ind₀, .del w₀ ind₀]
  let h₂ : List (SSEOp W Id) := [.add w₁ ind₀, .add w₀ ind₀, .del w₀ ind₀]
  have hbp1 : (bpILeakage W Id).lSearch Database.empty h₁ w₀ =
      (bpILeakage W Id).lSearch Database.empty h₂ w₀ := by
    simp [bpILeakage, timeDB, trackHistory, updateCountOn, updatesOn, histUpdateRecords,
      histUpdateRecordsAux, HistoryTrack.step, hw.symm, h₁, h₂]
  have hbp2 : (bpIILeakage W Id).lSearch Database.empty h₁ w₀ =
      (bpIILeakage W Id).lSearch Database.empty h₂ w₀ := by
    rw [hf, hf, hbp1]
  have hne : (bpIILeakage W Id).lSearch Database.empty h₁ w₀ ≠
      (bpIILeakage W Id).lSearch Database.empty h₂ w₀ := by
    simp [bpIILeakage, updatesOn, histUpdateRecords, histUpdateRecordsAux, hw.symm, h₁, h₂]
  exact hne hbp2

/-- **Full stateful leakage-stream separation (`Type III` vs. `Type II`)**: adding `ind₀, ind₁`
under `w₀` and deleting them in opposite orders before searching `w₀` yields identical full
stateful `bpIILeakage` streams (`lSetup`, all `lUpdate`, and `lSearch`) yet distinct
`bpIIILeakage` streams (`[⟨0, 2⟩, ⟨1, 3⟩]` vs. `[⟨1, 2⟩, ⟨0, 3⟩]`). -/
theorem bpII_stream_eq_bpIII_ne {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (w₀ : W) {ind₀ ind₁ : Id} (hind : ind₀ ≠ ind₁) :
    (bpIILeakage W Id).evalStream Database.empty
        [.add w₀ ind₀, .add w₀ ind₁, .del w₀ ind₀, .del w₀ ind₁, .search w₀] =
      (bpIILeakage W Id).evalStream Database.empty
        [.add w₀ ind₀, .add w₀ ind₁, .del w₀ ind₁, .del w₀ ind₀, .search w₀] ∧
    (bpIIILeakage W Id).evalStream Database.empty
        [.add w₀ ind₀, .add w₀ ind₁, .del w₀ ind₀, .del w₀ ind₁, .search w₀] ≠
      (bpIIILeakage W Id).evalStream Database.empty
        [.add w₀ ind₀, .add w₀ ind₁, .del w₀ ind₁, .del w₀ ind₀, .search w₀] := by
  constructor
  · simp [LeakageProfile.evalStream, LeakageProfile.evalStreamAux, bpIILeakage, timeDB,
      trackHistory, updatesOn, histUpdateRecords, histUpdateRecordsAux, HistoryTrack.step,
      hind, hind.symm]
  · simp [LeakageProfile.evalStream, LeakageProfile.evalStreamAux, bpIIILeakage, delHist,
      trackHistory, histUpdateRecords, histUpdateRecordsAux, HistoryTrack.step,
      hind, hind.symm]

/-- **Strictness (`Type III ≰ Type II`)**: whenever there are two distinct document identifiers,
Type III deletion pairing cannot be recovered from Type II leakage (witnessed on histories with
identical full `bpIILeakage` update and search streams). -/
theorem not_bpIII_refines_bpII {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (w₀ : W) {ind₀ ind₁ : Id} (hind : ind₀ ≠ ind₁) :
    ¬ LeakageRefines (bpIIILeakage W Id) (bpIILeakage W Id) := by
  rintro ⟨_, ⟨f, hf⟩, _⟩
  let h₁ : List (SSEOp W Id) := [.add w₀ ind₀, .add w₀ ind₁, .del w₀ ind₀, .del w₀ ind₁]
  let h₂ : List (SSEOp W Id) := [.add w₀ ind₀, .add w₀ ind₁, .del w₀ ind₁, .del w₀ ind₀]
  have hbp2 : (bpIILeakage W Id).lSearch Database.empty h₁ w₀ =
      (bpIILeakage W Id).lSearch Database.empty h₂ w₀ := by
    simp [bpIILeakage, timeDB, trackHistory, updatesOn, histUpdateRecords, histUpdateRecordsAux,
      HistoryTrack.step, hind, hind.symm, h₁, h₂]
  have hbp3 : (bpIIILeakage W Id).lSearch Database.empty h₁ w₀ =
      (bpIIILeakage W Id).lSearch Database.empty h₂ w₀ := by
    rw [hf, hf, hbp2]
  have hne : (bpIIILeakage W Id).lSearch Database.empty h₁ w₀ ≠
      (bpIIILeakage W Id).lSearch Database.empty h₂ w₀ := by
    simp [bpIIILeakage, delHist, trackHistory, histUpdateRecords, histUpdateRecordsAux,
      HistoryTrack.step, hind, hind.symm, h₁, h₂]
  exact hne hbp3

/-- A history has well-formed deletions on keyword `w` when every deletion record on `w` cancels at
least one currently active insertion of that document identifier. -/
@[expose] def WellFormedDeletions {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (hist : List (SSEOp W Id)) (w : W) : Prop :=
  ∀ prefixRecs rec suffixRecs,
    histUpdateRecords hist w = prefixRecs ++ rec :: suffixRecs →
    rec.kind = .del →
    ∃ e ∈ (prefixRecs.foldl HistoryTrack.step ⟨[], []⟩).active, e.docId = rec.docId

/-- **Well-formed deletion timestamp recovery**: on any history with well-formed deletions on `w`,
the set of update timestamps `updatesOn hist w` coincides with the timestamps appearing in
`timeDB hist w` together with both endpoints of pairs in `delHist hist w`. -/
theorem updatesOn_mem_iff_of_wellFormedDeletions {W Id : Type} [DecidableEq W] [DecidableEq Id]
    {hist : List (SSEOp W Id)} {w : W} (hwf : WellFormedDeletions hist w) (t : ℕ) :
    t ∈ updatesOn hist w ↔
      (∃ e ∈ timeDB hist w, e.timestamp = t) ∨
      (∃ p ∈ delHist hist w, p.addTime = t ∨ p.delTime = t) := by
  have hgen : ∀ (recs : List (UpdateRecord Id)),
      (∀ pre r suf, recs = pre ++ r :: suf → r.kind = .del →
        ∃ e ∈ (pre.foldl HistoryTrack.step ⟨[], []⟩).active, e.docId = r.docId) →
      (t ∈ recs.map UpdateRecord.timestamp ↔
        (∃ e ∈ (recs.foldl HistoryTrack.step ⟨[], []⟩).active, e.timestamp = t) ∨
        (∃ p ∈ (recs.foldl HistoryTrack.step ⟨[], []⟩).deletions,
          p.addTime = t ∨ p.delTime = t)) := by
    intro recs
    induction recs using List.reverseRecOn with
    | nil => simp
    | append_singleton recs r ih =>
      intro hwf'
      have hwf_pre : ∀ pre r' suf, recs = pre ++ r' :: suf → r'.kind = .del →
          ∃ e ∈ (pre.foldl HistoryTrack.step ⟨[], []⟩).active, e.docId = r'.docId := by
        intro pre r' suf hEq hk
        exact hwf' pre r' (suf ++ [r]) (by simp [hEq]) hk
      specialize ih hwf_pre
      set st := recs.foldl HistoryTrack.step ⟨[], []⟩
      simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      cases hk : r.kind with
      | add =>
        simp only [HistoryTrack.step, hk, List.mem_append, List.mem_singleton]
        constructor
        · rintro ((⟨e, he, rfl⟩ | ⟨p, hp, hpt⟩) | rfl)
          · exact Or.inl ⟨e, Or.inl he, rfl⟩
          · exact Or.inr ⟨p, hp, hpt⟩
          · exact Or.inl ⟨⟨r.timestamp, r.docId⟩, Or.inr rfl, rfl⟩
        · rintro (⟨e, he | rfl, rfl⟩ | ⟨p, hp, hpt⟩)
          · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨p, hp, hpt⟩)
      | del =>
        obtain ⟨e₀, he₀, he₀id⟩ := hwf' recs r [] rfl hk
        simp only [HistoryTrack.step, hk, List.mem_append, List.mem_filter, List.mem_map,
          beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne]
        constructor
        · rintro ((⟨e, he, rfl⟩ | ⟨p, hp, hpt⟩) | rfl)
          · by_cases hid : e.docId = r.docId
            · exact Or.inr ⟨⟨e.timestamp, r.timestamp⟩, Or.inr ⟨e, ⟨he, hid⟩, rfl⟩, Or.inl rfl⟩
            · exact Or.inl ⟨e, ⟨he, hid⟩, rfl⟩
          · exact Or.inr ⟨p, Or.inl hp, hpt⟩
          · exact Or.inr ⟨⟨e₀.timestamp, r.timestamp⟩, Or.inr ⟨e₀, ⟨he₀, he₀id⟩, rfl⟩, Or.inr rfl⟩
        · rintro (⟨e, ⟨he, _⟩, rfl⟩ | ⟨p, hp | ⟨e, ⟨he, _⟩, rfl⟩, hpt⟩)
          · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
          · exact Or.inl (Or.inr ⟨p, hp, hpt⟩)
          · rcases hpt with rfl | rfl
            · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
            · exact Or.inr rfl
  exact hgen (histUpdateRecords hist w) hwf

end Cslib.Crypto.Protocols.SSE
