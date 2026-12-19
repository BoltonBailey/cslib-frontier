/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableRO
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-!
# Observable Non-Programmable Global Random Oracle Setup (`ObservableRO`)

This module defines the authenticated, observable, non-programmable global random oracle
`ObservableRO.obsResource` (`G_oRO`), built directly on `ProgrammableRO.Position`,
`ProgrammableRO.State`, `ProgrammableRO.read`, and `GlobalPort.Stamped` so authenticated session
positions and lazy uniform sampling are shared with zero duplication.

Every `.hash sid x` query delegates to `ProgrammableRO.read sid x` and records `⟨x, v⟩` in session
`sid`'s observation log whenever `shouldLog c sid = true` (with canonical policies
`crossSessionLog` for cross-session logging and `nonFuncLog` also capturing direct corrupt-party
`GlobalPort.access` calls). Only the session functionality position `.component ⟨sid, none⟩` can
read `some (s.obsLog sid)` via `.observe`; all other callers, including corrupted parties under
`GlobalPort.access`, receive `none`.

Passive-observation erasure (`obsResource_run_hashOnly_eq_progResource`) links `ObservableRO` to
`ProgrammableRO.resource`: hash-only programs induce identical output distributions under both
global setups.

## Planned downstream consumer

This setup supports tracking issue `#18075` (Milestones 5–6): the `(fpake, G_RO)`-hybrid
PAKE-to-aPAKE and CPace/OQUAKE global-UC security reductions immediately consume
`ObservableRO.obsResource`, its access-control and log-consistency invariants, and its hash-cost
query bounds.

## Model and scope

All definitions and theorems in this module are original library infrastructure in CSLib's
statistical, call-bounded, static-corruption global-setup UC port model (`#6043`, `#11047`).
Call budgets (`Machine.IsBounded`, `OracleComp.IsCostBounded`) count external oracle calls and
private random samples only, leaving local computation unbounded.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ObservableRO.ObsRequest`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.ObsReply`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.ObsState`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.ObsState.empty`: request, reply, and joint
  cache-plus-log state for `ObservableRO`.
* `Cslib.Crypto.Protocols.UC.ObservableRO.crossSessionLog`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.nonFuncLog`: canonical illegitimate-query logging
  policies.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsObserve`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsQuery`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource`: the observable non-programmable global
  random oracle `GlobalSetup`.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROHashCost`: per-query cost charging `1` on `.hash`
  and `0` on `.observe`.
* `Cslib.Crypto.Protocols.UC.ObservableRO.HashQuery`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.HashOnlySpec`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.liftHashToObs`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.liftHashToProg`: read/hash-only query structure,
  interface, and embeddings into `ObservableRO.obsResource` and `ProgrammableRO.resource`.

## Main results

* `Cslib.Crypto.Protocols.UC.ObservableRO.obsObserve_isSome_iff`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsObserve_access`: authenticated observation access
  control.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_isBounded`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_handle_isCostBounded_observe`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_runFrom_isQueryBounded_of_hashCost`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_run_isQueryBounded_of_hashCost`: tight
  factor-`1` call-budget certificates charging `1` per `.hash` and `0` per `.observe`.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsQuery_hit`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsQuery_miss`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsQuery_map_ro`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsQuery_logged_of_shouldLog`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_preserves_cached`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_obsLog_suffix`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_obsLog_consistent`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_obsLog_length_le`: freshness,
  non-programmability, log monotonicity, log-cache soundness, and hash-only log-size bounds.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_run_hashOnly_eq_progResource`: passive
  observation erasure unifying `ObservableRO.obsResource` and `ProgrammableRO.resource`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (motivation only; exact locators not inspected).
* Restricted-observable global random-oracle query logging follows Canetti–Jain–Scafuro (2014),
  *Practical UC Security with a Global Random Oracle* (motivation only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.ObservableRO

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Probability

section Definitions

variable {Sid X : Type} {V : X → Type} {n : ℕ}

/-- Requests to the observable non-programmable global random oracle: hash `(sid, x)` in any
session, or observe the logged queries of the caller's own session functionality. -/
inductive ObsRequest (Sid X : Type) where
  | hash (sid : Sid) (x : X)
  | observe

/-- Reply type of `ObsRequest`: `.hash sid x` returns `V x`, while `.observe` returns
`some log` for an authorized session functionality and `none` for unauthorized callers. -/
@[expose] def ObsReply (Sid : Type) {X : Type} (V : X → Type) : ObsRequest Sid X → Type
  | .hash _ x => V x
  | .observe => Option (List (Sigma V))

/-- Joint state of `ObservableRO`: the lazily sampled per-session random-oracle cache (reusing
`ProgrammableRO.State`) together with a per-session log of observable queries (newest first). -/
structure ObsState (Sid : Type) {X : Type} (V : X → Type) where
  /-- Lazily sampled per-session random-oracle answers, shared with `ProgrammableRO`. -/
  ro : ProgrammableRO.State Sid V
  /-- Per-session list of logged `(x, v)` queries, newest first. -/
  obsLog : Sid → List (Sigma V)

/-- Initial empty state of `ObservableRO`: empty cache and empty observation log in every session.
-/
@[expose] def ObsState.empty : ObsState Sid V :=
  ⟨ProgrammableRO.empty, fun _ => []⟩

/-- The underlying cache of `ObsState.empty` is `ProgrammableRO.empty`. -/
@[simp, scoped grind =]
theorem ObsState.empty_ro : (ObsState.empty : ObsState Sid V).ro = ProgrammableRO.empty := rfl

/-- Every session begins with an empty observation log. -/
@[simp, scoped grind =]
theorem ObsState.empty_obsLog (sid : Sid) :
    (ObsState.empty : ObsState Sid V).obsLog sid = [] := rfl

/-- Cross-session logging policy: logs `.hash sid x` whenever the caller is `.environment`,
`.adversary`, or a component belonging to a different session `pos.sid ≠ sid`. -/
@[expose] def crossSessionLog [DecidableEq Sid] (c : Caller (Position Sid n)) (sid : Sid) : Bool :=
  match c with
  | .component pos => decide (pos.sid ≠ sid)
  | .environment | .adversary => true

/-- Strict non-functionality logging policy: logs `.hash sid x` for every caller except session
`sid`'s own unowned functionality `.component ⟨sid, none⟩`, capturing direct corrupt-party calls
routed through `GlobalPort.access`. -/
@[expose] def nonFuncLog [DecidableEq Sid] (c : Caller (Position Sid n)) (sid : Sid) : Bool :=
  match c with
  | .component ⟨i, none⟩ => decide (i ≠ sid)
  | _ => true

/-- `.environment` queries are logged under `crossSessionLog`. -/
@[simp, scoped grind =]
theorem crossSessionLog_environment [DecidableEq Sid] (sid : Sid) :
    crossSessionLog (n := n) .environment sid = true := rfl

/-- `.adversary` queries are logged under `crossSessionLog`. -/
@[simp, scoped grind =]
theorem crossSessionLog_adversary [DecidableEq Sid] (sid : Sid) :
    crossSessionLog (n := n) .adversary sid = true := rfl

/-- Same-session components are not logged under `crossSessionLog`. -/
@[simp, scoped grind =]
theorem crossSessionLog_component_same [DecidableEq Sid] (sid : Sid) (p : Option (Fin n)) :
    crossSessionLog (n := n) (.component ⟨sid, p⟩) sid = false := by
  simp [crossSessionLog]

/-- `.environment` queries are logged under `nonFuncLog`. -/
@[simp, scoped grind =]
theorem nonFuncLog_environment [DecidableEq Sid] (sid : Sid) :
    nonFuncLog (n := n) .environment sid = true := rfl

/-- `.adversary` queries are logged under `nonFuncLog`. -/
@[simp, scoped grind =]
theorem nonFuncLog_adversary [DecidableEq Sid] (sid : Sid) :
    nonFuncLog (n := n) .adversary sid = true := rfl

/-- A party position is logged under `nonFuncLog`, even for its own session. -/
@[simp, scoped grind =]
theorem nonFuncLog_component_some [DecidableEq Sid] (i sid : Sid) (p : Fin n) :
    nonFuncLog (n := n) (.component ⟨i, some p⟩) sid = true := rfl

/-- A session's own functionality is not self-logged under `nonFuncLog`. -/
@[simp, scoped grind =]
theorem nonFuncLog_component_none_same [DecidableEq Sid] (sid : Sid) :
    nonFuncLog (n := n) (.component ⟨sid, none⟩) sid = false := by
  simp [nonFuncLog]

/-- Every caller in `GlobalPort.access D Position.party C` (adversary and corrupted parties) is
logged by `nonFuncLog` for every session `sid`. -/
@[simp, scoped grind =]
theorem nonFuncLog_access [DecidableEq Sid] (D : Set (Position Sid n)) (C : Finset (Fin n))
    (c : ↥(access D Position.party C)) (sid : Sid) :
    nonFuncLog c.val sid = true := by
  rcases h : c.val with _ | _ | ⟨i, _ | p⟩
  · rfl
  · rfl
  · exact absurd (h ▸ c.property)
      (no_access_of_unowned (owner := Position.party) (i := ⟨i, none⟩) rfl D C)
  · rfl

/-- Read session `i`'s observation log if and only if the authenticated caller is the unowned
functionality position `.component ⟨i, none⟩`. -/
@[expose] def obsObserve (c : Caller (Position Sid n)) (s : ObsState Sid V) :
    Option (List (Sigma V)) :=
  match c with
  | .component ⟨i, none⟩ => some (s.obsLog i)
  | _ => none

/-- A session's functionality observes its own session's log. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_component_none (i : Sid) (s : ObsState Sid V) :
    obsObserve (.component (⟨i, none⟩ : Position Sid n)) s = some (s.obsLog i) := rfl

/-- Party positions cannot observe the query log. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_component_some (i : Sid) (p : Fin n) (s : ObsState Sid V) :
    obsObserve (.component (⟨i, some p⟩ : Position Sid n)) s = none := rfl

/-- The environment cannot observe the query log. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_environment (s : ObsState Sid V) :
    obsObserve (.environment : Caller (Position Sid n)) s = none := rfl

/-- The adversary cannot observe the query log. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_adversary (s : ObsState Sid V) :
    obsObserve (.adversary : Caller (Position Sid n)) s = none := rfl

/-- Observation succeeds if and only if the caller is a session functionality position. -/
theorem obsObserve_isSome_iff (c : Caller (Position Sid n)) (s : ObsState Sid V) :
    (obsObserve c s).isSome ↔ ∃ i, c = .component ⟨i, none⟩ := by
  rcases c with _ | _ | ⟨i, _ | p⟩ <;> simp

/-- Neither the adversary nor any corrupted party can observe the query log through
`GlobalPort.access`. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_access (D : Set (Position Sid n)) (C : Finset (Fin n))
    (c : ↥(access D Position.party C)) (s : ObsState Sid V) :
    obsObserve c.val s = none := by
  rcases h : c.val with _ | _ | ⟨i, _ | p⟩
  · rfl
  · rfl
  · exact absurd (h ▸ c.property)
      (no_access_of_unowned (owner := Position.party) (i := ⟨i, none⟩) rfl D C)
  · rfl

/-- Per-query cost charging `1` on `.hash` and `0` on `.observe` (since `.observe` draws no private
coins and appends no log entries). -/
@[expose] def obsROHashCost :
    Caller (Position Sid n) × ObsRequest Sid X → ℕ
  | (_, .hash _ _) => 1
  | (_, .observe) => 0

/-- `.hash` queries have hash-cost `1`. -/
@[simp, scoped grind =]
theorem obsROHashCost_hash (c : Caller (Position Sid n)) (sid : Sid) (x : X) :
    obsROHashCost (n := n) (c, .hash sid x) = 1 := rfl

/-- `.observe` queries have hash-cost `0`. -/
@[simp, scoped grind =]
theorem obsROHashCost_observe (c : Caller (Position Sid n)) :
    obsROHashCost (n := n) (Sid := Sid) (X := X) (c, .observe) = 0 := rfl

section StatefulOps

variable [DecidableEq Sid] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- Answer `.hash sid x` via `ProgrammableRO.read sid x` and prepend `⟨x, v⟩` to `s.obsLog sid`
whenever `shouldLog c sid = true`. -/
@[expose] noncomputable def obsQuery (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V) :
    ProbComp (V x × ObsState Sid V) :=
  (fun r =>
    let log' := if shouldLog c sid then
      Function.update s.obsLog sid (⟨x, r.1⟩ :: s.obsLog sid)
    else s.obsLog
    (r.1, ⟨r.2, log'⟩)) <$> ProgrammableRO.read sid x s.ro

/-- Canonical observable non-programmable global random oracle as an authenticated `GlobalSetup`.
-/
@[expose] noncomputable def obsResource (n : ℕ) (Sid : Type) [DecidableEq Sid]
    {X : Type} [DecidableEq X] (V : X → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
    (shouldLog : Caller (Position Sid n) → Sid → Bool) :
    GlobalSetup (Stamped (Position Sid n) (ObsReply Sid V)) := fun _ =>
  { State := ObsState Sid V
    init := pure ObsState.empty
    handle
      | (c, .hash sid x) => fun s => ProbOracleComp.sample (obsQuery shouldLog c sid x s)
      | (c, .observe) => fun s => pure (obsObserve c s, s) }

/-- The initial state of `obsResource` is `ObsState.empty`. -/
@[simp, scoped grind =, uc_norm]
theorem obsResource_init (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) :
    (obsResource n Sid V shouldLog κ).init = pure ObsState.empty := rfl

/-- Handling a `.hash` activation runs `obsQuery`. -/
@[simp, scoped grind =, uc_norm]
theorem obsResource_handle_hash (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V) :
    ((obsResource n Sid V shouldLog κ).handle (c, .hash sid x)).run s =
      ProbOracleComp.sample (obsQuery shouldLog c sid x s) := rfl

/-- Handling an `.observe` activation returns `(obsObserve c s, s)` deterministically. -/
@[simp, scoped grind =, uc_norm]
theorem obsResource_handle_observe (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (c : Caller (Position Sid n)) (s : ObsState Sid V) :
    ((obsResource n Sid V shouldLog κ).handle (c, .observe)).run s =
      pure (obsObserve c s, s) := rfl

/-- Evaluating `(obsResource ... κ).run prog` starts from `ObsState.empty`. -/
@[simp, scoped grind =, uc_norm]
theorem obsResource_eval_run (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α) :
    ((obsResource n Sid V shouldLog κ).run prog).eval =
      (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog ObsState.empty)).map
        Prod.fst :=
  Machine.eval_run_of_init_pure (obsResource n Sid V shouldLog κ) prog rfl

/-- **Passive observation**: projecting the `ProgrammableRO.State` out of `obsQuery` recovers
`ProgrammableRO.read` identically, so logging never alters hash answers or cache evolution. -/
@[simp, scoped grind =]
theorem obsQuery_map_ro (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V) :
    Prod.map id ObsState.ro <$> obsQuery shouldLog c sid x s =
      ProgrammableRO.read sid x s.ro := by
  simp only [obsQuery, Functor.map_map]
  exact id_map (ProgrammableRO.read sid x s.ro)

/-- On a cache hit `s.ro.cells sid x = some v`, `obsQuery` returns `v` deterministically without
sampling, keeping `s.ro` unchanged and logging `⟨x, v⟩` iff `shouldLog c sid = true`. -/
@[simp]
theorem obsQuery_hit (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V) (v : V x)
    (h : s.ro.cells sid x = some v) :
    obsQuery shouldLog c sid x s =
      pure (v, ⟨s.ro, if shouldLog c sid then
        Function.update s.obsLog sid (⟨x, v⟩ :: s.obsLog sid) else s.obsLog⟩) := by
  simp [obsQuery, ProgrammableRO.read_hit sid x s.ro v h]

/-- On a cache miss `s.ro.cells sid x = none`, `obsQuery` draws `v ← ProbComp.uniform (V x)`,
commits `[⟨x, v⟩]` to session `sid`, and logs `⟨x, v⟩` iff `shouldLog c sid = true`. -/
@[scoped grind =]
theorem obsQuery_miss (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V)
    (h : s.ro.cells sid x = none) :
    obsQuery shouldLog c sid x s =
      (fun v => (v, ⟨ProgrammableRO.commit sid [⟨x, v⟩] s.ro,
        if shouldLog c sid then
          Function.update s.obsLog sid (⟨x, v⟩ :: s.obsLog sid)
        else s.obsLog⟩)) <$> ProbComp.uniform (V x) := by
  simp [obsQuery, ProgrammableRO.read_miss sid x s.ro h, Functor.map_map]

/-- Characterization of every outcome `(v, s')` in the support of `(obsQuery ...).eval`. -/
theorem mem_support_obsQuery_eval {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid : Sid} {x : X} {s : ObsState Sid V}
    {v : V x} {s' : ObsState Sid V}
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support) :
    (v, s'.ro) ∈ (ProgrammableRO.read sid x s.ro).eval.support ∧
      s'.obsLog = if shouldLog c sid then
        Function.update s.obsLog sid (⟨x, v⟩ :: s.obsLog sid) else s.obsLog := by
  simp only [obsQuery, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨⟨w, ro'⟩, hw, heq⟩ := h
  cases heq
  exact ⟨hw, rfl⟩

/-- Every supported outcome `(v, s')` of `obsQuery` caches `some v` at `(sid, x)`. -/
theorem obsQuery_cells_self {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid : Sid} {x : X} {s : ObsState Sid V}
    {v : V x} {s' : ObsState Sid V}
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support) :
    s'.ro.cells sid x = some v :=
  ProgrammableRO.cells_self_of_mem_support_read_eval (mem_support_obsQuery_eval h).1

/-- Every supported outcome of `obsQuery` preserves all previously cached cells across all sessions.
-/
theorem obsQuery_preserves_cached {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid u : Sid} {x y : X} {s s' : ObsState Sid V} {v : V x}
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support)
    (hne : s.ro.cells u y ≠ none) :
    s'.ro.cells u y = s.ro.cells u y :=
  ProgrammableRO.cells_eq_of_mem_support_read_eval (mem_support_obsQuery_eval h).1 hne

/-- Querying session `sid` leaves every other session's observation log untouched. -/
theorem obsQuery_obsLog_other {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid sid' : Sid} (hne : sid' ≠ sid)
    {x : X} {s s' : ObsState Sid V} {v : V x}
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support) :
    s'.obsLog sid' = s.obsLog sid' := by
  rw [(mem_support_obsQuery_eval h).2]
  split_ifs
  · exact Function.update_of_ne hne _ _
  · rfl

/-- When `shouldLog c sid = true`, every supported outcome `(v, s')` of `obsQuery` records `⟨x, v⟩`
at the head of `s'.obsLog sid`. -/
theorem obsQuery_logged_of_shouldLog {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid : Sid} {x : X} {s s' : ObsState Sid V} {v : V x}
    (hlog : shouldLog c sid = true)
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support) :
    s'.obsLog sid = ⟨x, v⟩ :: s.obsLog sid := by
  rw [(mem_support_obsQuery_eval h).2, hlog]
  simp

/-! #### Call-budget certificates for `obsResource` -/

/-- `.observe` activations incur `0` calls for an arbitrary coin-cost function. -/
theorem obsResource_handle_isCostBounded_observe (cost : ℕ ⊕ Empty → ℕ)
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (c : Caller (Position Sid n)) (s : ObsState Sid V) :
    OracleComp.IsCostBounded cost
      (((obsResource n Sid V shouldLog κ).handle (c, .observe)).run s) 0 := by
  rw [obsResource_handle_observe]
  exact OracleComp.IsCostBounded.pure _ 0

/-- `obsResource` makes at most `1` private sample per activation (`0` on `.observe` and cache
hits, `1` on cache misses). -/
theorem obsResource_isBounded (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) :
    (obsResource n Sid V shouldLog κ).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, ?_⟩
  rintro ⟨c, ⟨sid, x⟩ | _⟩ s
  · dsimp only [obsResource, StateT.run]
    apply Machine.isQueryBounded_sample
    cases h : s.ro.cells sid x with
    | some v =>
      rw [obsQuery_hit shouldLog c sid x s v h]
      exact OracleComp.IsCostBounded.pure _ 1
    | none =>
      rw [obsQuery_miss shouldLog c sid x s h]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_uniform _)
  · exact (obsResource_handle_isCostBounded_observe (fun _ => 1) shouldLog κ c s).mono
      (Nat.zero_le 1)

/-- Tight factor-`1` coin-call bound under `Machine.runFrom` for programs bounded by `m` private
samples plus `.hash` queries (charging `0` per `.observe`). -/
theorem obsResource_runFrom_isQueryBounded_of_hashCost
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 1) (obsROHashCost (n := n) (Sid := Sid) (X := X))) prog m)
    (s : ObsState Sid V) :
    OracleComp.IsQueryBounded ((obsResource n Sid V shouldLog κ).runFrom prog s) m := by
  refine OracleComp.IsCostBounded.run_interpret (fun q st => ?_) hm s
  rcases q with k | ⟨c, ⟨sid, x⟩ | _⟩
  · change OracleComp.IsQueryBounded
      ((StateT.lift (OracleComp.query (spec := probOracleSpec OracleSpec.empty) (.inl k))).run st) 1
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact (obsResource_isBounded (n := n) (Sid := Sid) (V := V) shouldLog κ).2 (c, .hash sid x) st
  · exact obsResource_handle_isCostBounded_observe (fun _ => 1) shouldLog κ c st

/-- Tight factor-`1` coin-call bound under `Machine.run` for programs bounded by `m` private samples
plus `.hash` queries (charging `0` per `.observe`). -/
theorem obsResource_run_isQueryBounded_of_hashCost
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 1) (obsROHashCost (n := n) (Sid := Sid) (X := X))) prog m) :
    OracleComp.IsQueryBounded ((obsResource n Sid V shouldLog κ).run prog) m := by
  refine Machine.isQueryBounded_closeProgram ?_
  uc_norm [Machine.link]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (obsResource_runFrom_isQueryBounded_of_hashCost shouldLog κ prog hm ObsState.empty)

/-! #### Invariants: non-programmability, log monotonicity, log-cache soundness, and size -/

/-- Closed single-step PMF kernel of `obsResource` on `ObsState Sid V`. -/
private noncomputable def obsKernel (shouldLog : Caller (Position Sid n) → Sid → Bool) :
    (q : Caller (Position Sid n) × ObsRequest Sid X) →
      StateT (ObsState Sid V) PMF (Stamped (Position Sid n) (ObsReply Sid V) q)
  | (c, .hash sid x) => fun s => (obsQuery shouldLog c sid x s).eval
  | (c, .observe) => fun s => PMF.pure (obsObserve c s, s)

private theorem closeEval_obsResource_runFrom (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (s : ObsState Sid V) :
    Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s) =
      ProbOracleComp.runWith (obsKernel shouldLog) prog s := by
  refine (Machine.closeEval_runFrom (obsResource n Sid V shouldLog κ) prog s).trans ?_
  have hker :
      (fun q (st : ObsState Sid V) =>
        Machine.closeEval (((obsResource n Sid V shouldLog κ).handle q).run st)) =
      obsKernel shouldLog := by
    funext q st
    rcases q with ⟨c, ⟨sid, x⟩ | _⟩
    · exact Machine.closeEval_sample _
    · exact Machine.closeEval_pure _
  exact congrFun (congrFun (congrArg
    (fun h => @ProbOracleComp.runWith _ (Stamped (Position Sid n) (ObsReply Sid V))
      (ObsState Sid V) α h) hker) prog) s

/-- **Non-programmability of `ObservableRO`**: every adaptive execution preserves all previously
cached entries across every session. -/
theorem obsResource_preserves_cached (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (s : ObsState Sid V) {a : α} {s' : ObsState Sid V}
    (h : (a, s') ∈ (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s)).support) :
    ∀ u x v, s.ro.cells u x = some v → s'.ro.cells u x = some v := by
  have hrun : (a, s') ∈ (ProbOracleComp.runWith (obsKernel shouldLog) prog s).support := by
    rwa [← closeEval_obsResource_runFrom shouldLog κ prog s]
  refine ProbOracleComp.runWith_invariant (obsKernel shouldLog)
    (fun st => ∀ u x v, s.ro.cells u x = some v → st.ro.cells u x = some v)
    ?_ prog s (fun _ _ _ hv => hv) a s' hrun
  rintro ⟨c, ⟨sid, x⟩ | _⟩ st hst ans st' hstep u y v hv
  · exact (obsQuery_preserves_cached hstep (by simp [hst u y v hv])).trans (hst u y v hv)
  · have heq : st' = st := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hstep)
    exact heq ▸ hst u y v hv

/-- **Log monotonicity of `ObservableRO`**: across any adaptive execution, the initial observation
log of every session remains a suffix of the final observation log. -/
theorem obsResource_obsLog_suffix (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (s : ObsState Sid V) {a : α} {s' : ObsState Sid V}
    (h : (a, s') ∈ (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s)).support)
    (u : Sid) :
    s.obsLog u <:+ s'.obsLog u := by
  have hrun : (a, s') ∈ (ProbOracleComp.runWith (obsKernel shouldLog) prog s).support := by
    rwa [← closeEval_obsResource_runFrom shouldLog κ prog s]
  refine ProbOracleComp.runWith_invariant (obsKernel shouldLog)
    (fun st => s.obsLog u <:+ st.obsLog u)
    ?_ prog s (List.suffix_refl _) a s' hrun
  rintro ⟨c, ⟨sid, x⟩ | _⟩ st hst ans st' hstep
  · rcases eq_or_ne u sid with rfl | hne
    · rw [(mem_support_obsQuery_eval hstep).2]
      split_ifs
      · simp only [Function.update_self]
        exact hst.trans (List.suffix_cons _ _)
      · exact hst
    · rwa [obsQuery_obsLog_other hne hstep]
  · have heq : st' = st := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hstep)
    exact heq ▸ hst

/-- **Log-cache soundness of `ObservableRO`**: starting from `ObsState.empty` (or any consistent
state), every logged query-reply pair `⟨x, v⟩ ∈ s'.obsLog u` matches the live oracle cache
`s'.ro.cells u x = some v`. -/
theorem obsResource_obsLog_consistent (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (s : ObsState Sid V)
    (hs : ∀ u (e : Sigma V), e ∈ s.obsLog u → s.ro.cells u e.1 = some e.2)
    {a : α} {s' : ObsState Sid V}
    (h : (a, s') ∈ (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s)).support) :
    ∀ u (e : Sigma V), e ∈ s'.obsLog u → s'.ro.cells u e.1 = some e.2 := by
  have hrun : (a, s') ∈ (ProbOracleComp.runWith (obsKernel shouldLog) prog s).support := by
    rwa [← closeEval_obsResource_runFrom shouldLog κ prog s]
  refine ProbOracleComp.runWith_invariant (obsKernel shouldLog)
    (fun st => ∀ u (e : Sigma V), e ∈ st.obsLog u → st.ro.cells u e.1 = some e.2)
    ?_ prog s hs a s' hrun
  rintro ⟨c, ⟨sid, x⟩ | _⟩ st hst ans st' hstep u e he
  · have hlog := (mem_support_obsQuery_eval hstep).2
    rw [hlog] at he
    split_ifs at he with hcond
    · rcases eq_or_ne u sid with rfl | hne
      · simp only [Function.update_self, List.mem_cons] at he
        rcases he with rfl | he_old
        · exact obsQuery_cells_self hstep
        · exact (obsQuery_preserves_cached hstep (by simp [hst u e he_old])).trans
            (hst u e he_old)
      · rw [Function.update_of_ne hne] at he
        exact (obsQuery_preserves_cached hstep (by simp [hst u e he])).trans (hst u e he)
    · exact (obsQuery_preserves_cached hstep (by simp [hst u e he])).trans (hst u e he)
  · have heq : st' = st := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hstep)
    exact heq ▸ hst u e (heq ▸ he)

/-- Running a program making at most `b` `.hash` queries (with arbitrary private coin draws and
arbitrary `.observe` calls) grows any session's observation log by at most `b` entries. -/
theorem obsResource_obsLog_length_le (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    {b : ℕ}
    (hb : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (obsROHashCost (n := n) (Sid := Sid) (X := X))) prog b)
    (s : ObsState Sid V) {a : α} {s' : ObsState Sid V}
    (h : (a, s') ∈ (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s)).support)
    (u : Sid) :
    (s'.obsLog u).length ≤ (s.obsLog u).length + b := by
  have hrun : (a, s') ∈ (ProbOracleComp.runWith (obsKernel shouldLog) prog s).support := by
    rwa [← closeEval_obsResource_runFrom shouldLog κ prog s]
  refine ProbOracleComp.IsCostBounded.measure_runWith_le hb (obsKernel shouldLog)
    (fun st => (st.obsLog u).length) (fun q st ans st' hstep => ?_) hrun
  rcases q with ⟨c, ⟨sid, x⟩ | _⟩
  · rw [(mem_support_obsQuery_eval hstep).2, obsROHashCost_hash]
    split_ifs
    · rcases eq_or_ne u sid with rfl | hne
      · simp
      · rw [Function.update_of_ne hne]
        exact Nat.le_succ _
    · exact Nat.le_succ _
  · have heq : st' = st := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hstep)
    rw [heq, obsROHashCost_observe, Nat.add_zero]

/-! #### Passive-observation erasure unifying `ObservableRO` and `ProgrammableRO` -/

/-- Stamped read/hash-only query shared by `ObservableRO` and `ProgrammableRO`. -/
structure HashQuery (n : ℕ) (Sid X : Type) where
  /-- Authenticated caller origin. -/
  caller : Caller (Position Sid n)
  /-- Target session identifier. -/
  sid : Sid
  /-- Query input. -/
  input : X
  deriving DecidableEq

/-- Hash/read-only stamped global-RO interface mapping `q : HashQuery n Sid X` to `V q.input`. -/
abbrev HashOnlySpec (n : ℕ) (Sid : Type) {X : Type} (V : X → Type) :
    HashQuery n Sid X → Type :=
  fun q => V q.input

/-- Embed a hash-only program into `ObservableRO.obsResource`. -/
@[expose] def liftHashToObs {α : Type}
    (prog : ProbOracleComp (HashOnlySpec n Sid V) α) :
    ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α :=
  ProbOracleComp.simulate
    (fun (r : HashQuery n Sid X) => ProbOracleComp.query
      (spec := Stamped (Position Sid n) (ObsReply Sid V)) (r.caller, .hash r.sid r.input)) prog

/-- Embed a hash-only program into `ProgrammableRO.resource`. -/
@[expose] def liftHashToProg {α : Type}
    (prog : ProbOracleComp (HashOnlySpec n Sid V) α) :
    ProbOracleComp (Stamped (Position Sid n) (ProgrammableRO.Reply Sid V)) α :=
  ProbOracleComp.simulate
    (fun (r : HashQuery n Sid X) => ProbOracleComp.query
      (spec := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
      (r.caller, .read r.sid r.input))
    prog

private theorem closeEval_runFrom_simulate {Q Q' : Type} {S : Q → Type} {S' : Q' → Type}
    {α : Type} (M : Machine OracleSpec.empty S')
    (sim : (q : Q) → ProbOracleComp S' (S q))
    (ker : (q : Q) → StateT M.State PMF (S q))
    (hker : ∀ q s, ProbOracleComp.runWith
        (fun q' st => Machine.closeEval ((M.handle q').run st)) (sim q) s = ker q s)
    (prog : ProbOracleComp S α) (s : M.State) :
    Machine.closeEval (M.runFrom (ProbOracleComp.simulate sim prog) s) =
      ProbOracleComp.runWith ker prog s := by
  rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_simulate]
  congr 1
  funext q st
  exact hker q st

/-- **Passive-observation erasure (`ObservableRO` ↔ `ProgrammableRO`)**: any hash-only program
induces the exact same output distribution whether run against `obsResource` or against
`ProgrammableRO.resource`. -/
theorem obsResource_run_hashOnly_eq_progResource
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (HashOnlySpec n Sid V) α) :
    ((obsResource n Sid V shouldLog κ).run (liftHashToObs prog)).eval =
      ((ProgrammableRO.resource n Sid V κ).run (liftHashToProg prog)).eval := by
  have hobs := closeEval_runFrom_simulate (obsResource n Sid V shouldLog κ)
    (fun r : HashQuery n Sid X => ProbOracleComp.query
      (spec := Stamped (Position Sid n) (ObsReply Sid V)) (r.caller, .hash r.sid r.input))
    (fun (r : HashQuery n Sid X) (s : ObsState Sid V) =>
      (obsQuery shouldLog r.caller r.sid r.input s).eval)
    (fun r s => (ProbOracleComp.runWith_query _ (r.caller, ObsRequest.hash r.sid r.input) s).trans
      (Machine.closeEval_sample _))
    prog ObsState.empty
  have hprog := closeEval_runFrom_simulate (ProgrammableRO.resource n Sid V κ)
    (fun r : HashQuery n Sid X => ProbOracleComp.query
      (spec := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
      (r.caller, .read r.sid r.input))
    (fun (r : HashQuery n Sid X) (s : ProgrammableRO.State Sid V) =>
      (ProgrammableRO.read r.sid r.input s).eval)
    (fun r s =>
      (ProbOracleComp.runWith_query _ (r.caller, ProgrammableRO.Request.read r.sid r.input) s).trans
        (Machine.closeEval_sample _))
    prog ProgrammableRO.empty
  have hmap := ProbOracleComp.runWith_map_state
    (fun (r : HashQuery n Sid X) (s : ObsState Sid V) =>
      (obsQuery shouldLog r.caller r.sid r.input s).eval)
    (fun (r : HashQuery n Sid X) (s : ProgrammableRO.State Sid V) =>
      (ProgrammableRO.read r.sid r.input s).eval)
    ObsState.ro
    (fun r s => by
      change ((obsQuery shouldLog r.caller r.sid r.input s).eval).map (Prod.map id ObsState.ro) =
        (ProgrammableRO.read r.sid r.input s.ro).eval
      rw [← ProbComp.eval_map, obsQuery_map_ro])
    prog ObsState.empty
  have hfst := congrArg (PMF.map Prod.fst) hmap
  simp only [PMF.map_comp, Function.comp_def, ObsState.empty_ro] at hfst
  exact (obsResource_eval_run shouldLog κ _).trans <|
    (congrArg (PMF.map Prod.fst) hobs).trans <|
      hfst.trans <|
        (congrArg (PMF.map Prod.fst) hprog).symm.trans
          (ProgrammableRO.resource_eval_run κ _).symm

end StatefulOps

end Definitions

end Cslib.Crypto.Protocols.UC.ObservableRO
