/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage
public import CslibFrontier.Crypto.Protocols.UC.DistributedProtocol
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Per-party write-once activation histories for `DistributedProtocol`

Connects `CslibFrontier.Crypto.Protocols.UC.DistributedProtocol` (per-party state isolation and
independent `initParty` samplers) to `CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage`
(`AdaptiveProtocol.withWriteOnce`, `WriteOnceState`, `PartyActivationRecord`, `recordCoins`),
closing the open per-party activation-history gap of #8377 item 6.

In `UC.DistributedProtocol`, `DistributedProtocol.toAdaptive` reuses
`AdaptiveProtocol.recordSnapshot` unchanged, so `.nonErasing` corruption reports append a snapshot
for every party after every global inner activation (including other parties' activations and
`.net` queries). Conversely, `AdaptiveProtocol.withWriteOnce` in `UC.AdaptiveStorage` tracks
per-party activation tapes `tapes i`, but cannot attribute monolithic `(P.machine κ).init` coin
draws to individual parties and still sets `memory := .nonErasing` on the outer `adaptiveRouter`,
populating `CorruptionReport.history` with global snapshots.

This module resolves both gaps for any `DistributedProtocol`:

1. **Per-party initialization coin logging (`recordInitCoins`, `withInitRecord`):**
   Each party `i`'s independent initializer `P.initParty κ i` is instrumented via `recordCoins` to
   record an immutable `PartyInitRecord` (`initState` and `initCoins`) inside `InitLoggedState`.
2. **Per-party write-once adaptive compilation (`DistributedProtocol.toWriteOnceAdaptive`):**
   Composes `P.withInitRecord` with `AdaptiveProtocol.withWriteOnce` for its machine, `onCorrupt`,
   and activation `tape`, while setting `memory := .erasing` so `CorruptionReport.history` is
   always `none` (eliminating global `recordSnapshot` leakage). Under `.nonErasing`, corrupting
   party `i` exposes `{ current, initRecord := some _, tape := some (s.tapes i) }`; under
   `.erasing`, `initRecord` and `tape` are both `none`.

## Scope

Original UC library infrastructure in the statistical, call-bounded, fixed-`n`-party static and
adaptive port model (`UC.DistributedProtocol`, `UC.Adaptive`, `UC.AdaptiveStorage`; #8377).
Budgets count oracle calls and private `ProbComp.unifFin` draws (`IsBounded`, `PolyBounded`), not
Turing-machine or Word-RAM running times. Both honest party inputs (`.inl (.party i x)`) and
adversary-driven inputs to already-corrupted parties (`.inr (.party i x)`) append to `tapes i`;
`NetState` remains shared across `onInput` and `onNet`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.recordInitCoins`: `ProbComp` coin-logging wrapper reusing
  `recordCoins`.
* `Cslib.Crypto.Protocols.UC.PartyInitRecord`, `InitLoggedState`,
  `DistributedProtocol.withInitRecord`: immutable per-party initialization state and coin record.
* `Cslib.Crypto.Protocols.UC.DistributedWriteOnceView`,
  `DistributedProtocol.toWriteOnceAdaptive`: per-party write-once adaptive compiler eliminating
  global `recordSnapshot` leakage.
* `Cslib.Crypto.Protocols.UC.projectDistributedWriteOnceNetR`,
  `dropDistributedWriteOnceNetR`, `liftDistributedWriteOnceErasingNetR`: network-reply adapters
  projecting, erasing, and lifting `DistributedWriteOnceView` corruption reports.

## Main results

* `Cslib.Crypto.Protocols.UC.recordInitCoins_bind`, `fst_map_recordInitCoins`,
  `isQueryBounded_recordInitCoins`, `DistributedProtocol.withInitRecord_polyBounded`: sequencing,
  distribution preservation, and zero-overhead call-budget preservation for `initParty` logging.
* `Cslib.Crypto.Protocols.UC.DistributedProtocol.toWriteOnceAdaptive_isBounded`,
  `DistributedProtocol.toWriteOnceAdaptive_polyBounded`,
  `DistributedProtocol.mem_support_toWriteOnceAdaptive_init_iff`: tight heterogeneous and
  polynomial call-budget propagation and independent per-party initial-support characterization.
* `Cslib.Crypto.Protocols.UC.DistributedProtocol.mem_support_toWriteOnceAdaptive_handle_input`,
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.mem_support_toWriteOnceAdaptive_handle_net`,
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.adaptiveRouter_toWriteOnceAdaptive_monotone`,
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.adaptiveRouter_toWriteOnceAdaptive_party_eq`:
  per-party write-once tape prefix monotonicity, `initRecord` immutability, and exact
  `CorruptionReport` non-leakage for unactivated honest parties across other parties' activations
  and network queries.
* `Cslib.Crypto.Protocols.UC.adaptiveExec_toWriteOnceAdaptive_project`,
  `adaptiveExec_toWriteOnceAdaptive_erasing`, `adaptiveExec_toWriteOnceAdaptive_erasing_eq`,
  `DistributedProtocol.exec_toWriteOnceAdaptive_toStatic`,
  `DistributedProtocol.exec_toWriteOnceAdaptive_toStatic_of_onCorrupt_eq`,
  `AdaptiveEmulatesWithin.of_distributedWriteOnce`, `AdaptiveEmulates.of_distributedWriteOnce`,
  `AdaptiveEmulatesWithin.toWriteOnceAdaptive_erasing_iff`,
  `AdaptiveEmulates.toWriteOnceAdaptive_erasing_iff`: adaptive and static execution equivalence
  and emulation transfer between write-once and erasing/base distributed protocols.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Machine (closeEval mem_support_closeEval_pure mem_support_closeEval_bind)
open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {NetQ₂ NetR₂ View₂ : Type}

/-! ### 1. Per-party initialization coin logging -/

/-- Execute a `ProbComp` sampler while logging every `ProbComp.unifFin` draw in oldest-first
order, reusing `AdaptiveStorage.recordCoins`. -/
@[expose] def recordInitCoins {α : Type} (p : ProbComp α) :
    ProbComp (α × OracleComp.Transcript unifSpec) :=
  Machine.closeProgram (recordCoins (ProbOracleComp.sample p))

@[simp] theorem recordInitCoins_pure {α : Type} (a : α) :
    recordInitCoins (pure a) = pure (a, []) := rfl

@[simp] theorem recordInitCoins_unifFin (k : ℕ) :
    recordInitCoins (ProbComp.unifFin k) =
      (fun r => (r, [⟨k, r⟩])) <$> ProbComp.unifFin k := by
  dsimp only [recordInitCoins, recordCoins]
  rw [recordCoinsFrom_sample_unifFin, Machine.closeProgram_map, Machine.closeProgram_sample]
  rfl

private theorem recordCoinsFrom_append {α : Type} (t₁ t₂ : OracleComp.Transcript unifSpec)
    (program : ProbOracleComp OracleSpec.empty α) :
    recordCoinsFrom (t₁ ++ t₂) program =
      (fun (a, cs) => (a, t₁ ++ cs)) <$> recordCoinsFrom t₂ program := by
  induction program using OracleComp.induction generalizing t₂ with
  | pure a => simp only [recordCoinsFrom_pure, map_pure]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, recordCoinsFrom_bind, recordCoinsFrom_bind, map_bind]
    rcases q with k | q
    · have hq₁ : recordCoinsFrom (t₁ ++ t₂) (OracleComp.query (Sum.inl k)) =
          (fun r => (r, (t₁ ++ t₂) ++ [⟨k, r⟩])) <$> ProbOracleComp.sample (ProbComp.unifFin k) :=
        recordCoinsFrom_sample_unifFin (t₁ ++ t₂) k
      have hq₂ : recordCoinsFrom t₂ (OracleComp.query (Sum.inl k)) =
          (fun r => (r, t₂ ++ [⟨k, r⟩])) <$> ProbOracleComp.sample (ProbComp.unifFin k) :=
        recordCoinsFrom_sample_unifFin t₂ k
      rw [hq₁, hq₂, bind_map_left, bind_map_left]
      refine bind_congr fun r => ?_
      rw [List.append_assoc]
      exact ih r (t₂ ++ [⟨k, r⟩])
    · exact q.elim

/-- Sequencing `recordInitCoins` over a bind concatenates the coin transcripts in execution
order. -/
theorem recordInitCoins_bind {α β : Type} (p : ProbComp α) (next : α → ProbComp β) :
    recordInitCoins (p >>= next) = do
      let (a, c₁) ← recordInitCoins p
      let (b, c₂) ← recordInitCoins (next a)
      return (b, c₁ ++ c₂) := by
  dsimp only [recordInitCoins, recordCoins]
  rw [ProbOracleComp.sample_bind, recordCoinsFrom_bind, Machine.closeProgram_bind]
  refine bind_congr fun ⟨a, c₁⟩ => ?_
  have h := recordCoinsFrom_append c₁ [] (ProbOracleComp.sample (next a))
  rw [List.append_nil] at h
  rw [h, Machine.closeProgram_map, map_eq_pure_bind]

/-- Forgetting the recorded coin transcript from `recordInitCoins` recovers the original sampler
identically. -/
theorem fst_map_recordInitCoins {α : Type} (p : ProbComp α) :
    Prod.fst <$> recordInitCoins p = p := by
  rw [recordInitCoins, ← Machine.closeProgram_map, fst_map_recordCoins,
    Machine.closeProgram_sample]

/-- `recordInitCoins` preserves query budgets with zero overhead. -/
theorem isQueryBounded_recordInitCoins {α : Type} {p : ProbComp α} {m : ℕ}
    (h : p.IsQueryBounded m) : (recordInitCoins p).IsQueryBounded m :=
  Machine.isQueryBounded_closeProgram
    (isQueryBounded_recordCoins (Machine.isQueryBounded_sample h))

/-- Immutable per-party initialization record captured from `DistributedProtocol.initParty`: the
initial local state and the oldest-first `ProbComp.unifFin` draws consumed while sampling it. -/
structure PartyInitRecord (PartyState : Type) : Type where
  /-- Initial local state returned by `initParty`. -/
  initState : PartyState
  /-- Oldest-first list of `ProbComp.unifFin` draws consumed by `initParty`. -/
  initCoins : OracleComp.Transcript unifSpec
  deriving DecidableEq, Repr

/-- Per-party local state pairing a party's mutable state with its immutable `PartyInitRecord`. -/
structure InitLoggedState (PartyState : Type) : Type where
  /-- Current mutable local state of the party. -/
  state : PartyState
  /-- Immutable record of `initParty`'s output state and random draws. -/
  initRecord : PartyInitRecord PartyState
  deriving DecidableEq, Repr

namespace DistributedProtocol

/-- Instrument a `DistributedProtocol` so each party `i` independently records its `initParty`
state and `ProbComp.unifFin` draws in `InitLoggedState.initRecord`, while leaving all party
transitions, network transitions, and `onCorrupt` behavior on `.state` unchanged. -/
@[expose] def withInitRecord (P : DistributedProtocol n In Out NetQ NetR) :
    DistributedProtocol n In Out NetQ NetR where
  PartyState := InitLoggedState P.PartyState
  NetState := P.NetState
  initParty κ i := do
    let (ps, coins) ← recordInitCoins (P.initParty κ i)
    return { state := ps, initRecord := { initState := ps, initCoins := coins } }
  initNet κ := P.initNet κ
  onInput κ i x := fun (ps, ns) => do
    let (out, (ps', ns')) ← (P.onInput κ i x).run (ps.state, ns)
    return (out, ({ ps with state := ps' }, ns'))
  onNet κ q := P.onNet κ q
  onCorrupt κ i ps := { ps with state := P.onCorrupt κ i ps.state }

/-- Instrumenting `initParty` via `withInitRecord` preserves polynomial call budgets with zero
overhead. -/
theorem withInitRecord_polyBounded {P : DistributedProtocol n In Out NetQ NetR}
    {pInitP pInitN pIn pNet : Polynomial ℕ}
    (h : P.PolyBounded pInitP pInitN pIn pNet) :
    P.withInitRecord.PolyBounded pInitP pInitN pIn pNet where
  initParty κ i :=
    (isQueryBounded_recordInitCoins (h.initParty κ i)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  initNet κ := h.initNet κ
  onInput κ i x ps ns :=
    (h.onInput κ i x ps.state ns).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  onNet κ q ns := h.onNet κ q ns

end DistributedProtocol

/-! ### 2. Per-party write-once adaptive compilation, budgets, and initialization -/

/-- Per-party write-once view exposed on corrupting party `i` under
`DistributedProtocol.toWriteOnceAdaptive`: combines party `i`'s current local state with its
immutable `initParty` record and per-party activation tape (`some` iff `.nonErasing`). -/
structure DistributedWriteOnceView (In Out PartyState : Type) : Type where
  /-- Party's current local state at corruption time. -/
  current : PartyState
  /-- Immutable `initParty` state and coin transcript (`some` iff `.nonErasing`). -/
  initRecord : Option (PartyInitRecord PartyState)
  /-- Strictly per-party append-only activation and coin tape (`some` iff `.nonErasing`). -/
  tape : Option (List (PartyActivationRecord In Out PartyState))
  deriving DecidableEq, Repr

namespace DistributedProtocol

/-- Compile a `DistributedProtocol` into an `AdaptiveProtocol` with per-party write-once
initialization and activation histories.

Reuses `AdaptiveProtocol.withWriteOnce` directly for the machine state (`WriteOnceState`),
activation coin logging (`recordCoins`), `onCorrupt`, and per-party activation `tape`, while
setting `memory := .erasing` so `adaptiveRouter`'s global `recordSnapshot` trace is never exposed
in `CorruptionReport.history`. Under `.nonErasing`, corrupting party `i` exposes its current local
state alongside its immutable `initRecord` and strictly per-party `tape`; under `.erasing`, both
`initRecord` and `tape` are `none`. -/
@[expose] def toWriteOnceAdaptive (P : DistributedProtocol n In Out NetQ NetR)
    (mem : PartyMemory := .nonErasing) :
    AdaptiveProtocol n In Out NetQ NetR (DistributedWriteOnceView In Out P.PartyState) :=
  let base : AdaptiveProtocol n In Out NetQ NetR P.PartyState :=
    { machine := P.withInitRecord.toMachine
      view := fun _ i s => (s.parties i).state
      onCorrupt := (P.withInitRecord.toAdaptive .erasing).onCorrupt
      memory := .erasing }
  let wo := base.withWriteOnce mem
  { machine := wo.machine
    view := fun κ i s =>
      { current := (s.inner.parties i).state
        initRecord := if mem = .nonErasing then some (s.inner.parties i).initRecord else none
        tape := (wo.view κ i s).tape }
    onCorrupt := wo.onCorrupt
    memory := .erasing }

/-- Global `adaptiveRouter` snapshot history is always omitted (`none`) by `toWriteOnceAdaptive`,
avoiding cross-party activation-count leakage. -/
@[simp] theorem toWriteOnceAdaptive_corruptionReport_history
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory) (κ : ℕ) (i : Fin n)
    (s : AdaptiveRouterState
      (WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
        In Out P.PartyState n)
      (DistributedWriteOnceView In Out P.PartyState) n) :
    ((P.toWriteOnceAdaptive mem).corruptionReport κ i s).history = none := rfl

/-- The `current` field of a `toWriteOnceAdaptive` corruption report exposes party `i`'s local
state and, under `.nonErasing`, its `initRecord` and per-party `tape`. -/
@[simp] theorem toWriteOnceAdaptive_corruptionReport_current
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory) (κ : ℕ) (i : Fin n)
    (s : AdaptiveRouterState
      (WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
        In Out P.PartyState n)
      (DistributedWriteOnceView In Out P.PartyState) n) :
    ((P.toWriteOnceAdaptive mem).corruptionReport κ i s).current =
      { current := (s.inner.inner.parties i).state
        initRecord :=
          if mem = .nonErasing then some (s.inner.inner.parties i).initRecord else none
        tape := if mem = .nonErasing then some (s.inner.tapes i) else none } := rfl

/-- Tight heterogeneous call-budget bound for `(P.toWriteOnceAdaptive mem).machine κ`: separates
per-party initialization cost `(∑ i, bInitP i) + bInitN` from per-activation cost `max bIn bNet`,
with zero overhead from coin-tape logging (including `n = 0` and zero-budget boundary cases). -/
theorem toWriteOnceAdaptive_isBounded (P : DistributedProtocol n In Out NetQ NetR)
    (mem : PartyMemory) {κ bInitN bIn bNet : ℕ} {bInitP : Fin n → ℕ}
    (hInitP : ∀ i, (P.initParty κ i).IsQueryBounded (bInitP i))
    (hInitN : (P.initNet κ).IsQueryBounded bInitN)
    (hIn : ∀ i x ps ns, ((P.onInput κ i x).run (ps, ns)).IsQueryBounded bIn)
    (hNet : ∀ q ns, ((P.onNet κ q).run ns).IsQueryBounded bNet) :
    ((P.toWriteOnceAdaptive mem).machine κ).IsBounded
      (max ((∑ i : Fin n, bInitP i) + bInitN) (max bIn bNet)) := by
  refine ⟨?_, fun q s => ?_⟩
  · dsimp only [toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce, withInitRecord, toMachine]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    refine ((OracleComp.isCostBounded_pi_sum fun i =>
        (isQueryBounded_recordInitCoins (hInitP i)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
      hInitN.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by
        simp only [add_zero]
        omega)
  · rcases q with ⟨i, x⟩ | q
    · dsimp only [toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce, withInitRecord, toMachine,
        StateT.run]
      refine (isQueryBounded_recordCoins ((Machine.isQueryBounded_sample
          ((hIn i x (s.inner.parties i).state s.inner.net).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0)).bind (fun _ =>
        OracleComp.IsCostBounded.pure _ 0) |>.mono (by omega)
    · dsimp only [toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce, withInitRecord, toMachine,
        StateT.run]
      refine ((Machine.isQueryBounded_sample (hNet q s.inner.net)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).bind (fun _ =>
        OracleComp.IsCostBounded.pure _ 0) |>.mono (by omega)

/-- Polynomial call budgets of a `DistributedProtocol` propagate to `P.toWriteOnceAdaptive mem`
with the exact same bound as `DistributedProtocol.toAdaptive_polyBounded`. -/
theorem toWriteOnceAdaptive_polyBounded {P : DistributedProtocol n In Out NetQ NetR}
    {pInitP pInitN pIn pNet : Polynomial ℕ}
    (h : P.PolyBounded pInitP pInitN pIn pNet) (mem : PartyMemory := .nonErasing) :
    (P.toWriteOnceAdaptive mem).PolyBounded (Polynomial.C n * pInitP + pInitN + pIn + pNet) :=
  fun κ => (P.toWriteOnceAdaptive_isBounded mem (h.initParty κ) (h.initNet κ)
    (h.onInput κ) (h.onNet κ)).mono (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega)

/-- Exact support characterization of `((P.toWriteOnceAdaptive mem).machine κ).init`: each party
`i` independently samples `(state, initCoins)` from `recordInitCoins (P.initParty κ i)` with
`initRecord.initState = state`, `net` comes from `P.initNet κ`, and all activation tapes start
empty. -/
theorem mem_support_toWriteOnceAdaptive_init_iff (P : DistributedProtocol n In Out NetQ NetR)
    (mem : PartyMemory) (κ : ℕ)
    (s : WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
      In Out P.PartyState n) :
    s ∈ (ProbComp.eval ((P.toWriteOnceAdaptive mem).machine κ).init).support ↔
      (∀ i, ((s.inner.parties i).state, (s.inner.parties i).initRecord.initCoins) ∈
          (ProbComp.eval (recordInitCoins (P.initParty κ i))).support ∧
        (s.inner.parties i).initRecord.initState = (s.inner.parties i).state) ∧
      s.inner.net ∈ (ProbComp.eval (P.initNet κ)).support ∧
      s.tapes = fun _ => [] := by
  let initInner : ProbComp (DistributedState n (InitLoggedState P.PartyState) P.NetState) :=
    (P.withInitRecord.toMachine κ).init
  change s ∈ (ProbComp.eval
      ((fun s₀ => WriteOnceState.mk s₀ (fun _ => [])) <$> initInner)).support ↔ _
  rw [ProbComp.eval_map, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hd' := (P.withInitRecord.mem_support_init_iff κ d).mp hd
    refine ⟨fun i => ?_, hd'.2, rfl⟩
    have hi : d.parties i ∈ (ProbComp.eval (do
        let (ps, coins) ← recordInitCoins (P.initParty κ i)
        return InitLoggedState.mk ps { initState := ps, initCoins := coins })).support := hd'.1 i
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hi
    obtain ⟨⟨ps, coins⟩, hpc, heq⟩ := hi
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at heq
    dsimp only
    rw [heq]
    exact ⟨hpc, rfl⟩
  · rintro ⟨hparties, hnet, htapes⟩
    refine ⟨s.inner, ?_, ?_⟩
    · refine (P.withInitRecord.mem_support_init_iff κ s.inner).mpr ⟨fun i => ?_, hnet⟩
      change s.inner.parties i ∈ (ProbComp.eval (do
        let (ps, coins) ← recordInitCoins (P.initParty κ i)
        return InitLoggedState.mk ps { initState := ps, initCoins := coins })).support
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
      refine ⟨((s.inner.parties i).state, (s.inner.parties i).initRecord.initCoins),
        (hparties i).1, ?_⟩
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff]
      rcases hpi : s.inner.parties i with ⟨st, ⟨ist, ic⟩⟩
      have hist : ist = st := by simpa only [hpi] using (hparties i).2
      subst hist
      rfl
    · cases s
      dsimp only at htapes
      subst htapes
      rfl

/-! ### 3. Write-once monotonicity, per-party isolation, and corruption-report non-leakage -/

private theorem mem_support_closeEval_of_recordCoins {α : Type}
    {p : ProbOracleComp OracleSpec.empty α} {a : α} {coins : OracleComp.Transcript unifSpec}
    (h : (a, coins) ∈ (closeEval (recordCoins p)).support) : a ∈ (closeEval p).support := by
  rw [← fst_map_recordCoins p, Machine.closeEval_map, PMF.mem_support_map_iff]
  exact ⟨(a, coins), h, rfl⟩

/-- Single party-`i` activation `.inl (i, x)` on `P.toWriteOnceAdaptive mem`: extends only party
`i`'s write-once tape by one record `{ input := x, output := out, postView := (s'.inner.parties
i).state, .. }`, preserves all other parties' states and tapes, and keeps every party's
`initRecord` immutable. -/
theorem mem_support_toWriteOnceAdaptive_handle_input
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory) (κ : ℕ)
    (i : Fin n) (x : In)
    (s : WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
      In Out P.PartyState n)
    {out : Option Out}
    {s' : WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
      In Out P.PartyState n}
    (hs : (out, s') ∈
      (closeEval ((((P.toWriteOnceAdaptive mem).machine κ).handle (.inl (i, x))).run s)).support) :
    s.TapePrefix s' ∧
      (∃ r, s'.tapes i = s.tapes i ++ [r] ∧ r.input = x ∧ r.output = out ∧
        r.postView = (s'.inner.parties i).state) ∧
      (∀ j, j ≠ i → s'.tapes j = s.tapes j ∧ s'.inner.parties j = s.inner.parties j) ∧
      ∀ j, (s'.inner.parties j).initRecord = (s.inner.parties j).initRecord := by
  change (out, s') ∈ (closeEval (recordCoins (((P.withInitRecord.toMachine κ).handle
    (.inl (i, x))).run s.inner) >>= fun (res, coins) =>
      let rec_ : PartyActivationRecord In Out P.PartyState :=
        { input := x, output := res.1, coins := coins, postView := (res.2.parties i).state }
      pure (res.1, { s with
        inner := res.2
        tapes := fun j => if j = i then s.tapes i ++ [rec_] else s.tapes j }))).support at hs
  rw [mem_support_closeEval_bind] at hs
  obtain ⟨⟨⟨out₀, d'⟩, coins⟩, hrec, hs'⟩ := hs
  rw [mem_support_closeEval_pure] at hs'
  rcases hs' with ⟨rfl, rfl⟩
  have hstep : (out₀, d') ∈ (closeEval (ProbOracleComp.sample ((P.onInput κ i x).run
      ((s.inner.parties i).state, s.inner.net) >>= fun (out₂, (st', ns₂)) =>
        pure (out₂, (InitLoggedState.mk st' (s.inner.parties i).initRecord, ns₂))) >>=
      fun (out₁, (ps', ns')) =>
        pure (out₁, { parties := Function.update s.inner.parties i ps', net := ns' }))).support :=
    mem_support_closeEval_of_recordCoins hrec
  rw [mem_support_closeEval_bind] at hstep
  obtain ⟨⟨out₁, ps', ns'⟩, hrun, hd'⟩ := hstep
  rw [mem_support_closeEval_pure] at hd'
  rcases hd' with ⟨rfl, rfl⟩
  rw [Machine.closeEval_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hrun
  obtain ⟨⟨out₂, st', ns₂⟩, _, hps'⟩ := hrun
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps'
  rcases hps' with ⟨rfl, rfl, rfl⟩
  refine ⟨fun j => ?_, ⟨_, ite_eq_left rfl, rfl, rfl, rfl⟩,
    fun j hj => ⟨ite_eq_right hj, Function.update_of_ne hj _ s.inner.parties⟩, fun j => ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte, List.prefix_append]
    · simp only [hj, ↓reduceIte, List.prefix_refl]
  · by_cases hj : j = i
    · subst hj
      have hupd := congrArg InitLoggedState.initRecord
        (Function.update_self j (InitLoggedState.mk st' (s.inner.parties j).initRecord)
          s.inner.parties)
      exact hupd
    · exact congrArg InitLoggedState.initRecord (Function.update_of_ne hj _ s.inner.parties)

/-- Every `.inr q` network activation on `P.toWriteOnceAdaptive mem` leaves every party's local
state, `initRecord`, and write-once activation tape completely unchanged. -/
theorem mem_support_toWriteOnceAdaptive_handle_net
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory) (κ : ℕ) (q : NetQ)
    (s : WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
      In Out P.PartyState n)
    {r : NetR}
    {s' : WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
      In Out P.PartyState n}
    (hs : (r, s') ∈
      (closeEval ((((P.toWriteOnceAdaptive mem).machine κ).handle (.inr q)).run s)).support) :
    s'.tapes = s.tapes ∧ s'.inner.parties = s.inner.parties := by
  change (r, s') ∈ (closeEval ((((P.withInitRecord.toMachine κ).handle (.inr q)).run s.inner) >>=
    fun res => pure (res.1, { s with inner := res.2 }))).support at hs
  rw [mem_support_closeEval_bind] at hs
  obtain ⟨⟨r₀, d'⟩, hd, hs'⟩ := hs
  rw [mem_support_closeEval_pure] at hs'
  rcases hs' with ⟨rfl, rfl⟩
  exact ⟨rfl, P.withInitRecord.mem_support_closeEval_handle_net κ q s.inner hd⟩

/-- Across any execution of `adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀`, every party's
write-once tape evolves monotonically (`TapePrefix`), every party's `initRecord` (both `initState`
and `initCoins`) stays immutable, and the corrupted set can only grow. -/
theorem adaptiveRouter_toWriteOnceAdaptive_monotone
    (mode : CorruptionMode) (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory)
    (κ : ℕ) (C₀ : Finset (Fin n)) {α : Type}
    (prog : ProbOracleComp
      (adaptiveProtocolSpec n In Out NetQ NetR (DistributedWriteOnceView In Out P.PartyState)) α)
    (rs : AdaptiveRouterState
      (WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
        In Out P.PartyState n)
      (DistributedWriteOnceView In Out P.PartyState) n)
    {a : α}
    {rs' : AdaptiveRouterState
      (WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
        In Out P.PartyState n)
      (DistributedWriteOnceView In Out P.PartyState) n}
    (hx : (a, rs') ∈ (closeEval
      ((adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀).runFrom prog rs)).support) :
    rs.inner.TapePrefix rs'.inner ∧
      (∀ j, (rs'.inner.inner.parties j).initRecord = (rs.inner.inner.parties j).initRecord) ∧
      rs.corrupted ⊆ rs'.corrupted := by
  refine Machine.mem_support_closeEval_runFrom_invariant
    (adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀)
    (fun _ => True)
    (fun s₁ s₂ => s₁.inner.TapePrefix s₂.inner ∧
      (∀ j, (s₂.inner.inner.parties j).initRecord = (s₁.inner.inner.parties j).initRecord) ∧
      s₁.corrupted ⊆ s₂.corrupted)
    (fun s₀ => ⟨WriteOnceState.TapePrefix.refl s₀.inner, fun _ => rfl, Finset.Subset.rfl⟩)
    (fun h₁₂ h₂₃ => ⟨h₁₂.1.trans h₂₃.1, fun j => (h₂₃.2.1 j).trans (h₁₂.2.1 j),
      h₁₂.2.2.trans h₂₃.2.2⟩)
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) rs hx
    fun q st {y} _ hy => ?_
  dsimp only [adaptiveRouter, StateT.run] at hy
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy
    · exact (mem_support_closeEval_pure.mp hy) ▸ ⟨.refl _, fun _ => rfl, Finset.Subset.rfl⟩
    · obtain ⟨⟨_, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
      have h := P.mem_support_toWriteOnceAdaptive_handle_input mem κ i x st.inner hs'
      exact (mem_support_closeEval_pure.mp hy') ▸ ⟨h.1, h.2.2.2, Finset.Subset.rfl⟩
  · exact (mem_support_closeEval_pure.mp hy) ▸ ⟨.refl _, fun _ => rfl, Finset.Subset.rfl⟩
  · by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy
    · obtain ⟨⟨_, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
      have h := P.mem_support_toWriteOnceAdaptive_handle_input mem κ i x st.inner hs'
      exact (mem_support_closeEval_pure.mp hy') ▸ ⟨h.1, h.2.2.2, Finset.Subset.rfl⟩
    · exact (mem_support_closeEval_pure.mp hy) ▸ ⟨.refl _, fun _ => rfl, Finset.Subset.rfl⟩
  · cases mode
    · by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy <;>
        exact (mem_support_closeEval_pure.mp hy) ▸ ⟨.refl _, fun _ => rfl, Finset.Subset.rfl⟩
    · obtain rfl := mem_support_closeEval_pure.mp hy
      by_cases hi : i ∈ st.corrupted
      · simp only [hi, ↓reduceIte]
        exact ⟨.refl _, fun _ => trivial, Finset.Subset.rfl⟩
      · simp only [hi, ↓reduceIte]
        refine ⟨.refl _, fun j => ?_, Finset.subset_insert _ _⟩
        by_cases hj : j = i
        · subst hj
          simp only [toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce, toAdaptive,
            withInitRecord, Function.update_self]
        · simp only [toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce, toAdaptive,
            withInitRecord, Function.update_of_ne hj]
  · obtain ⟨⟨_, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
    have h := P.mem_support_toWriteOnceAdaptive_handle_net mem κ nq st.inner hs'
    obtain rfl := mem_support_closeEval_pure.mp hy'
    exact ⟨fun j => by
        dsimp only [AdaptiveProtocol.recordSnapshot]
        rw [h.1],
      fun j => congrArg (fun f => (f j).initRecord) h.2, Finset.Subset.rfl⟩

/-- End-to-end per-party isolation and corruption-report non-leakage under `toWriteOnceAdaptive`:
for any initially uncorrupted party `j ∉ rs.corrupted` and any program `prog` that neither
activates `j` on the environment party port nor corrupts `j`, `j` remains uncorrupted, its local
state, `initRecord`, and write-once activation `tape` are strictly unchanged, and its full
`CorruptionReport` is invariant across arbitrarily many other-party activations, other-party
corruptions, and network queries. -/
theorem adaptiveRouter_toWriteOnceAdaptive_party_eq
    (mode : CorruptionMode) (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory)
    (κ : ℕ) (C₀ : Finset (Fin n)) (j : Fin n) {α : Type}
    (prog : ProbOracleComp
      (adaptiveProtocolSpec n In Out NetQ NetR (DistributedWriteOnceView In Out P.PartyState)) α)
    (hprog : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => (∀ x, q ≠ .inl (.party j x)) ∧ q ≠ .inr (.corrupt j))
      prog)
    (rs : AdaptiveRouterState
      (WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
        In Out P.PartyState n)
      (DistributedWriteOnceView In Out P.PartyState) n)
    (hj : j ∉ rs.corrupted)
    {a : α}
    {rs' : AdaptiveRouterState
      (WriteOnceState (DistributedState n (InitLoggedState P.PartyState) P.NetState)
        In Out P.PartyState n)
      (DistributedWriteOnceView In Out P.PartyState) n}
    (hx : (a, rs') ∈ (closeEval
      ((adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀).runFrom prog rs)).support) :
    j ∉ rs'.corrupted ∧
      rs'.inner.inner.parties j = rs.inner.inner.parties j ∧
      rs'.inner.tapes j = rs.inner.tapes j ∧
      (P.toWriteOnceAdaptive mem).corruptionReport κ j rs' =
        (P.toWriteOnceAdaptive mem).corruptionReport κ j rs := by
  have hinv := Machine.mem_support_closeEval_runFrom_invariant
    (adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀)
    (fun q => (∀ x, q ≠ .inl (.party j x)) ∧ q ≠ .inr (.corrupt j))
    (fun s₁ s₂ => j ∉ s₁.corrupted → j ∉ s₂.corrupted ∧
      s₂.inner.inner.parties j = s₁.inner.inner.parties j ∧
      s₂.inner.tapes j = s₁.inner.tapes j)
    (fun _ h => ⟨h, rfl, rfl⟩)
    (fun h₁₂ h₂₃ h =>
      let ⟨hc, hp, ht⟩ := h₁₂ h
      let ⟨hc', hp', ht'⟩ := h₂₃ hc
      ⟨hc', hp'.trans hp, ht'.trans ht⟩)
    prog hprog rs hx fun q st {y} hq hy hj' => ?_
  · obtain ⟨hcor, hpar, htap⟩ := hinv hj
    dsimp only at hpar htap
    have hcur : ((P.toWriteOnceAdaptive mem).corruptionReport κ j rs').current =
        ((P.toWriteOnceAdaptive mem).corruptionReport κ j rs).current := by
      simp only [toWriteOnceAdaptive_corruptionReport_current, hpar, htap]
    exact ⟨hcor, hpar, htap, congrArg₂ CorruptionReport.mk hcur rfl⟩
  · dsimp only [adaptiveRouter, StateT.run] at hy
    rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
    · have hji : j ≠ i :=
        fun h => hq.1 x (congrArg (fun k => Sum.inl (AdaptivePartyQ.party k x)) h.symm)
      by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy
      · exact (mem_support_closeEval_pure.mp hy) ▸ ⟨hj', rfl, rfl⟩
      · obtain ⟨⟨_, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
        have h := (P.mem_support_toWriteOnceAdaptive_handle_input mem κ i x st.inner
          hs').2.2.1 j hji
        exact (mem_support_closeEval_pure.mp hy') ▸ ⟨hj', h.2, h.1⟩
    · exact (mem_support_closeEval_pure.mp hy) ▸ ⟨hj', rfl, rfl⟩
    · by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy
      · have hji : j ≠ i := fun h => hj' (h ▸ hi)
        obtain ⟨⟨_, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
        have h := (P.mem_support_toWriteOnceAdaptive_handle_input mem κ i x st.inner
          hs').2.2.1 j hji
        exact (mem_support_closeEval_pure.mp hy') ▸ ⟨hj', h.2, h.1⟩
      · exact (mem_support_closeEval_pure.mp hy) ▸ ⟨hj', rfl, rfl⟩
    · have hji : j ≠ i :=
        fun h => hq.2 (congrArg (fun k => Sum.inr (AdaptiveNetQ.corrupt k)) h.symm)
      cases mode
      · by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy <;>
          exact (mem_support_closeEval_pure.mp hy) ▸ ⟨hj', rfl, rfl⟩
      · obtain rfl := mem_support_closeEval_pure.mp hy
        by_cases hi : i ∈ st.corrupted
        · simp only [hi, ↓reduceIte]
          exact ⟨hj', trivial, trivial⟩
        · simp only [hi, ↓reduceIte]
          exact ⟨by simpa only [Finset.mem_insert, not_or] using ⟨hji, hj'⟩,
            Function.update_of_ne hji _ _, rfl⟩
    · obtain ⟨⟨_, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
      have h := P.mem_support_toWriteOnceAdaptive_handle_net mem κ nq st.inner hs'
      exact (mem_support_closeEval_pure.mp hy') ▸ ⟨hj', congrFun h.2 j, congrFun h.1 j⟩

end DistributedProtocol

/-! ### 4. Execution equivalence, static compatibility, and emulation bridges -/

/-- Project `AdaptiveNetR` answers from `DistributedWriteOnceView` down to `PartyState` by
keeping only `current` and setting router `history := none`. -/
@[expose] def projectDistributedWriteOnceNetR {PartyState : Type} :
    AdaptiveNetR Out NetR (DistributedWriteOnceView In Out PartyState) →
      AdaptiveNetR Out NetR PartyState
  | .party out => .party out
  | .corrupt rep => .corrupt (rep.map fun r => { current := r.current.current, history := none })
  | .net r => .net r

/-- Drop `initRecord` and `tape` from `AdaptiveNetR` answers under `DistributedWriteOnceView`
to recover `.erasing` corruption reports. -/
@[expose] def dropDistributedWriteOnceNetR {PartyState : Type} :
    AdaptiveNetR Out NetR (DistributedWriteOnceView In Out PartyState) →
      AdaptiveNetR Out NetR (DistributedWriteOnceView In Out PartyState)
  | .party out => .party out
  | .corrupt rep =>
      .corrupt (rep.map fun r =>
        { current := { current := r.current.current, initRecord := none, tape := none }
          history := none })
  | .net r => .net r

/-- Lift `AdaptiveNetR` answers from `PartyState` into `.erasing` `DistributedWriteOnceView`
(`initRecord := none`, `tape := none`, `history := none`). -/
@[expose] def liftDistributedWriteOnceErasingNetR {PartyState : Type} :
    AdaptiveNetR Out NetR PartyState →
      AdaptiveNetR Out NetR (DistributedWriteOnceView In Out PartyState)
  | .party out => .party out
  | .corrupt rep =>
      .corrupt (rep.map fun r =>
        { current := { current := r.current, initRecord := none, tape := none }
          history := none })
  | .net r => .net r

private theorem lift_comp_project_distributedWriteOnce {PartyState : Type} :
    (liftDistributedWriteOnceErasingNetR (In := In) (Out := Out) (NetR := NetR)
        (PartyState := PartyState)) ∘ projectDistributedWriteOnceNetR =
      dropDistributedWriteOnceNetR := by
  funext r
  cases r with
  | party _ | net _ => rfl
  | corrupt rep => cases rep <;> rfl

private def projInitState {PartyState NetState : Type}
    (s : DistributedState n (InitLoggedState PartyState) NetState) :
    DistributedState n PartyState NetState :=
  { parties := fun i => (s.parties i).state, net := s.net }

private theorem map_pi_withInitRecord (P : DistributedProtocol n In Out NetQ NetR) (κ : ℕ) :
    (fun (v : Fin n → InitLoggedState P.PartyState) i => (v i).state) <$>
        OracleComp.pi (P.withInitRecord.initParty κ) =
      OracleComp.pi (P.initParty κ) := by
  have hpi : ∀ {m : ℕ} {α β : Type} (g : α → β) (ps : Fin m → ProbComp α),
      (fun (v : Fin m → α) i => g (v i)) <$> OracleComp.pi ps =
        OracleComp.pi (fun i => g <$> ps i) := by
    intro m α β g ps
    induction m with
    | zero =>
      simp only [OracleComp.pi_zero, map_pure]
      exact congrArg pure (funext fun i => i.elim0)
    | succ m ih =>
      rw [OracleComp.pi_succ, OracleComp.pi_succ, map_bind, bind_map_left]
      refine bind_congr fun a => ?_
      rw [Functor.map_map, ← ih (fun i => ps i.succ), Functor.map_map]
      exact congrArg (· <$> _) (funext fun v => funext (Fin.cases rfl fun _ => rfl))
  refine (hpi InitLoggedState.state (P.withInitRecord.initParty κ)).trans ?_
  refine congrArg OracleComp.pi (funext fun i => ?_)
  dsimp only [DistributedProtocol.withInitRecord]
  rw [map_bind]
  simp only [map_pure]
  exact (map_eq_pure_bind Prod.fst _).symm.trans (fst_map_recordInitCoins (P.initParty κ i))

private theorem map_init_withInitRecord (P : DistributedProtocol n In Out NetQ NetR) (κ : ℕ) :
    projInitState <$> (P.withInitRecord.toMachine κ).init = (P.toMachine κ).init := by
  dsimp only [DistributedProtocol.toMachine, DistributedProtocol.withInitRecord]
  rw [map_bind, ← map_pi_withInitRecord P κ, bind_map_left]
  refine bind_congr fun parties => ?_
  rw [map_bind]
  exact bind_congr fun _ => rfl

private theorem projInitState_applyInitialCorruptions (P : DistributedProtocol n In Out NetQ NetR)
    (κ : ℕ) (C₀ : Finset (Fin n))
    (s : DistributedState n (InitLoggedState P.PartyState) P.NetState) :
    projInitState ((P.withInitRecord.toAdaptive .erasing).applyInitialCorruptions κ C₀ s) =
      (P.toAdaptive .erasing).applyInitialCorruptions κ C₀ (projInitState s) := by
  refine (List.foldl_hom projInitState fun acc i => ?_).symm
  by_cases hi : i ∈ C₀
  · simp only [hi, ↓reduceIte, projInitState, DistributedProtocol.toAdaptive,
      DistributedProtocol.withInitRecord]
    exact DistributedState.ext (Function.comp_update InitLoggedState.state acc.parties i
      (InitLoggedState.mk (P.onCorrupt κ i (acc.parties i).state) (acc.parties i).initRecord)).symm
      rfl
  · simp only [hi, ↓reduceIte]

private theorem distWriteOnceRouterSim (P : DistributedProtocol n In Out NetQ NetR)
    (mem : PartyMemory) (κ : ℕ) :
    RouterSim (P.toWriteOnceAdaptive mem) (P.toAdaptive .erasing) κ
      projectDistributedWriteOnceNetR
      (fun rs₁ rs₂ => rs₁.corrupted = rs₂.corrupted ∧ projInitState rs₁.inner.inner = rs₂.inner)
    where
  corrupted_eq hR := hR.1
  handle_eq q := by
    rintro ⟨⟨s, tapes⟩, cor, tr₁⟩ ⟨_, _, tr₂⟩ k₁ k₂ ⟨rfl, rfl⟩ hcont
    dsimp only [DistributedProtocol.toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce,
      DistributedProtocol.toMachine, DistributedProtocol.withInitRecord] at s
    rcases q with ⟨i, x⟩ | nq <;>
      dsimp only [DistributedProtocol.toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce,
        DistributedProtocol.toAdaptive, DistributedProtocol.toMachine,
        DistributedProtocol.withInitRecord, projInitState, StateT.run]
    · simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
        recordCoins, recordCoinsFrom_bind, recordCoinsFrom_pure]
      conv_rhs =>
        rw [← fst_map_recordCoins (ProbOracleComp.sample (P.onInput κ i x
          ((s.parties i).state, s.net))), bind_map_left]
      exact bind_congr fun ⟨⟨out, ps', ns'⟩, coins⟩ => hcont out _ _
        ⟨rfl, DistributedState.ext (Function.comp_update InitLoggedState.state s.parties i _) rfl⟩
    · uc_norm
      exact bind_congr fun ⟨r, ns'⟩ => hcont r _ _ ⟨rfl, rfl⟩
  party_eq _ := rfl
  net_eq _ := rfl

private theorem distWriteOnceCorruptSim (P : DistributedProtocol n In Out NetQ NetR)
    (mem : PartyMemory) (κ : ℕ) :
    CorruptSim (P.toWriteOnceAdaptive mem) (P.toAdaptive .erasing) κ
      projectDistributedWriteOnceNetR
      (fun rs₁ rs₂ => rs₁.corrupted = rs₂.corrupted ∧ projInitState rs₁.inner.inner = rs₂.inner)
    where
  none_eq := rfl
  report_eq i rs₁ rs₂ hR := by
    simp only [projectDistributedWriteOnceNetR, Option.map_some, AdaptiveProtocol.corruptionReport,
      DistributedProtocol.toAdaptive, DistributedProtocol.toWriteOnceAdaptive,
      AdaptiveProtocol.withWriteOnce, reduceCtorEq, ↓reduceIte, ← hR.2, projInitState]
  onCorrupt i rs₁ rs₂ hR := by
    refine ⟨congrArg (insert i) hR.1, ?_⟩
    dsimp only [projInitState, DistributedProtocol.toWriteOnceAdaptive,
      AdaptiveProtocol.withWriteOnce, DistributedProtocol.toAdaptive,
      DistributedProtocol.withInitRecord]
    rw [← hR.2]
    exact DistributedState.ext
      (Function.comp_update InitLoggedState.state rs₁.inner.inner.parties i _) rfl

private theorem distDropRouterSim (P : DistributedProtocol n In Out NetQ NetR) (κ : ℕ) :
    RouterSim (P.toWriteOnceAdaptive .nonErasing) (P.toWriteOnceAdaptive .erasing) κ
      dropDistributedWriteOnceNetR
      (fun rs₁ rs₂ => rs₁.inner = rs₂.inner ∧ rs₁.corrupted = rs₂.corrupted) where
  corrupted_eq hR := hR.2
  handle_eq _ _ _ _ _ hR hcont := by
    rw [hR.1]
    exact bind_congr fun p => hcont _ _ _ ⟨rfl, hR.2⟩
  party_eq _ := rfl
  net_eq _ := rfl

private theorem distDropCorruptSim (P : DistributedProtocol n In Out NetQ NetR) (κ : ℕ) :
    CorruptSim (P.toWriteOnceAdaptive .nonErasing) (P.toWriteOnceAdaptive .erasing) κ
      dropDistributedWriteOnceNetR
      (fun rs₁ rs₂ => rs₁.inner = rs₂.inner ∧ rs₁.corrupted = rs₂.corrupted) where
  none_eq := rfl
  report_eq i rs₁ rs₂ hR := by
    simp only [dropDistributedWriteOnceNetR, Option.map_some,
      AdaptiveProtocol.corruptionReport, DistributedProtocol.toWriteOnceAdaptive, hR.1]
    rfl
  onCorrupt i _ _ hR :=
    ⟨by simp only [DistributedProtocol.toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce, hR.1],
      congrArg (insert i) hR.2⟩

/-- Projecting `.corrupt` reports from `P.toWriteOnceAdaptive mem` back to `P.toAdaptive .erasing`
preserves the exact `ProbComp Bool` execution distribution for every mode, adversary, and
environment. -/
theorem adaptiveExec_toWriteOnceAdaptive_project (mode : CorruptionMode)
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory)
    (A : AdaptiveAdversary n In Out NetQ NetR P.PartyState AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (P.toWriteOnceAdaptive mem)
        (mapNetRAdversary projectDistributedWriteOnceNetR A) Z κ z =
      adaptiveExec mode (P.toAdaptive .erasing) A Z κ z := by
  simp only [adaptiveExec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  refine (sample_adaptiveExecMachine_init mode (P.toWriteOnceAdaptive mem)
      (mapNetRAdversary projectDistributedWriteOnceNetR A) κ _).trans ?_
  refine Eq.trans ?_ (sample_adaptiveExecMachine_init mode (P.toAdaptive .erasing) A κ _).symm
  refine (congrArg (· >>= _) (ProbOracleComp.sample_map (spec := OracleSpec.empty)
      (fun s₀ => WriteOnceState.mk s₀ (fun _ => [])) _)).trans ?_
  refine (bind_map_left _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (· >>= _)
      (congrArg (ProbOracleComp.sample (spec := OracleSpec.empty)) (map_init_withInitRecord P κ)))
  refine Eq.trans ?_ (congrArg (· >>= _)
      (ProbOracleComp.sample_map (spec := OracleSpec.empty) projInitState _).symm)
  refine Eq.trans ?_ (bind_map_left _ _ _).symm
  refine bind_congr fun s₀ => bind_congr fun sA => ?_
  refine runFrom_adaptiveExecMachine_mapNetR mode (distWriteOnceRouterSim P mem κ)
    (distWriteOnceCorruptSim P mem κ) A (Z κ z) sA ⟨rfl, ?_⟩
  have happ : ((P.toWriteOnceAdaptive mem).applyInitialCorruptions κ (A.initial κ)
      (WriteOnceState.mk s₀ (fun _ => []))).inner =
      (P.withInitRecord.toAdaptive .erasing).applyInitialCorruptions κ (A.initial κ) s₀ :=
    congrArg WriteOnceState.inner (withWriteOnce_applyInitialCorruptions_eq
      { machine := P.withInitRecord.toMachine, view := fun _ i s => (s.parties i).state
        onCorrupt := (P.withInitRecord.toAdaptive .erasing).onCorrupt, memory := .erasing }
      mem κ (A.initial κ) (WriteOnceState.mk s₀ (fun _ => [])))
  dsimp only [mapNetRAdversary]
  exact (congrArg projInitState happ).trans
    (projInitState_applyInitialCorruptions P κ (A.initial κ) s₀)

/-- Dropping `initRecord` and `tape` from `.nonErasing` `toWriteOnceAdaptive` execution yields
the exact `ProbComp Bool` execution of `P.toWriteOnceAdaptive .erasing`. -/
theorem adaptiveExec_toWriteOnceAdaptive_erasing (mode : CorruptionMode)
    (P : DistributedProtocol n In Out NetQ NetR)
    (A : AdaptiveAdversary n In Out NetQ NetR
      (DistributedWriteOnceView In Out P.PartyState) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (P.toWriteOnceAdaptive .nonErasing)
        (mapNetRAdversary dropDistributedWriteOnceNetR A) Z κ z =
      adaptiveExec mode (P.toWriteOnceAdaptive .erasing) A Z κ z := by
  simp only [adaptiveExec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  refine (sample_adaptiveExecMachine_init mode (P.toWriteOnceAdaptive .nonErasing)
      (mapNetRAdversary dropDistributedWriteOnceNetR A) κ _).trans ?_
  refine Eq.trans ?_
    (sample_adaptiveExecMachine_init mode (P.toWriteOnceAdaptive .erasing) A κ _).symm
  refine bind_congr fun s₀ => bind_congr fun sA =>
    runFrom_adaptiveExecMachine_mapNetR mode (distDropRouterSim P κ) (distDropCorruptSim P κ) A
      (Z κ z) sA ⟨rfl, rfl⟩

/-- Running `P.toWriteOnceAdaptive .erasing` against `A` produces the exact same `ProbComp Bool`
execution as running `P.toAdaptive .erasing` against
`mapNetRAdversary liftDistributedWriteOnceErasingNetR A`. -/
theorem adaptiveExec_toWriteOnceAdaptive_erasing_eq (mode : CorruptionMode)
    (P : DistributedProtocol n In Out NetQ NetR)
    (A : AdaptiveAdversary n In Out NetQ NetR
      (DistributedWriteOnceView In Out P.PartyState) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (P.toWriteOnceAdaptive .erasing) A Z κ z =
      adaptiveExec mode (P.toAdaptive .erasing)
        (mapNetRAdversary liftDistributedWriteOnceErasingNetR A) Z κ z := by
  rw [← adaptiveExec_toWriteOnceAdaptive_erasing mode P A Z κ z,
    ← lift_comp_project_distributedWriteOnce, ← mapNetRAdversary_comp]
  exact adaptiveExec_toWriteOnceAdaptive_project mode P .nonErasing
    (mapNetRAdversary liftDistributedWriteOnceErasingNetR A) Z κ z

private theorem mapNetRAdversary_projectDistributedWriteOnceNetR_ofStatic {PartyState : Type}
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n)) :
    mapNetRAdversary (projectDistributedWriteOnceNetR (In := In) (Out := Out) (NetR := NetR)
        (PartyState := PartyState)) (AdaptiveAdversary.ofStatic A C) =
      AdaptiveAdversary.ofStatic A C := by
  dsimp only [mapNetRAdversary, AdaptiveAdversary.ofStatic]
  congr 1
  funext κ
  congr 1
  funext q s
  dsimp only [liftStaticNetProgram, StateT.run]
  rw [OracleComp.interpret_interpret, OracleComp.interpret_sumHandler]
  refine congrArg₂ OracleComp.interpret (congrArg₂ OracleComp.sumHandler
    (funext fun k => (OracleComp.interpret_query _ (Sum.inl k)).trans rfl)
    (funext fun r => ?_)) rfl
  rcases r with ⟨i, x⟩ | nq <;>
    rw [OracleComp.interpret_map, ProbOracleComp.interpret_query, Functor.map_map] <;>
    exact congrArg (· <$> _) (funext fun ans => by cases ans <;> rfl)

/-- Static UC execution of `(P.toWriteOnceAdaptive mem).toStatic` is identical to static execution
of `(P.toAdaptive .erasing).toStatic` for every adversary, corruption set, and environment. -/
theorem DistributedProtocol.exec_toWriteOnceAdaptive_toStatic
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (P.toWriteOnceAdaptive mem).toStatic A C Z κ z =
      exec (P.toAdaptive .erasing).toStatic A C Z κ z := by
  rw [← adaptiveExec_static_ofStatic (P.toWriteOnceAdaptive mem) A (fun _ => C) Z κ z,
    ← adaptiveExec_static_ofStatic (P.toAdaptive .erasing) A (fun _ => C) Z κ z,
    ← mapNetRAdversary_projectDistributedWriteOnceNetR_ofStatic A (fun _ => C),
    adaptiveExec_toWriteOnceAdaptive_project]

/-- When `P.onCorrupt κ i` is the identity on every initially corrupted party `i ∈ C`, static
execution of `(P.toWriteOnceAdaptive mem).toStatic` at `(κ, C)` recovers `exec P.toProtocol`
identically. -/
theorem DistributedProtocol.exec_toWriteOnceAdaptive_toStatic_of_onCorrupt_eq
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hon : ∀ i ∈ C, ∀ ps, P.onCorrupt κ i ps = ps) :
    exec (P.toWriteOnceAdaptive mem).toStatic A C Z κ z = exec P.toProtocol A C Z κ z := by
  have hfn : (fun acc i => if i ∈ C then (P.toAdaptive .erasing).onCorrupt κ i acc else acc) =
      fun acc (_ : Fin n) => id acc := by
    funext acc i
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, id_eq]
      exact DistributedState.ext (by simp only [toAdaptive, hon i hi, Function.update_eq_self]) rfl
    · simp only [hi, ↓reduceIte, id_eq]
  have hid : (P.toAdaptive .erasing).applyInitialCorruptions κ C = id := by
    funext s
    change (List.finRange n).foldl
      (fun acc i => if i ∈ C then (P.toAdaptive .erasing).onCorrupt κ i acc else acc) s = s
    rw [hfn, List.foldl_const (f := id), Function.iterate_id]
    rfl
  have hstat : (P.toAdaptive .erasing).toStatic κ C = P.toProtocol κ C := by
    have hmap : (P.toAdaptive .erasing).applyInitialCorruptions κ C <$> (P.toMachine κ).init =
        (P.toMachine κ).init :=
      (congrArg (· <$> (P.toMachine κ).init) hid).trans (id_map _)
    exact congrArg (fun init => Machine.mk (DistributedState n P.PartyState P.NetState) init
      (P.toMachine κ).handle) hmap
  rw [P.exec_toWriteOnceAdaptive_toStatic mem A C Z κ z]
  simp only [exec, execMachine, hstat]

/-- Concrete adaptive emulation of `P.toWriteOnceAdaptive .nonErasing` implies concrete adaptive
emulation of `P.toAdaptive .erasing` with identical simulator budget and error. -/
theorem AdaptiveEmulatesWithin.of_distributedWriteOnce {mode : CorruptionMode}
    {P : DistributedProtocol n In Out NetQ NetR}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin mode (P.toWriteOnceAdaptive .nonErasing) Q g ε) :
    AdaptiveEmulatesWithin mode (P.toAdaptive .erasing) Q g ε :=
  adaptiveEmulatesWithin_of_exec_mapNetR projectDistributedWriteOnceNetR
    (fun _ _ => adaptiveExec_toWriteOnceAdaptive_project mode P .nonErasing) h

/-- Asymptotic adaptive emulation of `P.toWriteOnceAdaptive .nonErasing` implies asymptotic
adaptive emulation of `P.toAdaptive .erasing`. -/
theorem AdaptiveEmulates.of_distributedWriteOnce {mode : CorruptionMode}
    {P : DistributedProtocol n In Out NetQ NetR}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    (h : AdaptiveEmulates mode (P.toWriteOnceAdaptive .nonErasing) Q) :
    AdaptiveEmulates mode (P.toAdaptive .erasing) Q :=
  adaptiveEmulates_of_exec_mapNetR projectDistributedWriteOnceNetR
    (fun _ _ => adaptiveExec_toWriteOnceAdaptive_project mode P .nonErasing) h

/-- Concrete adaptive emulation of `P.toWriteOnceAdaptive .erasing` is equivalent to concrete
adaptive emulation of `P.toAdaptive .erasing` with identical simulator budget and error. -/
theorem AdaptiveEmulatesWithin.toWriteOnceAdaptive_erasing_iff {mode : CorruptionMode}
    {P : DistributedProtocol n In Out NetQ NetR}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} :
    AdaptiveEmulatesWithin mode (P.toWriteOnceAdaptive .erasing) Q g ε ↔
      AdaptiveEmulatesWithin mode (P.toAdaptive .erasing) Q g ε :=
  ⟨adaptiveEmulatesWithin_of_exec_mapNetR projectDistributedWriteOnceNetR
    (fun _ _ => adaptiveExec_toWriteOnceAdaptive_project mode P .erasing),
   adaptiveEmulatesWithin_of_exec_mapNetR liftDistributedWriteOnceErasingNetR
    (fun _ _ A Z κ z => (adaptiveExec_toWriteOnceAdaptive_erasing_eq mode P A Z κ z).symm)⟩

/-- Asymptotic adaptive emulation of `P.toWriteOnceAdaptive .erasing` is equivalent to asymptotic
adaptive emulation of `P.toAdaptive .erasing`. -/
theorem AdaptiveEmulates.toWriteOnceAdaptive_erasing_iff {mode : CorruptionMode}
    {P : DistributedProtocol n In Out NetQ NetR}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂} :
    AdaptiveEmulates mode (P.toWriteOnceAdaptive .erasing) Q ↔
      AdaptiveEmulates mode (P.toAdaptive .erasing) Q :=
  ⟨adaptiveEmulates_of_exec_mapNetR projectDistributedWriteOnceNetR
    (fun _ _ => adaptiveExec_toWriteOnceAdaptive_project mode P .erasing),
   adaptiveEmulates_of_exec_mapNetR liftDistributedWriteOnceErasingNetR
    (fun _ _ A Z κ z => (adaptiveExec_toWriteOnceAdaptive_erasing_eq mode P A Z κ z).symm)⟩

end Cslib.Crypto.Protocols.UC
