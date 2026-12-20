/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Single-session adaptive UC composition: definitions and call budgets

Defines `AdaptiveHybridProtocol`, `AdaptiveHybridView`, `AdaptiveComposeState`, subroutine
replacement (`composeAdaptive`), the absorbed environment (`absorbAdaptiveMachine`,
`absorbAdaptiveHybrid`), the composed adaptive simulator (`adaptiveHybridSimMachine`,
`adaptiveHybridSim`), `AdaptiveAdversary.CorruptSync`, their `@[simp]` equation lemmas, and
polynomial call-budget preservation theorems.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open Machine (closeEval)
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
  {NQ NR NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ AdvQ AdvR α β : Type}

/-! ### Adaptive hybrid protocols, views, and composed state -/

/-- An `n`-party calling protocol in the snapshot adaptive-corruption model, invoking a subroutine's
`partySpec n SubIn SubOut` port. -/
structure AdaptiveHybridProtocol
    (n : ℕ) (In Out NetQ NetR SubIn SubOut View : Type) : Type 1 where
  /-- The hybrid protocol machine at security parameter `κ`. -/
  machine : ℕ → Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)
  /-- Arbitrary caller-supplied projection from inner hybrid state to party `i`'s reported view. -/
  view : (κ : ℕ) → Fin n → (machine κ).State → View
  /-- The hybrid protocol's reaction when party `i` is corrupted. -/
  onCorrupt : (κ : ℕ) → Fin n → (machine κ).State → (machine κ).State
  /-- Router trace-exposure flag selecting whether past view snapshots are omitted or included in
  `AdaptiveHybridView.outer`. -/
  memory : PartyMemory

/-- Combined corruption report returned when corrupting party `i` in `composeAdaptive ρ σ`: pairs
the outer protocol's `CorruptionReport` with the inner subroutine's `CorruptionReport`, each
respecting its own `PartyMemory`. -/
structure AdaptiveHybridView (Viewρ Viewσ : Type) : Type where
  /-- The outer hybrid protocol's corruption report at party `i`. -/
  outer : CorruptionReport Viewρ
  /-- The inner subroutine protocol's corruption report at party `i`. -/
  sub : CorruptionReport Viewσ
  deriving DecidableEq, Repr

/-- Internal state of `composeAdaptive ρ σ` at security parameter `κ`: separate
`AdaptiveRouterState`s for the outer protocol `ρ` and inner subroutine `σ` so that each tracks
exactly its own activations and snapshots. -/
structure AdaptiveComposeState (Sρ Viewρ Sσ Viewσ : Type) (n : ℕ) : Type where
  /-- Router state of the outer hybrid protocol `ρ`. -/
  outer : AdaptiveRouterState Sρ Viewρ n
  /-- Router state of the inner subroutine protocol `σ`. -/
  sub : AdaptiveRouterState Sσ Viewσ n

/-- Apply `ρ.onCorrupt κ i` in canonical order for every `i ∈ C₀` at initialization. -/
@[expose] def AdaptiveHybridProtocol.applyInitialCorruptions
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (C₀ : Finset (Fin n)) (s : (ρ.machine κ).State) : (ρ.machine κ).State :=
  (List.finRange n).foldl (fun acc i => if i ∈ C₀ then ρ.onCorrupt κ i acc else acc) s

/-- Build the corruption report for party `i` from `ρ`'s router state. -/
@[expose] def AdaptiveHybridProtocol.corruptionReport
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveRouterState (ρ.machine κ).State Viewρ n) :
    CorruptionReport Viewρ :=
  { current := ρ.view κ i s.inner
    history := if ρ.memory = .nonErasing then some (s.trace i) else none }

/-- Append every party's `ρ.view` snapshot after an outer protocol activation. -/
@[expose] def AdaptiveHybridProtocol.recordSnapshot
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (s' : (ρ.machine κ).State) (corrupted : Finset (Fin n))
    (trace : Fin n → List Viewρ) :
    AdaptiveRouterState (ρ.machine κ).State Viewρ n :=
  { inner := s'
    corrupted := corrupted
    trace := fun j => trace j ++ [ρ.view κ j s'] }

/-- Every activation and initialization of `ρ.machine κ` makes at most `p.eval κ` calls. -/
@[expose] def AdaptiveHybridProtocol.PolyBounded
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) (p : Polynomial ℕ) :
    Prop :=
  ∀ κ, (ρ.machine κ).IsBounded (p.eval κ)

/-- Snapshot stability under `onCorrupt` for `.nonErasing` `AdaptiveProtocol`s: `onCorrupt` does
not modify `view`, so initial snapshots recorded before vs. after `applyInitialCorruptions` agree.
Vacuously true when `P.memory = .erasing`. -/
@[expose] def AdaptiveProtocol.ViewStableOnCorrupt
    (P : AdaptiveProtocol n In Out NetQ NetR View₁) : Prop :=
  P.memory = .nonErasing → ∀ κ i j s, P.view κ i (P.onCorrupt κ j s) = P.view κ i s

/-- Snapshot stability under `onCorrupt` for `.nonErasing` `AdaptiveHybridProtocol`s. Vacuously
true when `ρ.memory = .erasing`. -/
@[expose] def AdaptiveHybridProtocol.ViewStableOnCorrupt
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) : Prop :=
  ρ.memory = .nonErasing → ∀ κ i j s, ρ.view κ i (ρ.onCorrupt κ j s) = ρ.view κ i s

/-- Every `.erasing` `AdaptiveProtocol` satisfies `ViewStableOnCorrupt` vacuously. -/
theorem AdaptiveProtocol.ViewStableOnCorrupt.of_erasing
    {P : AdaptiveProtocol n In Out NetQ NetR View₁} (h : P.memory = .erasing) :
    P.ViewStableOnCorrupt :=
  fun hne => absurd (h.symm.trans hne) (by decide)

/-- Every `.erasing` `AdaptiveHybridProtocol` satisfies `ViewStableOnCorrupt` vacuously. -/
theorem AdaptiveHybridProtocol.ViewStableOnCorrupt.of_erasing
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    (h : ρ.memory = .erasing) : ρ.ViewStableOnCorrupt :=
  fun hne => absurd (h.symm.trans hne) (by decide)

/-! ### Subroutine replacement (`composeAdaptive`) -/

/-- Closed machine answering subroutine party calls for `σ` inside `composeAdaptive ρ σ`,
guarding against corrupted parties and recording `σ` snapshots per activation. -/
@[expose] def subPartyMachine
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) (κ : ℕ) :
    Machine OracleSpec.empty (partySpec n SubIn SubOut) where
  State := AdaptiveRouterState (σ.machine κ).State View₁ n
  init := do
    let s₀ ← (σ.machine κ).init
    return { inner := s₀, corrupted := ∅, trace := fun i => [σ.view κ i s₀] }
  handle
    | (j, subX) => fun sSub =>
        if j ∈ sSub.corrupted then
          pure (none, sSub)
        else do
          let (out, s') ← ((σ.machine κ).handle (.inl (j, subX))).run sSub.inner
          pure (out, σ.recordSnapshot κ s' sSub.corrupted sSub.trace)

/-- Lifting a subroutine protocol bounded by `t` into `subPartyMachine` preserves budget `t`. -/
theorem isBounded_subPartyMachine
    {σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁} {κ t : ℕ}
    (hσ : (σ.machine κ).IsBounded t) : (subPartyMachine σ κ).IsBounded t := by
  refine ⟨(hσ.1.bind fun _ => OracleComp.IsCostBounded.pure _ 0), fun q sSub => ?_⟩
  rcases q with ⟨j, subX⟩
  dsimp only [subPartyMachine, StateT.run]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · exact (hσ.2 (.inl (j, subX)) sSub.inner).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Single-session subroutine replacement `ρ^σ` in the snapshot adaptive-corruption model. A single
`.corrupt i` query corrupts party `i` across both `ρ` and `σ` via `onCorrupt`, returning
`AdaptiveHybridView` (`outer` and `sub` `CorruptionReport`s). Outer `memory` is `.erasing` so that
outer `adaptiveRouter` snapshots neither leak erased inner histories nor count simulator-internal
subroutine queries. -/
@[expose] def composeAdaptive
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) :
    AdaptiveProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Viewρ View₁) where
  machine κ := {
    State := AdaptiveComposeState (ρ.machine κ).State Viewρ (σ.machine κ).State View₁ n
    init := do
      let sσ ← (σ.machine κ).init
      let sρ ← (ρ.machine κ).init
      return {
        outer := { inner := sρ, corrupted := ∅, trace := fun i => [ρ.view κ i sρ] }
        sub := { inner := sσ, corrupted := ∅, trace := fun i => [σ.view κ i sσ] } }
    handle
      | .inl (i, x) => fun s => do
          let ((out, sρ'), sSub') ←
            (subPartyMachine σ κ).runFrom (((ρ.machine κ).handle (.inl (i, x))).run s.outer.inner)
              s.sub
          pure (out,
            { outer := ρ.recordSnapshot κ sρ' s.outer.corrupted s.outer.trace, sub := sSub' })
      | .inr (.inl q) => fun s => do
          let ((r, sρ'), sSub') ←
            (subPartyMachine σ κ).runFrom (((ρ.machine κ).handle (.inr q)).run s.outer.inner)
              s.sub
          pure (.inl r,
            { outer := ρ.recordSnapshot κ sρ' s.outer.corrupted s.outer.trace, sub := sSub' })
      | .inr (.inr (.inl (j, subX))) => fun s =>
          if j ∈ s.sub.corrupted then do
            let (out, s') ← ((σ.machine κ).handle (.inl (j, subX))).run s.sub.inner
            pure (.inr (.inl out),
              { outer := s.outer, sub := σ.recordSnapshot κ s' s.sub.corrupted s.sub.trace })
          else
            pure (.inr (.inl none), s)
      | .inr (.inr (.inr nq)) => fun s => do
          let (r, s') ← ((σ.machine κ).handle (.inr nq)).run s.sub.inner
          pure (.inr (.inr r),
            { outer := s.outer, sub := σ.recordSnapshot κ s' s.sub.corrupted s.sub.trace }) }
  view κ i s :=
    { outer := ρ.corruptionReport κ i s.outer
      sub := σ.corruptionReport κ i s.sub }
  onCorrupt κ i s :=
    { outer :=
        if i ∈ s.outer.corrupted then s.outer
        else
          { inner := ρ.onCorrupt κ i s.outer.inner
            corrupted := insert i s.outer.corrupted
            trace := s.outer.trace }
      sub :=
        if i ∈ s.sub.corrupted then s.sub
        else
          { inner := σ.onCorrupt κ i s.sub.inner
            corrupted := insert i s.sub.corrupted
            trace := s.sub.trace } }
  memory := .erasing

/-! ### Absorbed environment and composed simulator -/

/-- Initial router state of `ρ` after applying initial corruptions `C`, as used by
`absorbAdaptiveMachine`. -/
@[expose] def hybridRouterInit (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (C : Finset (Fin n)) (s₀ : (ρ.machine κ).State) :
    AdaptiveRouterState (ρ.machine κ).State Viewρ n :=
  { inner := ρ.applyInitialCorruptions κ C s₀
    corrupted := C
    trace := fun i => [ρ.view κ i (ρ.applyInitialCorruptions κ C s₀)] }

/-- Corrupt party `i` in `ρ`'s hybrid router state, preserving state when already corrupted. -/
@[expose] def corruptHybridState
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveRouterState (ρ.machine κ).State Viewρ n) :
    AdaptiveRouterState (ρ.machine κ).State Viewρ n :=
  if i ∈ s.corrupted then s
  else
    { inner := ρ.onCorrupt κ i s.inner
      corrupted := insert i s.corrupted
      trace := s.trace }

/-- Corrupting party `i` in `ρ`'s hybrid router state inserts `i` into `corrupted`. -/
@[simp] theorem corrupted_corruptHybridState
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveRouterState (ρ.machine κ).State Viewρ n) :
    (corruptHybridState ρ κ i s).corrupted = insert i s.corrupted := by
  dsimp only [corruptHybridState]
  by_cases hi : i ∈ s.corrupted <;> simp [hi, Finset.insert_eq_of_mem]

/-- Combine outer hybrid corruption report `outerRep` with a subroutine `.corrupt` reply. -/
@[expose] def combineHybridCorruptRep {SubOut NR Viewρ View₁ : Type}
    (outerRep : CorruptionReport Viewρ) :
    AdaptiveNetR SubOut NR View₁ → Option (CorruptionReport (AdaptiveHybridView Viewρ View₁))
  | .corrupt (some repSub) =>
      some { current := { outer := outerRep, sub := repSub }, history := none }
  | _ => none

/-- Combine a simulated subroutine `.corrupt` reply `r` with an outer composed `.corrupt` reply
`outerRep`. -/
@[expose] def combineSimCorruptRep {Out NetR SubOut NR₁ NR₂ Viewρ View₁ View₂ : Type}
    (r : AdaptiveNetR SubOut NR₁ View₁)
    (outerRep : AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)) :
    Option (CorruptionReport (AdaptiveHybridView Viewρ View₁)) :=
  match outerRep with
  | .corrupt (some repOuter) => combineHybridCorruptRep repOuter.current.outer r
  | _ => none

/-- Lift a subroutine-party computation into `adaptiveExecSpec` by routing `.inl` draws directly and
subroutine party activations to `.inl (.party ...)`. -/
@[expose] def liftSubParty {SubIn SubOut AdvQ AdvR : Type}
    (program : ProbOracleComp (partySpec n SubIn SubOut) α) :
    ProbOracleComp (adaptiveExecSpec n SubIn SubOut AdvQ AdvR) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (adaptiveExecSpec n SubIn SubOut AdvQ AdvR)) (Sum.inl k))
      fun p => ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut AdvQ AdvR)
        (.inl (.party p.1 p.2)))
    program

/-- A returned value passes through `liftSubParty` unchanged. -/
@[simp] theorem liftSubParty_pure (a : α) :
    liftSubParty (n := n) (SubIn := SubIn) (SubOut := SubOut) (AdvQ := AdvQ) (AdvR := AdvR)
      (pure a) = pure a :=
  rfl

/-- Sequencing a subroutine-party computation commutes with `liftSubParty`. -/
@[simp]
theorem liftSubParty_bind (program : ProbOracleComp (partySpec n SubIn SubOut) α)
    (next : α → ProbOracleComp (partySpec n SubIn SubOut) β) :
    liftSubParty (AdvQ := AdvQ) (AdvR := AdvR) (program >>= next) =
      liftSubParty program >>= fun a => liftSubParty (next a) :=
  OracleComp.interpret_bind _ _ _

/-- A subroutine party call becomes an `.inl (.party i x)` query under `liftSubParty`. -/
@[simp] theorem liftSubParty_query (i : Fin n) (x : SubIn) :
    liftSubParty (AdvQ := AdvQ) (AdvR := AdvR)
      (ProbOracleComp.query (spec := partySpec n SubIn SubOut) (i, x)) =
      ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut AdvQ AdvR)
        (.inl (.party i x)) :=
  OracleComp.interpret_query _ _

/-- A private coin draw passes through `liftSubParty` unchanged. -/
@[simp] theorem liftSubParty_sample (program : ProbComp α) :
    liftSubParty (n := n) (SubIn := SubIn) (SubOut := SubOut) (AdvQ := AdvQ) (AdvR := AdvR)
      (ProbOracleComp.sample program) = ProbOracleComp.sample program := by
  dsimp only [liftSubParty]
  exact (ProbOracleComp.interpret_sample _ _ program).trans
    (OracleComp.substitute_eq_interpret _ _).symm

/-- Translate a routed subroutine network query into a subroutine `AdaptiveNetQ`. -/
@[expose] def routedToAdaptiveNetQ : RoutedNetQ n SubIn NQ → AdaptiveNetQ n SubIn NQ
  | .inl (j, subX) => .party j subX
  | .inr nq => .net nq

/-- The machine absorbing `ρ` into the environment of a subroutine execution: maintains `ρ`'s
hybrid router state internally and forwards subroutine-network and `.corrupt` queries. -/
@[expose] def absorbAdaptiveMachine (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ) :
    Machine
      (adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁))
      (adaptiveExecSpec n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))) where
  State := AdaptiveRouterState (ρ.machine κ).State Viewρ n
  init := do
    let s₀ ← (ρ.machine κ).init
    return hybridRouterInit ρ κ C₀ s₀
  handle
    | .inl (.party i x) => fun s =>
        if i ∈ s.corrupted then pure (none, s)
        else do
          let (out, s') ← liftSubParty (((ρ.machine κ).handle (.inl (i, x))).run s.inner)
          pure (out, ρ.recordSnapshot κ s' s.corrupted s.trace)
    | .inl .status => fun s => pure (s.corrupted, s)
    | .inr (.party i x) => fun s =>
        if i ∈ s.corrupted then do
          let (out, s') ← liftSubParty (((ρ.machine κ).handle (.inl (i, x))).run s.inner)
          pure (.party out, ρ.recordSnapshot κ s' s.corrupted s.trace)
        else pure (.party none, s)
    | .inr (.net (.inl q)) => fun s => do
        let (r, s') ← liftSubParty (((ρ.machine κ).handle (.inr q)).run s.inner)
        pure (.net (.inl r), ρ.recordSnapshot κ s' s.corrupted s.trace)
    | .inr (.net (.inr q)) => StateT.lift
        ((fun r => .net (.inr (AdaptiveNetR.toRoutedNetR r))) <$>
          ProbOracleComp.query
            (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
              (AdaptiveNetR SubOut NR View₁))
            (.inr (routedToAdaptiveNetQ q)))
    | .inr (.corrupt i) => fun s =>
        match mode with
        | .static =>
            if i ∈ s.corrupted then do
              let rep ← ProbOracleComp.query
                (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
                  (AdaptiveNetR SubOut NR View₁))
                (.inr (.corrupt i))
              pure (.corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s) rep), s)
            else pure (.corrupt none, s)
        | .adaptive => do
            let s' := corruptHybridState ρ κ i s
            let rep ← ProbOracleComp.query
              (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
                (AdaptiveNetR SubOut NR View₁))
              (.inr (.corrupt i))
            pure (.corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s') rep), s')

/-- The subroutine environment embedding `ρ` and `Z`: runs `ρ` internally against the subroutine
and forwards `Z`'s subroutine-network and `.corrupt` queries. -/
@[expose] def absorbAdaptiveHybrid (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))) :
    AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
      (AdaptiveNetR SubOut NR View₁) :=
  fun κ z => (absorbAdaptiveMachine mode (C₀ κ) ρ κ).link (Z κ z)

/-- Defining equation for `absorbAdaptiveHybrid` in terms of `absorbAdaptiveMachine`. -/
@[simp] theorem absorbAdaptiveHybrid_apply (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) :
    absorbAdaptiveHybrid mode C₀ ρ Z κ z =
      (absorbAdaptiveMachine mode (C₀ κ) ρ κ).link (Z κ z) :=
  rfl

/-- Initialization step equation for `absorbAdaptiveMachine`. -/
@[simp] theorem absorbAdaptiveMachine_init (mode : CorruptionMode)
    (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ) :
    (absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode C₀ ρ κ).init =
      (do
        let s₀ ← (ρ.machine κ).init
        return hybridRouterInit ρ κ C₀ s₀) :=
  rfl

/-- Unified `.corrupt i` handler equation for `absorbAdaptiveMachine` across `.static` and
`.adaptive` modes. -/
theorem absorbAdaptiveMachine_handle_inr_corrupt (mode : CorruptionMode)
    (C₀ : Finset (Fin n)) (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveRouterState (ρ.machine κ).State Viewρ n) :
    ((absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode C₀ ρ κ).handle
      (.inr (.corrupt i))).run s =
      if mode = .static ∧ i ∉ s.corrupted then pure (.corrupt none, s)
      else (do
        let s' := corruptHybridState ρ κ i s
        let rep ← ProbOracleComp.query
          (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
            (AdaptiveNetR SubOut NR View₁))
          (.inr (.corrupt i))
        pure (.corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s') rep), s')) := by
  cases mode <;> by_cases hi : i ∈ s.corrupted <;>
    simp [absorbAdaptiveMachine, corruptHybridState, StateT.run, hi]

/-- Project an outer `.party` reply from a composed `AdaptiveNetR`. -/
@[expose] def toOuterPartyReply {View : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) View →
      AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) View₁
  | .party out => .party out
  | _ => .party none

/-- Project an outer `.net (.inl _)` reply from a composed `AdaptiveNetR`. -/
@[expose] def toOuterNetReply {View : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) View →
      AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) View₁
  | .net (.inl r) => .net (.inl r)
  | _ => .party none

/-- Project a subroutine `.party` reply from a composed `AdaptiveNetR`. -/
@[expose] def toSubPartyReply {Viewρ : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₂) →
      AdaptiveNetR SubOut NR View₂
  | .net (.inr (.inl out)) => .party out
  | _ => .party none

/-- Project a subroutine `.net` reply from a composed `AdaptiveNetR`. -/
@[expose] def toSubNetReply {Viewρ : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₂) →
      AdaptiveNetR SubOut NR View₂
  | .net (.inr (.inr r)) => .net r
  | _ => .party none

/-- Project a subroutine `.corrupt` reply from a composed `AdaptiveNetR`. -/
@[expose] def toSubCorruptReply {Viewρ : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₂) →
      AdaptiveNetR SubOut NR View₂
  | .corrupt (some rep) => .corrupt (some rep.current.sub)
  | _ => .corrupt none

/-- Lift a subroutine-simulator network computation into the composed network port, gating
`.corrupt` queries by `expectedC`. -/
@[expose] def liftSimSubNet (expectedC : Finset (Fin n))
    (program :
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) α) :
    ProbOracleComp
      (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))) α :=
  let spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
    (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))
  OracleComp.interpret
    (sumHandler (fun k => OracleComp.query (spec := probOracleSpec spec) (Sum.inl k))
      fun
        | .party j subX => toSubPartyReply <$> ProbOracleComp.query (spec := spec)
            (.net (.inr (.inl (j, subX))))
        | .net nq => toSubNetReply <$> ProbOracleComp.query (spec := spec) (.net (.inr (.inr nq)))
        | .corrupt j =>
            if j ∈ expectedC then
              toSubCorruptReply <$> ProbOracleComp.query (spec := spec) (.corrupt j)
            else pure (.corrupt none))
    program

/-- A returned value passes through `liftSimSubNet` unchanged. -/
@[simp] theorem liftSimSubNet_pure (expectedC : Finset (Fin n)) (a : α) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (NQ₂ := NQ₂) (NR₂ := NR₂) (Viewρ := Viewρ)
      (View₂ := View₂) expectedC (pure a) = pure a :=
  rfl

/-- Sequencing a subroutine-simulator network computation commutes with `liftSimSubNet`. -/
@[simp] theorem liftSimSubNet_bind (expectedC : Finset (Fin n))
    (program :
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) α)
    (next : α →
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) β) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) expectedC (program >>= next) =
      liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := Viewρ) expectedC program >>= fun a =>
          liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
            (Viewρ := Viewρ) expectedC (next a) :=
  OracleComp.interpret_bind _ _ _

/-- A private coin draw passes through `liftSimSubNet` unchanged. -/
@[simp] theorem liftSimSubNet_sample (expectedC : Finset (Fin n))
    (program : ProbComp α) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (NQ₂ := NQ₂) (NR₂ := NR₂) (Viewρ := Viewρ)
      (View₂ := View₂) expectedC (ProbOracleComp.sample program) =
      ProbOracleComp.sample program := by
  dsimp only [liftSimSubNet]
  exact (ProbOracleComp.interpret_sample _ _ program).trans
    (OracleComp.substitute_eq_interpret _ _).symm

/-- A subroutine `.party` query under `liftSimSubNet` routes through `.net (.inr (.inl _))`. -/
@[simp] theorem liftSimSubNet_query_party (expectedC : Finset (Fin n))
    (j : Fin n) (subX : SubIn) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (NQ₂ := NQ₂) (NR₂ := NR₂) (Viewρ := Viewρ) (View₂ := View₂) expectedC
      (ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
        (.party j subX)) =
      (toSubPartyReply <$>
        ProbOracleComp.query
          (spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
          (.net (.inr (.inl (j, subX))))) :=
  OracleComp.interpret_query _ _

/-- A subroutine `.net` query under `liftSimSubNet` routes through `.net (.inr (.inr _))`. -/
@[simp] theorem liftSimSubNet_query_net (expectedC : Finset (Fin n)) (nq : NQ₂) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (NR₂ := NR₂) (Viewρ := Viewρ) (View₂ := View₂)
      expectedC
      (ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
        (.net nq)) =
      (toSubNetReply <$>
        ProbOracleComp.query
          (spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
          (.net (.inr (.inr nq)))) :=
  OracleComp.interpret_query _ _

/-- A `.corrupt` query under `liftSimSubNet` forwards `.corrupt j` when `j ∈ expectedC` and
returns `.corrupt none` otherwise. -/
@[simp] theorem liftSimSubNet_query_corrupt (expectedC : Finset (Fin n))
    (j : Fin n) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (NQ₂ := NQ₂) (NR₂ := NR₂) (Viewρ := Viewρ)
      (View₂ := View₂) expectedC
      (ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
        (.corrupt j)) =
      (if j ∈ expectedC then
        toSubCorruptReply <$>
          ProbOracleComp.query
            (spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
              (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
            (.corrupt j)
      else pure (.corrupt none)) :=
  OracleComp.interpret_query _ _

/-- Composed simulator machine wrapping subroutine dummy simulator `S_D` and tracking expected
corruptions starting from `C₀`. -/
@[expose] def adaptiveHybridSimMachine (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (S_D : Machine (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
      (netSpec (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))) :
    Machine
      (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
      (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁))) where
  State := S_D.State × Finset (Fin n)
  init := do
    let sS ← S_D.init
    return (sS, C₀)
  handle
    | .party i x => StateT.lift (toOuterPartyReply <$> ProbOracleComp.query (spec := netSpec
        (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
        (.party i x))
    | .net (.inl q) => StateT.lift (toOuterNetReply <$> ProbOracleComp.query (spec := netSpec
        (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
        (.net (.inl q)))
    | .net (.inr q) => fun s => do
        let (r, sS') ← liftSimSubNet s.2 ((S_D.handle (routedToAdaptiveNetQ q)).run s.1)
        pure (.net (.inr (AdaptiveNetR.toRoutedNetR r)), (sS', s.2))
    | .corrupt i => fun s =>
        match mode with
        | .static =>
            if i ∈ s.2 then do
              let (r, sS') ← liftSimSubNet s.2 ((S_D.handle (.corrupt i)).run s.1)
              let outerRep ← ProbOracleComp.query (spec := netSpec
                (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
                (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
                (AdaptiveNetQ.corrupt i)
              pure (.corrupt (combineSimCorruptRep r outerRep), (sS', s.2))
            else pure (.corrupt none, s)
        | .adaptive => do
            let C' := insert i s.2
            let (r, sS') ← liftSimSubNet C' ((S_D.handle (.corrupt i)).run s.1)
            let outerRep ← ProbOracleComp.query (spec := netSpec
              (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
              (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
              (AdaptiveNetQ.corrupt i)
            pure (.corrupt (combineSimCorruptRep r outerRep), (sS', C'))

/-- Unified `.corrupt i` handler equation for `adaptiveHybridSimMachine` across `.static` and
`.adaptive` modes. -/
theorem adaptiveHybridSimMachine_handle_corrupt (mode : CorruptionMode)
    (C₀ : Finset (Fin n))
    (S_D : Machine (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
      (netSpec (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)))
    (i : Fin n) (s : S_D.State × Finset (Fin n)) :
    ((adaptiveHybridSimMachine (Viewρ := Viewρ) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      mode C₀ S_D).handle (.corrupt i)).run s =
      if mode = .static ∧ i ∉ s.2 then pure (.corrupt none, s)
      else (do
        let C' := insert i s.2
        let (r, sS') ← liftSimSubNet C' ((S_D.handle (.corrupt i)).run s.1)
        let outerRep ← ProbOracleComp.query (spec := netSpec
          (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
          (AdaptiveNetQ.corrupt i)
        pure (.corrupt (combineSimCorruptRep r outerRep), (sS', C'))) := by
  cases mode <;> by_cases hi : i ∈ s.2 <;>
    simp [adaptiveHybridSimMachine, StateT.run, hi, Finset.insert_eq_of_mem]

/-- The composed simulator for `composeAdaptive ρ π` against `composeAdaptive ρ φ`, built from an
adaptive dummy-adversary simulator `S_D` for `π` against `φ` and initial corruption schedule
`C₀`. -/
@[expose] def adaptiveHybridSim (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) :
    AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂) (NetR ⊕ RoutedNetR SubOut NR₂)
      (AdaptiveHybridView Viewρ View₂)
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)) where
  initial := C₀
  machine κ := adaptiveHybridSimMachine mode (C₀ κ) (S_D.machine κ)

/-- Initial corruption schedule of `adaptiveHybridSim` equals `C₀`. -/
@[simp] theorem adaptiveHybridSim_initial (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) :
    (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ S_D).initial = C₀ :=
  rfl

/-- Machine defining equation for `adaptiveHybridSim`. -/
@[simp] theorem adaptiveHybridSim_machine (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (κ : ℕ) :
    (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ S_D).machine κ =
      adaptiveHybridSimMachine mode (C₀ κ) (S_D.machine κ) :=
  rfl

/-- Initialization step equation for `adaptiveHybridSimMachine`. -/
@[simp] theorem adaptiveHybridSimMachine_init (mode : CorruptionMode)
    (C₀ : Finset (Fin n))
    (S_D : Machine (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
      (netSpec (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))) :
    (adaptiveHybridSimMachine (In := In) (Viewρ := Viewρ) (Out := Out) (NetQ := NetQ)
      (NetR := NetR) mode C₀ S_D).init =
      (do
        let sS ← S_D.init
        return (sS, C₀)) :=
  rfl

/-! ### Budgets -/

/-- The budget `pρ + 1 + pZ * (pρ + 3)` of the status-checked absorbed environment. -/
@[expose] noncomputable def absorbAdaptiveCheckPoly (pZ pρ : Polynomial ℕ) : Polynomial ℕ :=
  pρ + 1 + pZ * (pρ + 3)

/-- Evaluation of `absorbAdaptiveCheckPoly pZ pρ` at security parameter `κ`. -/
@[simp] theorem eval_absorbAdaptiveCheckPoly (pZ pρ : Polynomial ℕ) (κ : ℕ) :
    (absorbAdaptiveCheckPoly pZ pρ).eval κ = pρ.eval κ + 1 + pZ.eval κ * (pρ.eval κ + 3) := by
  simp only [absorbAdaptiveCheckPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat]

/-- Lifting a subroutine party computation via `liftSubParty` preserves query bound `m`. -/
theorem isQueryBounded_liftSubParty {SubIn SubOut AdvQ AdvR : Type}
    {program : ProbOracleComp (partySpec n SubIn SubOut) α} {m : ℕ}
    (h : program.IsQueryBounded m) :
    (liftSubParty (AdvQ := AdvQ) (AdvR := AdvR) program).IsQueryBounded m :=
  OracleComp.IsCostBounded.interpret (fun q => by cases q <;> exact .query _) h

private theorem isQueryBounded_liftSimSubNet (expectedC : Finset (Fin n))
    {program :
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) α}
    {m : ℕ} (h : program.IsQueryBounded m) :
    (liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      expectedC program).IsQueryBounded m := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  rcases q with k | (⟨j, subX⟩ | j | nq)
  · exact .query _
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  · dsimp only [sumHandler]
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
    · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)

/-- Adaptive subroutine replacement preserves polynomial call budgets. -/
theorem composeAdaptive_polyBounded
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : σ.PolyBounded pσ) :
    (composeAdaptive ρ σ).PolyBounded ((pρ + 1) * (pσ + 1) + pσ) := fun κ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  refine ⟨((hσ κ).1.bind fun _ => (hρ κ).1.bind fun _ => .pure _ 0).mono (by nlinarith),
    fun q s => ?_⟩
  have houter (qρ) :
      ((subPartyMachine σ κ).runFrom (((ρ.machine κ).handle qρ).run s.outer.inner)
        s.sub).IsQueryBounded (pρ.eval κ * (pσ.eval κ + 1)) :=
    Machine.isQueryBounded_runFrom (isBounded_subPartyMachine (hσ κ))
      ((hρ κ).2 qρ s.outer.inner) s.sub
  rcases q with ⟨i, x⟩ | (q | (⟨j, subX⟩ | nq))
  · exact ((houter (.inl (i, x))).bind fun _ => .pure _ 0).mono (by nlinarith)
  · exact ((houter (.inr q)).bind fun _ => .pure _ 0).mono (by nlinarith)
  · dsimp only [composeAdaptive, StateT.run]
    split_ifs
    · exact (((hσ κ).2 (.inl (j, subX)) s.sub.inner).bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ _
  · exact (((hσ κ).2 (.inr nq) s.sub.inner).bind fun _ => .pure _ 0).mono (by omega)

/-- Pointwise machine call bound for `absorbAdaptiveMachine`: initialization costs at most `qρ`
and every handler branch costs at most `max qρ 1` (`1` for forwarded subroutine network or
`.corrupt` queries). -/
theorem isBounded_absorbAdaptiveMachine (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) {κ qρ : ℕ}
    (hρ : (ρ.machine κ).IsBounded qρ) :
    (absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode C₀ ρ κ).IsBounded
      (max qρ 1) := by
  refine ⟨(hρ.1.bind fun _ => .pure _ 0).mono (le_max_left _ _), fun q s => ?_⟩
  have hlift (qρ') : (liftSubParty (AdvQ := AdaptiveNetQ n SubIn NQ)
      (AdvR := AdaptiveNetR SubOut NR View₁)
      (((ρ.machine κ).handle qρ').run s.inner)).IsQueryBounded qρ :=
    isQueryBounded_liftSubParty (hρ.2 qρ' s.inner)
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q))
  · dsimp only [absorbAdaptiveMachine, StateT.run]
    split_ifs
    · exact .pure _ _
    · exact ((hlift (.inl (i, x))).bind fun _ => .pure _ 0).mono (le_max_left _ _)
  · exact .pure _ _
  · dsimp only [absorbAdaptiveMachine, StateT.run]
    split_ifs
    · exact ((hlift (.inl (i, x))).bind fun _ => .pure _ 0).mono (le_max_left _ _)
    · exact .pure _ _
  · uc_norm! [absorbAdaptiveMachine_handle_inr_corrupt]
    split_ifs
    · exact .pure _ _
    · exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (le_max_right _ _)
  · exact ((hlift (.inr q)).bind fun _ => .pure _ 0).mono (le_max_left _ _)
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).mono (le_max_right _ _)

/-- Absorbing an adaptive hybrid protocol with budget `pρ` into an environment with budget `pZ`
gives an environment with budget `absorbPoly pZ pρ`. -/
theorem absorbAdaptiveHybrid_polyBounded (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    (absorbAdaptiveHybrid mode C₀ ρ Z).PolyBounded (absorbPoly pZ pρ) := fun κ z => by
  have hM := (isBounded_absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁)
    mode (C₀ κ) ρ (hρ κ)).mono (by omega : max (pρ.eval κ) 1 ≤ pρ.eval κ + 1)
  exact (Machine.isQueryBounded_link hM (hZ κ z)).mono (eval_absorbPoly pZ pρ κ).ge

/-- Pointwise-at-`κ` call budget for `adaptiveHybridSim`: a subroutine dummy simulator bounded
by `qS` at `κ` gives composed simulator budget `qS + 1` at `κ`. -/
theorem adaptiveHybridSim_isBounded_at (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)} {κ qS : ℕ}
    (hS : (S_D.machine κ).IsBounded qS) :
    ((adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ S_D).machine κ).IsBounded (qS + 1) := by
  refine ⟨(hS.1.bind fun _ => .pure _ 0).mono (Nat.le_succ _), fun q ⟨sS, expectedC⟩ => ?_⟩
  rcases q with ⟨i, x⟩ | i | (q | q)
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).mono (by omega)
  · uc_norm! [adaptiveHybridSimMachine_handle_corrupt]
    split_ifs
    · exact .pure _ _
    · exact ((isQueryBounded_liftSimSubNet _ (hS.2 (.corrupt i) sS)).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono le_rfl
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).mono (by omega)
  · exact ((isQueryBounded_liftSimSubNet _ (hS.2 (routedToAdaptiveNetQ q) sS)).bind
      fun _ => .pure _ 0).mono (Nat.le_succ _)

/-- The composed simulator of a subroutine simulator with budget `pS` has budget `pS + 1`. -/
theorem adaptiveHybridSim_polyBounded (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)} {pS : Polynomial ℕ}
    (hS : S_D.PolyBounded pS) :
    (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ S_D).PolyBounded (pS + 1) := fun κ => by
  rw [Polynomial.eval_add, Polynomial.eval_one]
  exact adaptiveHybridSim_isBounded_at mode C₀ (hS κ)

/-- Synchronization condition for `eval_adaptiveExec_compose_sim_of_corruptSync`: `S_D` starts with
`initial = C₀` and every activation preserves `adaptiveRouter mode φ`'s `corrupted` set (`C` on
`.party`/`.net`, and `if mode = .adaptive then insert i C else C` on `.corrupt i`) whenever
`C₀ κ ⊆ C`. -/
@[expose] def AdaptiveAdversary.CorruptSync (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) : Prop :=
  S_D.initial = C₀ ∧
    ∀ (κ : ℕ) (q : AdaptiveNetQ n SubIn NQ₁) (sS : (S_D.machine κ).State)
      (rs : AdaptiveRouterState (φ.machine κ).State View₂ n),
      C₀ κ ⊆ rs.corrupted →
      ∀ x ∈ (closeEval ((adaptiveRouter mode φ κ (C₀ κ)).runFrom
        (liftAdaptiveNet (((S_D.machine κ).handle q).run sS)) rs)).support,
        x.2.corrupted =
          match q with
          | .corrupt i => if mode = .adaptive then insert i rs.corrupted else rs.corrupted
          | _ => rs.corrupted

end Cslib.Crypto.Protocols.UC
