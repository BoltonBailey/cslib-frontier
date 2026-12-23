/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.QuoteGame
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Attestation
public import CslibFrontier.Crypto.Protocols.UC.HybridFunctionality
public import Mathlib.Data.FinEnum
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Platform Quote-Signing Protocol (`piAttest`), Simulator, UC Security, and Rollback Game

This module defines the real two-party UC platform quote-signing and sealed-storage protocol
`piAttest S H` and its black-box simulator `attestSim S H` against the local, non-executing ideal
functionality `fplatQuote` of `CslibFrontier/Crypto/Protocols/UC/Functionality/Attestation.lean`,
proves concrete UC security steps for both corrupted-platform (`0 ∈ C`) and honest-platform
(`0 ∉ C`) executions, establishes honest-run completeness, and ships a checked oracle-PPT
state-rollback witness separating `fplatQuoteNoCounter` from `fplatQuote` in the standalone
sealed-storage rollback game.

The protocol is factored as `piAttest S H := attestHybrid.close (fun κ _ => attestResource S H κ)`,
mirroring `sigProtocol` in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean`:
`attestHybrid` maintains the write-once enclave-tag registry, sealed-blob store, and pull-exchange
slots (`AttestSlots`), while `attestResource S H κ` holds the hardware keys `AttestKeys` and
handles parameter reads, measured quote signing, and verification (with no enclave execution).

## Corruption scope and tracked follow-up

Static corruption `0 ∈ C` in `piAttest` is routed through `corruptRouter C`: it grants the
adversary control of party `0`'s inputs and outputs (via `.inl (0, x)` on the network port) without
directly exposing `keys.sk` (matching `sigProtocol`), while `fplatQuote` sets
`platformCorrupt := decide (0 ∈ C)` and disables unforgeability rule 2 of `AttestState.verdict`
when `platformCorrupt = true` (modeling full hardware-platform compromise rather than an untrusted
host OS over intact hardware). Word ports
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/Ports.lean`), the strict
oracle-PPT cut forger `attestCutForger`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/ForgerCertificate.lean`), the
concrete certified-forger advantage bound `advantage_piAttest_le_quoteForge`, and computational UC
closeness `attest_close` under `Computational.ProtocolCap`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/Realize.lean`) establish
computational UC closeness (`Computational.Close`); profile-restricted
`UC.Computational.EmulatesOn` (requiring a `PPTCertificate` for `attestSim`) and Byzantine
corruption exposing `keys.sk` remain tracked in #5293 and #8377.

## Main definitions

* `AttestNetQ`, `AttestNetR`, `AttestResQ`, `attestResSpec`, `attestHybrid`, `attestResource`,
  `piAttest`: network/resource ports, scheduling machine, private hardware-key resource, and real
  two-party UC platform quote-signing protocol.
* `attestSim`: black-box UC simulator for the dummy adversary against `fplatQuote`.
* `attestResDefault`, `AttestForgeState`, `attestForgeMachine`: quote-forger resource machine used
  for honest-platform (`0 ∉ C`) UC security.
* `attestHonestEnv`: honest UC completeness environment.
* `StorageOp`, `storageOracle`, `RollbackAdversary`, `encRollbackOutput`, `rollbackGame`,
  `rollbackAdversary`: sealed-storage rollback game and explicit 4-step oracle-PPT attacker.

## Main results

* `eval_exec_piAttest_of_mem`: corrupted-platform (`0 ∈ C`) exact `0`-error UC equivalence between
  `piAttest S H` and `fplatQuote` with `compSim (attestSim S H) A`, for every adversary `A` and
  environment `Z`.
* `closeTo_exec_piAttest_of_notMem`: honest-platform (`0 ∉ C`) per-input `CloseTo` coupling between
  `piAttest S H` and `fplatQuote` with `compSim (attestSim S H) A`, bounded by the probability that
  `attestForgeMachine` latches a fresh verifying quote under `attestQuoteOracle`.
* `eval_exec_piAttest_honest_complete`, `eval_exec_fplatQuote_honest_complete`: honest-execution
  completeness `1` in both real and ideal worlds.
* `isOraclePPT_rollbackAdversary`, `eval_rollbackGame_noCounter`, `not_rollbackSecure_noCounter`,
  `eval_rollbackGame_fplatQuote`, `rollbackSecure_fplatQuote`: exact oracle rollback advantage `1`
  on `fplatQuoteNoCounter` vs `0` for every adversary on `fplatQuote`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and emulation.
* Background context: R. Pass, E. Shi, and F. Tramèr, *Formal Abstractions for Attested Execution
  Secure Processors*, EUROCRYPT 2017.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc)
open scoped ENNReal NNReal

/-! ### Real UC attestation protocol `piAttest` and simulator `attestSim` -/

/-- Network queries of the real UC attestation protocol `piAttest`. -/
inductive AttestNetQ : Type
  | getParams
  | listEnclaves
  | tickAttest
  | tickVerify
  deriving DecidableEq, Repr

/-- Network replies of `piAttest`. -/
inductive AttestNetR : Type
  | params (pk hk : List Bool)
  | enclaveList (views : List (List Bool × EnclaveView))
  | ack
  deriving DecidableEq, Repr

/-- Calls to the private hardware-key resource of `piAttest`. -/
inductive AttestResQ : Type
  | getParams
  | sign (stmt : QuoteClaim)
  | verify (stmt : QuoteClaim) (quote : List Bool)
  deriving DecidableEq, Repr

/-- Replies of the private hardware-key resource. -/
abbrev attestResSpec : AttestResQ → Type
  | .getParams => List Bool × List Bool
  | .sign _ => Option (List Bool)
  | .verify .. => Bool

/-- Scheduling machine of `piAttest`: reuses `AttestSlots.onInput true` on party ports and calls
the private hardware-key resource on network parameter, signing, and verification ticks. -/
def attestHybrid :
    HybridFunctionality 2 AttestInput AttestOutput AttestNetQ AttestNetR attestResSpec where
  State := AttestSlots
  init _ _ := pure {}
  onInput i x p := pure (p.onInput true i x)
  onBackdoor
    | .getParams => fun p => do
      let (pk, hk) ← ProbOracleComp.query (spec := attestResSpec) .getParams
      return (.params pk hk, p)
    | .listEnclaves => fun p => pure (.enclaveList p.enclaveViews, p)
    | .tickAttest => fun p =>
      match p.pendingAttest with
      | some stmt => do
        let r : Option (List Bool) ← ProbOracleComp.query (spec := attestResSpec) (.sign stmt)
        return (.ack, match r with
          | some sig => { p with pendingAttest := none, quoteOut := some sig }
          | none => p)
      | none => pure (.ack, p)
    | .tickVerify => fun p =>
      match p.pendingVerify with
      | some (stmt, quote) => do
        let ok : Bool ← ProbOracleComp.query (spec := attestResSpec) (.verify stmt quote)
        return (.ack, { p with pendingVerify := none, verifyOut := some ok })
      | none => pure (.ack, p)

/-- Private hardware-key resource of `piAttest S H` at security parameter `κ`. -/
noncomputable def attestResource (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) :
    Machine OracleSpec.empty attestResSpec where
  State := AttestKeys
  init := attestKeyGen S κ
  handle
    | .getParams => fun keys => pure ((keys.pk, keys.hk), keys)
    | .sign stmt => fun keys => do
      let sig ← ProbOracleComp.sample (attestSign S H keys.hk keys.sk stmt)
      return (some sig, keys)
    | .verify stmt quote => fun keys =>
      pure (attestVerify S H keys.hk keys.pk stmt quote, keys)

/-- Real two-party UC platform quote-signing and sealed-storage protocol `piAttest S H`. -/
noncomputable def piAttest (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) :
    Protocol 2 AttestInput AttestOutput AttestNetQ AttestNetR :=
  attestHybrid.close fun κ _ => attestResource S H κ

/-- Black-box UC simulator `attestSim S H` for the dummy adversary against `fplatQuote`. -/
noncomputable def attestSim (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) :
    ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR) := fun κ _ =>
  { State := AttestKeys
    init := attestKeyGen S κ
    handle
      | .inl p => fun keys => do
        let r ← queryNet (.inl p)
        return (match r with | .inl out => .inl out | .inr _ => .inl none, keys)
      | .inr .getParams => fun keys => pure (.inr (.params keys.pk keys.hk), keys)
      | .inr .listEnclaves => fun keys => do
        let r ← queryNet (.inr .listEnclaves)
        return (match r with | .inr (.enclaveList v) => .inr (.enclaveList v) | _ => .inr .ack,
          keys)
      | .inr .tickAttest => fun keys => do
        let r ← queryNet (.inr .pollAttest)
        match r with
        | .inr (.attestPending (some stmt)) =>
          let sig ← ProbOracleComp.sample (attestSign S H keys.hk keys.sk stmt)
          let _ ← queryNet (.inr (.deliverQuote sig))
          return (.inr .ack, keys)
        | _ => return (.inr .ack, keys)
      | .inr .tickVerify => fun keys => do
        let r ← queryNet (.inr .pollVerify)
        match r with
        | .inr (.verifyPending (some (stmt, quote))) =>
          let _ ← queryNet (.inr (.deliverVerify (attestVerify S H keys.hk keys.pk stmt quote)))
          return (.inr .ack, keys)
        | _ => return (.inr .ack, keys) }

/-! ### Quote-forger resource machine `attestForgeMachine` -/

/-- Default reply of `attestResSpec` after a quote forgery has been latched. -/
def attestResDefault : (q : AttestResQ) → attestResSpec q
  | .getParams => ([], [])
  | .sign _ => none
  | .verify .. => false

/-- Bookkeeping state of `attestForgeMachine`: queried statements and first latched forgery. -/
structure AttestForgeState : Type where
  /-- Statements forwarded to the quote-signing oracle, newest first. -/
  quoted : List QuoteClaim := []
  /-- First accepted `(stmt, quote)` whose `stmt` was never forwarded to the signing oracle. -/
  latch : Option (QuoteClaim × List Bool) := none
  deriving DecidableEq, Repr

/-- Forger resource machine answering `attestHybrid` using `(pk, hk)` and the external quote
oracle until a fresh verifying quote is latched, after which it returns `attestResDefault`. -/
def attestForgeMachine (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (pk hk : List Bool) : Machine (fun _ : Unit × List Bool => List Bool) attestResSpec where
  State := AttestForgeState
  init := pure {}
  handle
    | .getParams => fun f => pure (if f.latch.isSome then ([], []) else (pk, hk), f)
    | .sign stmt => fun f =>
      if !f.latch.isSome then do
        let sig ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encQuoteClaim stmt)
        return (some sig, { f with quoted := stmt :: f.quoted })
      else pure (none, f)
    | .verify stmt quote => fun f =>
      if f.latch.isSome then pure (false, f)
      else
        let ok := attestVerify S H hk pk stmt quote
        pure (ok, if ok && !f.quoted.contains stmt then { f with latch := some (stmt, quote) }
          else f)

/-! ### Joint resource coupling for `piAttest` vs `fplatQuote` -/

private structure AttestJoint extends AttestForgeState where
  led : AttestState

private def attestJointInit (c : Bool) : AttestJoint := { led := { platformCorrupt := c } }

private def attestJoint (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (keys : AttestKeys) :
    (q : AttestResQ) → AttestJoint → ProbComp ((attestResSpec q × attestResSpec q) × AttestJoint)
  | .getParams, ω => pure (((keys.pk, keys.hk), (keys.pk, keys.hk)), ω)
  | .sign stmt, ω => do
    let sig ← attestSign S H keys.hk keys.sk stmt
    return ((some sig, if ω.led.acceptsQuote stmt sig then some sig else none),
      { ω with
        quoted := stmt :: ω.quoted
        led := if ω.led.acceptsQuote stmt sig then
          { ω.led with quoteLog := (stmt, sig) :: ω.led.quoteLog } else ω.led })
  | .verify stmt quote, ω =>
    let ok := attestVerify S H keys.hk keys.pk stmt quote
    pure ((ok, (ω.led.verdict stmt quote ok).1),
      { ω with
        led := { ω.led with verifyTable := (ω.led.verdict stmt quote ok).2 }
        latch := if ω.latch.isNone && ok && !ω.quoted.contains stmt then
          some (stmt, quote) else ω.latch })

private noncomputable def attestLedger (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty attestResSpec where
  State := AttestKeys × AttestJoint
  init := do
    let keys ← attestKeyGen S κ
    return (keys, attestJointInit (decide ((0 : Fin 2) ∈ C)))
  handle q := fun (keys, ω) =>
    ProbOracleComp.sample ((fun ((_, a), ω') => (a, (keys, ω'))) <$> attestJoint S H keys q ω)

private noncomputable def attestRealStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (keys : AttestKeys) (q : AttestResQ)
    (ω : AttestJoint) : PMF (attestResSpec q × AttestJoint) :=
  (attestJoint S H keys q ω).eval.map fun ((a, _), ω') => (a, ω')

private noncomputable def attestIdealStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (keys : AttestKeys) (q : AttestResQ)
    (ω : AttestJoint) : PMF (attestResSpec q × AttestJoint) :=
  (attestJoint S H keys q ω).eval.map fun ((_, a), ω') => (a, ω')

private theorem eval_run_attestLedger (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2))
    {α : Type} (P : ProbOracleComp attestResSpec α) :
    ((attestLedger S H κ C).run P).eval = (attestKeyGen S κ).eval.bind fun keys =>
      (ProbOracleComp.runWith (attestIdealStep S H keys) P
        (attestJointInit (decide ((0 : Fin 2) ∈ C)))).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith]
  simp only [attestLedger, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  have step : ∀ q ω, (attestIdealStep S H keys q ω).map (fun (a, ω') => (a, (keys, ω'))) =
      Machine.closeEval (((attestLedger S H κ C).handle q).run (keys, ω)) := fun q ω =>
    (PMF.map_comp _ _ _).trans
      ((Machine.closeEval_sample _).trans (ProbComp.eval_map _ _)).symm
  exact (ProbOracleComp.runWith_map_fst_of_represent _ _
    (fun ω : AttestJoint => (keys, ω)) step P _).symm

private theorem eval_run_attestResource (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (c : Bool)
    {α : Type} (P : ProbOracleComp attestResSpec α) :
    ((attestResource S H κ).run P).eval = (attestKeyGen S κ).eval.bind fun keys =>
      (ProbOracleComp.runWith (attestRealStep S H keys) P (attestJointInit c)).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith]
  simp only [attestResource, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  have step : ∀ q ω, (attestRealStep S H keys q ω).map (fun (a, _) => (a, keys)) =
      Machine.closeEval (((attestResource S H κ).handle q).run keys) := fun q ω => by
    rcases q with _ | stmt | ⟨stmt, quote⟩ <;>
      uc_norm [attestRealStep, attestJoint, attestResource, StateT.run]
  exact (ProbOracleComp.runWith_map_fst_of_represent _ _
    (fun _ : AttestJoint => keys) step P (attestJointInit c)).symm

section

attribute [local uc_norm] Machine.comp routeCorrupt corruptRouter routeNet liftAdversary liftNet
  Machine.liftRight execMachine HybridFunctionality.toMachine IdealFunctionality.toProtocol
  attestHybrid attestSim attestLedger fplatQuote fplatQuoteWith attestJointInit attestJoint
  fplatQuoteOnBackdoor fplatQuoteOnInputWith AttestSlots.enclaveViews StateT.lift
  Equiv.prodAssoc_apply

private theorem eval_exec_fplatQuote_attestSim (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2))
    (Z : Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR)) (κ : ℕ) (z : List Bool) :
    (exec fplatQuote.toProtocol (attestSim S H) C Z κ z).eval =
      ((attestLedger S H κ C).run
        ((routeCorrupt C (attestHybrid.toMachine κ C)).link (Z κ z))).eval := by
  rw [← Machine.run_comp]
  symm
  refine SSP.eval_run_eq_of_represent
    ((routeCorrupt C (attestHybrid.toMachine κ C)).comp (attestLedger S H κ C))
    (execMachine fplatQuote.toProtocol (attestSim S H) κ C)
    (fun st => (st.2.1, { st.2.2.led with toAttestSlots := st.1 })) ?_ ?_ (Z κ z)
  · simp only [uc_norm, pmf_norm]
  · rintro (⟨i, x⟩ | ⟨i, x⟩ | (_ | _ | _ | _)) ⟨p, keys, ω⟩
    on_goal 1 => by_cases hi : i ∈ C
    on_goal 3 => by_cases hi : i ∈ C
    on_goal 7 => cases hp : p.pendingAttest
    on_goal 9 => cases hp : p.pendingVerify
    all_goals
      simp only [uc_norm, pmf_norm, ↓reduceIte, *]
      simp only [StateT.run]
      simp only [uc_norm, pmf_norm, ↓reduceIte, *]
      try simp only [StateT.run]
      try simp only [uc_norm, pmf_norm, *]
      try simp only [StateT.run]
      try simp only [uc_norm, pmf_norm, *]
      try rfl
    refine congrArg (PMF.bind _) (funext fun sig => ?_)
    cases hacc : ω.led.acceptsQuote _ sig
    · simp only [AttestState.acceptsQuote] at hacc ⊢
      simp only [hacc, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [AttestState.acceptsQuote] at hacc ⊢
      simp only [hacc, ↓reduceIte]
      rfl

end

private structure AttestGood (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (keys : AttestKeys) (ω : AttestJoint) : Prop where
  pairs : ∀ stmt sig, (stmt, sig) ∈ ω.led.quoteLog →
    attestVerify S H keys.hk keys.pk stmt sig = true
  logged : ∀ stmt ∈ ω.quoted, hasQuotedStmt ω.led.quoteLog stmt = true
  table : ∀ ok stmt sig, (ok, stmt, sig) ∈ ω.led.verifyTable →
    ok = attestVerify S H keys.hk keys.pk stmt sig

private def AttestJInv (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (keys : AttestKeys) (c : Bool) (ω : AttestJoint) : Prop :=
  ω.led.platformCorrupt = c ∧ (AttestGood S H keys ω ∨ (c = false ∧ ω.latch.isSome))

private theorem attestJInv_init (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (keys : AttestKeys) (c : Bool) : AttestJInv S H keys c (attestJointInit c) :=
  ⟨rfl, Or.inl ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ _ _ h => (List.not_mem_nil h).elim⟩⟩

private theorem attestJoint_mono (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (keys : AttestKeys) (q : AttestResQ) (ω : AttestJoint) :
    ∀ x ∈ (attestJoint S H keys q ω).eval.support,
      x.2.led.platformCorrupt = ω.led.platformCorrupt ∧ (ω.latch.isSome → x.2.latch.isSome) ∧
        (ω.latch = none → ∀ st sig, x.2.latch = some (st, sig) →
          attestVerify S H keys.hk keys.pk st sig = true ∧ x.2.quoted.contains st = false) := by
  intro x hx
  rcases q with _ | stmt | ⟨stmt, quote⟩ <;>
    simp only [attestJoint] at hx <;>
    supp_cases hx
  · exact ⟨rfl, id, fun hl _ _ h => by cases hl.symm.trans h⟩
  · refine ⟨?_, id, fun hl _ _ h => by cases hl.symm.trans h⟩
    dsimp only
    split_ifs <;> rfl
  · refine ⟨rfl, fun h => ?_, fun hl st sg h => ?_⟩
    · dsimp only
      split_ifs <;> first | rfl | exact h
    · dsimp only at h ⊢
      by_cases hcond : (ω.latch.isNone && attestVerify S H keys.hk keys.pk stmt quote &&
        !ω.quoted.contains stmt) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h12, hnc⟩ := Bool.and_eq_true_iff.mp hcond
        obtain ⟨-, hv⟩ := Bool.and_eq_true_iff.mp h12
        rw [← h.1, ← h.2]
        exact ⟨hv, (Bool.not_eq_true' _).mp hnc⟩
      · simp only [hcond] at h
        cases hl.symm.trans h

private theorem attestJoint_inv (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    {κ : ℕ} {keys : AttestKeys} (hkeys : keys ∈ (attestKeyGen S κ).eval.support) (c : Bool)
    (q : AttestResQ) (ω : AttestJoint) (hω : AttestJInv S H keys c ω) :
    ∀ x ∈ (attestJoint S H keys q ω).eval.support,
      AttestJInv S H keys c x.2 ∧ (x.1.1 = x.1.2 ∨ (c = false ∧ x.2.latch.isSome)) := by
  intro x hx
  obtain ⟨hmc, hml, -⟩ := attestJoint_mono S H keys q ω x hx
  obtain ⟨hc, hω⟩ := hω
  by_cases hbad : c = false ∧ ω.latch.isSome
  · exact ⟨⟨hmc.trans hc, Or.inr ⟨hbad.1, hml hbad.2⟩⟩, Or.inr ⟨hbad.1, hml hbad.2⟩⟩
  have hgood : AttestGood S H keys ω := hω.resolve_right hbad
  rcases q with _ | stmt | ⟨stmt, quote⟩ <;>
    simp only [attestJoint] at hx <;>
    supp_cases hx
  · exact ⟨⟨hc, Or.inl hgood⟩, Or.inl rfl⟩
  · rename_i sig hsig
    have hver : attestVerify S H keys.hk keys.pk stmt sig = true :=
      attestVerify_attestSign S H hkeys stmt hsig
    have hacc : ω.led.acceptsQuote stmt sig = true := AttestState.acceptsQuote_iff.2 fun hfl => by
      have ht := hgood.table false stmt sig (mem_of_lookupAttestVerify hfl)
      rw [hver] at ht
      cases ht
    refine ⟨⟨hmc.trans hc, Or.inl ?_⟩, Or.inl (by simp only [hacc, ↓reduceIte])⟩
    simp only [hacc, ↓reduceIte]
    refine ⟨fun st sg hm => ?_, fun st hm => ?_, hgood.table⟩
    · rcases List.mem_cons.mp hm with he | hold
      · exact (Prod.mk.inj he).1 ▸ (Prod.mk.inj he).2 ▸ hver
      · exact hgood.pairs st sg hold
    · rcases List.mem_cons.mp hm with rfl | hold
      · exact hasQuotedStmt_iff.2 ⟨sig, List.mem_cons_self ..⟩
      · obtain ⟨sg, hsg'⟩ := hasQuotedStmt_iff.1 (hgood.logged st hold)
        exact hasQuotedStmt_iff.2 ⟨sg, List.mem_cons_of_mem _ hsg'⟩
  · have tcons : ∀ a : Bool, a = attestVerify S H keys.hk keys.pk stmt quote → ∀ b st sg,
        (b, st, sg) ∈ (a, stmt, quote) :: ω.led.verifyTable →
        b = attestVerify S H keys.hk keys.pk st sg := fun a ha b st sg hm => by
      rcases List.mem_cons.mp hm with he | hold
      · obtain ⟨rfl, rfl, rfl⟩ := by simpa [Prod.mk.injEq] using he
        exact ha
      · exact hgood.table b st sg hold
    rcases ω.led.verdict_spec stmt quote (attestVerify S H keys.hk keys.pk stmt quote) with
      ⟨hm, he⟩ | ⟨hnc, hno, he⟩ | ⟨-, -, ⟨b, hl, he⟩ | ⟨-, he⟩⟩ <;> rw [he]
    · exact ⟨⟨hc, Or.inl ⟨hgood.pairs, hgood.logged, hgood.table⟩⟩,
        Or.inl (hgood.pairs stmt quote hm)⟩
    · cases hok : attestVerify S H keys.hk keys.pk stmt quote
      · exact ⟨⟨hc, Or.inl ⟨hgood.pairs, hgood.logged, tcons false hok.symm⟩⟩, Or.inl rfl⟩
      · have hcf : c = false := hc.symm.trans hnc
        have hln : ω.latch = none := Option.not_isSome_iff_eq_none.mp fun h => hbad ⟨hcf, h⟩
        have hnq : stmt ∉ ω.quoted := fun hmem => by
          obtain ⟨q', hq'⟩ := hasQuotedStmt_iff.1 (hgood.logged stmt hmem)
          exact hno q' hq'
        have hL : (if (ω.latch.isNone && true && !ω.quoted.contains stmt) = true then
            some (stmt, quote) else ω.latch).isSome = true := by
          simp [hln, hnq]
        exact ⟨⟨hc, Or.inr ⟨hcf, hL⟩⟩, Or.inr ⟨hcf, hL⟩⟩
    · exact ⟨⟨hc, Or.inl ⟨hgood.pairs, hgood.logged, hgood.table⟩⟩,
        Or.inl (hgood.table b stmt quote (mem_of_lookupAttestVerify hl)).symm⟩
    · exact ⟨⟨hc, Or.inl ⟨hgood.pairs, hgood.logged, tcons _ rfl⟩⟩, Or.inl rfl⟩

/-! ### Corrupted-platform (`0 ∈ C`) exact UC equivalence -/

/-- **Corrupted-platform exact UC equivalence (`0 ∈ C`):** `piAttest S H` with any adversary `A`
and `fplatQuote` with `compSim (attestSim S H) A` induce identical output distributions for every
`Z`. -/
theorem eval_exec_piAttest_of_mem (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (piAttest S H) A C Z κ z).eval =
      (exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ z).eval := by
  rw [exec_compSim, eval_exec_fplatQuote_attestSim, piAttest, HybridFunctionality.exec_close,
    eval_run_attestResource S H κ true, eval_run_attestLedger, decide_eq_true h0]
  refine PMF.bind_congr_on_support _ _ _ fun keys hk => ?_
  have preserve : ∀ q ω, AttestJInv S H keys true ω → ∀ a ω',
      (a, ω') ∈ (attestRealStep S H keys q ω).support → AttestJInv S H keys true ω' := by
    intro q ω hω a ω' hmem
    obtain ⟨x, hx, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    rw [← (Prod.mk.inj he).2]
    exact (attestJoint_inv S H hk true q ω hω x hx).1
  have step : ∀ q ω, AttestJInv S H keys true ω →
      (attestRealStep S H keys q ω).map (fun (a, ω') => (a, id ω')) =
        attestIdealStep S H keys q (id ω) := by
    intro q ω hω
    rw [attestRealStep, attestIdealStep, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨aR, aI⟩, ω'⟩ hx => ?_
    rcases (attestJoint_inv S H hk true q ω hω _ hx).2 with h | ⟨⟨⟩, -⟩
    exact congrArg (fun a => PMF.pure (a, ω')) h
  exact ProbOracleComp.runWith_map_fst_of_invariant _ _ id (AttestJInv S H keys true)
    preserve step _ (attestJointInit true) (attestJInv_init S H keys true)

/-! ### Honest-platform (`0 ∉ C`) concrete UC advantage bounds -/

private noncomputable def attestFrozenStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (keys : AttestKeys) (q : AttestResQ)
    (ω : AttestJoint) : PMF (attestResSpec q × AttestJoint) :=
  if ω.latch.isSome then PMF.pure (attestResDefault q, ω) else attestRealStep S H keys q ω

private def attestForgeWins (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (keys : AttestKeys) (f : AttestForgeState) : Bool :=
  let cand := f.latch.getD ({ eid := [], prog := [], inp := [], out := [] }, [])
  !f.quoted.contains cand.1 && attestVerify S H keys.hk keys.pk cand.1 cand.2

private theorem runWith_runFrom_attestForgeMachine (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (keys : AttestKeys)
    {α : Type} (P : ProbOracleComp attestResSpec α) :
    ProbOracleComp.runWith (fun q l => (attestQuoteOracle S H keys.hk keys.sk q l).eval)
        ((attestForgeMachine S H keys.pk keys.hk).runFrom P ({} : AttestForgeState)) [] =
      (ProbOracleComp.runWith (attestFrozenStep S H keys) P (attestJointInit false)).map
        (fun y => ((y.1, y.2.toAttestForgeState), y.2.quoted.map encQuoteClaim) :
          α × AttestJoint →
            (α × (attestForgeMachine S H keys.pk keys.hk).State) × List (List Bool)) := by
  have step : ∀ (q : AttestResQ) (ω : AttestJoint),
      (attestFrozenStep S H keys q ω).map
          (fun (a, ω') => (a, (ω'.toAttestForgeState, ω'.quoted.map encQuoteClaim))) =
        (ProbOracleComp.runWith (fun q l => (attestQuoteOracle S H keys.hk keys.sk q l).eval)
          (((attestForgeMachine S H keys.pk keys.hk).handle q).run ω.toAttestForgeState)
          (ω.quoted.map encQuoteClaim)).map (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) := by
    rintro (_ | stmt | ⟨stmt, quote⟩) ⟨⟨quoted, _ | l⟩, led⟩ <;>
      simp only [attestFrozenStep, attestRealStep, attestJoint, attestForgeMachine,
        attestResDefault, attestQuoteOracle, decQuoteClaim.decode_enc, StateT.run,
        Option.isSome_none, Option.isSome_some, Option.isNone_none, Bool.not_false, Bool.not_true,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte, pmf_norm,
        ProbOracleComp.runWith_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        List.map_cons]
    split_ifs <;> rfl
  exact (ProbOracleComp.runWith_run_interpret (Hidden := AttestForgeState)
    (attestForgeMachine S H keys.pk keys.hk).handle _ P {} []).trans
      ((congrArg (PMF.map _) (ProbOracleComp.runWith_map_state (attestFrozenStep S H keys) _
        (fun ω : AttestJoint => (ω.toAttestForgeState, ω.quoted.map encQuoteClaim)) step P
        (attestJointInit false)).symm).trans (PMF.map_comp _ _ _))

private theorem attestLatch_le_forgeWins (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (keys : AttestKeys) {α : Type}
    (P : ProbOracleComp attestResSpec α) :
    (ProbOracleComp.runWith (attestRealStep S H keys) P (attestJointInit false)).toOuterMeasure
        {y | y.2.latch.isSome} ≤
      ((ProbOracleComp.runWith (attestFrozenStep S H keys) P (attestJointInit false)).map
        fun y => attestForgeWins S H keys y.2.toAttestForgeState) true := by
  let GoodLatch (ω : AttestJoint) : Prop := ∀ st sg, ω.latch = some (st, sg) →
    attestVerify S H keys.hk keys.pk st sg = true ∧ ω.quoted.contains st = false
  have hinv : ∀ q ω, GoodLatch ω → ∀ a ω', (a, ω') ∈ (attestFrozenStep S H keys q ω).support →
      GoodLatch ω' := by
    rintro q ω hω a ω' hmem
    supp_cases hmem [attestFrozenStep, attestRealStep] with ⟨-, rfl, rfl⟩ | ⟨hl, x, hx, rfl, rfl⟩
    · exact hω
    · exact (attestJoint_mono S H keys q ω x hx).2.2 (Option.not_isSome_iff_eq_none.mp hl)
  have hiub : ProbOracleComp.IdenticalUntilBad (attestRealStep S H keys)
      (attestFrozenStep S H keys) (fun ω => ω.latch.isSome) :=
    ProbOracleComp.identicalUntilBad_iff.mpr
      { agree := fun _ _ hω _ _ _ => by
          simp only [attestFrozenStep, hω, Bool.false_eq_true, ↓reduceIte]
        absorb_first := fun q ω hω x hx => by
          supp_cases hx [attestRealStep] with ⟨y, hy, rfl⟩
          exact (attestJoint_mono S H keys q ω y hy).2.1 hω
        absorb_second := fun _ _ hω _ hx => by
          simp only [attestFrozenStep, hω, ↓reduceIte] at hx
          supp_cases hx
          exact hω }
  rw [hiub.bad_eq P, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun ⟨a, ω⟩ ⟨hl, hsupp⟩ => ?_
  obtain ⟨⟨st, sg⟩, hm⟩ : ∃ p, ω.latch = some p := Option.isSome_iff_exists.mp hl
  obtain ⟨hv, hc⟩ := ProbOracleComp.runWith_invariant _ GoodLatch hinv P _
    (fun _ _ h => by cases h) a ω hsupp st sg hm
  simp only [Set.mem_preimage, Set.mem_singleton_iff, attestForgeWins, hm, Option.getD_some, hv,
    hc, Bool.not_false, Bool.and_self]

private theorem closeTo_runWith_real_ideal (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {κ : ℕ} {keys : AttestKeys}
    (hk : keys ∈ (attestKeyGen S κ).eval.support) (P : ProbOracleComp attestResSpec Bool) :
    CloseTo
      ((ProbOracleComp.runWith (attestRealStep S H keys) P (attestJointInit false)).map Prod.fst)
      ((ProbOracleComp.runWith (attestIdealStep S H keys) P (attestJointInit false)).map Prod.fst)
      (((ProbOracleComp.runWith (attestFrozenStep S H keys) P (attestJointInit false)).map
        fun y => attestForgeWins S H keys y.2.toAttestForgeState) true) := by
  have hclose := ProbOracleComp.closeTo_runWith_of_untilBad_inv
    (attestRealStep S H keys) (attestIdealStep S H keys)
    (AttestJInv S H keys false) (fun ω => ω.latch.isSome)
    (fun q ω hω _ a ω' hmem _ => by
      supp_cases hmem [attestRealStep] with ⟨x, hx, rfl, rfl⟩
      exact (attestJoint_inv S H hk false q ω hω x hx).1)
    (fun q ω hω x hx => by
      supp_cases hx [attestRealStep] with ⟨y, hy, rfl⟩
      exact (attestJoint_mono S H keys q ω y hy).2.1 hω)
    (fun q ω hω _ a ω' hω' => by
      simp only [attestRealStep, attestIdealStep, PMF.map_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ (attestJoint S H keys q ω).eval.support
      · rcases (attestJoint_inv S H hk false q ω hω x hx).2 with heq | ⟨-, hbad⟩
        · rw [heq]
        · have hne : x.2 ≠ ω' := fun h => hω' (h ▸ hbad)
          simp only [Prod.mk.injEq, hne.symm, and_false, ↓reduceIte]
      · simp only [(PMF.apply_eq_zero_iff _ _).mpr hx, ite_self])
    P (attestJInv_init S H keys false) (by decide)
  exact (hclose.map Prod.fst).mono (attestLatch_le_forgeWins S H keys P)

/-- **Honest-platform (`0 ∉ C`) concrete UC closeness coupling:** for every adversary `A`,
environment `Z`, corruption set `C` with `0 ∉ C`, security parameter `κ`, and auxiliary input `z`,
the real and ideal executions `exec (piAttest S H) A C Z κ z` and
`exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ z` are `CloseTo`-bounded by the
probability that running `attestForgeMachine` against `absorbAdversary C A Z κ z` under
`attestQuoteOracle` latches a fresh verifying quote. -/
theorem closeTo_exec_piAttest_of_notMem (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    CloseTo (exec (piAttest S H) A C Z κ z).eval
      (exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ z).eval
      (((attestKeyGen S κ).eval.bind fun keys =>
        (ProbOracleComp.runWith (fun q l => (attestQuoteOracle S H keys.hk keys.sk q l).eval)
          ((attestForgeMachine S H keys.pk keys.hk).runFrom
            ((routeCorrupt C (attestHybrid.toMachine κ C)).link (absorbAdversary C A Z κ z))
            ({} : AttestForgeState)) []).map fun ((_, forge), log) =>
          let cand := forge.latch.getD ({ eid := [], prog := [], inp := [], out := [] }, [])
          !log.any (fun raw => decQuoteClaim.decode raw == cand.1) &&
            attestVerify S H keys.hk keys.pk cand.1 cand.2) true) := by
  have hforge (keys : AttestKeys) :
      ((ProbOracleComp.runWith (fun q l => (attestQuoteOracle S H keys.hk keys.sk q l).eval)
          ((attestForgeMachine S H keys.pk keys.hk).runFrom
            ((routeCorrupt C (attestHybrid.toMachine κ C)).link (absorbAdversary C A Z κ z))
            ({} : AttestForgeState)) []).map fun ((_, forge), log) =>
          let cand := forge.latch.getD ({ eid := [], prog := [], inp := [], out := [] }, [])
          !log.any (fun raw => decQuoteClaim.decode raw == cand.1) &&
            attestVerify S H keys.hk keys.pk cand.1 cand.2) =
        (ProbOracleComp.runWith (attestFrozenStep S H keys)
          ((routeCorrupt C (attestHybrid.toMachine κ C)).link (absorbAdversary C A Z κ z))
          (attestJointInit false)).map fun y =>
            attestForgeWins S H keys y.2.toAttestForgeState := by
    rw [runWith_runFrom_attestForgeMachine, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    simp only [Function.comp_def, attestForgeWins, List.any_map, decQuoteClaim.decode_enc,
      List.contains_eq_any_beq]
    congr 4
    funext _
    exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (eq_comm.trans beq_iff_eq.symm))
  simp only [piAttest, HybridFunctionality.exec_close, exec_compSim, eval_exec_fplatQuote_attestSim,
    eval_run_attestLedger, eval_run_attestResource S H κ false, decide_eq_false h0,
    PMF.bind_apply]
  exact CloseTo.bind_right_tsum _ fun keys hk =>
    (hforge keys).symm ▸ closeTo_runWith_real_ideal S H hk _

/-! ### Honest-execution completeness (`piAttest` and `fplatQuote`) -/

/-- Honest UC environment exercising `install → attest → tickAttest → pollQuote → verify →
tickVerify → pollVerify → sealState → unsealState`. -/
def attestHonestEnv :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR) := fun _ _ => do
  let rInst ← queryParty (0 : Fin 2) (.install [true] [false])
  let _ ← queryParty (0 : Fin 2) (.attest [true] [true, false] [false, true])
  let _ ← queryAdv (.inr .tickAttest)
  let rQuote ← queryParty (0 : Fin 2) .pollQuote
  match rQuote with
  | some (.quote sig) =>
    let stmt : QuoteClaim :=
      { eid := [true], prog := [false], inp := [true, false], out := [false, true] }
    let _ ← queryParty (1 : Fin 2) (.verify stmt sig)
    let _ ← queryAdv (.inr .tickVerify)
    let rVer ← queryParty (1 : Fin 2) .pollVerify
    let rSeal ← queryParty (0 : Fin 2) (.sealState [true] [true, true])
    match rSeal with
    | some (.sealed (some blob)) =>
      let rUnseal ← queryParty (0 : Fin 2) (.unsealState [true] blob)
      return (rInst == some (.installed true)) &&
        (rVer == some (.verified true)) &&
        (rUnseal == some (.unsealed (some [true, true])))
    | _ => return false
  | _ => return false

/-- Real-world honest-execution completeness of `piAttest S H`. -/
theorem eval_exec_piAttest_honest_complete (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (z : List Bool) :
    (exec (piAttest S H) (dummyAdversary 2 _ _) ∅ attestHonestEnv κ z).eval = PMF.pure true := by
  rw [piAttest, HybridFunctionality.exec_close, absorbAdversary_dummy,
    eval_run_attestResource S H κ false]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  uc_norm [Machine.link, attestHonestEnv, routeCorrupt, routeNet, HybridFunctionality.toMachine,
    attestHybrid, queryParty, queryAdv, attestRealStep, attestJoint, StateT.run, StateT.lift,
    AttestSlots.onInput_zero, AttestSlots.onInput_one, AttestSlots.onHost, AttestSlots.onVerifier,
    AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc, List.lookup, Option.map_some,
    Option.isNone, List.contains, List.elem, BEq.rfl, Bool.not_true, Bool.false_or, Bool.and_true,
    Bool.true_and, Finset.notMem_empty, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_).trans (PMF.bind_const _ _)
  have hver := attestVerify_attestSign S H hkeys
    { eid := [true], prog := [false], inp := [true, false], out := [false, true] } hsig
  simp only [hver, BEq.rfl]

/-- Ideal-world honest-execution completeness of `(fplatQuote, attestSim S H)`. -/
theorem eval_exec_fplatQuote_honest_complete (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (z : List Bool) :
    (exec fplatQuote.toProtocol (attestSim S H) ∅ attestHonestEnv κ z).eval = PMF.pure true := by
  rw [eval_exec_fplatQuote_attestSim, eval_run_attestLedger]
  refine (PMF.bind_congr_on_support _ _ _ fun keys _ => ?_).trans (PMF.bind_const _ _)
  have hne : ((none : Option Bool) != some false) = true := rfl
  uc_norm [Machine.link, attestHonestEnv, routeCorrupt, routeNet, HybridFunctionality.toMachine,
    attestHybrid, queryParty, queryAdv, attestIdealStep, attestJoint, attestJointInit, StateT.run,
    StateT.lift, AttestState.acceptsQuote, lookupAttestVerify_nil, hne,
    AttestState.verdict, hasQuotedPair, AttestSlots.onInput_zero, AttestSlots.onInput_one,
    AttestSlots.onHost, AttestSlots.onVerifier, AttestSlots.getEnclave, AttestSlots.setEnclave,
    upsertAssoc, List.lookup, Option.map_some, Option.isNone, List.contains, List.elem,
    List.any_cons, List.any_nil, BEq.rfl, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.and_true, Bool.true_and, Bool.or_false, Finset.notMem_empty, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  exact PMF.bind_const _ _

/-! ### Checked state-rollback attack witness (`adv = 1` vs `adv = 0`) -/

/-- Finite operation set for the sealed-storage rollback oracle. -/
inductive StorageOp : Type
  | install
  | sealState
  | unsealState
  deriving DecidableEq, Repr

instance : FinEnum StorageOp :=
  FinEnum.ofList [.install, .sealState, .unsealState] (by rintro (_ | _ | _) <;> decide)

/-- Stateful sealed-storage oracle exposing party `0`'s `install`, `sealState`, and `unsealState`
transitions of `fplatQuoteOnInputWith checkEpoch`. -/
def storageOracle (checkEpoch : Bool) (req : StorageOp × List Bool) :
    StateT AttestState ProbComp (List Bool) := fun s =>
  let inp : AttestInput := match req.1 with
    | .install =>
      let (eid, prog) := (Decoder.bits.pair Decoder.bits).decode req.2
      .install eid prog
    | .sealState =>
      let (eid, payload) := (Decoder.bits.pair Decoder.bits).decode req.2
      .sealState eid payload
    | .unsealState =>
      let (eid, blob) := (Decoder.bits.pair decSealedBlob).decode req.2
      .unsealState eid blob
  let (out, s') := fplatQuoteOnInputWith checkEpoch 0 inp s
  let reply := match out with
    | some (.installed ok) => encBool ok
    | some (.sealed blob?) => encSilentOption encSealedBlob blob?
    | some (.unsealed payload?) => encSilentOption encBits payload?
    | _ => []
  pure (reply, s')

/-- Adaptive sealed-storage rollback adversary outputting a candidate `(eid, blob)`. -/
abbrev RollbackAdversary :=
  ℕ → List Bool → FunctionOracleComp StorageOp (List Bool × SealedBlob)

/-- Encoding of the rollback adversary output `(eid, blob)`. -/
abbrev encRollbackOutput : (List Bool × SealedBlob) ↪ List Bool := encProd encBits encSealedBlob

/-- Sealed-storage state-rollback experiment (`checkEpoch = true` for `fplatQuote`, `false` for
`fplatQuoteNoCounter`): wins iff `unsealState eid blob` accepts a payload strictly different from
the enclave's current sealed payload. -/
def rollbackGame (checkEpoch : Bool) (adversary : RollbackAdversary) (n : ℕ) :
    ProbComp Bool := do
  let ((eid, blob), finalState) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (storageOracle checkEpoch))
      (adversary n [])).run { platformCorrupt := false }
  return match finalState.getEnclave eid with
    | none => false
    | some rec =>
      match rec.sealed with
      | none => false
      | some currentPayload =>
        match (fplatQuoteOnInputWith checkEpoch 0 (.unsealState eid blob) finalState).1 with
        | some (.unsealed (some rolledBack)) => rolledBack != currentPayload
        | _ => false

/-- Explicit 4-step rollback adversary: (1) installs enclave `[]`, (2) seals `s₀ = [false]`
obtaining `b₀`, (3) seals `s₁ = [true] ≠ s₀`, (4) replays `b₀` into `unsealState` and outputs
`([], b₀)`. -/
def rollbackAdversary : RollbackAdversary := fun _ _ => do
  let _ ← List.take 0 <$>
    ProbOracleComp.query (StorageOp.install, encProd encBits encBits ([], []))
  let rawB0 ← List.take 32 <$>
    ProbOracleComp.query (StorageOp.sealState, encProd encBits encBits ([], [false]))
  let b0 := ((Decoder.option decSealedBlob).decode rawB0).getD
    { eid := [], prog := [], epoch := 0, payload := [] }
  let _ ← List.take 0 <$>
    ProbOracleComp.query (StorageOp.sealState, encProd encBits encBits ([], [true]))
  let _ ← List.take 0 <$>
    ProbOracleComp.query (StorageOp.unsealState, encProd encBits encSealedBlob ([], b0))
  return ([], b0)

/-- `rollbackAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_rollbackAdversary : IsOraclePPT encRollbackOutput rollbackAdversary := by
  realize_ppt [rollbackAdversary]

/-- On `fplatQuoteNoCounter` (`checkEpoch = false`), `rollbackGame false rollbackAdversary n`
evaluates to `PMF.pure true`. -/
theorem eval_rollbackGame_noCounter (n : ℕ) :
    ProbComp.eval (rollbackGame false rollbackAdversary n) = PMF.pure true := by
  simp only [rollbackGame, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret]
  simp only [rollbackAdversary, OracleComp.interpret_bind, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_map,
    StateT.run_pure]
  simp only [StateT.run, storageOracle, (Decoder.bits.pair Decoder.bits).decode_enc]
  simp only [fplatQuoteOnInputWith, AttestSlots.onInput_zero, AttestSlots.onHost,
    AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc, List.lookup, BEq.rfl, ↓reduceIte,
    pmf_norm]
  have htake : List.take 32 (encSilentOption encSealedBlob
      (some { eid := [], prog := [], epoch := 1, payload := [false] })) =
      encSilentOption encSealedBlob
        (some { eid := [], prog := [], epoch := 1, payload := [false] }) :=
    List.take_of_length_le (by simp [encSilentOption, encSealedBlob_apply, delimit, encNat])
  rw [htake, (Decoder.option decSealedBlob).decode_enc]
  simp only [Option.getD_some, (Decoder.bits.pair decSealedBlob).decode_enc, pmf_norm,
    List.lookup, List.contains_cons, Nat.zero_add, BEq.rfl, Bool.not_false, Bool.true_or,
    Bool.or_true, Bool.and_self, ↓reduceIte]
  rfl

/-- Non-monotonic sealed storage (`fplatQuoteNoCounter`) is NOT rollback-secure against oracle-PPT
adversaries (achieving advantage `1`). -/
theorem not_rollbackSecure_noCounter :
    ¬ Game.Indistinguishable
        (fun A n => ProbComp.eval (rollbackGame false A n))
        (fun _ _ => PMF.pure false) (IsOraclePPT encRollbackOutput) := by
  intro hsec
  exact not_negligible_const one_ne_zero
    ((hsec rollbackAdversary isOraclePPT_rollbackAdversary).congr fun n => by
      simp [eval_rollbackGame_noCounter, Game.succProbability])

private theorem storageOracle_preserves_inv (checkEpoch : Bool) (req : StorageOp × List Bool)
    (s : AttestState) (hinv : s.Inv) :
    ∀ res ∈ (ProbComp.eval (storageOracle checkEpoch req s)).support, res.2.Inv := by
  intro res hmem
  simp only [storageOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
  rw [hmem]
  exact hinv.onInputWith checkEpoch 0 _

/-- **Unconditional rollback failure on `fplatQuote` (`checkEpoch = true`):** every adversary (even
unbounded) has `rollbackGame true adversary n` identically `PMF.pure false`. -/
theorem eval_rollbackGame_fplatQuote (adversary : RollbackAdversary) (n : ℕ) :
    ProbComp.eval (rollbackGame true adversary n) = PMF.pure false := by
  simp only [rollbackGame, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨⟨eid, blob⟩, finalState⟩ hsupp => ?_).trans
    (PMF.bind_const _ _)
  dsimp only
  have hinv : finalState.Inv := ProbOracleComp.run_interpret_invariant
    (fun req s => ProbComp.eval (storageOracle true req s)) AttestState.Inv
    (fun req s hs a s' hm => storageOracle_preserves_inv true req s hs (a, s') hm)
    (adversary n []) { platformCorrupt := false } (AttestState.inv_init false)
    (eid, blob) finalState hsupp
  split
  · rfl
  · rename_i rec hget
    split
    · rfl
    · rename_i cur hseal
      split
      · rename_i p hun
        obtain ⟨r', hr', hcur⟩ := unseal_fplatQuote_eq_current hinv hun
        obtain rfl := Option.some.inj (hget.symm.trans hr')
        obtain rfl := Option.some.inj (hseal.symm.trans hcur)
        simp
      · rfl

/-- Unconditional rollback resistance of monotonic-counter-bound `fplatQuote` (advantage `0` for
every adversary). -/
theorem rollbackSecure_fplatQuote :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (rollbackGame true A n))
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  intro adversary _
  have h0 : (fun n => Game.advantage (ProbComp.eval (rollbackGame true adversary n))
      (PMF.pure false)) = fun _ => 0 := funext fun n => by
    simp [eval_rollbackGame_fplatQuote]
  rw [h0]
  exact negligible_zero

end Cslib.Crypto.Protocols.UC.Attestation
