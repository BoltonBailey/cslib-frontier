/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.LinearSolve
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
public import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Eager Real Machine and Universal Straight-Line Simulator for `hComProtocol0`

This module reduces the lazy dynamic-SID real execution `corruptRouter C (hComProtocol0 cap κ C)`
to an eager deterministic dynamic router `hComRealEager`, defines the universal straight-line
dummy-adversary simulator `hComSim0 cap` (handling all four static corruption sets `C : Finset
(Fin 2)` with capacity-independent call budget `4 * X + 3`), proves single-step `realStep` /
`idealStep` equations, and discharges the trivial both-corrupt (`C = {0, 1}`) case with exact `0`
error.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComCompNetQ`, `HComCompNetR`, `HComSim`: composed network ports and
  dummy-adversary simulator type for `hComProtocol0`.
* `Cslib.Crypto.Protocols.UC.HCom.eagerFixedLenRouter`, `hComRealEager`: eager dynamic-SID router
  for `fotFixedLen`.
* `Cslib.Crypto.Protocols.UC.HCom.OpenEq`, `DelQEntry`, `HComSimState`: structured simulator state.
* `Cslib.Crypto.Protocols.UC.hComSim0`: universal straight-line simulator
  (`PolyBounded (4 * X + 3)`).

## Main results

* `Cslib.Crypto.Protocols.UC.hComSim0_polyBounded`: capacity-independent call budget `4 * X + 3`.
* `Cslib.Crypto.Protocols.UC.HCom.eval_exec_hCom_of_kernel`,
  `Cslib.Crypto.Protocols.UC.HCom.closeTo_exec_hCom_of_kernel`: kernel-lifting theorems from
  `hComRealEager` to `corruptRouter C (hComProtocol0 cap κ C)`.
* `Cslib.Crypto.Protocols.UC.HCom.eval_exec_bothCorrupt`: exact `0`-error simulation for
  `0 ∈ C ∧ 1 ∈ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.HCom

/-- Composed network query type of `hComProtocol0 cap`. -/
abbrev HComCompNetQ : Type :=
  DynNetQ ℕ HComNetQ (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)

/-- Composed network reply type of `hComProtocol0 cap`. -/
abbrev HComCompNetR : Type :=
  HComNetR ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply

/-- Type of a dummy-adversary simulator for `hComProtocol0 cap` against `fHCom 0 cap`. -/
abbrev HComSim : Type 1 :=
  ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
    (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR)

namespace HCom

/-- Execution query type of `hComProtocol0` under `dummyAdversary`. -/
abbrev HComExecQ : Type :=
  (Fin 2 × HComInput) ⊕ RoutedNetQ 2 HComInput HComCompNetQ

/-- Execution oracle specification of `hComProtocol0` under `dummyAdversary`. -/
abbrev HComExecSpec :=
  execSpec 2 HComInput HComOutput
    (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR)

/-- Routed network oracle specification of `fHCom 0 cap`. -/
abbrev HComIdealNetSpec :=
  netSpec (RoutedNetQ 2 HComInput HComBackdoor) (RoutedNetR HComOutput (Option HComOutput))

/-- Issue a query to the routed network port of `fHCom 0 cap`. -/
@[expose] def qIdeal (q : RoutedNetQ 2 HComInput HComBackdoor) :
    ProbOracleComp HComIdealNetSpec (RoutedNetR HComOutput (Option HComOutput)) :=
  queryNet q

/-! ### Eager deterministic dynamic-session router for `fotFixedLen` -/

/-- Eager deterministic dynamic-session router for `fotFixedLen` of width `L`. -/
abbrev eagerFixedLenRouter (L : ℕ) (C : Finset (Fin 2)) :=
  eagerDynSessionRouter (SID := ℕ) C ({ msgLen := L } : FixedLenOTState)
    fotFixedLenInput fotFixedLenBackdoor

/-- Eager-subroutine real machine equivalent to `corruptRouter C (hComProtocol0 cap κ C)`. -/
abbrev hComRealEager (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  corruptRouter C
    ((dynHybridWrap (hComHybrid0 cap κ C)).comp (eagerFixedLenRouter (hComOTLen cap κ) C))

private theorem eval_run_corruptRouter_hComProtocol0_eq_eager (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : ProbOracleComp HComExecSpec Bool) :
    ((corruptRouter C (hComProtocol0 cap κ C)).run prog).eval =
      ((hComRealEager cap κ C).run prog).eval :=
  eval_run_corruptRouter_composeDyn_eq_eager (hComHybrid0 cap) (fotFixedLen (hComOTLen cap)) κ C
    rfl (fun _ _ _ => rfl) (fun _ _ => rfl) prog

/-! ### Pure subroutine loop evaluations on `eagerFixedLenRouter` -/

/-- Pure effect of `sendStringOTLoop L r m0s k` on eager `ℕ → FixedLenOTState`. -/
@[expose] def sendFixedLenSubState (L : ℕ) (r : List Bool) (m0s : List (List Bool)) (k : ℕ)
    (sub : ℕ → FixedLenOTState) : ℕ → FixedLenOTState := fun sid =>
  if sid < k then
    if (sub sid).ot.senderMsgs.isNone then
      let m0 := m0s.getD sid []
      { sub sid with
        ot := { (sub sid).ot with
          senderMsgs := some (fitOTMessages (sub sid).msgLen ⟨m0, listXor L [m0, r]⟩) } }
    else sub sid
  else sub sid

/-- Pure effect of `chooseStringOTLoop delta k` on eager `ℕ → FixedLenOTState`. -/
@[expose] def chooseFixedLenSubState (delta : List Bool) (k : ℕ)
    (sub : ℕ → FixedLenOTState) : ℕ → FixedLenOTState := fun sid =>
  if sid < k then
    if (sub sid).ot.receiverChoice.isNone then
      { sub sid with ot := { (sub sid).ot with receiverChoice := some (delta.getD sid false) } }
    else sub sid
  else sub sid

/-- Pure result of `pollStringOTLoop k` on eager `ℕ → FixedLenOTState`. -/
@[expose] def pollFixedLenSubState (sub : ℕ → FixedLenOTState) : ℕ → StringOTPollResult
  | 0 => .ready []
  | k + 1 =>
    match pollFixedLenSubState sub k, (sub k).ot.receiverOutput with
    | .aborted, _ => .aborted
    | _, some .aborted => .aborted
    | .ready qs, some (.delivered q) => .ready (qs ++ [q])
    | _, _ => .pending

/-- Running `liftDynParty (pure a)` on `eagerFixedLenRouter` returns `(a, sub)`. -/
@[simp]
theorem runFrom_eagerFixed_liftDynParty_pure {L : ℕ} {C : Finset (Fin 2)} {α : Type} (a : α)
    (sub : ℕ → FixedLenOTState) :
    (eagerFixedLenRouter L C).runFrom (liftDynParty (pure a)) sub = pure (a, sub) := by
  uc_norm [liftDynParty_pure]

/-- Sequencing a deterministic `liftDynParty` prefix on `eagerFixedLenRouter` substitutes its result
and updated subroutine state into the continuation. -/
theorem runFrom_eagerFixed_liftDynParty_bind_of_pure {L : ℕ} {C : Finset (Fin 2)} {α β : Type}
    {p : ProbOracleComp StringOTDynSpec α} {k : α → ProbOracleComp StringOTDynSpec β}
    {sub sub' : ℕ → FixedLenOTState} {a : α}
    (hp : (eagerFixedLenRouter L C).runFrom (liftDynParty p) sub = pure (a, sub')) :
    (eagerFixedLenRouter L C).runFrom (liftDynParty (p >>= k)) sub =
      (eagerFixedLenRouter L C).runFrom (liftDynParty (k a)) sub' := by
  uc_norm [liftDynParty_bind, hp]

private theorem runFrom_eagerFixed_liftDynParty_query {L : ℕ} {C : Finset (Fin 2)}
    (sid : ℕ) {i : Fin 2} (hi : i ∉ C) (x : OTInput (List Bool)) (sub : ℕ → FixedLenOTState) :
    (eagerFixedLenRouter L C).runFrom
        (liftDynParty (ProbOracleComp.query (spec := StringOTDynSpec) ⟨sid, i, x⟩)) sub =
      let p := fotFixedLenInput i x (sub sid)
      pure (p.1, Function.update sub sid p.2) := by
  rw [liftDynParty_query]
  have h := runFrom_eagerDynSessionRouter_query_inl C
    ({ msgLen := L } : FixedLenOTState) fotFixedLenInput fotFixedLenBackdoor sid i x sub
  rwa [ite_eq_right hi] at h

/-- Deterministic evaluation of `sendStringOTLoop` on `eagerFixedLenRouter` when `0 ∉ C`. -/
theorem runFrom_eagerFixed_sendLoop {L : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (r : List Bool) (m0s : List (List Bool)) :
    ∀ (k : ℕ) (sub : ℕ → FixedLenOTState),
      (eagerFixedLenRouter L C).runFrom (liftDynParty (sendStringOTLoop L r m0s k)) sub =
        pure ((), sendFixedLenSubState L r m0s k sub)
  | 0, sub => by
    simp only [sendStringOTLoop, runFrom_eagerFixed_liftDynParty_pure]
    exact congrArg (fun f => pure ((), f)) (funext fun _ => by simp [sendFixedLenSubState])
  | k + 1, sub => by
    dsimp only [sendStringOTLoop]
    rw [runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_sendLoop h0 r m0s k sub),
      runFrom_eagerFixed_liftDynParty_bind_of_pure
        (runFrom_eagerFixed_liftDynParty_query k h0 _ _)]
    simp only [fotFixedLenInput, runFrom_eagerFixed_liftDynParty_pure]
    congr 2
    funext sid
    by_cases hk : sid = k
    · subst hk
      simp [Function.update_self, sendFixedLenSubState, apply_ite Prod.snd]
    · simp [Function.update_of_ne hk, sendFixedLenSubState, show (sid < k + 1) ↔ (sid < k) by omega]

/-- Deterministic evaluation of `chooseStringOTLoop` on `eagerFixedLenRouter` when `1 ∉ C`. -/
theorem runFrom_eagerFixed_chooseLoop {L : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (delta : List Bool) :
    ∀ (k : ℕ) (sub : ℕ → FixedLenOTState),
      (eagerFixedLenRouter L C).runFrom (liftDynParty (chooseStringOTLoop delta k)) sub =
        pure ((), chooseFixedLenSubState delta k sub)
  | 0, sub => by
    simp only [chooseStringOTLoop, runFrom_eagerFixed_liftDynParty_pure]
    exact congrArg (fun f => pure ((), f)) (funext fun _ => by simp [chooseFixedLenSubState])
  | k + 1, sub => by
    dsimp only [chooseStringOTLoop]
    rw [runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_chooseLoop h1 delta k sub),
      runFrom_eagerFixed_liftDynParty_bind_of_pure
        (runFrom_eagerFixed_liftDynParty_query k h1 _ _)]
    simp only [fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      runFrom_eagerFixed_liftDynParty_pure]
    congr 2
    funext sid
    by_cases hk : sid = k
    · subst hk
      simp [Function.update_self, chooseFixedLenSubState, apply_ite Prod.snd]
    · simp [Function.update_of_ne hk, chooseFixedLenSubState,
        show (sid < k + 1) ↔ (sid < k) by omega]

/-- Deterministic evaluation of `pollStringOTLoop` on `eagerFixedLenRouter` when `1 ∉ C`. -/
theorem runFrom_eagerFixed_pollLoop {L : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) :
    ∀ (k : ℕ) (sub : ℕ → FixedLenOTState),
      (eagerFixedLenRouter L C).runFrom (liftDynParty (pollStringOTLoop k)) sub =
        pure (pollFixedLenSubState sub k, sub)
  | 0, sub => by
    simpa only [pollStringOTLoop, pollFixedLenSubState] using
      runFrom_eagerFixed_liftDynParty_pure (L := L) (C := C) (StringOTPollResult.ready []) sub
  | k + 1, sub => by
    dsimp only [pollStringOTLoop]
    rw [runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_pollLoop h1 k sub),
      runFrom_eagerFixed_liftDynParty_bind_of_pure
        (runFrom_eagerFixed_liftDynParty_query k h1 _ _)]
    simp only [fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      Function.update_eq_self, runFrom_eagerFixed_liftDynParty_pure, pollFixedLenSubState]
    cases pollFixedLenSubState sub k <;> cases (sub k).ot.receiverOutput with
    | none => rfl
    | some o => cases o <;> rfl

theorem pollFixedLenSubState_eq_ready {sub : ℕ → FixedLenOTState} {k : ℕ} {qs : ℕ → List Bool}
    (h : ∀ i < k, (sub i).ot.receiverOutput = some (.delivered (qs i))) :
    pollFixedLenSubState sub k = .ready (List.ofFn fun i : Fin k => qs i.val) := by
  induction k with
  | zero => simp [pollFixedLenSubState]
  | succ k ih =>
    rw [pollFixedLenSubState, ih fun i hi => h i (by omega), h k (Nat.lt_succ_self k),
      List.ofFn_succ', List.concat_eq_append]
    rfl

private theorem pollFixedLenSubState_status (sub : ℕ → FixedLenOTState) :
    ∀ k : ℕ,
      ((∃ i < k, (sub i).ot.aborted = true) → pollFixedLenSubState sub k = .aborted) ∧
      ((∀ i < k, (sub i).ot.aborted = false) →
        pollFixedLenSubState sub k ≠ .aborted ∧
        ((∃ i < k, (sub i).ot.delivered = false) → pollFixedLenSubState sub k = .pending))
  | 0 => by simp [pollFixedLenSubState]
  | k + 1 => by
    obtain ⟨ihA, ihN⟩ := pollFixedLenSubState_status sub k
    simp only [pollFixedLenSubState, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or,
      exists_eq_left, or_imp, forall_and, forall_eq, OTState.receiverOutput]
    cases hp : pollFixedLenSubState sub k <;> rcases (sub k).ot with ⟨sm, rc, del, ab⟩ <;>
      cases ab <;> cases del <;> cases sm <;> cases rc <;> simp_all

/-- Transfer `pollFixedLenSubState` outcomes between two session tables agreeing on `aborted` and
`delivered` flags on `{0, …, k - 1}`. -/
theorem pollFixedLenSubState_rel {sub₁ sub₂ : ℕ → FixedLenOTState} {k : ℕ}
    {qsR : List (List Bool)}
    (hab : ∀ i < k, (sub₂ i).ot.aborted = (sub₁ i).ot.aborted)
    (hdel : ∀ i < k, (sub₂ i).ot.delivered = (sub₁ i).ot.delivered)
    (hready₁ : (∀ i < k, (sub₁ i).ot.aborted = false ∧ (sub₁ i).ot.delivered = true) →
      ∃ qs₁, pollFixedLenSubState sub₁ k = .ready qs₁)
    (hready₂ : (∀ i < k, (sub₁ i).ot.aborted = false ∧ (sub₁ i).ot.delivered = true) →
      pollFixedLenSubState sub₂ k = .ready qsR) :
    (pollFixedLenSubState sub₁ k = .aborted → pollFixedLenSubState sub₂ k = .aborted) ∧
    (pollFixedLenSubState sub₁ k = .pending → pollFixedLenSubState sub₂ k = .pending) ∧
    (∀ qs, pollFixedLenSubState sub₁ k = .ready qs →
      pollFixedLenSubState sub₂ k = .ready qsR ∧
      ∀ i < k, (sub₁ i).ot.delivered = true ∧ (sub₁ i).ot.aborted = false) := by
  obtain ⟨hA₁, hN₁⟩ := pollFixedLenSubState_status sub₁ k
  obtain ⟨hA₂, hN₂⟩ := pollFixedLenSubState_status sub₂ k
  by_cases hA : ∃ i < k, (sub₁ i).ot.aborted = true
  · obtain ⟨i, hi, ha⟩ := hA
    simp [hA₁ ⟨i, hi, ha⟩, hA₂ ⟨i, hi, (hab i hi).trans ha⟩]
  · have hno : ∀ i < k, (sub₁ i).ot.aborted = false := fun i hi =>
      Bool.eq_false_iff.mpr fun ha => hA ⟨i, hi, ha⟩
    have hno₂ : ∀ i < k, (sub₂ i).ot.aborted = false := fun i hi => (hab i hi).trans (hno i hi)
    by_cases hD : ∃ i < k, (sub₁ i).ot.delivered = false
    · obtain ⟨i, hi, hd⟩ := hD
      simp [(hN₁ hno).2 ⟨i, hi, hd⟩, (hN₂ hno₂).2 ⟨i, hi, (hdel i hi).trans hd⟩]
    · have hall : ∀ i < k, (sub₁ i).ot.aborted = false ∧ (sub₁ i).ot.delivered = true :=
        fun i hi => ⟨hno i hi, Bool.eq_true_of_not_eq_false fun hd => hD ⟨i, hi, hd⟩⟩
      obtain ⟨qs₁, hqs₁⟩ := hready₁ hall
      exact ⟨by simp [hqs₁], by simp [hqs₁],
        fun _ _ => ⟨hready₂ hall, fun i hi => (hall i hi).symm⟩⟩

/-- Field-preservation and choice-bit independence laws for a single `routedPure` step of
`fotFixedLen` under any corruption set `C`. -/
theorem routedPure_fixedLen_fields {C : Finset (Fin 2)}
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (st : FixedLenOTState) :
    let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq st
    p.2.msgLen = st.msgLen ∧
    (¬(st.ot.delivered = true ∧ st.ot.aborted = true) →
      ¬(p.2.ot.delivered = true ∧ p.2.ot.aborted = true)) ∧
    (p.2.ot.delivered = true → st.ot.delivered = true ∨
      (st.ot.senderMsgs.isSome = true ∧ st.ot.receiverChoice.isSome = true)) ∧
    ((0 : Fin 2) ∉ C → p.2.ot.senderMsgs = st.ot.senderMsgs) ∧
    ((1 : Fin 2) ∉ C → p.2.ot.receiverChoice = st.ot.receiverChoice) ∧
    (st.ot.senderMsgs.isSome = true → p.2.ot.senderMsgs = st.ot.senderMsgs) ∧
    (st.ot.delivered = true → st.ot.aborted = false →
      p.2.ot.delivered = true ∧ p.2.ot.aborted = false) ∧
    (rq ≠ .inr .deliver → p.2.ot.delivered = st.ot.delivered ∧
      (st.ot.receiverChoice.isSome = true → p.2.ot.receiverChoice = st.ot.receiverChoice)) ∧
    ((1 : Fin 2) ∉ C → st.ot.delivered = true → st.ot.aborted = false →
      st.ot.senderMsgs.isSome = true → p.2 = st) ∧
    ((1 : Fin 2) ∉ C → ∀ rc, st.ot.receiverChoice.isSome = rc.isSome →
      let st' : FixedLenOTState := { st with ot := { st.ot with receiverChoice := rc } }
      let p' := routedPure C fotFixedLenInput fotFixedLenBackdoor rq st'
      p'.1 = p.1 ∧ p'.2 = { p.2 with ot := { p.2.ot with receiverChoice := rc } }) := by
  rcases st with ⟨ml, ⟨sm, rc', del, ab⟩⟩
  rcases rq with ⟨i, x⟩ | bq
  · simp only [routedPure_inl]
    by_cases hi : i ∈ C
    · fin_cases i
      · have h0 : (0 : Fin 2) ∈ C := hi
        cases x <;> cases sm <;> simp [h0, fotFixedLenInput] <;> tauto
      · have h1 : (1 : Fin 2) ∈ C := hi
        cases x <;> cases rc' <;> simp [h1, fotFixedLenInput] <;> tauto
    · simp [hi]
      tauto
  · simp only [routedPure_inr]
    cases bq with
    | query =>
      simp only [fotFixedLenBackdoor, OTState.status]
      grind
    | abort => cases del <;> simp [fotFixedLenBackdoor]
    | deliver =>
      cases sm <;> cases rc' <;> cases ab <;> cases del <;>
        simp only [fotFixedLenBackdoor] <;> grind

/-! ### Universal straight-line simulator `hComSim0` -/

/-- One pre-delivery linear-opening constraint recorded by the simulator for an undelivered
`fotFixedLen` session when `0 ∉ C ∧ 1 ∈ C`. -/
structure OpenEq (c : ℕ) : Type where
  /-- GF(2) indicator vector of the opened slot list `ids`. -/
  vec : BitString c
  /-- Ideal XOR value returned by `fHCom 0 cap`. -/
  idealVal : Bool
  /-- Tag bit published on wire for this session. -/
  tagBit : Bool
  deriving DecidableEq

/-- Per-session delivered OT output recorded for corrupt verifier `1 ∈ C` (`0 ∉ C`). -/
structure DelQEntry (c κ : ℕ) : Type where
  /-- Receiver choice bit `Δ_j`. -/
  choice : Bool
  /-- First `c` bits of delivered OT output `Q_j`. -/
  main : BitString c
  /-- Last `κ` mask bits of delivered OT output `Q_j`. -/
  mask : BitString κ
  deriving DecidableEq

/-- Combined state of the universal straight-line simulator `hComSim0 cap`. -/
structure HComSimState (c κ : ℕ) : Type where
  /-- Simulated dynamic `fotFixedLen` sessions. -/
  sub : ℕ → FixedLenOTState := fun _ => { msgLen := c + κ }
  /-- Whether honest committer `0` setup has started (`0 ∉ C`). -/
  committerSetup : Bool := false
  /-- Challenges and response published on `sendSetupResponse` (`0 ∉ C`). -/
  setupResp : Option (List (List Bool) × SetupResp) := none
  /-- Masked commit bits published on `sendCommit` (`0 ∉ C`). -/
  sentD : ℕ → Option Bool := fun _ => none
  /-- Opening payloads published on `sendOpen` (`0 ∉ C`). -/
  sentOpen : List ℕ → Option (Bool × List Bool) := fun _ => none
  /-- Pre-delivery opening constraints per session `j < 4 * κ` (`0 ∉ C ∧ 1 ∈ C`). -/
  openEqs : Fin (4 * κ) → List (OpenEq c) := fun _ => []
  /-- Delivered OT outputs per session `j < 4 * κ` (`0 ∉ C ∧ 1 ∈ C`). -/
  delQ : Fin (4 * κ) → Option (DelQEntry c κ) := fun _ => none
  /-- Whether honest verifier `1` setup has started (`1 ∉ C`). -/
  verifierSetup : Bool := false
  /-- Challenge vectors published on `sendSetupChallenge` (`1 ∉ C`). -/
  chalEs : Option (List (List Bool)) := none
  /-- Whether `verifySetup` passed (`1 ∉ C`). -/
  setupPassed : Bool := false
  /-- Masked commit bits accepted on `recvCommit` (`1 ∉ C`). -/
  recvD : ℕ → Option Bool := fun _ => none
  /-- Linear openings accepted on `recvOpen` (`1 ∉ C`). -/
  recvOpen : List ℕ → Option Bool := fun _ => none
  /-- Sticky abort flag (`1 ∉ C`). -/
  aborted : Bool := false
  /-- Coordinates of `Δ` already sampled (`0 ∈ C ∧ 1 ∉ C`). -/
  deltaKnown : Finset (Fin (4 * κ)) := ∅
  /-- Sampled `Δ` values on `deltaKnown` (`0 ∈ C ∧ 1 ∉ C`). -/
  deltaVals : BitString (4 * κ) := 0
  /-- Strict-majority difference vector extracted at `sendSetupChallenge` (`0 ∈ C ∧ 1 ∉ C`). -/
  extractedU : Option (BitString c) := none

/-- Main-coordinate difference vectors `P_j = M_{j,0}|_{< c} ⊕ M_{j,1}|_{< c}` extracted from
`sub` (`j < 4 * κ`). -/
@[expose] def simMainDiffs {c κ : ℕ} (sub : ℕ → FixedLenOTState) :
    Fin (4 * κ) → BitString c :=
  fun j => match (sub j.val).ot.senderMsgs with
    | some msgs => ofList c msgs.m₀ + ofList c msgs.m₁
    | none => 0

/-- Full `(c + κ)`-bit difference string `M_{j,0} ⊕ M_{j,1}` from `sub j`. -/
@[expose] def simFullDiff (c : ℕ) {κ : ℕ} (sub : ℕ → FixedLenOTState)
    (j : Fin (4 * κ)) : List Bool :=
  match (sub j.val).ot.senderMsgs with
  | some msgs => listXor (c + κ) [msgs.m₀, msgs.m₁]
  | none => List.replicate (c + κ) false

/-- Select `M_{j, δ}` from `sub j` (defaulting to `[]` if unset). -/
@[expose] def simSelectOT {κ : ℕ} (sub : ℕ → FixedLenOTState)
    (j : Fin (4 * κ)) (δ : Bool) : List Bool :=
  match (sub j.val).ot.senderMsgs with
  | some msgs => msgs.select δ
  | none => []

/-- Coordinates of `Δ` that `verifySetup` must fix in `C = {0}`: in Case A (`extractedU = some u`),
all coordinates outside the untouched majority set `G \ S`; in Case B (`none`), all `4 * κ`. -/
@[expose] def simSetupSampleSet {c κ : ℕ} (s : HComSimState c κ) (es : List (List Bool))
    (resp : SetupResp) : Finset (Fin (4 * κ)) :=
  match s.extractedU with
  | some uStar =>
    let G := Finset.univ.filter fun j : Fin (4 * κ) => simMainDiffs (c := c) s.sub j = uStar
    let S := G.filter fun j =>
      ∃ t : Fin κ,
        resp.ys.getD t.val false ≠ checkVal c t.val (es.getD t.val []) (simFullDiff c s.sub j)
    Finset.univ \ (G \ S)
  | none => Finset.univ

/-- Sample per-session setup tag columns for `j = 0, …, k - 1` (`0 ∉ C`). -/
@[expose] def simSetupTagsLoop {c κ : ℕ} (es : List (List Bool)) (ys : List Bool)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ)) :
    (k : ℕ) → k ≤ 4 * κ → ProbComp (Fin (4 * κ) → BitString κ)
  | 0, _ => pure fun _ => 0
  | k + 1, hk => do
    let acc ← simSetupTagsLoop es ys delQ k (by omega)
    let j : Fin (4 * κ) := ⟨k, hk⟩
    match delQ j with
    | some entry =>
      let col : BitString κ := fun t =>
        entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^
          (entry.choice && ys.getD t.val false)
      return Function.update acc j col
    | none =>
      let colList ← uniformBits κ
      return Function.update acc j (ofList κ colList)

private theorem simSetupTagsLoop_isQueryBounded {c κ : ℕ} (es : List (List Bool)) (ys : List Bool)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ)) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ), (simSetupTagsLoop es ys delQ k hk).IsQueryBounded k
  | 0, _ => OracleComp.IsCostBounded.pure _ 0
  | k + 1, hk => by
    dsimp only [simSetupTagsLoop]
    refine (simSetupTagsLoop_isQueryBounded es ys delQ k (by omega)).bind fun _ => ?_
    cases delQ ⟨k, hk⟩ with
    | some _ => exact OracleComp.IsCostBounded.pure _ 1
    | none => exact (uniformBits_isQueryBounded κ).bind_pure

/-- Sample or determine per-session opening tag bits and updated linear constraints for
`j = 0, …, k - 1` (`0 ∉ C`). -/
@[expose] noncomputable def simOpenTagLoop {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) :
    (k : ℕ) → k ≤ 4 * κ → ProbComp (BitString (4 * κ) × (Fin (4 * κ) → List (OpenEq c)))
  | 0, _ => pure (0, openEqs)
  | k + 1, hk => do
    let res ← simOpenTagLoop ids v sentD delQ openEqs k (by omega)
    let j : Fin (4 * κ) := ⟨k, hk⟩
    let a : BitString c := linVec c ids
    match delQ j with
    | some entry =>
      let bit := (a ⬝ᵥ entry.main) ^^ (entry.choice && (v ^^ xorBits sentD ids))
      return (Function.update res.1 j bit, res.2)
    | none =>
      let eqs0 := (res.2 j).map fun e => (e.vec, e.tagBit)
      let h0 := gf2ConsistentBitString c ((a, false) :: eqs0)
      let h1 := gf2ConsistentBitString c ((a, true) :: eqs0)
      let bit ← if h0 && h1 then unifBool else pure (if h0 then false else true)
      return (Function.update res.1 j bit,
        Function.update res.2 j ({ vec := a, idealVal := v, tagBit := bit } :: res.2 j))

private theorem simOpenTagLoop_isQueryBounded {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ), (simOpenTagLoop ids v sentD delQ openEqs k hk).IsQueryBounded k
  | 0, _ => OracleComp.IsCostBounded.pure _ 0
  | k + 1, hk => by
    dsimp only [simOpenTagLoop]
    refine (simOpenTagLoop_isQueryBounded ids v sentD delQ openEqs k (by omega)).bind fun _ => ?_
    repeat (first | exact .pure _ 1 | exact unifBool_isQueryBounded.bind_pure | split)

/-- Corrupt-verifier `fotFixedLen` session `sid` handler (`0 ∉ C ∧ 1 ∈ C`). -/
@[expose] noncomputable def simSubCorruptVerifier {c κ : ℕ} (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : HComSimState c κ) :
    ProbComp (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComSimState c κ) :=
  match rq with
  | .inl (i, x) =>
    if i = 1 then
      let p := fotFixedLenInput 1 x (s.sub sid)
      pure (.inl p.1, { s with sub := Function.update s.sub sid p.2 })
    else pure (.inl none, s)
  | .inr .query => pure (.inr (.status (s.sub sid).ot.status), s)
  | .inr .abort =>
    let p := fotFixedLenBackdoor .abort (s.sub sid)
    pure (.inr p.1, { s with sub := Function.update s.sub sid p.2 })
  | .inr .deliver =>
    if hsid : sid < 4 * κ then
      let st := s.sub sid
      if s.committerSetup && !st.ot.delivered && !st.ot.aborted then
        match st.ot.receiverChoice with
        | some δ => do
          let j : Fin (4 * κ) := ⟨sid, hsid⟩
          let dVec : BitString c := fun i => (s.sentD i.val).getD false
          let qEqs : List (BitString c × Bool) := (s.openEqs j).map fun e =>
            (e.vec, e.tagBit ^^ (δ && ((e.vec ⬝ᵥ dVec) ^^ e.idealVal)))
          let qMain ← if hne : gf2ConsistentBitString c qEqs = true then
            ProbComp.sampleFinset (linSol c qEqs)
              ((gf2ConsistentBitString_eq_true_iff c qEqs).mp hne) else pure 0
          let qMask ← match s.setupResp with
            | some (es, resp) =>
              pure fun t : Fin κ =>
                (resp.tags.getD t.val []).getD j.val false ^^
                  (ofList c (es.getD t.val []) ⬝ᵥ qMain) ^^ (δ && resp.ys.getD t.val false)
            | none => ofList κ <$> uniformBits κ
          let qWord : List Bool := List.ofFn qMain ++ List.ofFn qMask
          let st' : FixedLenOTState :=
            { st with ot := { st.ot with senderMsgs := some ⟨qWord, qWord⟩, delivered := true } }
          let entry : DelQEntry c κ := { choice := δ, main := qMain, mask := qMask }
          return (.inr .ack,
            { s with
              sub := Function.update s.sub sid st'
              delQ := Function.update s.delQ j (some entry) })
        | none => pure (.inr .ack, s)
      else pure (.inr .ack, s)
    else pure (.inr .ack, s)

/-- Outer network handler of `hComSim0 cap` on `HComNetQ`. -/
@[expose] noncomputable def simOuter {c κ : ℕ} (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimState c κ) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimState c κ) :=
  let L := c + κ
  let m := 4 * κ
  match nq with
  | .startCommitterSetup =>
    if (0 : Fin 2) ∈ C || s.committerSetup then pure (.ack, s)
    else
      let dummy := List.replicate L false
      let sub' := fun sid =>
        if sid < m && (s.sub sid).ot.senderMsgs.isNone then
          { s.sub sid with ot := { (s.sub sid).ot with senderMsgs := some ⟨dummy, dummy⟩ } }
        else s.sub sid
      pure (.ack, { s with committerSetup := true, sub := sub' })
  | .startVerifierSetup =>
    if (1 : Fin 2) ∈ C || s.verifierSetup then pure (.ack, s)
    else
      let sub' := fun sid =>
        if sid < m && (s.sub sid).ot.receiverChoice.isNone then
          { s.sub sid with ot := { (s.sub sid).ot with receiverChoice := some false } }
        else s.sub sid
      pure (.ack, { s with verifierSetup := true, sub := sub' })
  | .sendSetupChallenge =>
    if (1 : Fin 2) ∈ C then pure (.challenge none, s)
    else match s.chalEs with
      | some es => pure (.challenge (some es), s)
      | none =>
        if s.aborted || !s.verifierSetup then pure (.challenge none, s)
        else match pollFixedLenSubState s.sub m with
          | .aborted => do
            let _ ← qIdeal (.inr .abort)
            return (.challenge none, { s with aborted := true })
          | .pending => pure (.challenge none, s)
          | .ready _ => do
            let es ← ProbOracleComp.sample (OracleComp.replicate κ (uniformBits c))
            let extU :=
              if (0 : Fin 2) ∈ C then strictMajorityVec (simMainDiffs (c := c) (κ := κ) s.sub)
              else none
            return (.challenge (some es), { s with chalEs := some es, extractedU := extU })
  | .sendSetupResponse es =>
    if (0 : Fin 2) ∈ C then pure (.setupResp none, s)
    else match s.setupResp with
      | some (_, resp) => pure (.setupResp (some resp), s)
      | none =>
        let authOk := if (1 : Fin 2) ∈ C then true else s.chalEs == some es
        if s.committerSetup && authOk && es.length == κ then do
          let ys ← ProbOracleComp.sample (uniformBits κ)
          let cols ← ProbOracleComp.sample (simSetupTagsLoop es ys s.delQ m le_rfl)
          let resp : SetupResp :=
            { ys := ys
              tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin m => cols j t }
          return (.setupResp (some resp), { s with setupResp := some (es, resp) })
        else pure (.setupResp none, s)
  | .verifySetup resp =>
    if (1 : Fin 2) ∈ C || s.aborted || s.setupPassed || !s.verifierSetup then pure (.ack, s)
    else match s.chalEs with
      | none => pure (.ack, s)
      | some es =>
        if (0 : Fin 2) ∈ C then do
          let sampleSet := simSetupSampleSet s es resp
          let w ← ProbOracleComp.sample (uniformBits m)
          let deltaNew : BitString m := fun j =>
            if j ∈ sampleSet then w.getD j.val false else false
          let qsNew : List (List Bool) :=
            List.ofFn fun j : Fin m => simSelectOT s.sub j (deltaNew j)
          if checkSetupResp c κ (List.ofFn deltaNew) qsNew es resp then
            return (.ack,
              { s with setupPassed := true, deltaKnown := sampleSet, deltaVals := deltaNew })
          else do
            let _ ← qIdeal (.inr .abort)
            return (.ack,
              { s with aborted := true, deltaKnown := sampleSet, deltaVals := deltaNew })
        else
          if s.setupResp.map Prod.snd == some resp then
            pure (.ack, { s with setupPassed := true })
          else pure (.ack, s)
  | .sendCommit id =>
    if (0 : Fin 2) ∈ C then pure (.commitBit none, s)
    else match s.sentD id with
      | some d => pure (.commitBit (some d), s)
      | none =>
        if !s.committerSetup then pure (.commitBit none, s)
        else do
          match ← qIdeal (.inr (.queryCommit id)) with
          | .inr (some (.committed _)) =>
            let d ← ProbOracleComp.sample unifBool
            return (.commitBit (some d), { s with sentD := Function.update s.sentD id (some d) })
          | _ => return (.commitBit none, s)
  | .recvCommit id d =>
    if (1 : Fin 2) ∈ C || s.aborted || !s.setupPassed || !(id < c) ||
        (s.recvD id).isSome then pure (.ack, s)
    else if (0 : Fin 2) ∈ C then
      if hid : id < c then do
        let u := s.extractedU.getD 0
        let b := d ^^ u ⟨id, hid⟩
        let _ ← qIdeal (.inl (0, .commit id b))
        let _ ← qIdeal (.inr (.deliverCommit id))
        return (.ack, { s with recvD := Function.update s.recvD id (some d) })
      else pure (.ack, s)
    else if s.sentD id == some d then do
      let _ ← qIdeal (.inr (.deliverCommit id))
      return (.ack, { s with recvD := Function.update s.recvD id (some d) })
    else pure (.ack, s)
  | .sendOpen ids =>
    if (0 : Fin 2) ∈ C then pure (.openMsg none, s)
    else match s.sentOpen ids with
      | some msg => pure (.openMsg (some msg), s)
      | none =>
        if !s.committerSetup || !ids.all (fun id => (s.sentD id).isSome) then
          pure (.openMsg none, s)
        else do
          match ← qIdeal (.inr (.queryOpen ids)) with
          | .inr (some (.openedLin _ v)) =>
            let res ← ProbOracleComp.sample (simOpenTagLoop ids v s.sentD s.delQ s.openEqs m le_rfl)
            let tag := List.ofFn res.1
            return (.openMsg (some (v, tag)),
              { s with
                sentOpen := Function.update s.sentOpen ids (some (v, tag))
                openEqs := res.2 })
          | _ => return (.openMsg none, s)
  | .recvOpen ids y tag =>
    if (1 : Fin 2) ∈ C || s.aborted || !s.setupPassed || (s.recvOpen ids).isSome ||
        !ids.all (fun id => (s.recvD id).isSome) then pure (.ack, s)
    else if (0 : Fin 2) ∈ C then
      let u := s.extractedU.getD 0
      let expectedY := xorBits s.recvD ids ^^ (linVec c ids ⬝ᵥ u)
      if y == expectedY then
        let qsCur : List (List Bool) :=
          List.ofFn fun j : Fin m => simSelectOT s.sub j (s.deltaVals j)
        if checkOpenMsg κ (List.ofFn s.deltaVals) qsCur s.recvD ids y tag then do
          let _ ← qIdeal (.inl (0, .openLin ids))
          let _ ← qIdeal (.inr (.deliverOpen ids))
          return (.ack, { s with recvOpen := Function.update s.recvOpen ids (some y) })
        else do
          let _ ← qIdeal (.inr .abort)
          return (.ack, { s with aborted := true })
      else do
        let w ← ProbOracleComp.sample (uniformBits m)
        let deltaAll : BitString m := fun j =>
          if j ∈ s.deltaKnown then s.deltaVals j else w.getD j.val false
        let qsAll : List (List Bool) :=
          List.ofFn fun j : Fin m => simSelectOT s.sub j (deltaAll j)
        if checkOpenMsg κ (List.ofFn deltaAll) qsAll s.recvD ids y tag then do
          let _ ← qIdeal (.inl (0, .openLin ids))
          let _ ← qIdeal (.inr (.deliverOpen ids))
          return (.ack,
            { s with
              recvOpen := Function.update s.recvOpen ids (some y)
              deltaKnown := Finset.univ
              deltaVals := deltaAll })
        else do
          let _ ← qIdeal (.inr .abort)
          return (.ack,
            { s with aborted := true, deltaKnown := Finset.univ, deltaVals := deltaAll })
    else if s.sentOpen ids == some (y, tag) then do
      let _ ← qIdeal (.inr (.deliverOpen ids))
      return (.ack, { s with recvOpen := Function.update s.recvOpen ids (some y) })
    else pure (.ack, s)
  | .abort =>
    if (1 : Fin 2) ∈ C then pure (.ack, s)
    else do
      let _ ← qIdeal (.inr .abort)
      return (.ack, { s with aborted := true })

end HCom

/-- Universal straight-line dummy-adversary simulator for `hComProtocol0 cap` realizing
`fHCom 0 cap` across all static corruption sets `C : Finset (Fin 2)`. -/
@[expose] noncomputable def hComSim0 (cap : ℕ → ℕ) : HComSim := fun κ C =>
  let c := cap κ
  { State := HComSimState c κ
    init := pure {}
    handle q s := match q with
      | .inl _ => pure (.inl none, s)
      | .inr (.outer nq) => (fun p => (.inr (.inl p.1), p.2)) <$> simOuter C nq s
      | .inr (.sub sid rq) =>
        if (0 : Fin 2) ∉ C && (1 : Fin 2) ∈ C then
          (fun p => (.inr (.inr p.1), p.2)) <$>
            ProbOracleComp.sample (simSubCorruptVerifier sid rq s)
        else
          let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (s.sub sid)
          pure (.inr (.inr p.1), { s with sub := Function.update s.sub sid p.2 }) }

/-! ### Simulator call-budget bound (`4 * X + 3`) -/

private theorem simSubCorruptVerifier_isQueryBounded {c κ : ℕ} (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : HComSimState c κ) :
    (simSubCorruptVerifier sid rq s).IsQueryBounded 2 := by
  rcases rq with _ | b
  · dsimp only [simSubCorruptVerifier]
    repeat (first | exact .pure _ _ | split)
  · cases b <;> dsimp only [simSubCorruptVerifier] <;>
      repeat (any_goals first | exact .pure _ _ | split)
    all_goals
      first
      | refine (ProbComp.sampleFinset_isQueryBounded _ _).bind (m := 1) fun _ => ?_
      | refine (OracleComp.IsCostBounded.pure _ 1).bind (m := 1) fun _ => ?_
      first
      | exact .pure _ 1
      | exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (uniformBits_isQueryBounded κ)).bind_pure

private theorem simOuter_isQueryBounded {c κ : ℕ} (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimState c κ) :
    OracleComp.IsQueryBounded (simOuter C nq s) (4 * κ + 3) := by
  have hq1 {α : Type} {n : ℕ} (q) (f : _ → α) (hn : 1 ≤ n) :
      OracleComp.IsQueryBounded (qIdeal q >>= fun r => pure (f r)) n :=
    (OracleComp.IsCostBounded.query _).bind_pure.mono hn
  have hq2 {α : Type} {n : ℕ} (q₁ q₂) (f : _ → _ → α) (hn : 2 ≤ n) :
      OracleComp.IsQueryBounded
        (qIdeal q₁ >>= fun r₁ => qIdeal q₂ >>= fun r₂ => pure (f r₁ r₂)) n :=
    ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure).mono hn
  have hmono {α : Type} {p : ProbOracleComp HComIdealNetSpec α} (k : ℕ)
      (h : OracleComp.IsQueryBounded p k) (hk : k ≤ 4 * κ + 3) :
      OracleComp.IsQueryBounded p (4 * κ + 3) := h.mono hk
  cases nq <;> dsimp only [simOuter] <;>
    repeat (any_goals first
      | exact .pure _ _
      | exact hq1 _ _ (by omega)
      | exact hq2 _ _ _ (by omega)
      | exact hmono κ (Machine.isQueryBounded_sample
          (isQueryBounded_replicate_uniformBits κ c)).bind_pure (by omega)
      | exact hmono (1 + 4 * κ)
          ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded κ)).bind fun _ =>
            (Machine.isQueryBounded_sample
              (simSetupTagsLoop_isQueryBounded _ _ s.delQ (4 * κ) le_rfl)).bind_pure) (by omega)
      | split)
  · refine hmono (1 + 1) ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded (4 * κ))).bind
      (m := 1) fun _ => ?_) (by omega)
    split <;> [exact .pure _ _; exact hq1 _ _ le_rfl]
  · refine hmono (1 + 1) ((OracleComp.IsCostBounded.query _).bind (m := 1) fun _ => ?_) (by omega)
    split <;> [exact (Machine.isQueryBounded_sample unifBool_isQueryBounded).bind_pure;
      exact .pure _ _]
  · refine hmono (1 + 4 * κ)
      ((OracleComp.IsCostBounded.query _).bind (m := 4 * κ) fun _ => ?_) (by omega)
    split <;> [exact (Machine.isQueryBounded_sample
      (simOpenTagLoop_isQueryBounded _ _ s.sentD s.delQ s.openEqs (4 * κ) le_rfl)).bind_pure;
      exact .pure _ _]
  · refine hmono (1 + 2) ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded (4 * κ))).bind
      (m := 2) fun _ => ?_) (by omega)
    split <;> [exact hq2 _ _ _ le_rfl; exact hq1 _ _ (by omega)]

/-- Every activation of `hComSim0 cap` makes at most `4 * κ + 3` calls (independent of `cap`). -/
theorem hComSim0_polyBounded (cap : ℕ → ℕ) :
    (hComSim0 cap).PolyBounded (4 * Polynomial.X + 3) := fun κ C => by
  rw [show (4 * Polynomial.X + 3 : Polynomial ℕ).eval κ = 4 * κ + 3 by simp]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with p | (nq | ⟨sid, rq⟩)
  · exact OracleComp.IsCostBounded.pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (simOuter_isQueryBounded C nq s)
  · dsimp only [hComSim0, StateT.run]
    split
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (Machine.isQueryBounded_sample (simSubCorruptVerifier_isQueryBounded sid rq s))).mono
        (by omega)
    · exact OracleComp.IsCostBounded.pure _ _

namespace HCom

/-! ### Ideal-oracle evaluation, single-step helpers, and both-corrupt exact simulation -/

/-- Typed wrapper for `idealNetOracle (fHCom 0 cap) C` avoiding `.State` projections. -/
@[expose] noncomputable def hComIdealOracle (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComInput HComBackdoor) (s : HComState) :
    PMF (HComIdealNetSpec q × HComState) :=
  idealNetOracle (fHCom 0 cap) C q s

/-- Evaluating a backdoor query on `hComIdealOracle` steps `HComState.stepBackdoor`
deterministically. -/
theorem runWith_qIdeal_backdoor (cap : ℕ → ℕ) (C : Finset (Fin 2)) (bq : HComBackdoor)
    (sF : HComState) :
    ProbOracleComp.runWith (hComIdealOracle cap C) (qIdeal (.inr bq)) sF =
      PMF.pure (.inr (sF.stepBackdoor bq).1, (sF.stepBackdoor bq).2) := by
  rw [qIdeal, queryNet, ProbOracleComp.runWith_query, hComIdealOracle]
  uc_norm [idealNetOracle_inr, fHCom, StateT.run, ProbComp.eval_pure]

/-- Evaluating a corrupted-party input query on `hComIdealOracle` steps `HComState.stepInput`
deterministically. -/
theorem runWith_qIdeal_corruptInput (cap : ℕ → ℕ) {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∈ C) (x : HComInput) (sF : HComState) :
    ProbOracleComp.runWith (hComIdealOracle cap C) (qIdeal (.inl (i, x))) sF =
      PMF.pure (.inl (sF.stepInput 0 i x).1, (sF.stepInput 0 i x).2) := by
  rw [qIdeal, queryNet, ProbOracleComp.runWith_query, hComIdealOracle]
  uc_norm [idealNetOracle_inl, hi, fHCom, StateT.run, ProbComp.eval_pure]

/-- Closed single-step distribution of `hComRealEager`. -/
@[expose] noncomputable def realStep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComExecQ)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    PMF (HComExecSpec q × (HComHybridState × (ℕ → FixedLenOTState))) :=
  Machine.closeEval (((hComRealEager cap κ C).handle q).run s)

/-- Closed single-step distribution of `execMachine (fHCom 0 cap).toProtocol (hComSim0 cap)`. -/
@[expose] noncomputable def idealStep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComExecQ)
    (s : HComSimState (cap κ) κ × HComState) :
    PMF (HComExecSpec q × (HComSimState (cap κ) κ × HComState)) :=
  Machine.closeEval (((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C).handle q).run s)

private theorem eval_init_hComRealEager (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComRealEager cap κ C).init.eval = PMF.pure ({}, fun _ => { msgLen := hComOTLen cap κ }) := by
  simp [hComRealEager, corruptRouter, Machine.comp, dynHybridWrap, hybridWrapWith, hComHybrid0,
    eagerFixedLenRouter, eagerDynSessionRouter]

theorem eval_init_hComIdeal (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C).init.eval =
      PMF.pure ({}, { cap := cap κ }) := by
  simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, hComSim0,
    IdealFunctionality.toProtocol, fHCom]

/-- Single-step party-input reduction for `hComRealEager`. -/
theorem realStep_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComInput)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    realStep cap κ C (.inl (i, x)) s =
      if i ∈ C then PMF.pure (none, s)
      else (Machine.closeEval ((eagerFixedLenRouter (hComOTLen cap κ) C).runFrom
        (liftDynParty (((hComHybrid0 cap κ C).handle (.inl (i, x))).run s.1)) s.2)).map
        fun ((r, sH'), sub') => (r, (sH', sub')) := by
  rcases s with ⟨sH, sub⟩
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, realStep]
    uc_norm! [corruptRouter_handle_inl_of_mem C _ hi]
  · simp only [hi, ↓reduceIte, realStep]
    uc_norm! [corruptRouter_handle_inl_of_notMem C _ hi, Machine.closeEval_comp_handle]

/-- Deterministic party-input step of `hComRealEager` when the hybrid handler is pure. -/
theorem realStep_inl_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∉ C) {x : HComInput} {sH sH' : HComHybridState} {sub : ℕ → FixedLenOTState}
    {r : Option HComOutput}
    (h : ((hComHybrid0 cap κ C).handle (.inl (i, x))).run sH = pure (r, sH')) :
    realStep cap κ C (.inl (i, x)) (sH, sub) = PMF.pure (r, (sH', sub)) := by
  rw [realStep_inl, ite_eq_right hi]
  uc_norm! [h, liftDynParty_pure]

/-- Routed party-input queries on `hComRealEager` always return `.inl none` without changing state.
-/
theorem realStep_inr_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComInput)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    realStep cap κ C (.inr (.inl (i, x))) s = PMF.pure (.inl none, s) := by
  rcases s with ⟨sH, sub⟩
  let M := (dynHybridWrap (hComHybrid0 cap κ C)).comp (eagerFixedLenRouter (hComOTLen cap κ) C)
  by_cases hi : i ∈ C
  · have h0 : (hComHybrid0 cap κ C).handle (.inl (i, x)) sH = pure (none, sH) := by
      fin_cases i <;> simp_all [hComHybrid0]
    refine (closeEval_corruptRouter_inr_inl_mem C M hi x (sH, sub)).trans ?_
    refine (congrArg (PMF.map _)
      (Machine.closeEval_comp_handle (dynHybridWrap (hComHybrid0 cap κ C))
        (eagerFixedLenRouter (hComOTLen cap κ) C) (.inl (i, x)) sH sub)).trans ?_
    uc_norm! [dynHybridWrap, hybridWrapWith, StateT.run, h0, liftDynParty_pure,
      Equiv.prodAssoc_apply]
  · exact closeEval_corruptRouter_inr_inl_notMem C M hi x (sH, sub)

/-- Single-step outer-network reduction for `hComRealEager`. -/
theorem realStep_outer (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    realStep cap κ C (.inr (.inr (.outer nq))) s =
      (Machine.closeEval ((eagerFixedLenRouter (hComOTLen cap κ) C).runFrom
        (liftDynParty (((hComHybrid0 cap κ C).handle (.inr nq)).run s.1)) s.2)).map
        fun ((r, sH'), sub') => (.inr (.inl r), (sH', sub')) := by
  rcases s with ⟨sH, sub⟩
  have hmap {α β : Type} (f : α → β) (p : ProbOracleComp StringOTDynSpec α) :
      liftDynParty (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) (f <$> p) =
        f <$> liftDynParty p := OracleComp.interpret_map _ _ _
  uc_norm! [realStep, closeEval_corruptRouter_inr_inr, Machine.closeEval_comp_handle,
    dynHybridWrap, hybridWrapWith, Equiv.prodAssoc_apply]
  uc_norm! [StateT.run, hmap]

/-- Deterministic outer-network step of `hComRealEager` when the hybrid handler is pure. -/
theorem realStep_outer_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {nq : HComNetQ} {sH sH' : HComHybridState} {sub : ℕ → FixedLenOTState} {r : HComNetR}
    (h : ((hComHybrid0 cap κ C).handle (.inr nq)).run sH = pure (r, sH')) :
    realStep cap κ C (.inr (.inr (.outer nq))) (sH, sub) =
      PMF.pure (.inr (.inl r), (sH', sub)) := by
  rw [realStep_outer]
  uc_norm! [h, liftDynParty_pure]

/-- Single-step subroutine-network reduction for `hComRealEager`. -/
theorem realStep_sub (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    realStep cap κ C (.inr (.inr (.sub sid rq))) s =
      let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (s.2 sid)
      PMF.pure (.inr (.inr p.1), (s.1, Function.update s.2 sid p.2)) := by
  rcases s with ⟨sH, sub⟩
  uc_norm! [realStep, closeEval_corruptRouter_inr_inr, Machine.closeEval_comp_handle,
    dynHybridWrap, hybridWrapWith, runFrom_eagerDynSessionRouter_query_inr]

/-- Corrupted-party input step on `idealStep` returns `none` without changing state. -/
theorem idealStep_inl_of_mem (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (x : HComInput) (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inl (i, x)) (sS, sF) = PMF.pure (none, (sS, sF)) :=
  closeEval_execMachine_ideal_inl_of_mem (fHCom 0 cap) (hComSim0 cap) κ hi x (sS, sF)

/-- Honest-party input step on `idealStep` runs `HComState.stepInput`. -/
theorem idealStep_inl_of_notMem (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∉ C) (x : HComInput) (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inl (i, x)) (sS, sF) =
      let p := sF.stepInput 0 i x
      PMF.pure (p.1, (sS, p.2)) := by
  refine (closeEval_execMachine_ideal_inl_of_notMem (fHCom 0 cap)
    (hComSim0 cap) κ hi x (sS, sF)).trans ?_
  uc_norm [fHCom, StateT.run, ProbComp.eval_pure]

/-- Network-query step reduction for `idealStep`. -/
theorem idealStep_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComInput HComCompNetQ)
    (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inr q) (sS, sF) =
      (ProbOracleComp.runWith (hComIdealOracle cap C)
        ((hComSim0 cap κ C).handle q sS) sF).map
        fun ((r, sS'), sF') => (r, (sS', sF')) :=
  closeEval_execMachine_ideal_inr (fHCom 0 cap) (hComSim0 cap) κ C q sS sF

/-- Routed party-input query on `idealStep` returns `.inl none` without changing state. -/
theorem idealStep_inr_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComInput)
    (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inr (.inl (i, x))) (sS, sF) = PMF.pure (.inl none, (sS, sF)) := by
  rw [idealStep_inr]
  simp [hComSim0, ProbOracleComp.runWith_pure]

/-- Outer-network step reduction for `idealStep`. -/
theorem idealStep_outer (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inr (.inr (.outer nq))) (sS, sF) =
      (ProbOracleComp.runWith (hComIdealOracle cap C) (simOuter C nq sS) sF).map
        fun ((r, sS'), sF') => (.inr (.inl r), (sS', sF')) := by
  uc_norm! [idealStep_inr, hComSim0, ProbOracleComp.runWith_map]

private theorem eq_init_of_mem_support_hComIdeal {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s : (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C).State}
    (hs : s ∈ (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C).init.eval.support) :
    (s : HComSimState (cap κ) κ × HComState) = ({}, { cap := cap κ }) := by
  uc_norm! [eval_init_hComIdeal, PMF.mem_support_pure_iff] at hs
  exact hs

/-- Exact kernel lifting for `hComProtocol0` against `hComSim0` (avoids `.State` projections). -/
theorem eval_exec_hCom_of_kernel (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : HComSimState (cap κ) κ × HComState → Prop)
    (μ : HComSimState (cap κ) κ × HComState → PMF (HComHybridState × (ℕ → FixedLenOTState)))
    (hstep : ∀ q (sS : HComSimState (cap κ) κ) (sF : HComState), Inv (sS, sF) →
      (μ (sS, sF)).bind (fun t => realStep cap κ C q t) =
      (idealStep cap κ C q (sS, sF)).bind fun y => (μ y.2).map fun t => (y.1, t))
    (hkeep : ∀ q (sS : HComSimState (cap κ) κ) (sF : HComState), Inv (sS, sF) →
      ∀ y ∈ (idealStep cap κ C q (sS, sF)).support, Inv y.2)
    (hinit : PMF.pure (({} : HComHybridState), fun _ : ℕ => { msgLen := hComOTLen cap κ }) =
      μ ({}, { cap := cap κ }))
    (hinitInv : Inv ({}, { cap := cap κ }))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (z : List Bool) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  dsimp only [exec]
  rw [eval_run_corruptRouter_hComProtocol0_eq_eager]
  refine Machine.eval_run_eq_of_kernel (hComRealEager cap κ C)
    (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C) Inv μ
    (fun q s hs => hstep q s.1 s.2 hs) (fun q s hs y hy => hkeep q s.1 s.2 hs y hy)
    ?_ (fun _ hs => eq_init_of_mem_support_hComIdeal hs ▸ hinitInv) (Z κ z)
  uc_norm [eval_init_hComRealEager, eval_init_hComIdeal]
  exact hinit

/-- Budgeted kernel closeness lifting for `hComProtocol0` against `hComSim0`. -/
theorem closeTo_exec_hCom_of_kernel (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : HComSimState (cap κ) κ × HComState → Prop)
    (μ : HComSimState (cap κ) κ × HComState → PMF (HComHybridState × (ℕ → FixedLenOTState)))
    (budget : HComSimState (cap κ) κ × HComState → ENNReal) (δ : ENNReal)
    (hinit : PMF.pure (({} : HComHybridState), fun _ : ℕ => { msgLen := hComOTLen cap κ }) =
      μ ({}, { cap := cap κ }))
    (hinitInv : Inv ({}, { cap := cap κ }) ∧ budget ({}, { cap := cap κ }) ≤ δ)
    (hstep : ∀ (q : HComExecQ) (sS : HComSimState (cap κ) κ) (sF : HComState)
      (k₁ : HComExecSpec q × (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool)
      (k₂ : HComExecSpec q × (HComSimState (cap κ) κ × HComState) → PMF Bool),
      Inv (sS, sF) →
      (∀ r s'', Inv s'' →
        CloseTo ((μ s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budget s'')) →
      CloseTo ((μ (sS, sF)).bind fun t => (realStep cap κ C q t).bind k₁)
        ((idealStep cap κ C q (sS, sF)).bind k₂) (budget (sS, sF)))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (z : List Bool) :
    CloseTo (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval δ := by
  rw [exec_dummyAdversary]
  dsimp only [exec]
  rw [eval_run_corruptRouter_hComProtocol0_eq_eager]
  refine Machine.closeTo_eval_run_of_kernel (hComRealEager cap κ C)
    (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C) Inv μ budget δ (Z κ z)
    ?_ (fun _ hs => eq_init_of_mem_support_hComIdeal hs ▸ hinitInv)
    fun q s k₁ k₂ hs hk => hstep q s.1 s.2 k₁ k₂ hs hk
  uc_norm [eval_init_hComRealEager, eval_init_hComIdeal]
  exact hinit

/-- Exact `0`-error simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`). -/
theorem eval_exec_bothCorrupt (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  refine eval_exec_hCom_of_kernel cap κ C (fun _ => True) (fun st => PMF.pure ({}, st.1.sub))
    ?_ (fun _ _ _ _ _ _ => trivial) rfl trivial Z z
  intro q sS sF _
  rw [PMF.pure_bind]
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, rq⟩))
  · fin_cases i <;> simp [realStep_inl, idealStep_inl_of_mem, h0, h1]
  · simp [realStep_inr_inl, idealStep_inr_inl]
  · rw [realStep_outer, idealStep_outer]
    dsimp only [hComHybrid0, simOuter, StateT.run]
    cases nq <;>
      simp only [h0, h1, decide_true, Bool.true_or, ↓reduceIte, ProbOracleComp.runWith_pure,
        liftDynParty_pure, pmf_norm] <;> uc_norm
  · rw [realStep_sub, idealStep_inr]
    simp [hComSim0, h0, ProbOracleComp.runWith_pure]

end HCom

end Cslib.Crypto.Protocols.UC
