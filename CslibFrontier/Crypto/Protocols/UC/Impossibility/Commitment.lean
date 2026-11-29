/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Probability.PMF

/-!
# Canetti–Fischlin Plain-Model Impossibility of UC Bit Commitment

This module proves an adaptation, and special case, of the Canetti–Fischlin impossibility theorem
([CanettiFischlin2001], Theorem 6) for the ideal bit-commitment functionality `fcom` and
plain-model commitment schemes `PlainCommitmentScheme` defined in
`CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment`: no plain-model two-party commitment
scheme with one commitment message, one opening message, polynomial-call-bounded verification, and
nontrivial completeness UC-realizes `fcom`.

Scope relative to the source. Theorem 6 covers every bilateral, terminating protocol with
non-negligible termination, even against simulators that may depend on the environment. The
result here is narrower:
- `PlainCommitmentScheme` sends exactly one commitment message and one opening message;
- the asymptotic statement `not_realizes_fcom` assumes that the honest acceptance probabilities on
  `false` and `true` eventually sum to at least `1 + c` for a constant `c > 0`;
- `Realizes` supplies one simulator family `S κ C` before the environment is chosen; `S` receives
  the static corruption set, so separate simulators for `C = {0}` and `C = {1}` (as in the concrete
  trade-off `acceptProb_add_le_one_add_advantage`) are components of one such family, and what is
  not covered is the source's simulator that may depend on the environment;
- `PolyBounded` counts oracle calls and allows arbitrary pure computation between them, so the
  budgets of `corruptReceiverEnv_polyBounded` and `corruptCommitterEnv_polyBounded` are call
  counts, not efficient machine realizations.
Impossibility for this statistical, call-bounded notion does not by itself give impossibility of
computational UC commitment; general bilateral protocols and the computational setting remain
open here.

The Canetti–Fischlin impossibility proof proceeds by combining two environments against the dummy
adversary:
1. **Corrupted-receiver experiment (`C = {1}`, `corruptReceiverEnv`):** Honest committer `0`
   commits to `b`, the environment reads the commit message `c`, honest committer `0` opens, the
   environment reads the opening message `o`, and the environment runs `scheme.verify κ c o` to
   check whether `res = some b`. In the real execution with `dummyAdversary`, this succeeds with
   probability `scheme.acceptProb κ b` (`eval_exec_real_corruptReceiverEnv`). In the ideal execution
   with any simulator `S₁`, while `fcom` is in state `.committed b recDel` before opening, `fcom`'s
   responses on `C = {1}` depend only on the receipt-delivery flag `recDel` and are independent of
   `b` (`runFrom_fcom_committed`), so `S₁` must produce its commit message `c` and post-commit
   state `(st₁, recDel₁)` without knowing `b`.
2. **Corrupted-committer equivocation experiment (`C = {0}`, `corruptCommitterEnv`):** Using `S₁`,
   the environment runs `S₁`'s pre-open commit simulation (`simCommit S₁ κ`, which is independent
   of `b`) and delivers the resulting commit message `c` to honest receiver `1`, checking that `1`
   outputs `some .receipt`. It then runs `S₁`'s opening simulation `simOpen S₁ b κ st₁ recDel₁` for
   bit `b`, delivers the resulting opening message `o` to honest receiver `1`, and checks whether
   `1` outputs `some (.opened b)`.
   - In the **real** world (`C = {0}`), because honest receiver `1`'s state in the plain model
     depends only on the delivered messages `c` and `o`, the real execution with
     `corruptCommitterEnv` is identical to the ideal execution of `corruptReceiverEnv` with `S₁`
     (`exec_real_corruptCommitterEnv_eq_exec_fcom_corruptReceiverEnv`).
   - In the **ideal** world (`C = {0}`), once honest receiver `1` observes `some .receipt` from
     `fcom`, `fcom`'s state is locked to `.active b* phase` for a single bit `b* : Bool` before `b`
     is used (`runFrom_execMachine_fcom_locked`), so `fcom` can never output `some (.opened (!b*))`.
     Thus, for every simulator `S₀`, the ideal success probabilities of
     `corruptCommitterEnv S₁ false` and `corruptCommitterEnv S₁ true` sum to at most `1`
     (`succProbability_exec_fcom_corruptCommitterEnv_add_le_one`).

Combining both experiments via the triangle inequality yields the quantitative trade-off
`acceptProb_add_le_one_add_advantage` and the concrete and asymptotic impossibility theorems
`not_emulatesDummyWithin_fcom`, `not_realizesWithin_fcom`, `not_realizes_fcom`, and
`not_realizes_fcom_of_perfectlyComplete`.

These theorems rest on the corrupted-committer / corrupted-receiver swap above, not on a difference
in honest outputs. Honest parties see the same kinds of outputs in both worlds: the committer never
gets an output, and the receiver gets `some .receipt` and then `some (.opened b)` only after the
adversary delivers the messages (`deliverCommit` and `deliverOpen` on the network in the real world,
on the backdoor of `fcom` in the ideal world). In particular, an environment that commits and then
queries receiver `1` sees `none` in both worlds. The test file has an explicit `C = ∅` simulator for
a one-time-pad scheme under which two fixed honest schedules are perfectly simulated.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fcomCommittedView`,
  `Cslib.Crypto.Protocols.UC.fcomLocked`: state-abstraction machines capturing pre-open hiding
  (`C = {1}`) and post-commit binding (`C = {0}`) of `fcom`.
* `Cslib.Crypto.Protocols.UC.honestCommitEnv`,
  `Cslib.Crypto.Protocols.UC.corruptReceiverEnv`,
  `Cslib.Crypto.Protocols.UC.corruptCommitterEnv`: honest-completeness, corrupted-receiver, and
  corrupted-committer equivocation environments.

## Main results

* `Cslib.Crypto.Protocols.UC.runFrom_fcom_committed`,
  `Cslib.Crypto.Protocols.UC.runFrom_execMachine_fcom_locked`: pre-open hiding and post-commit
  binding of `fcom`.
* `Cslib.Crypto.Protocols.UC.eval_exec_honestCommitEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_corruptReceiverEnv`,
  `Cslib.Crypto.Protocols.UC.exec_real_corruptCommitterEnv_eq_exec_fcom_corruptReceiverEnv`:
  exact execution laws for honest completeness, corrupted-receiver extraction, and plain-model
  man-in-the-middle equivocation.
* `Cslib.Crypto.Protocols.UC.succProbability_exec_fcom_corruptCommitterEnv_add_le_one`:
  ideal-world binding bounds the sum of equivocation success probabilities on `false` and `true`
  by `1`.
* `Cslib.Crypto.Protocols.UC.acceptProb_add_le_one_add_advantage`: quantitative Canetti–Fischlin
  lower bound relating completeness to $C = \{1\}$ and $C = \{0\}$ distinguishing advantages.
* `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fcom`,
  `Cslib.Crypto.Protocols.UC.not_realizesWithin_fcom`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fcom`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fcom_of_perfectlyComplete`: concrete and asymptotic
  impossibility of UC bit commitment in the plain model.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: Figure 2
  ($\mathcal{F}_{\mathrm{com}}$) and Theorem 6 (impossibility in the plain model), numbered as in
  the full version (Cryptology ePrint Archive, Report 2001/055).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and emulation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open OracleComp (sumHandler)
open scoped NNReal ENNReal

/-! ### Pre-open hiding and post-commit binding of `fcom` -/

/-- Deterministic transition of `corruptRouter {1} (fcom.toProtocol κ {1})` on the network port
while `fcom` is in state `CommitmentState.committed b recDel` (independent of `b`). -/
@[expose] def fcomCommittedStep
    (q : RoutedNetQ 2 CommitmentInput CommitmentBackdoor) (recDel : Bool) :
    RoutedNetR CommitmentOutput (Option CommitmentOutput) × Bool :=
  match q with
  | .inl (i, x) =>
    if i = 0 then (.inl none, recDel)
    else match x with
      | .query => (.inl (if recDel then some .receipt else none), recDel)
      | _ => (.inl none, recDel)
  | .inr .query => (.inr (some .receipt), recDel)
  | .inr .deliverCommit => (.inr none, true)
  | .inr .deliverOpen => (.inr none, recDel)

/-- Bit-independent machine capturing the adversary's view of
`corruptRouter {1} (fcom.toProtocol κ {1})` while `fcom` is in state
`CommitmentState.committed b recDel`: committer `0` is honest (`0 ∉ {1}`), so `0`'s port returns
`none`, while receiver `1`'s `.query` port and the backdoor depend only on the receipt-delivery flag
`recDel : Bool` and not on `b`. -/
@[expose] def fcomCommittedView :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput))) where
  State := Bool
  init := pure false
  handle q recDel := pure (fcomCommittedStep q recDel)

private def fcomCommittedState (recDel : Bool) : fcomCommittedView.State := recDel

private def fcomRouterState (κ : ℕ) (C : Finset (Fin 2)) (s : CommitmentState) :
    (corruptRouter C (fcom.toProtocol κ C)).State := s

/-- `fcomCommittedView` makes zero oracle calls per activation. -/
theorem fcomCommittedView_isBounded : fcomCommittedView.IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- On state `CommitmentState.committed b recDel`, every network-port query to
`corruptRouter {1} (fcom.toProtocol κ {1})` steps `recDel` according to `fcomCommittedStep q recDel`
and keeps the committed bit at `b`. -/
theorem handle_corruptRouter_fcom_committed (κ : ℕ) (b : Bool)
    (q : RoutedNetQ 2 CommitmentInput CommitmentBackdoor) (recDel : Bool) :
    ((corruptRouter ({1} : Finset (Fin 2)) (fcom.toProtocol κ {1})).handle (.inr q)).run
      (.committed b recDel) =
      Prod.map _root_.id (.committed b) <$> (fcomCommittedView.handle q).run recDel := by
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> cases x <;> cases recDel <;> rfl
  · cases q <;> cases recDel <;> rfl

/-- **Pre-open hiding of `fcom` for `C = {1}`:** when only receiver `1` is corrupted, running any
network program against `corruptRouter {1} (fcom.toProtocol κ {1})` from
`CommitmentState.committed b recDel` factors through the bit-independent machine
`fcomCommittedView`. -/
theorem runFrom_fcom_committed (κ : ℕ) (b : Bool) {α : Type}
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α)
    (recDel : Bool) :
    (corruptRouter ({1} : Finset (Fin 2)) (fcom.toProtocol κ {1})).runFrom
      (liftNet program) (.committed b recDel) =
      Prod.map _root_.id (.committed b) <$> fcomCommittedView.runFrom program recDel :=
  runFrom_liftNet_map_state (corruptRouter ({1} : Finset (Fin 2)) (fcom.toProtocol κ {1}))
    fcomCommittedView (CommitmentState.committed b)
    (handle_corruptRouter_fcom_committed κ b) program recDel

/-- State-restricted version of `fcom.toProtocol` once bit `bStar` has been committed: the state is
`phase : CommitmentPhase`, and the committed bit `bStar` can never be altered. -/
@[expose] def fcomLocked (bStar : Bool) :
    Machine OracleSpec.empty
      (protocolSpec 2 CommitmentInput CommitmentOutput
        CommitmentBackdoor (Option CommitmentOutput)) where
  State := CommitmentPhase
  init := pure {}
  handle q phase :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        match x with
        | .openCom => pure (none, { phase with opened := true })
        | _ => pure (none, phase)
      else
        match x with
        | .query =>
          if phase.openDelivered then
            pure (some (.opened bStar), phase)
          else if phase.recDelivered then
            pure (some .receipt, phase)
          else
            pure (none, phase)
        | _ => pure (none, phase)
    | .inr .query =>
      if phase.opened then
        pure (some (.opened bStar), phase)
      else
        pure (some .receipt, phase)
    | .inr .deliverCommit =>
      pure (none, { phase with recDelivered := true })
    | .inr .deliverOpen =>
      if phase.opened && phase.recDelivered then
        pure (none, { phase with openDelivered := true })
      else
        pure (none, phase)

/-- **Post-commit binding of `fcom`:** from `CommitmentState.active bStar phase`, every activation
of `fcom.toProtocol` factors through `fcomLocked bStar`. -/
theorem handle_fcom_locked (κ : ℕ) (C : Finset (Fin 2)) (bStar : Bool)
    (q : RoutedNetQ 2 CommitmentInput CommitmentBackdoor) (phase : CommitmentPhase) :
    ((fcom.toProtocol κ C).handle q).run (.active bStar phase) =
      Prod.map _root_.id (.active bStar) <$> ((fcomLocked bStar).handle q).run phase := by
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> cases x <;> rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;> rfl
  · cases q <;> rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

/-- Running an adversary `S₀` against `fcom` from state `CommitmentState.active bStar phase`
factors through `fcomLocked bStar`. -/
theorem runFrom_execMachine_fcom_locked {AdvQ AdvR : Type}
    (S₀ : FcomAdversary AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (bStar : Bool) {α : Type}
    (program : ProbOracleComp (execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR) α)
    (stS : (S₀ κ C).State) (phase : CommitmentPhase) :
    (execMachine fcom.toProtocol S₀ κ C).runFrom
      program (stS, .active bStar phase) =
      Prod.map _root_.id (Prod.map _root_.id (.active bStar)) <$>
        ((liftAdversary (S₀ κ C)).comp (corruptRouter C (fcomLocked bStar))).runFrom
          program (stS, phase) :=
  Machine.runFrom_map_state
    (execMachine fcom.toProtocol S₀ κ C)
    ((liftAdversary (S₀ κ C)).comp (corruptRouter C (fcomLocked bStar)))
    (Prod.map _root_.id (.active bStar))
    (Machine.comp_handle_map_state (liftAdversary (S₀ κ C))
      (corruptRouter C (fcom.toProtocol κ C)) (corruptRouter C (fcomLocked bStar))
      (.active bStar)
      (handle_corruptRouter_map_state C (fcom.toProtocol κ C) (fcomLocked bStar)
        (.active bStar) (handle_fcom_locked κ C bStar)))
    program (stS, phase)

/-! ### Honest completeness and Canetti–Fischlin attack environments -/

section Environments

variable {CommitMsg OpenMsg : Type}

/-- Honest-execution environment (`C = ∅`) that instructs committer `0` to commit to `b`, forwards
the commit message `c` to receiver `1`, instructs committer `0` to open, forwards the opening
message `o` to receiver `1`, and checks whether receiver `1` outputs `some (.opened b)`. -/
@[expose] def honestCommitEnv (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) := fun _ _ => do
  let _ ← queryParty 0 (.commit b)
  let r₁ ← queryAdv (.inr .readCommit)
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← queryAdv (.inr (.deliverCommit c))
    let _ ← queryParty 0 .openCom
    let r₂ ← queryAdv (.inr .readOpen)
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let _ ← queryAdv (.inr (.deliverOpen o))
      let out ← queryParty 1 .query
      return decide (out = some (.opened b))
    | _ => return false
  | _ => return false

private def plainRouterState [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (κ : ℕ) (C : Finset (Fin 2))
    (s₁ : CommitterState CommitMsg OpenMsg) (s₂ : ReceiverState CommitMsg) :
    (corruptRouter C (scheme.toProtocol κ C)).State := (s₁, s₂)

private theorem init_corruptRouter_toProtocol [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (scheme.toProtocol κ C)).init =
      pure (plainRouterState scheme κ C .idle .waiting) := rfl

private theorem handle_plainRouter_commit [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (b : Bool) (s₂ : ReceiverState CommitMsg) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (Sum.inl (0, .commit b))).run
      (plainRouterState scheme κ C .idle s₂) =
      (fun co => (none, plainRouterState scheme κ C (.committed co.1 co.2) s₂)) <$>
        ProbOracleComp.sample (scheme.commit κ b) := by
  rw [corruptRouter_handle_inl_of_notMem C _ h0]
  dsimp only [PlainCommitmentScheme.toProtocol, plainRouterState, StateT.run]
  simp only [h0, ↓reduceIte, bind_pure_comp]
  rfl

private theorem handle_plainRouter_openCom [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (c : CommitMsg) (o : OpenMsg) (s₂ : ReceiverState CommitMsg) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (Sum.inl (0, .openCom))).run
      (plainRouterState scheme κ C (.committed c o) s₂) =
      pure (none, plainRouterState scheme κ C (.opened c o) s₂) := by
  rw [corruptRouter_handle_inl_of_notMem C _ h0]
  dsimp only [PlainCommitmentScheme.toProtocol, plainRouterState, StateT.run]
  simp only [h0, ↓reduceIte]
  rfl

private theorem handle_plainRouter_readCommit [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ) (C : Finset (Fin 2))
    (c : CommitMsg) (o : OpenMsg) (s₂ : ReceiverState CommitMsg) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (Sum.inr (.inr .readCommit))).run
      (plainRouterState scheme κ C (.committed c o) s₂) =
      pure (.inr (.commitMsg (some c)), plainRouterState scheme κ C (.committed c o) s₂) := rfl

private theorem handle_plainRouter_readOpen [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ) (C : Finset (Fin 2))
    (c : CommitMsg) (o : OpenMsg) (s₂ : ReceiverState CommitMsg) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (Sum.inr (.inr .readOpen))).run
      (plainRouterState scheme κ C (.opened c o) s₂) =
      pure (.inr (.openMsg (some o)), plainRouterState scheme κ C (.opened c o) s₂) := rfl

private theorem handle_plainRouter_deliverCommit_empty [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ) (c : CommitMsg) (o : OpenMsg) :
    ((corruptRouter ∅ (scheme.toProtocol κ ∅)).handle (Sum.inr (.inr (.deliverCommit c)))).run
      (plainRouterState scheme κ ∅ (.committed c o) .waiting) =
      pure (.inr .ack, plainRouterState scheme κ ∅ (.committed c o) (.committed c)) := by
  rw [corruptRouter_handle_inr_inr]
  dsimp only [PlainCommitmentScheme.toProtocol, plainRouterState, StateT.run, Functor.map,
    StateT.map]
  simp only [Finset.notMem_empty, ↓reduceIte, bind_pure_comp, map_pure]
  rfl

private theorem handle_plainRouter_deliverOpen_empty [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ) (c : CommitMsg) (o : OpenMsg) :
    ((corruptRouter ∅ (scheme.toProtocol κ ∅)).handle (Sum.inr (.inr (.deliverOpen o)))).run
      (plainRouterState scheme κ ∅ (.opened c o) (.committed c)) =
      (fun res => (.inr .ack, plainRouterState scheme κ ∅ (.opened c o) (.finished res))) <$>
        ProbOracleComp.sample (scheme.verify κ c o) := by
  rw [corruptRouter_handle_inr_inr]
  dsimp only [PlainCommitmentScheme.toProtocol, plainRouterState, StateT.run, Functor.map,
    StateT.map]
  simp only [Finset.notMem_empty, ↓reduceIte, bind_pure_comp, Functor.map_map]
  rfl

private theorem handle_plainRouter_query_finished
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ) (C : Finset (Fin 2))
    (h1 : (1 : Fin 2) ∉ C) (s₁ : CommitterState CommitMsg OpenMsg) (res : Option Bool) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (Sum.inl (1, .query))).run
      (plainRouterState scheme κ C s₁ (.finished res)) =
      pure (res.map CommitmentOutput.opened, plainRouterState scheme κ C s₁ (.finished res)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [corruptRouter_handle_inl_of_notMem C _ h1]
  dsimp only [PlainCommitmentScheme.toProtocol, plainRouterState, StateT.run]
  cases res <;> simp only [h10, h1, ↓reduceIte] <;> rfl

private theorem handle_plainRouter_deliverCommit_zero [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ)
    (s₁ : CommitterState CommitMsg OpenMsg) (c : CommitMsg) :
    ((corruptRouter {0} (scheme.toProtocol κ {0})).handle (Sum.inr (.inr (.deliverCommit c)))).run
      (plainRouterState scheme κ {0} s₁ .waiting) =
      pure (.inr .ack, plainRouterState scheme κ {0} s₁ (.committed c)) := rfl

private theorem handle_plainRouter_query_committed_zero
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ)
    (s₁ : CommitterState CommitMsg OpenMsg) (c : CommitMsg) :
    ((corruptRouter {0} (scheme.toProtocol κ {0})).handle (Sum.inl (1, .query))).run
      (plainRouterState scheme κ {0} s₁ (.committed c)) =
      pure (some .receipt, plainRouterState scheme κ {0} s₁ (.committed c)) := rfl

private theorem handle_plainRouter_deliverOpen_zero [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ)
    (s₁ : CommitterState CommitMsg OpenMsg) (c : CommitMsg) (o : OpenMsg) :
    ((corruptRouter {0} (scheme.toProtocol κ {0})).handle (Sum.inr (.inr (.deliverOpen o)))).run
      (plainRouterState scheme κ {0} s₁ (.committed c)) =
      (fun res => (.inr .ack, plainRouterState scheme κ {0} s₁ (.finished res))) <$>
        ProbOracleComp.sample (scheme.verify κ c o) := by
  rw [corruptRouter_handle_inr_inr]
  dsimp only [PlainCommitmentScheme.toProtocol, plainRouterState, StateT.run, Functor.map,
    StateT.map]
  simp only [Finset.mem_singleton, ↓reduceIte, bind_pure_comp, Functor.map_map]
  rfl

/-- With no corruptions (`C = ∅`) and `dummyAdversary`, running `honestCommitEnv b` on
`scheme.toProtocol` has the exact distribution `scheme.acceptGame κ b`. -/
theorem eval_exec_honestCommitEnv [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestCommitEnv b) κ z).eval =
      scheme.acceptGame κ b := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, honestCommitEnv, PlainCommitmentScheme.acceptGame,
    init_corruptRouter_toProtocol, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    pure_bind, map_bind]
  rw [handle_plainRouter_commit scheme κ ∅ (Finset.notMem_empty 0)]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  refine congrArg ProbComp.eval (bind_congr fun co => ?_)
  rw [handle_plainRouter_readCommit]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, map_bind]
  rw [handle_plainRouter_deliverCommit_empty, Machine.closeProgram_pure, pure_bind,
    handle_plainRouter_openCom scheme κ ∅ (Finset.notMem_empty 0),
    Machine.closeProgram_pure, pure_bind, handle_plainRouter_readOpen]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_plainRouter_deliverOpen_empty]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  refine bind_congr fun res => ?_
  rw [handle_plainRouter_query_finished scheme κ ∅ (Finset.notMem_empty 1)]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_pure, map_pure]
  rcases res with _ | (_ | _) <;> cases b <;> rfl

/-- **Canetti–Fischlin Corrupted-Receiver Environment (`C = {1}`):** honest committer `0` commits to
`b`, the environment reads the commit message `c` from the network, honest committer `0` opens, the
environment reads the opening message `o` from the network, and the environment runs honest receiver
verification `scheme.verify κ c o` internally to test whether `res = some b`. -/
@[expose] def corruptReceiverEnv (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) := fun κ _ => do
  let _ ← queryParty 0 (.commit b)
  let r₁ ← queryAdv (.inr .readCommit)
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← queryParty 0 .openCom
    let r₂ ← queryAdv (.inr .readOpen)
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let res ← ProbOracleComp.sample (scheme.verify κ c o)
      return decide (res = some b)
    | _ => return false
  | _ => return false

/-- If `scheme.verify` has polynomial call budget `pV`, then `corruptReceiverEnv scheme b` has
polynomial call budget `pV + 4`. -/
theorem corruptReceiverEnv_polyBounded {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (b : Bool) : (corruptReceiverEnv scheme b).PolyBounded (pV + 4) := fun κ _ => by
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat, corruptReceiverEnv]
  have hbud : pV.eval κ + 4 = 1 + (1 + (1 + (1 + pV.eval κ))) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun r₂ => ?_
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  simp only [bind_pure_comp]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isQueryBounded_sample (hV κ c o))

/-- In the real execution with `C = {1}` and `dummyAdversary`, `corruptReceiverEnv scheme b`
evaluates to `scheme.acceptGame κ b`. -/
theorem eval_exec_real_corruptReceiverEnv [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {1} (corruptReceiverEnv scheme b) κ z).eval =
      scheme.acceptGame κ b := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptReceiverEnv, PlainCommitmentScheme.acceptGame,
    init_corruptRouter_toProtocol, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    pure_bind, map_bind]
  rw [handle_plainRouter_commit scheme κ {1} (by decide)]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  refine congrArg ProbComp.eval (bind_congr fun co => ?_)
  rw [handle_plainRouter_readCommit]
  simp only [Machine.closeProgram_pure, pure_bind, bind_pure_comp, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_plainRouter_openCom scheme κ {1} (by decide), Machine.closeProgram_pure, pure_bind,
    handle_plainRouter_readOpen]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_map, Machine.runFrom_sample,
    Machine.closeProgram_map, Machine.closeProgram_sample, Functor.map_map]
  rfl

/-- Pre-open commit simulation of a simulator `S₁` for `C = {1}` against the bit-independent
functionality view `fcomCommittedView`: initializes `S₁ κ {1}` and runs its activation on
`.inr .readCommit` from `recDel = false`. -/
def simCommit (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (κ : ℕ) :
    ProbComp ((RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg) × (S₁ κ {1}).State) ×
      Bool) := do
  let st₀ ← (S₁ κ {1}).init
  Machine.closeProgram
    (fcomCommittedView.runFrom (((S₁ κ {1}).handle (.inr .readCommit)).run st₀)
      (fcomCommittedState false))

/-- Post-open opening simulation of `S₁` for `C = {1}` from post-commit state `(st₁, recDel₁)` when
`fcom` has opened bit `b`. -/
def simOpen (S₁ : PlainCommitmentSim CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool) :
    ProbComp (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) :=
  (Prod.fst ∘ Prod.fst) <$> Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2)) (fcom.toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr .readOpen)).run st₁))
      (fcomRouterState κ {1} (.opened b recDel₁)))

/-- If `S₁ κ {1}` has per-activation budget `t`, then `simCommit S₁ κ` makes at most `2 * t`
queries. -/
theorem isQueryBounded_simCommit {S₁ : PlainCommitmentSim CommitMsg OpenMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) : (simCommit S₁ κ).IsQueryBounded (2 * t) :=
  (hS.1.bind fun st₀ =>
    (Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom fcomCommittedView_isBounded (hS.2 (.inr .readCommit) st₀)
        (fcomCommittedState false))).mono (by rw [Nat.mul_one])).mono (by omega)

/-- If `S₁ κ {1}` has per-activation budget `t`, then `simOpen S₁ b κ st₁ recDel₁` makes at most `t`
queries. -/
theorem isQueryBounded_simOpen {S₁ : PlainCommitmentSim CommitMsg OpenMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (b : Bool) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool) :
    (simOpen S₁ b κ st₁ recDel₁).IsQueryBounded t := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isQueryBounded_closeProgram ?_)
  simpa only [Nat.zero_add, Nat.mul_one, liftNet] using Machine.isQueryBounded_runFrom
    (corruptRouter_fcom_isBounded κ {1})
    (Machine.isQueryBounded_liftRightProgram _ (hS.2 (.inr .readOpen) st₁))
    (fcomRouterState κ {1} (.opened b recDel₁))

/-- First phase of the Canetti–Fischlin corrupted-committer environment (`C = {0}`), completely
independent of the target bit `b`: run `simCommit S₁ κ` and, if it produces a commit message `c`,
deliver `c` to honest receiver `1` and return `some (st₁, recDel₁)`. -/
@[expose] def corruptCommitterPrefix (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (κ : ℕ) :
    ProbOracleComp (execSpec 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)))
      (Option ((S₁ κ {1}).State × Bool)) := do
  let ((r₁, st₁), recDel₁) ← ProbOracleComp.sample (simCommit S₁ κ)
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← queryAdv (.inr (.deliverCommit c))
    return some (st₁, recDel₁)
  | _ => return none

/-- Second phase of the Canetti–Fischlin corrupted-committer environment (`C = {0}`) for target bit
`b`: verify that honest receiver `1` output `some .receipt` after the commit phase, run
`simOpen S₁ b κ st₁ recDel₁` to obtain an equivocated opening `o` for `b`, deliver `o` to
receiver `1`, and check whether receiver `1` outputs `some (.opened b)`. -/
@[expose] def corruptCommitterSuffix (S₁ : PlainCommitmentSim CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) :
    Option ((S₁ κ {1}).State × Bool) →
    ProbOracleComp (execSpec 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) Bool
  | some (st₁, recDel₁) => do
    let recOut ← queryParty 1 .query
    if recOut = some .receipt then
      let r₂ ← ProbOracleComp.sample (simOpen S₁ b κ st₁ recDel₁)
      match r₂ with
      | .inr (.openMsg (some o)) =>
        let _ ← queryAdv (.inr (.deliverOpen o))
        let openOut ← queryParty 1 .query
        return decide (openOut = some (.opened b))
      | _ => return false
    else
      return false
  | none => return false

/-- **Canetti–Fischlin Corrupted-Committer Equivocation Environment (`C = {0}`):** runs
`corruptCommitterPrefix S₁ κ` followed by `corruptCommitterSuffix S₁ b κ`. -/
@[expose] def corruptCommitterEnv (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) := fun κ _ => do
  let pre ← corruptCommitterPrefix S₁ κ
  corruptCommitterSuffix S₁ b κ pre

/-- If `S₁` at `C = {1}` has polynomial call budget `pS`, then `corruptCommitterEnv S₁ b` has
polynomial call budget `3 * pS + 4`. -/
theorem corruptCommitterEnv_polyBounded {S₁ : PlainCommitmentSim CommitMsg OpenMsg}
    {pS : Polynomial ℕ} (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) (b : Bool) :
    (corruptCommitterEnv S₁ b).PolyBounded (3 * pS + 4) := fun κ _ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, corruptCommitterEnv,
    corruptCommitterPrefix]
  have hbud : 3 * pS.eval κ + 4 = (2 * pS.eval κ + 1) + (1 + (pS.eval κ + (1 + 1))) := by omega
  rw [hbud]
  refine ((Machine.isQueryBounded_sample (isQueryBounded_simCommit (hS κ))).bind fun x => ?_).bind
    fun pre => ?_
  · rcases x with ⟨⟨r₁, _⟩, _⟩
    rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    simp only [bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · rcases pre with _ | ⟨st₁, recDel₁⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · refine (OracleComp.IsCostBounded.query _).bind fun recOut => ?_
      split_ifs <;> try exact OracleComp.IsCostBounded.pure _ _
      refine (Machine.isQueryBounded_sample (isQueryBounded_simOpen (hS κ) b st₁ recDel₁)).bind
        fun r₂ => ?_
      rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
      refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
      simp only [bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- The common closed probabilistic program underlying both the ideal corrupted-receiver execution
(`exec fcom.toProtocol S₁ {1} (corruptReceiverEnv scheme b)`) and the real corrupted-committer
execution (`exec scheme.toProtocol (dummyAdversary 2 _ _) {0} (corruptCommitterEnv S₁ b)`). -/
@[expose] def simulatedTranscriptGame (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) : ProbComp Bool := do
  let ((r₁, st₁), recDel₁) ← simCommit S₁ κ
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let r₂ ← simOpen S₁ b κ st₁ recDel₁
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let res ← scheme.verify κ c o
      return decide (res = some b)
    | _ => return false
  | _ => return false

private def fcomExecState {AdvQ AdvR : Type}
    (S : FcomAdversary AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (st : (S κ C).State) (s : CommitmentState) :
    (execMachine fcom.toProtocol S κ C).State := (st, s)

private theorem init_execMachine_fcom {AdvQ AdvR : Type}
    (S : FcomAdversary AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine fcom.toProtocol S κ C).init =
      (fun sA => fcomExecState S κ C sA .idle) <$> (S κ C).init := by
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, fcom,
    IdealFunctionality.toProtocol, fcomExecState, pure_bind, bind_pure_comp]

private theorem handle_execMachine_fcom_commit {AdvQ AdvR : Type}
    (S₁ : FcomAdversary AdvQ AdvR)
    (b : Bool) (κ : ℕ) (st₀ : (S₁ κ {1}).State) :
    ((execMachine fcom.toProtocol S₁ κ {1}).handle (Sum.inl (0, .commit b))).run
      (fcomExecState S₁ κ {1} st₀ .idle) =
      pure (none, fcomExecState S₁ κ {1} st₀ (.committed b false)) := rfl

private theorem handle_execMachine_fcom_openCom {AdvQ AdvR : Type}
    (S₁ : FcomAdversary AdvQ AdvR)
    (b : Bool) (κ : ℕ) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool) :
    ((execMachine fcom.toProtocol S₁ κ {1}).handle (Sum.inl (0, .openCom))).run
      (fcomExecState S₁ κ {1} st₁ (.committed b recDel₁)) =
      pure (none, fcomExecState S₁ κ {1} st₁ (.opened b recDel₁)) := rfl

private def fcomCommittedStateVal (s : fcomCommittedView.State) : Bool := s

private def execReplyInr {AdvQ AdvR : Type} (q : AdvQ) (r : AdvR) :
    execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR (Sum.inr q) := r

private theorem handle_execMachine_fcom_committed_inr {AdvQ AdvR : Type}
    (S₁ : FcomAdversary AdvQ AdvR)
    (b : Bool) (κ : ℕ) (q : AdvQ) (st₀ : (S₁ κ {1}).State) (recDel : Bool) :
    ((execMachine fcom.toProtocol S₁ κ {1}).handle (Sum.inr q)).run
      (fcomExecState S₁ κ {1} st₀ (.committed b recDel)) =
      (fun x : (AdvR × (S₁ κ {1}).State) × fcomCommittedView.State =>
        let ((r, st'), s') := x
        (execReplyInr q r,
          fcomExecState S₁ κ {1} st' (.committed b (fcomCommittedStateVal s')))) <$>
        fcomCommittedView.runFrom (((S₁ κ {1}).handle q).run st₀) (fcomCommittedState recDel) := by
  rw [execMachine_handle_inr, fcomExecState, runFrom_fcom_committed κ b, Functor.map_map]
  rfl

/-- In the ideal world with `C = {1}`, running `corruptReceiverEnv scheme b` with simulator `S₁`
against `fcom` produces `simulatedTranscriptGame scheme S₁ b κ`. -/
theorem exec_fcom_corruptReceiverEnv_eq (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    exec fcom.toProtocol S₁ {1} (corruptReceiverEnv scheme b) κ z =
      simulatedTranscriptGame scheme S₁ b κ := by
  simp only [exec, Machine.run, Machine.link, init_execMachine_fcom,
    Machine.closeProgram_bind, Machine.closeProgram_sample, bind_map_left,
    simulatedTranscriptGame, simCommit, simOpen, bind_assoc]
  refine bind_congr fun st₀ => ?_
  simp only [corruptReceiverEnv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, Machine.closeProgram_map, map_bind]
  rw [handle_execMachine_fcom_commit, Machine.closeProgram_pure, pure_bind,
    handle_execMachine_fcom_committed_inr]
  simp only [Machine.closeProgram_map, bind_map_left]
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨r₁, st₁⟩, recDel₁⟩
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try rfl
  simp only [execReplyInr, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, map_bind]
  rw [handle_execMachine_fcom_openCom, Machine.closeProgram_pure, pure_bind,
    execMachine_handle_inr]
  simp only [Machine.closeProgram_map, bind_map_left]
  refine bind_congr fun y => ?_
  rcases y with ⟨⟨r₂, st₂⟩, sP⟩
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try rfl
  let s' : (execMachine fcom.toProtocol S₁ κ {1}).State := (st₂, sP)
  change Prod.fst <$> Machine.closeProgram
    ((execMachine fcom.toProtocol S₁ κ {1}).runFrom _ s') = _
  simp only [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_sample,
    Machine.closeProgram_map, Machine.closeProgram_sample, Functor.map_map]
  rfl

/-- In the real world with `C = {0}` and `dummyAdversary`, running `corruptCommitterEnv S₁ b`
against `scheme.toProtocol` also produces `simulatedTranscriptGame scheme S₁ b κ`. -/
theorem exec_real_corruptCommitterEnv_eq [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    exec scheme.toProtocol (dummyAdversary 2 _ _) {0} (corruptCommitterEnv S₁ b) κ z =
      simulatedTranscriptGame scheme S₁ b κ := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptCommitterEnv, corruptCommitterPrefix,
    simulatedTranscriptGame, init_corruptRouter_toProtocol, bind_assoc,
    Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    pure_bind, bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨r₁, st₁⟩, recDel₁⟩
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try rfl
  simp only [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
    Machine.closeProgram_map]
  rw [handle_plainRouter_deliverCommit_zero]
  simp only [corruptCommitterSuffix, map_pure, Prod.map_apply, _root_.id_eq,
    Machine.closeProgram_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, map_bind]
  rw [handle_plainRouter_query_committed_zero]
  simp only [Machine.closeProgram_pure, pure_bind, ↓reduceIte,
    Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.closeProgram_bind, Machine.closeProgram_sample,
    bind_map_left, map_bind]
  refine bind_congr fun r₂ => ?_
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try rfl
  simp only [Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, map_bind]
  rw [handle_plainRouter_deliverOpen_zero]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  rw [← bind_pure_comp]
  refine bind_congr fun res => ?_
  rw [handle_plainRouter_query_finished _ κ {0} (by decide)]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_pure, map_pure]
  rcases res with _ | (_ | _) <;> cases b <;> rfl

/-- **Plain-Model Man-in-the-Middle Equivocation Identity:** the real execution of
`corruptCommitterEnv S₁ b` (`C = {0}`) with `dummyAdversary` equals the ideal execution of
`corruptReceiverEnv scheme b` (`C = {1}`) with simulator `S₁`. -/
theorem exec_real_corruptCommitterEnv_eq_exec_fcom_corruptReceiverEnv
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) (z₁ z₂ : List Bool) :
    exec scheme.toProtocol (dummyAdversary 2 _ _) {0} (corruptCommitterEnv S₁ b) κ z₁ =
      exec fcom.toProtocol S₁ {1} (corruptReceiverEnv scheme b) κ z₂ := by
  rw [exec_real_corruptCommitterEnv_eq, exec_fcom_corruptReceiverEnv_eq]

/-! ### Ideal-world binding bound for `corruptCommitterEnv` -/

/-- Output of `fcomLocked bStar` on a receiver query `.query` in state `phase`. -/
@[expose] def fcomLockedReply (bStar : Bool) (phase : CommitmentPhase) :
    Option CommitmentOutput :=
  if phase.openDelivered then
    some (.opened bStar)
  else if phase.recDelivered then
    some .receipt
  else
    none

private def fcomLockedState {AdvQ AdvR : Type}
    (S₀ : FcomAdversary AdvQ AdvR)
    (bStar : Bool) (κ : ℕ) (st : (S₀ κ {0}).State) (phase : CommitmentPhase) :
    ((liftAdversary (S₀ κ {0})).comp (corruptRouter {0} (fcomLocked bStar))).State :=
  (st, phase)

private def fcomLockedRouterState (bStar : Bool) (phase : CommitmentPhase) :
    (corruptRouter ({0} : Finset (Fin 2)) (fcomLocked bStar)).State := phase

private def fcomLockedRouterPhase (bStar : Bool)
    (s : (corruptRouter ({0} : Finset (Fin 2)) (fcomLocked bStar)).State) :
    CommitmentPhase := s

private theorem closeProgram_fst_runFrom_execMachine_fcom_locked {AdvQ AdvR α : Type}
    (S₀ : FcomAdversary AdvQ AdvR)
    (bStar : Bool) (κ : ℕ)
    (program : ProbOracleComp (execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR) α)
    (stS₀ : (S₀ κ {0}).State) (phase : CommitmentPhase) :
    Prod.fst <$> Machine.closeProgram
      ((execMachine fcom.toProtocol S₀ κ {0}).runFrom
        program (fcomExecState S₀ κ {0} stS₀ (.active bStar phase))) =
      Prod.fst <$> Machine.closeProgram
        (((liftAdversary (S₀ κ {0})).comp (corruptRouter {0} (fcomLocked bStar))).runFrom
          program (fcomLockedState S₀ bStar κ stS₀ phase)) := by
  rw [fcomExecState, runFrom_execMachine_fcom_locked S₀ κ {0} bStar program stS₀ phase]
  erw [Machine.closeProgram_map, Functor.map_map]
  rfl

private theorem handle_fcomLocked_query_one {AdvQ AdvR : Type}
    (S₀ : FcomAdversary AdvQ AdvR)
    (bStar : Bool) (κ : ℕ) (st : (S₀ κ {0}).State) (phase : CommitmentPhase) :
    (((liftAdversary (S₀ κ {0})).comp (corruptRouter {0} (fcomLocked bStar))).handle
      (Sum.inl (1, .query))).run (fcomLockedState S₀ bStar κ st phase) =
      pure (fcomLockedReply bStar phase, fcomLockedState S₀ bStar κ st phase) := by
  rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

private theorem handle_fcomLocked_inr {AdvQ AdvR : Type}
    (S₀ : FcomAdversary AdvQ AdvR)
    (bStar : Bool) (κ : ℕ) (q : AdvQ) (st : (S₀ κ {0}).State) (phase : CommitmentPhase) :
    (((liftAdversary (S₀ κ {0})).comp (corruptRouter {0} (fcomLocked bStar))).handle
      (Sum.inr q)).run (fcomLockedState S₀ bStar κ st phase) =
      (fun x : (AdvR × (S₀ κ {0}).State) ×
          (corruptRouter ({0} : Finset (Fin 2)) (fcomLocked bStar)).State =>
        let ((r, st'), s') := x
        (execReplyInr q r,
          fcomLockedState S₀ bStar κ st' (fcomLockedRouterPhase bStar s'))) <$>
        (corruptRouter ({0} : Finset (Fin 2)) (fcomLocked bStar)).runFrom
          (liftNet (((S₀ κ {0}).handle q).run st)) (fcomLockedRouterState bStar phase) := rfl

private theorem handle_execMachine_fcom_query_one_idle {AdvQ AdvR : Type}
    (S₀ : FcomAdversary AdvQ AdvR)
    (κ : ℕ) (st : (S₀ κ {0}).State) :
    ((execMachine fcom.toProtocol S₀ κ {0}).handle (Sum.inl (1, .query))).run
      (fcomExecState S₀ κ {0} st .idle) =
      pure ((none : execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR (Sum.inl (1, .query))),
        fcomExecState S₀ κ {0} st .idle) := rfl

/-- When `fcom` is locked to `bStar` (state `CommitmentState.active bStar phase`), running
`corruptCommitterSuffix S₁ (!bStar) κ (some (st₁, recDel₁))` against
`execMachine fcom.toProtocol S₀ κ {0}` always outputs `false`. -/
private theorem eval_corruptCommitterSuffix_locked_not
    (S₁ S₀ : PlainCommitmentSim CommitMsg OpenMsg)
    (bStar : Bool) (κ : ℕ) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool)
    (stS₀ : (S₀ κ {0}).State) (phase : CommitmentPhase) :
    (Prod.fst <$> Machine.closeProgram
      ((execMachine fcom.toProtocol S₀ κ {0}).runFrom
        (corruptCommitterSuffix S₁ (!bStar) κ (some (st₁, recDel₁)))
        (fcomExecState S₀ κ {0} stS₀ (.active bStar phase)))).eval = PMF.pure false := by
  rw [closeProgram_fst_runFrom_execMachine_fcom_locked]
  simp only [corruptCommitterSuffix, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, map_bind]
  rw [handle_fcomLocked_query_one]
  simp only [Machine.closeProgram_pure, pure_bind]
  split_ifs with hrec <;> try rfl
  simp only [Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.closeProgram_bind, Machine.closeProgram_sample,
    bind_map_left, map_bind, ProbComp.eval_bind]
  refine (bind_congr (g := fun _ => PMF.pure false) fun r₂ => ?_).trans (PMF.bind_const _ _)
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try rfl
  simp only [bind_pure_comp, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_map, Machine.closeProgram_bind, Machine.closeProgram_map,
    map_bind, Functor.map_map]
  rw [handle_fcomLocked_inr]
  simp only [Machine.closeProgram_map, bind_map_left, ProbComp.eval_bind]
  refine (bind_congr (g := fun _ => PMF.pure false) fun x => ?_).trans (PMF.bind_const _ _)
  rw [handle_fcomLocked_query_one]
  rcases fcomLockedRouterPhase bStar x.2 with ⟨_ | _, _ | _, _ | _⟩ <;> cases bStar <;> rfl

private theorem succProbability_pure_false : Game.succProbability (PMF.pure false) = 0 := by
  simp [Game.succProbability, PMF.pure_apply]

/-- Pointwise bound after `corruptCommitterPrefix`: for every intermediate state `x` reached after
`corruptCommitterPrefix S₁ κ`, the sum of the success probabilities of
`corruptCommitterSuffix S₁ false κ x.1` and `corruptCommitterSuffix S₁ true κ x.1` from state `x.2`
is at most `1`. -/
theorem succProbability_corruptCommitterSuffix_add_le_one
    (S₁ S₀ : PlainCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ)
    (x : Option ((S₁ κ {1}).State × Bool) × (execMachine fcom.toProtocol S₀ κ {0}).State) :
    Game.succProbability (Prod.fst <$> Machine.closeProgram
      ((execMachine fcom.toProtocol S₀ κ {0}).runFrom
        (corruptCommitterSuffix S₁ false κ x.1) x.2)).eval +
    Game.succProbability (Prod.fst <$> Machine.closeProgram
      ((execMachine fcom.toProtocol S₀ κ {0}).runFrom
        (corruptCommitterSuffix S₁ true κ x.1) x.2)).eval ≤ 1 := by
  rcases x with ⟨_ | ⟨st₁, recDel₁⟩, st⟩
  · simp [corruptCommitterSuffix, Game.succProbability]
  · obtain ⟨stS₀, sP, rfl⟩ : ∃ stS₀ sP, st = fcomExecState S₀ κ {0} stS₀ sP := ⟨st.1, st.2, rfl⟩
    rcases sP with _ | ⟨bStar, phase⟩
    · simp only [corruptCommitterSuffix, Machine.runFrom_bind, Machine.runFrom_query]
      rw [handle_execMachine_fcom_query_one_idle]
      simp [Game.succProbability]
    · have h := eval_corruptCommitterSuffix_locked_not S₁ S₀ bStar κ st₁ recDel₁ stS₀ phase
      cases bStar <;> simp only [Bool.not_false, Bool.not_true] at h <;>
        simpa only [h, succProbability_pure_false, add_zero, zero_add] using
          Game.succProbability_le_one _

/-- **Ideal-World Binding Inequality for `corruptCommitterEnv`:** for every simulator `S₀`
(`C = {0}`) and every simulator `S₁` (`C = {1}`), the ideal success probabilities of
`corruptCommitterEnv S₁ false` and `corruptCommitterEnv S₁ true` against `fcom` sum to at most
`1`. -/
theorem succProbability_exec_fcom_corruptCommitterEnv_add_le_one
    (S₁ S₀ : PlainCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) (z₁ z₂ : List Bool) :
    Game.succProbability (exec fcom.toProtocol S₀ {0} (corruptCommitterEnv S₁ false) κ z₁).eval +
      Game.succProbability (exec fcom.toProtocol S₀ {0} (corruptCommitterEnv S₁ true) κ z₂).eval ≤
      1 := by
  let M₀ := execMachine fcom.toProtocol S₀ κ {0}
  let preDist : PMF (Option ((S₁ κ {1}).State × Bool) × M₀.State) :=
    (M₀.init >>= fun s₀ => Machine.closeProgram (M₀.runFrom (corruptCommitterPrefix S₁ κ) s₀)).eval
  let sufDist (b : Bool) (x : Option ((S₁ κ {1}).State × Bool) × M₀.State) : PMF Bool :=
    (Prod.fst <$> Machine.closeProgram (M₀.runFrom (corruptCommitterSuffix S₁ b κ x.1) x.2)).eval
  have hexec (b : Bool) (z : List Bool) :
      (exec fcom.toProtocol S₀ {0} (corruptCommitterEnv S₁ b) κ z).eval =
        preDist.bind (sufDist b) := by
    simp only [exec, Machine.run, Machine.link, corruptCommitterEnv, preDist, sufDist, M₀,
      Machine.runFrom_bind, Machine.closeProgram_bind, Machine.closeProgram_map,
      Machine.closeProgram_sample, map_bind, ProbComp.eval_bind, PMF.bind_bind]
  have hsum (b : Bool) : Summable (fun x => (preDist x).toReal * (sufDist b x true).toReal) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by simpa [Game.coe_succProbability] using
          NNReal.coe_le_coe.mpr (Game.succProbability_le_one (sufDist b x))))
      (Probability.PMF.summable_toReal preDist)
  have hle (x) : (sufDist false x true).toReal + (sufDist true x true).toReal ≤ 1 := by
    simpa only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability, sufDist, M₀] using
      NNReal.coe_le_coe.mpr (succProbability_corruptCommitterSuffix_add_le_one S₁ S₀ κ x)
  rw [hexec false z₁, hexec true z₂, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability,
    Probability.PMF.bind_apply_toReal_tsum, ← (hsum false).tsum_add (hsum true)]
  calc
    ∑' x, ((preDist x).toReal * (sufDist false x true).toReal +
        (preDist x).toReal * (sufDist true x true).toReal) =
      ∑' x, (preDist x).toReal *
        ((sufDist false x true).toReal + (sufDist true x true).toReal) :=
      tsum_congr fun x => by ring
    _ ≤ ∑' x, (preDist x).toReal * 1 :=
      Summable.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hle x) ENNReal.toReal_nonneg)
        (Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hle x))
          (Probability.PMF.summable_toReal preDist))
        (by simpa only [mul_one] using Probability.PMF.summable_toReal preDist)
    _ = 1 := by simp [Probability.PMF.tsum_toReal]

/-! ### Canetti–Fischlin quantitative trade-off and impossibility theorems -/

/-- For each bit `b`, the honest acceptance probability `scheme.acceptProb κ b` is bounded by the
ideal equivocation success probability plus the $C = \{1\}$ and $C = \{0\}$ distinguishing
advantages. -/
theorem acceptProb_le_ideal_add_advantage [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ S₀ : PlainCommitmentSim CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) (z₁ z₀ : List Bool) :
    scheme.acceptProb κ b ≤
      Game.succProbability (exec fcom.toProtocol S₀ {0} (corruptCommitterEnv S₁ b) κ z₀).eval +
      advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv scheme b) κ z₁ +
      advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ b) κ z₀ := by
  rw [← NNReal.coe_le_coe]
  simp only [PlainCommitmentScheme.acceptProb, ← eval_exec_real_corruptReceiverEnv scheme b κ z₁,
    advantage, NNReal.coe_add, Game.coe_advantage]
  rw [exec_real_corruptCommitterEnv_eq_exec_fcom_corruptReceiverEnv scheme S₁ b κ z₀ z₁]
  linarith [le_abs_self ((Game.succProbability (exec scheme.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptReceiverEnv scheme b) κ z₁).eval : ℝ) -
    Game.succProbability (exec fcom.toProtocol S₁ {1} (corruptReceiverEnv scheme b) κ z₁).eval),
    le_abs_self ((Game.succProbability (exec fcom.toProtocol S₁ {1}
      (corruptReceiverEnv scheme b) κ z₁).eval : ℝ) -
    Game.succProbability (exec fcom.toProtocol S₀ {0} (corruptCommitterEnv S₁ b) κ z₀).eval)]

/-- **Canetti–Fischlin Quantitative Trade-Off (adapted from [CanettiFischlin2001], Theorem 6):**
for every plain-model commitment scheme `scheme`, every corrupted-receiver simulator `S₁`
(`C = {1}`), and every corrupted-committer simulator `S₀` (`C = {0}`), the sum of the honest
acceptance probabilities on `false` and `true` is bounded by `1` plus the four dummy-adversary
distinguishing advantages on `corruptReceiverEnv` and `corruptCommitterEnv`. `S₁` and `S₀` are
arbitrary; since every simulator receives the static corruption set, they are the `C = {1}` and
`C = {0}` components of one simulator family (`not_emulatesDummyWithin_fcom`, and hence
`not_realizesWithin_fcom`, as well as `not_realizes_fcom`, instantiate `S₁ = S₀ = S`). -/
theorem acceptProb_add_le_one_add_advantage [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ S₀ : PlainCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) (z : List Bool) :
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
      1 +
      advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv scheme false) κ z +
      advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv scheme true) κ z +
      advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ false) κ z +
      advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ true) κ z := by
  have hfalse := acceptProb_le_ideal_add_advantage scheme S₁ S₀ false κ z z
  have htrue := acceptProb_le_ideal_add_advantage scheme S₁ S₀ true κ z z
  have hideal := succProbability_exec_fcom_corruptCommitterEnv_add_le_one S₁ S₀ κ z z
  rw [← NNReal.coe_le_coe] at hfalse htrue hideal ⊢
  push_cast at hfalse htrue hideal ⊢; linarith

/-- **Concrete Impossibility against the Dummy Adversary:** if `scheme.verify` has polynomial call
budget `pV` and at security parameter `κ` the error bound `ε` satisfies
`1 + 2 * ε (pV + 4) κ + 2 * ε (3 * pD + 4) κ <
  scheme.acceptProb κ false + scheme.acceptProb κ true`,
then `scheme.toProtocol` does not emulate `fcom.toProtocol` against the dummy adversary within
`(pD, ε)`. -/
theorem not_emulatesDummyWithin_fcom [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 2 * ε (pV + 4) κ + 2 * ε (3 * pD + 4) κ <
      scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ EmulatesDummyWithin scheme.toProtocol fcom.toProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  grw [acceptProb_add_le_one_add_advantage scheme S S κ [],
    hadv {1} _ _ (corruptReceiverEnv_polyBounded hV false) κ [],
    hadv {1} _ _ (corruptReceiverEnv_polyBounded hV true) κ [],
    hadv {0} _ _ (corruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) false) κ [],
    hadv {0} _ _ (corruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) true) κ []]
  exact le_of_eq (by ring)

/-- **Concrete Impossibility of UC Bit Commitment (`RealizesWithin`):** if `scheme.verify` has
polynomial call budget `pV` and at security parameter `κ`, for every dummy-adversary simulator
budget `pD` with `SimPolyBound g 1 pD`, the error bound `ε` satisfies
`1 + 2 * ε 1 (pV + 4) κ + 2 * ε 1 (3 * pD + 4) κ <
  scheme.acceptProb κ false + scheme.acceptProb κ true`,
then `scheme.toProtocol` does not UC-realize `fcom` within `(g, ε)`. -/
theorem not_realizesWithin_fcom [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      1 + 2 * ε 1 (pV + 4) κ + 2 * ε 1 (3 * pD + 4) κ <
        scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ RealizesWithin scheme.toProtocol fcom g ε := by
  exact fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fcom hV pD (ε 1) κ (hgap pD hg) hd

/-- **Canetti–Fischlin Impossibility, Special Case** (adapted from [CanettiFischlin2001],
Theorem 6): no plain-model two-party commitment scheme with one commitment message and one
opening message, whose verification is polynomial-call bounded and whose honest acceptance
probabilities on
`false` and `true` eventually sum to at least `1 + c` (for some constant `c > 0`), UC-realizes
`fcom` in the statistical, call-bounded sense of `Realizes`. See the module docstring for the
scope relative to the source theorem. -/
theorem not_realizes_fcom [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ Realizes scheme.toProtocol fcom := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pV + 4)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (3 * pD + 4)
  have ht : Filter.Tendsto (fun κ => 2 * ε₁ κ + 2 * ε₀ κ) Filter.atTop (nhds 0) := by
    simpa using ((hε₁_neg.const_mul 2).add (hε₀_neg.const_mul 2)) 0
  obtain ⟨κ, hκ_complete, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt 1)
  grw [hκ_complete, acceptProb_add_le_one_add_advantage scheme S S κ [],
    hε₁ {1} _ (corruptReceiverEnv_polyBounded hV false) κ [],
    hε₁ {1} _ (corruptReceiverEnv_polyBounded hV true) κ [],
    hε₀ {0} _ (corruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) false) κ [],
    hε₀ {0} _ (corruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) true) κ []]
  exact le_of_eq (by ring)

/-- **Canetti–Fischlin Impossibility for Perfectly Complete Schemes:** no perfectly complete
plain-model commitment scheme with polynomial-call bounded verification can UC-realize `fcom`. -/
theorem not_realizes_fcom_of_perfectlyComplete [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (hcomplete : scheme.PerfectlyComplete) :
    ¬ Realizes scheme.toProtocol fcom := by
  refine not_realizes_fcom hV (c := 1) zero_lt_one (Filter.Eventually.of_forall fun κ => ?_)
  rw [hcomplete κ false, hcomplete κ true]

end Environments

end Cslib.Crypto.Protocols.UC

end
