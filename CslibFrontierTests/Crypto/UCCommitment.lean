/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComChallengeSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComDeliverySteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComNetSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSecurity
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.HonestIdealGame
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.Functionality.CommitmentConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.AndWordState
import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState2
import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitmentConcrete
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# UC commitment and RO commitment PPT tests
-/

set_option linter.privateModule false

/-!
## Tests for ideal UC bit commitment and the Canetti–Fischlin impossibility theorem

We verify non-vacuity and concrete behavior of `fcom` and `PlainCommitmentScheme`:
1. `trivialScheme` commits by sending the bit `b` in the clear (`commit _ b := pure (b, ())`,
   `verify _ c _ := pure (some c)`): it is deterministic (`IsPolyBounded 0 0`) and perfectly
   complete (`trivialScheme_perfectlyComplete`), so its honest UC execution (`C = ∅`) succeeds with
   probability `1`, yet by Canetti–Fischlin it cannot UC-realize `fcom`
   (`not_realizes_trivialScheme`) or emulate `fcom` within error `1 / 5`
   (`not_realizesWithin_trivialScheme`).
2. `oneTimePadScheme` masks the committed bit with a uniform Boolean pad `r` in the commit phase
   (`c = b ^^ r`, `o = r`) and unmasks `c ^^ o` on opening: its commit message alone is
   information-theoretically hiding, it is polynomial-call bounded (`IsPolyBounded 1 0`) and
   perfectly complete (`oneTimePadScheme_perfectlyComplete`). In the uncorrupted case (`C = ∅`)
   the explicit simulator `oneTimePadEmptySim` perfectly simulates two fixed honest schedules:
   `honestCommitEnv` (`advantage_oneTimePadEmptySim_honestCommitEnv`) and every predicate of the
   eight fields of `HonestView` recorded by the ten-query schedule `honestViewEnv` (committer
   replies, receiver replies before and after each delivery, and the `(c, o)` transcript;
   `advantage_oneTimePadEmptySim_honestViewEnv`). This is not a simulation of every `C = ∅`
   environment. Nevertheless, by the Canetti–Fischlin argument it cannot UC-realize `fcom` against
   static corruptions (`not_realizes_oneTimePadScheme`).
-/

namespace CslibFrontierTests.Crypto.UCCommitment

open Polynomial
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Deterministic plain-model commitment scheme that sends `b` as the commit message and `()` as the
opening message. -/
def trivialScheme : PlainCommitmentScheme Bool Unit where
  commit _ b := pure (b, ())
  verify _ c _ := pure (some c)

theorem trivialScheme_isPolyBounded : trivialScheme.IsPolyBounded 0 0 where
  commit κ b := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  verify κ c o := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0

theorem trivialScheme_toProtocol_polyBounded : trivialScheme.toProtocol.PolyBounded (0 + 0) :=
  trivialScheme.toProtocol_polyBounded trivialScheme_isPolyBounded

@[simp] theorem acceptGame_trivialScheme (κ : ℕ) (b : Bool) :
    trivialScheme.acceptGame κ b = PMF.pure true := by
  simp [PlainCommitmentScheme.acceptGame, trivialScheme]

@[simp] theorem acceptProb_trivialScheme (κ : ℕ) (b : Bool) :
    trivialScheme.acceptProb κ b = 1 := by
  simp [PlainCommitmentScheme.acceptProb, Game.succProbability]

theorem trivialScheme_perfectlyComplete : trivialScheme.PerfectlyComplete :=
  acceptProb_trivialScheme

/-- Honest UC execution (`C = ∅`) of `trivialScheme` with `honestCommitEnv b` outputs `true` with
certainty. -/
example (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec trivialScheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestCommitEnv b) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_honestCommitEnv, acceptGame_trivialScheme]

-- Cross-module definitional unfolding check for `simCommit` and `simOpen` without `import all`.
example :
    let S : PlainCommitmentSim Bool Unit := fun _ _ =>
      { State := Unit, init := pure (), handle := fun q _ => match q with
          | .inr .readCommit => pure (.inr (.commitMsg (some true)), ())
          | .inr .readOpen => pure (.inr (.openMsg (some ())), ())
          | _ => pure (.inl none, ()) }
    (simCommit S 0).eval = PMF.pure ((.inr (.commitMsg (some true)), ()), false) ∧
    (simOpen S true 0 () false).eval = PMF.pure (.inr (.openMsg (some ()))) := by
  dsimp only [simCommit, simOpen]
  refine ⟨?_, ?_⟩
  · uc_norm [fcomCommittedView, Machine.runFrom, Machine.closeProgram]
  · simp only [StateT.run, liftNet]
    uc_norm

/-- Concrete Canetti–Fischlin bound for `trivialScheme`: for every pair of simulators `S₁, S₀`, the
four distinguishing advantages of `corruptReceiverEnv` and `corruptCommitterEnv` sum to at least
`1`. -/
theorem one_le_sum_advantage_trivialScheme
    (S₁ S₀ : PlainCommitmentSim Bool Unit)
    (κ : ℕ) (z : List Bool) :
    1 ≤
      advantage trivialScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv trivialScheme false) κ z +
      advantage trivialScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv trivialScheme true) κ z +
      advantage trivialScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ false) κ z +
      advantage trivialScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ true) κ z := by
  have h := acceptProb_add_le_one_add_advantage trivialScheme S₁ S₀ κ z
  rw [acceptProb_trivialScheme, acceptProb_trivialScheme] at h
  rw [← NNReal.coe_le_coe] at h ⊢
  push_cast at h ⊢
  linarith

/-- Concrete impossibility: `trivialScheme` cannot UC-realize `fcom` within constant error `1 / 5`
for any simulator budget polynomial `g`. -/
theorem not_realizesWithin_trivialScheme (g : Polynomial ℕ) :
    ¬ RealizesWithin trivialScheme.toProtocol fcom g (fun _ _ _ => (1 / 5 : ℝ≥0)) := by
  refine not_realizesWithin_fcom (pV := 0) trivialScheme_isPolyBounded.verify g
    (fun _ _ _ => (1 / 5 : ℝ≥0)) 0 ?_
  rw [acceptProb_trivialScheme, acceptProb_trivialScheme]
  norm_num

/-- Asymptotic impossibility: `trivialScheme` does not UC-realize `fcom`. -/
theorem not_realizes_trivialScheme : ¬ Realizes trivialScheme.toProtocol fcom :=
  not_realizes_fcom_of_perfectlyComplete trivialScheme_isPolyBounded.verify
    trivialScheme_perfectlyComplete

/-- Randomized one-time-pad commitment scheme: commits to `b` by sampling a uniform Boolean mask
`r ← unifFin 1` (`decide (r = 1)`) and sending `c = b ^^ mask` with opening `o = mask`. -/
def oneTimePadScheme : PlainCommitmentScheme Bool Bool where
  commit _ b := do
    let r ← ProbComp.unifFin 1
    let mask := decide (r.val = 1)
    return (b ^^ mask, mask)
  verify _ c o := pure (some (c ^^ o))

theorem oneTimePadScheme_isPolyBounded : oneTimePadScheme.IsPolyBounded 1 0 where
  commit κ b := by
    rw [Polynomial.eval_one]
    simp only [oneTimePadScheme, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query 1)
  verify κ c o := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0

theorem oneTimePadScheme_perfectlyComplete : oneTimePadScheme.PerfectlyComplete := fun κ b => by
  have hxor (r : Fin 2) :
      decide (some ((b ^^ decide (r.val = 1)) ^^ decide (r.val = 1)) = some b) = true := by
    cases b <;> fin_cases r <;> rfl
  simp only [PlainCommitmentScheme.acceptProb, PlainCommitmentScheme.acceptGame, oneTimePadScheme,
    bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, hxor, PMF.bind_const,
    Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- The ideal network port specification of `fcom`. -/
abbrev fcomIdealNet :=
  netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput))

/-- Explicit simulator for `oneTimePadScheme` in the uncorrupted case (`C = ∅`): when a commitment
is recorded in `fcom`, `.readCommit` samples and caches a uniform commit bit `c`; `.deliverCommit`
gates receipt delivery in `fcom` via `.deliverCommit`; once `fcom` reveals `some (.opened b)` on
`.query`, `.readOpen` computes `o := c ^^ b`; and `.deliverOpen` gates opening delivery in
`fcom` via `.deliverOpen`.

It forwards `.deliverCommit _` and `.deliverOpen _` without checking the delivered message, so it is
not a general `C = ∅` simulator: an environment that delivers `!c` instead of `c` and then polls the
receiver sees `none` in the real world but the receipt here. It is only used for the honest
schedules `honestCommitEnv` and `honestViewEnv`. -/
def oneTimePadEmptySim : PlainCommitmentSim Bool Bool := fun _ _ =>
  { State := Option Bool
    init := pure none
    handle := fun q st =>
      match q with
      | .inl _ => pure (.inl none, st)
      | .inr .readCommit => do
        let fcomSt ← ProbOracleComp.query (spec := fcomIdealNet) (Sum.inr .query)
        match fcomSt with
        | Sum.inr (some _) =>
          match st with
          | some c => return (.inr (.commitMsg (some c)), some c)
          | none =>
            let r ← ProbOracleComp.sample (ProbComp.unifFin 1)
            let c := decide (r.val = 1)
            return (.inr (.commitMsg (some c)), some c)
        | _ => return (.inr (.commitMsg none), st)
      | .inr (.deliverCommit _) => do
        let _ ← ProbOracleComp.query (spec := fcomIdealNet) (Sum.inr .deliverCommit)
        return (.inr .ack, st)
      | .inr .readOpen => do
        let fcomSt ← ProbOracleComp.query (spec := fcomIdealNet) (Sum.inr .query)
        match fcomSt, st with
        | Sum.inr (some (.opened b)), some c =>
          return (.inr (.openMsg (some (c ^^ b))), st)
        | _, _ => return (.inr (.openMsg none), st)
      | .inr (.deliverOpen _) => do
        let _ ← ProbOracleComp.query (spec := fcomIdealNet) (Sum.inr .deliverOpen)
        return (.inr .ack, st) }

private def otpIdealState (κ : ℕ) (st : Option Bool) (s : CommitmentState) :
    (execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).State := (st, s)

private def otpIdealReply (q : RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
    (r : RoutedNetR CommitmentOutput (PlainNetR Bool Bool)) :
    execSpec 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
      (RoutedNetR CommitmentOutput (PlainNetR Bool Bool)) (.inr q) := r

private theorem init_otpIdeal (κ : ℕ) :
    (execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).init =
      pure (otpIdealState κ none .idle) := rfl

private theorem handle_otpIdeal_commit (κ : ℕ) (b : Bool) (st : Option Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (0, .commit b))).run
      (otpIdealState κ st .idle) =
      pure (none, otpIdealState κ st (.committed b false)) := rfl

private theorem handle_otpIdeal_query_idle (κ : ℕ) (st : Option Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st .idle) =
      pure (none, otpIdealState κ st .idle) := rfl

private theorem handle_otpIdeal_query_active (κ : ℕ) (st : Option Bool) (b : Bool)
    (phase : CommitmentPhase) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st (.active b phase)) =
      pure (fcomLockedReply b phase, otpIdealState κ st (.active b phase)) := by
  rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

private theorem handle_otpIdeal_query_committed_false (κ : ℕ) (st : Option Bool) (b : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st (.committed b false)) =
      pure (none, otpIdealState κ st (.committed b false)) := rfl

private theorem handle_otpIdeal_query_committed_true (κ : ℕ) (st : Option Bool) (b : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st (.committed b true)) =
      pure (some .receipt, otpIdealState κ st (.committed b true)) := rfl

private theorem handle_otpIdeal_query_opened_true (κ : ℕ) (st : Option Bool) (b : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st (.opened b true)) =
      pure (some .receipt, otpIdealState κ st (.opened b true)) := rfl

private theorem handle_otpIdeal_readCommit (κ : ℕ) (b : Bool) (recDel : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inr (.inr .readCommit))).run
      (otpIdealState κ none (.committed b recDel)) =
      (fun r : Fin 2 =>
        (otpIdealReply (.inr .readCommit) (.inr (.commitMsg (some (decide (r.val = 1))))),
          otpIdealState κ (some (decide (r.val = 1))) (.committed b recDel))) <$>
        ProbOracleComp.sample (ProbComp.unifFin 1) := by
  change Equiv.prodAssoc _ _ _ <$>
    (corruptRouter (∅ : Finset (Fin 2)) (fcom.toProtocol κ ∅)).runFrom
      (liftNet (((oneTimePadEmptySim κ ∅).handle (.inr .readCommit)).run none))
      (.committed b recDel) = _
  dsimp only [oneTimePadEmptySim, StateT.run, liftNet]
  erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
    Machine.runFrom_query]
  change Equiv.prodAssoc _ _ _ <$>
    (pure (Sum.inr (some ValComOutput.receipt), ValComState.committed b recDel) >>= _) = _
  erw [pure_bind, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
    Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
  rfl

private theorem handle_otpIdeal_deliverCommit (κ : ℕ) (st : Option Bool) (b : Bool)
    (c : Bool) (recDel : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle
      (.inr (.inr (.deliverCommit c)))).run (otpIdealState κ st (.committed b recDel)) =
      pure (otpIdealReply (.inr (.deliverCommit c)) (.inr .ack),
        otpIdealState κ st (.committed b true)) := rfl

private theorem handle_otpIdeal_openCom (κ : ℕ) (st : Option Bool) (b : Bool) (recDel : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (0, .openCom))).run
      (otpIdealState κ st (.committed b recDel)) =
      pure (none, otpIdealState κ st (.opened b recDel)) := rfl

private theorem handle_otpIdeal_readOpen (κ : ℕ) (c b : Bool) (recDel : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inr (.inr .readOpen))).run
      (otpIdealState κ (some c) (.opened b recDel)) =
      pure (otpIdealReply (.inr .readOpen) (.inr (.openMsg (some (c ^^ b)))),
        otpIdealState κ (some c) (.opened b recDel)) := rfl

private theorem handle_otpIdeal_deliverOpen (κ : ℕ) (st : Option Bool) (b o : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle
      (.inr (.inr (.deliverOpen o)))).run (otpIdealState κ st (.opened b true)) =
      pure (otpIdealReply (.inr (.deliverOpen o)) (.inr .ack),
        otpIdealState κ st
          (.active b { opened := true, recDelivered := true, openDelivered := true })) := rfl

private theorem exec_fcom_oneTimePadEmptySim_honestCommitEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    exec fcom.toProtocol oneTimePadEmptySim ∅ (honestCommitEnv b) κ z =
      (ProbComp.unifFin 1 >>= fun _ => pure true) := by
  simp only [exec, Machine.run, Machine.link, honestCommitEnv, init_otpIdeal,
    Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    pure_bind, map_bind]
  rw [handle_otpIdeal_commit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_readCommit]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  refine bind_congr fun r => ?_
  simp only [otpIdealReply, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, map_bind]
  rw [handle_otpIdeal_deliverCommit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_openCom]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_readOpen]
  simp only [otpIdealReply, Machine.closeProgram_pure, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_otpIdeal_deliverOpen]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_active]
  simp only [fcomLockedReply, Machine.closeProgram_pure, pure_bind, Machine.runFrom_pure, map_pure]
  cases b <;> rfl

/-- In the ideal world (`C = ∅`), running `honestCommitEnv b` with `oneTimePadEmptySim` against
`fcom` outputs `true` with probability `1`. -/
theorem eval_exec_fcom_oneTimePadEmptySim_honestCommitEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol oneTimePadEmptySim ∅ (honestCommitEnv b) κ z).eval = PMF.pure true := by
  rw [exec_fcom_oneTimePadEmptySim_honestCommitEnv]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- `oneTimePadEmptySim` perfectly simulates the honest schedule `honestCommitEnv b` at `C = ∅`:
the distinguishing advantage on this environment is zero. -/
theorem advantage_oneTimePadEmptySim_honestCommitEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    advantage oneTimePadScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _)
      oneTimePadEmptySim ∅ (honestCommitEnv b) κ z = 0 := by
  have hreal : (exec oneTimePadScheme.toProtocol (dummyAdversary 2 _ _) ∅
      (honestCommitEnv b) κ z).eval = PMF.pure true := by
    rw [eval_exec_honestCommitEnv]
    have hxor (r : Fin 2) :
        decide (some ((b ^^ decide (r.val = 1)) ^^ decide (r.val = 1)) = some b) = true := by
      cases b <;> fin_cases r <;> rfl
    simp only [PlainCommitmentScheme.acceptGame, oneTimePadScheme, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, hxor, PMF.bind_const]
  rw [advantage, hreal, eval_exec_fcom_oneTimePadEmptySim_honestCommitEnv]
  simp

/-- The view recorded by `honestViewEnv`: the committer's replies, the receiver's replies before and
after each delivery, and the network transcript `(c, o)`. -/
structure HonestView where
  /-- Committer `0`'s reply to `.commit b`. -/
  commitReply : Option CommitmentOutput
  /-- Receiver `1`'s reply to `.query` before the commit message is delivered. -/
  receiverBeforeDelivery : Option CommitmentOutput
  /-- The commit message `c` read from the network. -/
  commitMessage : Bool
  /-- Receiver `1`'s reply to `.query` after the commit message is delivered. -/
  receiverAfterCommitDelivery : Option CommitmentOutput
  /-- Committer `0`'s reply to `.openCom`. -/
  openReply : Option CommitmentOutput
  /-- Receiver `1`'s reply to `.query` after the opening but before the opening message is
  delivered. -/
  receiverBeforeOpenDelivery : Option CommitmentOutput
  /-- The opening message `o` read from the network. -/
  openMessage : Bool
  /-- Receiver `1`'s reply to `.query` after the opening message is delivered. -/
  receiverFinal : Option CommitmentOutput

/-- Environment that exercises the full honest commit-and-open schedule at `C = ∅` while recording
the committer's outputs on `.commit b` and `.openCom`, the receiver's outputs before and after
`.deliverCommit` and `.deliverOpen`, and the network transcript `(c, o)`, then evaluates an
arbitrary distinguisher predicate `P : HonestView → Bool`. -/
def honestViewEnv (b : Bool) (P : HonestView → Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
      (RoutedNetR CommitmentOutput (PlainNetR Bool Bool)) := fun _ _ => do
  let outCom₀ ← ProbOracleComp.query
    (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (0, .commit b))
  let outRecPre ← ProbOracleComp.query
    (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (1, .query))
  let r₁ ← ProbOracleComp.query
    (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inr (.inr .readCommit))
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inr (.inr (.deliverCommit c)))
    let outRecMid ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (1, .query))
    let outOpen₀ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (0, .openCom))
    let outRecPreOpen ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (1, .query))
    let r₂ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inr (.inr .readOpen))
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inr (.inr (.deliverOpen o)))
      let outRecFinal ← ProbOracleComp.query
        (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (1, .query))
      return P
        { commitReply := outCom₀, receiverBeforeDelivery := outRecPre,
          commitMessage := c, receiverAfterCommitDelivery := outRecMid, openReply := outOpen₀,
          receiverBeforeOpenDelivery := outRecPreOpen, openMessage := o,
          receiverFinal := outRecFinal }
    | _ => return false
  | _ => return false

private def otpRealState (κ : ℕ) (s₁ : CommitterState Bool Bool) (s₂ : ReceiverState Bool) :
    (corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).State := (s₁, s₂)

private theorem init_otpReal (κ : ℕ) :
    (corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).init =
      pure (otpRealState κ .idle .waiting) := rfl

private theorem handle_otpReal_commit (κ : ℕ) (b : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (0, .commit b))).run
      (otpRealState κ .idle .waiting) =
      (fun r : Fin 2 =>
        (none,
          otpRealState κ (.committed (b ^^ decide (r.val = 1)) (decide (r.val = 1))) .waiting)) <$>
        ProbOracleComp.sample (ProbComp.unifFin 1) := by
  simp [corruptRouter, PlainCommitmentScheme.toProtocol, oneTimePadScheme, otpRealState,
    StateT.run, bind_pure_comp, ProbOracleComp.sample_pure, Functor.map_map]

private theorem handle_otpReal_query_waiting (κ : ℕ) (s₁ : CommitterState Bool Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (1, .query))).run
      (otpRealState κ s₁ .waiting) =
      pure (none, otpRealState κ s₁ .waiting) := rfl

private theorem handle_otpReal_readCommit (κ : ℕ) (c o : Bool) (s₂ : ReceiverState Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle
      (Sum.inr (.inr .readCommit))).run (otpRealState κ (.committed c o) s₂) =
      pure (.inr (.commitMsg (some c)), otpRealState κ (.committed c o) s₂) := rfl

private theorem handle_otpReal_deliverCommit (κ : ℕ) (c o : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle
      (Sum.inr (.inr (.deliverCommit c)))).run (otpRealState κ (.committed c o) .waiting) =
      pure (.inr .ack, otpRealState κ (.committed c o) (.committed c)) := by
  simp [corruptRouter, routeNet, PlainCommitmentScheme.toProtocol, otpRealState, StateT.run,
    Functor.map, StateT.map]

private theorem handle_otpReal_query_committed (κ : ℕ) (s₁ : CommitterState Bool Bool) (c : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (1, .query))).run
      (otpRealState κ s₁ (.committed c)) =
      pure (some .receipt, otpRealState κ s₁ (.committed c)) := rfl

private theorem handle_otpReal_openCom (κ : ℕ) (c o : Bool) (s₂ : ReceiverState Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (0, .openCom))).run
      (otpRealState κ (.committed c o) s₂) =
      pure (none, otpRealState κ (.opened c o) s₂) := rfl

private theorem handle_otpReal_readOpen (κ : ℕ) (c o : Bool) (s₂ : ReceiverState Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle
      (Sum.inr (.inr .readOpen))).run (otpRealState κ (.opened c o) s₂) =
      pure (.inr (.openMsg (some o)), otpRealState κ (.opened c o) s₂) := rfl

private theorem handle_otpReal_deliverOpen (κ : ℕ) (c o : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle
      (Sum.inr (.inr (.deliverOpen o)))).run (otpRealState κ (.opened c o) (.committed c)) =
      pure (.inr .ack, otpRealState κ (.opened c o) (.finished (some (c ^^ o)))) := by
  dsimp only [corruptRouter, routeNet, PlainCommitmentScheme.toProtocol, oneTimePadScheme,
    otpRealState, StateT.run, Functor.map, StateT.map]
  simp [ProbOracleComp.sample_pure]

private theorem handle_otpReal_query_finished (κ : ℕ) (s₁ : CommitterState Bool Bool) (b : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (1, .query))).run
      (otpRealState κ s₁ (.finished (some b))) =
      pure (some (.opened b), otpRealState κ s₁ (.finished (some b))) := rfl

private theorem exec_real_honestViewEnv (b : Bool) (P : HonestView → Bool)
    (κ : ℕ) (z : List Bool) :
    exec oneTimePadScheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestViewEnv b P) κ z =
      (fun r : Fin 2 =>
        P
          { commitReply := none, receiverBeforeDelivery := none,
            commitMessage := b ^^ decide (r.val = 1), receiverAfterCommitDelivery := some .receipt,
            openReply := none, receiverBeforeOpenDelivery := some .receipt,
            openMessage := decide (r.val = 1),
            receiverFinal := some (.opened ((b ^^ decide (r.val = 1)) ^^ decide (r.val = 1))) }) <$>
        ProbComp.unifFin 1 := by
  rw [exec_dummyAdversary, map_eq_bind_pure_comp]
  simp only [Machine.run, Machine.link, honestViewEnv, init_otpReal,
    Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    pure_bind, map_bind]
  rw [handle_otpReal_commit]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  refine bind_congr fun r => ?_
  rw [handle_otpReal_query_waiting]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_readCommit]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_otpReal_deliverCommit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_query_committed]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_openCom]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_query_committed]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_readOpen]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_otpReal_deliverOpen]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_query_finished]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_pure, map_pure,
    Function.comp_apply]

private theorem exec_fcom_oneTimePadEmptySim_honestViewEnv (b : Bool) (P : HonestView → Bool)
    (κ : ℕ) (z : List Bool) :
    exec fcom.toProtocol oneTimePadEmptySim ∅ (honestViewEnv b P) κ z =
      (fun r : Fin 2 =>
        P
          { commitReply := none, receiverBeforeDelivery := none,
            commitMessage := decide (r.val = 1), receiverAfterCommitDelivery := some .receipt,
            openReply := none, receiverBeforeOpenDelivery := some .receipt,
            openMessage := decide (r.val = 1) ^^ b, receiverFinal := some (.opened b) }) <$>
        ProbComp.unifFin 1 := by
  rw [map_eq_bind_pure_comp]
  simp only [exec, Machine.run, Machine.link, honestViewEnv, init_otpIdeal,
    Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    pure_bind, map_bind]
  rw [handle_otpIdeal_commit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_committed_false]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_readCommit]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  refine bind_congr fun r => ?_
  simp only [otpIdealReply, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, map_bind]
  rw [handle_otpIdeal_deliverCommit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_committed_true]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_openCom]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_opened_true]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_readOpen]
  simp only [otpIdealReply, Machine.closeProgram_pure, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_otpIdeal_deliverOpen]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_active]
  simp only [fcomLockedReply, Machine.closeProgram_pure, pure_bind, Machine.runFrom_pure,
    map_pure, Function.comp_apply, ite_true]

/-- For every bit `b` and every distinguisher predicate `P : HonestView → Bool`, the real (`C = ∅`,
`dummyAdversary`) and ideal (`C = ∅`, `oneTimePadEmptySim`) executions of `honestViewEnv b P` have
identical output distributions. -/
theorem eval_exec_oneTimePadEmptySim_honestViewEnv (b : Bool) (P : HonestView → Bool)
    (κ : ℕ) (z : List Bool) :
    (exec oneTimePadScheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestViewEnv b P) κ z).eval =
      (exec fcom.toProtocol oneTimePadEmptySim ∅ (honestViewEnv b P) κ z).eval := by
  rw [exec_real_honestViewEnv, exec_fcom_oneTimePadEmptySim_honestViewEnv,
    ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_unifFin]
  cases b
  · congr 1
    ext r
    fin_cases r <;> rfl
  · calc
      PMF.map _ (Probability.PMF.uniformOfFintype (Fin 2))
        = PMF.map _ (PMF.map (Equiv.swap (0 : Fin 2) 1)
            (Probability.PMF.uniformOfFintype (Fin 2))) := by
          rw [Probability.PMF.uniformOfFintype_map_equiv (Equiv.swap (0 : Fin 2) 1)]
      _ = PMF.map _ (Probability.PMF.uniformOfFintype (Fin 2)) := by
          rw [PMF.map_comp]
          congr 1
          ext r
          fin_cases r <;> rfl

/-- `oneTimePadEmptySim` perfectly simulates the honest schedule `honestViewEnv b P`: the
advantage is zero for every committed bit `b` and every predicate `P : HonestView → Bool`. -/
theorem advantage_oneTimePadEmptySim_honestViewEnv (b : Bool) (P : HonestView → Bool)
    (κ : ℕ) (z : List Bool) :
    advantage oneTimePadScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _)
      oneTimePadEmptySim ∅ (honestViewEnv b P) κ z = 0 := by
  rw [advantage, eval_exec_oneTimePadEmptySim_honestViewEnv]
  simp

/-- Even though `oneTimePadScheme`'s commit message `b ^^ mask` hides `b` perfectly and the honest
schedules `honestCommitEnv` and `honestViewEnv` are perfectly simulated when `C = ∅`, it still
cannot UC-realize `fcom` in the plain model against static corruptions. -/
theorem not_realizes_oneTimePadScheme : ¬ Realizes oneTimePadScheme.toProtocol fcom :=
  not_realizes_fcom_of_perfectlyComplete oneTimePadScheme_isPolyBounded.verify
    oneTimePadScheme_perfectlyComplete

/-- Plain-model commitment scheme whose `verify` rejects mismatched openings (`c ≠ o` returns
`none`), witnessing sticky-receipt behavior on `PlainCommitmentScheme.toProtocol`. -/
def rejectingPlainScheme : PlainCommitmentScheme Bool Bool where
  commit _ b := pure (b, b)
  verify _ c o := pure (if c = o then some c else none)

/-- Positive and negative sticky-receipt witness for `rejectingPlainScheme.toProtocol` at `C = {0}`:
a valid opening `(b, b)` yields `some (.opened b)`, while a rejected opening `(false, true)`
transitions to `.finished none` and continues returning `some .receipt` rather than `none`. -/
example (κ : ℕ) (b : Bool) :
    let proto := rejectingPlainScheme.toProtocol κ {0}
    (proto.handle (.inr (.deliverCommit b))).run (.idle, .waiting) =
      pure (.ack, (.idle, .committed b)) ∧
    (proto.handle (.inl (1, .query))).run (.idle, .committed b) =
      pure (some .receipt, (.idle, .committed b)) ∧
    (proto.handle (.inr (.deliverOpen b))).run (.idle, .committed b) =
      pure (.ack, (.idle, .finished (some b))) ∧
    (proto.handle (.inl (1, .query))).run (.idle, .finished (some b)) =
      pure (some (.opened b), (.idle, .finished (some b))) ∧
    (proto.handle (.inr (.deliverOpen true))).run (.idle, .committed false) =
      pure (.ack, (.idle, .finished none)) ∧
    (proto.handle (.inl (1, .query))).run (.idle, .finished none) =
      pure (some .receipt, (.idle, .finished none)) := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, rfl⟩
  · simp [PlainCommitmentScheme.toProtocol, rejectingPlainScheme, StateT.run,
      ProbOracleComp.sample_pure]
  · simp [PlainCommitmentScheme.toProtocol, rejectingPlainScheme, StateT.run,
      ProbOracleComp.sample_pure]

end CslibFrontierTests.Crypto.UCCommitment

/-!
## Module-Mode Tests for Strict-PPT UC Emulation of Random-Oracle Commitment

Ordinary `module` client exercising `ROCommitment.Ports`, `ROCommitment.Certificates`, and
`ROCommitment.Realize` through public exports alone (#8377, #5293):
* concrete wire-layout `decide` checks for every constructor of `fcomIdealNetPort` and
  `roCommitRealNetPort` (encoding, decoding, and off-image normalization);
* `rfl` compatibility with `coinTossRealNetPort`;
* a concrete non-dummy admissible adversary on a `Unit`/`Unit` control port instantiating
  `roCommit_emulatesOn_admissible`;
* boundary witnesses showing a reply-dependent adversary fails `SteadyAdversaryAdmissible` and
  that `roCommitSim` is not universally `Machine.IsReplyBounded`;
* an interactive strict-PPT environment exercising `roCommit_dummy_witness` across all
  `C : Finset (Fin 2)`.
-/

namespace CslibFrontierTests.Crypto.UCROCommitmentPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Concrete wire-layout checks for `fcomIdealNetPort` and `roCommitRealNetPort` -/

example :
    fcomIdealNetPort.query (.inl (0, .commit false)) = [false, false, false, false] ∧
    fcomIdealNetPort.query (.inl (0, .commit true)) = [false, false, false, true] ∧
    fcomIdealNetPort.query (.inl (1, .openCom)) = [false, true, true, false, true, false] ∧
    fcomIdealNetPort.query (.inl (1, .query)) = [false, true, true, false, true, true] ∧
    fcomIdealNetPort.query (.inr .query) = [true] ∧
    fcomIdealNetPort.query (.inr .deliverCommit) = [true, true, false] ∧
    fcomIdealNetPort.query (.inr .deliverOpen) = [true, true, true] := by
  decide

example :
    fcomIdealNetPort.reply (.inl none) = [false] ∧
    fcomIdealNetPort.reply (.inl (some .receipt)) = [false, true] ∧
    fcomIdealNetPort.reply (.inl (some (.opened false))) = [false, true, true, false] ∧
    fcomIdealNetPort.reply (.inl (some (.opened true))) = [false, true, true, true] ∧
    fcomIdealNetPort.reply (.inr none) = [true] ∧
    fcomIdealNetPort.reply (.inr (some .receipt)) = [true, true] ∧
    fcomIdealNetPort.reply (.inr (some (.opened false))) = [true, true, true, false] ∧
    fcomIdealNetPort.reply (.inr (some (.opened true))) = [true, true, true, true] := by
  decide

example :
    roCommitRealNetPort.query (.inl (0, .commit true)) = [false, false, false, true] ∧
    roCommitRealNetPort.query (.inl (0, .openCom)) = [false, false, true, false] ∧
    roCommitRealNetPort.query (.inl (1, .query)) = [false, true, true, false, true, true] ∧
    roCommitRealNetPort.query (.inr (.inl .readCommit)) = [true, false, false, false] ∧
    roCommitRealNetPort.query (.inr (.inl .readOpen)) = [true, false, false, true] ∧
    roCommitRealNetPort.query (.inr (.inl (.deliverCommit 1))) =
      [true, false, true, false, true] ∧
    roCommitRealNetPort.query (.inr (.inl (.deliverOpen (true, 1)))) =
      [true, false, true, true, true, true, false, true] ∧
    roCommitRealNetPort.query (.inr (.inr (.inl (0, (false, 1))))) =
      [true, true, false, false, true, false, false, true] ∧
    roCommitRealNetPort.query (.inr (.inr (.inl (1, (true, 0))))) =
      [true, true, false, true, true, false, true, true, false] ∧
    roCommitRealNetPort.query (.inr (.inr (.inr (true, 1)))) =
      [true, true, true, true, true, false, true] := by
  decide

example :
    roCommitRealNetPort.reply (.inl none) = [false] ∧
    roCommitRealNetPort.reply (.inl (some .receipt)) = [false, true] ∧
    roCommitRealNetPort.reply (.inl (some (.opened true))) = [false, true, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inl .ack)) = [true, false] ∧
    roCommitRealNetPort.reply (.inr (.inl (.commitMsg none))) = [true, false, true, false] ∧
    roCommitRealNetPort.reply (.inr (.inl (.commitMsg (some 1)))) =
      [true, false, true, false, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inl (.openMsg none))) = [true, false, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inl (.openMsg (some (true, 1))))) =
      [true, false, true, true, true, true, true, false, true] ∧
    roCommitRealNetPort.reply (.inr (.inr (.inl none))) = [true, true, false] ∧
    roCommitRealNetPort.reply (.inr (.inr (.inl (some 1)))) = [true, true, false, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inr (.inr 1))) = [true, true, true, true] := by
  decide

example :
    roCommitRealNetPort.queryDecoder.decode [true, false, true, false, true, false, false] =
      .inr (.inl (.deliverCommit 1)) ∧
    roCommitRealNetPort.replyDecoder.decode [true, true, true, true, false, false] =
      .inr (.inr (.inr 1)) ∧
    fcomIdealNetPort.queryDecoder.decode [] = .inl (0, .commit false) := by
  decide

/-! ### `CoinTossing` port compatibility -/

example : ∃ rawPort : WordPort CoinTossNetQ CoinTossNetR,
    coinTossRealNetPort =
      Computational.outerNetPort coinTossPartyPort rawPort fcomPartyPort fcomBackPort :=
  ⟨_, rfl⟩

/-! ### Non-dummy admissible adversary on a `Unit`/`Unit` control port -/

example :
    let unitDec : Decoder encUnit :=
      { decode := fun _ => ()
        decode_enc := fun _ => rfl
        computable :=
          (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnit) ()).exists_degree }
    let unitPort : WordPort Unit Unit := ⟨encUnit, unitDec, encUnit, unitDec⟩
    let pollAdv : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ
        ROCommitFullNetR Unit Unit :=
      fun _ _ =>
        { State := PUnit
          init := pure PUnit.unit
          handle := fun _ s => do
            let _ ← ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
              (.inr (.inl .readCommit))
            return ((), s) }
    (roCommitSource unitPort).Eligible unitPort pollAdv ∧
    ∃ S, Computational.Witness fcomPartyPort unitPort
      (roCommitSource unitPort) (roCommitTarget Unit Unit)
      (roCommitProtocol id id) fcom.toProtocol pollAdv S := by
  intro unitDec unitPort pollAdv
  let netI := WordInterface.net roCommitRealNetPort
  let ctrlI := WordInterface.net unitPort
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hrb : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound) eX encUnary := by
    unfold eX encHandlerCall
    fun_prop
  have hq : IsOraclePPTOn eX encBits (fun x =>
      netI.reply (.inr (.inl .readCommit)) <$>
        ProbOracleComp.lowerWith netI x.1.replyBound
          (ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
            (.inr (.inl .readCommit)))) :=
    netI.isOraclePPTOn_lowerWith_query (.const _) (.const _) hrb
  have hhandle : IsOraclePPTOn eX (encProd encBits encBits) fun x =>
      wordHandle pollAdv netI ctrlI (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2 := by
    refine (hq.map (.const (encIn := encBits) (encOut := encProd encBits encBits) ([], []))).congr
      fun x _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) ?_
    simp only [wordHandle, pollAdv, punitWordCodec, ProbOracleComp.lowerWith,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  have hppt : pollAdv.IsPPT roCommitRealNetPort unitPort :=
    ⟨⟨fun _ _ => punitWordCodec,
      (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn,
      hhandle,
      ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits) (encOut := encBits) [],
      fun _ _ => 0,
      (ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
        (encOut := encUnary) 0).polyBounded_length.mono fun _ => by simp,
      fun _ _ _ _ hr => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
        exact Nat.zero_le _⟩⟩
  have hadm : SteadyAdversaryAdmissible roCommitRealNetPort unitPort pollAdv :=
    { steady := by
        obtain ⟨c⟩ := hppt
        exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
      sends := ⟨fun _ _ => 5,
        ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
          (encOut := encUnary) 5,
        fun _ _ _ =>
          ((OracleComp.IsCostBounded.query (cost := netI.requestCost)
            (Sum.inr (.inr (.inl .readCommit)))).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by
            change (roCommitRealNetPort.query (.inr (.inl .readCommit))).length + 1 + 0 ≤ 5
            decide)⟩ }
  exact ⟨⟨hppt, hadm⟩,
    roCommit_emulatesOn_admissible ⟨.id', .id'⟩
      (Filter.Eventually.of_forall fun _ => le_rfl)
      (Filter.Eventually.of_forall fun _ => le_rfl)
      unitPort pollAdv ⟨hppt, hadm⟩⟩

/-! ### Boundary witnesses: non-admissible adversary and off-invariant `roCommitSim` reply -/

example :
    let unitDec : Decoder encUnit :=
      { decode := fun _ => ()
        decode_enc := fun _ => rfl
        computable :=
          (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnit) ()).exists_degree }
    let unitPort : WordPort Unit Unit := ⟨encUnit, unitDec, encUnit, unitDec⟩
    let echoOpenAdv : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ
        ROCommitFullNetR Unit Unit :=
      fun _ _ =>
        { State := PUnit
          init := pure PUnit.unit
          handle := fun _ s => do
            match ← ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
                (.inr (.inl .readOpen)) with
            | .inr (.inl (.openMsg (some o))) =>
                let _ ← ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
                  (.inr (.inr (.inr o)))
                return ((), s)
            | _ => return ((), s) }
    ¬ SteadyAdversaryAdmissible roCommitRealNetPort unitPort echoOpenAdv := by
  intro unitDec unitPort echoOpenAdv
  rintro ⟨-, budget, -, hsends⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let k : ℕ := budget p []
  have hbd := hsends p [] PUnit.unit
  dsimp only [echoOpenAdv, StateT.run, ProbOracleComp.query, OracleComp.query, bind,
    PFunctor.FreeM.bind, pure] at hbd
  obtain ⟨_, hcont₁⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hbd
  have hq₂ := hcont₁ (.inr (.inl (.openMsg (some (false, 2 ^ k)))))
  obtain ⟨hcost, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq₂
  have hlen := length_encNat_two_pow k
  have hqlen := length_encNat_le_roCommitRealNetPort_roBack (false, 2 ^ k)
  dsimp only at hqlen
  change (roCommitRealNetPort.query (.inr (.inr (.inr (false, 2 ^ k))))).length + 1 ≤ _ at hcost
  omega

example : ¬ Machine.IsReplyBounded (roCommitSim id id)
    (WordInterface.net fcomIdealNetPort) (WordInterface.net roCommitRealNetPort) := by
  rintro ⟨bound, -, hbound⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let s : ROCommitSimState := { simCommit := some (2 ^ bound p) }
  have hle := hbound p (.inr (.inl .readCommit)) s
    ((.inr (.inl (.commitMsg (some (2 ^ bound p)))) : ROCommitRoutedR), s) (by
      simp only [p, s, roCommitSim, StateT.run, Finset.notMem_empty, ↓reduceIte,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact Set.mem_singleton _)
  have := length_encNat_two_pow (bound p)
  change (true :: false :: true :: false :: true :: encNat (2 ^ bound p)).length ≤ bound p at hle
  simp only [List.length_cons] at hle
  omega

/-! ### Interactive strict-PPT environment exercising `roCommit_dummy_witness` -/

private def extractROCommit : ROCommitRoutedR → ℕ
  | .inr (.inl (.commitMsg (some c))) => c
  | _ => 0

private def roCommitDeliverEnv :
    Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := ROExecSpec) (.inl (0, .commit true))
    let msg ← ProbOracleComp.query (spec := ROExecSpec) (.inr (.inr (.inl .readCommit)))
    let _ ← ProbOracleComp.query (spec := ROExecSpec)
      (.inr (.inr (.inl (.deliverCommit (extractROCommit msg)))))
    let out ← ProbOracleComp.query (spec := ROExecSpec) (.inl (1, .query))
    return decide (out = some .receipt)

private theorem isPPT_roCommitDeliverEnv :
    roCommitDeliverEnv.IsPPT fcomPartyPort roCommitRealNetPort := by
  have : Finite CommitmentOutput := finite_commitmentOutput
  have hext : ComputableInPolyTime extractROCommit roCommitRealNetPort.reply encNat := by
    let rawToSum : ROCommitNetR → Option (Option ℕ ⊕ Option ROCommitQuery)
      | .ack => none
      | .commitMsg c => some (.inl c)
      | .openMsg o => some (.inr o)
    have hrawToSum : ComputableInPolyTime rawToSum roCommitRawNetPort.reply
        (encOption (encSum (encOption encNat) (encOption (encProd encBool encNat)))) :=
      .of_eq fun r => by cases r <;> rfl
    have hraw : ComputableInPolyTime
        (fun r : ROCommitNetR => match r with | .commitMsg (some c) => c | _ => 0)
        roCommitRawNetPort.reply encNat := by
      have h : (fun r : ROCommitNetR => match r with | .commitMsg (some c) => c | _ => 0) =
          fun r => ((rawToSum r).getD (.inr none)).elim (fun o => o.getD 0) (fun _ => 0) :=
        funext fun r => by
          cases r with
          | ack => rfl
          | commitMsg c => cases c <;> rfl
          | openMsg _ => rfl
      rw [h]
      realize_ppt
    have h : extractROCommit = Sum.elim (fun _ => 0) (Sum.elim
        (fun r : ROCommitNetR => match r with | .commitMsg (some c) => c | _ => 0)
        (fun _ => 0)) := funext fun r => by
      rcases r with _ | (r | _)
      · rfl
      · cases r with
        | ack => rfl
        | commitMsg c => cases c <;> rfl
        | openMsg _ => rfl
      · rfl
    rw [h]
    realize_ppt
  have hdel (c : ℕ) :
      roCommitRealNetPort.query (.inr (.inl (.deliverCommit c))) =
        true :: false :: true :: false :: encNat c := rfl
  simp only [Environment.IsPPT, roCommitDeliverEnv, WordInterface.exec, WordInterface.sum,
    WordInterface.net, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Sum.map, Sum.elim_inl, Sum.elim_inr, hdel]
  realize_ppt

private theorem eval_exec_fcom_roCommitDeliverEnv (κ : ℕ) (z : List Bool) :
    ProbComp.eval (exec fcom.toProtocol (roCommitSim id id) ∅ roCommitDeliverEnv κ z) =
      PMF.pure true := by
  rw [← ROCommitmentInternal.g2_to_ideal id id (Finset.notMem_empty 0) roCommitDeliverEnv κ z]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [roCommitDeliverEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, ROCommitmentInternal.g2Step, Finset.notMem_empty, h10,
    Bool.false_eq_true, ↓reduceIte, ValComState.committed, PMF.map, Function.comp_apply,
    PMF.bind_bind, PMF.pure_bind, extractROCommit, decide_true, PMF.bind_const]

example :
    (∀ (κ : ℕ) (z : List Bool),
      ProbComp.eval (exec fcom.toProtocol (roCommitSim id id) ∅ roCommitDeliverEnv κ z) =
        PMF.pure true) ∧
    ∀ C : Finset (Fin 2),
      (roCommitSource roCommitRealNetPort).Eligible roCommitRealNetPort
        (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) ∧
      (roCommitSource roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
        (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) C roCommitDeliverEnv ∧
      Computational.Close
        (exec (roCommitProtocol id id) (dummyAdversary 2 _ _) C roCommitDeliverEnv)
        (exec fcom.toProtocol (roCommitSim id id) C roCommitDeliverEnv) :=
  ⟨eval_exec_fcom_roCommitDeliverEnv, fun C =>
    let htests := roCommitSource_tests_dummy C isPPT_roCommitDeliverEnv
    ⟨roCommitSource_eligible_dummy, htests,
      (roCommit_dummy_witness ⟨.id', .id'⟩
        (Filter.Eventually.of_forall fun _ => le_rfl)
        (Filter.Eventually.of_forall fun _ => le_rfl)).close C roCommitDeliverEnv htests⟩⟩

end CslibFrontierTests.Crypto.UCROCommitmentPPT

/-!
## Concrete UC tests for `fcomVal` separation breaks and active-state reachability

Non-vacuity and falsification checks (`0` new user exports) over `Fin 5`:
1. `leakyFcomVal` refutes `Game.IndistinguishableWithin` under `comHidingEnv` and
   `Game.WithinQueries` at `1 / 2 < 1`.
2. Reachable `.deliverCommit` execution trace inhabiting `execMachine_fcomVal_mem_support_active`'s
   support premise.
3. `equivocalFcomVal` refutes `Game.SuccWithin` under `comBindGame` and `bindWithin` at
   `1 / 3 < 1`.
-/

namespace CslibFrontierTests.Crypto.ConcreteCommitment

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def leakyFcomVal (sender : Fin 2) (E : Type) :
    IdealFunctionality 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) where
  State := ValComState E
  init _ _ := pure .idle
  onInput i x s := pure (s.stepInput sender i x)
  onBackdoor q s := pure <| match q with
    | .query =>
      (match s with
        | .idle => none
        | .active v _ => some (.opened v), s)
    | _ => s.stepBackdoor q

private def leakyComDistinguishEnv {E : Type} [DecidableEq E] (sender : Fin 2) (v₀ : E) :
    Environment 2 ComHidingInput (ValComOutput E)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) :=
  fun _ _ => do
    let _ ← queryParty sender .commit
    let r ← queryAdv (.inr .query)
    return match r with
      | .inr (some (.opened v)) => decide (v = v₀)
      | _ => false

private theorem leakyComDistinguishEnv_isQueryBounded {E : Type} [DecidableEq E]
    (sender : Fin 2) (v₀ : E) (κ : ℕ) (z : List Bool) :
    (leakyComDistinguishEnv sender v₀ κ z).IsQueryBounded 2 := by
  have h1 : (queryParty (In := ComHidingInput) (Out := ValComOutput E)
      (AdvQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (AdvR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) sender .commit).IsQueryBounded
      1 :=
    OracleComp.IsCostBounded.query _
  have h2 : (queryAdv (n := 2) (In := ComHidingInput) (Out := ValComOutput E)
      (AdvQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (AdvR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) (.inr .query)).IsQueryBounded
      1 :=
    OracleComp.IsCostBounded.query _
  have htot : (leakyComDistinguishEnv sender v₀ κ z).IsQueryBounded (1 + (1 + 0)) :=
    h1.bind fun _ => h2.bind fun r =>
      match r with
      | .inr (some (.opened _)) => OracleComp.IsCostBounded.pure _ 0
      | _ => OracleComp.IsCostBounded.pure _ 0
  exact htot.mono (by decide)

private theorem eval_exec_leakyFcomVal_distinguish {E : Type} [DecidableEq E]
    (sender : Fin 2) (v₀ v : E) (C : Finset (Fin 2)) (hsender : sender ∉ C)
    (κ : ℕ) (z : List Bool) :
    (exec (leakyFcomVal sender E).toProtocol (dummyAdversary 2 _ _) C
      (comHidingEnv v (leakyComDistinguishEnv sender v₀)) κ z).eval =
      PMF.pure (decide (v = v₀)) := by
  let s₁ : ValComState E := .committed v false
  have hstep1 :
      ((corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).handle
        (.inl (sender, .commit v))).run .idle = pure (none, s₁) := by
    rw [corruptRouter_handle_inl_of_notMem C _ hsender]
    uc_norm [IdealFunctionality.toProtocol, leakyFcomVal, StateT.run, ValComState.stepInput, s₁,
      ValComState.committed]
  have hstep2 :
      ((corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).handle (.inr (.inr .query))).run
        s₁ = pure (.inr (some (.opened v)), s₁) := by
    rw [corruptRouter_handle_inr_inr]
    uc_norm [IdealFunctionality.toProtocol, leakyFcomVal, StateT.run, s₁, ValComState.committed]
  have hinit : ((corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).init).eval =
      PMF.pure (.idle : (corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).State) := rfl
  have hprog : comHidingEnv v (leakyComDistinguishEnv sender v₀) κ z =
      (do let _ ← queryParty sender (ValComInput.commit v)
          let r ← queryAdv (.inr .query)
          pure (match r with | .inr (some (.opened v')) => decide (v' = v₀) | _ => false)) := by
    simp only [comHidingEnv, leakyComDistinguishEnv, queryParty, queryAdv,
      OracleComp.interpret_bind, OracleComp.interpret_pure]
    rfl
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit, hprog]
  uc_norm [hstep1, hstep2]

private theorem advantage_leakyFcomVal_comHidingEnv_eq_one {E : Type} [DecidableEq E]
    (sender : Fin 2) {v₀ v₁ : E} (hv : v₀ ≠ v₁) (C : Finset (Fin 2)) (hsender : sender ∉ C)
    (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (leakyFcomVal sender E).toProtocol (dummyAdversary 2 _ _) C
        (comHidingEnv v₀ (leakyComDistinguishEnv sender v₀)) κ z).eval
      (exec (leakyFcomVal sender E).toProtocol (dummyAdversary 2 _ _) C
        (comHidingEnv v₁ (leakyComDistinguishEnv sender v₀)) κ z).eval = 1 := by
  rw [eval_exec_leakyFcomVal_distinguish sender v₀ v₀ C hsender κ z,
    eval_exec_leakyFcomVal_distinguish sender v₀ v₁ C hsender κ z]
  simp [Game.advantage, Game.succProbability, hv.symm]

private def equivocalFcomVal (sender : Fin 2) (E : Type) :
    IdealFunctionality 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) where
  State := ValComState E
  init _ _ := pure .idle
  onInput i x s := pure <|
    if i = sender then
      match x, s with
      | .commit v, .idle => (none, .committed v false)
      | .commit v, .active _ phase =>
        if !phase.opened then (none, .active v phase) else (none, s)
      | .openCom, s => (none, s.applyOpen)
      | _, _ => (none, s)
    else
      s.stepInput sender i x
  onBackdoor q s := pure (s.stepBackdoor q)

private def equivocalBindWitness {E : Type} (sender : Fin 2) (v₁ : E) (aux : List Bool) :
    ComBindInstance E CommitmentBackdoor (Option (ValComOutput E))
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) where
  adv := dummyAdversary 2 _ _
  body := fun _ _ => do
    let _ ← queryAdv (.inl (sender, .commit v₁))
    let _ ← queryAdv (.inl (sender, .openCom))
    let _ ← queryAdv (.inr .deliverCommit)
    let _ ← queryAdv (.inr .deliverOpen)
    pure ()
  aux := aux

private theorem equivocalBindWitness_isQueryBounded {E : Type} (sender : Fin 2) (v₁ : E)
    (aux : List Bool) (κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    ((equivocalBindWitness sender v₁ aux).adv κ C).IsBounded 1 ∧
      ((equivocalBindWitness sender v₁ aux).body κ z).IsQueryBounded 4 := by
  refine ⟨Machine.isBounded_id _, ?_⟩
  have hq : ∀ q : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor,
      (queryAdv (n := 2) (In := ValComInput E) (Out := ValComOutput E)
        (AdvQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
        (AdvR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) q).IsQueryBounded 1 :=
    fun q => OracleComp.IsCostBounded.query _
  refine ((hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun _ =>
    (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem succProbability_comBindGame_equivocal_fin5 (κ : ℕ) :
    Game.succProbability
      (comBindGame (equivocalFcomVal 0 (Fin 5)).toProtocol {0}
        (fun _ => .committed (2 : Fin 5) true) 0 (2 : Fin 5)
        (equivocalBindWitness 0 (3 : Fin 5) []) κ) = 1 := by
  let F := equivocalFcomVal 0 (Fin 5)
  let st (s : ValComState (Fin 5)) :
      (execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).State := ((), s)
  let s₁ : ValComState (Fin 5) := .active 3 { opened := false, recDelivered := true }
  let s₂ : ValComState (Fin 5) := .active 3 { opened := true, recDelivered := true }
  let s₃ : ValComState (Fin 5) :=
    .active 3 { opened := true, recDelivered := true, openDelivered := true }
  have hnetInl (x : ValComInput (Fin 5)) {s s' : ValComState (Fin 5)}
      (hx : F.onInput 0 x s = pure (none, s')) :
      Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).handle
          (.inr (.inl (0, x)))).run (st s)) = PMF.pure (.inl none, st s') := by
    rw [execMachine_handle_inr]
    uc_norm [st, liftNet, queryNet, dummyAdversary, Machine.id, StateT.lift,
      corruptRouter_handle_inr_inl_of_mem ({0} : Finset (Fin 2)) _
        (Finset.mem_singleton_self (0 : Fin 2)),
      IdealFunctionality.toProtocol]
    dsimp only [StateT.run]
    rw [show F.onInput 0 x s = pure (none, s') from hx]
    uc_norm
  have hnetInr (bq : CommitmentBackdoor) {s s' : ValComState (Fin 5)}
      (hq : F.onBackdoor bq s = pure (none, s')) :
      Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).handle
          (.inr (.inr bq))).run (st s)) = PMF.pure (.inr none, st s') := by
    rw [execMachine_handle_inr]
    uc_norm [st, liftNet, queryNet, dummyAdversary, Machine.id, StateT.lift,
      corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol]
    dsimp only [StateT.run]
    rw [show F.onBackdoor bq s = pure (none, s') from hq]
    uc_norm
  have hpoll : Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).handle
        (.inl (1 - (0 : Fin 2), .query))).run (st s₃)) = PMF.pure (some (.opened 3), st s₃) := by
    rw [execMachine_handle_inl_of_notMem _ _ κ {0} (by decide)]
    dsimp only [st, IdealFunctionality.toProtocol, F, equivocalFcomVal, StateT.run, s₃,
      ValComState.stepInput, ValComState.receiverView]
    uc_norm
  have heval : comBindGame F.toProtocol {0} (fun _ => .committed (2 : Fin 5) true) 0 (2 : Fin 5)
      (equivocalBindWitness 0 (3 : Fin 5) []) κ = PMF.pure true := by
    have h1 : F.onInput 0 (.commit 3) (.committed 2 true) = pure (none, s₁) := by
      simp [F, equivocalFcomVal, s₁, ValComState.committed]
    have h2 : F.onInput 0 .openCom s₁ = pure (none, s₂) := by
      simp [F, equivocalFcomVal, s₁, s₂, ValComState.applyOpen]
    have h3 : F.onBackdoor .deliverCommit s₂ = pure (none, s₂) := rfl
    have h4 : F.onBackdoor .deliverOpen s₂ = pure (none, s₃) := by
      simp [F, equivocalFcomVal, s₂, s₃, ValComState.stepBackdoor, ValComState.applyDeliverOpen]
    have hinitA : ((dummyAdversary 2 (RoutedNetQ 2 (ValComInput (Fin 5)) CommitmentBackdoor)
        (RoutedNetR (ValComOutput (Fin 5)) (Option (ValComOutput (Fin 5)))) κ {0}).init).eval =
        PMF.pure () := rfl
    uc_norm [comBindGame, equivocalBindWitness, hinitA]
    change (Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).handle
      (.inr (.inl (0, .commit 3)))).run (st (.committed 2 true)))).bind _ = _
    uc_norm [st, hnetInl (.commit 3) h1, hnetInl .openCom h2, hnetInr .deliverCommit h3,
      hnetInr .deliverOpen h4, hpoll]
  dsimp only [F] at heval
  simp [heval, Game.succProbability]

private def bindWithinFin5 :
    ℕ → Unit →
      ComBindInstance (Fin 5) CommitmentBackdoor (Option (ValComOutput (Fin 5)))
        (RoutedNetQ 2 (ValComInput (Fin 5)) CommitmentBackdoor)
        (RoutedNetR (ValComOutput (Fin 5)) (Option (ValComOutput (Fin 5)))) → Prop :=
  fun κ _ cfg => (cfg.adv κ {0}).IsBounded 1 ∧ (cfg.body κ cfg.aux).IsQueryBounded 4 ∧ cfg.aux = []

/-- `leakyFcomVal 0 (Fin 5)` fails `Game.IndistinguishableWithin` under `comHidingEnv` and
`Game.WithinQueries` at bound `1 / 2 < 1` via `2`-query `leakyComDistinguishEnv`. -/
example (κ : ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (leakyFcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (0 : Fin 5) Z) κ' []).eval)
      (fun Z κ' => (exec (leakyFcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (1 : Fin 5) Z) κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt κ 2 (leakyComDistinguishEnv 0 (0 : Fin 5))
    (leakyComDistinguishEnv_isQueryBounded 0 0 κ [])
    (by
      rw [advantage_leakyFcomVal_comHidingEnv_eq_one 0 (by decide) {1} (by decide) κ []]
      norm_num)

/-- Reachable `.deliverCommit` execution trace inhabiting `execMachine_fcomVal_mem_support_active`'s
premise, paired with `Game.SuccWithin` refutation (`1 / 3 < 1`) against `equivocalFcomVal`. -/
example (κ : ℕ) :
    (∃ st₁ : (execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).State,
      (.inr none, st₁) ∈ (Machine.closeEval
        ((execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).runFrom
          (queryAdv (.inr CommitmentBackdoor.deliverCommit))
          ((), .committed 2 false))).support ∧
      ∃ ph', st₁.2 = .active (2 : Fin 5) ph') ∧
    ¬ Game.SuccWithin (comBindGame (equivocalFcomVal 0 (Fin 5)).toProtocol {0}
      (fun _ => .committed 2 true) 0 2) bindWithinFin5 (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have hqb := equivocalBindWitness_isQueryBounded (E := Fin 5) 0 3 [] κ {0} []
  have hmem : bindWithinFin5 κ () (equivocalBindWitness 0 (3 : Fin 5) []) := ⟨hqb.1, hqb.2, rfl⟩
  let sMid : (execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).State :=
    ((), .committed (2 : Fin 5) true)
  have hsup :
      (.inr none, sMid) ∈ (Machine.closeEval
        ((execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).runFrom
          (queryAdv (.inr CommitmentBackdoor.deliverCommit))
          ((), .committed 2 false))).support := by
    uc_norm [execMachine_handle_inr, liftNet, queryNet, corruptRouter_handle_inr_inr,
      IdealFunctionality.toProtocol, fcomVal, ValComState.stepBackdoor,
      ValComState.applyDeliverCommit]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  exact ⟨⟨sMid, hsup,
      execMachine_fcomVal_mem_support_active 0 2 _ (dummyAdversary 2 _ _) κ {0} _ () hsup⟩,
    Game.SuccWithin.not_of_lt κ () (equivocalBindWitness 0 (3 : Fin 5) []) hmem (by
      rw [succProbability_comBindGame_equivocal_fin5 κ]
      norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteCommitment

/-!
## Concrete UC tests for `fHCom`, `fHCom2`, `fHComAnd`, and `fMultiHCom`
-/

namespace CslibFrontierTests.Crypto.ConcreteUcHomomorphicCommitment

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Capacity monotonicity vs. boundary separation: within `HComWithinCap (fun _ => 2)` the error
is `0`, while dropping that guard allows `hcomCapBoundaryEnv` to achieve advantage `1` at `3` calls
against `cap₂ := fun _ => 3`, refuting error `1 / 2 < 1`. -/
example (sender : Fin 2) :
    Game.IndistinguishableWithin
      (ucDummyGame (fHCom sender (fun _ => 2)).toProtocol)
      (ucDummyGame (fHCom sender (fun _ => 3)).toProtocol)
      (fun κ (_ : Unit) test => True ∧ HComWithinCap (fun _ => 2) κ test) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fHCom sender (fun _ => 2)).toProtocol)
        (ucDummyGame (fHCom sender (fun _ => 3)).toProtocol)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fHCom_cap_mono_indistinguishableWithin (fun _ => by decide),
   not_fHCom_cap_indistinguishableWithin_of_lt sender (cap₁ := fun _ => 2)
    (cap₂ := fun _ => 3) (κ := 0) (by decide) (ε := fun _ _ => 1 / 2) (by norm_num)⟩

/-- XOR-even linear-opening hiding vs. `4`-query odd-parity break: `fHComXorChallenge` has error
`0` when `openLin` is restricted to even parity (`allowOdd := false`), while `hcomOddOpenAttack`
achieves advantage `1` at `4` calls when `allowOdd := true`, refuting error `1 / 2 < 1`. -/
example (sender : Fin 2) :
    Game.IndistinguishableWithin
      (ucGame (fHComXorChallenge sender (fun _ => 2) 0 1 false false).toProtocol
        (dummyAdversary 2 _ _))
      (ucGame (fHComXorChallenge sender (fun _ => 2) 0 1 false true).toProtocol
        (dummyAdversary 2 _ _))
      ucWithinCalls (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fHComXorChallenge sender (fun _ => 2) 0 1 true false).toProtocol)
        (ucDummyGame (fHComXorChallenge sender (fun _ => 2) 0 1 true true).toProtocol)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fHCom_xorOpen_indistinguishableWithin sender (fun _ => 2) 0 1
     (dummyAdversary 2 _ _) ucWithinCalls,
   not_fHCom_xorOpen_indistinguishableWithin_of_lt sender (cap := fun _ => 2)
     (id₀ := 0) (id₁ := 1) (κ := 0) (by decide) (by decide) (by decide)
     (ε := fun _ _ => 1 / 2) (by norm_num)⟩

/-- Committed-AND soundness vs. `11`-query unchecked-AND break: `fHComAnd` gives `0` soundness
error for every adversary, while `brokenAndHCom (fun _ => 3)` refutes any error `1 / 2 < 1` at
`11` queries via `hcomBrokenAndAttack`. -/
example (sender : Fin 2)
    (A : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput HComAndBackdoor) (RoutedNetR HComAndOutput (Option HComAndOutput)))
    (C : Finset (Fin 2)) :
    Game.SuccWithin (hcomAndSoundGame sender (fHComAnd (fun _ => 3)) A C)
      (Resource := ℕ) (fun _ _ _ => True) (fun _ _ => 0) ∧
    ¬ Game.SuccWithin (hcomAndSoundGame sender (brokenAndHCom (fun _ => 3))
        (dummyAdversary 2 _ _) ∅)
      (fun κ q env => ProbOracleComp.IsQueryBounded (env κ) q)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fHComAnd_andSound_succWithin sender (fun _ => 3) A C _,
   not_brokenAndHCom_andSound_succWithin_of_lt sender (cap := fun _ => 3) (κ := 0)
     (by decide) (ε := fun _ _ => 1 / 2) (by norm_num)⟩

/-- Boundary pair counts (`n = 0, 1, 2, 3`) for unordered-pair session indexing. -/
private example :
    pairCount 0 = 0 ∧ pairCount 1 = 0 ∧ pairCount 2 = 1 ∧ pairCount 3 = 3 := by
  decide

/-- Concrete ideal `fMultiHCom` execution trace (`n = 3`) plus `n = 1` isolated-party boundary. -/
private example :
    (let s0 : MultiHComState 3 := MultiHComState.init 3 2
     let s1 := (s0.stepInput 0 (.commit 0 true)).2
     let s2 := (s1.stepInput 0 (.commit 1 false)).2
     let s3 := (s2.stepBackdoor (.deliverCommit 0 0 2)).2
     let r2Com := (s3.stepInput 2 (.queryCommit 0 0)).1
     let s4 := (s3.stepInput 0 (.openLin [0, 1])).2
     let s5 := (s4.stepBackdoor (.deliverOpen 0 [0, 1] 2)).2
     let r2Open := (s5.stepInput 2 (.queryOpen 0 [0, 1])).1
     let s6 := (s5.stepBackdoor (.abort 0)).2
     let r1Com := (s6.stepInput 1 (.queryCommit 0 0)).1
     let r2OpenAfterAbort := (s6.stepInput 2 (.queryOpen 0 [0, 1])).1
     (s2.bank 0).allCommitted [0, 1] = true ∧
       r2Com = some (.committed 0 0) ∧
       r2Open = some (.openedLin 0 [0, 1] true) ∧
       r1Com = some .aborted ∧
       r2OpenAfterAbort = some (.openedLin 0 [0, 1] true)) ∧
    (let u0 : MultiHComState 1 := MultiHComState.init 1 1
     (u0.stepInput 0 (.queryCommit 0 0)).1 = none ∧
       (u0.stepInput 0 (.queryOpen 0 [0])).1 = none ∧
       (u0.stepBackdoor (.deliverCommit 0 0 0)).2 = u0) := by
  refine ⟨?_, ?_⟩
  · decide
  · refine ⟨rfl, rfl, rfl⟩

/-- Concrete `allAckMask`, `canDeliverCommit`, and `extractPairOpened` boundary checks (`κ = 0`). -/
private example :
    (let vk : VerKey 3 := ⟨1, ⟨0, 0, 2, 0⟩⟩
     let pub0 : MultiHComPubState 3 := {}
     let pub1 := (((pub0.setAckMask vk).setAckMask ⟨2, ⟨0, 0, 2, 0⟩⟩).setAckMask
       ⟨1, ⟨0, 0, 1, 0⟩⟩).setAckMask ⟨2, ⟨0, 0, 1, 0⟩⟩
     let pub2 := ((((pub1.setChallenge ⟨0, 0, 1, 0⟩ false).setResponse ⟨0, 0, 1, 0⟩ true).setVer
       ⟨1, ⟨0, 0, 1, 0⟩⟩).setVer ⟨2, ⟨0, 0, 1, 0⟩⟩).setVer vk |>.setVer ⟨2, ⟨0, 0, 2, 0⟩⟩
     allAckMask pub1 ⟨0, 0, 2, 0⟩ = true ∧
       canDeliverCommit 0 pub2 0 0 = true ∧
       extractPairOpened [0, 3] (some (.openedLin [0, 3] true)) = some true ∧
       extractPairOpened [0, 3] (some (.openedLin [0] true)) = none) := by
  decide


/-- Concrete `MultiHComSim` (`MultiHComSimState`, `pairSubBit`, `multiHComSim`,
`MultiHComIdealState`, `closeEval_multiHComIdeal_*`) checks for `n = 2`, `κ = 0`, `C = {0}`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 1
    let hm1 := applySenderAllPeers (0 : Fin 2) (.commit (multiHComDataSlot 2 0 0) true)
      (fun _ => HCom2State.init (multiHComPairCap 2 cap 0))
    let s0 : MultiHComSimState 2 := { hm := hm1 }
    let sF0 := MultiHComState.init 2 1
    let e01 := findPair (0 : Fin 2) 1 (by decide)
    pairSubBit hm1 0 1 (by decide) 0 = some true ∧
      Machine.closeEval (((execMachine (fMultiHCom 2 cap).toProtocol
          (multiHComSim 2 cap) 0 {0}).handle (.inl (0, .commit 0 true))).run (s0, sF0)) =
        PMF.pure (none, (s0, sF0)) ∧
      Machine.closeEval (((execMachine (fMultiHCom 2 cap).toProtocol
          (multiHComSim 2 cap) 0 {0}).handle (.inr (.inl (0, .commit 0 true)))).run (s0, sF0)) =
        PMF.pure (.inl none, (s0, sF0)) ∧
      Machine.closeEval (((execMachine (fMultiHCom 2 cap).toProtocol
          (multiHComSim 2 cap) 0 {0}).handle
          (.inr (.inr (.sub e01 (.inl (0, .commit 0 true)))))).run (s0, sF0)) =
        (let res := stepPairSubRouted {0} e01 (.inl (0, .commit 0 true)) (s0.hm e01)
         PMF.pure (.inr (.inr res.1),
           ({ s0 with hm := Function.update s0.hm e01 res.2 }, sF0))) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simpa only [Finset.mem_singleton, ↓reduceIte] using
      closeEval_multiHComIdeal_party (n := 2) (fun κ => κ + 1) 0 {0} 0 (.commit 0 true) _ _
  · exact closeEval_multiHComIdeal_routedParty (n := 2) (fun κ => κ + 1) 0 {0} 0
      (.commit 0 true) _ _
  · exact closeEval_multiHComIdeal_subNet (n := 2) (fun κ => κ + 1) 0 {0}
      (findPair (0 : Fin 2) 1 (by decide)) (.inl (0, .commit 0 true)) _ _

/-- Concrete `MultiHComKernel` potential (`multiHComTotalBudget`, `slotBudget`, `kRem`,
`firstHonest`, `alive`) and `equivocating` witness (`n = 2` vs `n = 3`, `C = {0}`). -/
private example :
    let init2 : MultiHComIdealState 2 :=
      ({ hm := fun _ => HCom2State.init 3 }, MultiHComState.init 2 1)
    let s3 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let init3 : MultiHComIdealState 3 := (s3, MultiHComState.init 3 1)
    let hmEq : MultiHComSubState 3 :=
      fun e =>
        if e = findPair (0 : Fin 3) 1 (by decide) then
          ((HCom2State.init 4).stepInput (pairRoleOf (0 : Fin 3) 1) (.commit 0 true)).2
        else if e = findPair (0 : Fin 3) 2 (by decide) then
          ((HCom2State.init 4).stepInput (pairRoleOf (0 : Fin 3) 2) (.commit 0 false)).2
        else HCom2State.init 4
    ∃ hH : (Finset.univ \ ({0} : Finset (Fin 3))).Nonempty,
      firstHonest ({0} : Finset (Fin 3)) hH = 1 ∧
      kRem 0 ({0} : Finset (Fin 3)) s3 0 0 = 1 ∧
      alive 0 ({0} : Finset (Fin 3)) s3 0 0 ∧
      slotBudget 0 ({0} : Finset (Fin 3)) s3 0 0 = ((2 : ENNReal)⁻¹) ∧
      multiHComTotalBudget 0 1 ({0} : Finset (Fin 2)) init2 ≤ 0 ∧
      multiHComTotalBudget 0 1 ({0} : Finset (Fin 3)) init3 = ((2 : ENNReal)⁻¹) ∧
      equivocating 0 ({0} : Finset (Fin 3)) hmEq 0 0 := by
  have hH : (Finset.univ \ ({0} : Finset (Fin 3))).Nonempty := by decide
  have hal : alive 0 ({0} : Finset (Fin 3)) { hm := fun _ => HCom2State.init 4 } 0 0 := by
    intro _ _ _ ⟨_, hch, _⟩
    cases hch
  have hneq : ¬ equivocating 0 ({0} : Finset (Fin 3)) (fun _ => HCom2State.init 4) 0 0 := by
    rintro ⟨j₁, _, _, _, hne, _, b₁, _, hb, _⟩
    fin_cases j₁
    · exact hne rfl
    · cases hb
    · cases hb
  have hsb : slotBudget 0 ({0} : Finset (Fin 3)) { hm := fun _ => HCom2State.init 4 } 0 0 =
      ((2 : ENNReal)⁻¹) := by
    dsimp only [slotBudget]
    rw [ite_eq_right (not_not.mpr hal), ite_eq_right hneq]
    simp only [zero_add, pow_one]
  have hfh : firstHonest ({0} : Finset (Fin 3)) hH = 1 := by
    refine (Finset.min'_eq_iff _ hH 1).mpr ⟨by decide, fun y hy => ?_⟩
    fin_cases y
    · exact False.elim (by simp at hy)
    · decide
    · decide
  refine ⟨hH, hfh, by decide, hal, hsb, ?_, ?_,
    ⟨1, 2, by decide, by decide, by decide, by decide, true, false, by decide, by decide,
      by decide⟩⟩
  · have hcard2 : (Finset.univ \ ({0} : Finset (Fin 2))).card ≤ 1 := by decide
    simp only [multiHComTotalBudget, hcard2, ↓reduceIte, le_rfl]
  · have hcard3 : ¬ (Finset.univ \ ({0} : Finset (Fin 3))).card ≤ 1 := by decide
    simp only [multiHComTotalBudget, hcard3, ↓reduceIte, Finset.sum_singleton, Finset.range_one,
      hsb]

/-- Concrete `realMaskBit`, `realBits`, `realBits_isSome_congr_coins`, `mkRealParty`, `mkRealBank`,
`mkRealHm`, `mkRealMultiHCom`, and `multiHComKernel` checks (`n = 3`, `κ = 0`, `C = {0}`). -/
private example (ω : MaskCoins 3 0 1) :
    let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let sF0 := MultiHComState.init 3 1
    let e01 := findPair (0 : Fin 3) 1 (by decide)
    realMaskBit 0 1 s0 sF0 ω ⟨0, 0, 0, 0⟩ = false ∧
      realBits 0 1 s0 sF0 ω 1 (multiHComMaskSlot 0 0 (0 : Fin 3) 0) = none ∧
      (realBits 0 1 s0 sF0 ω 1 0).isSome = (realBits 0 1 s0 sF0 (fun _ => true) 1 0).isSome ∧
      (mkRealParty 0 1 {0} s0 sF0 ω 0).dataCommitted 0 = false ∧
      (mkRealBank 0 1 {0} s0 sF0 ω e01 0).bits 0 = none ∧
      ((mkRealHm 0 1 {0} s0 sF0 ω e01).bank 0).bits 0 = none ∧
      (mkRealMultiHCom 0 1 {0} ω (s0, sF0)).1.pub = {} ∧
      (multiHComKernel 0 1 {0} (s0, sF0)).toOuterMeasure Set.univ = 1 :=
  ⟨rfl, rfl, realBits_isSome_congr_coins 0 1 _ _ ω (fun _ => true) 1 0, rfl, rfl, rfl, rfl,
    (_root_.PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)⟩

/-- Concrete `MultiHComInv` witness when only honest party `1`'s committed bits may vary from
`MultiHComState.init 3 1`. -/
private theorem test_init_multiHComInv (sF : MultiHComState 3)
    (hcap : ∀ j, (sF.bank j).cap = 1) (hbits0 : (sF.bank 0).bits = fun _ => none)
    (hcd : ∀ j, (sF.bank j).comDelivered = fun _ => false)
    (hop : ∀ j, (sF.bank j).opened = fun _ => none)
    (hod : ∀ j, (sF.bank j).openDelivered = fun _ => false)
    (hab : ∀ j, (sF.bank j).aborted = false) :
    MultiHComInv 0 1 ({0} : Finset (Fin 3)) { hm := fun _ => HCom2State.init 4 } sF :=
  { capF := hcap, capHm := fun _ _ => rfl
    hmCorruptOpen := fun _ _ _ _ _ h => by cases h
    hmComDel := fun _ _ _ h => by cases h
    hmOpenDel := fun _ _ _ h => by cases h
    idealOpen := fun j _ _ h => by simp [hop j] at h
    idealComDel := fun j _ _ h => by simp [hcd j] at h
    idealOpenDel := fun j _ _ h => by simp [hod j] at h
    abortedSync := fun j => by simp [hab j]
    comDelSync := fun _ j _ _ => by simp [hcd j]
    openDelSync := fun _ j _ _ => by simp [hod j]
    dataCom := fun _ _ _ h => by cases h
    maskCom := fun _ _ h => by cases h
    respHon := fun _ _ _ h => by cases h
    openSent := fun _ _ _ h => by cases h
    honBits := fun _ _ _ _ => by
      dsimp only [realBits]
      split_ifs
      all_goals first | rfl | contradiction
    honOpened := fun _ _ _ _ _ h => by cases h
    ackMaskInv := fun _ _ _ h => by cases h
    verCheckInv := fun _ _ _ h => by cases h
    chalAck := fun _ h => by cases h
    corruptBitWitness := fun j hj _ _ h => by
      obtain rfl : j = 0 := Finset.mem_singleton.mp hj
      simp [hbits0] at h
    corruptComMatch := fun j _ _ _ _ h => by simp [hcd j] at h
    noBadEquiv := fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hb, _⟩ => by
      simp [pairSubBit, HCom2State.init] at hb }

/-- Concrete `MultiHComInv` check and instantiation of all three `MultiHComSteps` single-step
coupling discharges (`party`, `routedParty`, `subNet`) on `n = 3`, `C = {0}`. -/
private example :
    let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let sF0 := MultiHComState.init 3 1
    let cap : ℕ → ℕ := fun κ => κ + 1
    let e01 := findPair (0 : Fin 3) 1 (by decide)
    let k₁P : Option (MultiHComOutput 3) × MultiHComRealState 3 →
        PMF (Option (MultiHComOutput 3)) := fun p => PMF.pure p.1
    let k₂P : Option (MultiHComOutput 3) × MultiHComIdealState 3 →
        PMF (Option (MultiHComOutput 3)) := fun p => PMF.pure p.1
    let k₁R : MultiHComRealR 3 × MultiHComRealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    let k₂R : MultiHComRealR 3 × MultiHComIdealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    MultiHComInv 0 1 ({0} : Finset (Fin 3)) s0 sF0 ∧
      Probability.CloseTo ((multiHComKernel 0 1 {0} (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter {0} (multiHComProtocol 3 cap 0 {0})).handle
            (.inl (0, .commit 0 true))).run t)).bind k₁P)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 {0}).handle (.inl (0, .commit 0 true))).run (s0, sF0))).bind
          k₂P)
        (multiHComTotalBudget 0 1 {0} (s0, sF0)) ∧
      Probability.CloseTo ((multiHComKernel 0 1 {0} (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter {0} (multiHComProtocol 3 cap 0 {0})).handle
            (.inr (.inl (0, .commit 0 true)))).run t)).bind k₁R)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 {0}).handle (.inr (.inl (0, .commit 0 true)))).run
            (s0, sF0))).bind k₂R)
        (multiHComTotalBudget 0 1 {0} (s0, sF0)) ∧
      Probability.CloseTo ((multiHComKernel 0 1 {0} (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter {0} (multiHComProtocol 3 cap 0 {0})).handle
            (.inr (.inr (.sub e01 (.inl (0, .commit 0 true)))))).run t)).bind k₁R)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 {0}).handle
            (.inr (.inr (.sub e01 (.inl (0, .commit 0 true)))))).run (s0, sF0))).bind k₂R)
        (multiHComTotalBudget 0 1 {0} (s0, sF0)) := by
  have hInv := test_init_multiHComInv (MultiHComState.init 3 1) (fun _ => rfl) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨hInv, ?_, ?_, ?_⟩
  · exact closeTo_step_multiHCom_party (fun κ => κ + 1) 0 {0} 0 (.commit 0 true) _ _ hInv _ _
      fun r st'' _ => by
        dsimp only
        rw [PMF.bind_const]
        exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le
  · exact closeTo_step_multiHCom_routedParty (fun κ => κ + 1) 0 {0} 0 (.commit 0 true) _ _ hInv _ _
      fun r st'' _ => by
        dsimp only
        rw [PMF.bind_const]
        exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le
  · exact closeTo_step_multiHCom_subNet (fun κ => κ + 1) 0 {0}
      (findPair (0 : Fin 3) 1 (by decide)) (.inl (0, .commit 0 true)) _ _ hInv _ _
      fun r st'' _ => by
        dsimp only
        rw [PMF.bind_const]
        exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le

/-- Concrete `MultiHComNetSteps` outer-step `CloseTo` discharges across all six outer actions
(including non-vacuous honest `.commitData 1 0` on `sF1`) for `n = 3`, `κ = 0`, `C = {0}`. -/
private example :
    let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let sF0 := MultiHComState.init 3 1
    let sF1 : MultiHComState 3 :=
      { sF0 with
        bank := Function.update sF0.bank 1
          { sF0.bank 1 with bits := Function.update (sF0.bank 1).bits 0 (some false) } }
    let cap : ℕ → ℕ := fun κ => κ + 1
    let ck : CheckKey 3 := ⟨0, 0, 1, 0⟩
    let vk : VerKey 3 := ⟨1, ck⟩
    let k₁ : MultiHComRealR 3 × MultiHComRealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    let k₂ : MultiHComRealR 3 × MultiHComIdealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    Probability.CloseTo ((multiHComKernel 0 1 ({0} : Finset (Fin 3)) (s0, sF1)).bind fun t =>
        (Machine.closeEval (((corruptRouter ({0} : Finset (Fin 3))
          (multiHComProtocol 3 cap 0 ({0} : Finset (Fin 3)))).handle
          (.inr (.inr (.outer (.commitData 1 0))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
          (multiHComSim 3 cap) 0 ({0} : Finset (Fin 3))).handle
          (.inr (.inr (.outer (.commitData 1 0))))).run (s0, sF1))).bind k₂)
      (multiHComTotalBudget 0 1 ({0} : Finset (Fin 3)) (s0, sF1)) ∧
    (∀ q ∈ ([MultiHComNetQ.commitData 0 0, .commitMask ck, .ackMask vk, .verifyCheck vk,
        .respondCheck ck false, .abort 0] : List (MultiHComNetQ 3)),
      Probability.CloseTo ((multiHComKernel 0 1 ({0} : Finset (Fin 3)) (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter ({0} : Finset (Fin 3))
            (multiHComProtocol 3 cap 0 ({0} : Finset (Fin 3)))).handle
            (.inr (.inr (.outer q)))).run t)).bind k₁)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 ({0} : Finset (Fin 3))).handle
            (.inr (.inr (.outer q)))).run (s0, sF0))).bind k₂)
        (multiHComTotalBudget 0 1 ({0} : Finset (Fin 3)) (s0, sF0))) := by
  let sF0 := MultiHComState.init 3 1
  let sF1 : MultiHComState 3 :=
    { sF0 with
      bank := Function.update sF0.bank 1
        { sF0.bank 1 with bits := Function.update (sF0.bank 1).bits 0 (some false) } }
  have hInv := test_init_multiHComInv sF0 (fun _ => rfl) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hInv1 := test_init_multiHComInv sF1
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
    (by simp [sF1, sF0, MultiHComState.init, show (0 : Fin 3) ≠ 1 from by decide])
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
  have hk : ∀ (r : MultiHComRealR 3) (st'' : MultiHComIdealState 3),
      MultiHComInv 0 1 ({0} : Finset (Fin 3)) st''.1 st''.2 →
      Probability.CloseTo ((multiHComKernel 0 1 {0} st'').bind fun _ => PMF.pure r)
        (PMF.pure r) (multiHComTotalBudget 0 1 {0} st'') := fun r st'' _ => by
    rw [PMF.bind_const]
    exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le
  refine ⟨closeTo_step_multiHCom_outer_commitData (fun κ => κ + 1) 0 {0} 1 0 _ _ hInv1 _ _ hk,
    fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closeTo_step_multiHCom_outer_commitData (fun κ => κ + 1) 0 {0} 0 0 _ _ hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_commitMask (fun κ => κ + 1) 0 {0} ⟨0, 0, 1, 0⟩ _ _
      hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_ackMask (fun κ => κ + 1) 0 {0} ⟨1, ⟨0, 0, 1, 0⟩⟩ _ _
      hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_verifyCheck (fun κ => κ + 1) 0 {0} ⟨1, ⟨0, 0, 1, 0⟩⟩ _ _
      hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_respondCheck (fun κ => κ + 1) 0 {0} ⟨0, 0, 1, 0⟩ false _ _
      hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_abort (fun κ => κ + 1) 0 {0} 0 _ _ hInv _ _ hk

/-- Concrete `MultiHComDeliverySteps` and `MultiHComChallengeSteps` step discharges across
`.deliverCommit`, `.execOpen`, `.deliverOpen`, `.sampleChallenge`, and top-level
`closeTo_step_multiHCom` on `n = 3`, `κ = 0`, `C = {0}`. -/
private example :
    let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let sF0 := MultiHComState.init 3 1
    let cap : ℕ → ℕ := fun κ => κ + 1
    let ck : CheckKey 3 := ⟨0, 0, 1, 0⟩
    let k₁R : MultiHComRealR 3 × MultiHComRealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    let k₂R : MultiHComRealR 3 × MultiHComIdealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    (∀ q ∈ ([MultiHComNetQ.deliverCommit 1 0 0, .execOpen 1 [0], .deliverOpen 1 0 [0],
        .sampleChallenge ck false] : List (MultiHComNetQ 3)),
      Probability.CloseTo ((multiHComKernel 0 1 ({0} : Finset (Fin 3)) (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter ({0} : Finset (Fin 3))
            (multiHComProtocol 3 cap 0 ({0} : Finset (Fin 3)))).handle
            (.inr (.inr (.outer q)))).run t)).bind k₁R)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 ({0} : Finset (Fin 3))).handle
            (.inr (.inr (.outer q)))).run (s0, sF0))).bind k₂R)
        (multiHComTotalBudget 0 1 ({0} : Finset (Fin 3)) (s0, sF0))) := by
  let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
  let sF0 := MultiHComState.init 3 1
  have hInv := test_init_multiHComInv sF0 (fun _ => rfl) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hk : ∀ (r : MultiHComRealR 3) (st'' : MultiHComIdealState 3),
      MultiHComInv 0 1 ({0} : Finset (Fin 3)) st''.1 st''.2 →
      Probability.CloseTo ((multiHComKernel 0 1 {0} st'').bind fun _ => PMF.pure r)
        (PMF.pure r) (multiHComTotalBudget 0 1 {0} st'') := fun r st'' _ => by
    rw [PMF.bind_const]
    exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact closeTo_step_multiHCom_outer_deliverCommit (fun κ => κ + 1) 0 {0} 1 0 0 _ _ hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_execOpen (fun κ => κ + 1) 0 {0} 1 [0] _ _ hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_deliverOpen (fun κ => κ + 1) 0 {0} 1 0 [0] _ _ hInv _ _ hk
  · exact closeTo_step_multiHCom (fun κ => κ + 1) 0 {0}
      (.inr (.inr (.outer (.sampleChallenge ⟨0, 0, 1, 0⟩ false)))) (s0, sF0) hInv _ _ hk

/-- Concrete non-vacuous `multiHComErr` values and vanishing boundary regimes (`C = ∅`,
`C = Finset.univ`, at most one honest party, `n ≤ 2`, and `multiHComErr_le_global`). -/
private example :
    let cap : ℕ → ℕ := fun _ => 4
    let C : Finset (Fin 5) := {0, 1}
    multiHComErr 5 cap C 3 = ((2 * 4 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 ∧
      multiHComErr 5 cap C 3 < 1 ∧
      multiHComErr 5 cap C 10 < (64 : ℝ≥0)⁻¹ ∧
      multiHComErr 5 cap ∅ 3 = 0 ∧
      multiHComErr 5 cap Finset.univ 3 = 0 ∧
      multiHComErr 3 cap ({0, 1} : Finset (Fin 3)) 3 = 0 ∧
      multiHComErr 2 cap ({0} : Finset (Fin 2)) 3 = 0 ∧
      multiHComErr 5 cap C 3 ≤ ((5 * 4 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 := by
  have hcard5 : (Finset.univ \ ({0, 1} : Finset (Fin 5))).card = 3 := by decide
  have hC5 : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
  have hcard3 : (Finset.univ \ ({0, 1} : Finset (Fin 3))).card ≤ 1 := by decide
  refine ⟨?_, ?_, ?_, multiHComErr_empty 5 _ 3, multiHComErr_univ 5 _ 3,
    multiHComErr_of_honest_card_le_one _ hcard3 3,
    multiHComErr_of_le_two (by omega) _ {0} 3, multiHComErr_le_global 5 _ {0, 1} 3⟩
  · simp [multiHComErr, hcard5, hC5]
  · simp only [multiHComErr, hcard5, hC5]
    norm_num
  · simp only [multiHComErr, hcard5, hC5]
    norm_num

/-- External-`module` usability of `multiHComSim_polyBounded`, concrete `CloseTo` / advantage /
exact `0`-error equality, `emulatesDummyWithin_multiHCom`, `realizesWithin_multiHCom`,
`realizes_multiHCom`, and `realizes_multiHCom_of_hCom2` (instantiated with `fHCom2`). -/
private example
    (Z3 : Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComRealQ 3) (MultiHComRealR 3))
    (Z2 : Environment 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComRealQ 2) (MultiHComRealR 2))
    (z : List Bool) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    (multiHComSim 3 cap).PolyBounded (Polynomial.C 2) ∧
      Probability.CloseTo
        (exec (multiHComProtocol 3 cap) (dummyAdversary 3 _ _) {0} Z3 2 z).eval
        (exec (fMultiHCom 3 cap).toProtocol (multiHComSim 3 cap) {0} Z3 2 z).eval
        (multiHComErr 3 cap {0} 2) ∧
      advantage (multiHComProtocol 3 cap) (fMultiHCom 3 cap).toProtocol
        (dummyAdversary 3 _ _) (multiHComSim 3 cap) {0} Z3 2 z ≤ multiHComErr 3 cap {0} 2 ∧
      (exec (multiHComProtocol 3 cap) (dummyAdversary 3 _ _) ∅ Z3 2 z).eval =
        (exec (fMultiHCom 3 cap).toProtocol (multiHComSim 3 cap) ∅ Z3 2 z).eval ∧
      (exec (multiHComProtocol 2 cap) (dummyAdversary 2 _ _) {0} Z2 2 z).eval =
        (exec (fMultiHCom 2 cap).toProtocol (multiHComSim 2 cap) {0} Z2 2 z).eval ∧
      EmulatesDummyWithin (multiHComProtocol 3 cap) (fMultiHCom 3 cap).toProtocol (Polynomial.C 2)
        (fun _ κ => ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      RealizesWithin (multiHComProtocol 3 cap) (fMultiHCom 3 cap) (compSimPoly (Polynomial.C 2))
        (fun _ _ κ => ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Realizes (multiHComProtocol 3 cap) (fMultiHCom 3 cap) ∧
      Realizes
        (composeFamily (multiHComHybrid 3 cap) fun e =>
          (fHCom2 (multiHComPairCap 3 cap)).toProtocol.embedPair
            (pair0 e) (pair1 e) (pair0_ne_pair1 e))
        (fMultiHCom 3 cap) := by
  have hcap : PolynomiallyBounded (fun κ : ℕ => κ + 2) := by fun_prop
  exact ⟨multiHComSim_polyBounded 3 _, closeTo_exec_multiHCom_dummy _ {0} Z3 2 z,
    advantage_multiHCom_dummy_le _ {0} Z3 2 z, eval_exec_multiHCom_dummy_eq_of_empty _ Z3 2 z,
    eval_exec_multiHCom_dummy_eq_of_le_two (by omega) _ {0} Z2 2 z,
    emulatesDummyWithin_multiHCom 3 _, realizesWithin_multiHCom 3 _, realizes_multiHCom hcap,
    realizes_multiHCom_of_hCom2 hcap (fHCom2 _).toProtocol (fHCom2_polyBounded _) (Emulates.refl _)⟩

/-- Checked honest-run completeness witnesses for `n = 3` (`κ = 1`, XOR `true`) and `n = 2`
(`κ = 0`, XOR `false`), plus duplicate-commit overwrite rejection and abort propagation on
`fMultiHCom 3`. -/
private example :
    (exec (multiHComProtocol 3 fun _ => 4) (dummyAdversary 3 _ _) ∅
        (honestMultiHComEnv 3 0 2 0 2 true false) 1 []).eval = PMF.pure true ∧
      (exec (multiHComProtocol 2 fun _ => 2) (dummyAdversary 2 _ _) ∅
        (honestMultiHComEnv 2 0 1 0 1 true true) 0 []).eval = PMF.pure true ∧
      (let s0 := MultiHComState.init 3 2
       let s1 := (s0.stepInput 0 (.commit 0 true)).2
       let s2 := (s1.stepInput 0 (.commit 0 false)).2
       let s3 := (s2.stepBackdoor (.abort 0)).2
       (s2.bank 0).bits 0 = some true ∧
         (s3.stepInput 1 (.queryCommit 0 0)).1 = some .aborted) := by
  refine ⟨eval_exec_multiHCom_honest_complete (fun _ => 4) 0 2 true false 1 []
      (by decide) (by omega) (by omega) (by omega),
    eval_exec_multiHCom_honest_complete (fun _ => 2) 0 1 true true 0 []
      (by decide) (by omega) (by omega) (by omega), ?_⟩
  simp [MultiHComState.init, MultiHComState.stepInput, MultiHComState.stepBackdoor]

/-!
### Word ports and word states for `fHCom2` and `fHComAnd`
-/

section HComWordLayer2Tests

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-- Port-decoder round-trips and `HComOutput.toAnd` embedding for `fHCom2` and `fHComAnd`. -/
private example :
    (let q2 : HCom2Backdoor := { sender := 1, cmd := .deliverOpen [0, 2] }
     let qaIn : Fin 2 × HComAndInput := (0, .proveAnd 0 1 2)
     let qaBack : HComAndBackdoor := .deliverAnd 1 2
     hcom2BackPort.queryDecoder.decode (hcom2BackPort.query q2) = q2 ∧
       hcomAndPartyPort.queryDecoder.decode (hcomAndPartyPort.query qaIn) = qaIn ∧
       hcomAndBackPort.queryDecoder.decode (hcomAndBackPort.query qaBack) = qaBack ∧
       HComOutput.toAnd (.openedLin [0, 2] true) = .openedLin [0, 2] true) := by
  refine ⟨hcom2BackPort.queryDecoder.decode_enc _, hcomAndPartyPort.queryDecoder.decode_enc _,
    hcomAndBackPort.queryDecoder.decode_enc _, rfl⟩

/-- Bidirectional `HCom2WordState` commit, delivery, cross-party query, and per-bank abort
isolation. -/
private example :
    (let s0 := HCom2WordState.init 2
     let s1 := (s0.stepInput 0 (.commit 0 true)).2
     let s2 := (s1.stepInput 1 (.commit 0 false)).2
     let s3 := (s2.stepBackdoor { sender := 0, cmd := .deliverCommit 0 }).2
     let r0 := (s3.stepInput 1 (.queryCommit 0)).1
     let r1Before := (s3.stepInput 0 (.queryCommit 0)).1
     let s4 := (s3.stepBackdoor { sender := 1, cmd := .abort }).2
     let r1After := (s4.stepInput 0 (.queryCommit 0)).1
     hcom2WordStateDecoder.decode (encHCom2WordState s3) = s3 ∧
       r0 = some (.committed 0) ∧
       r1Before = none ∧
       r1After = some .aborted ∧
       (s4.bank 0).aborted = false) := by
  refine ⟨hcom2WordStateDecoder.decode_enc _, rfl, rfl, rfl, rfl⟩

/-- Execution equivalence and strict-PPT instantiation for `fHCom2Word` and `fHComAndWord` at
linear capacity `fun κ => κ + 1`. -/
private example {AdvQ AdvR : Type}
    (A2 : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) AdvQ AdvR)
    (AAnd : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z2 : Environment 2 HComInput HComOutput AdvQ AdvR)
    (ZAnd : Environment 2 HComAndInput HComAndOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fHCom2Word (fun k => k + 1)).toProtocol A2 C Z2 κ z).eval =
        (exec (fHCom2 (fun k => k + 1)).toProtocol A2 C Z2 κ z).eval ∧
      (fHCom2Word (fun k => k + 1)).IsPPT hcomPartyPort hcom2BackPort ∧
      (exec (fHComAndWord (fun k => k + 1)).toProtocol AAnd C ZAnd κ z).eval =
        (exec (fHComAnd (fun k => k + 1)).toProtocol AAnd C ZAnd κ z).eval ∧
      (fHComAndWord (fun k => k + 1)).IsPPT hcomAndPartyPort hcomAndBackPort := by
  have hcap : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encNat := by realize_ppt
  exact ⟨eval_exec_fHCom2Word_eq _ A2 C Z2 κ z, fHCom2Word_isPPT hcap,
    eval_exec_fHComAndWord_eq _ AAnd C ZAnd κ z, fHComAndWord_isPPT hcap⟩

end HComWordLayer2Tests

/-!
### Computational strict-PPT UC emulation of `comAndProtocol`
-/

section ComAndEmulatesTests

open Cslib.Probability Turing.MultiTapeTM

/-- Non-vacuity and boundary of the statistical error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`: at `cap κ = κ`
it is `4 / 16 < 1` at `κ = 4` and `10 / 1024 < 1 / 100` at `κ = 10`, whereas `cap κ = 2 ^ κ`
(computable in polynomial time from unary `κ` to binary, but not `PolynomiallyBounded`) gives
error `1` at every `κ`. -/
private example (κ : ℕ) :
    ((4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 < 1) ∧
      ((10 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 10 < (100 : ℝ≥0)⁻¹) ∧
      ((2 ^ κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ = 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- External-`module` instantiation of `ComAnd.Realize` and `isPPT_compSim_comAndSimWord` on
`cap := fun κ => κ`, every static corruption set `C : Finset (Fin 2)`, an explicit strict-PPT
environment reading the head bit of its auxiliary word `z`, and the deterministic `pure [true]`
sampler. -/
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ
    let Z : Environment 2 HComAndInput HComAndOutput
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun _ => pure [true]
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
        (comAndProtocol cap) (fHComAnd cap).toProtocol ∧
      Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
        (comAndProtocol cap) (fHComAndWord cap).toProtocol ∧
      Computational.ConcreteEmulates (comAndRuntimeSource control) (comAndRuntimeTarget control)
        (comAndProtocol cap) (fHComAnd cap).toProtocol
        (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      (fHComAndWord cap).IsPPT hcomAndPartyPort hcomAndBackPort ∧
      (compSim (comAndSimWord cap) D).IsPPT comAndIdealNetPort comAndRealNetPort ∧
      Game.Indistinguishable
        (Computational.sampled (exec (comAndProtocol cap) D C Z))
        (Computational.sampled (exec (fHComAnd cap).toProtocol (comAndSimWord cap) C Z))
        (IsPPTOn encUnary encBits) ∧
      Computational.Close
        (exec (comAndProtocol cap) D C Z)
        (exec (fHComAnd cap).toProtocol (compSim (comAndSimWord cap) D) C Z) ∧
      advantage (comAndProtocol cap) (fHComAnd cap).toProtocol D
        (compSim (comAndSimWord cap) D) C Z 5 [true, false] ≤ (5 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 5 ∧
      Game.advantage
        (Computational.sampled (exec (comAndProtocol cap) D C Z) draw 4)
        (Computational.sampled (exec (fHComAnd cap).toProtocol
          (compSim (comAndSimWord cap) D) C Z) draw 4) ≤ (4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 := by
  intro cap Z draw D
  have hcap : ComputableInPolyTime cap encUnary encNat := ComputableInPolyTime.unary_to_binary
  have hcapPoly : PolynomiallyBounded cap := PolynomiallyBounded.id
  have hZ : Z.IsPPT hcomAndPartyPort comAndRealNetPort := by
    have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool := by
      realize_ppt
    exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hTests : (comAndSource comAndRealNetPort).Tests hcomAndPartyPort comAndRealNetPort D C Z :=
    ⟨hZ, trivial⟩
  have hdraw : IsPPTOn encUnary encBits draw := (ComputableInPolyTime.const [true]).isPPTOn
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have wD := comAndDummyWitness hcap hcapPoly
  have wC := comAnd_concreteWitness hcap comAndRealNetPort comAndSource_eligible_dummy
  have w := comAndWitness hcap hcapPoly comAndRealNetPort comAndSource_eligible_dummy
  exact ⟨comAnd_emulatesOn_admissible hcap hcapPoly control,
    comAnd_emulatesOn_fHComAndWord_admissible hcap hcapPoly control,
    comAnd_concreteEmulates hcap control,
    fHComAndWord_isPPT hcap,
    isPPT_compSim_comAndSimWord hcap (steadyAdversaryAdmissible_dummy 2 comAndRealNetPort),
    wD.close C Z hTests, w.close C Z hTests,
    by simpa [cap] using advantage_comAndWord_compSim_le cap D C Z 5 [true, false],
    wC.bound 4 (budget 4) C Z draw ⟨trivial, Nat.zero_le _, hrun 4⟩⟩

end ComAndEmulatesTests

/-! ### Computational strict-PPT UC emulation of `multiHComWordProtocol` -/

section MultiHComWordRealizeTests

open Cslib.Probability Turing.MultiTapeTM

/-- Scaling non-vacuity witness for `MultiHComWordRealize` at `n = 3`, `cap κ = κ`, every static
corruption set `C : Finset (Fin 3)`, an auxiliary-input-reading strict-PPT environment `Z`, and a
scaling strict-PPT sampler `draw κ = pure (encUnary κ)`. -/
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 3)) :
    let cap : ℕ → ℕ := fun κ => κ
    let D := dummyAdversary 3 (MultiHComRealQ 3) (MultiHComRealR 3)
    let Z : Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
        (MultiHComRealQ 3) (MultiHComRealR 3) := fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let rPort := multiHComRealNetPort 3
    let pPort := multiHComPartyPort 3
    (multiHComWordProtocol 3 cap).IsPPT pPort (multiHComCompNetPort 3) ∧
      (fMultiHComWord 3 cap).IsPPT pPort (multiHComBackPort 3) ∧
      Machine.IsPPTFamily (execMachine (fMultiHComWord 3 cap).toProtocol (multiHComSimWord 3 cap))
        WordInterface.empty (WordInterface.exec pPort rPort) ∧
      Computational.EmulatesOn pPort control (multiHComSource 3 control) (multiHComTarget 3 Q R)
        (multiHComWordProtocol 3 cap) (fMultiHComWord 3 cap).toProtocol ∧
      Computational.EmulatesOn pPort control (multiHComSource 3 control) (multiHComTarget 3 Q R)
        (multiHComWordProtocol 3 cap) (fMultiHCom 3 cap).toProtocol ∧
      Computational.ConcreteEmulates (multiHComRuntimeSource 3 control)
        (multiHComRuntimeTarget 3 control) (multiHComWordProtocol 3 cap)
        (fMultiHComWord 3 cap).toProtocol (fun _ b => b)
        (fun κ _ => ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.Close (exec (multiHComWordProtocol 3 cap) D C Z)
        (exec (fMultiHComWord 3 cap).toProtocol (multiHComSimWord 3 cap) C Z) ∧
      Computational.Close (exec (multiHComWordProtocol 3 cap) D C Z)
        (exec (fMultiHComWord 3 cap).toProtocol (compSim (multiHComSimWord 3 cap) D) C Z) ∧
      CloseTo (exec (multiHComWordProtocol 3 cap) D C Z 4 [true, false]).eval
        (exec (fMultiHComWord 3 cap).toProtocol (multiHComSimWord 3 cap) C Z 4 [true, false]).eval
        (multiHComErr 3 cap C 4) ∧
      advantage (multiHComWordProtocol 3 cap) (fMultiHComWord 3 cap).toProtocol D
        (compSim (multiHComSimWord 3 cap) D) C Z 4 [true, false] ≤ multiHComErr 3 cap C 4 ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (multiHComRuntimeSource 3 rPort).tester κ (budget κ) D C Z draw ∧
          Game.advantage (Computational.sampled (exec (multiHComWordProtocol 3 cap) D C Z) draw κ)
            (Computational.sampled (exec (fMultiHComWord 3 cap).toProtocol
              (compSim (multiHComSimWord 3 cap) D) C Z) draw κ) ≤
            ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  intro cap D Z draw rPort pPort
  have hcap : ComputableInPolyTime cap encUnary encNat := .unary_to_binary
  have hZ : Z.IsPPT pPort rPort :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hElig := multiHComSource_eligible_dummy 3
  have wC := multiHCom_concreteWitness 3 hcap rPort hElig
  exact ⟨multiHComWordProtocol_isPPT 3 hcap, fMultiHComWord_isPPT 3 hcap,
    isPPTFamily_execMachine_multiHComSimWord 3 hcap,
    multiHCom_emulatesOn_fMultiHComWord_admissible 3 hcap .id control,
    multiHCom_emulatesOn_admissible 3 hcap .id control, multiHCom_concreteEmulates 3 hcap control,
    (multiHComDummyWitness 3 hcap .id).close C Z ⟨hZ, trivial⟩,
    (multiHComWitness 3 hcap .id rPort hElig).close C Z ⟨hZ, trivial⟩,
    closeTo_exec_multiHComWord_dummy cap C Z 4 [true, false],
    advantage_multiHComWord_compSim_le cap D C Z 4 [true, false],
    ⟨budget, hpoly, fun κ => ⟨⟨trivial, Nat.zero_le _, hrun κ⟩,
      wC.bound κ (budget κ) C Z draw ⟨trivial, Nat.zero_le _, hrun κ⟩⟩⟩⟩

/-- Concrete `< 1` global error evaluation at `n = 3`, `cap κ = κ` (`12 / 32 < 1` at `κ = 4`,
`30 / 2048 < 64⁻¹` at `κ = 10`), and super-polynomial binary-encoded `cap κ = 2 ^ κ` boundary:
`multiHCom_concreteEmulates` and both endpoint `IsPPT` certificates still apply without
`PolynomiallyBounded`, while the statistical error bound stays `2⁻¹` at `C = {0}` (and `3 * 2⁻¹`
globally) for every `κ`. -/
private example (κ : ℕ) :
    let cap : ℕ → ℕ := fun k => 2 ^ k
    ((3 * 4 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 5 < 1 ∧
      ((3 * 10 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 11 < (64 : ℝ≥0)⁻¹ ∧
      (multiHComWordProtocol 3 cap).IsPPT (multiHComPartyPort 3) (multiHComCompNetPort 3) ∧
      (fMultiHComWord 3 cap).IsPPT (multiHComPartyPort 3) (multiHComBackPort 3) ∧
      Computational.ConcreteEmulates (multiHComRuntimeSource 3 (multiHComRealNetPort 3))
        (multiHComRuntimeTarget 3 (multiHComRealNetPort 3)) (multiHComWordProtocol 3 cap)
        (fMultiHComWord 3 cap).toProtocol (fun _ b => b)
        (fun k _ => ((3 * cap k : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (k + 1)) ∧
      multiHComErr 3 cap ({0} : Finset (Fin 3)) κ = (2 : ℝ≥0)⁻¹ ∧
      ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) = 3 * (2 : ℝ≥0)⁻¹ := by
  have hcap := ComputableInPolyTime.binary_two_pow
  have hpow : ((2 : ℝ≥0) ^ κ) * (2 : ℝ≥0)⁻¹ ^ κ = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hhon : ¬ (Finset.univ \ ({0} : Finset (Fin 3))).card ≤ 1 := by decide
  refine ⟨by norm_num, by norm_num, multiHComWordProtocol_isPPT 3 hcap,
    fMultiHComWord_isPPT 3 hcap, multiHCom_concreteEmulates 3 hcap (multiHComRealNetPort 3),
    ?_, ?_⟩
  · simp only [multiHComErr, hhon, ↓reduceIte, Finset.card_singleton, one_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_succ, ← mul_assoc, hpow]
  · simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_assoc]
    rw [← mul_assoc ((2 : ℝ≥0) ^ κ), hpow, one_mul]

/-- Boundary regimes for `MultiHComWordRealize`: `n = 0` (no `[NeZero 0]`), `n = 1`
(`pairCount 1 = 0`, `cap = 0`) with zero-state `RuntimeBudget` rejection, exact zero-error
simulation at `n = 2` (`C = {0}`) and `n = 3` (`C = ∅`, `{0, 1}`, `Finset.univ`), and honest-run
completeness of `multiHComWordProtocol 3 (fun _ => 4)`. -/
private example
    (Z0 : Environment 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComRealQ 0) (MultiHComRealR 0))
    (Z2 : Environment 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComRealQ 2) (MultiHComRealR 2))
    (Z3 : Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComRealQ 3) (MultiHComRealR 3)) :
    let cap0 : ℕ → ℕ := fun _ => 0
    let cap4 : ℕ → ℕ := fun _ => 4
    let D1 := dummyAdversary 1 (MultiHComRealQ 1) (MultiHComRealR 1)
    let Z1 : Environment 1 (MultiHComInput 1) (MultiHComOutput 1)
        (MultiHComRealQ 1) (MultiHComRealR 1) := fun _ z => pure (z.headD false)
    let r1 := multiHComRealNetPort 1
    let eqW (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n)) (Z : Environment n _ _ _ _) (κ : ℕ) :=
      (exec (multiHComWordProtocol n cap) (dummyAdversary n _ _) C Z κ []).eval =
        (exec (fMultiHComWord n cap).toProtocol (multiHComSimWord n cap) C Z κ []).eval
    eqW 0 cap0 ∅ Z0 0 ∧
      Computational.Witness (multiHComPartyPort 1) r1 (multiHComSource 1 r1)
        (multiHComTarget 1 (MultiHComRealQ 1) (MultiHComRealR 1))
        (multiHComWordProtocol 1 cap0) (fMultiHComWord 1 cap0).toProtocol D1
        (multiHComSimWord 1 cap0) ∧
      Computational.EmulatesOn (multiHComPartyPort 1) r1 (multiHComSource 1 r1)
        (multiHComTarget 1 (MultiHComRealQ 1) (MultiHComRealR 1))
        (multiHComWordProtocol 1 cap0) (fMultiHComWord 1 cap0).toProtocol ∧
      ¬ (multiHComRuntimeSource 1 r1).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D1 ∅ Z1 (fun _ => pure []) ∧
      eqW 2 cap4 {0} Z2 1 ∧ eqW 3 cap4 ∅ Z3 1 ∧ eqW 3 cap4 {0, 1} Z3 1 ∧
      eqW 3 cap4 Finset.univ Z3 1 ∧
      (exec (multiHComWordProtocol 3 cap4) (dummyAdversary 3 _ _) ∅
        (honestMultiHComEnv 3 0 2 0 2 true false) 1 []).eval = PMF.pure true :=
  ⟨eval_exec_multiHComWord_dummy_eq_of_err_zero _ (multiHComErr_empty 0 _ 0) Z0 [],
    multiHComDummyWitness 1 (.const 0) (.const 0),
    multiHCom_emulatesOn_fMultiHComWord_admissible 1 (.const 0) (.const 0) (multiHComRealNetPort 1),
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    eval_exec_multiHComWord_dummy_eq_of_err_zero _ (multiHComErr_of_le_two le_rfl _ {0} 1) Z2 [],
    eval_exec_multiHComWord_dummy_eq_of_err_zero _ (multiHComErr_empty 3 _ 1) Z3 [],
    eval_exec_multiHComWord_dummy_eq_of_err_zero _
      (multiHComErr_of_honest_card_le_one _ (by decide) 1) Z3 [],
    eval_exec_multiHComWord_dummy_eq_of_err_zero _ (multiHComErr_univ 3 _ 1) Z3 [],
    (eval_exec_multiHComWordProtocol_eq 3 _ _ ∅ _ 1 []).trans
      (eval_exec_multiHCom_honest_complete _ 0 2 true false 1 []
        (by decide) (by omega) (by omega) (by omega))⟩

end MultiHComWordRealizeTests

end CslibFrontierTests.Crypto.ConcreteUcHomomorphicCommitment
