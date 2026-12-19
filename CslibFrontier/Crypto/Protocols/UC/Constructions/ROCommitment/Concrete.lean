/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete bounds and parameter-regime separations for random-oracle commitment

This module specializes the random-oracle commitment protocol `roCommitProtocol`
(`CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment`) to explicit
`Cslib.Crypto.Game.IndistinguishableWithin` bounds across corruption sets, subroutine-replacement
and dynamic multi-session composition bounds, and parameter-regime lower bounds against arbitrary
simulators.

These concrete bounds and separations are original to this library; no source theorem is cited.
They live in the statistical UC model of `CslibFrontier.Crypto.Protocols.UC`: static corruptions,
pull-only ports, a local programmable random oracle `froDyadic` (not a global random oracle), and
the built-in authenticated `0 → 1` channel of `roCommitHybrid`. Budgets (`ucWithinCalls`,
`Machine.IsBounded`, `OracleComp.IsQueryBounded`) count external queries and private coin draws
while allowing unbounded local computation, so no statement here is a running-time or PPT claim.

## Main definitions

* `Cslib.Crypto.Protocols.UC.roCommitConcreteDummyError`: concrete dummy-adversary distinguishing
  error `max ((qZ - 1) / 2 ^ saltBits κ) (qZ.choose 2 / 2 ^ outBits κ)`.

## Main results

* `Cslib.Crypto.Protocols.UC.roCommit_corruptBoth_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_corruptBoth_indistinguishableWithin`: exact zero-error
  realization when both parties are corrupted (`C = {0, 1}`), without environment or adversary call
  budgets.
* `Cslib.Crypto.Protocols.UC.roCommit_honestCommitter_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_corruptCommitter_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` realization bounds for honest-committer (`0 ∉ C`),
  corrupted-committer (`C = {0}`), and general corruption sets against both the dummy adversary and
  arbitrary budgeted adversaries.
* `Cslib.Crypto.Protocols.UC.roCommitHybrid_compose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_composeDyn_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_composeDyn_indistinguishableWithin`: concrete realization
  preserved under replacing `froDyadic` inside `roCommitHybrid` and under dynamic multi-session
  composition `composeDyn`.
* `Cslib.Crypto.Protocols.UC.exists_saltGuess_not_roCommit_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.exists_equivocation_not_roCommit_indistinguishableWithin`:
  parameter-regime hiding (`C = {1}`, `3` calls) and binding (`C = {0}`, `6` calls) lower bounds
  holding against arbitrary simulators `S`. The ideal-world halves reuse pre-open hiding
  `runFrom_fcom_committed` and post-commit binding `runFrom_execMachine_fcom_locked` of `fcom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Pointwise per-activation call budgets -/

/-- Pointwise per-activation call budget of `roCommitHybrid`: every activation makes at most `2`
calls. -/
private theorem roCommitHybrid_isBounded (saltBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (roCommitHybrid saltBits κ C).IsBounded 2 := by
  simpa only [Polynomial.eval_ofNat] using roCommitHybrid_polyBounded saltBits κ C

/-- Pointwise per-activation call budget of `roCommitSim`: every activation of the simulator makes
at most `3` calls. -/
private theorem roCommitSim_isBounded (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (roCommitSim saltBits outBits κ C).IsBounded 3 := by
  simpa only [Polynomial.eval_ofNat] using roCommitSim_polyBounded saltBits outBits κ C

/-- Pointwise per-activation call budget of `roCommitProtocol`: every activation makes at most `7`
calls. -/
private theorem roCommitProtocol_isBounded (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (roCommitProtocol saltBits outBits κ C).IsBounded 7 := by
  simpa only [Polynomial.eval_ofNat] using roCommitProtocol_polyBounded saltBits outBits κ C

/-! ### Concrete realization bounds -/

/-- Concrete dummy-adversary distinguishing error for `roCommitProtocol saltBits outBits` at
security parameter `κ` when the environment makes at most `qZ` oracle/coin calls. -/
@[expose] noncomputable def roCommitConcreteDummyError (saltBits outBits : ℕ → ℕ)
    (κ qZ : ℕ) : ℝ≥0 :=
  max (((qZ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ)
    ((qZ.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ)

/-- Exact zero-error dummy-adversary realization when both parties are corrupted (`C = {0, 1}`),
for arbitrary `{Resource : Type*}` without any environment call budget. -/
theorem roCommit_corruptBoth_dummy_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop)
    (hC : ∀ κ r test, Within κ r test → test.corrupted = {0, 1}) :
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
      (ucGame fcom.toProtocol (roCommitSim saltBits outBits)) Within 0 := by
  intro κ r test htest
  change advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
    (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) test.corrupted test.env κ test.aux ≤ 0
  rw [hC κ r test htest, advantage, eval_exec_roCommit_corruptBoth, Game.advantage_self]

/-- Exact zero-error realization against any adversary `A` when both parties are corrupted
(`C = {0, 1}`), without call budgets on `A` or the environment. -/
theorem roCommit_corruptBoth_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput AdvQ AdvR → Prop)
    (hC : ∀ κ r test, Within κ r test → test.corrupted = {0, 1}) :
    Game.IndistinguishableWithin (ucGame (roCommitProtocol saltBits outBits) A)
      (ucGame fcom.toProtocol (compSim (roCommitSim saltBits outBits) A)) Within 0 :=
  compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A
    (fun κ r test htest => hC κ r test htest)
    (roCommit_corruptBoth_dummy_indistinguishableWithin saltBits outBits
      (fun _ _ test => test.corrupted = {0, 1}) (fun _ _ _ h => h))

private def constEnv {n : ℕ} {In Out AdvQ AdvR : Type} (test : UCTest n In Out AdvQ AdvR)
    (κ : ℕ) : Environment n In Out AdvQ AdvR :=
  fun _ _ => test.env κ test.aux

private theorem constEnv_polyBounded {n : ℕ} {In Out AdvQ AdvR : Type}
    {test : UCTest n In Out AdvQ AdvR} {κ qZ : ℕ}
    (hZ : ucWithinCalls κ qZ test) : (constEnv test κ).PolyBounded (Polynomial.C qZ) := by
  intro _ _
  rw [Polynomial.eval_C]
  exact hZ

/-- Concrete dummy-adversary realization when the committer is honest (`0 ∉ C`), for any
`{Resource : Type*}` and environment call budget `qZ κ r`. -/
theorem roCommit_honestCommitter_dummy_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∉ test.corrupted ∧ ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
      (ucGame fcom.toProtocol (roCommitSim saltBits outBits)) Within
      (fun κ r => ((qZ κ r - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ) := by
  intro κ r test htest
  rcases hW κ r test htest with ⟨h0, hZ⟩
  change advantage (roCommitProtocol saltBits outBits) fcom.toProtocol (dummyAdversary 2 _ _)
    (roCommitSim saltBits outBits) test.corrupted (constEnv test κ) κ test.aux ≤
    ((qZ κ r - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ
  have h := advantage_roCommit_honestCommitter saltBits outBits h0
    (constEnv_polyBounded hZ) κ test.aux
  rwa [Polynomial.eval_C] at h

/-- Concrete dummy-adversary realization when only the committer is corrupted (`C = {0}`), for any
`{Resource : Type*}` and environment call budget `qZ κ r`. -/
theorem roCommit_corruptCommitter_dummy_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test →
      test.corrupted = {0} ∧ ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
      (ucGame fcom.toProtocol (roCommitSim saltBits outBits)) Within
      (fun κ r => ((qZ κ r).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ) := by
  intro κ r test htest
  rcases hW κ r test htest with ⟨hC0, hZ⟩
  change advantage (roCommitProtocol saltBits outBits) fcom.toProtocol (dummyAdversary 2 _ _)
    (roCommitSim saltBits outBits) test.corrupted (constEnv test κ) κ test.aux ≤
    ((qZ κ r).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ
  rw [hC0]
  have h := advantage_roCommit_corruptCommitter saltBits outBits
    (constEnv_polyBounded hZ) κ test.aux
  rwa [Polynomial.eval_C] at h

private theorem roCommitDummyError_C (saltBits outBits : ℕ → ℕ) (κ qZ : ℕ) :
    roCommitDummyError saltBits outBits (Polynomial.C qZ) κ =
      roCommitConcreteDummyError saltBits outBits κ qZ := by
  simp only [roCommitDummyError, roCommitConcreteDummyError, Polynomial.eval_C]

/-- Concrete dummy-adversary realization for all static corruption sets `C : Finset (Fin 2)` and
arbitrary `{Resource : Type*}`. -/
theorem roCommit_dummy_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
      (ucGame fcom.toProtocol (roCommitSim saltBits outBits)) Within
      (fun κ r => roCommitConcreteDummyError saltBits outBits κ (qZ κ r)) := by
  intro κ r test htest
  change advantage (roCommitProtocol saltBits outBits) fcom.toProtocol (dummyAdversary 2 _ _)
    (roCommitSim saltBits outBits) test.corrupted (constEnv test κ) κ test.aux ≤
    roCommitConcreteDummyError saltBits outBits κ (qZ κ r)
  rw [← roCommitDummyError_C]
  exact advantage_roCommitSim_le saltBits outBits test.corrupted
    (constEnv_polyBounded (hW κ r test htest)) κ test.aux

/-- Concrete realization against an arbitrary adversary `A` with per-activation call budget `qA`,
over arbitrary `{Resource : Type*}`. -/
theorem roCommit_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput AdvQ AdvR → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucGame (roCommitProtocol saltBits outBits) A)
      (ucGame fcom.toProtocol (compSim (roCommitSim saltBits outBits) A)) Within
      (fun κ r => roCommitConcreteDummyError saltBits outBits κ
        (ucAbsorbBound (qZ κ r) (qA κ))) :=
  (compSim_indistinguishableWithin_of_dummy (roCommit_dummy_indistinguishableWithin saltBits
    outBits ucWithinCalls (fun _ q => q) (fun _ _ _ h => h)) A hA).of_within qZ hW

/-! ### Subroutine replacement and dynamic multi-session composition -/

/-- Subroutine-replacement realization: replacing `froDyadic` inside `roCommitHybrid saltBits` by
any concrete realization `π_ro` yields a concrete realization of `fcom`. -/
theorem roCommitHybrid_compose_dummy_indistinguishableWithin {NQ NR : Type} {Resource : Type*}
    (saltBits outBits : ℕ → ℕ) (π_ro : Protocol 2 ROCommitQuery ℕ NQ NR)
    (S_ro : Adversary 2 (RoutedNetQ 2 ROCommitQuery NQ) (RoutedNetR ℕ NR)
      (RoutedNetQ 2 ROCommitQuery ROCommitQuery) (RoutedNetR ℕ ℕ))
    (qS_ro : ℕ → ℕ) (hS_ro : ∀ κ C, (S_ro κ C).IsBounded (qS_ro κ)) (ε_ro : ℕ → ℕ → ℝ≥0)
    (h_ro : Game.IndistinguishableWithin (ucDummyGame π_ro)
      (ucGame (froDyadic 2 ROCommitQuery outBits).toProtocol S_ro) ucWithinCalls ε_ro)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (ROCommitNetQ ⊕ RoutedNetQ 2 ROCommitQuery NQ))
      (RoutedNetR CommitmentOutput (ROCommitNetR ⊕ RoutedNetR ℕ NR)) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucDummyGame (compose (roCommitHybrid saltBits) π_ro))
      (ucGame fcom.toProtocol (compSim (roCommitSim saltBits outBits) (hybridSim S_ro))) Within
      (fun κ r => ε_ro κ (ucAbsorbBound (qZ κ r) 2) +
        roCommitConcreteDummyError saltBits outBits κ (ucAbsorbBound (qZ κ r) (qS_ro κ + 1))) := by
  have h1 := compose_dummy_indistinguishableWithin (roCommitHybrid_isBounded saltBits) h_ro
  have h2 := roCommit_indistinguishableWithin saltBits outBits (hybridSim S_ro)
    (fun κ => qS_ro κ + 1) (fun κ C => hybridSim_isBounded_at (hS_ro κ C)) ucWithinCalls
    (fun _ q => q) (fun _ _ _ h => h)
  exact (h1.trans h2).of_within qZ hW

/-- Concrete dummy-adversary realization under dynamic multi-session composition `composeDyn`. -/
theorem roCommit_composeDyn_dummy_indistinguishableWithin {SID : Type} [DecidableEq SID]
    {In Out NetQ NetR : Type} {Resource : Type*} (saltBits outBits : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR CommitmentInput CommitmentOutput)
    (qρ : ℕ → ℕ) (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (Within : ℕ → Resource → UCTest 2 In Out
      (RoutedNetQ 2 In (DynNetQ SID NetQ (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR)) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (roCommitProtocol saltBits outBits)))
      (ucGame (composeDyn ρ fcom.toProtocol) (dynHybridSim (roCommitSim saltBits outBits)))
      Within fun κ r =>
        ((ucAbsorbBound (qZ κ r) (qρ κ) + 1 : ℕ) : ℝ≥0) *
          roCommitConcreteDummyError saltBits outBits κ
            (dynSessionHopBound (ucAbsorbBound (qZ κ r) (qρ κ)) 7 0 3) :=
  (indistinguishableWithin_composeDyn_dummy hρ (roCommitProtocol_isBounded saltBits outBits)
    (fun κ C => fcom_isBounded κ C) (roCommitSim_isBounded saltBits outBits)
    (roCommit_dummy_indistinguishableWithin saltBits outBits ucWithinCalls
      (fun _ q => q) (fun _ _ _ h => h))).of_within qZ hW

/-- Concrete realization against an arbitrary adversary `A` under dynamic multi-session
composition `composeDyn`. -/
theorem roCommit_composeDyn_indistinguishableWithin {SID : Type} [DecidableEq SID]
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*} (saltBits outBits : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR CommitmentInput CommitmentOutput)
    (qρ : ℕ → ℕ) (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (A : ExecAdversary 2 In Out
      (DynNetQ SID NetQ (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ))
      (NetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin
      (ucGame (composeDyn ρ (roCommitProtocol saltBits outBits)) A)
      (ucGame (composeDyn ρ fcom.toProtocol)
        (compSim (dynHybridSim (roCommitSim saltBits outBits)) A))
      Within fun κ r =>
        let b := ucAbsorbBound (ucAbsorbBound (qZ κ r) (qA κ)) (qρ κ)
        ((b + 1 : ℕ) : ℝ≥0) *
          roCommitConcreteDummyError saltBits outBits κ (dynSessionHopBound b 7 0 3) :=
  (indistinguishableWithin_composeDyn A hρ (roCommitProtocol_isBounded saltBits outBits)
    (fun κ C => fcom_isBounded κ C) (roCommitSim_isBounded saltBits outBits) hA
    (roCommit_dummy_indistinguishableWithin saltBits outBits ucWithinCalls
      (fun _ q => q) (fun _ _ _ h => h))).of_within qZ hW

/-! ### Parameter-regime lower bounds against arbitrary simulators -/

open scoped ENNReal

/-- Two independent draws of `dyadicSample bits κ` coincide with probability
`(2 ^ bits κ)⁻¹`. -/
private theorem eval_bind_dyadicSample_decide_eq (bits : ℕ → ℕ) (κ : ℕ) :
    ((dyadicSample bits κ).eval.bind fun h =>
      (dyadicSample bits κ).eval.bind fun v => PMF.pure (decide (v = h))) true =
      ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
  rw [PMF.bind_apply]
  refine Probability.PMF.tsum_mul_eq_const_of_support _ fun h hh => ?_
  rw [Probability.PMF.bind_pure_decide_eq_apply_true', eval_dyadicSample_apply, ite_eq_left]
  by_contra hn
  exact (PMF.mem_support_iff _ _).mp hh (by rw [eval_dyadicSample_apply, ite_eq_right hn])

private theorem isQueryBounded_roExec_query
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := ROExecSpec) q) 1 :=
  OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)

/-- State `(sA, sF)` of the ideal execution of `fcom` against simulator `S`. -/
private def idealSt (S : ROCommitSim) (κ : ℕ) (C : Finset (Fin 2)) (sA : (S κ C).State)
    (sF : CommitmentState) : (execMachine fcom.toProtocol S κ C).State := (sA, sF)

private abbrev RealState : Type :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × RandomOracleState ROCommitQuery ℕ

/-- Output law of a program run against the real `roCommitProtocol` execution from state `st`. -/
private noncomputable def realRun (saltBits outBits : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    {α : Type} (prog : ProbOracleComp ROExecSpec α) (st : RealState) : PMF α :=
  (ProbOracleComp.runWith (fun q (st : RealState) => Machine.closeEval
    (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle q).run st)) prog st).map
    Prod.fst

private theorem eval_exec_real_eq_realRun (saltBits outBits : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)) (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ z).eval =
      realRun saltBits outBits C κ (Z κ z) ((.idle, .waiting), { secParam := κ, cache := [] }) := by
  rw [exec_dummyAdversary]
  exact SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init saltBits outBits κ C) _

/-- One real activation followed by a continuation: the law of the activation, then the run of
the continuation from the state it reached. -/
private theorem realRun_query_bind {saltBits outBits : ℕ → ℕ} {C : Finset (Fin 2)} {κ : ℕ}
    {α : Type} {q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ}
    {k : ROExecSpec q → ProbOracleComp ROExecSpec α} {st : RealState}
    {d : PMF (ROExecSpec q × RealState)}
    (hd : Machine.closeEval
      (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle q).run st) = d) :
    realRun saltBits outBits C κ (ProbOracleComp.query q >>= k) st =
      d.bind fun p => realRun saltBits outBits C κ (k p.1) p.2 := by
  subst hd
  rw [realRun, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
  rfl

/-! #### Hiding: salt guessing with corrupted receiver (`C = {1}`) -/

private def saltGuessOut : RoutedNetR CommitmentOutput ROCommitFullNetR →
    RoutedNetR CommitmentOutput ROCommitFullNetR → Bool
  | .inr (.inl (.commitMsg (some h))), .inr (.inr (.inl (some v))) => decide (v = h)
  | _, _ => false

/-- Honest committer `0` commits to `b`; the environment reads the digest and lets corrupted
receiver `1` query the oracle at `(true, 0)`, accepting when the answer equals the digest. -/
private def roSaltGuessEnv (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  fun _ _ => do
    let _ ← queryParty 0 (ValComInput.commit b)
    let rc ← queryAdv (.inr (.inl PlainNetQ.readCommit))
    let ro ← queryAdv (.inr (.inr (.inl (1, (true, 0)))))
    pure (saltGuessOut rc ro)

private theorem roSaltGuessEnv_isQueryBounded (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (roSaltGuessEnv b κ z) 3 :=
  (isQueryBounded_roExec_query _).bind (m := 2) fun _ =>
    (isQueryBounded_roExec_query _).bind (m := 1) fun _ =>
      (isQueryBounded_roExec_query _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem eval_exec_roSaltGuessEnv_real (saltBits outBits : ℕ → ℕ) (b : Bool) (κ : ℕ)
    (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {1}
      (roSaltGuessEnv b) κ z).eval =
      (dyadicSample saltBits κ).eval.bind fun salt =>
        (dyadicSample outBits κ).eval.bind fun h =>
          if b && decide (salt = 0) then PMF.pure true
          else (dyadicSample outBits κ).eval.bind fun v => PMF.pure (decide (v = h)) := by
  rw [eval_exec_real_eq_realRun, roSaltGuessEnv]
  erw [realRun_query_bind
    (closeEval_real_inl_commit saltBits outBits κ {1} (by decide) b .waiting _ rfl),
    _root_.PMF.bind_bind]
  refine congrArg _ (funext fun salt => ?_)
  erw [memoize_nil, PMF.map_bind, _root_.PMF.bind_bind]
  refine congrArg _ (funext fun h => ?_)
  erw [PMF.pure_map, PMF.pure_bind]
  dsimp only
  erw [realRun_query_bind (closeEval_real_plainNet_pure saltBits outBits κ {1} .readCommit
    (.committed h (b, salt), .waiting) (.committed h (b, salt), .waiting)
    { secParam := κ, cache := [((b, salt), h)] } (.commitMsg (some h))
    (by simp [roCommitHybrid, StateT.run])), PMF.pure_bind,
    realRun_query_bind (closeEval_real_roParty saltBits outBits κ {1} 1 (true, 0) _ _)]
  simp only [Finset.mem_singleton, ↓reduceIte]
  by_cases hbs : b && decide (salt = 0)
  · obtain ⟨rfl, rfl⟩ : b = true ∧ salt = 0 := by simpa using hbs
    erw [memoize_of_some _ _ _ h (by simp), PMF.pure_map, PMF.pure_bind]
    simp [realRun, saltGuessOut]
  · have hne : ((true, 0) == ((b, salt) : ROCommitQuery)) = false :=
      beq_false_of_ne fun heq => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp at hbs
    have hmiss : memoize (fun _ => (dyadicSample outBits κ).eval) ((true, 0) : ROCommitQuery)
        [((b, salt), h)] = (dyadicSample outBits κ).eval.bind fun v =>
          PMF.pure (v, [((true, 0), v), ((b, salt), h)]) :=
      memoize_of_none _ _ _ (by unfold List.lookup; rw [hne]; rfl)
    erw [hmiss, PMF.map_bind, _root_.PMF.bind_bind]
    simp only [hbs, Bool.false_eq_true, ↓reduceIte]
    refine congrArg _ (funext fun v => ?_)
    erw [PMF.pure_map, PMF.pure_bind]
    simp [realRun, saltGuessOut]

/-- Ideal world, `C = {1}`: by pre-open hiding of `fcom` (`runFrom_fcom_committed`), the
simulator's view after the commitment does not depend on the committed bit. -/
private theorem exec_roSaltGuessEnv_ideal_eq (S : ROCommitSim) (κ : ℕ) (z : List Bool) :
    exec fcom.toProtocol S {1} (roSaltGuessEnv false) κ z =
      exec fcom.toProtocol S {1} (roSaltGuessEnv true) κ z := by
  have hinit : (execMachine fcom.toProtocol S κ {1}).init =
      (fun sA => idealSt S κ {1} sA .idle) <$> (S κ {1}).init := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, fcom,
      fcomVal, IdealFunctionality.toProtocol, idealSt, pure_bind, bind_pure_comp]
  have hadv (b rd : Bool) (q) (sA : (S κ {1}).State) :
      ((execMachine fcom.toProtocol S κ {1}).handle (.inr q)).run
        (idealSt S κ {1} sA (.committed b rd)) =
        (fun x => (x.1.1, idealSt S κ {1} x.1.2 (.committed b x.2))) <$>
          fcomCommittedView.runFrom (((S κ {1}).handle q).run sA) rd := by
    rw [execMachine_handle_inr, idealSt, runFrom_fcom_committed κ b, Functor.map_map]
    rfl
  simp only [exec, Machine.run, Machine.link, hinit, roSaltGuessEnv, Machine.closeProgram_bind]
  rw [Machine.closeProgram_sample]
  simp only [bind_map_left, Machine.runFrom_bind, Machine.runFrom_query, map_bind]
  refine bind_congr fun sA => ?_
  have hcommit (b : Bool) :
      ((execMachine fcom.toProtocol S κ {1}).handle (.inl (0, .commit b))).run
        (idealSt S κ {1} sA .idle) = pure (none, idealSt S κ {1} sA (.committed b false)) := rfl
  simp only [hcommit, hadv, pure_bind, bind_map_left, Machine.runFrom_pure, map_pure]
  refine congrArg _ (bind_congr fun x => ?_)
  erw [hadv, hadv]
  simp only [bind_map_left]

/-- Hiding lower bound against `C = {1}` (`0 ∉ C`): there exist `3`-call environments
`env₀, env₁` that no simulator `S` can simulate within error strictly below
`((2 : ℝ≥0) ^ saltBits κ)⁻¹ * (1 - ((2 : ℝ≥0) ^ outBits κ)⁻¹) / 2`. -/
theorem exists_saltGuess_not_roCommit_indistinguishableWithin :
    ∃ env₀ env₁ : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR),
      (∀ κ z, OracleComp.IsQueryBounded (env₀ κ z) 3) ∧
      (∀ κ z, OracleComp.IsQueryBounded (env₁ κ z) 3) ∧
      ∀ (saltBits outBits : ℕ → ℕ) (κ : ℕ) (z : List Bool)
        {Resource : Type*} {Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
          (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
          (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop}
        {r : Resource} {ε : ℕ → Resource → NNReal},
        Within κ r ⟨{1}, env₀, z⟩ →
        Within κ r ⟨{1}, env₁, z⟩ →
        (2 : ℝ≥0) * ε κ r <
          ((2 : ℝ≥0) ^ saltBits κ)⁻¹ * (1 - ((2 : ℝ≥0) ^ outBits κ)⁻¹) →
        ∀ S : ExecAdversary 2 CommitmentInput CommitmentOutput
            CommitmentBackdoor (Option CommitmentOutput)
            (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
            (RoutedNetR CommitmentOutput ROCommitFullNetR),
          ¬ Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
              (ucGame fcom.toProtocol S) Within ε := by
  refine ⟨_, _, roSaltGuessEnv_isQueryBounded false, roSaltGuessEnv_isQueryBounded true, ?_⟩
  intro saltBits outBits κ z Resource Within r ε hW0 hW1 hEps S hInd
  let pS : ℝ≥0 := ((2 : ℝ≥0) ^ saltBits κ)⁻¹
  let pO : ℝ≥0 := ((2 : ℝ≥0) ^ outBits κ)⁻¹
  have hPO : ((dyadicSample outBits κ).eval.bind fun h => (dyadicSample outBits κ).eval.bind
      fun v => PMF.pure (decide (v = h))) true = (pO : ℝ≥0∞) := by
    rw [eval_bind_dyadicSample_decide_eq]
    simp [pO]
  have hFalse : (ucDummyGame (roCommitProtocol saltBits outBits)
      ⟨{1}, roSaltGuessEnv false, z⟩ κ).succProbability = pO := by
    simp only [Game.succProbability, ucDummyGame, ucGame]
    rw [eval_exec_roSaltGuessEnv_real]
    simp [PMF.bind_const, hPO]
  have hTrue : (ucDummyGame (roCommitProtocol saltBits outBits)
      ⟨{1}, roSaltGuessEnv true, z⟩ κ).succProbability = pS + (1 - pS) * pO := by
    simp only [Game.succProbability, ucDummyGame, ucGame]
    rw [eval_exec_roSaltGuessEnv_real, PMF.bind_apply]
    simp only [Bool.true_and, decide_eq_true_eq]
    rw [tsum_eq_add_tsum_ite (0 : ℕ)]
    have h0 : (dyadicSample saltBits κ).eval 0 = (pS : ℝ≥0∞) := by
      simp [pS, eval_dyadicSample_apply, Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)]
    have hRest : (∑' s, @ite ℝ≥0∞ (s = 0) (Classical.propDecidable _) 0
        ((dyadicSample saltBits κ).eval s)) = ((1 - pS : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_sub, ENNReal.coe_one]
      exact ENNReal.eq_sub_of_add_eq' ENNReal.coe_ne_top (by
        simpa [h0, add_comm] using (tsum_eq_add_tsum_ite (0 : ℕ)
          (f := (dyadicSample saltBits κ).eval)).symm.trans (dyadicSample saltBits κ).eval.tsum_coe)
    rw [h0, show (∑' s, @ite ℝ≥0∞ (s = 0) (Classical.propDecidable _) 0
        ((dyadicSample saltBits κ).eval s * ((dyadicSample outBits κ).eval.bind fun h =>
          if s = 0 then PMF.pure true else
            (dyadicSample outBits κ).eval.bind fun v => PMF.pure (decide (v = h))) true)) =
        ((1 - pS : ℝ≥0) : ℝ≥0∞) * pO from by
      rw [← hRest, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun s => by by_cases hs : s = 0 <;> simp [hs, hPO]]
    simp only [PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one]
    rw [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.toNNReal_coe]
  have hIdEq : (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv false, z⟩ κ).succProbability =
      (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv true, z⟩ κ).succProbability := by
    simp only [ucGame, Game.succProbability, exec_roSaltGuessEnv_ideal_eq]
  have hMid : ε κ r + ε κ r <
      (ucDummyGame (roCommitProtocol saltBits outBits) ⟨{1}, roSaltGuessEnv false, z⟩ κ).advantage
        (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv false, z⟩ κ) +
      (ucDummyGame (roCommitProtocol saltBits outBits) ⟨{1}, roSaltGuessEnv true, z⟩ κ).advantage
        (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv true, z⟩ κ) := by
    have hP1 (n) : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))
    have hEpsR : (2 : ℝ) * ε κ r < (pS : ℝ) * (1 - pO) := by
      simpa [pS, pO, NNReal.coe_sub (hP1 _)] using NNReal.coe_lt_coe.mpr hEps
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, Game.coe_advantage,
      Game.coe_advantage, hFalse, hTrue, hIdEq, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub (hP1 _), NNReal.coe_one]
    let idP : ℝ := (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv true, z⟩ κ).succProbability
    linarith [hEpsR, le_abs_self ((pS : ℝ) + (1 - pS) * pO - idP),
      abs_sub_comm (pO : ℝ) idP ▸ le_abs_self (idP - pO)]
  exact not_lt_of_ge (add_le_add (hInd κ r ⟨{1}, roSaltGuessEnv false, z⟩ hW0)
    (hInd κ r ⟨{1}, roSaltGuessEnv true, z⟩ hW1)) hMid

/-! #### Binding: equivocation with corrupted committer (`C = {0}`) -/

/-- Corrupted committer `0` queries the oracle at `(false, 0)` and `(true, 0)`. -/
private def roCollPrefix : ProbOracleComp ROExecSpec (ℕ × ℕ) := do
  let r₀ ← queryAdv (.inr (.inr (.inl (0, (false, 0)))))
  let r₁ ← queryAdv (.inr (.inr (.inl (0, (true, 0)))))
  match r₀, r₁ with
  | Sum.inr (Sum.inr (Sum.inl (some h₀))), Sum.inr (Sum.inr (Sum.inl (some h₁))) => pure (h₀, h₁)
  | _, _ => pure (0, 1)

/-- Poll honest receiver `1`; once it reports the receipt, deliver the opening `(b, 0)` and accept
when the receiver then outputs `b`. -/
private def roBindTail (b : Bool) : ProbOracleComp ROExecSpec Bool := do
  let r₁ ← queryParty 1 ValComInput.query
  if r₁ = some ValComOutput.receipt then
    let _ ← queryAdv (.inr (.inl (PlainNetQ.deliverOpen (b, 0))))
    let r₂ ← queryParty 1 ValComInput.query
    pure (decide (r₂ = some (ValComOutput.opened b)))
  else pure false

/-- On an oracle collision `h₀ = h₁` the environment delivers the digest and tries to open it to
`b`; otherwise it outputs `b`. -/
private def roBindEquivocEnv (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  fun _ _ => do
    let p ← roCollPrefix
    if p.1 = p.2 then
      let _ ← queryAdv (.inr (.inl (PlainNetQ.deliverCommit p.1)))
      roBindTail b
    else pure b

private theorem roBindEquivocEnv_isQueryBounded (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (roBindEquivocEnv b κ z) 6 := by
  have hq := isQueryBounded_roExec_query
  have hPre : OracleComp.IsQueryBounded roCollPrefix 2 :=
    (hq _).bind (m := 1) fun r₀ => (hq _).bind (m := 0) fun r₁ => by
      split <;> exact OracleComp.IsCostBounded.pure _ 0
  have hTail : OracleComp.IsQueryBounded (roBindTail b) 3 :=
    (hq _).bind (m := 2) fun r₁ => by
      split_ifs
      · exact (hq _).bind (m := 1) fun _ => (hq _).bind (m := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  refine hPre.bind (m := 4) fun p => ?_
  split_ifs
  · exact (hq _).bind (m := 3) fun _ => hTail
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- Real world, `C = {0}`: the two oracle answers are independent uniform digests; on a collision
the delivered digest opens to either bit, so `roBindEquivocEnv b` accepts unless `b = false` and
there is no collision. -/
private theorem eval_exec_roBindEquivocEnv_real (saltBits outBits : ℕ → ℕ) (b : Bool) (κ : ℕ)
    (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0}
      (roBindEquivocEnv b) κ z).eval =
      (dyadicSample outBits κ).eval.bind fun h₀ =>
        (dyadicSample outBits κ).eval.bind fun h₁ => PMF.pure (b || decide (h₁ = h₀)) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  rw [eval_exec_real_eq_realRun, roBindEquivocEnv, roCollPrefix]
  simp only [bind_assoc]
  erw [realRun_query_bind (closeEval_real_roParty saltBits outBits κ {0} 0 (false, 0) _ _)]
  simp only [h0, ↓reduceIte]
  erw [memoize_nil, PMF.map_bind, _root_.PMF.bind_bind]
  refine congrArg _ (funext fun h₀ => ?_)
  erw [PMF.pure_map, PMF.pure_bind,
    realRun_query_bind (closeEval_real_roParty saltBits outBits κ {0} 0 (true, 0) _ _)]
  simp only [h0, ↓reduceIte]
  erw [memoize_of_none _ _ _ rfl, PMF.map_bind, _root_.PMF.bind_bind]
  refine congrArg _ (funext fun h₁ => ?_)
  erw [PMF.pure_map, PMF.pure_bind]
  simp only [pure_bind]
  by_cases hh : h₀ = h₁
  · subst hh
    simp only [↓reduceIte, decide_true, Bool.or_true]
    erw [realRun_query_bind (closeEval_real_plainNet_pure saltBits outBits κ {0}
      (.deliverCommit h₀) (.idle, .waiting) (.idle, .committed h₀) _ .ack
      (by simp [roCommitHybrid, h0, StateT.run])), PMF.pure_bind]
    unfold roBindTail
    erw [realRun_query_bind (closeEval_real_inl_pure saltBits outBits κ {0} h1 .query
      (.idle, .committed h₀) (.idle, .committed h₀) _ (some .receipt)
      (by simp [roCommitHybrid, h1, StateT.run])), PMF.pure_bind]
    simp only [↓reduceIte]
    erw [realRun_query_bind (closeEval_real_deliverOpen_query saltBits outBits κ {0} h1 .idle h₀
      (b, 0) _ rfl (Or.inl h0)), memoize_of_some _ _ _ h₀ (by cases b <;> rfl), PMF.pure_map,
      PMF.pure_bind]
    dsimp only
    simp only [↓reduceIte]
    erw [realRun_query_bind (closeEval_real_inl_pure saltBits outBits κ {0} h1 .query
      (.idle, .opened b) (.idle, .opened b) _ (some (.opened b))
      (by simp [roCommitHybrid, h1, StateT.run])), PMF.pure_bind]
    simp [realRun]
  · simp [hh, Ne.symm hh, realRun]

private theorem bind_apply_true_add_le_one {α : Type} (μ : PMF α) {f g : α → PMF Bool}
    (h : ∀ a, f a true + g a true ≤ 1) : (μ.bind f) true + (μ.bind g) true ≤ 1 := by
  rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine (tsum_le_tsum fun a => ?_).trans_eq μ.tsum_coe
  rw [← mul_add]
  exact mul_le_of_le_one_right' (h a)

private theorem runFrom_bind_add_le_one {ι : Type} {E : ι → Type} {α : Type}
    (M : Machine OracleSpec.empty E) (p : ProbOracleComp E α) (k₀ k₁ : α → ProbOracleComp E Bool)
    (s : M.State) (h : ∀ x : α × M.State,
      (Machine.closeEval (M.runFrom (k₀ x.1) x.2)).map Prod.fst true +
        (Machine.closeEval (M.runFrom (k₁ x.1) x.2)).map Prod.fst true ≤ 1) :
    (Machine.closeEval (M.runFrom (p >>= k₀) s)).map Prod.fst true +
      (Machine.closeEval (M.runFrom (p >>= k₁) s)).map Prod.fst true ≤ 1 := by
  simp only [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
  exact bind_apply_true_add_le_one _ h

/-- Ideal world, `C = {0}`: once receiver `1` reports the receipt, `fcom` is locked to one bit
`bStar` (`runFrom_execMachine_fcom_locked`), so `roBindTail (!bStar)` never accepts. -/
private theorem roBindTail_ideal_add_le_one (S : ROCommitSim) (κ : ℕ)
    (s : (execMachine fcom.toProtocol S κ {0}).State) :
    (Machine.closeEval ((execMachine fcom.toProtocol S κ {0}).runFrom (roBindTail false) s)).map
        Prod.fst true +
      (Machine.closeEval ((execMachine fcom.toProtocol S κ {0}).runFrom (roBindTail true) s)).map
        Prod.fst true ≤ 1 := by
  obtain ⟨sA, sF, rfl⟩ : ∃ sA sF, s = idealSt S κ {0} sA sF := ⟨s.1, s.2, rfl⟩
  rcases sF with _ | ⟨bStar, ph⟩
  · have hq : ((execMachine fcom.toProtocol S κ {0}).handle (.inl (1, .query))).run
        (idealSt S κ {0} sA .idle) = pure (none, idealSt S κ {0} sA .idle) := rfl
    simp [roBindTail, hq]
  · have hq (x : ((liftAdversary (S κ {0})).comp (corruptRouter {0} (fcomLocked bStar))).State) :
        ((((liftAdversary (S κ {0})).comp (corruptRouter {0} (fcomLocked bStar))).handle
          (.inl (1, .query))).run x = pure (fcomLockedReply bStar x.2, x)) := by
      rcases x with ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> rfl
    have hlock (b : Bool) :
        (Machine.closeEval ((execMachine fcom.toProtocol S κ {0}).runFrom (roBindTail b)
          (idealSt S κ {0} sA (.active bStar ph)))).map Prod.fst =
        (Machine.closeEval (((liftAdversary (S κ {0})).comp
          (corruptRouter {0} (fcomLocked bStar))).runFrom (roBindTail b) (sA, ph))).map
          Prod.fst := by
      rw [idealSt, runFrom_execMachine_fcom_locked]
      erw [Machine.closeEval_map, PMF.map_comp]
      rfl
    have hnot : (Machine.closeEval (((liftAdversary (S κ {0})).comp
        (corruptRouter {0} (fcomLocked bStar))).runFrom (roBindTail (!bStar)) (sA, ph))).map
        Prod.fst = PMF.pure false := by
      unfold roBindTail
      erw [Machine.runFrom_bind, Machine.runFrom_query, hq, pure_bind]
      dsimp only
      split_ifs
      · erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
        refine (congrArg _ (funext fun y => ?_)).trans (PMF.bind_const _ _)
        erw [Machine.runFrom_bind, Machine.runFrom_query, hq, pure_bind, Machine.runFrom_pure,
          Machine.closeEval_pure, PMF.pure_map]
        unfold fcomLockedReply
        split_ifs <;> cases bStar <;> simp
      · erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rw [hlock, hlock]
    cases bStar <;> simp only [Bool.not_false, Bool.not_true] at hnot <;>
      simp only [hnot, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add] <;>
      exact PMF.coe_le_one _ _

private theorem eval_exec_roBindEquivoc_ideal_add_le_one (S : ROCommitSim) (κ : ℕ)
    (z : List Bool) :
    (exec fcom.toProtocol S {0} (roBindEquivocEnv false) κ z).eval true +
      (exec fcom.toProtocol S {0} (roBindEquivocEnv true) κ z).eval true ≤ 1 := by
  simp only [exec, Machine.eval_run_eq_bind_closeEval, roBindEquivocEnv]
  refine bind_apply_true_add_le_one _ fun s => runFrom_bind_add_le_one _ _ _ _ s fun x => ?_
  split_ifs
  · exact runFrom_bind_add_le_one _ _ _ _ _ fun y => roBindTail_ideal_add_le_one S κ y.2
  · simp

/-- Binding lower bound against `C = {0}`: there exist `6`-call environments `env₀, env₁` that no
simulator `S` can simulate within error strictly below `((2 : ℝ≥0) ^ outBits κ)⁻¹ / 2`. -/
theorem exists_equivocation_not_roCommit_indistinguishableWithin :
    ∃ env₀ env₁ : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR),
      (∀ κ z, OracleComp.IsQueryBounded (env₀ κ z) 6) ∧
      (∀ κ z, OracleComp.IsQueryBounded (env₁ κ z) 6) ∧
      ∀ (saltBits outBits : ℕ → ℕ) (κ : ℕ) (z : List Bool)
        {Resource : Type*} {Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
          (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
          (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop}
        {r : Resource} {ε : ℕ → Resource → NNReal},
        Within κ r ⟨{0}, env₀, z⟩ →
        Within κ r ⟨{0}, env₁, z⟩ →
        (2 : ℝ≥0) * ε κ r < ((2 : ℝ≥0) ^ outBits κ)⁻¹ →
        ∀ S : ExecAdversary 2 CommitmentInput CommitmentOutput
            CommitmentBackdoor (Option CommitmentOutput)
            (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
            (RoutedNetR CommitmentOutput ROCommitFullNetR),
          ¬ Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
              (ucGame fcom.toProtocol S) Within ε := by
  refine ⟨_, _, roBindEquivocEnv_isQueryBounded false, roBindEquivocEnv_isQueryBounded true, ?_⟩
  intro saltBits outBits κ z Resource Within r ε hW0 hW1 hEps S hInd
  let pO : ℝ≥0 := ((2 : ℝ≥0) ^ outBits κ)⁻¹
  have hReal (b : Bool) : (ucDummyGame (roCommitProtocol saltBits outBits)
      ⟨{0}, roBindEquivocEnv b, z⟩ κ).succProbability = if b then 1 else pO := by
    simp only [Game.succProbability, ucDummyGame, ucGame]
    rw [eval_exec_roBindEquivocEnv_real]
    cases b
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [eval_bind_dyadicSample_decide_eq,
        show ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ = (pO : ℝ≥0∞) by simp [pO], ENNReal.toNNReal_coe]
    · simp [PMF.bind_const]
  let i (b : Bool) := (ucGame fcom.toProtocol S ⟨{0}, roBindEquivocEnv b, z⟩ κ).succProbability
  have hIdeal : (i false : ℝ) + i true ≤ 1 := by
    rw [← NNReal.coe_add, ← NNReal.coe_one, NNReal.coe_le_coe, ← ENNReal.coe_le_coe,
      ENNReal.coe_add]
    simpa [i, ucGame, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using
      eval_exec_roBindEquivoc_ideal_add_le_one S κ z
  have h0 := NNReal.coe_le_coe.mpr (hInd κ r ⟨{0}, roBindEquivocEnv false, z⟩ hW0)
  have h1 := NNReal.coe_le_coe.mpr (hInd κ r ⟨{0}, roBindEquivocEnv true, z⟩ hW1)
  have hEpsR : ((2 * ε κ r : ℝ≥0) : ℝ) < pO := NNReal.coe_lt_coe.mpr hEps
  simp only [Game.coe_advantage, hReal, Bool.false_eq_true, ↓reduceIte, NNReal.coe_one,
    NNReal.coe_mul, NNReal.coe_ofNat] at h0 h1 hEpsR
  linarith [le_abs_self ((pO : ℝ) - i false), le_abs_self ((1 : ℝ) - i true)]

end Cslib.Crypto.Protocols.UC
