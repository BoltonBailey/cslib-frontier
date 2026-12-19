/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Core
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# CRS-Hybrid Dual-Mode DDH Commitment: Completeness and Binding

This module proves the fixed-CRS reduction, honest completeness, exact both-corrupt simulation, and
unconditional corrupt-committer statistical binding for
`Cslib.Crypto.Protocols.UC.crsCommitProtocol` against `Cslib.Crypto.Protocols.UC.fcom`
(`fcomVal 0 Bool`) with simulator `Cslib.Crypto.Protocols.UC.crsCommitSim`, in the single-session
local $\mathcal{F}_{\mathrm{crs}}$-hybrid model (#8377):

* **Fixed-CRS reduction** (`eval_exec_crsCommitProtocol_eq_fixedCRS`): from the designated initial
  states, evaluating `corruptRouter C (crsCommitProtocol F d κ C)` is identically distributed to
  sampling the CRS once via `crsSample F d κ` and running `fixedCRSMachine` (using the matching
  sampler `F.sampleExp κ (d κ)`).
* **Honest completeness** (`eval_exec_crsCommit_honestEnv`): the 8-step honest environment
  `honestCRSCommitEnv b` outputs `true` with probability `1` for every `κ`, `z`, and `b : Bool`.
* **Both corrupted (`0 ∈ C ∧ 1 ∈ C`)** (`eval_exec_crsCommit_corruptBoth`): exact `0`-error PMF
  equality between real and ideal executions for every environment, even under approximate exponent
  sampling.
* **Corrupted committer (`0 ∈ C ∧ 1 ∉ C`)** (`advantage_crsCommit_corruptCommitter_le`):
  unconditional pointwise distinguishing advantage at most `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` for
  every (even unbounded) environment `Z` and auxiliary input `z`.

## Scope notes

All theorems in this module are unconditional in the static-corruption single-session port model
(#8377) with an authenticated `0 → 1` commitment channel and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`); no DDH assumption, environment call budget, or running-time
premise enters the corrupt-committer bound (in particular, at `κ = 0` the bound can exceed `1`, and
for a fixed group order `q` the `q⁻¹` term does not vanish). The concrete honest-committer DDH
advantage bound (`0 ∉ C`) and `fixedCRSRun` live in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security`; the strict-PPT
word-model certificates and the emulation theorem for `Computational.EmulatesOn` are in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Certificates` and
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize` (#5293, #8377).

## Main definitions

* `Cslib.Crypto.Protocols.UC.honestCRSCommitEnv`: canonical honest-execution environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_crsCommitProtocol_eq_fixedCRS`: factoring out the
  `crsSample` draw from the $\mathcal{F}_{\mathrm{crs}}$-hybrid protocol execution.
* `Cslib.Crypto.Protocols.UC.eval_exec_crsCommit_honestEnv`: honest completeness.
* `Cslib.Crypto.Protocols.UC.eval_exec_crsCommit_corruptBoth`: exact `0`-error simulation for
  `0 ∈ C ∧ 1 ∈ C`.
* `Cslib.Crypto.Protocols.UC.advantage_crsCommit_corruptCommitter_le`: unconditional pointwise
  `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` bound for `0 ∈ C ∧ 1 ∉ C`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  ($\mathcal{F}_{\mathrm{crs}}$) and Section 2.2, Figure 2 ($\mathcal{F}_{\mathrm{com}}$, p. 10 in
  Cryptology ePrint Archive, Report 2001/055); see `CRS.lean` and `Commitment.lean` for Frontier's
  eager initialization, single implicit session, pullable backdoor, and delivery API.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability
open Cslib.Crypto
open scoped ENNReal NNReal

attribute [crs_commit_simps]
  clampCRS_crsOfExponents clampWord_dualModeCommit_c₁ clampWord_dualModeCommit_c₂
  evalFcrs_pure
  ValComState.stepBackdoor ValComState.applyDeliverCommit ValComState.applyDeliverOpen
  ValComState.committed ValComState.applyOpen ValComState.stepInput ValComState.receiverView

/-! ### Shared execution and `runWith` helpers -/

namespace CRSCommitmentInternal

/-- Environment oracle specification for the $\mathcal{F}_{\mathrm{crs}}$-hybrid commitment
execution. -/
abbrev CRSExecSpec :=
  execSpec 2 CommitmentInput CommitmentOutput
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR)

/-- Closed PMF evaluator running a simulator program `p` against `corruptRouter C fcom` from ideal
state `fSt`. -/
@[expose] noncomputable def evalFcomSimProg {α : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α)
    (fSt : CommitmentState) : PMF (α × CommitmentState) :=
  Machine.closeEval ((corruptRouter C (fcom.toProtocol 0 C)).runFrom
    (Machine.liftRightProgram _ p) fSt)

/-- `evalFcomSimProg` maps `pure a` to `PMF.pure (a, fSt)`. -/
@[crs_commit_simps] theorem evalFcomSimProg_pure {α : Type} (C : Finset (Fin 2)) (a : α)
    (fSt : CommitmentState) :
    evalFcomSimProg C (pure a) fSt = PMF.pure (a, fSt) := by
  unfold evalFcomSimProg
  rfl

/-- Bind law for `evalFcomSimProg`. -/
theorem evalFcomSimProg_bind {α β : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α)
    (k : α → ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) β)
    (fSt : CommitmentState) :
    evalFcomSimProg C (p >>= k) fSt =
      (evalFcomSimProg C p fSt).bind fun x => evalFcomSimProg C (k x.1) x.2 :=
  Machine.closeEval_runFrom_liftRightProgram_bind _ (corruptRouter C (fcom.toProtocol 0 C)) p k fSt

/-- Backdoor query law for `evalFcomSimProg` against `fcom`. -/
theorem evalFcomSimProg_query_inr (C : Finset (Fin 2)) (bd : CommitmentBackdoor)
    (fSt : CommitmentState) :
    evalFcomSimProg C (queryNet (.inr bd)) fSt =
      PMF.pure (.inr (fSt.stepBackdoor bd).1, (fSt.stepBackdoor bd).2) := by
  have h := closeEval_ideal_queryNet_inr fcom 0 C bd fSt
  simp only [fcom, fcomVal, StateT.run, ProbComp.eval_pure, PMF.pure_map] at h
  exact h

/-- Sequencing a backdoor query `queryNet (.inr bd)` under `evalFcomSimProg`. -/
@[crs_commit_simps] theorem evalFcomSimProg_bind_backdoor {α : Type} (C : Finset (Fin 2))
    (bd : CommitmentBackdoor) (fSt : CommitmentState)
    (k : RoutedNetR CommitmentOutput (Option CommitmentOutput) →
      ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α) :
    evalFcomSimProg C (queryNet (.inr bd) >>= k) fSt =
      evalFcomSimProg C (k (.inr (fSt.stepBackdoor bd).1)) (fSt.stepBackdoor bd).2 := by
  rw [evalFcomSimProg_bind, evalFcomSimProg_query_inr, PMF.pure_bind]

/-- Closed PMF step of an ideal `fcom` execution on an adversary query. -/
theorem closeEval_execIdeal_inr (S : FcomAdversary
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (stS : (S κ C).State) (fSt : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inr q)).run (stS, fSt)) =
      (evalFcomSimProg C (((S κ C).handle q).run stS) fSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  Machine.closeEval_comp_handle (liftAdversary (S κ C))
    (corruptRouter C (fcom.toProtocol κ C)) (.inr q) stS fSt

/-- Typed specialization of `closeEval_execIdeal_inr` for `crsCommitSim` on `CRSSimState`. -/
theorem closeEval_crsCommitIdeal_inr (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (stS : CRSSimState) (fSt : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle
        (.inr q)).run (stS, fSt)) =
      (evalFcomSimProg (α := RoutedNetR CommitmentOutput CRSCommitFullNetR × CRSSimState) C
          (((crsCommitSim F d κ C).handle q).run stS) fSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  closeEval_execIdeal_inr (crsCommitSim F d) κ C q stS fSt

/-- Every triple in the support of `crsSample F d κ` has the canonical exponent form
`crsOfExponents F (d κ) x s t`. -/
theorem mem_support_crsSample {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {crs : CRSTriple} (hcrs : crs ∈ (crsSample F d κ).eval.support) :
    ∃ x s t : ℕ, crs = crsOfExponents F (d κ) x s t := by
  supp_cases hcrs [crsSample, F.smul_encode] with ⟨x, -, s, -, t, -, rfl⟩
  exact ⟨x, s, t, rfl⟩

/-- Loop invariant for the single-session fixed-CRS reduction: the shared CRS triple stays
equal to `crs₀`, and any stored commitment/opening fields satisfy the length and order bounds. -/
@[expose] def fixedCRSInv (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs₀ : CRSTriple)
    (st : (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) × CRSTriple) : Prop :=
  let ((stC, _), crs) := st
  crs = crs₀ ∧ match stC with
    | .idle => True
    | .committed c o | .opened c o =>
      c.c₁.length ≤ F.elemLenBound desc ∧ c.c₂.length ≤ F.elemLenBound desc ∧
        o.rand < F.order desc

end CRSCommitmentInternal

open CRSCommitmentInternal

private theorem and_eq_right_trans {P : Prop} {α : Type*} {a b c : α}
    (h : b = c) (hp : P ∧ a = c) : P ∧ a = b :=
  ⟨hp.1, hp.2.trans h.symm⟩

private theorem evalFcomSimProg_ret_step {State : Type} {C : Finset (Fin 2)} {B q : ℕ}
    {represent : State → CRSSimState × CommitmentState} {inv : State → Prop}
    {r : RoutedNetR CommitmentOutput CRSCommitFullNetR} {st : State}
    {simSt : CRSSimState} {idealSt : CommitmentState}
    (hsan : sanitizeSimState B q simSt = simSt)
    (hinv : inv st) (hrep : represent st = (simSt, idealSt)) :
    (∀ a s', (a, s') ∈ (Machine.closeEval (pure (r, st))).support → inv s') ∧
    (Machine.closeEval (pure (r, st))).map (fun (a, s') => (a, represent s')) =
      (evalFcomSimProg C (pure (r, sanitizeSimState B q simSt)) idealSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) := by
  simpa only [hsan, crs_commit_simps, Machine.closeEval_pure, PMF.pure_map] using
    Machine.closeEval_pure_step hinv hrep

private theorem evalFcomSimProg_bind_inl_of_mem {α : Type} {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∈ C) (inp : CommitmentInput) (fSt : CommitmentState)
    (k : RoutedNetR CommitmentOutput (Option CommitmentOutput) →
      ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α) :
    evalFcomSimProg C (queryNet (.inl (i, inp)) >>= k) fSt =
      evalFcomSimProg C (k (.inl (fSt.stepInput 0 i inp).1)) (fSt.stepInput 0 i inp).2 := by
  have h : evalFcomSimProg C (queryNet (.inl (i, inp))) fSt =
      PMF.pure (.inl (fSt.stepInput 0 i inp).1, (fSt.stepInput 0 i inp).2) := by
    have h0 := closeEval_ideal_queryNet_inl fcom 0 C i inp fSt
    simp only [hi, ↓reduceIte, fcom, fcomVal, StateT.run, ProbComp.eval_pure, PMF.pure_map] at h0
    exact h0
  rw [evalFcomSimProg_bind, h, PMF.pure_bind]

private theorem crsSample_eval_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (crsSample F d κ).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            PMF.pure (crsOfExponents F (d κ) x s t) := by
  simp only [crsSample, crsOfExponents, pmf_norm, F.smul_encode]

/-! ### Fixed-CRS reduction -/

private theorem closeEval_crsCommitReal_inl_of_mem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C) (inp : CommitmentInput)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (crsCommitProtocol F d κ C)).handle
        (.inl (i, inp))).run (st, crs)) = PMF.pure (none, (st, crs)) := by
  rw [corruptRouter_handle_inl_of_mem _ _ hi]
  exact Machine.closeEval_pure (none, (st, crs))

private theorem closeEval_crsCommitReal_inr_inl (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (inp : CommitmentInput)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (crsCommitProtocol F d κ C)).handle
        (.inr (.inl (i, inp)))).run (st, crs)) = PMF.pure (.inl none, (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    uc_norm [crsCommitProtocol, compose, Machine.comp, hybridWrap, crsCommitHybrid,
      crsCommitHybridAt, hi, ↓reduceIte, StateT.run]
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    uc_norm

private theorem crsCommitProtocol_init_eval (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (crsCommitProtocol F d κ C)).init.eval =
      (crsSample F d κ).eval.map fun crs => ((.idle, .waiting), crs) := by
  simp only [corruptRouter, crsCommitProtocol, compose, Machine.comp, hybridWrap,
    crsCommitHybrid, crsCommitHybridAt, fcrs, IdealFunctionality.toProtocol, pmf_norm, PMF.map]

private theorem evalFcrs_pure_step {R Out : Type} {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {C : Finset (Fin 2)} {crs₀ : CRSTriple} {r : R} {out : Out}
    {st' : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState}
    {proj : (R × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)) × CRSTriple →
      Out × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)}
    (hproj : proj ((r, st'), crs₀) = (out, st'))
    (hst' : fixedCRSInv F (d κ) crs₀ (st', crs₀)) :
    (∀ reply s' crs', ((reply, s'), crs') ∈
        (evalFcrs (crsSample F d) κ C (pure (r, st')) crs₀).support →
        fixedCRSInv F (d κ) crs₀ (s', crs')) ∧
      (evalFcrs (crsSample F d) κ C (pure (r, st')) crs₀).map proj =
        Machine.closeEval (pure (out, st')) := by
  simp only [crs_commit_simps, PMF.mem_support_pure_iff, Prod.mk.injEq, PMF.pure_map,
    Machine.closeEval_pure, hproj]
  exact ⟨fun _ _ _ ⟨⟨_, rfl⟩, rfl⟩ => hst', trivial⟩

private theorem evalFcrs_query_bind_of_notMem {α : Type} (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (crs : CRSTriple)
    (k : Option CRSTriple → ProbOracleComp (partySpec 2 Unit CRSTriple) α) :
    evalFcrs (crsSample F d) κ C
        (ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (i, ()) >>= k) crs =
      evalFcrs (crsSample F d) κ C (k (some crs)) crs := by
  rw [evalFcrs_bind, evalFcrs_query_of_notMem (crsSample F d) κ hi, PMF.pure_bind]

namespace CRSCommitmentInternal

/-- Single-session party-port step invariant and `fixedCRSMachine` equivalence when `i ∉ C`. -/
theorem fixedCRS_step_party_notMem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (x s t : ℕ) {i : Fin 2} (hi : i ∉ C)
    (inp : CommitmentInput) (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)
    (hinv : fixedCRSInv F (d κ) (crsOfExponents F (d κ) x s t)
      (st, crsOfExponents F (d κ) x s t)) :
    let crs₀ := crsOfExponents F (d κ) x s t
    (∀ reply st' crs', ((reply, st'), crs') ∈ (evalFcrs (crsSample F d) κ C
        (((crsCommitHybridAt F (d κ) κ C).handle (.inl (i, inp))).run st) crs₀).support →
        fixedCRSInv F (d κ) crs₀ (st', crs')) ∧
      (evalFcrs (crsSample F d) κ C
          (((crsCommitHybridAt F (d κ) κ C).handle (.inl (i, inp))).run st) crs₀).map Prod.fst =
        Machine.closeEval (((fixedCRSMachine F (d κ) crs₀ κ C).handle (.inl (i, inp))).run st) := by
  intro crs₀
  have hclamp : clampCRS (F.elemLenBound (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  rcases st with ⟨stC, stR⟩
  dsimp only [crsCommitHybridAt, fixedCRSMachine, fixedCRSMachineWith, StateT.run]
  by_cases hi0 : i = 0
  · subst hi0
    cases inp with
    | commit b =>
      cases stC with
      | idle =>
        simp only [hi, ↓reduceIte, hclamp]
        rw [evalFcrs_query_bind_of_notMem F d κ hi]
        simp only [evalFcrs_bind, evalFcrs_sample, PMF.bind_map, Function.comp_def,
          crs_commit_simps, pmf_norm, hclamp, Machine.closeEval_bind,
          Machine.closeEval_sample, Machine.closeEval_pure]
        refine ⟨fun _ _ _ hp => ?_, trivial⟩
        supp_cases hp with ⟨r, -, ⟨rfl, rfl⟩, rfl⟩
        have hlen := length_dualModeCommit_le F (d κ) x s t b (r % F.order (d κ))
        exact ⟨rfl, hlen.1, hlen.2, Nat.mod_lt r (NeZero.pos _)⟩
      | committed _ _ | opened _ _ =>
        simp only [hi, ↓reduceIte]
        exact evalFcrs_pure_step rfl hinv
    | openCom | query =>
      cases stC <;> simp only [hi, ↓reduceIte] <;> exact evalFcrs_pure_step rfl hinv
  · cases inp <;> cases stR <;> simp only [hi, hi0, ↓reduceIte] <;>
      exact evalFcrs_pure_step rfl hinv

/-- Single-session channel-port step invariant and `fixedCRSMachine` equivalence. -/
theorem fixedCRS_step_channel (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (crs₀ : CRSTriple)
    (hclamp : clampCRS (F.elemLenBound (d κ)) crs₀ = crs₀)
    (nq : CRSCommitNetQ) (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)
    (hinv : fixedCRSInv F (d κ) crs₀ (st, crs₀)) :
    (∀ reply st' crs', ((reply, st'), crs') ∈ (evalFcrs (crsSample F d) κ C
        (((crsCommitHybridAt F (d κ) κ C).handle (.inr nq)).run st) crs₀).support →
        fixedCRSInv F (d κ) crs₀ (st', crs')) ∧
      (evalFcrs (crsSample F d) κ C
          (((crsCommitHybridAt F (d κ) κ C).handle (.inr nq)).run st) crs₀).map
          (fun ((reply, s'), _) =>
            ((.inr (.inl reply) : RoutedNetR CommitmentOutput CRSCommitFullNetR), s')) =
        Machine.closeEval
          (((fixedCRSMachine F (d κ) crs₀ κ C).handle (.inr (.inr (.inl nq)))).run st) := by
  rcases st with ⟨stC, stR⟩
  rcases hinv with ⟨_, hstC⟩
  dsimp only [crsCommitHybridAt, fixedCRSMachine, fixedCRSMachineWith, StateT.run]
  cases nq with
  | readCommit =>
    cases stC with
    | idle => exact evalFcrs_pure_step rfl ⟨rfl, trivial⟩
    | committed _ _ | opened _ _ =>
      dsimp only
      rw [clampWord_of_le hstC.1, clampWord_of_le hstC.2.1]
      exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
  | readOpen =>
    cases stC with
    | idle | committed _ _ => exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
    | opened _ _ =>
      dsimp only
      rw [Nat.mod_eq_of_lt hstC.2.2]
      exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
  | deliverCommit c =>
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    · exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
    · cases stR with
      | committed _ | opened _ => exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
      | waiting =>
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
        · exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
        · cases stC with
          | idle => exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
          | committed c' _ | opened c' _ =>
            by_cases hcc : c = c' <;> simp only [hcc, ↓reduceIte] <;>
              exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
  | deliverOpen o =>
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    · exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
    · cases stR with
      | waiting | opened _ => exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
      | committed c =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, decide_true, Bool.true_or, Bool.true_and, ↓reduceIte]
          rw [evalFcrs_query_bind_of_notMem F d κ h1]
          simp only [hclamp]
          cases dualModeVerify F (d κ) crs₀ c o <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
        · cases stC with
          | idle | committed _ _ =>
            simp only [h0, decide_false, Bool.false_or, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte]
            exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
          | opened _ o' =>
            cases hEq : decide (o = o') <;>
              simp only [h0, hEq, decide_false, Bool.false_or, Bool.true_and, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
            · exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩
            · rw [evalFcrs_query_bind_of_notMem F d κ h1]
              simp only [hclamp]
              cases dualModeVerify F (d κ) crs₀ c o <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;>
                exact evalFcrs_pure_step rfl ⟨rfl, hstC⟩

end CRSCommitmentInternal

private theorem fixedCRS_lift_step {R Out : Type} {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {crs₀ : CRSTriple} {μ : PMF ((R × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)) ×
      CRSTriple)} {rhs : PMF (Out × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState))}
    {wrap : R → Out} {lhs : PMF (Out × ((CommitterState CRSCommitMsg CRSOpenMsg ×
      CRSReceiverState) × CRSTriple))}
    (he : lhs = μ.map fun ((r, s'), c') => (wrap r, (s', c')))
    (hinv : ∀ reply s' c', ((reply, s'), c') ∈ μ.support → fixedCRSInv F desc crs₀ (s', c'))
    (hmap : μ.map (fun ((r, s'), _) => (wrap r, s')) = rhs) :
    (∀ a st', (a, st') ∈ lhs.support → fixedCRSInv F desc crs₀ st') ∧
      lhs.map (fun (a, st') => (a, st'.1)) = rhs := by
  refine ⟨fun _ _ hp => ?_, (congrArg (PMF.map _) he).trans ((PMF.map_comp _ _ _).trans hmap)⟩
  rw [he] at hp
  supp_cases hp with ⟨⟨⟨_, s'⟩, c'⟩, hs, -, rfl⟩
  exact hinv _ s' c' hs

/-- Evaluating `corruptRouter C (crsCommitProtocol F d κ C)` against any environment program is
identically distributed to sampling the CRS once via `crsSample F d κ` and then running
`fixedCRSMachine F (d κ) crs κ C`. -/
theorem eval_exec_crsCommitProtocol_eq_fixedCRS {α : Type} (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)) α) :
    ((corruptRouter C (crsCommitProtocol F d κ C)).run prog).eval =
      (crsSample F d κ).eval.bind fun crs =>
        ((fixedCRSMachine F (d κ) crs κ C).run prog).eval := by
  let MReal := corruptRouter C (crsCommitProtocol F d κ C)
  rw [SSP.eval_run_eq_runWith MReal prog, crsCommitProtocol_init_eval]
  refine (PMF.bind_map _ _ _).trans ?_
  refine PMF.bind_congr_on_support (crsSample F d κ).eval _ _ fun crs hcrs => ?_
  rcases mem_support_crsSample hcrs with ⟨x, s, t, rfl⟩
  let crs₀ := crsOfExponents F (d κ) x s t
  rw [SSP.eval_run_eq_runWith_of_pure_init (fixedCRSMachine F (d κ) crs₀ κ C)
    (.idle, .waiting) (ProbComp.eval_pure _)]
  have hclamp : clampCRS (F.elemLenBound (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  let f₁ := fun q st => Machine.closeEval ((MReal.handle q).run st)
  let f₂ := fun q st => Machine.closeEval (((fixedCRSMachine F (d κ) crs₀ κ C).handle q).run st)
  suffices hstep : ∀ q st, fixedCRSInv F (d κ) crs₀ st →
      (∀ a st', (a, st') ∈ (f₁ q st).support → fixedCRSInv F (d κ) crs₀ st') ∧
      (f₁ q st).map (fun (a, st') => (a, st'.1)) = f₂ q st.1 from
    ProbOracleComp.runWith_map_fst_of_invariant f₁ f₂ Prod.fst (fixedCRSInv F (d κ) crs₀)
      (fun q st hs => (hstep q st hs).1) (fun q st hs => (hstep q st hs).2)
      prog ((.idle, .waiting), crs₀) ⟨rfl, trivial⟩
  intro q ⟨st, crs'⟩ ⟨hcrs', hst⟩
  subst hcrs'
  dsimp only [f₁, f₂, MReal]
  have hPure : ∀ {R : Type} {lhs : PMF (R × _)} {rhs : PMF (R × _)} {r : R},
      lhs = PMF.pure (r, (st, crs₀)) → rhs = PMF.pure (r, st) →
      (∀ a st', (a, st') ∈ lhs.support → fixedCRSInv F (d κ) crs₀ st') ∧
        lhs.map (fun (a, st') => (a, st'.1)) = rhs := fun hl hr => by
    rw [hl, hr]
    exact Machine.closeEval_pure_step ⟨rfl, hst⟩ rfl
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · by_cases hi : i ∈ C
    · exact hPure (closeEval_crsCommitReal_inl_of_mem F d κ hi inp st crs₀) (by
        simp only [fixedCRSMachine, fixedCRSMachineWith, hi, ↓reduceIte, StateT.run,
          Machine.closeEval_pure])
    · have h := fixedCRS_step_party_notMem F d κ C x s t hi inp st ⟨rfl, hst⟩
      exact fixedCRS_lift_step (wrap := id)
        (closeEval_corruptRouter_compose_fcrs_inl_of_notMem (crsCommitHybrid F d)
          (crsSample F d) κ hi inp st crs₀) h.1 h.2
  · exact hPure (closeEval_crsCommitReal_inr_inl F d κ C i inp st crs₀) (Machine.closeEval_pure _)
  · have h := fixedCRS_step_channel F d κ C crs₀ hclamp nq st ⟨rfl, hst⟩
    exact fixedCRS_lift_step
      (wrap := fun r => (.inr (.inl r) : RoutedNetR CommitmentOutput CRSCommitFullNetR))
      (closeEval_corruptRouter_compose_fcrs_net (crsCommitHybrid F d)
        (crsSample F d) κ C nq st crs₀) h.1 h.2
  · exact hPure
      (closeEval_corruptRouter_compose_fcrs_sub (crsCommitHybrid F d) (crsSample F d) κ C
        (.inl (i, ())) st crs₀)
      (by
        by_cases hi : i ∈ C <;>
          simp only [hi, ↓reduceIte, fixedCRSMachine, fixedCRSMachineWith, hclamp, StateT.run,
            Machine.closeEval_pure])
  · exact hPure
      (closeEval_corruptRouter_compose_fcrs_sub (crsCommitHybrid F d) (crsSample F d) κ C
        (.inr ()) st crs₀)
      (by simp only [fixedCRSMachine, fixedCRSMachineWith, hclamp, StateT.run,
        Machine.closeEval_pure])

/-! ### Honest completeness -/

/-- Canonical 8-step honest environment for `crsCommitProtocol`: submits `commit b` to party `0`,
reads and delivers the commitment to receiver `1`, verifies receipt, submits `openCom` to `0`,
reads and delivers the opening to `1`, and checks that `1` outputs `some (.opened b)`. -/
@[expose] def honestCRSCommitEnv (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR) := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) (.commit b)
  let rCom ← queryAdv (.inr (.inl .readCommit))
  match rCom with
  | .inr (.inl (.commitMsg (some c))) =>
    let _ ← queryAdv (.inr (.inl (.deliverCommit c)))
    let recOut ← queryParty (1 : Fin 2) .query
    let _ ← queryParty (0 : Fin 2) .openCom
    let rOpen ← queryAdv (.inr (.inl .readOpen))
    match rOpen with
    | .inr (.inl (.openMsg (some o))) =>
      let _ ← queryAdv (.inr (.inl (.deliverOpen o)))
      let openOut ← queryParty (1 : Fin 2) .query
      return decide (recOut = some .receipt ∧ openOut = some (.opened b))
    | _ => return false
  | _ => return false

/-- Honest completeness: `honestCRSCommitEnv b` outputs `true` with probability `1` for every
security parameter `κ`, auxiliary input `z`, and bit `b`. -/
theorem eval_exec_crsCommit_honestEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) ∅ (honestCRSCommitEnv b) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_crsCommitProtocol_eq_fixedCRS]
  suffices h : ∀ crs ∈ (crsSample F d κ).eval.support,
      ((fixedCRSMachine F (d κ) crs κ ∅).run (honestCRSCommitEnv b κ z)).eval = PMF.pure true by
    rw [PMF.bind_congr_on_support _ _ _ h, PMF.bind_const]
  intro crs hcrs
  rcases mem_support_crsSample hcrs with ⟨x, s, t, rfl⟩
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (.idle, .waiting) (ProbComp.eval_pure _)]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [honestCRSCommitEnv, queryParty, queryAdv, runWith_norm, pmf_norm,
    fixedCRSMachine, fixedCRSMachineWith, StateT.run, Finset.notMem_empty, ↓reduceIte,
    crs_commit_simps, uc_norm]
  rw [← PMF.bind_const (F.sampleExp κ (d κ)).eval (PMF.pure true)]
  refine congrArg _ (funext fun r => ?_)
  have hr' : r % F.order (d κ) < F.order (d κ) := Nat.mod_lt r (NeZero.pos _)
  simp only [runWith_norm, pmf_norm, h10, ↓reduceIte, Nat.mod_mod,
    dualModeVerify_dualModeCommit F (d κ) _ b hr', crs_commit_simps,
    Machine.closeEval_pure, decide_false, decide_true, Bool.false_or, Bool.and_self, and_self]

/-! ### Corrupt-committer simulation (`0 ∈ C`) -/

private def simInitCorrupt (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) : CRSSimState :=
  let crs := crsOfExponents F desc x s t
  { x := x.val, s := s.val, wh := crs.h, wu := crs.u, wv := crs.v,
    wDelta := F.encode desc ((t - x * s) • F.generator desc) }

private theorem sanitizeSimState_simInitCorrupt (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (rS : CRSSimRec) (ext : Option Bool)
    (hrS : ∀ c, rS = .committed (some c) →
      c.c₁.length ≤ F.elemLenBound desc ∧ c.c₂.length ≤ F.elemLenBound desc) :
    sanitizeSimState (F.elemLenBound desc) (F.order desc)
        { simInitCorrupt F desc x s t with recState := rS, extracted := ext } =
      { simInitCorrupt F desc x s t with recState := rS, extracted := ext } :=
  sanitizeSimState_eq_self x.val_lt s.val_lt
    (F.length_encode_le_elemLenBound desc _) (F.length_encode_le_elemLenBound desc _)
    (F.length_encode_le_elemLenBound desc _) (F.length_encode_le_elemLenBound desc _)
    (fun _ h => by cases h) hrS

private theorem execIdeal_init_corrupt (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) :
    (execMachine fcom.toProtocol (crsCommitSim F d) κ C).init.eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            PMF.pure (simInitCorrupt F (d κ) (x : ZMod (F.order (d κ)))
              (s : ZMod (F.order (d κ))) (t : ZMod (F.order (d κ))),
              ValComState.idle) := by
  change ProbComp.eval (do
    let _ ← pure (ValComState.idle : CommitmentState)
    let sA ← (crsCommitSim F d κ C).init
    pure (sA, (ValComState.idle : CommitmentState))) = _
  simp only [crsCommitSim, crsCommitSimWith, h0, ↓reduceIte, simInitCorrupt, crsOfExponents,
    F.smul_encode, ZMod.natCast_add_sub_mod_eq_sub, Nat.cast_mul, ZMod.val_natCast, pmf_norm]

namespace CRSCommitmentInternal

/-- Factors the real $\mathcal{F}_{\mathrm{crs}}$-hybrid commitment execution into three
independent `F.sampleExp` setup draws feeding `fixedCRSMachine`. -/
theorem eval_exec_crsCommitProtocol_eq_bind_exponents (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp CRSExecSpec Bool) :
    ((corruptRouter C (crsCommitProtocol F d κ C)).run prog).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            ((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).run prog).eval := by
  rw [eval_exec_crsCommitProtocol_eq_fixedCRS, crsSample_eval_eq]
  simp only [pmf_norm]

end CRSCommitmentInternal

private theorem eval_execIdeal_corrupt_eq_bind_exponents (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (prog : ProbOracleComp CRSExecSpec Bool) :
    ((execMachine fcom.toProtocol (crsCommitSim F d) κ C).run prog).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            (ProbOracleComp.runWith
              (fun q st => Machine.closeEval
                (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
              prog (simInitCorrupt F (d κ) x s t, .idle)).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith]
  refine (congrArg (fun μ : PMF (CRSSimState × CommitmentState) =>
    μ.bind fun st => (ProbOracleComp.runWith
      (fun q st' => Machine.closeEval
        (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st'))
      prog st).map Prod.fst) (execIdeal_init_corrupt F d κ h0)).trans ?_
  simp only [pmf_norm]
  rfl

private noncomputable def corruptCommitterIdeal (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) : CRSReceiverState → CRSSimState × CommitmentState
  | .waiting => (simInitCorrupt F desc x s t, .idle)
  | .committed c =>
    let base := simInitCorrupt F desc x s t
    let valid := decide (c.c₁.length ≤ F.elemLenBound desc ∧ c.c₂.length ≤ F.elemLenBound desc)
    let ext := if valid then dualModeExtract F desc x.val base.wDelta c else none
    ({ base with recState := .committed (if valid then some c else none), extracted := ext },
      .committed (ext.getD false) true)
  | .opened b => ({ simInitCorrupt F desc x s t with recState := .opened, extracted := some b },
    .active b { opened := true, recDelivered := true, openDelivered := true })

private theorem sanitizeSimState_corruptCommitterIdeal (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (stR : CRSReceiverState) :
    sanitizeSimState (F.elemLenBound desc) (F.order desc)
        (corruptCommitterIdeal F desc x s t stR).1 =
      (corruptCommitterIdeal F desc x s t stR).1 := by
  cases stR with
  | waiting | opened _ =>
    exact sanitizeSimState_simInitCorrupt F desc x s t _ _ (fun _ h => by cases h)
  | committed c =>
    refine sanitizeSimState_simInitCorrupt F desc x s t _ _ fun c' hc' => ?_
    split_ifs at hc' with hv <;> cases hc'
    exact of_decide_eq_true hv

private theorem corruptCommitterIdeal_crs (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (stR : CRSReceiverState) :
    ({ h := (corruptCommitterIdeal F desc x s t stR).1.wh
       u := (corruptCommitterIdeal F desc x s t stR).1.wu
       v := (corruptCommitterIdeal F desc x s t stR).1.wv } : CRSTriple) =
      crsOfExponents F desc x s t := by
  cases stR <;> rfl

private theorem corruptCommitterIdeal_recState (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (stR : CRSReceiverState) :
    (corruptCommitterIdeal F desc x s t stR).1.recState = match stR with
      | .waiting => .waiting
      | .committed c => .committed (if decide (c.c₁.length ≤ F.elemLenBound desc ∧
          c.c₂.length ≤ F.elemLenBound desc) then some c else none)
      | .opened _ => .opened := by
  cases stR <;> rfl

/-- Unified corrupt-committer (`0 ∈ C`) real-vs-ideal equivalence: holds unconditionally when
`1 ∈ C` (both corrupted), and on every non-DDH triple `t ≠ x * s` when `1 ∉ C`. -/
private theorem eval_fixedCRS_eq_ideal_corrupt (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (x s t : ZMod (F.order (d κ))) (hgood : (1 : Fin 2) ∈ C ∨ t ≠ x * s)
    (prog : ProbOracleComp CRSExecSpec Bool) :
    ((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).run prog).eval =
      (ProbOracleComp.runWith
        (fun q st => Machine.closeEval
          (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
        prog (simInitCorrupt F (d κ) x s t, .idle)).map Prod.fst := by
  have hclamp := clampCRS_crsOfExponents F (d κ) x s t
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (.idle, .waiting) (ProbComp.eval_pure _)]
  let f₁ : (q : _) → StateT _ PMF (CRSExecSpec q) := fun q st => Machine.closeEval
    (((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).handle q).run st)
  let f₂ : (q : _) → StateT (CRSSimState × CommitmentState) PMF (CRSExecSpec q) :=
    fun q st => Machine.closeEval
      (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st)
  let rep : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState → _ := fun st =>
    ((corruptCommitterIdeal F (d κ) x s t st.2).1, (corruptCommitterIdeal F (d κ) x s t st.2).2)
  suffices hstep : ∀ q st, st.1 = .idle →
      (∀ a st', (a, st') ∈ (f₁ q st).support → st'.1 = .idle) ∧
      (f₁ q st).map (fun (a, st') => (a, rep st')) = f₂ q (rep st) from
    ProbOracleComp.runWith_map_fst_of_invariant f₁ f₂ rep (fun st => st.1 = .idle)
      (fun q st hs => (hstep q st hs).1) (fun q st hs => (hstep q st hs).2)
      prog (.idle, .waiting) rfl
  intro q ⟨stC, stR⟩ hstC
  dsimp only [f₁, f₂, rep] at hstC ⊢
  subst hstC
  have hsan_st := sanitizeSimState_corruptCommitterIdeal F (d κ) x s t stR
  have hcrs_st := corruptCommitterIdeal_crs F (d κ) x s t stR
  have hrec_st := corruptCommitterIdeal_recState F (d κ) x s t stR
  have hRet := fun {r} => evalFcomSimProg_ret_step (C := C) (represent := rep)
    (inv := fun st => st.1 = .idle) (r := r) (st := (.idle, stR)) hsan_st rfl rfl
  have hPure := fun {R : Type} {a : R} {stR' : CRSReceiverState} =>
    Machine.closeEval_pure_step (a := a) (represent := rep) (inv := fun st => st.1 = .idle)
      (s' := (.idle, stR')) rfl rfl
  rcases q with ⟨i, inp⟩ | qNet
  · by_cases hi : i ∈ C
    · refine and_eq_right_trans (closeEval_execMachine_ideal_inl_of_mem fcom (crsCommitSim F d) κ
        hi inp (rep (.idle, stR))) ?_
      simp only [fixedCRSMachine, fixedCRSMachineWith, hi, ↓reduceIte, StateT.run,
        Machine.closeEval_pure]
      exact hPure
    · have hi0 : i ≠ 0 := fun h => hi (h ▸ h0)
      refine and_eq_right_trans (closeEval_execMachine_ideal_inl_of_notMem fcom (crsCommitSim F d) κ
        hi inp (rep (.idle, stR))) ?_
      cases inp <;> cases stR <;> simp only [fixedCRSMachine, fixedCRSMachineWith, hi, hi0,
        ↓reduceIte, StateT.run, Machine.closeEval_pure, fcom, fcomVal, crs_commit_simps,
        corruptCommitterIdeal, ProbComp.eval_pure, PMF.pure_map] <;>
        exact ⟨hPure.1, rfl⟩
  · refine and_eq_right_trans (closeEval_crsCommitIdeal_inr F d κ C qNet _ _) ?_
    rcases qNet with ⟨i, inp⟩ | (⟨⟩ | ⟨⟩ | c | o) | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
      dsimp only [fixedCRSMachine, fixedCRSMachineWith, crsCommitSim, crsCommitSimWith,
        StateT.run] <;> rw [hsan_st]
    case inl => exact hRet
    case inr.inl.deliverCommit =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
      · exact hRet
      · rw [hrec_st]
        cases stR
        case waiting =>
          have hsan := sanitizeSimState_corruptCommitterIdeal F (d κ) x s t (.committed c)
          have hx : (simInitCorrupt F (d κ) x s t).x = x.val := rfl
          simp only [h0, ↓reduceIte, corruptCommitterIdeal, hx, evalFcomSimProg_bind_inl_of_mem h0,
            crs_commit_simps, Machine.closeEval_pure, PMF.pure_map] at hsan ⊢
          rw [hsan]
          exact ⟨hPure.1, rfl⟩
        all_goals exact hRet
    case inr.inl.deliverOpen =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
      · exact hRet
      · cases stR
        case committed c =>
          rw [hcrs_st]
          by_cases hver : dualModeVerify F (d κ) (crsOfExponents F (d κ) x s t) c o = true
          · have hlen := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hver).2) ▸
              length_dualModeCommit_le F (d κ) x s t o.bit o.rand
            have hext : dualModeExtract F (d κ) x.val (simInitCorrupt F (d κ) x s t).wDelta c =
                some o.bit := dualModeExtract_eq_some_of_verify F (d κ) x s t
              (hgood.resolve_left h1) c o hver
            have hsan := sanitizeSimState_corruptCommitterIdeal F (d κ) x s t (.opened o.bit)
            simp only [h0, ↓reduceIte, corruptCommitterIdeal, hlen, and_self, decide_true,
              hclamp, Bool.true_or, hver, hext, beq_self_eq_true, Bool.and_self, Option.getD_some]
            rw [evalFcomSimProg_bind_inl_of_mem h0]
            simp only [↓reduceIte, crs_commit_simps, Bool.and_self, Machine.closeEval_pure,
              PMF.pure_map, corruptCommitterIdeal] at hsan ⊢
            rw [hsan]
            exact ⟨hPure.1, rfl⟩
          · have hvF := Bool.eq_false_iff.mpr hver
            rw [hrec_st]
            simp only [h0, hclamp, decide_true, Bool.true_or, Bool.true_and, hvF,
              Bool.false_eq_true, ↓reduceIte]
            cases decide (c.c₁.length ≤ F.elemLenBound (d κ) ∧
                c.c₂.length ≤ F.elemLenBound (d κ)) <;>
              simp only [hvF, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> exact hRet
        all_goals
          rw [hrec_st]
          exact hRet
    case inr.inr.inl =>
      rw [hcrs_st, hclamp]
      by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;> exact hRet
    all_goals
      simp only [h0, hcrs_st, hclamp, ↓reduceIte]
      exact hRet

/-! ### Case 1: Both parties corrupted (`0 ∈ C ∧ 1 ∈ C`) -/

/-- Exact `0`-error simulation when both committer `0` and receiver `1` are corrupted,
even under approximate exponent sampling. -/
theorem eval_exec_crsCommit_corruptBoth (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec fcom.toProtocol (crsCommitSim F d) C Z κ z).eval := by
  rw [exec_dummyAdversary, eval_exec_crsCommitProtocol_eq_bind_exponents, exec,
    eval_execIdeal_corrupt_eq_bind_exponents F d κ h0]
  peel_binds x s t
  exact eval_fixedCRS_eq_ideal_corrupt F d κ h0 x s t (Or.inl h1) (Z κ z)

/-! ### Case 2: Corrupted committer, honest receiver (`0 ∈ C ∧ 1 ∉ C`) -/

/-- Unconditional pointwise UC security when committer `0` is corrupted and receiver `1` is honest:
for every (even unbounded) environment `Z` and auxiliary input `z`, distinguishing advantage is at
most `(F.order (d κ))⁻¹ + 1 / 2 ^ κ`. -/
theorem advantage_crsCommit_corruptCommitter_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (crsCommitProtocol F d) fcom.toProtocol (dummyAdversary 2 _ _)
      (crsCommitSim F d) C Z κ z ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
  let _ := h1
  rw [advantage, exec_dummyAdversary, eval_exec_crsCommitProtocol_eq_bind_exponents, exec,
    eval_execIdeal_corrupt_eq_bind_exponents F d κ h0]
  peel_binds x s
  exact F.advantage_bind_sampleExp_of_eq_of_ne κ (d κ) ((x : ZMod (F.order (d κ))) * s)
    (fun t => ((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).run (Z κ z)).eval)
    (fun t => (ProbOracleComp.runWith
      (fun q st => Machine.closeEval
        (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
      (Z κ z) (simInitCorrupt F (d κ) x s t, .idle)).map Prod.fst)
    fun t ht => eval_fixedCRS_eq_ideal_corrupt F d κ h0 x s t (Or.inr ht) (Z κ z)

end Cslib.Crypto.Protocols.UC
