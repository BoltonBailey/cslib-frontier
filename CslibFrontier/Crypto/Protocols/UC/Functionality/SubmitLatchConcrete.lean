/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SubmitLatch
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Monitors, Reply Bounds, and Separations for `SubmitLatchRel`

Original library infrastructure (no cited theorem) extending `SubmitLatchRel`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/SubmitLatch.lean`) with UC activation lifting,
computable outcome and per-step sticky-flag monitors with `0`-error concrete `Game.SuccWithin`
bounds, Boolean `fbc` `WordPort` adapters and `ExecReplyBoundedOn` reply bounds, and `1`- and
`2`-query sharpness separations in the static-corruption pull-based UC model (`#6043`, `#11047`):

1. **Computable latch monitors, per-step audit wrapper, and `0`-error `Game.SuccWithin`:**
   boolean outcome and transition monitors (`latchOutcomeViolation`, `latchStepViolation`), the
   ghost-instrumented per-step wrapper `submitLatchAudit` (with exact execution faithfulness
   `eval_exec_submitLatchAudit_eq`), concrete UC games (`submitLatchOutcomeGame`,
   `submitLatchStepGame`), and unconditional `0`-error bounds (`submitLatchOutcome_succWithin`,
   `submitLatchStep_succWithin`).
2. **Instantiation on `fbc` (`BroadcastStepRel`):** unconditional `0`-error outcome and per-step
   transition safety for `fbc` (`fbc_submitLatchOutcome_succWithin`,
   `fbc_submitLatchStep_succWithin`).
3. **Boolean `fbc` `WordPort` adapters and reply-length bound:** total polynomial-time `WordPort`
   presentations (`broadcastBoolInputPort`, `broadcastBoolPartyPort`) with a `3`-bit reply cap and
   `Computational.execReplyBoundedOn_fbc_bool`.
4. **Concrete sharpness / separation witnesses:** minimal `1`- and `2`-query breaks under
   `ucWithinCalls` and `Game.SuccWithin.not_of_lt` establishing the necessity of sender honesty
   (`corruptSubmitAttackEnv` at `C = {0}`, `1` query), the prior-submission precondition
   `s.submitted = some m` before honest finalization (`preemptLatchF`, `preemptLatchAttackEnv` at
   `C = ∅`, `1` query, preserving `s.outcome.isNone`), and write-once `submitted`
   (`overwriteSubmitF`, `overwriteLatchAttackEnv` at `C = ∅`, `2` queries, dropping only
   `s.submitted.isNone` while preserving `s.outcome.isNone` to trigger the `submitted_mono` branch
   of `latchStepViolation` directly).

## Main definitions

* `Cslib.Crypto.Protocols.UC.latchOutcomeViolation`,
  `Cslib.Crypto.Protocols.UC.latchStepViolation`: decidable latch outcome and single-step transition
  violation monitors.
* `Cslib.Crypto.Protocols.UC.submitLatchAudit`: ghost-instrumented `IdealFunctionality` wrapper
  accumulating a sticky `Bool` flag whenever any `onInput` or `onBackdoor` activation triggers
  `latchStepViolation`.
* `Cslib.Crypto.Protocols.UC.submitLatchOutcomeGame`,
  `Cslib.Crypto.Protocols.UC.submitLatchStepGame`: concrete UC `Game`s evaluating final-state
  outcome safety and per-step sticky transition safety of an `IdealFunctionality`.
* `Cslib.Crypto.Protocols.UC.BroadcastInput.equivOption`,
  `Cslib.Crypto.Protocols.UC.BroadcastOutput.equivOption`,
  `Cslib.Crypto.Protocols.UC.broadcastBoolInputPort`,
  `Cslib.Crypto.Protocols.UC.broadcastBoolPartyPort`: total polynomial-time `WordPort`
  presentations for Boolean `fbc`.
* `Cslib.Crypto.Protocols.UC.corruptSubmitAttackEnv`, `Cslib.Crypto.Protocols.UC.preemptLatchF`,
  `Cslib.Crypto.Protocols.UC.preemptLatchAttackEnv`, `Cslib.Crypto.Protocols.UC.overwriteSubmitF`,
  `Cslib.Crypto.Protocols.UC.overwriteLatchAttackEnv`: `1`- and `2`-query separation witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_submitLatchAudit_eq`: exact execution-distribution
  faithfulness of `submitLatchAudit` to the underlying `IdealFunctionality`.
* `Cslib.Crypto.Protocols.UC.submitLatchOutcome_succWithin`,
  `Cslib.Crypto.Protocols.UC.submitLatchStep_succWithin`,
  `Cslib.Crypto.Protocols.UC.fbc_submitLatchOutcome_succWithin`,
  `Cslib.Crypto.Protocols.UC.fbc_submitLatchStep_succWithin`: `0`-error concrete `Game.SuccWithin`
  outcome and per-step transition safety guarantees.
* `Cslib.Crypto.Protocols.UC.Computational.execReplyBoundedOn_fbc_bool`: concrete `max 3 rcCtl`
  `ExecReplyBoundedOn` bound for Boolean `fbc`.
* `Cslib.Crypto.Protocols.UC.not_corruptSubmit_outcome_succWithin_lt`,
  `Cslib.Crypto.Protocols.UC.not_preemptLatch_outcome_succWithin_lt`,
  `Cslib.Crypto.Protocols.UC.not_overwriteSubmit_step_succWithin_lt`: `< 1` sharpness separations
  refuting weakened honesty, pre-emption (missing prior submission), and write-once `submitted`
  overwrite variants under `ucWithinCalls`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Computable latch monitors, per-step audit wrapper, and `0`-error `Game.SuccWithin` -/

/-- Lifts single-activation `SubmitLatchRel` preservation of `π κ C` through `execMachine π A κ C`
and any multi-step `runFrom` execution, for every adversary `A`. -/
theorem execMachine_submitLatchRel_of_mem_support_runFrom
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR M α : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (honest : (π κ C).State → Prop) (submitted : (π κ C).State → Option M)
    (outcome : (π κ C).State → Option (Option M))
    (hsingle : ∀ q s r, r ∈ (Machine.closeEval (((π κ C).handle q).run s)).support →
      SubmitLatchRel honest submitted outcome s r.2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (st₀ : (execMachine π A κ C).State) {a : α} {st₁ : (execMachine π A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval ((execMachine π A κ C).runFrom prog st₀)).support) :
    SubmitLatchRel honest submitted outcome st₀.2 st₁.2 :=
  execMachine_invariant_of_mem_support_runFrom π A κ C (SubmitLatchRel honest submitted outcome)
    (SubmitLatchRel.refl _ _ _) (fun hab hbc => hab.trans hbc) hsingle prog st₀ hx

/-- Decidable monitor flagging `true` iff `honest s = true` and `outcome s = some v` does not
equal `some m` for the recorded `submitted s = some m`. -/
@[expose] def latchOutcomeViolation {S M : Type} [DecidableEq M]
    (honest : S → Bool) (submitted : S → Option M) (outcome : S → Option (Option M))
    (s : S) : Bool :=
  match outcome s with
  | none => false
  | some v =>
    honest s &&
      match submitted s, v with
      | some m, some m' => decide (m' ≠ m)
      | _, _ => true

/-- Characterization of `latchOutcomeViolation ... s = false`. -/
theorem latchOutcomeViolation_eq_false_iff {S M : Type} [DecidableEq M]
    (honest : S → Bool) (submitted : S → Option M) (outcome : S → Option (Option M)) (s : S) :
    latchOutcomeViolation honest submitted outcome s = false ↔
      (honest s = true → ∀ v, outcome s = some v → ∃ m, submitted s = some m ∧ v = some m) := by
  dsimp only [latchOutcomeViolation]
  rcases ho : outcome s with _ | (_ | m') <;> cases hh : honest s <;> cases hs : submitted s <;>
    simp

/-- Decidable step monitor checking `honest` invariance, write-once `submitted` and `outcome`,
and honest outcome safety when transitioning from an unlatched `s₁` (`outcome s₁ = none`) to `s₂`.
-/
@[expose] def latchStepViolation {S M : Type} [DecidableEq M]
    (honest : S → Bool) (submitted : S → Option M) (outcome : S → Option (Option M))
    (s₁ s₂ : S) : Bool :=
  (honest s₂ != honest s₁) ||
    (match submitted s₁ with
    | some m => decide (submitted s₂ ≠ some m)
    | none => false) ||
    (match outcome s₁ with
    | some v => decide (outcome s₂ ≠ some v)
    | none => false) ||
    (match outcome s₁ with
    | none => latchOutcomeViolation honest submitted outcome s₂
    | some _ => false)

/-- Any transition satisfying `SubmitLatchRel` passes `latchStepViolation`. -/
theorem latchStepViolation_eq_false_of_rel {S M : Type} [DecidableEq M]
    {honest : S → Bool} {submitted : S → Option M} {outcome : S → Option (Option M)}
    {s₁ s₂ : S} (hrel : SubmitLatchRel (fun s => honest s = true) submitted outcome s₁ s₂) :
    latchStepViolation honest submitted outcome s₁ s₂ = false := by
  have hhon : honest s₂ = honest s₁ := Bool.eq_iff_iff.mpr hrel.honest_iff
  dsimp only [latchStepViolation]
  rw [hhon]
  cases ho : outcome s₁ with
  | none =>
    have hpost := (latchOutcomeViolation_eq_false_iff honest submitted outcome s₂).mpr
      fun hh₂ v hv => hrel.honest_outcome_of_none (hhon ▸ hh₂) ho hv
    cases hs : submitted s₁ <;>
      simp [hpost, fun m (hm : submitted s₁ = some m) => hrel.submitted_mono m hm, hs]
  | some v =>
    cases hs : submitted s₁ <;>
      simp [hrel.outcome_mono v ho,
        fun m (hm : submitted s₁ = some m) => hrel.submitted_mono m hm, hs]

/-- Ghost-instrumented wrapper around `F` carrying a sticky `Bool` flag that becomes `true` as soon
as any single `onInput` or `onBackdoor` activation `(s, s')` triggers
`latchStepViolation honest submitted outcome s s'`. All replies and underlying `F.State` transitions
are forwarded unchanged (see `eval_exec_submitLatchAudit_eq`). -/
@[expose] def submitLatchAudit
    {n : ℕ} {In Out BackQ BackR M : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M)) :
    IdealFunctionality n In Out BackQ BackR where
  State := F.State × Bool
  init κ C := (fun s => (s, false)) <$> F.init κ C
  onInput i x := fun ⟨s, bad⟩ =>
    (fun r => (r.1, (r.2, bad || latchStepViolation honest submitted outcome s r.2))) <$>
      (F.onInput i x).run s
  onBackdoor q := fun ⟨s, bad⟩ =>
    (fun r => (r.1, (r.2, bad || latchStepViolation honest submitted outcome s r.2))) <$>
      (F.onBackdoor q).run s

/-- **Faithfulness of `submitLatchAudit` to `F`:** executing `submitLatchAudit` yields the exact
same output distribution as executing `F` directly for every adversary `A`, corruption set `C`,
environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_submitLatchAudit_eq
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (submitLatchAudit F honest submitted outcome).toProtocol A C Z κ z).eval =
      (exec F.toProtocol A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent
    (submitLatchAudit F honest submitted outcome).toProtocol F.toProtocol A C Z κ z Prod.fst
    ?_ (fun q ⟨s, bad⟩ => ?_)
  · simp only [IdealFunctionality.toProtocol, submitLatchAudit, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def]
    exact PMF.map_id _
  · rcases q with ⟨i, x⟩ | bq <;>
    · simp only [IdealFunctionality.toProtocol, submitLatchAudit, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp, Prod.map, Function.comp_def,
        _root_.id]
      exact PMF.map_id _

/-- Concrete UC `Game` executing `F` with adversary `A` and test `test`, returning
`latchOutcomeViolation honest submitted outcome` on the final state. -/
@[expose] noncomputable def submitLatchOutcomeGame
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (Machine.closeProgram
    (ProbOracleComp.sample (execMachine F.toProtocol A κ test.corrupted).init >>= fun st₀ =>
      (fun (_, (_, st₁)) => latchOutcomeViolation honest submitted outcome st₁) <$>
        (execMachine F.toProtocol A κ test.corrupted).runFrom (test.env κ test.aux) st₀)).eval

/-- Concrete UC `Game` executing the per-step ghost monitor `submitLatchAudit` around `F` with
adversary `A` and test `test`, returning `true` iff some intermediate `onInput` or `onBackdoor`
activation along the execution triggered `latchStepViolation honest submitted outcome`. -/
@[expose] noncomputable def submitLatchStepGame
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  let FA := submitLatchAudit F honest submitted outcome
  (Machine.closeProgram
    (ProbOracleComp.sample (execMachine FA.toProtocol A κ test.corrupted).init >>= fun st₀ =>
      (fun (_, (_, st₁)) => st₁.2) <$>
        (execMachine FA.toProtocol A κ test.corrupted).runFrom (test.env κ test.aux) st₀)).eval

private theorem submitLatchGame_eq_pure_false_of_forall
    {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (obs : F.State → F.State → Bool)
    (hobs : ∀ st₀ ∈ (execMachine F.toProtocol A κ test.corrupted).init.eval.support,
      ∀ (a : Bool) (st₁ : (execMachine F.toProtocol A κ test.corrupted).State),
        (a, st₁) ∈ (Machine.closeEval
          ((execMachine F.toProtocol A κ test.corrupted).runFrom
            (test.env κ test.aux) st₀)).support →
        obs st₀.2 st₁.2 = false) :
    (Machine.closeProgram
      (ProbOracleComp.sample (execMachine F.toProtocol A κ test.corrupted).init >>= fun st₀ =>
        (fun (_, (_, st₁)) => obs st₀.2 st₁) <$>
          (execMachine F.toProtocol A κ test.corrupted).runFrom
            (test.env κ test.aux) st₀)).eval = PMF.pure false := by
  change Machine.closeEval _ = PMF.pure false
  rw [Machine.closeEval_bind, Machine.closeEval_sample]
  refine PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  rw [Machine.closeEval_map]
  refine PMF.map_eq_pure_iff.2 ?_
  rintro ⟨a, sA, st₁⟩ hrun
  exact hobs st₀ hst₀ a (sA, st₁) hrun

/-- Exact `PMF.pure false` evaluation for `submitLatchOutcomeGame` whenever initial states start
unlatched (`outcome s₀ = none`) and every activation of `F` preserves `SubmitLatchRel` at
`(κ, test.corrupted)`. -/
theorem submitLatchOutcomeGame_eq_pure_false
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (hInit : ∀ s₀, s₀ ∈ (F.init κ test.corrupted).eval.support → outcome s₀ = none)
    (hStep : ∀ q s r,
      r ∈ (Machine.closeEval (((F.toProtocol κ test.corrupted).handle q).run s)).support →
      SubmitLatchRel (fun st => honest st = true) submitted outcome s r.2) :
    submitLatchOutcomeGame F honest submitted outcome A test κ = PMF.pure false := by
  refine submitLatchGame_eq_pure_false_of_forall F A test κ
    (fun _ s₁ => latchOutcomeViolation honest submitted outcome s₁) ?_
  intro st₀ hst₀ a st₁ hrun
  have hst₀' := (mem_support_execMachine_init hst₀).2
  change st₀.2 ∈ (F.init κ test.corrupted).eval.support at hst₀'
  have hrel := execMachine_submitLatchRel_of_mem_support_runFrom F.toProtocol A κ test.corrupted
    (fun st => honest st = true) submitted outcome hStep
    (test.env κ test.aux) st₀ hrun
  exact (latchOutcomeViolation_eq_false_iff honest submitted outcome st₁.2).mpr
    (fun hh₁ v hv => hrel.honest_outcome_of_none (hrel.honest_iff.mp hh₁)
      (hInit st₀.2 hst₀') hv)

/-- Unconditional `0`-error concrete `Game.SuccWithin` outcome safety for any
`SubmitLatchRel`-preserving ideal functionality `F`. -/
theorem submitLatchOutcome_succWithin
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} {Resource : Type*} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (hInit : ∀ κ C s₀, s₀ ∈ (F.init κ C).eval.support → outcome s₀ = none)
    (hStep : ∀ κ C q s r,
      r ∈ (Machine.closeEval (((F.toProtocol κ C).handle q).run s)).support →
      SubmitLatchRel (fun st => honest st = true) submitted outcome s r.2)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop) :
    Game.SuccWithin (submitLatchOutcomeGame F honest submitted outcome A) Within
      (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ test _ =>
    submitLatchOutcomeGame_eq_pure_false F honest submitted outcome A test κ
      (hInit κ test.corrupted) (hStep κ test.corrupted)

/-- Exact `PMF.pure false` evaluation for the per-step `submitLatchStepGame` whenever every
activation of `F` preserves `SubmitLatchRel` at `(κ, test.corrupted)`. -/
theorem submitLatchStepGame_eq_pure_false
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (hStep : ∀ q s r,
      r ∈ (Machine.closeEval (((F.toProtocol κ test.corrupted).handle q).run s)).support →
      SubmitLatchRel (fun st => honest st = true) submitted outcome s r.2) :
    submitLatchStepGame F honest submitted outcome A test κ = PMF.pure false := by
  let FA := submitLatchAudit F honest submitted outcome
  refine submitLatchGame_eq_pure_false_of_forall FA A test κ (fun _ s₁ => s₁.2) fun st₀ hst₀ _ _
    hrun => ?_
  have hinit : st₀.2.2 = false := by
    have h₀ : (st₀.2 : F.State × Bool) ∈
        ((fun s => (s, false)) <$> F.init κ test.corrupted).eval.support :=
      (mem_support_execMachine_init hst₀).2
    supp_cases h₀ [ProbComp.eval_map] with ⟨_, _, hs₀⟩
    exact (congrArg Prod.snd hs₀).symm
  refine execMachine_invariant_of_mem_support_runFrom FA.toProtocol A κ test.corrupted
    (fun s₁ s₂ => s₁.2 = false → s₂.2 = false) (fun _ h => h) (fun hab hbc h => hbc (hab h))
    (fun q ⟨s, bad⟩ r hr hbad => ?_) (test.env κ test.aux) st₀ hrun hinit
  have hstep_map {β : Type} {c : ProbComp (β × F.State)} {r' : β × (F.State × Bool)}
      (hm : r' ∈ (Machine.closeEval (ProbOracleComp.sample
        ((fun p : β × F.State =>
          (p.1, (p.2, bad || latchStepViolation honest submitted outcome s p.2))) <$> c))).support)
      (hc : ∀ p ∈ c.eval.support,
        SubmitLatchRel (fun st => honest st = true) submitted outcome s p.2) :
      r'.2.2 = false := by
    supp_cases hm [Machine.closeEval_sample, ProbComp.eval_map] with ⟨p, hp, rfl⟩
    simp [show bad = false from hbad, latchStepViolation_eq_false_of_rel (hc p hp)]
  rcases q with ⟨i, x⟩ | bq <;>
    exact hstep_map hr fun p hp =>
      hStep _ s p (by change p ∈ (Machine.closeEval (ProbOracleComp.sample _)).support
                      rwa [Machine.closeEval_sample])

/-- Unconditional `0`-error concrete `Game.SuccWithin` per-step transition safety for any
`SubmitLatchRel`-preserving ideal functionality `F`. -/
theorem submitLatchStep_succWithin
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} {Resource : Type*} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (hStep : ∀ κ C q s r,
      r ∈ (Machine.closeEval (((F.toProtocol κ C).handle q).run s)).support →
      SubmitLatchRel (fun st => honest st = true) submitted outcome s r.2)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop) :
    Game.SuccWithin (submitLatchStepGame F honest submitted outcome A) Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ test _ =>
    submitLatchStepGame_eq_pure_false F honest submitted outcome A test κ (hStep κ test.corrupted)

/-! ### 2. Instantiation on `fbc` (`BroadcastStepRel`) -/

private theorem fbc_handle_submitLatchRel {n : ℕ} {M : Type} (sender : Fin n) (κ : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × BroadcastInput M) ⊕ BroadcastBackQ n M)
    (s : BroadcastState n M)
    {r : protocolSpec n (BroadcastInput M) (BroadcastOutput M)
        (BroadcastBackQ n M) (BroadcastBackR n M) q × BroadcastState n M}
    (hr : r ∈ (Machine.closeEval ((((fbc n sender M).toProtocol κ C).handle q).run s)).support) :
    SubmitLatchRel (fun st => !st.senderCorrupt = true)
      BroadcastState.submitted BroadcastState.outcome s r.2 := by
  have hrel : BroadcastStepRel s r.2 := by
    rcases q with ⟨i, x⟩ | bq
    · have h : r ∈
          (Machine.closeEval (ProbOracleComp.sample (pure (s.onInput sender i x)))).support := hr
      exact (Machine.mem_support_closeEval_pure.mp (ProbOracleComp.sample_pure _ ▸ h)) ▸
        broadcastStepRel_onInput sender i x s
    · have h : r ∈
          (Machine.closeEval (ProbOracleComp.sample (pure (s.onBackdoor bq)))).support := hr
      exact (Machine.mem_support_closeEval_pure.mp (ProbOracleComp.sample_pure _ ▸ h)) ▸
        broadcastStepRel_onBackdoor bq s
  exact ⟨by rw [Bool.not_eq_true', Bool.not_eq_true']; exact hrel.honest_iff,
    hrel.submitted_mono, hrel.outcome_mono,
    fun h => hrel.honest_outcome (by rwa [Bool.not_eq_true'] at h)⟩

/-- `fbc` never triggers `latchOutcomeViolation` (`PMF.pure false`) for any adversary `A` and
test `test`. -/
theorem fbc_submitLatchOutcomeGame_eq_pure_false {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    submitLatchOutcomeGame (fbc n sender M) (fun st => !st.senderCorrupt)
      BroadcastState.submitted BroadcastState.outcome A test κ = PMF.pure false :=
  submitLatchOutcomeGame_eq_pure_false (fbc n sender M) (fun st => !st.senderCorrupt)
    BroadcastState.submitted BroadcastState.outcome A test κ
    (fun s₀ hs₀ => by
      simp only [fbc, ProbComp.eval_pure, PMF.support_pure] at hs₀
      subst hs₀
      rfl)
    (fun q s _ hr => fbc_handle_submitLatchRel sender κ test.corrupted q s hr)

/-- Unconditional `0`-error concrete `Game.SuccWithin` latch outcome safety for `fbc` over
arbitrary adversary `A`, `{Resource}`, and `Within`. -/
theorem fbc_submitLatchOutcome_succWithin {n : ℕ} {M AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (submitLatchOutcomeGame (fbc n sender M) (fun st => !st.senderCorrupt)
        BroadcastState.submitted BroadcastState.outcome A)
      Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun _ _ _ _ =>
    fbc_submitLatchOutcomeGame_eq_pure_false sender A _ _

/-- `fbc` never triggers `latchStepViolation` (`PMF.pure false`) for any adversary `A` and
test `test` (including when `sender ∈ test.corrupted`). -/
theorem fbc_submitLatchStepGame_eq_pure_false {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    submitLatchStepGame (fbc n sender M) (fun st => !st.senderCorrupt)
      BroadcastState.submitted BroadcastState.outcome A test κ = PMF.pure false :=
  submitLatchStepGame_eq_pure_false (fbc n sender M) (fun st => !st.senderCorrupt)
    BroadcastState.submitted BroadcastState.outcome A test κ
    (fun q s _ hr => fbc_handle_submitLatchRel sender κ test.corrupted q s hr)

/-- Unconditional `0`-error concrete `Game.SuccWithin` latch transition safety for `fbc` over
arbitrary adversary `A`, `{Resource}`, `Within`, and static corruption set `C`. -/
theorem fbc_submitLatchStep_succWithin {n : ℕ} {M AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (submitLatchStepGame (fbc n sender M) (fun st => !st.senderCorrupt)
        BroadcastState.submitted BroadcastState.outcome A)
      Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun _ _ _ _ =>
    fbc_submitLatchStepGame_eq_pure_false sender A _ _

/-! ### 3. Boolean `fbc` `WordPort` adapters and `ExecReplyBoundedOn` bound -/

open Turing.MultiTapeTM

/-- Equivalence between `BroadcastInput Bool` and `Option Bool` (`poll` ↦ `none`,
`broadcast m` ↦ `some m`). -/
port_equiv BroadcastInput.equivOption : BroadcastInput Bool ≃ Option Bool where
  | .poll <=> none
  | .broadcast m <=> some m

/-- Equivalence between `BroadcastOutput Bool` and `Option Bool` (`delivered m` ↦ `m`). -/
port_equiv BroadcastOutput.equivOption : BroadcastOutput Bool ≃ Option Bool where
  | .delivered m <=> m

/-- Total polynomial-time `WordPort` for Boolean `fbc` per-party inputs and outputs. -/
@[expose] def broadcastBoolInputPort : WordPort (BroadcastInput Bool) (BroadcastOutput Bool) :=
  .ofDecoder ((Decoder.option .bool).mapEquiv BroadcastInput.equivOption)
    ((Decoder.option .bool).mapEquiv BroadcastOutput.equivOption)

/-- Total polynomial-time `WordPort` for `n`-party Boolean `fbc` party queries and replies. -/
@[expose] def broadcastBoolPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × BroadcastInput Bool) (Option (BroadcastOutput Bool)) :=
  WordPort.party broadcastBoolInputPort

/-- Every `broadcastBoolPartyPort` reply encodes in at most `3` bits. -/
theorem broadcastBoolPartyPort_reply_length_le (n : ℕ) [NeZero n]
    (r : Option (BroadcastOutput Bool)) :
    ((broadcastBoolPartyPort n).reply r).length ≤ 3 := by
  dsimp only [broadcastBoolPartyPort, WordPort.party, broadcastBoolInputPort, WordPort.ofDecoder]
  rcases r with _ | ⟨_ | (_ | _)⟩ <;> decide

namespace Computational

/-- Whenever `control : WordPort AdvQ AdvR` replies fit within `rcCtl` bits,
`execMachine (fbc n sender Bool).toProtocol A κ C` satisfies `ExecReplyBoundedOn` with reply bound
`max 3 rcCtl`. -/
theorem execReplyBoundedOn_fbc_bool {n : ℕ} [NeZero n] {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR} {rcCtl : ℕ}
    (hCtl : ∀ r : AdvR, (control.reply r).length ≤ rcCtl)
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ n Bool) (BroadcastBackR n Bool) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) :
    ExecReplyBoundedOn (broadcastBoolPartyPort n) control
      (fbc n sender Bool).toProtocol A κ C (max 3 rcCtl) := by
  refine execReplyBoundedOn_of_forall (fbc n sender Bool).toProtocol A κ C fun q r => ?_
  rcases q with ⟨i, x⟩ | aq
  · change ((broadcastBoolPartyPort n).reply r).length ≤ max 3 rcCtl
    exact (broadcastBoolPartyPort_reply_length_le n r).trans (le_max_left 3 rcCtl)
  · change (control.reply r).length ≤ max 3 rcCtl
    exact (hCtl r).trans (le_max_right 3 rcCtl)

end Computational

/-! ### 4. Concrete sharpness and separation witnesses -/

private theorem submitLatchGame_dummyAdversary
    {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (obs : F.State → Bool) (s₀ : F.State)
    (C : Finset (Fin n)) (κ : ℕ)
    (hFinit : (F.init κ C).eval = PMF.pure s₀)
    (env : Environment n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (aux : List Bool) :
    (Machine.closeProgram
      (ProbOracleComp.sample (execMachine F.toProtocol (dummyAdversary n _ _) κ C).init >>=
        fun st₀ =>
          (fun (_, (_, st₁)) => obs st₁) <$>
            (execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
              (env κ aux) st₀)).eval =
      (Machine.closeEval
        ((corruptRouter C (F.toProtocol κ C)).runFrom (env κ aux) s₀)).map
        (fun res => obs res.2) := by
  change Machine.closeEval _ = _
  rw [Machine.closeEval_bind, Machine.closeEval_sample]
  simp only [Machine.closeEval_map]
  refine (eval_execMachine_dummyAdversary_runFrom F.toProtocol κ C (env κ aux)
    (fun p => obs p.2)).trans ?_
  exact (congrArg (PMF.bind · _) hFinit).trans (PMF.pure_bind _ _)

private theorem not_succWithin_of_pure_true
    {n : ℕ} {In Out AdvQ AdvR : Type} {G : UCTest n In Out AdvQ AdvR → ℕ → Game}
    {κ q : ℕ} {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ q < 1)
    (test : UCTest n In Out AdvQ AdvR) (hcall : ucWithinCalls κ q test)
    (hgame : G test κ = PMF.pure true) :
    ¬ Game.SuccWithin G ucWithinCalls ε :=
  Game.SuccWithin.not_of_lt κ q test hcall (by rw [hgame]; simpa [Game.succProbability] using hε)

/-- Concrete transition witness proving `honest` cannot be dropped from `SubmitLatchRel`:
against `BroadcastState` with `senderCorrupt = true` and `submitted = some true`,
`.corruptBroadcast (some false)` preserves `BroadcastStepRel`, yet violates
`SubmitLatchRel (fun _ => true)` and triggers `latchOutcomeViolation (fun _ => true) = true`. -/
theorem fbc_corruptLatch_step_not_honestSubmitLatchRel :
    let s₁ : BroadcastState 1 Bool := { senderCorrupt := true, submitted := some true }
    let s₂ := (s₁.onBackdoor (.corruptBroadcast (some false))).2
    BroadcastStepRel s₁ s₂ ∧
      ¬ SubmitLatchRel (fun _ => true) BroadcastState.submitted BroadcastState.outcome s₁ s₂ ∧
      latchOutcomeViolation (fun _ => true) BroadcastState.submitted BroadcastState.outcome s₂ =
        true := by
  intro s₁ s₂
  refine ⟨broadcastStepRel_onBackdoor (.corruptBroadcast (some false)) s₁, fun hrel => ?_, ?_⟩
  · have := hrel.honest_outcome rfl (fun _ hv => by simp [s₁] at hv) (some false) (by
      simp [s₂, BroadcastState.onBackdoor, s₁])
    simp [s₂, BroadcastState.onBackdoor, s₁] at this
  · decide

/-- `1`-query UC attack environment against `fbc 1 0 Bool` at `C = {0}` latching `some (some false)`
when no honest submission exists. -/
@[expose] def corruptSubmitAttackEnv :
    Environment 1 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 1 (BroadcastInput Bool) (BroadcastBackQ 1 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 1 Bool)) :=
  fun _ _ => do
    let _ ← queryAdv (Sum.inr (.corruptBroadcast (some false)))
    return false

/-- `corruptSubmitAttackEnv` makes at most `1` call (`ucWithinCalls κ 1`). -/
theorem corruptSubmitAttackEnv_ucWithinCalls (κ : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    ucWithinCalls κ 1 ⟨C, corruptSubmitAttackEnv, aux⟩ :=
  (OracleComp.IsCostBounded.query _).bind (fun _ => OracleComp.IsCostBounded.pure _ 0)

/-- Against `fbc 1 0 Bool` at `C = {0}` with weakened predicate `fun _ => true`,
`corruptSubmitAttackEnv` wins `submitLatchOutcomeGame` with probability `1`, refuting any
`Game.SuccWithin` bound `< 1` at `1` call under `ucWithinCalls`. -/
theorem not_corruptSubmit_outcome_succWithin_lt (κ : ℕ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 1 < 1) :
    ¬ Game.SuccWithin
        (submitLatchOutcomeGame (fbc 1 0 Bool) (fun _ => true)
          BroadcastState.submitted BroadcastState.outcome (dummyAdversary 1 _ _))
        ucWithinCalls ε := by
  refine not_succWithin_of_pure_true hε ⟨{0}, corruptSubmitAttackEnv, []⟩
    (corruptSubmitAttackEnv_ucWithinCalls κ {0} []) ?_
  refine (submitLatchGame_dummyAdversary (fbc 1 0 Bool)
    (fun s₁ => latchOutcomeViolation (fun _ => true)
      BroadcastState.submitted BroadcastState.outcome s₁)
    { senderCorrupt := true } {0} κ (by simp [fbc]) corruptSubmitAttackEnv []).trans ?_
  uc_norm [corruptSubmitAttackEnv, queryAdv, corruptRouter, routeNet,
    IdealFunctionality.toProtocol, fbc, BroadcastState.onBackdoor, StateT.run,
    latchOutcomeViolation, Finset.mem_singleton, Option.isNone_none]

/-- Pre-emptive faulty broadcast functionality that preserves `!s.senderCorrupt ∧ s.outcome.isNone`
but drops the prior-submission precondition (`s.submitted = some m`) on `.finalize`, latching
`outcome := some s.submitted` (hence `some none` when `s.submitted = none` and `sender ∉ C`). -/
@[expose] def preemptLatchF (n : ℕ) (sender : Fin n) (M : Type) :
    IdealFunctionality n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) :=
  { fbc n sender M with
    onBackdoor := fun q s =>
      match q with
      | .finalize =>
        if !s.senderCorrupt ∧ s.outcome.isNone then
          pure (.ack, { s with outcome := some s.submitted })
        else pure (.ack, s)
      | _ => pure (s.onBackdoor q) }

/-- A single `.finalize` step on `preemptLatchF` from the honest initial state violates
`SubmitLatchRel`. -/
theorem preemptStep_not_submitLatchRel :
    let s₀ : BroadcastState 1 Bool := { senderCorrupt := false }
    let s₁ : BroadcastState 1 Bool := { senderCorrupt := false, outcome := some none }
    ¬ SubmitLatchRel (fun st => !st.senderCorrupt = true)
      BroadcastState.submitted BroadcastState.outcome s₀ s₁ := by
  intro s₀ s₁ hrel
  have := hrel.honest_outcome rfl (fun _ hv => by simp [s₀] at hv) none rfl
  simp [s₁] at this

/-- `1`-query honest-sender attack environment pre-empting `preemptLatchF` via `.finalize`. -/
@[expose] def preemptLatchAttackEnv :
    Environment 1 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 1 (BroadcastInput Bool) (BroadcastBackQ 1 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 1 Bool)) :=
  fun _ _ => do
    let _ ← queryAdv (Sum.inr .finalize)
    return false

/-- `preemptLatchAttackEnv` makes at most `1` call (`ucWithinCalls κ 1`). -/
theorem preemptLatchAttackEnv_ucWithinCalls (κ : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    ucWithinCalls κ 1 ⟨C, preemptLatchAttackEnv, aux⟩ :=
  (OracleComp.IsCostBounded.query _).bind (fun _ => OracleComp.IsCostBounded.pure _ 0)

/-- Against `preemptLatchF 1 0 Bool` at `C = ∅`, `preemptLatchAttackEnv` wins
`submitLatchOutcomeGame` with probability `1`, refuting any `Game.SuccWithin` bound `< 1` at `1`
call under `ucWithinCalls`. -/
theorem not_preemptLatch_outcome_succWithin_lt (κ : ℕ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 1 < 1) :
    ¬ Game.SuccWithin
        (submitLatchOutcomeGame (preemptLatchF 1 0 Bool) (fun st => !st.senderCorrupt)
          BroadcastState.submitted BroadcastState.outcome (dummyAdversary 1 _ _))
        ucWithinCalls ε := by
  refine not_succWithin_of_pure_true hε ⟨∅, preemptLatchAttackEnv, []⟩
    (preemptLatchAttackEnv_ucWithinCalls κ ∅ []) ?_
  refine (submitLatchGame_dummyAdversary (preemptLatchF 1 0 Bool)
    (fun s₁ => latchOutcomeViolation (fun st => !st.senderCorrupt)
      BroadcastState.submitted BroadcastState.outcome s₁)
    { senderCorrupt := false } ∅ κ (by simp [preemptLatchF, fbc])
    preemptLatchAttackEnv []).trans ?_
  uc_norm [preemptLatchAttackEnv, queryAdv, corruptRouter, routeNet,
    IdealFunctionality.toProtocol, preemptLatchF, fbc, StateT.run,
    latchOutcomeViolation, Option.isNone_none, Bool.not_false, and_self, ↓reduceIte,
    ProbComp.eval_pure]

/-- Overwriting faulty broadcast functionality that preserves `s.outcome.isNone` and drops only the
write-once `s.submitted.isNone` guard on `.broadcast`. -/
@[expose] def overwriteSubmitF (n : ℕ) (sender : Fin n) (M : Type) :
    IdealFunctionality n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) :=
  { fbc n sender M with
    onInput := fun i x s =>
      match x with
      | .broadcast m =>
        if i = sender ∧ s.outcome.isNone then pure (none, { s with submitted := some m })
        else pure (none, s)
      | .poll => pure (s.onInput sender i .poll) }

/-- Overwriting `submitted := some false` after `submitted = some true` violates
`SubmitLatchRel.submitted_mono`. -/
theorem overwriteStep_not_submitLatchRel :
    let s₁ : BroadcastState 1 Bool := { senderCorrupt := false, submitted := some true }
    let s₂ : BroadcastState 1 Bool := { senderCorrupt := false, submitted := some false }
    ¬ SubmitLatchRel (fun st => !st.senderCorrupt = true)
      BroadcastState.submitted BroadcastState.outcome s₁ s₂ := by
  intro s₁ s₂ hrel
  have := hrel.submitted_mono true rfl
  simp [s₂] at this

/-- `2`-query honest-sender environment submitting `true` and then overwriting `submitted` with
`false` while `outcome` remains `none`. -/
@[expose] def overwriteLatchAttackEnv :
    Environment 1 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 1 (BroadcastInput Bool) (BroadcastBackQ 1 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 1 Bool)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.broadcast true)
    let _ ← queryParty 0 (.broadcast false)
    return false

/-- `overwriteLatchAttackEnv` makes at most `2` calls (`ucWithinCalls κ 2`). -/
theorem overwriteLatchAttackEnv_ucWithinCalls (κ : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    ucWithinCalls κ 2 ⟨C, overwriteLatchAttackEnv, aux⟩ :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Against `overwriteSubmitF 1 0 Bool` at `C = ∅`, `overwriteLatchAttackEnv` triggers the
`submitted_mono` branch of `latchStepViolation` on its second query and wins `submitLatchStepGame`
with probability `1`, refuting any `Game.SuccWithin` bound `< 1` at `2` calls under
`ucWithinCalls`. -/
theorem not_overwriteSubmit_step_succWithin_lt (κ : ℕ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 2 < 1) :
    ¬ Game.SuccWithin
        (submitLatchStepGame (overwriteSubmitF 1 0 Bool) (fun st => !st.senderCorrupt)
          BroadcastState.submitted BroadcastState.outcome (dummyAdversary 1 _ _))
        ucWithinCalls ε := by
  refine not_succWithin_of_pure_true hε ⟨∅, overwriteLatchAttackEnv, []⟩
    (overwriteLatchAttackEnv_ucWithinCalls κ ∅ []) ?_
  refine (submitLatchGame_dummyAdversary
    (submitLatchAudit (overwriteSubmitF 1 0 Bool) (fun st => !st.senderCorrupt)
      BroadcastState.submitted BroadcastState.outcome)
    (fun st₁ => st₁.2) ({ senderCorrupt := false }, false) ∅ κ
    (by simp [submitLatchAudit, overwriteSubmitF, fbc]) overwriteLatchAttackEnv []).trans ?_
  uc_norm [overwriteLatchAttackEnv, queryParty, corruptRouter, IdealFunctionality.toProtocol,
    submitLatchAudit, overwriteSubmitF, fbc, StateT.run, latchStepViolation, latchOutcomeViolation,
    Finset.notMem_empty, Option.isNone_none, and_self, ↓reduceIte, ProbComp.eval_pure,
    ProbOracleComp.sample_pure, Machine.closeEval_pure]

end Cslib.Crypto.Protocols.UC
