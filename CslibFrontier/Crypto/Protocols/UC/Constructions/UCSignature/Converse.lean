/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ConverseEnv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Existential unforgeability from computational UC emulation of `fsig`

This module proves the unforgeability case (III) of the necessity (converse) direction of Canetti's
characterization of UC signatures ([Canetti2004], August 15, 2004 revision, §2.3, Definition 1 and
Theorem 2, pp. 12–13), adapted to this library's typed, pull-based, profile-restricted, uniform
strict polynomial-time UC emulation model (`Computational.EmulatesOn`, tracked in #6043, #5293,
and #8377). No implication to or from interactive Turing machine UC security ([Canetti2020]) is
claimed.

In Canetti's §2.3 necessity proof, UC realization also yields completeness and verification
consistency. Here, `WordSignatureScheme` already supplies perfect completeness
(`WordSignatureScheme.verify_sign`) and verification consistency (deterministic
`WordSignatureScheme.verify`), and further restricts the class of schemes to stateless signing and
uniform strict word-level PPT. The emulation premise is the pull-based, profile-restricted analogue
of the source premise, with the reduction proving that `sigForgerEnv forger` meets the reply-length
cap (`SigReplyFit`) and `dummyAdversary` satisfies `Computational.AdversaryCap`.

Using the shared typed signing handler `sigForgerSignHandler`, the environment `sigForgerEnv`, and
its strict-PPT certificate `isPPT_sigForgerEnv` from
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/ConverseEnv.lean` at `C = ∅` with
`dummyAdversary` and the constant auxiliary-input sampler `fun _ => pure []`:

* In the real execution of `sigProtocol S`, the output law equals `(S.eufCmaGame forger κ).eval`
  (`eval_exec_sigProtocol_sigForgerEnv`).
* In the ideal execution of `fsig.toProtocol` with any simulator (no efficiency assumption on the
  simulator), a local invariant tracking `signerCorrupt`, `vk`, `pendingSign`, `signedPairs`,
  `pendingVerify`, and `verifyOut` forces the output law to be `PMF.pure false`
  (`eval_exec_fsig_sigForgerEnv`).
* For every uniform strict oracle-PPT `forger`, polynomial length bounds on `S.keyGen`, `forger`'s
  queries, and `S.sign` yield `SigReplyFit` for `sigProtocol S` with no extra length assumption on
  `S`, so computational UC emulation implies `S.EUFCMA` (`eufCma_of_emulatesOn`).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_sigProtocol_sigForgerEnv`: real-world output law equals
  `(S.eufCmaGame forger κ).eval`.
* `Cslib.Crypto.Protocols.UC.eval_exec_fsig_sigForgerEnv`: ideal-world output law against any
  simulator equals `PMF.pure false`.
* `Cslib.Crypto.Protocols.UC.eufCma_of_emulatesOn`: computational UC emulation of `fsig.toProtocol`
  by `sigProtocol S` at `sigRealNetPort` implies `S.EUFCMA`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision, Sections 2.2 and 2.3 (Definition 1 and Theorem 2, necessity direction,
  unforgeability case (III), pp. 12–13).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.3.
* [S. Goldwasser, S. Micali, R. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 13.1 (Attack Game 13.1 and Definition 13.2).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

private abbrev SigRealQ : Type := RoutedNetQ 2 SigInput SigNetQ
private abbrev SigRealR : Type := RoutedNetR SigOutput Unit
private abbrev SigIdealQ : Type := RoutedNetQ 2 SigInput SigBackQ
private abbrev SigIdealR : Type := RoutedNetR SigOutput SigBackR
private abbrev SigExecSpec := execSpec 2 SigInput SigOutput SigRealQ SigRealR
private abbrev SigRealState : Type := SigSlots × (List Bool × List Bool) × Bool

/-! ### Exact equality in the real execution -/

/-- Closed step distribution of `corruptRouter ∅ (sigProtocol S κ ∅)` on `SigRealState`. -/
private noncomputable def realEnvStep (S : WordSignatureScheme) (κ : ℕ)
    (q : (Fin 2 × SigInput) ⊕ SigRealQ) (st : SigRealState) :
    PMF (SigExecSpec q × SigRealState) :=
  Machine.closeEval (((corruptRouter ∅ (sigProtocol S κ ∅)).handle q).run st)

/-- Unfold one closed step of `corruptRouter ∅ (sigProtocol S κ ∅)`. -/
local macro "real_step" : tactic => `(tactic| (
  simp only [realEnvStep, corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _),
    corruptRouter_handle_inr_inr, StateT.run_map]
  simp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
    sigResource, Machine.comp, StateT.run, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, Machine.runFrom_sample, Machine.runFrom_map, Machine.closeEval_map,
    Machine.closeEval_bind, Machine.closeEval_pure, Machine.closeEval_sample, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_map, SigSlots.onInput, SigSlots.onSigner,
    SigSlots.onVerifier, Option.isNone_none, Option.isSome_some, Option.map_some,
    Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, map_pure, map_bind, pure_bind,
    bind_assoc, PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.bind_bind, PMF.map_comp,
    Function.comp_def, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]))

private theorem realEnvStep_keyGen (S : WordSignatureScheme) (κ : ℕ) (pk sk : List Bool) :
    realEnvStep S κ (.inl (0, .keyGen)) ({}, (pk, sk), false) =
      PMF.pure (none, ({ keyGenPending := true }, (pk, sk), false)) := by real_step; rfl

private theorem realEnvStep_tickKeyGen (S : WordSignatureScheme) (κ : ℕ) (pk sk : List Bool) :
    realEnvStep S κ (.inr (.inr .tickKeyGen)) ({ keyGenPending := true }, (pk, sk), false) =
      PMF.pure (.inr (), ({}, (pk, sk), true)) := by real_step; rfl

private theorem realEnvStep_pollKey (S : WordSignatureScheme) (κ : ℕ) (pk sk : List Bool) :
    realEnvStep S κ (.inl (0, .pollKey)) ({}, (pk, sk), true) =
      PMF.pure (some (.key pk), ({}, (pk, sk), true)) := by real_step; rfl

private theorem realEnvStep_sign (S : WordSignatureScheme) (κ : ℕ) (pk sk msg : List Bool)
    (so : Option (List Bool)) :
    realEnvStep S κ (.inl (0, .sign msg)) ({ sigOut := so }, (pk, sk), true) =
      PMF.pure (none, ({ pendingSign := some msg, sigOut := none }, (pk, sk), true)) := by
  real_step; rfl

private theorem realEnvStep_tickSign (S : WordSignatureScheme) (κ : ℕ) (pk sk msg : List Bool) :
    realEnvStep S κ (.inr (.inr .tickSign))
        ({ pendingSign := some msg, sigOut := none }, (pk, sk), true) =
      (S.sign sk msg).eval.map fun sig => (.inr (), ({ sigOut := some sig }, (pk, sk), true)) := by
  unfold realEnvStep
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  simp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
    sigResource, Machine.comp, StateT.run, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, ↓reduceIte, map_pure, map_bind, pure_bind, bind_assoc]
  erw [Machine.closeEval_map, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun sig => ?_)).trans (PMF.bind_pure_comp _ _)
  erw [Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem realEnvStep_pollSign (S : WordSignatureScheme) (κ : ℕ) (pk sk sig : List Bool) :
    realEnvStep S κ (.inl (0, .pollSign)) ({ sigOut := some sig }, (pk, sk), true) =
      PMF.pure (some (.signature sig), ({ sigOut := some sig }, (pk, sk), true)) := by
  real_step; rfl

private theorem realEnvStep_verify (S : WordSignatureScheme) (κ : ℕ) (pk sk msg sig : List Bool)
    (so : Option (List Bool)) :
    realEnvStep S κ (.inl (1, .verify pk msg sig)) ({ sigOut := so }, (pk, sk), true) =
      PMF.pure (none, ({ sigOut := so, pendingVerify := some (pk, msg, sig) }, (pk, sk), true)) :=
  by real_step; rfl

private theorem realEnvStep_tickVerify (S : WordSignatureScheme) (κ : ℕ)
    (pk sk msg sig : List Bool) (so : Option (List Bool)) :
    realEnvStep S κ (.inr (.inr .tickVerify))
        ({ sigOut := so, pendingVerify := some (pk, msg, sig) }, (pk, sk), true) =
      PMF.pure (.inr (),
        ({ sigOut := so, verifyOut := some (S.verify pk msg sig) }, (pk, sk), true)) := by
  real_step; rfl

private theorem realEnvStep_pollVerify (S : WordSignatureScheme) (κ : ℕ) (pk sk : List Bool)
    (so : Option (List Bool)) (ok : Bool) :
    realEnvStep S κ (.inl (1, .pollVerify)) ({ sigOut := so, verifyOut := some ok }, (pk, sk),
        true) =
      PMF.pure (some (.verified ok), ({ sigOut := so, verifyOut := some ok }, (pk, sk), true)) := by
  real_step; rfl

private theorem realInit_eval (S : WordSignatureScheme) (κ : ℕ) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).init.eval : PMF SigRealState) =
      (S.keyGen κ).eval.bind fun keys => PMF.pure (({} : SigSlots), keys, false) := by
  simp only [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
    Machine.comp, sigHybrid, sigResource, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]

private theorem runWith_sigForgerSignHandler_real (S : WordSignatureScheme) (κ : ℕ)
    (pk sk : List Bool) (so : Option (List Bool)) (req : Unit × List Bool)
    (log : List (List Bool)) :
    ProbOracleComp.runWith (realEnvStep S κ) (sigForgerSignHandler req log)
        ({ sigOut := so }, (pk, sk), true) =
      (S.sign sk req.2).eval.map fun sig =>
        ((sig, req.2 :: log), ({ sigOut := some sig }, (pk, sk), true)) := by
  simp only [sigForgerSignHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, realEnvStep_sign, realEnvStep_tickSign, PMF.pure_bind,
    PMF.bind_map, Function.comp_def]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun sig => ?_)
  simp only [realEnvStep_pollSign, PMF.pure_bind]; rfl

/-- In the real execution of `sigProtocol S` with the dummy adversary and `C = ∅`,
`sigForgerEnv forger` reproduces the exact output distribution of `S.eufCmaGame forger κ`. -/
theorem eval_exec_sigProtocol_sigForgerEnv (S : WordSignatureScheme) (forger : Forger)
    (κ : ℕ) (z : List Bool) :
    (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ (sigForgerEnv forger) κ z).eval =
      (S.eufCmaGame forger κ).eval := by
  rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
  let f : SigRealState → PMF Bool := fun s =>
    (ProbOracleComp.runWith (realEnvStep S κ) (sigForgerEnv forger κ z) s).map Prod.fst
  refine (congrArg (fun p : PMF SigRealState => p.bind f) (realInit_eval S κ)).trans ?_
  rw [PMF.bind_bind, WordSignatureScheme.eufCmaGame, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨pk, sk⟩ => ?_)
  rw [PMF.pure_bind]
  dsimp only [f]
  simp only [sigForgerEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    realEnvStep_keyGen, realEnvStep_tickKeyGen, realEnvStep_pollKey, PMF.pure_bind]
  let realOracle : Unit × List Bool → StateT (List (List Bool) × SigRealState) PMF (List Bool) :=
    fun req st => (ProbOracleComp.runWith (realEnvStep S κ) (sigForgerSignHandler req st.1)
      st.2).map fun x => (x.1.1, (x.1.2, x.2))
  let inv : List (List Bool) × SigRealState → Prop :=
    fun st => ∃ so, st.2 = ({ sigOut := so }, (pk, sk), true)
  have hpres : ∀ req st, inv st → ∀ a st', (a, st') ∈ (realOracle req st).support → inv st' := by
    rintro req ⟨log, st⟩ ⟨so, rfl⟩ a st' hmem
    dsimp only [realOracle] at hmem
    rw [runWith_sigForgerSignHandler_real, PMF.map_comp, PMF.mem_support_map_iff] at hmem
    obtain ⟨sig, -, he⟩ := hmem
    cases he
    exact ⟨some sig, rfl⟩
  have hstep : ∀ req st, inv st →
      (realOracle req st).map (fun (a, st') => (a, st'.1)) =
        (S.signingOracle sk req st.1).eval := by
    rintro req ⟨log, st⟩ ⟨so, rfl⟩
    simp only [realOracle, runWith_sigForgerSignHandler_real, WordSignatureScheme.signingOracle,
      SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp, Function.comp_def]
    exact (PMF.bind_pure_comp _ _).symm
  have hinterp := ProbOracleComp.runWith_run_interpret (Hidden := List (List Bool))
    sigForgerSignHandler (realEnvStep S κ) (forger κ pk) [] (({}, (pk, sk), true) : SigRealState)
  change (PMF.bind (ProbOracleComp.runWith (realEnvStep S κ)
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          sigForgerSignHandler)
        (forger κ pk)).run [])
      ({}, (pk, sk), true)) _).map Prod.fst = _
  rw [hinterp, PMF.bind_map, PMF.map_bind]
  have hmap := ProbOracleComp.runWith_map_state_of_invariant realOracle
    (fun q l => (S.signingOracle sk q l).eval) Prod.fst inv hpres hstep (forger κ pk)
    ([], ({}, (pk, sk), true)) ⟨none, rfl⟩
  rw [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith, ← hmap, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨msg, sig⟩, log, st⟩ hx => ?_
  obtain ⟨so, rfl⟩ := ProbOracleComp.runWith_invariant realOracle inv hpres (forger κ pk)
    ([], ({}, (pk, sk), true)) ⟨none, rfl⟩ (msg, sig) (log, st) hx
  dsimp only [Function.comp_def]
  cases hc : log.contains msg <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      Bool.true_and, Bool.false_and, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, realEnvStep_verify, realEnvStep_tickVerify,
      realEnvStep_pollVerify, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]

/-! ### Zero acceptance in the ideal execution against any simulator -/

private noncomputable def idealEnvStep
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR SigRealQ SigRealR) (κ : ℕ)
    (q : (Fin 2 × SigInput) ⊕ SigRealQ)
    (st : (execMachine fsig.toProtocol sim κ ∅).State) :
    PMF (SigExecSpec q × (execMachine fsig.toProtocol sim κ ∅).State) :=
  Machine.closeEval (((execMachine fsig.toProtocol sim κ ∅).handle q).run st)

/-- Any property of `SigState` preserved by `fsigOnBackdoor` is preserved by every lifted network
program against `corruptRouter ∅ (fsig.toProtocol κ ∅)`. -/
private theorem runFrom_liftNet_fsig_preserves {α : Type} (inv : SigState → Prop)
    (hback : ∀ q s, inv s → inv (fsigOnBackdoor q s).2) (κ : ℕ)
    (prog : ProbOracleComp (netSpec SigIdealQ SigIdealR) α)
    (fs : (corruptRouter ∅ (fsig.toProtocol κ ∅)).State) (hfs : inv fs) :
    ∀ x ∈ (Machine.closeEval
        ((corruptRouter ∅ (fsig.toProtocol κ ∅)).runFrom (liftNet prog) fs)).support,
      inv x.2 := by
  induction prog generalizing fs with
  | pure a =>
    intro x hx
    have h : Machine.closeEval
        ((corruptRouter ∅ (fsig.toProtocol κ ∅)).runFrom (liftNet (pure a)) fs) =
        PMF.pure (a, fs) := by
      simp only [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure,
        Machine.closeEval_pure]
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (h ▸ hx))).2 ▸ hfs
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      intro x hx
      have h : Machine.closeEval ((corruptRouter ∅ (fsig.toProtocol κ ∅)).runFrom
          (liftNet (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ SigIdealQ) cont)) fs) =
          (ProbComp.unifFin k).eval.bind fun a => Machine.closeEval
            ((corruptRouter ∅ (fsig.toProtocol κ ∅)).runFrom (liftNet (cont a)) fs) := by
        change Machine.closeEval ((corruptRouter ∅ (fsig.toProtocol κ ∅)).runFrom
          (liftNet (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) fs) = _
        simp only [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
          Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
          Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, Function.comp_def]
      obtain ⟨a, _, hx'⟩ := (PMF.mem_support_bind_iff _ _ _).mp (h ▸ hx)
      exact ih a fs hfs x hx'
    | inr rq =>
      intro x hx
      have h : Machine.closeEval ((corruptRouter ∅ (fsig.toProtocol κ ∅)).runFrom
          (liftNet (PFunctor.FreeM.liftBind (Sum.inr rq : ℕ ⊕ SigIdealQ) cont)) fs) =
          (Machine.closeEval (((corruptRouter ∅ (fsig.toProtocol κ ∅)).handle (.inr rq)).run
            fs)).bind fun y => Machine.closeEval
              ((corruptRouter ∅ (fsig.toProtocol κ ∅)).runFrom (liftNet (cont y.1)) y.2) := by
        change Machine.closeEval ((corruptRouter ∅ (fsig.toProtocol κ ∅)).runFrom
          (liftNet (ProbOracleComp.query rq >>= cont)) fs) = _
        simp only [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
          Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
      obtain ⟨⟨r, fs₁⟩, hstep, hx'⟩ := (PMF.mem_support_bind_iff _ _ _).mp (h ▸ hx)
      cases rq with
      | inl p =>
        have hs : Machine.closeEval
            (((corruptRouter ∅ (fsig.toProtocol κ ∅)).handle (.inr (.inl p))).run fs) =
            PMF.pure (.inl none, fs) := by
          rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty p.1)]
          simp only [StateT.run_pure, Machine.closeEval_pure]
        exact ih r fs₁ ((Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (hs ▸ hstep))).2 ▸ hfs)
          x hx'
      | inr bq =>
        let step := fsigOnBackdoor bq fs
        have hs : Machine.closeEval
            (((corruptRouter ∅ (fsig.toProtocol κ ∅)).handle (.inr (.inr bq))).run fs) =
            PMF.pure (.inr step.1, step.2) := by
          erw [corruptRouter_handle_inr_inr, StateT.run_map]
          simp only [IdealFunctionality.toProtocol, fsig, StateT.run, ProbOracleComp.sample_pure]
          rfl
        exact ih r fs₁
          ((Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (hs ▸ hstep))).2 ▸ hback bq fs hfs) x hx'

private theorem idealEnvStep_inr_preserves (inv : SigState → Prop)
    (hback : ∀ q s, inv s → inv (fsigOnBackdoor q s).2)
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR SigRealQ SigRealR)
    (κ : ℕ) (q : SigRealQ) (st : (execMachine fsig.toProtocol sim κ ∅).State) (hfs : inv st.2)
    {x : SigRealR × (execMachine fsig.toProtocol sim κ ∅).State}
    (hx : x ∈ (idealEnvStep sim κ (.inr q) st).support) : inv x.2.2 := by
  rw [idealEnvStep, execMachine_handle_inr, Machine.closeEval_map] at hx
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  exact runFrom_liftNet_fsig_preserves inv hback κ (((sim κ ∅).handle q).run st.1) st.2 hfs y hy

private theorem idealEnvStep_inl
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR SigRealQ SigRealR) (κ : ℕ)
    (i : Fin 2) (inp : SigInput) (st : (execMachine fsig.toProtocol sim κ ∅).State) :
    idealEnvStep sim κ (.inl (i, inp)) st =
      PMF.pure ((fsigOnInput i inp st.2).1, (st.1, (fsigOnInput i inp st.2).2)) := by
  rw [idealEnvStep, execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i)]
  simp only [IdealFunctionality.toProtocol, fsig, StateT.run, ProbOracleComp.sample_pure,
    map_pure, Machine.closeEval_pure]
  rfl

/-- Phase 1–2 invariant of `fsig` at `C = ∅`. -/
private def IdealLogInv (log : List (List Bool)) (fs : SigState) : Prop :=
  fs.signerCorrupt = false ∧ (∀ m, fs.pendingSign = some m → m ∈ log) ∧
    (∀ p ∈ fs.signedPairs, p.2 ∈ log) ∧ fs.pendingVerify = none

private theorem idealLogInv_onBackdoor (log : List (List Bool)) (q : SigBackQ) (fs : SigState)
    (h : IdealLogInv log fs) : IdealLogInv log (fsigOnBackdoor q fs).2 := by
  obtain ⟨hc, hpend, hpairs, hvp⟩ := h
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact ⟨hc, hpend, hpairs, hvp⟩
  | deliverKeyGen pk => dsimp only [fsigOnBackdoor]; split_ifs <;> exact ⟨hc, hpend, hpairs, hvp⟩
  | deliverSign sig =>
    dsimp only [fsigOnBackdoor]
    rcases hm : fs.pendingSign with _ | m
    · exact ⟨hc, hpend, hpairs, hvp⟩
    · dsimp only
      split_ifs
      · exact ⟨hc, (fun _ h => nomatch h), fun p hp => (List.mem_cons.mp hp).elim
          (fun he => he ▸ hpend m hm) (hpairs p), hvp⟩
      · exact ⟨hc, hpend, hpairs, hvp⟩
  | deliverVerify ok => simp only [fsigOnBackdoor, hvp]; exact ⟨hc, hpend, hpairs, hvp⟩

private theorem vk_onBackdoor_eq_some {pk : List Bool} (q : SigBackQ) (fs : SigState)
    (hvk : fs.vk = some pk) : (fsigOnBackdoor q fs).2.vk = some pk := by
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact hvk
  | deliverKeyGen pk' =>
    simp only [fsigOnBackdoor, SigState.acceptsKey, hvk, Option.isNone_some, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | deliverSign sig =>
    dsimp only [fsigOnBackdoor]
    cases fs.pendingSign with
    | none => exact hvk
    | some _ => dsimp only; split_ifs <;> exact hvk
  | deliverVerify ok =>
    dsimp only [fsigOnBackdoor]
    cases fs.pendingVerify <;> exact hvk

/-- Phase 3 invariant of `fsig` at `C = ∅` while verifying an unqueried message `msg` under `pk`. -/
private def IdealVerifyInv (pk msg : List Bool) (fs : SigState) : Prop :=
  fs.signerCorrupt = false ∧ fs.vk = some pk ∧ hasSignedMsg fs.signedPairs msg = false ∧
    fs.pendingSign ≠ some msg ∧
    (∀ pk' m' s', fs.pendingVerify = some (pk', m', s') → pk' = pk ∧ m' = msg) ∧
    fs.verifyOut ≠ some true

private theorem idealVerifyInv_onBackdoor (pk msg : List Bool) (q : SigBackQ) (fs : SigState)
    (h : IdealVerifyInv pk msg fs) : IdealVerifyInv pk msg (fsigOnBackdoor q fs).2 := by
  obtain ⟨hc, hvk, hns, hps, hvp, hvo⟩ := h
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
  | deliverKeyGen pk' =>
    simp only [fsigOnBackdoor, SigState.acceptsKey, hvk, Option.isNone_some, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
  | deliverSign sig =>
    dsimp only [fsigOnBackdoor]
    rcases hm : fs.pendingSign with _ | m
    · exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
    · dsimp only
      split_ifs
      · have hne : m ≠ msg := fun he => hps (by rw [← he]; exact hm)
        have hns' : hasSignedMsg ((sig, m) :: fs.signedPairs) msg = false := by
          change (m == msg || hasSignedMsg fs.signedPairs msg) = false
          rw [beq_eq_false_iff_ne.mpr hne, hns, Bool.false_or]
        exact ⟨hc, hvk, hns', by simp, hvp, hvo⟩
      · exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
  | deliverVerify ok =>
    dsimp only [fsigOnBackdoor]
    rcases hv : fs.pendingVerify with _ | ⟨pk', m', s'⟩
    · exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
    · obtain ⟨hpk, hm⟩ := hvp pk' m' s' hv
      have hpair : hasSignedPair fs.signedPairs m' s' = false := by
        rw [hm, Bool.eq_false_iff]
        intro hp
        obtain ⟨⟨s₀, m₀⟩, hmem, he⟩ := List.any_eq_true.mp hp
        exact absurd (hns.symm.trans
          (List.any_eq_true.mpr ⟨(s₀, m₀), hmem, (Bool.and_eq_true_iff.mp he).2⟩)) (by decide)
      have hver : (fs.verdict pk' m' s' ok).1 = false := by
        rw [hm] at hpair
        rw [hpk, hm]
        simp only [SigState.verdict, hvk, hpair, hc, hns, Bool.false_eq_true, and_false,
          ↓reduceIte, and_self]
      refine ⟨hc, hvk, hns, hps, (fun _ _ _ h => nomatch h), ?_⟩
      simp [hver]

/-- In the ideal execution of `fsig.toProtocol` with any simulator (no efficiency assumption) and
`C = ∅`, `sigForgerEnv forger` outputs `false` with probability `1`. -/
theorem eval_exec_fsig_sigForgerEnv
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (forger : Forger) (κ : ℕ) (z : List Bool) :
    (exec fsig.toProtocol sim ∅ (sigForgerEnv forger) κ z).eval = PMF.pure false := by
  suffices hnt : true ∉ (exec fsig.toProtocol sim ∅ (sigForgerEnv forger) κ z).eval.support by
    have ht : (exec fsig.toProtocol sim ∅ (sigForgerEnv forger) κ z).eval true = 0 := by
      simpa only [PMF.mem_support_iff, not_not] using hnt
    have hsum := (tsum_fintype _).symm.trans
      (exec fsig.toProtocol sim ∅ (sigForgerEnv forger) κ z).eval.tsum_coe
    rw [Fintype.sum_bool, ht, zero_add] at hsum
    ext b; cases b <;> simp [hsum, ht]
  rw [exec, SSP.eval_run_eq_runWith]
  intro htrue
  obtain ⟨⟨sA0, fs0⟩, hinit, hrun⟩ := (PMF.mem_support_bind_iff _ _ _).mp htrue
  have hfs0 : fs0 = { signerCorrupt := false } := by
    have heq : (execMachine fsig.toProtocol sim κ ∅).init.eval =
        (sim κ ∅).init.eval.bind fun a => PMF.pure (a, { signerCorrupt := false }) := by
      simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fsig, Finset.notMem_empty, decide_false,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    obtain ⟨_, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp (heq ▸ hinit)
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp he)).2
  subst hfs0
  obtain ⟨⟨b, stEnd⟩, hsupp, hb⟩ := (PMF.mem_support_map_iff _ _ _).mp hrun
  dsimp only at hb
  subst hb
  let s0 : (execMachine fsig.toProtocol sim κ ∅).State := (sA0, { signerCorrupt := false })
  have hstep1 : ProbOracleComp.runWith (idealEnvStep sim κ) (sigForgerEnv forger κ z) s0 =
      (idealEnvStep sim κ (.inr (.inr .tickKeyGen))
        (s0.1, (fsigOnInput 0 .keyGen s0.2).2)).bind fun p =>
        ProbOracleComp.runWith (idealEnvStep sim κ)
          (match p.2.2.vk.map SigOutput.key with
            | some (SigOutput.key pk) => do
              let out ← (OracleComp.interpret (OracleComp.sumHandler
                (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                sigForgerSignHandler) (forger κ pk)).run []
              if out.2.contains out.1.1 then return false
              else
                let _ ← queryParty 1 (.verify pk out.1.1 out.1.2)
                let _ ← queryAdv (.inr .tickVerify)
                let verReply ← queryParty 1 .pollVerify
                return match verReply with | some (.verified ok) => ok | _ => false
            | _ => return false) p.2 := by
    simp only [sigForgerEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      idealEnvStep_inl]
    erw [PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    erw [PMF.pure_bind]
    rfl
  obtain ⟨⟨_, st1⟩, htick1, hsupp⟩ := (PMF.mem_support_bind_iff _ _ _).mp
    (hstep1 ▸ (hsupp : (true, stEnd) ∈
      (ProbOracleComp.runWith (idealEnvStep sim κ) (sigForgerEnv forger κ z) s0).support))
  have hlog1 : IdealLogInv [] st1.2 := idealEnvStep_inr_preserves (IdealLogInv [])
    (idealLogInv_onBackdoor []) sim κ (.inr .tickKeyGen) _
    (by simp [s0, IdealLogInv, fsigOnInput, SigSlots.onInput, SigSlots.onSigner]) htick1
  dsimp only at hsupp
  rcases hvk1 : st1.2.vk with _ | pk
  · erw [hvk1, Option.map_none, ProbOracleComp.runWith_pure] at hsupp
    exact absurd (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsupp)).1 (by decide)
  · erw [hvk1, Option.map_some] at hsupp
    dsimp only at hsupp
    erw [ProbOracleComp.runWith_bind] at hsupp
    let st1' : (execMachine fsig.toProtocol sim κ ∅).State := (st1.1, st1.2)
    let idOracle : Unit × List Bool →
        StateT (List (List Bool) × (execMachine fsig.toProtocol sim κ ∅).State) PMF (List Bool) :=
      fun req st => (ProbOracleComp.runWith (idealEnvStep sim κ) (sigForgerSignHandler req st.1)
        st.2).map fun x => (x.1.1, (x.1.2, x.2))
    let inv2 : List (List Bool) × (execMachine fsig.toProtocol sim κ ∅).State → Prop :=
      fun st => st.2.2.vk = some pk ∧ IdealLogInv st.1 st.2.2
    have hpres2 : ∀ req st, inv2 st → ∀ a st', (a, st') ∈ (idOracle req st).support →
        inv2 st' := by
      rintro req ⟨log, st⟩ ⟨hvk, hc, hpend, hpairs, hvp⟩ a ⟨log', st'⟩ hmem
      obtain ⟨⟨⟨_, _⟩, _⟩, hstep, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      obtain ⟨-, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using he
      have hstepEq :
          ProbOracleComp.runWith (idealEnvStep sim κ) (sigForgerSignHandler req log) st =
          (idealEnvStep sim κ (.inr (.inr .tickSign))
            (st.1, (fsigOnInput 0 (.sign req.2) st.2).2)).bind fun p =>
            PMF.pure ((match p.2.2.sigOut.map SigOutput.signature with
              | some (SigOutput.signature s) => s | _ => [], req.2 :: log), p.2) := by
        simp only [sigForgerSignHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, idealEnvStep_inl]
        erw [PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun p => ?_)
        erw [PMF.pure_bind]
        rfl
      obtain ⟨⟨_, smid⟩, htick, hlast⟩ := (PMF.mem_support_bind_iff _ _ _).mp (hstepEq ▸ hstep)
      have heLast := (PMF.mem_support_pure_iff _ _).mp hlast
      obtain ⟨⟨-, rfl⟩, rfl⟩ := by simpa only [Prod.mk.injEq] using heLast
      have hpre : (fsigOnInput 0 (.sign req.2) st.2).2.vk = some pk ∧
          IdealLogInv (req.2 :: log) (fsigOnInput 0 (.sign req.2) st.2).2 := by
        have hp' : ∀ p ∈ st.2.signedPairs, p.2 ∈ req.2 :: log :=
          fun p hp => List.mem_cons_of_mem _ (hpairs p hp)
        simp only [fsigOnInput, SigSlots.onInput, ↓reduceIte, SigSlots.onSigner]
        split_ifs
        · exact ⟨hvk, hc, (fun m hm => by cases hm; exact List.mem_cons_self), hp', hvp⟩
        · exact ⟨hvk, hc, (fun m hm => List.mem_cons_of_mem _ (hpend m hm)), hp', hvp⟩
      exact idealEnvStep_inr_preserves (fun fs => fs.vk = some pk ∧ IdealLogInv (req.2 :: log) fs)
        (fun q fs ⟨hv, hl⟩ => ⟨vk_onBackdoor_eq_some q fs hv,
          idealLogInv_onBackdoor (req.2 :: log) q fs hl⟩) sim κ (.inr .tickSign) _ hpre htick
    obtain ⟨⟨⟨⟨msg, sig⟩, log⟩, st2⟩, hf, hver⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
    have hf' := ProbOracleComp.runWith_run_interpret (Hidden := List (List Bool))
      sigForgerSignHandler (idealEnvStep sim κ) (forger κ pk) [] st1' ▸ hf
    obtain ⟨⟨⟨m0, s0⟩, l0, st0⟩, hf0, he0⟩ := (PMF.mem_support_map_iff _ _ _).mp hf'
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := by simpa only [Prod.mk.injEq] using he0
    obtain ⟨hvk2, hc2, hpend2, hpairs2, hvp2⟩ := ProbOracleComp.runWith_invariant idOracle inv2
      hpres2 (forger κ pk) ([], st1') ⟨hvk1, hlog1⟩ (m0, s0) (l0, st0) hf0
    dsimp only at hver
    rcases hmem : l0.contains m0 with _ | _
    · rw [hmem] at hver
      have hverEq : ProbOracleComp.runWith (idealEnvStep sim κ)
          (if false = true then pure false else do
            let _ ← queryParty 1 (.verify pk m0 s0)
            let _ ← queryAdv (.inr .tickVerify)
            let verReply ← queryParty 1 .pollVerify
            return match verReply with | some (.verified ok) => ok | _ => false) st0 =
          (idealEnvStep sim κ (.inr (.inr .tickVerify))
            (st0.1, (fsigOnInput 1 (.verify pk m0 s0) st0.2).2)).bind fun p =>
            PMF.pure (match p.2.2.verifyOut.map SigOutput.verified with
              | some (SigOutput.verified ok) => ok | _ => false, p.2) := by
        simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, idealEnvStep_inl]
        erw [PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun p => ?_)
        erw [PMF.pure_bind]
        rfl
      obtain ⟨⟨_, st3⟩, htick3, hlast⟩ := (PMF.mem_support_bind_iff _ _ _).mp (hverEq ▸ hver)
      have hok := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hlast)).1
      have hnotmem : m0 ∉ l0 := fun hm => by rw [List.contains_iff_mem.mpr hm] at hmem; cases hmem
      have hns2 : hasSignedMsg st0.2.signedPairs m0 = false := by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
        exact hnotmem (beq_iff_eq.mp he ▸ hpairs2 p hp)
      have hpre3 : IdealVerifyInv pk m0 (fsigOnInput 1 (.verify pk m0 s0) st0.2).2 := by
        let fs2 : SigState := st0.2
        have hfs2 : (fsigOnInput 1 (.verify pk m0 s0) fs2).2 =
            { fs2 with pendingVerify := some (pk, m0, s0), verifyOut := none } := by
          simp only [fsigOnInput, SigSlots.onInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
            SigSlots.onVerifier, show fs2.pendingVerify = none from hvp2, Option.isNone_none]
        change IdealVerifyInv pk m0 (fsigOnInput 1 (.verify pk m0 s0) fs2).2
        rw [hfs2]
        refine ⟨hc2, hvk2, hns2, (fun hm => hnotmem (hpend2 m0 hm)), ?_, by simp⟩
        intro pk' m' s' he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        exact ⟨he.1.symm, he.2.1.symm⟩
      have hvo3 := (idealEnvStep_inr_preserves (IdealVerifyInv pk m0)
        (idealVerifyInv_onBackdoor pk m0) sim κ (.inr .tickVerify) _ hpre3 htick3).2.2.2.2.2
      rcases hres : st3.2.verifyOut with _ | (_ | _)
      · rw [hres] at hok; cases hok
      · rw [hres] at hok; cases hok
      · exact hvo3 hres
    · rw [hmem] at hver
      have hfEq : ProbOracleComp.runWith (idealEnvStep sim κ)
          (if true = true then pure false else do
            let _ ← queryParty 1 (.verify pk m0 s0)
            let _ ← queryAdv (.inr .tickVerify)
            let verReply ← queryParty 1 .pollVerify
            return match verReply with | some (.verified ok) => ok | _ => false) st0 =
          PMF.pure (false, st0) := by
        simp only [↓reduceIte, ProbOracleComp.runWith_pure]
      exact absurd (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (hfEq ▸ hver))).1 (by decide)

/-! ### Reachable reply-length cap for `sigProtocol S` against `sigForgerEnv` -/

private theorem runWith_lowerWith_empty {α State : Type} (b : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp OracleSpec.empty α) (sO : State) :
    ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty b prog) sO =
      (Machine.closeEval prog).map fun a => (a, sO) := by
  induction prog with
  | pure a => simp [ProbOracleComp.lowerWith, Machine.closeEval_pure]
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      have heq : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Empty) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [heq]
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      exact congrArg (PMF.bind _) (funext ih)
    | inr e => exact e.elim

private theorem repliesFitOn_query_bind {α State : Type} (S : WordSignatureScheme) (κ b cap : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    {q : (Fin 2 × SigInput) ⊕ SigRealQ} {cont : SigExecSpec q → ProbOracleComp SigExecSpec α}
    {s0 : SigRealState} {sO : State}
    (hfit : ∀ x ∈ (realEnvStep S κ q s0).support,
      ((WordInterface.exec sigPartyPort sigRealNetPort).reply q x.1).length ≤ cap)
    (hnext : ∀ x ∈ (realEnvStep S κ q s0).support,
      RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle (cont x.1) x.2 sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (ProbOracleComp.query q >>= cont) s0 sO :=
  .query
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
        ((runWith_lowerWith_empty b oracle _ sO).symm ▸ hx)
      exact hfit y hy)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
        ((runWith_lowerWith_empty b oracle _ sO).symm ▸ hx)
      exact hnext y hy)

private theorem repliesFitOn_pure_step {α State : Type} (S : WordSignatureScheme) (κ b cap : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    {q : (Fin 2 × SigInput) ⊕ SigRealQ} {cont : SigExecSpec q → ProbOracleComp SigExecSpec α}
    {s0 s1 : SigRealState} {r : SigExecSpec q} {sO : State}
    (hstep : realEnvStep S κ q s0 = PMF.pure (r, s1))
    (hlen : ((WordInterface.exec sigPartyPort sigRealNetPort).reply q r).length ≤ cap)
    (hnext : RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle (cont r) s1 sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (ProbOracleComp.query q >>= cont) s0 sO :=
  repliesFitOn_query_bind S κ b cap oracle
    (fun _ hx => by
      rw [hstep] at hx; obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx; exact hlen)
    (fun _ hx => by
      rw [hstep] at hx; obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx; exact hnext)

private theorem repliesFitOn_forger_loop {α β State : Type} (S : WordSignatureScheme)
    (κ b cap msgCap sigCap : ℕ) (pk sk : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
    (hsigCap : ∀ msg, msg.length ≤ msgCap →
      ∀ sig ∈ (S.sign sk msg).eval.support, sig.length ≤ sigCap)
    (hcap : sigCap + 3 ≤ cap) {prog : WordOracleComp Unit α}
    (hsat : prog.QueriesSatisfy fun req => req.2.length ≤ msgCap)
    (cont : α × List (List Bool) → ProbOracleComp SigExecSpec β)
    (hcont : ∀ out so, RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle (cont out)
      (({ sigOut := so }, (pk, sk), true) : SigRealState) sO)
    (log : List (List Bool)) (so : Option (List Bool)) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        sigForgerSignHandler) prog).run log) >>= cont)
        (({ sigOut := so }, (pk, sk), true) : SigRealState) sO := by
  induction prog generalizing log so with
  | pure a =>
    have heq : PFunctor.FreeM.pure a = (pure a : WordOracleComp Unit α) := rfl
    rw [heq, OracleComp.interpret_pure, StateT.run_pure, pure_bind]
    exact hcont (a, log) so
  | liftBind q c ih =>
    obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hsat
    cases q with
    | inl k =>
      have heq : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Unit × List Bool) c =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= c) := rfl
      rw [heq]
      simp only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.interpret_sample,
        ProbComp.unifFin, OracleComp.interpret_query, StateT.run_lift, bind_assoc, pure_bind]
      exact .coin fun a => ih a (hc a) log so
    | inr req =>
      have heq : PFunctor.FreeM.liftBind (Sum.inr req : ℕ ⊕ Unit × List Bool) c =
          (ProbOracleComp.query req >>= c) := rfl
      rw [heq]
      simp only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.interpret_query,
        bind_assoc]
      refine repliesFitOn_pure_step S κ b cap oracle (realEnvStep_sign S κ pk sk req.2 so)
        (Nat.zero_le _) ?_
      refine repliesFitOn_query_bind S κ b cap oracle
        (fun _ hy => by
          rw [realEnvStep_tickSign] at hy
          obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
          change ([true] : List Bool).length ≤ cap
          simp only [List.length_cons, List.length_nil]; omega)
        (fun _ hy => by
          rw [realEnvStep_tickSign] at hy
          obtain ⟨sig, hsig, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
          refine repliesFitOn_pure_step S κ b cap oracle (realEnvStep_pollSign S κ pk sk sig) ?_
            (ih sig (hc sig) (req.2 :: log) (some sig))
          have := hsigCap req.2 hq sig hsig
          change (true :: true :: false :: sig).length ≤ cap
          simp only [List.length_cons]; omega)

private theorem sigReplyFit_sigForgerEnv (S : WordSignatureScheme) {forger : Forger}
    (hforger : IsOraclePPT (encPair encBits encBits) forger) :
    SigReplyFit S ∅ (sigForgerEnv forger) := by
  obtain ⟨ck, dk, hkeyLen⟩ := S.keyGen_ppt.length_le
  obtain ⟨cq, dq, hqBound⟩ := hforger.query_bounds
  obtain ⟨cs, ds, hsigLen⟩ := S.sign_ppt.length_le
  let K : ℕ → ℕ := fun κ => ck * (κ + 1) ^ dk
  let M : ℕ → ℕ := fun κ => cq * (κ + K κ + 2) ^ dq
  let L : ℕ → ℕ := fun κ => cs * (2 * K κ + M κ + 2) ^ ds
  let cap : EnvParam → ℕ := fun e => K e.secParam + L e.secParam + 4
  refine ⟨cap, by dsimp only [cap, L, M, K]; fun_prop, fun e State oracle sO s0 hs0 => ?_⟩
  change s0 ∈ ((corruptRouter ∅ (sigProtocol S e.secParam ∅)).init.eval : PMF SigRealState).support
    at hs0
  rw [realInit_eval] at hs0
  obtain ⟨⟨pk, sk⟩, hkeys, hpure⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs0
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hpure
  have hpksk := hkeyLen e.secParam (pk, sk) hkeys
  simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hpksk
  have hsat : (forger e.secParam pk).QueriesSatisfy fun req => req.2.length ≤ M e.secParam :=
    (hqBound e.secParam pk).2.mono fun _ hlen =>
      hlen.trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by dsimp only [K]; omega) dq))
  have hsigCap : ∀ msg, msg.length ≤ M e.secParam →
      ∀ sig ∈ (S.sign sk msg).eval.support, sig.length ≤ L e.secParam := fun msg hmsg sig hsig => by
    have hs := hsigLen (sk, msg) sig hsig
    simp only [length_encPair, encBits_apply] at hs
    exact hs.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by dsimp only [K]; omega) ds))
  unfold sigForgerEnv
  refine repliesFitOn_pure_step S e.secParam e.replyBound (cap e) oracle
    (realEnvStep_keyGen S e.secParam pk sk) (Nat.zero_le _) ?_
  refine repliesFitOn_pure_step S e.secParam e.replyBound (cap e) oracle
    (realEnvStep_tickKeyGen S e.secParam pk sk)
    (by change ([true] : List Bool).length ≤ cap e
        simp only [List.length_cons, List.length_nil, cap]; omega) ?_
  refine repliesFitOn_pure_step S e.secParam e.replyBound (cap e) oracle
    (realEnvStep_pollKey S e.secParam pk sk)
    (by change (true :: false :: pk).length ≤ cap e; simp only [List.length_cons, cap, K]; omega) ?_
  refine repliesFitOn_forger_loop S e.secParam e.replyBound (cap e) (M e.secParam) (L e.secParam)
    pk sk oracle sO hsigCap (by dsimp only [cap]; omega) hsat _ ?_ [] none
  intro ⟨⟨msg, sig⟩, log⟩ so
  dsimp only
  cases log.contains msg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine repliesFitOn_pure_step S e.secParam e.replyBound (cap e) oracle
      (realEnvStep_verify S e.secParam pk sk msg sig so) (Nat.zero_le _) ?_
    refine repliesFitOn_pure_step S e.secParam e.replyBound (cap e) oracle
      (realEnvStep_tickVerify S e.secParam pk sk msg sig so)
      (by change ([true] : List Bool).length ≤ cap e
          simp only [List.length_cons, List.length_nil, cap]; omega) ?_
    exact repliesFitOn_pure_step S e.secParam e.replyBound (cap e) oracle
      (realEnvStep_pollVerify S e.secParam pk sk so (S.verify pk msg sig))
      (by change ([true, true, true, S.verify pk msg sig] : List Bool).length ≤ cap e
          simp only [List.length_cons, List.length_nil, cap]; omega)
      (.pure _ _ _)
  · exact .pure false _ _

/-! ### Necessity of EUF-CMA security -/

/-- Unforgeability case (III) of the necessity direction of [Canetti2004] (August 15, 2004 revision,
§2.3, Definition 1 and Theorem 2, pp. 12–13) in this library's pull-based, profile-restricted,
uniform strict-PPT `Computational.EmulatesOn` word model (#6043, #5293, #8377): if `sigProtocol S`
computationally emulates `fsig.toProtocol` between `sigSource S sigRealNetPort` and `sigTarget`,
then `S` is existentially unforgeable under adaptive chosen-message attacks (`S.EUFCMA`).
Completeness (`WordSignatureScheme.verify_sign`), deterministic verification consistency, stateless
signing, and uniform strict word-level PPT are already supplied by `WordSignatureScheme`. -/
theorem eufCma_of_emulatesOn (S : WordSignatureScheme)
    (h : Computational.EmulatesOn sigPartyPort sigRealNetPort
      (sigSource S sigRealNetPort) (sigTarget _ _)
      (sigProtocol S) fsig.toProtocol) :
    S.EUFCMA := by
  obtain ⟨sim, hw⟩ := h (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort, trivial⟩
  apply WordSignatureScheme.EUFCMA.of_negligible
  intro forger hforger
  have hdummyCap : Computational.AdversaryCap sigPartyPort sigRealNetPort sigRealNetPort
      (dummyAdversary 2 _ _) ∅ (sigForgerEnv forger) := by
    apply Computational.ReplyCap.of_global
    simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
      (Machine.isReplyBounded_id (n := 2) (WordInterface.exec sigPartyPort sigRealNetPort))
  have htests : (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
      (dummyAdversary 2 _ _) ∅ (sigForgerEnv forger) := by
    refine ⟨isPPT_sigForgerEnv hforger, hdummyCap, ?_⟩
    rw [absorbAdversary_dummy]
    exact sigReplyFit_sigForgerEnv S hforger
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  have hclose := hw.close ∅ (sigForgerEnv forger) htests (fun _ => pure []) hdraw
  simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    eval_exec_sigProtocol_sigForgerEnv, eval_exec_fsig_sigForgerEnv,
    Game.advantage_pure_false] using hclose

end Cslib.Crypto.Protocols.UC
