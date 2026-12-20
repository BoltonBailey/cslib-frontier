/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ConverseEnv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Existential unforgeability from computational UC emulation of `fsig`

This module proves the unforgeability case (III) of the necessity (converse) direction of Canetti's
characterization of UC signatures ([Canetti2004], August 15, 2004 revision, §2.3, Definition 1 and
Theorem 2, pp. 12–13), adapted to this library's typed, pull-based, profile-restricted, uniform
strict polynomial-time UC emulation model (`Computational.EmulatesOn`, tracked in #11047, #5293,
and #8377). No implication to or from interactive Turing machine UC security ([Canetti2020]) is
claimed.

In Canetti's §2.3 necessity proof, UC realization also yields completeness and verification
consistency. Here, `WordSignatureScheme` already supplies perfect completeness
(`WordSignatureScheme.verify_sign`) and verification consistency (deterministic
`WordSignatureScheme.verify`), and further restricts the class of schemes to stateless signing and
uniform strict word-level PPT. The emulation premise is the pull-based, profile-restricted analogue
of the source premise, with the reduction proving that `sigForgerEnv forger` meets the reply-length
cap (`Computational.ProtocolCap`) and `dummyAdversary` satisfies `Computational.AdversaryCap`.

As documented in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean`, the
corrupted-signer branch (`0 ∈ C`) of `sigProtocol S` keeps the key pair sealed inside
`sigResource S`, so a corrupted signer is controlled only through its inputs and neither learns the
secret key nor chooses the public key (the converse reduction below instantiates `C = ∅`).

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
  queries, and `S.sign` yield `Computational.ProtocolCap` for `sigProtocol S` with no extra length
  assumption on `S`, so computational UC emulation implies `S.EUFCMA` (`eufCma_of_emulatesOn`).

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

private theorem realEnvStep_inl (S : WordSignatureScheme) (κ : ℕ) (i : Fin 2)
    (x : SigInput) (p : SigSlots) (pk sk : List Bool) (reg : Bool) :
    realEnvStep S κ (.inl (i, x)) (p, (pk, sk), reg) =
      let r := p.onInput (if reg then some pk else none) i x
      PMF.pure (r.1, r.2, (pk, sk), reg) := by
  uc_norm [realEnvStep, corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _),
    sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid, sigResource,
    Machine.comp, StateT.run]

private theorem realEnvStep_tickKeyGen (S : WordSignatureScheme) (κ : ℕ) (pk sk : List Bool) :
    realEnvStep S κ (.inr (.inr .tickKeyGen)) ({ keyGenPending := true }, (pk, sk), false) =
      PMF.pure (.inr (), ({}, (pk, sk), true)) := by
  uc_norm [realEnvStep, corruptRouter_handle_inr_inr, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run]

private theorem realEnvStep_tickSign (S : WordSignatureScheme) (κ : ℕ) (pk sk msg : List Bool) :
    realEnvStep S κ (.inr (.inr .tickSign))
        ({ pendingSign := some msg, sigOut := none }, (pk, sk), true) =
      (S.sign sk msg).eval.map fun sig => (.inr (), ({ sigOut := some sig }, (pk, sk), true)) := by
  uc_norm [realEnvStep, corruptRouter_handle_inr_inr]
  uc_norm [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
    sigResource, Machine.comp, StateT.run, ↓reduceIte]

private theorem realEnvStep_tickVerify (S : WordSignatureScheme) (κ : ℕ)
    (pk sk msg sig : List Bool) (so : Option (List Bool)) :
    realEnvStep S κ (.inr (.inr .tickVerify))
        ({ sigOut := so, pendingVerify := some (pk, msg, sig) }, (pk, sk), true) =
      PMF.pure (.inr (),
        ({ sigOut := so, verifyOut := some (S.verify pk msg sig) }, (pk, sk), true)) := by
  uc_norm [realEnvStep, corruptRouter_handle_inr_inr, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run]

private theorem realInit_eval (S : WordSignatureScheme) (κ : ℕ) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).init.eval : PMF SigRealState) =
      (S.keyGen κ).eval.bind fun keys => PMF.pure (({} : SigSlots), keys, false) := by
  uc_norm [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
    Machine.comp, sigHybrid, sigResource]

private theorem runWith_sigForgerSignHandler_real (S : WordSignatureScheme) (κ : ℕ)
    (pk sk : List Bool) (so : Option (List Bool)) (req : Unit × List Bool)
    (log : List (List Bool)) :
    ProbOracleComp.runWith (realEnvStep S κ) (sigForgerSignHandler req log)
        ({ sigOut := so }, (pk, sk), true) =
      (S.sign sk req.2).eval.map fun sig =>
        ((sig, req.2 :: log), ({ sigOut := some sig }, (pk, sk), true)) := by
  simp only [sigForgerSignHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, realEnvStep_inl, realEnvStep_tickSign, SigSlots.onInput,
    SigSlots.onSigner, Fin.isValue, Option.isSome_some, Option.isNone_none, Bool.and_self,
    ↓reduceIte, Option.map_some, pmf_norm]
  rfl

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
    realEnvStep_inl, realEnvStep_tickKeyGen, SigSlots.onInput, SigSlots.onSigner, Fin.isValue,
    Bool.false_eq_true, Option.isNone_none, Bool.not_false, Bool.and_self, ↓reduceIte,
    Option.map_some, PMF.pure_bind]
  let realOracle : Unit × List Bool → StateT (List (List Bool) × SigRealState) PMF (List Bool) :=
    fun req st => (ProbOracleComp.runWith (realEnvStep S κ) (sigForgerSignHandler req st.1)
      st.2).map fun x => (x.1.1, (x.1.2, x.2))
  let inv : List (List Bool) × SigRealState → Prop :=
    fun st => ∃ so, st.2 = ({ sigOut := so }, (pk, sk), true)
  have hpres : ∀ req st, inv st → ∀ a st', (a, st') ∈ (realOracle req st).support → inv st' := by
    rintro req ⟨log, st⟩ ⟨so, rfl⟩ a st' hmem
    supp_cases hmem [realOracle, runWith_sigForgerSignHandler_real, PMF.map_comp]
      with ⟨sig, -, -, rfl⟩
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
  cases log.contains msg <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      Bool.true_and, Bool.false_and, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, realEnvStep_inl, realEnvStep_tickVerify, SigSlots.onInput,
      SigSlots.onVerifier, Fin.isValue, one_ne_zero, Option.isNone_none, Option.map_some,
      ProbComp.eval_pure, pmf_norm]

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
  induction prog using ProbOracleComp.induction generalizing fs with
  | pure a =>
    intro x hx
    uc_norm at hx
    supp_cases hx
    exact hfs
  | sample_bind k cont ih =>
    intro x hx
    uc_norm at hx
    supp_cases hx with ⟨a, hx'⟩
    exact ih a fs hfs x hx'
  | query_bind rq cont ih =>
    intro x hx
    uc_norm at hx
    supp_cases hx with ⟨⟨r, fs₁⟩, hstep, hx'⟩
    cases rq with
    | inl p =>
      supp_cases hstep [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty p.1),
        uc_norm]
      exact ih (.inl none) fs₁ hfs x hx'
    | inr bq =>
      have hs : Machine.closeEval
          (((corruptRouter ∅ (fsig.toProtocol κ ∅)).handle (.inr (.inr bq))).run fs) =
          PMF.pure (.inr (fsigOnBackdoor bq fs).1, (fsigOnBackdoor bq fs).2) := by
        uc_norm [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, fsig, StateT.run]
      supp_cases hstep [hs]
      exact ih _ _ (hback bq fs hfs) x hx'

private theorem idealEnvStep_inr_preserves (inv : SigState → Prop)
    (hback : ∀ q s, inv s → inv (fsigOnBackdoor q s).2)
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR SigRealQ SigRealR)
    (κ : ℕ) (q : SigRealQ) (st : (execMachine fsig.toProtocol sim κ ∅).State) (hfs : inv st.2)
    {x : SigRealR × (execMachine fsig.toProtocol sim κ ∅).State}
    (hx : x ∈ (idealEnvStep sim κ (.inr q) st).support) : inv x.2.2 := by
  rw [idealEnvStep, execMachine_handle_inr, Machine.closeEval_map] at hx
  supp_cases hx with ⟨y, hy, rfl⟩
  exact runFrom_liftNet_fsig_preserves inv hback κ (((sim κ ∅).handle q).run st.1) st.2 hfs y hy

private theorem idealEnvStep_inl
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR SigRealQ SigRealR) (κ : ℕ)
    (i : Fin 2) (inp : SigInput) (st : (execMachine fsig.toProtocol sim κ ∅).State) :
    idealEnvStep sim κ (.inl (i, inp)) st =
      PMF.pure ((fsigOnInput i inp st.2).1, (st.1, (fsigOnInput i inp st.2).2)) := by
  rw [idealEnvStep, execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i)]
  uc_norm [IdealFunctionality.toProtocol, fsig, StateT.run]

/-- Shared 3-step `request → tick → poll` pull-exchange reduction under `idealEnvStep`, for
state-preserving poll queries (`pollKey`, `pollSign`, `pollVerify`). -/
private theorem runWith_idealEnvStep_exchange {α : Type}
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR SigRealQ SigRealR) (κ : ℕ)
    (i : Fin 2) (req poll : SigInput) (tick : SigNetQ)
    (hpoll : ∀ fs, (fsigOnInput i poll fs).2 = fs)
    (cont : Option SigOutput → ProbOracleComp SigExecSpec α)
    (st : (execMachine fsig.toProtocol sim κ ∅).State) :
    ProbOracleComp.runWith (idealEnvStep sim κ)
      (queryParty i req >>= fun _ =>
        queryAdv (.inr tick) >>= fun _ => queryParty i poll >>= cont) st =
      (idealEnvStep sim κ (.inr (.inr tick))
        (st.1, (fsigOnInput i req st.2).2)).bind fun p =>
        ProbOracleComp.runWith (idealEnvStep sim κ)
          (cont (fsigOnInput i poll p.2.2).1) p.2 := by
  uc_norm [queryParty, queryAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    idealEnvStep_inl]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  exact congrArg (ProbOracleComp.runWith (idealEnvStep sim κ) _)
    (Prod.ext rfl (hpoll p.2.2) :
      ((p.2.1, (fsigOnInput i poll p.2.2).2) :
        (execMachine fsig.toProtocol sim κ ∅).State) = p.2)

/-- Phase 1–2 invariant of `fsig` at `C = ∅`. -/
@[expose] def IdealLogInv (log : List (List Bool)) (fs : SigState) : Prop :=
  fs.signerCorrupt = false ∧ (∀ m, fs.pendingSign = some m → m ∈ log) ∧
    (∀ p ∈ fs.signedPairs, p.2 ∈ log) ∧ fs.pendingVerify = none

/-- `IdealLogInv` is preserved by every backdoor query on `fsig`. -/
theorem idealLogInv_onBackdoor (log : List (List Bool)) (q : SigBackQ) (fs : SigState)
    (h : IdealLogInv log fs) : IdealLogInv log (fsigOnBackdoor q fs).2 := by
  obtain ⟨hc, hpend, hpairs, hvp⟩ := h
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact ⟨hc, hpend, hpairs, hvp⟩
  | deliverKeyGen _ => dsimp only [fsigOnBackdoor]; split_ifs <;> exact ⟨hc, hpend, hpairs, hvp⟩
  | deliverSign sig =>
    dsimp only [fsigOnBackdoor]
    rcases hm : fs.pendingSign with _ | m
    · exact ⟨hc, hpend, hpairs, hvp⟩
    · dsimp only
      split_ifs
      · exact ⟨hc, by simp, fun p hp => (List.mem_cons.mp hp).elim
          (fun he => he ▸ hpend m hm) (hpairs p), hvp⟩
      · exact ⟨hc, hpend, hpairs, hvp⟩
  | deliverVerify _ => simp only [fsigOnBackdoor, hvp]; exact ⟨hc, hpend, hpairs, hvp⟩

/-- Phase 3 invariant of `fsig` at `C = ∅` while verifying an unqueried message `msg` under `pk`. -/
@[expose] def IdealVerifyInv (pk msg : List Bool) (fs : SigState) : Prop :=
  fs.signerCorrupt = false ∧ fs.vk = some pk ∧ hasSignedMsg fs.signedPairs msg = false ∧
    fs.pendingSign ≠ some msg ∧
    (∀ pk' m' s', fs.pendingVerify = some (pk', m', s') → pk' = pk ∧ m' = msg) ∧
    fs.verifyOut ≠ some true

/-- `IdealVerifyInv` is preserved by every backdoor query on `fsig`. -/
theorem idealVerifyInv_onBackdoor (pk msg : List Bool) (q : SigBackQ) (fs : SigState)
    (h : IdealVerifyInv pk msg fs) : IdealVerifyInv pk msg (fsigOnBackdoor q fs).2 := by
  obtain ⟨hc, hvk, hns, hps, hvp, hvo⟩ := h
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
  | deliverKeyGen _ =>
    simp only [fsigOnBackdoor, SigState.acceptsKey, hvk, Option.isNone_some, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
  | deliverSign sig =>
    dsimp only [fsigOnBackdoor]
    rcases hm : fs.pendingSign with _ | m
    · exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
    · dsimp only
      split_ifs
      · have hne : m ≠ msg := fun he => hps (he ▸ hm)
        refine ⟨hc, hvk, ?_, by simp, hvp, hvo⟩
        simpa [hasSignedMsg, hne] using hns
      · exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
  | deliverVerify ok =>
    dsimp only [fsigOnBackdoor]
    rcases hv : fs.pendingVerify with _ | ⟨pk', m', s'⟩
    · exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
    · obtain ⟨rfl, rfl⟩ := hvp pk' m' s' hv
      have hpair : hasSignedPair fs.signedPairs m' s' = false := by
        rw [Bool.eq_false_iff]
        intro hp
        obtain ⟨⟨s₀, m₀⟩, hmem, he⟩ := List.any_eq_true.mp hp
        have : hasSignedMsg fs.signedPairs m' = true :=
          List.any_eq_true.mpr ⟨(s₀, m₀), hmem, (Bool.and_eq_true_iff.mp he).2⟩
        grind
      refine ⟨hc, hvk, hns, hps, by simp, ?_⟩
      simp [SigState.verdict, hvk, hpair, hc, hns]

/-- In the ideal execution of `fsig.toProtocol` with any simulator (no efficiency assumption) and
`C = ∅`, `sigForgerEnv forger` outputs `false` with probability `1`. -/
theorem eval_exec_fsig_sigForgerEnv
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (forger : Forger) (κ : ℕ) (z : List Bool) :
    (exec fsig.toProtocol sim ∅ (sigForgerEnv forger) κ z).eval = PMF.pure false := by
  suffices hnt : true ∉ (exec fsig.toProtocol sim ∅ (sigForgerEnv forger) κ z).eval.support by
    have ht := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hnt)
    have hsum := (tsum_fintype _).symm.trans
      (exec fsig.toProtocol sim ∅ (sigForgerEnv forger) κ z).eval.tsum_coe
    rw [Fintype.sum_bool, ht, zero_add] at hsum
    ext b
    cases b <;> simp [hsum, ht]
  rw [exec, SSP.eval_run_eq_runWith]
  intro htrue
  supp_cases htrue with ⟨⟨sA0, fs0⟩, hinit, ⟨b, stEnd⟩, hsupp, hb⟩
  supp_cases hinit [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fsig, Finset.notMem_empty, decide_false]
  subst hb
  let s0 : (execMachine fsig.toProtocol sim κ ∅).State := (sA0, { signerCorrupt := false })
  change (true, stEnd) ∈
    (ProbOracleComp.runWith (idealEnvStep sim κ) (sigForgerEnv forger κ z) s0).support at hsupp
  rw [show ProbOracleComp.runWith (idealEnvStep sim κ) (sigForgerEnv forger κ z) s0 = _ from
      runWith_idealEnvStep_exchange sim κ 0 .keyGen .pollKey .tickKeyGen (fun _ => rfl) _ _]
    at hsupp
  supp_cases hsupp with ⟨⟨_, st1⟩, htick1, hsupp⟩
  have hlog1 : IdealLogInv [] st1.2 := idealEnvStep_inr_preserves (IdealLogInv [])
    (idealLogInv_onBackdoor []) sim κ (.inr .tickKeyGen) _
    (by simp [s0, IdealLogInv, fsigOnInput, SigSlots.onInput, SigSlots.onSigner]) htick1
  rcases hvk1 : st1.2.vk with _ | pk
  · simp only [fsigOnInput, SigSlots.onInput, SigSlots.onSigner, hvk1, Option.map_none] at hsupp
    supp_cases hsupp [ProbOracleComp.runWith_pure]
  · simp only [fsigOnInput, SigSlots.onInput, SigSlots.onSigner, hvk1, Option.map_some] at hsupp
    obtain ⟨⟨⟨⟨m0, s0⟩, _⟩, _⟩, hf, hver⟩ := (PMF.mem_support_bind_iff _ _ _).mp
      ((congrArg (fun μ => (true, stEnd) ∈ μ.support)
        (ProbOracleComp.runWith_bind (idealEnvStep sim κ) _ _ st1)).mp hsupp)
    let idOracle (req : Unit × List Bool)
        (st : List (List Bool) × (execMachine fsig.toProtocol sim κ ∅).State) :=
      (ProbOracleComp.runWith (idealEnvStep sim κ) (sigForgerSignHandler req st.1) st.2).map
        fun x => (x.1.1, (x.1.2, x.2))
    have hpres2 : ∀ req st, (st.2.2.vk = some pk ∧ IdealLogInv st.1 st.2.2) →
        ∀ a st', (a, st') ∈ (idOracle req st).support →
          st'.2.2.vk = some pk ∧ IdealLogInv st'.1 st'.2.2 := by
      rintro req ⟨log, st⟩ ⟨hvk, hc, hpend, hpairs, hvp⟩ a ⟨log', st'⟩ hmem
      supp_cases hmem [idOracle] with ⟨⟨⟨_, _⟩, _⟩, hstep, -, rfl, rfl⟩
      rw [show ProbOracleComp.runWith (idealEnvStep sim κ) (sigForgerSignHandler req log) st = _
        from runWith_idealEnvStep_exchange sim κ 0 (.sign req.2) .pollSign .tickSign
          (fun _ => rfl) _ _] at hstep
      supp_cases hstep with ⟨⟨_, smid⟩, htick, hstep⟩
      supp_cases hstep [ProbOracleComp.runWith_pure] with ⟨⟨-, rfl⟩, rfl⟩
      refine idealEnvStep_inr_preserves (fun fs => fs.vk = some pk ∧ IdealLogInv (req.2 :: log) fs)
        (fun q fs ⟨hv, hl⟩ => ⟨(fsigOnBackdoor_vk_eq_or q fs).elim (·.trans hv)
            (fun ⟨_, hnone, _⟩ => absurd (hv.symm.trans hnone) (Option.some_ne_none pk)),
          idealLogInv_onBackdoor (req.2 :: log) q fs hl⟩) sim κ (.inr .tickSign) _ ?_ htick
      have hp' : ∀ p ∈ st.2.signedPairs, p.2 ∈ req.2 :: log :=
        fun p hp => List.mem_cons_of_mem _ (hpairs p hp)
      simp only [fsigOnInput, SigSlots.onInput, Fin.isValue, ↓reduceIte, SigSlots.onSigner]
      split_ifs
      · exact ⟨hvk, hc, fun m hm => Option.some.inj hm ▸ List.mem_cons_self, hp', hvp⟩
      · exact ⟨hvk, hc, fun m hm => List.mem_cons_of_mem _ (hpend m hm), hp', hvp⟩
    have hf' := ProbOracleComp.runWith_run_interpret (Hidden := List (List Bool))
      sigForgerSignHandler (idealEnvStep sim κ) (forger κ pk) [] st1 ▸ hf
    supp_cases hf' with ⟨⟨⟨_, _⟩, l0, st0⟩, hf0, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨hvk2, hc2, hpend2, hpairs2, hvp2⟩ := ProbOracleComp.runWith_invariant idOracle
      (fun st => st.2.2.vk = some pk ∧ IdealLogInv st.1 st.2.2) hpres2 (forger κ pk) ([], st1)
      ⟨hvk1, hlog1⟩ (m0, s0) (l0, st0) hf0
    dsimp only at hvk2 hc2 hpend2 hpairs2 hvp2
    rcases hmem : l0.contains m0 with _ | _
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hver
      rw [runWith_idealEnvStep_exchange sim κ 1 (.verify pk m0 s0) .pollVerify .tickVerify
        (fun _ => rfl)] at hver
      supp_cases hver with ⟨⟨_, st3⟩, htick3, hok⟩
      supp_cases hok [ProbOracleComp.runWith_pure, fsigOnInput, SigSlots.onInput,
        SigSlots.onVerifier] with ⟨hok, -⟩
      have hnotmem : m0 ∉ l0 := fun hm => by simp [hm] at hmem
      have hns2 : hasSignedMsg st0.2.signedPairs m0 = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
        exact hnotmem (beq_iff_eq.mp he ▸ hpairs2 p hp)
      obtain ⟨-, -, -, -, -, hvo3⟩ := idealEnvStep_inr_preserves (IdealVerifyInv pk m0)
        (idealVerifyInv_onBackdoor pk m0) sim κ (.inr .tickVerify) _ (by
          simp only [fsigOnInput, SigSlots.onInput, Fin.isValue, one_ne_zero, ↓reduceIte,
            SigSlots.onVerifier, hvp2, Option.isNone_none]
          exact ⟨hc2, hvk2, hns2, fun hm => hnotmem (hpend2 m0 hm),
            fun _ _ _ he => by grind, by simp⟩) htick3
      rcases hres : st3.2.verifyOut with _ | (_ | _) <;>
        first | exact hvo3 hres | simp [hres] at hok
    · simp only [hmem, ↓reduceIte] at hver
      supp_cases hver [ProbOracleComp.runWith_pure]

/-! ### Reachable reply-length cap for `sigProtocol S` against `sigForgerEnv` -/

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
      have hx' := (runWith_lowerWith_empty b oracle _ sO).symm ▸ hx
      supp_cases hx' with ⟨y, hy, rfl⟩
      exact hfit y hy)
    (fun x hx => by
      have hx' := (runWith_lowerWith_empty b oracle _ sO).symm ▸ hx
      supp_cases hx' with ⟨y, hy, rfl⟩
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
    (fun _ hx => (by simpa only [hstep, supp_norm] using hx : _ = _) ▸ hlen)
    (fun _ hx => (by simpa only [hstep, supp_norm] using hx : _ = _) ▸ hnext)

private theorem repliesFitOn_forger_loop {α β State : Type} (S : WordSignatureScheme)
    (κ b cap msgCap sigCap : ℕ) (pk sk : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
    (hsigCap : ∀ msg, msg.length ≤ msgCap →
      ∀ sig ∈ (S.sign sk msg).eval.support, sig.length ≤ sigCap)
    (hcap : sigCap + 3 ≤ cap) {prog : FunctionOracleComp Unit α}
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
    have heq : PFunctor.FreeM.pure a = (pure a : FunctionOracleComp Unit α) := rfl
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
      refine repliesFitOn_pure_step S κ b cap oracle (realEnvStep_inl S κ 0 (.sign req.2)
          { sigOut := so } pk sk true) (Nat.zero_le _) ?_
      refine repliesFitOn_query_bind S κ b cap oracle
        (fun _ hy => by
          supp_cases hy [SigSlots.onInput, SigSlots.onSigner, Option.isSome_some,
            Option.isNone_none, Bool.and_self, realEnvStep_tickSign] with ⟨_, -, rfl⟩
          change (sigRealNetPort.reply (.inr ())).length ≤ cap
          simp only [uc_sig_simps]
          omega)
        (fun _ hy => by
          supp_cases hy [SigSlots.onInput, SigSlots.onSigner, Option.isSome_some,
            Option.isNone_none, Bool.and_self, realEnvStep_tickSign] with ⟨sig, hsig, rfl⟩
          refine repliesFitOn_pure_step S κ b cap oracle (realEnvStep_inl S κ 0 .pollSign
              { sigOut := some sig } pk sk true) ?_
            (ih sig (hc sig) (req.2 :: log) (some sig))
          have := hsigCap req.2 hq sig hsig
          change (sigPartyPort.reply (some (.signature sig))).length ≤ cap
          simp only [uc_sig_simps]
          omega)

private theorem sigReplyFit_sigForgerEnv (S : WordSignatureScheme) {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    Computational.ReplyCap (fun κ set => corruptRouter set (sigProtocol S κ set))
      WordInterface.empty sigPartyPort sigRealNetPort ∅ (sigForgerEnv forger) := by
  obtain ⟨ck, dk, hkeyLen⟩ := S.keyGen_ppt.length_le
  obtain ⟨cq, dq, hqBound⟩ := hforger.query_bounds
  obtain ⟨cs, ds, hsigLen⟩ := S.sign_ppt.length_le
  let K : ℕ → ℕ := fun κ => ck * (κ + 1) ^ dk
  let M : ℕ → ℕ := fun κ => cq * (κ + K κ + 2) ^ dq
  let L : ℕ → ℕ := fun κ => cs * (2 * K κ + M κ + 2) ^ ds
  let cap : EnvParam → ℕ := fun e => K e.secParam + L e.secParam + 4
  refine ⟨cap, by
      dsimp only [cap, L, M, K]
      fun_prop, fun e State oracle sO s0 hs0 => ?_⟩
  change s0 ∈ ((corruptRouter ∅ (sigProtocol S e.secParam ∅)).init.eval : PMF SigRealState).support
    at hs0
  supp_cases hs0 [realInit_eval] with ⟨⟨pk, sk⟩, hkeys, rfl⟩
  have hpksk := hkeyLen e.secParam (pk, sk) hkeys
  simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at hpksk
  have hsat : (forger e.secParam pk).QueriesSatisfy fun req => req.2.length ≤ M e.secParam :=
    (hqBound e.secParam pk).2.mono fun _ hlen =>
      hlen.trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by grind) dq))
  have hsigCap : ∀ msg, msg.length ≤ M e.secParam →
      ∀ sig ∈ (S.sign sk msg).eval.support, sig.length ≤ L e.secParam := fun msg hmsg sig hsig => by
    have hs := hsigLen (sk, msg) sig hsig
    simp only [length_encProd, encBits_apply] at hs
    exact hs.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by grind) ds))
  let step := @repliesFitOn_pure_step Bool State S e.secParam e.replyBound (cap e) oracle
  have htickLen : ∀ t, ((WordInterface.exec sigPartyPort sigRealNetPort).reply
      (.inr (.inr t)) (.inr ())).length ≤ cap e := fun _ => by
    change (sigRealNetPort.reply (.inr ())).length ≤ cap e
    simp only [uc_sig_simps, cap]
    omega
  unfold sigForgerEnv
  refine step (realEnvStep_inl S e.secParam 0 .keyGen {} pk sk false) (Nat.zero_le _) ?_
  refine step (realEnvStep_tickKeyGen S e.secParam pk sk) (htickLen .tickKeyGen) ?_
  refine step (realEnvStep_inl S e.secParam 0 .pollKey {} pk sk true) (by
      change (sigPartyPort.reply (some (.key pk))).length ≤ cap e
      simp only [uc_sig_simps, cap, K]
      omega) ?_
  refine repliesFitOn_forger_loop S e.secParam e.replyBound (cap e) (M e.secParam) (L e.secParam)
    pk sk oracle sO hsigCap (by grind) hsat _ ?_ [] none
  intro ⟨⟨msg, sig⟩, log⟩ so
  dsimp only
  cases log.contains msg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine step (realEnvStep_inl S e.secParam 1 (.verify pk msg sig) { sigOut := so } pk sk true)
      (Nat.zero_le _) ?_
    refine step (realEnvStep_tickVerify S e.secParam pk sk msg sig so) (htickLen .tickVerify) ?_
    exact step (realEnvStep_inl S e.secParam 1 .pollVerify
        { sigOut := so, verifyOut := some (S.verify pk msg sig) } pk sk true)
      (by change (sigPartyPort.reply (some (.verified (S.verify pk msg sig)))).length ≤ cap e
          simp only [uc_sig_simps, cap]
          omega)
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
    dsimp only [Computational.ProtocolCap]
    rw [absorbAdversary_dummy]
    exact sigReplyFit_sigForgerEnv S hforger
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  have hclose := hw.close ∅ (sigForgerEnv forger) htests (fun _ => pure []) hdraw
  simpa only [Computational.sampled, eval_exec_sigProtocol_sigForgerEnv,
    eval_exec_fsig_sigForgerEnv, Game.advantage_pure_false, pmf_norm] using hclose

end Cslib.Crypto.Protocols.UC
