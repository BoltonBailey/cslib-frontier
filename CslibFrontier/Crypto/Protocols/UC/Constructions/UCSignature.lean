/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature
public import CslibFrontier.Crypto.Protocols.UC.HybridFunctionality
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind

/-!
# The signature protocol compared with the ideal signature functionality

This module defines the signature protocol `sigProtocol S` of a signature scheme
`S : Cslib.Crypto.WordSignatureScheme` and compares it with the ideal signature functionality
`fsig` of `CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean`. In Canetti (2004,
Cryptology ePrint Archive, Report 2003/239, Section 3) the protocol realizes the functionality
exactly when `S` is existentially unforgeable under chosen-message attacks. This module proves
two concrete steps of the "if" direction. Polynomial-time certificates for the simulator and the
forger, the resulting `UC.Computational.EmulatesOn` realization and its converse, and a ledger
invariant for `fsig` are tracked in #6043, #5293, and #8377 and are not part of this module.

The protocol is the scheduling machine `sigHybrid`, which keeps the request and result slots of
`fsig`, over the private resource `sigResource S`, which holds a key pair of `S`. As in `fsig`, a
party requests an operation, the adversary schedules it, and the party polls for the result. A
corrupted signer is controlled through its inputs, as in the execution model: it neither learns
the secret key nor chooses the public key. The simulator `sigSim S` samples its own key pair,
registers the public key, signs the requested messages itself, and proposes the verdicts of `S`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigResource`, `Cslib.Crypto.Protocols.UC.sigHybrid`,
  `Cslib.Crypto.Protocols.UC.sigProtocol`: the private resource, the scheduling machine and the
  signature protocol.
* `Cslib.Crypto.Protocols.UC.sigSim`: the simulator for the dummy adversary.
* `Cslib.Crypto.Protocols.UC.ucForger`: the forger extracted from an environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_sigProtocol_of_mem`: with a corrupted signer, the protocol
  with any adversary and `fsig` with the black-box simulator give every environment the same
  output distribution.
* `Cslib.Crypto.Protocols.UC.advantage_sigProtocol_le_eufCma`: with an honest signer, the
  distinguishing advantage of every environment and adversary is at most the success probability
  of `ucForger` in the chosen-message forgery experiment of `S`.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239), Section 3.
* [S. Goldwasser, S. Micali, R. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: existential unforgeability.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open OracleComp (sumHandler withBadFlag FlagBad)

/-! ### The protocol -/

/-- Network queries: the adversary schedules key registration, signing, or verification. -/
inductive SigNetQ : Type
  | tickKeyGen
  | tickSign
  | tickVerify
  deriving DecidableEq, Repr

/-- Calls to the private resource: read or register the key, sign `msg`, or verify `sig`. -/
inductive SigResQ : Type
  | getKey
  | register
  | sign (msg : List Bool)
  | verify (pk msg sig : List Bool)
  deriving DecidableEq, Repr

/-- Replies of the private resource: the registered key, if any; whether this call registered the
key; the signature, if the resource signs; and the verdict. -/
abbrev sigResSpec : SigResQ → Type
  | .getKey => Option (List Bool)
  | .register => Bool
  | .sign _ => Option (List Bool)
  | .verify .. => Bool

/-- The scheduling machine of the signature protocol. Party inputs update the slots of `fsig`
(`SigSlots.onInput`) with the key read from the resource. When the adversary schedules an
exchange with an unanswered request, the machine calls the resource and stores the result. -/
def sigHybrid : HybridFunctionality 2 SigInput SigOutput SigNetQ Unit sigResSpec where
  State := SigSlots
  init _ _ := pure {}
  onInput i x := fun p => do
    let vk : Option (List Bool) ← ProbOracleComp.query (spec := sigResSpec) .getKey
    return p.onInput vk i x
  onBackdoor
    | .tickKeyGen => fun p =>
      if p.keyGenPending then do
        let ok : Bool ← ProbOracleComp.query (spec := sigResSpec) .register
        return ((), if ok then { p with keyGenPending := false } else p)
      else pure ((), p)
    | .tickSign => fun p =>
      match p.pendingSign with
      | some msg => do
        let r : Option (List Bool) ← ProbOracleComp.query (spec := sigResSpec) (.sign msg)
        return ((), match r with
          | some sig => { p with pendingSign := none, sigOut := some sig }
          | none => p)
      | none => pure ((), p)
    | .tickVerify => fun p =>
      match p.pendingVerify with
      | some (pk, msg, sig) => do
        let ok : Bool ← ProbOracleComp.query (spec := sigResSpec) (.verify pk msg sig)
        return ((), { p with pendingVerify := none, verifyOut := some ok })
      | none => pure ((), p)

/-- The private resource of the signature protocol at security parameter `κ`. Its state is a key
pair of `S`, sampled when it starts, and whether the key is registered. It releases the
verification key and signs only once the key is registered, and it verifies with `S`. -/
def sigResource (S : WordSignatureScheme) (κ : ℕ) : Machine OracleSpec.empty sigResSpec where
  State := (List Bool × List Bool) × Bool
  init := do
    let keys ← S.keyGen κ
    return (keys, false)
  handle
    | .getKey => fun ((pk, sk), reg) => pure (if reg then some pk else none, ((pk, sk), reg))
    | .register => fun (keys, reg) => pure (!reg, (keys, true))
    | .sign msg => fun ((pk, sk), reg) =>
      if reg then do
        let sig ← ProbOracleComp.sample (S.sign sk msg)
        return (some sig, ((pk, sk), reg))
      else pure (none, ((pk, sk), reg))
    | .verify pk msg sig => fun st => pure (S.verify pk msg sig, st)

/-- The signature protocol of `S`: the machine `sigHybrid` over the resource `sigResource S`. -/
def sigProtocol (S : WordSignatureScheme) : Protocol 2 SigInput SigOutput SigNetQ Unit :=
  sigHybrid.close fun κ _ => sigResource S κ

/-! ### The simulator -/

/-- The simulator for the dummy adversary, with a key pair of `S` sampled when it starts. It
forwards the inputs of corrupted parties to `fsig`. When the environment schedules an exchange,
it delivers its public key, its signature on the requested message, or the verdict of `S`. -/
def sigSim (S : WordSignatureScheme) :
    ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) := fun κ _ =>
  { State := List Bool × List Bool
    init := S.keyGen κ
    handle
      | .inl p => fun keys => do
        let r ← queryNet (.inl p)
        return (match r with
          | .inl out => .inl out
          | .inr _ => .inl none, keys)
      | .inr .tickKeyGen => fun (pk, sk) => do
        let _ ← queryNet (.inr (.deliverKeyGen pk))
        return (.inr (), (pk, sk))
      | .inr .tickSign => fun (pk, sk) => do
        let r ← queryNet (.inr .pollSign)
        match r with
        | .inr (.signPending (some msg)) =>
          let sig ← ProbOracleComp.sample (S.sign sk msg)
          let _ ← queryNet (.inr (.deliverSign sig))
          return (.inr (), (pk, sk))
        | _ => return (.inr (), (pk, sk))
      | .inr .tickVerify => fun keys => do
        let r ← queryNet (.inr .pollVerify)
        match r with
        | .inr (.verifyPending (some (pk, msg, sig))) =>
          let _ ← queryNet (.inr (.deliverVerify (S.verify pk msg sig)))
          return (.inr (), keys)
        | _ => return (.inr (), keys) }

/-! ### The forger -/

/-- A default reply of the resource interface: no key, not registered, no signature, reject. -/
def sigResDefault : (q : SigResQ) → sigResSpec q
  | .getKey => none
  | .register => false
  | .sign _ => none
  | .verify .. => false

/-- The bookkeeping of the forger. -/
structure ForgeState : Type where
  /-- Whether the verification key is registered. -/
  reg : Bool := false
  /-- The messages sent to the signing oracle, newest first. -/
  signed : List (List Bool) := []
  /-- The first accepted `(msg, sig)` under the challenge key with `msg` never sent for signing. -/
  latch : Option (List Bool × List Bool) := none

/-- The forger's machine. It answers the calls of the signature protocol as `sigResource` does,
with the challenge key `pk` and with the signing oracle in place of the secret key, until a
verification call accepts under `pk` a message that was not sent to the signing oracle. It
records that message and signature and from then on answers with `sigResDefault`. -/
def sigForgeMachine (S : WordSignatureScheme) (pk : List Bool) :
    Machine (fun _ : Unit × List Bool => List Bool) sigResSpec where
  State := ForgeState
  init := pure {}
  handle q := fun f =>
    if f.latch.isSome then pure (sigResDefault q, f) else
    match q with
    | .getKey => pure (if f.reg then some pk else none, f)
    | .register => pure (!f.reg, { f with reg := true })
    | .sign msg =>
      if f.reg then do
        let sig ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), msg)
        return (some sig, { f with signed := msg :: f.signed })
      else pure (none, f)
    | .verify pk' msg sig =>
      pure (S.verify pk' msg sig,
        if pk' == pk && S.verify pk' msg sig && !f.signed.contains msg then
          { f with latch := some (msg, sig) } else f)

/-- The forger extracted from a corruption set `C`, an environment `Z` for the dummy adversary
and a sampler `draw` of auxiliary inputs. Given the challenge key, it samples the auxiliary input,
runs the environment and the scheduling machine of the protocol against `sigForgeMachine`, and
outputs the recorded message and signature. -/
def ucForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) : Forger := fun κ pk => do
  let z ← ProbOracleComp.sample (draw κ)
  let out ← (sigForgeMachine S pk).runFrom
    ((routeCorrupt C (sigHybrid.toMachine κ C)).link (Z κ z)) ({} : ForgeState)
  return out.2.latch.getD ([], [])

/-! ### The joint run of the two resources -/

/-- The joint state of the comparison: the bookkeeping of the forger and the ledger of `fsig`. -/
private structure Joint extends ForgeState where
  /-- The state of `fsig`. -/
  led : SigState

/-- The initial joint state, for the corruption status `c` of the signer. -/
private def jointInit (c : Bool) : Joint := { led := { signerCorrupt := c } }

/-- One call to the private resource in both worlds at once, for the key pair `(pk, sk)`: the
reply of `sigResource S`, the reply that `fsig` dictates to `sigSim S`, and the next state. -/
private def sigJoint (S : WordSignatureScheme) (pk sk : List Bool) :
    (q : SigResQ) → Joint → ProbComp ((sigResSpec q × sigResSpec q) × Joint)
  | .getKey, ω => pure ((if ω.reg then some pk else none, ω.led.vk), ω)
  | .register, ω =>
    pure ((!ω.reg, ω.led.acceptsKey pk),
      { ω with
        reg := true
        led := if ω.led.acceptsKey pk then { ω.led with vk := some pk } else ω.led })
  | .sign msg, ω => do
    let sig ← S.sign sk msg
    return ((if ω.reg then some sig else none,
        if ω.led.acceptsSig msg sig then some sig else none),
      { ω with
        signed := if ω.reg then msg :: ω.signed else ω.signed
        led := if ω.led.acceptsSig msg sig then
          { ω.led with signedPairs := (sig, msg) :: ω.led.signedPairs } else ω.led })
  | .verify pk' msg sig, ω =>
    pure ((S.verify pk' msg sig, (ω.led.verdict pk' msg sig (S.verify pk' msg sig)).1),
      { ω with
        led := { ω.led with
          verifyTable := (ω.led.verdict pk' msg sig (S.verify pk' msg sig)).2 }
        latch := if ω.latch.isNone && pk' == pk && S.verify pk' msg sig &&
          !ω.signed.contains msg then some (msg, sig) else ω.latch })

/-- The bookkeeping resource: it answers every call as `fsig` dictates to the simulator. -/
private def sigLedger (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty sigResSpec where
  State := (List Bool × List Bool) × Joint
  init := do
    let keys ← S.keyGen κ
    return (keys, jointInit (decide ((0 : Fin 2) ∈ C)))
  handle q := fun ((pk, sk), ω) =>
    ProbOracleComp.sample ((fun ((_, a), ω') => (a, ((pk, sk), ω'))) <$> sigJoint S pk sk q ω)

/-- The joint run with the replies of `sigResource`. -/
private noncomputable def realStep (S : WordSignatureScheme) (pk sk : List Bool) (q : SigResQ)
    (ω : Joint) : PMF (sigResSpec q × Joint) :=
  (sigJoint S pk sk q ω).eval.map fun ((a, _), ω') => (a, ω')

/-- The joint run with the replies of the bookkeeping resource. -/
private noncomputable def idealStep (S : WordSignatureScheme) (pk sk : List Bool) (q : SigResQ)
    (ω : Joint) : PMF (sigResSpec q × Joint) :=
  (sigJoint S pk sk q ω).eval.map fun ((_, a), ω') => (a, ω')

/-- A run against the bookkeeping resource is the joint run with its replies. -/
private theorem eval_run_sigLedger (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    {α : Type} (P : ProbOracleComp sigResSpec α) :
    ((sigLedger S κ C).run P).eval = (S.keyGen κ).eval.bind fun keys =>
      (ProbOracleComp.runWith (idealStep S keys.1 keys.2) P
        (jointInit (decide ((0 : Fin 2) ∈ C)))).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith]
  simp only [sigLedger, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun ⟨pk, sk⟩ => ?_)
  have step : ∀ q ω, (idealStep S pk sk q ω).map (fun (a, ω') => (a, ((pk, sk), ω'))) =
      Machine.closeEval (((sigLedger S κ C).handle q).run ((pk, sk), ω)) := fun q ω =>
    (PMF.map_comp _ _ _).trans
      ((Machine.closeEval_sample _).trans (ProbComp.eval_map _ _)).symm
  exact (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state (idealStep S pk sk)
    (fun q s => Machine.closeEval (((sigLedger S κ C).handle q).run s))
    (fun ω : Joint => ((pk, sk), ω)) step P _).symm).trans (PMF.map_comp _ _ _)

/-- A run against `sigResource` is the joint run with its replies. -/
private theorem eval_run_sigResource (S : WordSignatureScheme) (κ : ℕ) (c : Bool)
    {α : Type} (P : ProbOracleComp sigResSpec α) :
    ((sigResource S κ).run P).eval = (S.keyGen κ).eval.bind fun keys =>
      (ProbOracleComp.runWith (realStep S keys.1 keys.2) P (jointInit c)).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith]
  simp only [sigResource, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun ⟨pk, sk⟩ => ?_)
  have step : ∀ q ω, (realStep S pk sk q ω).map (fun (a, ω') => (a, ((pk, sk), ω'.reg))) =
      Machine.closeEval (((sigResource S κ).handle q).run ((pk, sk), ω.reg)) := fun q ω => by
    rcases q with _ | _ | msg | ⟨pk', msg, sig⟩
    · simp only [realStep, sigJoint, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · simp only [realStep, sigJoint, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · rcases hreg : ω.reg with _ | _ <;>
        simp only [realStep, sigJoint, sigResource, hreg, StateT.run, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Machine.closeEval_bind,
          Machine.closeEval_sample, Machine.closeEval_pure, PMF.bind_const, ↓reduceIte,
          Bool.false_eq_true]
    · simp only [realStep, sigJoint, ProbComp.eval_pure, PMF.pure_map]
      rfl
  exact (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state (realStep S pk sk)
    (fun q s => Machine.closeEval (((sigResource S κ).handle q).run s))
    (fun ω : Joint => ((pk, sk), ω.reg)) step P (jointInit c)).symm).trans (PMF.map_comp _ _ _)

/-! ### The functionality with the simulator -/

private theorem stateT_pure_apply {σ α : Type} {m : Type → Type} [Monad m] (a : α) (s : σ) :
    (pure a : StateT σ m α) s = pure (a, s) := rfl

private theorem stateT_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) : (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s :=
  StateT.run_map f x s

/-- Unfold one activation of the machines compared in `eval_exec_fsig_sigSim`. -/
local macro "sig_step" : tactic => `(tactic|
  simp only [Machine.comp, routeCorrupt, corruptRouter, routeNet, liftAdversary, liftNet,
    Machine.liftRight,
    execMachine, HybridFunctionality.toMachine, IdealFunctionality.toProtocol, sigHybrid, sigSim,
    sigLedger, fsig, StateT.run, StateT.lift, stateT_pure_apply, stateT_map_apply,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, Machine.runFrom_sample,
    Machine.runFrom_map, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.liftRightProgram_pure, Machine.liftRightProgram_sample, Machine.closeProgram_bind,
    Machine.closeProgram_pure, Machine.closeProgram_sample, Machine.closeProgram_map,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, ProbOracleComp.sample_pure,
    map_pure, map_bind, pure_bind, bind_assoc, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, sigJoint, fsigOnBackdoor, fsigOnInput,
    SigState.acceptsKey, SigState.acceptsSig, Bool.false_eq_true, Bool.true_and, Bool.false_and,
    ↓reduceIte, *])

/-- `fsig` with the simulator behaves as the scheduling machine over the bookkeeping resource. -/
private theorem eval_exec_fsig_sigSim (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) (κ : ℕ) (z : List Bool) :
    (exec fsig.toProtocol (sigSim S) C Z κ z).eval =
      ((sigLedger S κ C).run ((routeCorrupt C (sigHybrid.toMachine κ C)).link (Z κ z))).eval := by
  rw [← Machine.run_comp]
  symm
  refine SSP.eval_run_eq_of_represent
    ((routeCorrupt C (sigHybrid.toMachine κ C)).comp (sigLedger S κ C))
    (execMachine fsig.toProtocol (sigSim S) κ C)
    (fun st => (st.2.1, { st.2.2.led with toSigSlots := st.1 })) ?_ ?_ (Z κ z)
  · simp only [Machine.comp, routeCorrupt, HybridFunctionality.toMachine, sigHybrid, sigLedger,
      execMachine, corruptRouter, IdealFunctionality.toProtocol, fsig, sigSim,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    rfl
  · rintro (⟨i, x⟩ | ⟨i, x⟩ | t) ⟨⟨kp, ps, so, pv, vo⟩, ⟨pk, sk⟩, ω⟩
    · by_cases hi : i ∈ C <;> sig_step <;> rfl
    · by_cases hi : i ∈ C <;> sig_step <;> rfl
    · rcases t with _ | _ | _
      · cases kp
        · sig_step
          rfl
        · sig_step
          split_ifs with h <;> simp only [h, ↓reduceIte] <;> rfl
      · cases ps
        · sig_step
          rfl
        · sig_step
          refine congrArg (PMF.bind _) (funext fun sig => ?_)
          split_ifs with h <;> simp only [h, ↓reduceIte] <;> rfl
      · rcases pv with _ | ⟨pk', msg, sig⟩ <;> sig_step <;> rfl

/-! ### Agreement of the two resources -/

private theorem mem_of_lookupVerify {tbl : List (Bool × List Bool × List Bool × List Bool)}
    {pk msg sig : List Bool} {ok : Bool} (h : lookupVerify tbl pk msg sig = some ok) :
    (ok, pk, msg, sig) ∈ tbl := by
  induction tbl with
  | nil => cases h
  | cons e tbl ih =>
    obtain ⟨ok₀, pk₀, msg₀, sig₀⟩ := e
    by_cases he : pk₀ = pk ∧ msg₀ = msg ∧ sig₀ = sig
    · obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [lookupVerify, and_self, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · simp only [lookupVerify, he, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem exists_mem_of_hasAcceptedPk {tbl : List (Bool × List Bool × List Bool × List Bool)}
    {pk : List Bool} (h : hasAcceptedPk tbl pk = true) : ∃ msg sig, (true, pk, msg, sig) ∈ tbl := by
  obtain ⟨⟨ok, pk₀, msg, sig⟩, hmem, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨msg, sig, hmem⟩

private theorem mem_of_hasSignedPair {pairs : List (List Bool × List Bool)} {msg sig : List Bool}
    (h : hasSignedPair pairs msg sig = true) : (sig, msg) ∈ pairs := by
  obtain ⟨⟨sig₀, msg₀⟩, hmem, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact hmem

/-- The four verification rules, one case each. -/
private theorem verdict_cases (s : SigState) (pk msg sig : List Bool) (ok : Bool) :
    (s.vk = some pk ∧ hasSignedPair s.signedPairs msg sig = true ∧
        s.verdict pk msg sig ok = (true, s.verifyTable)) ∨
      (s.vk = some pk ∧ s.signerCorrupt = false ∧ hasSignedMsg s.signedPairs msg = false ∧
        s.verdict pk msg sig ok = (false, (false, pk, msg, sig) :: s.verifyTable)) ∨
      (∃ r, lookupVerify s.verifyTable pk msg sig = some r ∧
        s.verdict pk msg sig ok = (r, s.verifyTable)) ∨
      s.verdict pk msg sig ok = (ok, (ok, pk, msg, sig) :: s.verifyTable) := by
  unfold SigState.verdict
  split_ifs with h1 h2
  · exact Or.inl ⟨h1.1, h1.2, rfl⟩
  · exact Or.inr (Or.inl ⟨h2.1, h2.2.1, h2.2.2, rfl⟩)
  · rcases hl : lookupVerify s.verifyTable pk msg sig with _ | r
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl ⟨r, rfl, rfl⟩))

/-- Consistency of a joint state with the scheme and the key `pk`: `pk` is registered exactly
when the resource released it; delivered signatures verify; signed messages have a delivered
signature; nothing is signed before registration; recorded verdicts are those of the scheme; and,
while no forgery is recorded, every accepted verification under `pk` is of a signed message. -/
private structure Good (S : WordSignatureScheme) (pk : List Bool) (ω : Joint) : Prop where
  vk : ω.led.vk = if ω.reg then some pk else none
  pairs : ∀ sig msg, (sig, msg) ∈ ω.led.signedPairs → S.verify pk msg sig = true
  logged : ∀ msg ∈ ω.signed, hasSignedMsg ω.led.signedPairs msg = true
  fresh : ω.reg = false → ω.signed = []
  table : ∀ ok pk' msg sig, (ok, pk', msg, sig) ∈ ω.led.verifyTable → ok = S.verify pk' msg sig
  latched : ω.latch = none →
    ∀ msg sig, (true, pk, msg, sig) ∈ ω.led.verifyTable → msg ∈ ω.signed

/-- The invariant of the joint run, for the corruption status `c` of the signer: the state is
consistent, or the signer is honest and a forgery is recorded. -/
private def JInv (S : WordSignatureScheme) (pk : List Bool) (c : Bool) (ω : Joint) : Prop :=
  ω.led.signerCorrupt = c ∧ (Good S pk ω ∨ (c = false ∧ ω.latch.isSome))

private theorem jInv_jointInit (S : WordSignatureScheme) (pk : List Bool) (c : Bool) :
    JInv S pk c (jointInit c) :=
  ⟨rfl, Or.inl ⟨rfl, fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ => rfl, fun _ _ _ _ h => (List.not_mem_nil h).elim,
    fun _ _ _ h => (List.not_mem_nil h).elim⟩⟩

/-- No call changes the corruption status of the signer or removes a recorded forgery, and a
forgery that a call records verifies under `pk` on a message not sent to the signing oracle. -/
private theorem sigJoint_mono (S : WordSignatureScheme) (pk sk : List Bool) (q : SigResQ)
    (ω : Joint) : ∀ x ∈ (sigJoint S pk sk q ω).eval.support,
      x.2.led.signerCorrupt = ω.led.signerCorrupt ∧ (ω.latch.isSome → x.2.latch.isSome) ∧
        (ω.latch = none → ∀ m σ, x.2.latch = some (m, σ) →
          S.verify pk m σ = true ∧ x.2.signed.contains m = false) := by
  rcases q with _ | _ | msg | ⟨pk', msg, sig⟩ <;>
    simp only [sigJoint, ProbComp.eval_pure, ProbComp.eval_bind, PMF.mem_support_pure_iff,
      PMF.mem_support_bind_iff]
  · rintro x rfl
    exact ⟨rfl, id, fun hl m σ h => by cases hl.symm.trans h⟩
  · rintro x rfl
    exact ⟨by dsimp only; split_ifs <;> rfl, id, fun hl m σ h => by cases hl.symm.trans h⟩
  · rintro x ⟨σ', -, rfl⟩
    exact ⟨by dsimp only; split_ifs <;> rfl, id, fun hl m σ h => by cases hl.symm.trans h⟩
  · rintro x rfl
    refine ⟨rfl, fun h => ?_, fun hl m σ h => ?_⟩
    · dsimp only
      split_ifs <;> first | rfl | exact h
    · dsimp only at h ⊢
      by_cases hcond : (ω.latch.isNone && pk' == pk && S.verify pk' msg sig &&
        !ω.signed.contains msg) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hcond
        obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
        rw [← h.1, ← h.2, ← beq_iff_eq.mp (Bool.and_eq_true_iff.mp h12).2]
        exact ⟨h3, (Bool.not_eq_true' _).mp h4⟩
      · simp only [hcond] at h
        cases hl.symm.trans h

private theorem hasSignedMsg_cons_of {pairs : List (List Bool × List Bool)} {msg₀ msg : List Bool}
    (sig : List Bool) (h : msg = msg₀ ∨ hasSignedMsg pairs msg = true) :
    hasSignedMsg ((sig, msg₀) :: pairs) msg = true := by
  change (msg₀ == msg || hasSignedMsg pairs msg) = true
  rcases h with rfl | h
  · rw [beq_self_eq_true, Bool.true_or]
  · rw [h, Bool.or_true]

/-- Every call preserves the invariant, and its two replies agree unless the signer is honest and
a forgery is recorded. -/
private theorem sigJoint_inv (S : WordSignatureScheme) {κ : ℕ} {pk sk : List Bool}
    (hk : (pk, sk) ∈ (S.keyGen κ).eval.support) (c : Bool) (q : SigResQ) (ω : Joint)
    (hω : JInv S pk c ω) : ∀ x ∈ (sigJoint S pk sk q ω).eval.support,
      JInv S pk c x.2 ∧ (x.1.1 = x.1.2 ∨ (c = false ∧ x.2.latch.isSome)) := by
  intro x hx
  have htf : ¬(true = false) := by decide
  obtain ⟨hmc, hml, -⟩ := sigJoint_mono S pk sk q ω x hx
  obtain ⟨hc, hω⟩ := hω
  by_cases hbad : c = false ∧ ω.latch.isSome
  · exact ⟨⟨hmc.trans hc, Or.inr ⟨hbad.1, hml hbad.2⟩⟩, Or.inr ⟨hbad.1, hml hbad.2⟩⟩
  have hgood : Good S pk ω := hω.resolve_right hbad
  have hnl : c = false → ω.latch = none := fun h =>
    Option.not_isSome_iff_eq_none.mp fun hl => hbad ⟨h, hl⟩
  rcases q with _ | _ | msg | ⟨pk', msg, sig⟩ <;>
    simp only [sigJoint, ProbComp.eval_pure, ProbComp.eval_bind, PMF.mem_support_pure_iff,
      PMF.mem_support_bind_iff] at hx
  · subst hx
    exact ⟨⟨hc, Or.inl hgood⟩, Or.inl hgood.vk.symm⟩
  · subst hx
    rcases Bool.eq_false_or_eq_true ω.reg with hreg | hreg
    · have hvk : ω.led.vk = some pk := hgood.vk.trans (by simp only [hreg, ↓reduceIte])
      have ha : ω.led.acceptsKey pk = false := by
        simp only [SigState.acceptsKey, hvk, Option.isNone_some, Bool.false_and]
      refine ⟨⟨hmc.trans hc, Or.inl ?_⟩, Or.inl (by simp only [ha, hreg, Bool.not_true])⟩
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hvk, hgood.pairs, hgood.logged, fun h => absurd h htf, hgood.table, hgood.latched⟩
    · have hvk : ω.led.vk = none :=
        hgood.vk.trans (by simp only [hreg, Bool.false_eq_true, ↓reduceIte])
      have hfresh : (ω.led.signerCorrupt || !hasAcceptedPk ω.led.verifyTable pk) = true := by
        rcases Bool.eq_false_or_eq_true c with hct | hcf
        · simp only [hc, hct, Bool.true_or]
        · rcases Bool.eq_false_or_eq_true (hasAcceptedPk ω.led.verifyTable pk) with hacc | hacc
          · obtain ⟨m, s, hmem⟩ := exists_mem_of_hasAcceptedPk hacc
            have hs := hgood.latched (hnl hcf) m s hmem
            rw [hgood.fresh hreg] at hs
            exact (List.not_mem_nil hs).elim
          · simp only [hacc, Bool.not_false, Bool.or_true]
      have ha : ω.led.acceptsKey pk = true := by
        simp only [SigState.acceptsKey, hvk, Option.isNone_none, hfresh, Bool.and_self]
      refine ⟨⟨hmc.trans hc, Or.inl ?_⟩, Or.inl (by simp only [ha, hreg, Bool.not_false])⟩
      simp only [ha, ↓reduceIte]
      exact ⟨rfl, hgood.pairs, hgood.logged, fun h => absurd h htf, hgood.table, hgood.latched⟩
  · obtain ⟨σ, hσ, rfl⟩ := hx
    have hver : S.verify pk msg σ = true := S.verify_sign κ pk sk hk msg σ hσ
    rcases Bool.eq_false_or_eq_true ω.reg with hreg | hreg
    · have hvk : ω.led.vk = some pk := hgood.vk.trans (by simp only [hreg, ↓reduceIte])
      have hne : lookupVerify ω.led.verifyTable pk msg σ ≠ some false := fun hl => by
        have ht := hgood.table _ _ _ _ (mem_of_lookupVerify hl)
        rw [hver] at ht
        exact absurd ht (by decide)
      have hacc : ω.led.acceptsSig msg σ = true := by
        simp only [SigState.acceptsSig, hvk]
        exact bne_iff_ne.mpr hne
      refine ⟨⟨hmc.trans hc, Or.inl ?_⟩, Or.inl (by simp only [hacc, hreg])⟩
      simp only [hacc, hreg, ↓reduceIte]
      exact ⟨hvk, fun s m h => (List.mem_cons.mp h).elim
          (fun he => by rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]; exact hver) (hgood.pairs s m),
        fun m h => hasSignedMsg_cons_of σ ((List.mem_cons.mp h).imp_right (hgood.logged m)),
        fun h => absurd h htf, hgood.table,
        fun hl m s h => List.mem_cons_of_mem _ (hgood.latched hl m s h)⟩
    · have hvk : ω.led.vk = none :=
        hgood.vk.trans (by simp only [hreg, Bool.false_eq_true, ↓reduceIte])
      have hacc : ω.led.acceptsSig msg σ = false := by simp only [SigState.acceptsSig, hvk]
      refine ⟨⟨hmc.trans hc, Or.inl ?_⟩, Or.inl (by simp only [hacc, hreg])⟩
      simp only [hacc, hreg, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hvk, hgood.pairs, hgood.logged, fun _ => hgood.fresh hreg, hgood.table, hgood.latched⟩
  · subst hx
    generalize hL : (if ω.latch.isNone && pk' == pk && S.verify pk' msg sig &&
      !ω.signed.contains msg then some (msg, sig) else ω.latch) = L
    have hL0 : L = none → ω.latch = none ∧
        (pk' = pk → S.verify pk' msg sig = true → msg ∈ ω.signed) := by
      intro hLn
      rw [← hL] at hLn
      by_cases hcond : (ω.latch.isNone && pk' == pk && S.verify pk' msg sig &&
        !ω.signed.contains msg) = true
      · simp only [hcond, ↓reduceIte, reduceCtorEq] at hLn
      · simp only [hcond] at hLn
        refine ⟨hLn, fun hpk hv => ?_⟩
        rcases Bool.eq_false_or_eq_true (ω.signed.contains msg) with h | h
        · exact List.contains_iff_mem.mp h
        · exact absurd (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
            ⟨Bool.and_eq_true_iff.mpr ⟨Option.isNone_iff_eq_none.mpr hLn, beq_iff_eq.mpr hpk⟩,
              hv⟩, by simp only [h, Bool.not_false]⟩) hcond
    have hvk : ∀ pk₀, ω.led.vk = some pk₀ → pk₀ = pk := fun pk₀ h => by
      have h' := hgood.vk.symm.trans h
      by_cases hreg : ω.reg = true
      · simp only [hreg, ↓reduceIte, Option.some.injEq] at h'
        exact h'.symm
      · simp only [hreg, ↓reduceIte, reduceCtorEq] at h'
    have key : ∀ (a : Bool) (T : List (Bool × List Bool × List Bool × List Bool)),
        (S.verify pk' msg sig = a ∧ (∀ ok pk₁ m s, (ok, pk₁, m, s) ∈ T → ok = S.verify pk₁ m s) ∧
          (L = none → ∀ m s, (true, pk, m, s) ∈ T → m ∈ ω.signed)) ∨ (c = false ∧ L.isSome) →
        JInv S pk c { ω with led := { ω.led with verifyTable := T }, latch := L } ∧
          (S.verify pk' msg sig = a ∨ (c = false ∧ L.isSome)) := by
      rintro a T (⟨ha, hT, hl⟩ | hb)
      · exact ⟨⟨hc, Or.inl ⟨hgood.vk, hgood.pairs, hgood.logged, hgood.fresh, hT, hl⟩⟩, Or.inl ha⟩
      · exact ⟨⟨hc, Or.inr hb⟩, Or.inr hb⟩
    have tcons : ∀ a : Bool, a = S.verify pk' msg sig → ∀ ok pk₁ m s,
        (ok, pk₁, m, s) ∈ (a, pk', msg, sig) :: ω.led.verifyTable → ok = S.verify pk₁ m s := by
      intro a ha ok pk₁ m s h
      rcases List.mem_cons.mp h with he | h'
      · simp only [Prod.mk.injEq] at he
        rw [he.1, he.2.1, he.2.2.1, he.2.2.2]
        exact ha
      · exact hgood.table ok pk₁ m s h'
    have lcons : ∀ a : Bool, L = none → (a = true → pk' = pk → msg ∈ ω.signed) → ∀ m s,
        (true, pk, m, s) ∈ (a, pk', msg, sig) :: ω.led.verifyTable → m ∈ ω.signed := by
      intro a hLn ha m s h
      rcases List.mem_cons.mp h with he | h'
      · simp only [Prod.mk.injEq] at he
        rw [he.2.2.1]
        exact ha he.1.symm he.2.1.symm
      · exact hgood.latched (hL0 hLn).1 m s h'
    rcases verdict_cases ω.led pk' msg sig (S.verify pk' msg sig) with
      ⟨h1, h2, e⟩ | ⟨h1, h2, h3, e⟩ | ⟨r, h1, e⟩ | e <;> rw [e]
    · have hv : S.verify pk' msg sig = true := by
        rw [hvk pk' h1]
        exact hgood.pairs sig msg (mem_of_hasSignedPair h2)
      exact key true _ (Or.inl ⟨hv, hgood.table, fun hLn => hgood.latched (hL0 hLn).1⟩)
    · have hpk := hvk pk' h1
      rcases Bool.eq_false_or_eq_true (S.verify pk' msg sig) with hv | hv
      · refine key false _ (Or.inr ⟨hc.symm.trans h2, Option.isSome_iff_ne_none.mpr fun hLn => ?_⟩)
        have hs := hgood.logged msg ((hL0 hLn).2 hpk hv)
        rw [h3] at hs
        exact absurd hs (by decide)
      · exact key false _ (Or.inl ⟨hv, tcons false hv.symm,
          fun hLn => lcons false hLn fun h _ => absurd h (by decide)⟩)
    · exact key r _ (Or.inl ⟨(hgood.table _ _ _ _ (mem_of_lookupVerify h1)).symm, hgood.table,
        fun hLn => hgood.latched (hL0 hLn).1⟩)
    · exact key (S.verify pk' msg sig) _ (Or.inl ⟨rfl, tcons _ rfl,
        fun hLn => lcons _ hLn fun hv hpk => (hL0 hLn).2 hpk hv⟩)

/-! ### Corrupted signer -/

/-- Concrete step for a corrupted signer: the signature protocol with any adversary and `fsig`
with the black-box simulator give every environment the same output distribution, for every
signature scheme. -/
theorem eval_exec_sigProtocol_of_mem (S : WordSignatureScheme) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit AdvQ AdvR) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (Z : Environment 2 SigInput SigOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (sigProtocol S) A C Z κ z).eval =
      (exec fsig.toProtocol (compSim (sigSim S) A) C Z κ z).eval := by
  rw [exec_compSim, eval_exec_fsig_sigSim, sigProtocol, HybridFunctionality.exec_close,
    eval_run_sigResource S κ true, eval_run_sigLedger, decide_eq_true h0]
  refine Probability.PMF.bind_congr_on_support _ _ _ ?_
  rintro ⟨pk, sk⟩ hk
  have preserve : ∀ q ω, JInv S pk true ω → ∀ a ω',
      (a, ω') ∈ (realStep S pk sk q ω).support → JInv S pk true ω' := by
    intro q ω hω a ω' hmem
    obtain ⟨⟨⟨aR, aI⟩, ω''⟩, hx, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    rw [← (Prod.mk.inj he).2]
    exact (sigJoint_inv S hk true q ω hω _ hx).1
  have step : ∀ q ω, JInv S pk true ω →
      (realStep S pk sk q ω).map (fun (a, ω') => (a, id ω')) = idealStep S pk sk q (id ω) := by
    intro q ω hω
    rw [realStep, idealStep, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ ?_
    rintro ⟨⟨aR, aI⟩, ω'⟩ hx
    rcases (sigJoint_inv S hk true q ω hω _ hx).2 with h | ⟨⟨⟩, -⟩
    exact congrArg (fun a => PMF.pure (a, ω')) h
  exact ((congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state_of_invariant
    (realStep S pk sk) (idealStep S pk sk) id (JInv S pk true) preserve step _ (jointInit true)
    (jInv_jointInit S pk true)).symm).trans (PMF.map_comp _ _ _)).symm

/-! ### Honest signer -/

/-- The joint run with the replies of `sigResource`, frozen once a forgery is recorded. -/
private noncomputable def frozenStep (S : WordSignatureScheme) (pk sk : List Bool) (q : SigResQ)
    (ω : Joint) : PMF (sigResSpec q × Joint) :=
  if ω.latch.isSome then PMF.pure (sigResDefault q, ω) else realStep S pk sk q ω

/-- Whether the forgery recorded in `f` wins the experiment with signing queries `queried`. -/
private def forgeWins (S : WordSignatureScheme) (pk : List Bool) (f : ForgeState)
    (queried : List (List Bool)) : Bool :=
  !queried.contains (f.latch.getD ([], [])).1 &&
    S.verify pk (f.latch.getD ([], [])).1 (f.latch.getD ([], [])).2

/-- Unfold one call to `sigForgeMachine` and to the frozen joint run. -/
local macro "forge_step" : tactic => `(tactic|
  simp only [frozenStep, realStep, sigJoint, sigForgeMachine, StateT.run, Option.isSome_none,
    Option.isSome_some, Option.isNone_none, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const,
    PMF.bind_bind, PMF.pure_bind, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, WordSignatureScheme.signingOracle,
    SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, *])

/-- The forger's machine with the signing oracle runs a program as the frozen joint run does. -/
private theorem runWith_runFrom_sigForgeMachine (S : WordSignatureScheme) (pk sk : List Bool)
    {α : Type} (P : ProbOracleComp sigResSpec α) :
    ProbOracleComp.runWith (fun q l => (S.signingOracle sk q l).eval)
        ((sigForgeMachine S pk).runFrom P ({} : ForgeState)) [] =
      (ProbOracleComp.runWith (frozenStep S pk sk) P (jointInit false)).map
        (fun y => ((y.1, y.2.toForgeState), y.2.signed) :
          α × Joint → (α × (sigForgeMachine S pk).State) × List (List Bool)) := by
  have step : ∀ (q : SigResQ) (ω : Joint),
      (frozenStep S pk sk q ω).map (fun (a, ω') => (a, (ω'.toForgeState, ω'.signed))) =
        (ProbOracleComp.runWith (fun q l => (S.signingOracle sk q l).eval)
          (((sigForgeMachine S pk).handle q).run ω.toForgeState) ω.signed).map
            (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) := by
    rintro q ⟨⟨reg, signed, latch⟩, led⟩
    rcases latch with _ | l
    · rcases q with _ | _ | msg | ⟨pk', msg, sig⟩
      · forge_step
      · forge_step
      · cases reg <;> forge_step
      · rcases Bool.eq_false_or_eq_true (pk' == pk && S.verify pk' msg sig &&
          !signed.contains msg) with hX | hX <;> forge_step
    · forge_step
  exact (ProbOracleComp.runWith_run_interpret (Hidden := ForgeState) (sigForgeMachine S pk).handle
    _ P {} []).trans ((congrArg (PMF.map _) (ProbOracleComp.runWith_map_state (frozenStep S pk sk)
      _ (fun ω : Joint => (ω.toForgeState, ω.signed)) step P (jointInit false)).symm).trans
      (PMF.map_comp _ _ _))

/-- A recorded forgery in the run against `sigResource` is at most as likely as a winning
forgery in the frozen run. -/
private theorem latch_le_forgeWins (S : WordSignatureScheme) (pk sk : List Bool) {α : Type}
    (P : ProbOracleComp sigResSpec α) :
    (ProbOracleComp.runWith (realStep S pk sk) P (jointInit false)).toOuterMeasure
        {y | y.2.latch.isSome} ≤
      ((ProbOracleComp.runWith (frozenStep S pk sk) P (jointInit false)).map
        fun y => forgeWins S pk y.2.toForgeState y.2.signed) true := by
  have hiub := (⟨fun q ω (hω : ¬ω.latch.isSome = true) a ω' _ => by
      simp only [frozenStep, hω, Bool.false_eq_true, ↓reduceIte],
    fun q ω hω x hx => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact (sigJoint_mono S pk sk q ω y hy).2.1 hω,
    fun q ω (hω : ω.latch.isSome = true) x hx => by
      simp only [frozenStep, hω, ↓reduceIte, PMF.mem_support_pure_iff] at hx
      rw [hx]
      exact hω⟩ : OracleComp.IdenticalUntilBad (realStep S pk sk) (frozenStep S pk sk)
        fun ω => ω.latch.isSome).probOracleComp
  have hstep : ∀ q ω, (∀ m σ, ω.latch = some (m, σ) →
      S.verify pk m σ = true ∧ ω.signed.contains m = false) → ∀ a ω',
      (a, ω') ∈ (frozenStep S pk sk q ω).support → ∀ m σ, ω'.latch = some (m, σ) →
        S.verify pk m σ = true ∧ ω'.signed.contains m = false := by
    intro q ω hω a ω' hmem
    by_cases hl : ω.latch.isSome = true
    · simp only [frozenStep, hl, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rw [hmem.2]
      exact hω
    · simp only [frozenStep, hl] at hmem
      obtain ⟨⟨⟨aR, aI⟩, ω₁⟩, hx, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      rw [← (Prod.mk.inj he).2]
      exact (sigJoint_mono S pk sk q ω _ hx).2.2 (Option.not_isSome_iff_eq_none.mp hl)
  refine (hiub.bad_eq P _).trans_le ((PMF.toOuterMeasure_mono _ ?_).trans_eq
    ((PMF.toOuterMeasure_map_apply _ _ _).symm.trans (PMF.toOuterMeasure_apply_singleton _ _)))
  rintro ⟨a, ω⟩ ⟨hl, hsupp⟩
  obtain ⟨⟨m, σ⟩, hm⟩ : ∃ p, ω.latch = some p := Option.isSome_iff_exists.mp hl
  obtain ⟨hv, hc⟩ := ProbOracleComp.runWith_invariant (frozenStep S pk sk) _ hstep P _
    (fun m σ h => by cases h) a ω hsupp m σ hm
  simp only [Set.mem_preimage, Set.mem_singleton_iff, forgeWins, hm, Option.getD_some, hc, hv,
    Bool.not_false, Bool.and_self]

open Classical in
/-- The joint step with the reply chosen by `sel`, flagged when the two replies differ. -/
private noncomputable def flagStep (S : WordSignatureScheme) (pk sk : List Bool)
    (sel : (q : SigResQ) → sigResSpec q × sigResSpec q → sigResSpec q) (q : SigResQ)
    (ω : Joint) : PMF (sigResSpec q × (Joint × Bool)) :=
  (sigJoint S pk sk q ω).eval.map fun x => (sel q x.1, (x.2, decide (x.1.1 ≠ x.1.2)))

/-- For a supported key pair, the outputs of a program against the two resources differ by at
most the probability that the frozen run records a winning forgery. -/
private theorem apply_runWith_le_add_forgeWins (S : WordSignatureScheme) {κ : ℕ}
    {keys : List Bool × List Bool} (hk : keys ∈ (S.keyGen κ).eval.support)
    (P : ProbOracleComp sigResSpec Bool) (b : Bool) :
    ((ProbOracleComp.runWith (realStep S keys.1 keys.2) P (jointInit false)).map Prod.fst b ≤
      (ProbOracleComp.runWith (idealStep S keys.1 keys.2) P (jointInit false)).map Prod.fst b +
        ((ProbOracleComp.runWith (frozenStep S keys.1 keys.2) P (jointInit false)).map
          fun y => forgeWins S keys.1 y.2.toForgeState y.2.signed) true) ∧
    ((ProbOracleComp.runWith (idealStep S keys.1 keys.2) P (jointInit false)).map Prod.fst b ≤
      (ProbOracleComp.runWith (realStep S keys.1 keys.2) P (jointInit false)).map Prod.fst b +
        ((ProbOracleComp.runWith (frozenStep S keys.1 keys.2) P (jointInit false)).map
          fun y => forgeWins S keys.1 y.2.toForgeState y.2.signed) true) := by
  obtain ⟨pk, sk⟩ := keys
  have hiub := ProbOracleComp.identicalUntilBad_withBadFlag
    (flagStep S pk sk fun _ => Prod.fst) (flagStep S pk sk fun _ => Prod.snd) fun q ω a ω' => by
      classical
      simp only [flagStep, PMF.map_apply]
      refine tsum_congr fun x => ?_
      by_cases h : x.1.1 = x.1.2
      · rw [h]
      · have hne : ∀ r : sigResSpec q, (a, ω', false) ≠ (r, x.2, decide (x.1.1 ≠ x.1.2)) :=
          fun r he => absurd ((Prod.mk.inj (Prod.mk.inj he).2).2.trans (decide_eq_true h))
            (by decide)
        simp only [hne]
  have hR := ProbOracleComp.runWith_withBadFlag_map_fst (flagStep S pk sk fun _ => Prod.fst)
    (realStep S pk sk) (fun q ω => PMF.map_comp _ _ _) P (jointInit false) false
  have hI := ProbOracleComp.runWith_withBadFlag_map_fst (flagStep S pk sk fun _ => Prod.snd)
    (idealStep S pk sk) (fun q ω => PMF.map_comp _ _ _) P (jointInit false) false
  have hstep : ∀ q (st : Joint × Bool),
      JInv S pk false st.1 ∧ (st.2 = true → st.1.latch.isSome) → ∀ a st',
      (a, st') ∈ (withBadFlag (flagStep S pk sk fun _ => Prod.fst) q st).support →
        JInv S pk false st'.1 ∧ (st'.2 = true → st'.1.latch.isSome) := by
    rintro q ⟨ω, c⟩ ⟨hω, hc⟩ a st' hmem
    obtain ⟨y, hy, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain rfl := (Prod.mk.inj he).2
    obtain ⟨hinv, hag⟩ := sigJoint_inv S hk false q ω hω x hx
    refine ⟨hinv, fun hflag => ?_⟩
    rcases Bool.or_eq_true_iff.mp hflag with h | h
    · exact (sigJoint_mono S pk sk q ω x hx).2.1 (hc h)
    · classical exact (hag.resolve_left (of_decide_eq_true h)).2
  have hbad : (ProbOracleComp.runWith (withBadFlag (flagStep S pk sk fun _ => Prod.fst)) P
      (jointInit false, false)).toOuterMeasure {x | FlagBad x.2} ≤
      ((ProbOracleComp.runWith (frozenStep S pk sk) P (jointInit false)).map
        fun y => forgeWins S pk y.2.toForgeState y.2.signed) true := by
    refine le_trans ?_ (latch_le_forgeWins S pk sk P)
    rw [← hR, PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_mono _ ?_
    rintro ⟨a, ω, c⟩ ⟨hc, hsupp⟩
    exact (ProbOracleComp.runWith_invariant _ (fun st : Joint × Bool =>
      JInv S pk false st.1 ∧ (st.2 = true → st.1.latch.isSome)) hstep P _
      ⟨jInv_jointInit S pk false, fun h => absurd h (by decide)⟩ a (ω, c) hsupp).2 hc
  have h₁ := hiub.bind_apply_le P (jointInit false, false)
    (PMF.pure ∘ (Prod.fst ∘ Prod.map id Prod.fst)) b
  have h₂ := hiub.symm.bind_apply_le P (jointInit false, false)
    (PMF.pure ∘ (Prod.fst ∘ Prod.map id Prod.fst)) b
  rw [← hiub.bad_eq P (jointInit false, false)] at h₂
  rw [PMF.bind_pure_comp, PMF.bind_pure_comp, ← PMF.map_comp, ← PMF.map_comp, hR, hI] at h₁ h₂
  exact ⟨h₁.trans (add_le_add le_rfl hbad), h₂.trans (add_le_add le_rfl hbad)⟩

/-- Concrete step for an honest signer: the distinguishing advantage of every environment and
adversary between the signature protocol and `fsig` with the black-box simulator is at most the
probability that `ucForger` wins the chosen-message forgery experiment of `S`. That `ucForger` is
efficient when the environment and the adversary are (and the resulting computational UC emulation
statement) is tracked in #6043 and #5293 and is not proved here. -/
theorem advantage_sigProtocol_le_eufCma (S : WordSignatureScheme) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit AdvQ AdvR) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (Z : Environment 2 SigInput SigOutput AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage (Computational.sampled (exec (sigProtocol S) A C Z) draw κ)
        (Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C Z) draw κ) ≤
      Game.succProbability (S.eufCmaGame (ucForger S C (absorbAdversary C A Z) draw) κ).eval := by
  have hgame : (S.eufCmaGame (ucForger S C (absorbAdversary C A Z) draw) κ).eval =
      (draw κ).eval.bind fun z => (S.keyGen κ).eval.bind fun keys =>
        (ProbOracleComp.runWith (frozenStep S keys.1 keys.2)
          ((routeCorrupt C (sigHybrid.toMachine κ C)).link (absorbAdversary C A Z κ z))
          (jointInit false)).map fun y => forgeWins S keys.1 y.2.toForgeState y.2.signed := by
    refine Eq.trans ?_ (PMF.bind_comm _ _ _)
    rw [WordSignatureScheme.eufCmaGame, ProbComp.eval_bind]
    refine congrArg _ (funext fun keys => ?_)
    rw [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    refine Eq.trans (Probability.PMF.bind_congr_on_support _ _ (fun out => PMF.pure
      (!out.2.contains out.1.1 && S.verify keys.1 out.1.1 out.1.2))
      fun ⟨⟨m, σ⟩, l⟩ _ => ProbComp.eval_pure _) ?_
    simp only [ucForger, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, runWith_runFrom_sigForgeMachine, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def]
    exact congrArg _ (funext fun z => PMF.bind_pure_comp _ _)
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, hgame]
  refine Game.advantage_le_of_apply_le (PMF.apply_ne_top _ _) ?_ ?_ <;>
    simp only [Computational.sampled, sigProtocol, HybridFunctionality.exec_close, exec_compSim,
      eval_exec_fsig_sigSim, eval_run_sigLedger, eval_run_sigResource S κ false,
      decide_eq_false h0]
  · exact PMF.bind_apply_le_add_on_support _ _ fun z _ => PMF.bind_apply_le_add_on_support _ _
      fun keys hk => (apply_runWith_le_add_forgeWins S hk _ true).1
  · exact PMF.bind_apply_le_add_on_support _ _ fun z _ => PMF.bind_apply_le_add_on_support _ _
      fun keys hk => (apply_runWith_le_add_forgeWins S hk _ true).2

end Cslib.Crypto.Protocols.UC
