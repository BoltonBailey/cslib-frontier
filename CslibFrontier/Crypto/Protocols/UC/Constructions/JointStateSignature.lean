/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Handlers
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Joint-state signatures realize multi-session signatures

Several sessions of a protocol that each use a copy of the ideal signature functionality `fsig`
can share one copy: session `j` signs and verifies `tagSession j msg` in place of `msg`. This
module proves that the resulting protocol `jucSigProtocol m`, over one copy of `fsig`, realizes
the multi-session extension `fsig.multiSession (Fin m)`, in which each of the `m` sessions has a
copy of its own. This is the signature instance of universal composition with joint state
([CanettiRabin2003]) in the execution model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`
([Canetti2020]).

The protocol, the simulator `jucSigSim` and the statements below are constructions of this
library for that model. They follow the idea of [CanettiRabin2003] and are not transcriptions of
results proved there. The proof is a simulation: the relation `JucSim` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Invariant.lean` holds
initially and is kept by every activation, with equal replies
(`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Simulation.lean`), so the
environment has the same view of the two executions. No step is probabilistic, and the error is
zero.

## Scope

* The number `m` of sessions is fixed, corruption is static and the same in every session, and
  messages are pulled. Adaptive corruption, sessions created during the run and pushed
  notifications are not modelled (#8377).
* The shared functionality is the ideal `fsig`. Replacing it by a signature scheme that is
  existentially unforgeable under chosen-message attacks needs the computational notion of
  emulation and is not done here; the polynomial bounds of `Realizes` count calls and not running
  time (#6043).

## Main definitions

This module has no definitions of its own. The protocol `jucSigProtocol` and the simulator
`jucSigSim` are defined in
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.jucSigSim_polyBounded`: the simulator makes at most two calls in an
  activation.
* `Cslib.Crypto.Protocols.UC.eval_exec_jucSig_eq`: for every set of corrupted parties and every
  environment, the protocol with the dummy adversary and the multi-session functionality with the
  simulator give the same output law.
* `Cslib.Crypto.Protocols.UC.jucSigProtocol_realizes`: the protocol realizes
  `fsig.multiSession (Fin m)`.
* `Cslib.Crypto.Protocols.UC.eval_exec_jucSig_compSim_eq`: for every adversary `A`, the execution
  of the protocol with `A` and the execution of the multi-session functionality with
  `compSim (jucSigSim m) A` give the same output law at every security parameter and input.
* `Cslib.Crypto.Protocols.UC.jucSig_close`: for every adversary `A`, the execution of the protocol
  with `A` and the execution of the multi-session functionality with `compSim (jucSigSim m) A` are
  close as runs.
* `Cslib.Crypto.Protocols.UC.jucSig_emulates_composeMulti`: a protocol whose `m` sessions each
  call `fsig` is emulated by its joint-state form over one copy of `fsig`.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729: the multi-session extension of a functionality and signatures with joint state.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and emulation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### The cost of the simulator -/

/-- A program that issues the delivery to the copy of a session, if there is one, makes at most
one call. -/
private theorem isQueryBounded_forward {m : ℕ}
    (o : Option (SubSessionBackdoor (Fin m) SigBackQ)) (r : JucRoutedR) (e : SigState) :
    OracleComp.IsCostBounded (fun _ => 1)
      ((match o with
        | some d =>
          queryNet (NetQ := JucIdealQ m) (NetR := RoutedNetR SigOutput SigBackR) (.inr d) >>=
            fun _ => pure ()
        | none => pure ()) >>= fun _ => pure (r, e)) 1 := by
  cases o with
  | none => exact (OracleComp.IsCostBounded.pure _ 1).bind_pure
  | some d => exact (OracleComp.IsCostBounded.query _).bind_pure.bind_pure

/-- A program that issues one network call unless a condition holds makes at most one call. -/
private theorem isQueryBounded_unless {Q R α : Type} (c : Prop) [Decidable c] (q : Q) (a : α)
    (F : R → α) :
    OracleComp.IsCostBounded (fun _ => 1)
      (if c then pure a else queryNet q >>= fun r => pure (F r)) 1 := by
  split_ifs
  · exact .pure _ _
  · exact (OracleComp.IsCostBounded.query _).bind_pure

/-- Library infrastructure (no cited result): the simulator `jucSigSim` makes at most two calls
in an activation: a poll of the copy of a session and a delivery to it, or one forwarded call.
The bound counts calls and not running time (#6043). -/
theorem jucSigSim_polyBounded (m : ℕ) : (jucSigSim m).PolyBounded 2 := by
  intro κ C
  have h2 : (2 : Polynomial ℕ).eval κ = 2 := by simp only [Polynomial.eval_ofNat]
  have hb : 1 + 1 ≤ (2 : Polynomial ℕ).eval κ := by omega
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q e => OracleComp.IsCostBounded.mono ?_ hb⟩
  rcases q with p | (j | ⟨i, j⟩) | q
  · exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 1
  · refine (OracleComp.IsCostBounded.query _).bind fun r => ?_
    split_ifs
    · refine OracleComp.IsCostBounded.bind_pure ?_
      split
      · exact (OracleComp.IsCostBounded.query _).bind_pure
      · exact .pure _ _
    · exact .pure _ _
  · exact (isQueryBounded_unless _ _ _ _).mono (Nat.le_add_right 1 1)
  · exact (isQueryBounded_forward _ _ _).mono (Nat.le_add_right 1 1)

/-! ### The two executions agree -/

/-- Two computations that return related results are exchanged under continuations that agree on
related states. -/
private theorem bind_eq_of_pure {M : Type → Type} [Monad M] [LawfulMonad M] {ρ S₁ S₂ β : Type}
    (Rel : S₁ → S₂ → Prop) {a₁ : M (ρ × S₁)} {a₂ : M (ρ × S₂)} {p₁ : ρ × S₁} {p₂ : ρ × S₂}
    {k₁ : ρ × S₁ → M β} {k₂ : ρ × S₂ → M β} (h₁ : a₁ = pure p₁) (h₂ : a₂ = pure p₂)
    (ho : p₁.1 = p₂.1) (hr : Rel p₁.2 p₂.2)
    (hk : ∀ r s₁ s₂, Rel s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) : a₁ >>= k₁ = a₂ >>= k₂ := by
  obtain ⟨r₁, s₁⟩ := p₁
  obtain ⟨r₂, s₂⟩ := p₂
  rw [h₁, h₂, pure_bind, pure_bind, show r₁ = r₂ from ho]
  exact hk r₂ s₁ s₂ hr

/-- From related states, the protocol machine and the simulator machine answer every program
alike: this is `Machine.runFrom_intertwine` for the relation `JucSim`, whose steps are
`JucSim.party` and `JucSim.net`. -/
private theorem jucMachine_runFrom_eq (m κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (protocolSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR) α)
    {x : JucState m × SigState} {y : SigState × MultiSessionState 2 (Fin m) SigState}
    (h : JucSim C x y) :
    Prod.fst <$> (jucRealMachine m κ C).runFrom prog x =
      Prod.fst <$> (jucIdealMachine m κ C).runFrom prog y := by
  refine (map_eq_pure_bind _ _).trans (Eq.trans ?_ (map_eq_pure_bind _ _).symm)
  refine Machine.runFrom_intertwine (jucRealMachine m κ C) (jucIdealMachine m κ C)
    (fun _ => True) (fun x y => JucSim C x y) prog
    (.of_forall (fun q => by cases q <;> trivial) _) x y h (fun p => pure p.1)
    (fun p => pure p.1) (fun _ _ _ _ => rfl) fun q x' y' k₁ k₂ _ h' hk => ?_
  obtain ⟨s, e⟩ := x'
  obtain ⟨e', t⟩ := y'
  have hs : JucSim C (s, e) (e', t) := h'
  rcases q with ⟨i, req⟩ | q
  · by_cases hi : i ∈ C
    · exact bind_eq_of_pure (JucSim C) (jucRealMachine_handle_inl_of_mem m κ C hi req s e)
        (jucIdealMachine_handle_inl_of_mem m κ C hi req e' t) rfl hs hk
    · exact bind_eq_of_pure (JucSim C) (jucRealMachine_handle_inl_of_notMem m κ C hi req s e)
        (jucIdealMachine_handle_inl_of_notMem m κ C hi req e' t) (hs.party i req).1
        (hs.party i req).2 hk
  · exact bind_eq_of_pure (JucSim C) (jucRealMachine_handle_net m κ C q s e)
      (jucIdealMachine_handle_net m κ C q e' t) (hs.net q).1 (hs.net q).2 hk

/-- The protocol machine and the simulator machine run every program to the same closed program:
both start from fixed states, and these are related. -/
private theorem jucMachine_run_eq (m κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (protocolSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR) α) :
    (jucRealMachine m κ C).run prog = (jucIdealMachine m κ C).run prog := by
  have h₁ : (jucRealMachine m κ C).link prog =
      Prod.fst <$> (jucRealMachine m κ C).runFrom prog
        (({} : JucState m), ({ signerCorrupt := decide ((0 : Fin 2) ∈ C) } : SigState)) := rfl
  have h₂ : (jucIdealMachine m κ C).link prog =
      Prod.fst <$> (jucIdealMachine m κ C).runFrom prog
        (({ signerCorrupt := decide ((0 : Fin 2) ∈ C) } : SigState),
          ({ secParam := κ, corrupted := C, sessions := fun _ => none } :
            MultiSessionState 2 (Fin m) SigState)) := rfl
  exact congrArg Machine.closeProgram
    (h₁.trans ((jucMachine_runFrom_eq m κ C prog (JucSim.init C κ)).trans h₂.symm))

/-! ### Realization -/

/-- **The joint-state signature protocol and its simulation have the same output law.** For every
number `m` of sessions, every set of corrupted parties and every environment, the environment's
output has the same law in the execution of `jucSigProtocol m`, which runs all sessions over one
copy of `fsig`, with the dummy adversary, and in the execution of the multi-session functionality
`fsig.multiSession (Fin m)` with the simulator `jucSigSim m`. No assumption is made, and the error
is zero. Library construction after [CanettiRabin2003]: the statement is about this library's
protocol and functionalities in its execution model (static corruption, a fixed number of
sessions, pulled messages; #8377) and is not a result of the literature. -/
theorem eval_exec_jucSig_eq (m : ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol m) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  exact congrArg ProbComp.eval (jucMachine_run_eq m κ C (Z κ z))

/-- **Joint-state signatures realize multi-session signatures.** The protocol `jucSigProtocol m`,
in which `m` sessions share one copy of the ideal signature functionality `fsig` and tag their
messages with the session, realizes the multi-session extension `fsig.multiSession (Fin m)`: the
simulator is `jucSigSim m`, and the error is zero by `eval_exec_jucSig_eq`. Library construction
after [CanettiRabin2003], in this library's call-bounded execution model with static corruption,
a fixed number of sessions and pulled messages (#8377). The shared functionality is ideal; its
replacement by a signature scheme is not part of the statement (#6043). -/
theorem jucSigProtocol_realizes (m : ℕ) :
    Realizes (jucSigProtocol m) (fsig.multiSession (Fin m)) := by
  have h : EmulatesDummyWithin (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol 2
      (fun _ _ => 0) :=
    ⟨jucSigSim m, jucSigSim_polyBounded m, fun C Z pZ _ κ z =>
      le_of_eq ((congrArg
        (fun d => Game.advantage d
          (exec (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C Z κ z).eval)
        (eval_exec_jucSig_eq m C Z κ z)).trans (Game.advantage_self _))⟩
  exact h.emulatesWithin.emulates fun _ _ => negligible_zero

/-- **Pointwise output-law equality for every adversary.** For every adversary `A`, every set of
corrupted parties, every environment, every security parameter, and every input, the execution of
`jucSigProtocol m` with `A` and the execution of `fsig.multiSession (Fin m)` with the simulator
`compSim (jucSigSim m) A` have the same output law. No polynomial bound is assumed. Library
construction, in the model of `eval_exec_jucSig_eq` (#8377). -/
theorem eval_exec_jucSig_compSim_eq (m : ℕ) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput _ _ Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol m) A C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z κ z).eval :=
  (congrArg ProbComp.eval (exec_eq_exec_dummy _ A C Z κ z)).trans
    ((eval_exec_jucSig_eq m C (absorbAdversary C A Z) κ z).trans
      (congrArg ProbComp.eval (exec_compSim _ (jucSigSim m) A C Z κ z)).symm)

/-- **Closeness for every adversary.** For every adversary `A`, every set of corrupted parties
and every environment, the execution of `jucSigProtocol m` with `A` and the execution of
`fsig.multiSession (Fin m)` with the simulator `compSim (jucSigSim m) A` are close as runs: their
output laws are equal at every security parameter and every input. No polynomial bound is
assumed. Library construction, in the model of `eval_exec_jucSig_eq` (#8377). -/
theorem jucSig_close (m : ℕ) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput _ _ Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R) :
    Computational.Close (exec (jucSigProtocol m) A C Z)
      (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z) :=
  Computational.Close.of_eval_eq (eval_exec_jucSig_compSim_eq m A C Z)

/-- **Sessions that sign with `fsig` can share one copy.** Let `ρ` be a protocol whose `m`
sessions each call a copy of `fsig`, with a polynomial bound on its calls. The joint-state
protocol `ρ.toJoint` over `jucSigProtocol m`, in which all sessions share one copy of `fsig`,
emulates the protocol `composeMulti ρ fsig.toProtocol`, in which every session has a copy of its
own. This is `Realizes.compose_toJoint` at `jucSigProtocol_realizes`: the signature instance of
the joint-state step after [CanettiRabin2003], in this library's model with static corruption, a
fixed number of sessions and pulled messages (#8377) and over the ideal `fsig` (#6043). -/
theorem jucSig_emulates_composeMulti {m : ℕ} {In Out NetQ NetR : Type}
    (ρ : MultiHybridProtocol m 2 In Out NetQ NetR SigInput SigOutput) {pρ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) :
    Emulates (compose ρ.toJoint (jucSigProtocol m)) (composeMulti ρ fsig.toProtocol) :=
  (jucSigProtocol_realizes m).compose_toJoint hρ

end Cslib.Crypto.Protocols.UC
