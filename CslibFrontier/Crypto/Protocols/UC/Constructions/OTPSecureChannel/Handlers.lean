/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Activations of the `(fke, fauth)`-hybrid one-time-pad execution machines

The security proof of the one-time-pad secure channel compares two closed machines: the
`(fke, fauth)`-hybrid protocol `padHybridProtocol P` behind static-corruption routing
(`padRealMachine`), and the functionality `fsmt` with the simulator `padSimWith`
(`padIdealMachine`). This module computes one activation of each machine as a function of the
state.

## Main definitions

* `Cslib.Crypto.Protocols.UC.keRouted`, `Cslib.Crypto.Protocols.UC.smtRouted`: static-corruption
  routing of the key-exchange and secure-channel functionalities via `routedPure`.
* `Cslib.Crypto.Protocols.UC.padSubPack`, `Cslib.Crypto.Protocols.UC.padRealPack`: packing
  `(PadState, AuthState, KeState)` into the state of `padRealMachine`.
* `Cslib.Crypto.Protocols.UC.padRealSender`, `Cslib.Crypto.Protocols.UC.padRealReceiver`,
  `Cslib.Crypto.Protocols.UC.padRealNet`: one activation of the protocol machine.
* `Cslib.Crypto.Protocols.UC.padIdealNet`, `Cslib.Crypto.Protocols.UC.padDraws`: one activation of
  the simulator machine on a subroutine network query.

## Main results

* `Cslib.Crypto.Protocols.UC.padRealMachine_handle_sender`,
  `Cslib.Crypto.Protocols.UC.padRealMachine_handle_receiver`,
  `Cslib.Crypto.Protocols.UC.padRealMachine_handle_outer`,
  `Cslib.Crypto.Protocols.UC.padRealMachine_handle_net`: activations of the protocol machine.
* `Cslib.Crypto.Protocols.UC.padIdealMachine_handle_net`: activation of the simulator machine on a
  subroutine network query.
* `Cslib.Crypto.Protocols.UC.padProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.padSim_polyBounded`: polynomial call bounds for `padProtocol` and
  `padSim`.
* `Cslib.Crypto.Protocols.UC.padSimWith_isBounded`: the call bound of the simulator at a single
  security parameter, for samplers that need not be polynomial.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Routing of step functions -/

/-- The routed step of `fke` with key domain `dom` as a function of the state. -/
abbrev keRouted (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) :
    RoutedNetQ 2 Unit KeBackdoor → KeState → RoutedNetR (List Bool) (Bool × Bool) × KeState :=
  routedPure C (fun i _ => KeState.input i) (KeState.backdoor dom)

/-- The routed step of `fsmt dom` as a function of the state. -/
abbrev smtRouted (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) :
    RoutedNetQ 2 SmtInput SmtBackdoor → SmtState → RoutedNetR (List Bool) SmtStatus × SmtState :=
  routedPure C (SmtState.input dom) SmtState.backdoor

private theorem fke_corruptRouter_handle_inr (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 Unit KeBackdoor) (s : KeState) :
    ((corruptRouter C ((fke keyGen dom).toProtocol κ C)).handle (.inr q)).run s =
      pure (keRouted dom C q s) :=
  (fke keyGen dom).corruptRouter_handle_inr_run_pure κ C (onIn := fun i _ => KeState.input i)
    (onBack := KeState.backdoor dom) (fun _ _ _ => rfl) (fun _ _ => rfl) q s

private theorem fsmt_corruptRouter_handle_inr (dom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 SmtInput SmtBackdoor) (s : SmtState) :
    ((corruptRouter C ((fsmt dom).toProtocol κ C)).handle (.inr q)).run s =
      pure (smtRouted dom C q s) :=
  (fsmt dom).corruptRouter_handle_inr_run_pure κ C (onIn := SmtState.input dom)
    (onBack := SmtState.backdoor) (fun _ _ _ => rfl) (fun _ _ => rfl) q s

/-! ### Simulator state projections and normal-form equations -/

/-- `PadSimState.observe` does not modify the channel copy `auth`. -/
theorem PadSimState.observe_auth (C : Finset (Fin 2)) (st : SmtStatus) (s : PadSimState) :
    (s.observe C st).auth = s.auth := rfl

/-- `PadSimState.observe` preserves `ke.key`. -/
theorem PadSimState.observe_ke_key (C : Finset (Fin 2)) (st : SmtStatus) (s : PadSimState) :
    (s.observe C st).ke.key = s.ke.key := rfl

/-- Defining equation for `PadSimState.due`, exposed to `grind` without global `simp` unfolding. -/
theorem PadSimState.due_eq (s : PadSimState) :
    s.due = (s.ke.out1 && s.auth.slot.released) := rfl

attribute [scoped grind =]
  PadSimState.observe_auth PadSimState.observe_ke_key PadSimState.due_eq

/-! ### Packing the real state and one activation as a function -/

/-- The combined state type of the `(fke, fauth)` subroutine router. -/
abbrev PadSubState (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) : Type :=
  (j : Fin 2) → (corruptRouter C (padSubProtocols P j κ C)).State

/-- Pack a `KeState` (session `0`) and an `AuthState` (session `1`) into `PadSubState`. -/
def padSubPack (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (e : KeState) (a : AuthState) :
    PadSubState P κ C
  | 0 => e
  | 1 => a

/-- Pack `(PadState, AuthState, KeState)` into the state of `padRealMachine`. -/
def padRealPack (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    PadState × AuthState × KeState → PadState × PadSubState P κ C
  | (p, a, e) => (p, padSubPack P κ C e a)

private theorem update_padSubPack_zero (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))
    (e e' : KeState) (a : AuthState) :
    Function.update (padSubPack P κ C e a) 0 e' = padSubPack P κ C e' a := by
  funext j
  fin_cases j <;> rfl

private theorem update_padSubPack_one (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))
    (e : KeState) (a a' : AuthState) :
    Function.update (padSubPack P κ C e a) 1 a' = padSubPack P κ C e a' := by
  funext j
  fin_cases j <;> rfl

/-- An activation of the honest sender in the `(fke, fauth)`-hybrid protocol, on the input `x`:
the next states of `padProtocol`, `fauth`, and `fke`. The sender's output is always `none`. -/
def padRealSender (P : PadScheme) (κ : ℕ) (x : SmtInput) :
    PadState × AuthState × KeState → PadState × AuthState × KeState
  | (p, a, e) =>
    let p₁ := (p.clean P κ).record P κ x
    if p₁.pending.isSome && !p₁.sent then
      match (KeState.input 0 e).1, p₁.pending with
      | some k, some m =>
        ({ p₁ with sent := true },
          (AuthState.input P.ctDom 0 (.send (P.mask κ k m)) a).2,
          (KeState.input 0 e).2)
      | _, _ => (p₁, a, (KeState.input 0 e).2)
    else (p₁, a, e)

/-- An activation of the honest receiver in the `(fke, fauth)`-hybrid protocol: its output and
the next states of `padProtocol`, `fauth`, and `fke`. -/
def padRealReceiver (P : PadScheme) (κ : ℕ) :
    PadState × AuthState × KeState → Option (List Bool) × (PadState × AuthState × KeState)
  | (p, a, e) =>
    ((KeState.input 1 e).1.bind fun k =>
        (AuthState.input P.ctDom 1 .recv a).1.map (P.unmask κ k),
      (p.clean P κ, a, (KeState.input 1 e).2))

/-- A subroutine network activation of the `(fke, fauth)`-hybrid protocol for corrupted parties `C`:
session `0` steps `fke`, session `1` steps `fauth`. -/
def padRealNet (P : PadScheme) (C : Finset (Fin 2)) :
    (j : Fin 2) → RoutedNetQ 2 (padSubIn j) (padSubBackQ j) →
      PadState × AuthState × KeState →
        RoutedNetR (padSubOut j) (padSubBackR j) × (PadState × AuthState × KeState)
  | 0, b, (p, a, e) =>
    ((keRouted P.keyDom C b e).1, (p, a, (keRouted P.keyDom C b e).2))
  | 1, q, (p, a, e) =>
    ((authRouted P.ctDom C q a).1, (p, (authRouted P.ctDom C q a).2, e))

/-- The simulator's step on its copy of subroutine `j` as a pure function. -/
def PadSimState.stepSubP (P : PadScheme) (C : Finset (Fin 2)) (s : PadSimState) :
    (j : Fin 2) → RoutedNetQ 2 (padSubIn j) (padSubBackQ j) →
      RoutedNetR (padSubOut j) (padSubBackR j) × PadSimState
  | 0, b => ((keRouted P.keyDom C b s.ke).1, { s with ke := (keRouted P.keyDom C b s.ke).2 })
  | 1, a => ((authRouted P.ctDom C a s.auth).1,
      { s with auth := (authRouted P.ctDom C a s.auth).2 })

/-- Library infrastructure (no cited result): the simulator's step on its copies returns
`PadSimState.stepSubP`. -/
theorem PadSimState.stepSub_eq_pure (P : PadScheme) (C : Finset (Fin 2)) (s : PadSimState)
    (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) :
    s.stepSub P C j a = pure (s.stepSubP P C j a) := by
  fin_cases j
  · have h := (fke P.keyGen P.keyDom).routedStep_run_pure C (onIn := fun i _ => KeState.input i)
      (onBack := KeState.backdoor P.keyDom) (fun _ _ _ => rfl) (fun _ _ => rfl) a s.ke
    simp only [PadSimState.stepSub, PadSimState.stepSubP, h]
    rfl
  · simp only [PadSimState.stepSub, PadSimState.stepSubP, fauth_routedStep_run]
    rfl

/-- The effect of `padFetch b` on `fsmt` behind the routing for `C`: with `b`, the message is
delivered and read as the receiver. -/
def padFetchP (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) (b : Bool) (f : SmtState) :
    Option (List Bool) × SmtState :=
  if b then
    (padOutput (smtRouted dom C (.inl (1, .recv)) (SmtState.backdoor .deliver f).2).1,
      (smtRouted dom C (.inl (1, .recv)) (SmtState.backdoor .deliver f).2).2)
  else (none, f)

/-- Whether the simulator draws a ciphertext in a network activation from the given state of its
copies and of `fsmt`: both parties are honest, the message is live, and the channel copy holds no
word yet. -/
def padDraws (C : Finset (Fin 2)) : PadSimState × SmtState → Bool
  | (s, f) =>
    (s.observe C (SmtState.backdoor .status f).1).needsCt C (SmtState.backdoor .status f).1 &&
      decide ((1 : Fin 2) ∉ C)

/-- A subroutine network activation of the simulator on session `j` and query `a`, as a function of
the ciphertext `c` it draws (used only when `padDraws` holds). -/
def padIdealNet (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (c : List Bool)
    (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) :
    PadSimState × SmtState →
      RoutedNetR (padSubOut j) (padSubBackR j) × (PadSimState × SmtState)
  | (s, f) =>
    let st := (SmtState.backdoor .status f).1
    let s₁ := s.observe C st
    let g := padFetchP P.msgDom C (s₁.needsCt C st && decide ((1 : Fin 2) ∈ C)) f
    let s₂ := s₁.materialise P κ C (s₁.needsCt C st) g.1 c
    let y := s₂.stepSubP P C j a
    (y.1, (y.2, (y.2.flush P κ C).foldl (fun f q => (smtRouted P.msgDom C q f).2) g.2))

/-! ### The protocol machine -/

/-- The closed machine of the real execution with the dummy adversary: `padHybridProtocol P`
behind static-corruption routing. -/
abbrev padRealMachine (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (protocolSpec 2 SmtInput (List Bool) PadRealQ PadRealR) :=
  corruptRouter C (padHybridProtocol P κ C)

section Real

variable (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))

private theorem hetRouter_handle_zero {q : (Fin 2 × Unit) ⊕ RoutedNetQ 2 Unit KeBackdoor}
    {r} {e e' : KeState} (a : AuthState)
    (h : ((corruptRouter C ((fke P.keyGen P.keyDom).toProtocol κ C)).handle q).run e =
      pure (r, e')) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle ⟨0, q⟩).run
        (padSubPack P κ C e a) =
      pure (r, padSubPack P κ C e' a) := by
  refine (SSP.parFinDep_handle (fun j => corruptRouter C (padSubProtocols P j κ C)) 0 q
    (padSubPack P κ C e a)).trans ?_
  change _ <$> ((corruptRouter C ((fke P.keyGen P.keyDom).toProtocol κ C)).handle q).run e = _
  rw [h]
  exact (map_pure _ _).trans (congrArg pure (congrArg (r, ·) (update_padSubPack_zero P κ C e e' a)))

private theorem hetRouter_handle_one {q : (Fin 2 × AuthInput) ⊕ PadNetQ}
    {r} (e : KeState) {a a' : AuthState}
    (h : ((corruptRouter C ((fauth P.ctDom).toProtocol κ C)).handle q).run a = pure (r, a')) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle ⟨1, q⟩).run
        (padSubPack P κ C e a) =
      pure (r, padSubPack P κ C e a') := by
  refine (SSP.parFinDep_handle (fun j => corruptRouter C (padSubProtocols P j κ C)) 1 q
    (padSubPack P κ C e a)).trans ?_
  change _ <$> ((corruptRouter C ((fauth P.ctDom).toProtocol κ C)).handle q).run a = _
  rw [h]
  exact (map_pure _ _).trans (congrArg pure (congrArg (r, ·) (update_padSubPack_one P κ C e a a')))

private theorem hetRouter_poll_ke {i : Fin 2} (hi : i ∉ C) (e : KeState) (a : AuthState) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle
        ⟨0, .inl (i, ())⟩).run (padSubPack P κ C e a) =
      pure ((KeState.input i e).1, padSubPack P κ C (KeState.input i e).2 a) :=
  hetRouter_handle_zero P κ C a
    (congrFun (corruptRouter_handle_inl_of_notMem C
      ((fke P.keyGen P.keyDom).toProtocol κ C) hi ()) e)

private theorem hetRouter_poll_auth {i : Fin 2} (hi : i ∉ C) (x : AuthInput)
    (e : KeState) (a : AuthState) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle
        ⟨1, .inl (i, x)⟩).run (padSubPack P κ C e a) =
      pure ((AuthState.input P.ctDom i x a).1,
        padSubPack P κ C e (AuthState.input P.ctDom i x a).2) :=
  hetRouter_handle_one P κ C e
    (congrFun (corruptRouter_handle_inl_of_notMem C ((fauth P.ctDom).toProtocol κ C) hi x) a)

/-- An input for a corrupted party does not reach the protocol. -/
theorem padRealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : SmtInput)
    (s : PadState × PadSubState P κ C) :
    ((padRealMachine P κ C).handle (.inl (i, x))).run s =
      pure ((none : Option (List Bool)), s) := by
  rw [corruptRouter_handle_inl_of_mem C _ hi]
  rfl

private theorem padRealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C) (x : SmtInput)
    (p : PadState) (sub : PadSubState P κ C) :
    ((padRealMachine P κ C).handle (.inl (i, x))).run (p, sub) =
      Equiv.prodAssoc _ _ _ <$>
        (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom
          (liftHetMultiParty (((padProtocol P κ C).handle (.inl (i, x))).run p)) sub := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  rfl

private theorem runFrom_liftHetMultiParty_query_bind {α : Type}
    (c : HetSubSessionCall 2 2 padSubIn)
    (k : Option (padSubOut c.session) →
      ProbOracleComp (hetMultiPartySpec 2 2 padSubIn padSubOut) α)
    {s s' : PadSubState P κ C} {r : Option (padSubOut c.session)}
    (h : ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle
        ⟨c.session, .inl (c.party, c.input)⟩).run s = pure (r, s')) :
    (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom
        (liftHetMultiParty
          (ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut) c >>= k)) s =
      (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom
        (liftHetMultiParty (k r)) s' :=
  (congrArg (fun prog => (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom prog s)
    ((liftHetMultiParty_bind _ _).trans (congrArg (· >>= _) (liftHetMultiParty_query_inr c)))).trans
    (Machine.runFrom_query_bind_of_pure _ h fun r => liftHetMultiParty (k r))

/-- An activation of the honest sender in the protocol machine is `padRealSender`. -/
theorem padRealMachine_handle_sender (h0 : (0 : Fin 2) ∉ C) (x : SmtInput) (p : PadState)
    (a : AuthState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inl (0, x))).run (padRealPack P κ C (p, a, e)) =
      pure ((none : Option (List Bool)), padRealPack P κ C (padRealSender P κ x (p, a, e))) := by
  refine (padRealMachine_handle_inl_of_notMem P κ C h0 x p (padSubPack P κ C e a)).trans ?_
  dsimp only [padProtocol, StateT.run, padRealSender]
  simp only [h0, ↓reduceIte]
  split_ifs with hw
  · refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      (runFrom_liftHetMultiParty_query_bind P κ C ⟨0, 0, ()⟩ _
        (hetRouter_poll_ke P κ C h0 e a))).trans ?_
    cases hk : (KeState.input 0 e).1 with
    | none => rfl
    | some k =>
      cases hm : ((p.clean P κ).record P κ x).pending with
      | none => rfl
      | some m =>
        exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
          (runFrom_liftHetMultiParty_query_bind P κ C ⟨1, 0, .send (P.mask κ k m)⟩ _
            (hetRouter_poll_auth P κ C h0 _ _ a))).trans rfl
  · rfl

/-- An activation of the honest receiver in the protocol machine is `padRealReceiver`. -/
theorem padRealMachine_handle_receiver (h1 : (1 : Fin 2) ∉ C) (x : SmtInput) (p : PadState)
    (a : AuthState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inl (1, x))).run (padRealPack P κ C (p, a, e)) =
      pure ((padRealReceiver P κ (p, a, e)).1,
        padRealPack P κ C (padRealReceiver P κ (p, a, e)).2) := by
  refine (padRealMachine_handle_inl_of_notMem P κ C h1 x p (padSubPack P κ C e a)).trans ?_
  dsimp only [padProtocol, StateT.run]
  simp only [h1, ↓reduceIte]
  refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
    (runFrom_liftHetMultiParty_query_bind P κ C ⟨0, 1, ()⟩ _
      (hetRouter_poll_ke P κ C h1 e a))).trans ?_
  exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
    (runFrom_liftHetMultiParty_query_bind P κ C ⟨1, 1, .recv⟩ _
      (hetRouter_poll_auth P κ C h1 _ _ a))).trans rfl

/-- An input that the adversary routes to a party of the protocol returns `none`. -/
theorem padRealMachine_handle_inr_inl (i : Fin 2) (x : SmtInput) (p : PadState)
    (sub : PadSubState P κ C) :
    ((padRealMachine P κ C).handle (.inr (.inl (i, x)))).run (p, sub) =
      pure ((Sum.inl none : PadRealR), (p, sub)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    refine (StateT.run_map _ _ _).trans ?_
    change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom
        (liftHetMultiParty (if i ∈ C then pure (none, p) else _)) sub) = _
    simp only [hi, ↓reduceIte]
    rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    rfl

/-- The protocol's own no-op network port returns `()` and normalizes `PadState`. -/
theorem padRealMachine_handle_outer (p : PadState) (a : AuthState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inr (.inr (.outer ())))).run (padRealPack P κ C (p, a, e)) =
      pure ((Sum.inr (Sum.inl ()) : PadRealR), padRealPack P κ C (p.clean P κ, a, e)) := by
  rw [corruptRouter_handle_inr_inr]
  exact (StateT.run_map _ _ _).trans rfl

private theorem hetRouter_net_ke (q : RoutedNetQ 2 Unit KeBackdoor) (e : KeState) (a : AuthState) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle
        ⟨0, .inr q⟩).run (padSubPack P κ C e a) =
      pure ((keRouted P.keyDom C q e).1,
        padSubPack P κ C (keRouted P.keyDom C q e).2 a) :=
  hetRouter_handle_zero P κ C a (fke_corruptRouter_handle_inr P.keyGen P.keyDom κ C q e)

private theorem hetRouter_net_auth (q : PadNetQ) (e : KeState) (a : AuthState) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle
        ⟨1, .inr q⟩).run (padSubPack P κ C e a) =
      pure ((authRouted P.ctDom C q a).1,
        padSubPack P κ C e (authRouted P.ctDom C q a).2) :=
  hetRouter_handle_one P κ C e (fauth_corruptRouter_handle_inr P.ctDom κ C q a)

/-- A subroutine network activation of the protocol machine is `padRealNet`. -/
theorem padRealMachine_handle_net (j : Fin 2) (q : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
    (p : PadState) (a : AuthState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inr (.inr (.sub j q)))).run (padRealPack P κ C (p, a, e)) =
      pure ((Sum.inr (Sum.inr ⟨j, (padRealNet P C j q (p, a, e)).1⟩) : PadRealR),
        padRealPack P κ C (padRealNet P C j q (p, a, e)).2) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  change _ <$> (Equiv.prodAssoc _ _ _ <$>
    (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom
      ((StateT.lift ((fun r => (Sum.inr ⟨j, r⟩ : PadHetNetR)) <$>
        ProbOracleComp.query (spec := hetSessionSpec 2 padSubIn padSubOut
          (fun i => RoutedNetQ 2 (padSubIn i) (padSubBackQ i))
          (fun i => RoutedNetR (padSubOut i) (padSubBackR i))) ⟨j, Sum.inr q⟩)).run p)
        (padSubPack P κ C e a)) = _
  fin_cases j
  · dsimp only [Fin.zero_eta]
    uc_norm [hetRouter_net_ke P κ C]
  · dsimp only [Fin.mk_one]
    uc_norm [hetRouter_net_auth P κ C]

end Real

/-! ### The simulator machine -/

/-- The closed machine of the ideal execution: the simulator `padSimWith P gen` in front of `fsmt`
behind static-corruption routing. -/
abbrev padIdealMachine (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) :=
  execMachine (fsmt P.msgDom).toProtocol (padSimWith P gen) κ C

section Ideal

variable (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) (κ : ℕ) (C : Finset (Fin 2))

/-- An input of an honest party in the ideal execution is the party step of `fsmt`. -/
theorem padIdealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C) (x : SmtInput)
    (s : PadSimState) (f : SmtState) :
    ((padIdealMachine P gen κ C).handle (.inl (i, x))).run (s, f) =
      pure ((SmtState.input P.msgDom i x f).1, (s, (SmtState.input P.msgDom i x f).2)) :=
  (execMachine_handle_inl_of_notMem (fsmt P.msgDom).toProtocol (padSimWith P gen) κ C hi x
    (s, f)).trans rfl

/-- An input of a corrupted party in the ideal execution returns `none` and changes nothing. -/
theorem padIdealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : SmtInput)
    (s : PadSimState) (f : SmtState) :
    ((padIdealMachine P gen κ C).handle (.inl (i, x))).run (s, f) =
      pure ((none : Option (List Bool)), (s, f)) :=
  congrFun (execMachine_handle_inl_of_mem (fsmt P.msgDom).toProtocol (padSimWith P gen) κ C hi x)
    (s, f)

/-- The simulator answers an input routed to a party with `none`, without a call. -/
theorem padIdealMachine_handle_inr_inl (q : Fin 2 × SmtInput) (s : PadSimState) (f : SmtState) :
    ((padIdealMachine P gen κ C).handle (.inr (.inl q))).run (s, f) =
      pure ((Sum.inl none : PadRealR), (s, f)) :=
  rfl

/-- The simulator answers an outer no-op query with `()`, without a call. -/
theorem padIdealMachine_handle_outer (s : PadSimState) (f : SmtState) :
    ((padIdealMachine P gen κ C).handle (.inr (.inr (.outer ())))).run (s, f) =
      pure ((Sum.inr (Sum.inl ()) : PadRealR), (s, f)) :=
  rfl

private theorem runFrom_padFetch (b : Bool) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom (liftNet (padFetch b)) f =
      pure (padFetchP P.msgDom C b f) := by
  cases b
  · rfl
  · simp only [padFetch, padFetchP, ↓reduceIte]
    uc_norm [liftNet, fsmt_corruptRouter_handle_inr P.msgDom κ C]

private theorem runFrom_padSimWith_handle_net (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (s : PadSimState) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
        (liftNet (((padSimWith P gen κ C).handle (.inr (.sub j a))).run s)) f =
      ProbOracleComp.sample (if padDraws C (s, f) then gen κ else pure []) >>= fun c =>
        pure (match padIdealNet P κ C c j a (s, f) with
          | (r, s', f') => (((Sum.inr (Sum.inr ⟨j, r⟩) : PadRealR), s'), f')) := by
  dsimp only [padSimWith, StateT.run]
  have hst : (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
      (liftNet (padStatus <$> queryNet (.inr .status))) f =
      pure ((SmtState.backdoor .status f).1, f) := by
    uc_norm [liftNet, fsmt_corruptRouter_handle_inr P.msgDom κ C]
  refine (runFrom_liftNet_bind_of_pure _ _ hst).trans ?_
  refine (runFrom_liftNet_bind_of_pure _ _ (runFrom_padFetch P κ C _ f)).trans ?_
  refine (Machine.runFrom_liftRightProgram_sample_bind _ _ _ _ _).trans ?_
  refine bind_congr fun c => ?_
  rw [PadSimState.stepSub_eq_pure]
  uc_norm [liftNet, runFrom_liftNet_queryNetAll
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)) (smtRouted P.msgDom C)
    (fsmt_corruptRouter_handle_inr P.msgDom κ C)]

/-- A subroutine network activation of the simulator machine: draws a ciphertext from `gen` when
`padDraws` holds, and the reply and next state are `padIdealNet` of the ciphertext. -/
theorem padIdealMachine_handle_net (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
    (s : PadSimState) (f : SmtState) :
    Machine.closeEval (((padIdealMachine P gen κ C).handle (.inr (.inr (.sub j a)))).run (s, f)) =
      (if padDraws C (s, f) then gen κ else pure []).eval.map fun c =>
        ((Sum.inr (Sum.inr ⟨j, (padIdealNet P κ C c j a (s, f)).1⟩) : PadRealR),
          (padIdealNet P κ C c j a (s, f)).2) := by
  refine (congrArg Machine.closeEval (execMachine_handle_inr (fsmt P.msgDom).toProtocol
    (padSimWith P gen) κ C (.inr (.sub j a)) (s, f))).trans ?_
  uc_norm [runFrom_padSimWith_handle_net]

end Ideal

/-! ### Call budgets of the protocol and the simulator -/

/-- Every activation of `padProtocol P` makes at most `2` subroutine calls. -/
theorem padProtocol_polyBounded (P : PadScheme) : (padProtocol P).PolyBounded 2 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rw [Polynomial.eval_ofNat]
  rcases q with ⟨i, x⟩ | ⟨⟩
  · change OracleComp.IsCostBounded (fun _ => 1) (if i ∈ C then _ else _) 2
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ _
    · simp only [hi, ↓reduceIte]
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]
        split_ifs
        · refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r =>
            ?_).mono (by decide)
          cases r with
          | none => exact OracleComp.IsCostBounded.pure _ 1
          | some k =>
            cases ((s.clean P κ).record P κ x).pending with
            | none => exact OracleComp.IsCostBounded.pure _ 1
            | some m =>
              exact (OracleComp.IsCostBounded.query _).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
        · exact OracleComp.IsCostBounded.pure _ _
      · simp only [hi0, ↓reduceIte]
        exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  · exact OracleComp.IsCostBounded.pure _ _

private theorem PadSimState.length_flush_le (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))
    (s : PadSimState) : (s.flush P κ C).length ≤ 3 := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> cases ho : s.ke.out0 <;>
    cases hd : s.due <;> cases hk : s.ke.key <;> cases hm : s.auth.slot.msg <;>
    simp [PadSimState.flush, h0, h1, ho, hd, hk, hm]

private theorem isQueryBounded_padFetch (b : Bool) : (padFetch b).IsQueryBounded 2 := by
  unfold padFetch
  split_ifs
  · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Library infrastructure (no cited result): pointwise call budget for `padSimWith P gen`. At a
single `κ` where `gen κ` makes at most `q` calls (`q` need not be polynomial in `κ`), every
activation of `padSimWith P gen κ C` makes at most `q + 6` calls. -/
theorem padSimWith_isBounded (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) {κ q : ℕ}
    (hgen : (gen κ).IsQueryBounded q) (C : Finset (Fin 2)) :
    (padSimWith P gen κ C).IsBounded (q + 6) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun req s => ?_⟩
  rcases req with x | ⟨⟩ | ⟨j, a⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · dsimp only [padSimWith, StateT.run]
    refine OracleComp.IsCostBounded.mono ?_ (show 1 + (2 + (q + (0 + (3 + 0)))) ≤ q + 6 by omega)
    refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query _)).bind fun st =>
        (isQueryBounded_padFetch _).bind fun got =>
          (Machine.isQueryBounded_sample (by
            split_ifs
            · exact hgen
            · exact OracleComp.IsCostBounded.pure _ _)).bind fun c =>
            (Machine.isQueryBounded_sample
              (PadSimState.stepSub_eq_pure P C _ j a ▸ OracleComp.IsCostBounded.pure _ _)).bind
              fun y =>
              ((isQueryBounded_queryNetAll (y.2.flush P κ C)).mono
                (PadSimState.length_flush_le P κ C _)).bind
                fun _ => OracleComp.IsCostBounded.pure _ _

/-- Library infrastructure (no cited result): the simulator `padSim` is polynomially bounded when
the ciphertext sampler of the pad is. -/
theorem padSim_polyBounded (P : PadScheme) (p : Polynomial ℕ)
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (p.eval κ)) : (padSim P).PolyBounded (p + 6) :=
  fun κ C => by
    simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
      padSimWith_isBounded P P.ctGen (hct κ) C

end Cslib.Crypto.Protocols.UC

end

public meta section

/-- Domain `simp` set for one-time-pad secure channel state projections, pure routing, and
simulator step definitions in `CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel`. -/
register_simp_attr otp_channel_simps

end
