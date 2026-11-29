/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Activations of the one-time-pad execution machines

The security proof of the one-time-pad secure channel compares two closed machines: the protocol
`padProtocol` over the key exchange `fke` behind static-corruption routing (`padRealMachine`), and
the functionality `fsmt` with the simulator `padSimWith` (`padIdealMachine`). This module computes
one activation of each machine as a function of the state. The protocol machine is deterministic
once the key exchange has started; the simulator machine makes at most one draw per activation, a
ciphertext.

The statements are library infrastructure for the proof in
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Security.lean`; they are not
results of the literature.

## Main definitions

* `Cslib.Crypto.Protocols.UC.routedPure`: static-corruption routing of a functionality given by
  step functions, with the instances `authRouted`, `keRouted` and `smtRouted`.
* `Cslib.Crypto.Protocols.UC.padRealSender`, `Cslib.Crypto.Protocols.UC.padRealReceiver`,
  `Cslib.Crypto.Protocols.UC.padRealNet`: one activation of the protocol machine.
* `Cslib.Crypto.Protocols.UC.padIdealNet`, `Cslib.Crypto.Protocols.UC.padDraws`: one activation of
  the simulator machine on a network query, given the ciphertext it draws, and whether it draws.

## Main results

* `Cslib.Crypto.Protocols.UC.padRealMachine_handle_sender`,
  `Cslib.Crypto.Protocols.UC.padRealMachine_handle_receiver`,
  `Cslib.Crypto.Protocols.UC.padRealMachine_handle_net`: the activations of the protocol machine.
* `Cslib.Crypto.Protocols.UC.padIdealMachine_handle_net`: the activation of the simulator machine
  on a network query.
* `Cslib.Crypto.Protocols.UC.padSim_polyBounded`: the simulator makes polynomially many calls in
  each activation when the ciphertext sampler of the pad does.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Routing of step functions -/

/-- Static-corruption routing, for corrupted parties `C`, of a functionality given by the step
functions `onIn` (party inputs) and `onBack` (backdoor queries): an input to a corrupted party runs
the party's step, an input to an honest party is refused, and a backdoor query runs the backdoor
step. -/
def routedPure {n : ℕ} {In Out BackQ BackR S : Type} (C : Finset (Fin n))
    (onIn : Fin n → In → S → Option Out × S) (onBack : BackQ → S → BackR × S)
    (q : RoutedNetQ n In BackQ) (s : S) : RoutedNetR Out BackR × S :=
  Id.run ((routeNet (m := StateM S) C (fun i x => StateT.mk fun s => pure (onIn i x s))
    (fun b => StateT.mk fun s => pure (onBack b s)) q).run s)

/-- Library infrastructure (no cited result): if the handlers of a functionality return the step
functions `onIn` and `onBack`, its routed step returns `routedPure`. -/
private theorem IdealFunctionality.routedStep_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n))
    {onIn : Fin n → In → G.State → Option Out × G.State}
    {onBack : BackQ → G.State → BackR × G.State}
    (hIn : ∀ i x s, (G.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (G.onBackdoor q).run s = pure (onBack q s))
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    (G.routedStep C q).run s = pure (routedPure C onIn onBack q s) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · simp only [IdealFunctionality.routedStep, routedPure, routeNet, hi, ↓reduceIte]
      rw [StateT.run_map, hIn, map_pure]
      rfl
    · simp only [IdealFunctionality.routedStep, routedPure, routeNet, hi, ↓reduceIte]
      rfl
  · simp only [IdealFunctionality.routedStep, routedPure, routeNet]
    rw [StateT.run_map, hBack, map_pure]
    rfl

/-- The routed step of `fauth dom` as a function of the state. -/
abbrev authRouted (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) :
    RoutedNetQ 2 AuthInput AuthBackdoor → AuthState →
      RoutedNetR (List Bool) (Option (List Bool)) × AuthState :=
  routedPure C (AuthState.input dom) AuthState.backdoor

/-- The routed step of `fke` with key domain `dom` as a function of the state. -/
abbrev keRouted (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) :
    RoutedNetQ 2 Unit KeBackdoor → KeState → RoutedNetR (List Bool) (Bool × Bool) × KeState :=
  routedPure C (fun i _ => KeState.input i) (KeState.backdoor dom)

/-- The routed step of `fsmt dom` as a function of the state. -/
abbrev smtRouted (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) :
    RoutedNetQ 2 SmtInput SmtBackdoor → SmtState → RoutedNetR (List Bool) SmtStatus × SmtState :=
  routedPure C (SmtState.input dom) SmtState.backdoor

/-- Library infrastructure (no cited result): the routed step of `fauth` returns `authRouted`. -/
private theorem fauth_routedStep_run (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 AuthInput AuthBackdoor) (s : AuthState) :
    ((fauth dom).routedStep C q).run s = pure (authRouted dom C q s) :=
  (fauth dom).routedStep_run_pure C (onIn := AuthState.input dom) (onBack := AuthState.backdoor)
    (fun _ _ _ => rfl) (fun _ _ => rfl) q s

/-- Library infrastructure (no cited result): the routed step of `fke` returns `keRouted`. -/
private theorem fke_routedStep_run (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 Unit KeBackdoor) (s : KeState) :
    ((fke keyGen dom).routedStep C q).run s = pure (keRouted dom C q s) :=
  (fke keyGen dom).routedStep_run_pure C (onIn := fun i _ => KeState.input i)
    (onBack := KeState.backdoor dom) (fun _ _ _ => rfl) (fun _ _ => rfl) q s

/-- Library infrastructure (no cited result): the routed step of `fsmt` returns `smtRouted`. -/
private theorem fsmt_routedStep_run (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SmtInput SmtBackdoor) (s : SmtState) :
    ((fsmt dom).routedStep C q).run s = pure (smtRouted dom C q s) :=
  (fsmt dom).routedStep_run_pure C (onIn := SmtState.input dom) (onBack := SmtState.backdoor)
    (fun _ _ _ => rfl) (fun _ _ => rfl) q s

/-! ### One activation as a function of the state -/

/-- An activation of the honest sender in the protocol over the key exchange, on the input `x`:
the next states of the protocol and of the key exchange. The sender's output is always `none`. -/
def padRealSender (P : PadScheme) (κ : ℕ) (x : SmtInput) : PadState × KeState → PadState × KeState
  | (p, e) =>
    if ((p.clean P κ).record P κ x).pending.isSome && !((p.clean P κ).record P κ x).sent then
      (((p.clean P κ).record P κ x).transmit P κ (KeState.input 0 e).1, (KeState.input 0 e).2)
    else ((p.clean P κ).record P κ x, e)

/-- An activation of the honest receiver in the protocol over the key exchange: its output and the
next states. -/
def padRealReceiver (P : PadScheme) (κ : ℕ) :
    PadState × KeState → Option (List Bool) × (PadState × KeState)
  | (p, e) =>
    ((p.clean P κ).output P κ (KeState.input 1 e).1, (p.clean P κ, (KeState.input 1 e).2))

/-- A network activation of the protocol over the key exchange, for corrupted parties `C`: the
query goes to the embedded channel or to the key exchange, each behind its routing. -/
def padRealNet (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor → PadState × KeState →
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) × (PadState × KeState)
  | .inl a, (p, e) =>
    (.inl (authRouted P.ctDom C a (p.clean P κ).auth).1,
      ({ p.clean P κ with auth := (authRouted P.ctDom C a (p.clean P κ).auth).2 }, e))
  | .inr b, (p, e) => (.inr (keRouted P.keyDom C b e).1, (p, (keRouted P.keyDom C b e).2))

/-- The simulator's step on its copies as a function: reply and next copies. -/
def PadSimState.stepP (P : PadScheme) (C : Finset (Fin 2)) (s : PadSimState) :
    PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor →
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) × PadSimState
  | .inl a => (.inl (authRouted P.ctDom C a s.auth).1,
      { s with auth := (authRouted P.ctDom C a s.auth).2 })
  | .inr b => (.inr (keRouted P.keyDom C b s.ke).1, { s with ke := (keRouted P.keyDom C b s.ke).2 })

/-- Library infrastructure (no cited result): the simulator's step on its copies returns
`PadSimState.stepP`. -/
private theorem PadSimState.step_eq_pure (P : PadScheme) (C : Finset (Fin 2)) (s : PadSimState)
    (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor) : s.step P C a = pure (s.stepP P C a) := by
  rcases a with a | b
  · simp only [PadSimState.step, PadSimState.stepP, fauth_routedStep_run]
    rfl
  · simp only [PadSimState.step, PadSimState.stepP, fke_routedStep_run]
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

/-- A network activation of the simulator on the query `a`, as a function of the ciphertext `c` it
draws (used only when `padDraws` holds) and of the state of its copies and of `fsmt`: the reply
and the next state. -/
def padIdealNet (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (c : List Bool)
    (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor) :
    PadSimState × SmtState →
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) × (PadSimState × SmtState)
  | (s, f) =>
    let st := (SmtState.backdoor .status f).1
    let s₁ := s.observe C st
    let g := padFetchP P.msgDom C (s₁.needsCt C st && decide ((1 : Fin 2) ∈ C)) f
    let s₂ := s₁.materialise P κ C (s₁.needsCt C st) g.1 c
    let y := s₂.stepP P C a
    (y.1, (y.2, (y.2.flush P κ C).foldl (fun f q => (smtRouted P.msgDom C q f).2) g.2))

/-! ### The protocol machine -/

/-- The closed machine of the real execution with the dummy adversary: the protocol over the key
exchange behind static-corruption routing. Its state is the protocol state and the state of the
key exchange. -/
abbrev padRealMachine (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (protocolSpec 2 SmtInput (List Bool) PadRealQ PadRealR) :=
  corruptRouter C (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol κ C)

/-- Library infrastructure (no cited result): `liftParty` commutes with sequencing. -/
private theorem liftParty_bind {n : ℕ} {In Out NetQ NetR α β : Type}
    (program : ProbOracleComp (partySpec n In Out) α)
    (next : α → ProbOracleComp (partySpec n In Out) β) :
    liftParty (NetQ := NetQ) (NetR := NetR) (program >>= next) =
      liftParty program >>= fun a => liftParty (next a) :=
  OracleComp.interpret_bind _ _ _

/-- Library infrastructure (no cited result): `liftParty` sends a call of party `i` to the party
port. -/
private theorem liftParty_query {n : ℕ} {In Out NetQ NetR : Type} (i : Fin n) (x : In) :
    liftParty (NetQ := NetQ) (NetR := NetR)
        (ProbOracleComp.query (spec := partySpec n In Out) (i, x)) =
      ProbOracleComp.query (spec := protocolSpec n In Out NetQ NetR) (Sum.inl (i, x)) :=
  ProbOracleComp.interpret_query _ _ _

section Real

variable (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))

/-- Library infrastructure (no cited result): an honest party's call to the key exchange behind
the routing runs the party step of `fke`. -/
private theorem fke_router_poll {i : Fin 2} (hi : i ∉ C) (e : KeState) :
    ((corruptRouter C ((fke P.keyGen P.keyDom).toProtocol κ C)).handle (.inl (i, ()))).run e =
      pure (KeState.input i e) := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  rfl

/-- Library infrastructure (no cited result): the program of a corrupted party is not run. -/
private theorem padProtocol_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : SmtInput)
    (p : PadState) :
    ((padProtocol P κ C).handle (.inl (i, x))).run p = pure ((none : Option (List Bool)), p) := by
  change (if i ∈ C then _ else _) = _
  simp only [hi, ↓reduceIte]
  rfl

/-- Library infrastructure (no cited result): the program of the honest sender. -/
private theorem padProtocol_handle_sender (h0 : (0 : Fin 2) ∉ C) (x : SmtInput) (p : PadState) :
    ((padProtocol P κ C).handle (.inl (0, x))).run p =
      if ((p.clean P κ).record P κ x).pending.isSome && !((p.clean P κ).record P κ x).sent then
        ProbOracleComp.query (spec := partySpec 2 Unit (List Bool)) (0, ()) >>= fun r =>
          pure ((none : Option (List Bool)), ((p.clean P κ).record P κ x).transmit P κ r)
      else pure ((none : Option (List Bool)), (p.clean P κ).record P κ x) := by
  change (if (0 : Fin 2) ∈ C then _ else _) = _
  simp only [h0, ↓reduceIte]
  rfl

/-- Library infrastructure (no cited result): the program of the honest receiver. -/
private theorem padProtocol_handle_receiver (h1 : (1 : Fin 2) ∉ C) (x : SmtInput) (p : PadState) :
    ((padProtocol P κ C).handle (.inl (1, x))).run p =
      ProbOracleComp.query (spec := partySpec 2 Unit (List Bool)) (1, ()) >>= fun r =>
        pure ((p.clean P κ).output P κ r, p.clean P κ) := by
  change (if (1 : Fin 2) ∈ C then _ else _) = _
  simp only [h1, ↓reduceIte]
  rfl

/-- Library infrastructure (no cited result): the network port of the protocol is the routed step
of the embedded channel, from the normal form of the state. -/
private theorem padProtocol_handle_net (a : PadNetQ) (p : PadState) :
    ((padProtocol P κ C).handle (.inr a)).run p =
      pure ((authRouted P.ctDom C a (p.clean P κ).auth).1,
        ({ p.clean P κ with
            auth := (authRouted P.ctDom C a (p.clean P κ).auth).2 } : PadState)) := by
  change (fun y : PadNetR × AuthState =>
      ((y.1, { p.clean P κ with auth := y.2 }) : PadNetR × PadState)) <$>
    ProbOracleComp.sample (((fauth P.ctDom).routedStep C a).run (p.clean P κ).auth) = _
  rw [fauth_routedStep_run]
  rfl

/-- An input for a corrupted party does not reach the protocol. -/
theorem padRealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : SmtInput)
    (s : PadState × KeState) :
    ((padRealMachine P κ C).handle (.inl (i, x))).run s =
      pure ((none : Option (List Bool)), s) := by
  rw [corruptRouter_handle_inl_of_mem C _ hi]
  rfl

/-- An activation of an honest party in the protocol machine runs the program of the party
against the key exchange behind static-corruption routing. -/
private theorem padRealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C) (x : SmtInput)
    (p : PadState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inl (i, x))).run (p, e) =
      Equiv.prodAssoc _ _ _ <$>
        (corruptRouter C ((fke P.keyGen P.keyDom).toProtocol κ C)).runFrom
          (liftParty (((padProtocol P κ C).handle (.inl (i, x))).run p)) e := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  rfl

/-- An activation of the honest sender in the protocol machine is `padRealSender`. -/
theorem padRealMachine_handle_sender (h0 : (0 : Fin 2) ∉ C) (x : SmtInput) (p : PadState)
    (e : KeState) :
    ((padRealMachine P κ C).handle (.inl (0, x))).run (p, e) =
      pure ((none : Option (List Bool)), padRealSender P κ x (p, e)) := by
  rw [padRealMachine_handle_inl_of_notMem P κ C h0, padProtocol_handle_sender P κ C h0]
  simp only [padRealSender]
  split_ifs with hw
  · erw [liftParty_bind, liftParty_query, Machine.runFrom_bind, Machine.runFrom_query,
      fke_router_poll P κ C h0, pure_bind]
    rfl
  · rfl

/-- An activation of the honest receiver in the protocol machine is `padRealReceiver`. -/
theorem padRealMachine_handle_receiver (h1 : (1 : Fin 2) ∉ C) (x : SmtInput) (p : PadState)
    (e : KeState) :
    ((padRealMachine P κ C).handle (.inl (1, x))).run (p, e) =
      pure (padRealReceiver P κ (p, e)) := by
  rw [padRealMachine_handle_inl_of_notMem P κ C h1, padProtocol_handle_receiver P κ C h1]
  erw [liftParty_bind, liftParty_query, Machine.runFrom_bind, Machine.runFrom_query,
    fke_router_poll P κ C h1, pure_bind]
  rfl

/-- An input that the adversary routes to a party of the protocol returns `none`: the program of a
corrupted party is not run, and an honest party is not reachable from the network. -/
theorem padRealMachine_handle_inr_inl (i : Fin 2) (x : SmtInput) (p : PadState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inr (.inl (i, x)))).run (p, e) =
      pure ((Sum.inl none : PadRealR), (p, e)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    refine (StateT.run_map _ _ _).trans ?_
    change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C ((fke P.keyGen P.keyDom).toProtocol κ C)).runFrom
        (liftParty (((padProtocol P κ C).handle (.inl (i, x))).run p)) e) = _
    rw [padProtocol_handle_inl_of_mem P κ C hi]
    rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    rfl

/-- A network activation of the protocol machine is `padRealNet`. -/
theorem padRealMachine_handle_net (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor) (p : PadState)
    (e : KeState) :
    ((padRealMachine P κ C).handle (.inr (.inr a))).run (p, e) =
      pure ((Sum.inr (padRealNet P κ C a (p, e)).1 : PadRealR), (padRealNet P κ C a (p, e)).2) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  rcases a with a | b
  · change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C ((fke P.keyGen P.keyDom).toProtocol κ C)).runFrom
        (liftParty ((Sum.inl <$> (padProtocol P κ C).handle (.inr a)).run p)) e) = _
    erw [StateT.run_map, padProtocol_handle_net]
    rfl
  · change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C ((fke P.keyGen P.keyDom).toProtocol κ C)).runFrom
        ((StateT.lift (Sum.inr <$> queryAdv b)).run p) e) = _
    erw [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
      IdealFunctionality.routedStep_eq_corruptRouter, fke_routedStep_run]
    rfl

end Real

/-! ### The simulator machine -/

/-- The closed machine of the ideal execution: the simulator `padSimWith P gen` in front of `fsmt`
behind static-corruption routing. Its state is the simulator's copies and the state of `fsmt`. -/
abbrev padIdealMachine (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) :=
  execMachine (fsmt P.msgDom).toProtocol (padSimWith P gen) κ C

/-- Library infrastructure (no cited result): if the first part of a network program returns
`(x, f')` against a machine, the whole program continues from there. -/
private theorem runFrom_liftNet_bind_of_pure {n : ℕ} {In Out NetQ NetR α β : Type}
    (R : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {m : ProbOracleComp (netSpec NetQ NetR) α} (g : α → ProbOracleComp (netSpec NetQ NetR) β)
    {f f' : R.State} {x : α} (h : R.runFrom (liftNet m) f = pure (x, f')) :
    R.runFrom (liftNet (m >>= g)) f = R.runFrom (liftNet (g x)) f' := by
  dsimp only [liftNet] at h ⊢
  rw [Machine.liftRightProgram_bind, Machine.runFrom_bind, h, pure_bind]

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

/-- Library infrastructure (no cited result): one network call of the simulator against `fsmt`
behind the routing. -/
private theorem runFrom_fsmt_queryNet (q : RoutedNetQ 2 SmtInput SmtBackdoor) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom (liftNet (queryNet q)) f =
      pure (smtRouted P.msgDom C q f) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_query, Machine.runFrom_query,
    IdealFunctionality.routedStep_eq_corruptRouter, fsmt_routedStep_run]
  rfl

/-- Library infrastructure (no cited result): the status call of the simulator. -/
private theorem runFrom_padStatus (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
        (liftNet (padStatus <$> queryNet (.inr .status))) f =
      pure ((SmtState.backdoor .status f).1, f) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_map, Machine.runFrom_map, runFrom_fsmt_queryNet]
  rfl

/-- Library infrastructure (no cited result): `padFetch` against `fsmt` is `padFetchP`. -/
private theorem runFrom_padFetch (b : Bool) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom (liftNet (padFetch b)) f =
      pure (padFetchP P.msgDom C b f) := by
  cases b
  · rfl
  · change (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
      (liftNet (queryNet (.inr .deliver) >>= fun _ => padOutput <$> queryNet (.inl (1, .recv))))
      f = _
    refine (runFrom_liftNet_bind_of_pure _ _ (runFrom_fsmt_queryNet P κ C (.inr .deliver) f)).trans
      ?_
    dsimp only [liftNet]
    erw [Machine.liftRightProgram_map, Machine.runFrom_map, runFrom_fsmt_queryNet]
    rfl

/-- Library infrastructure (no cited result): a list of calls against `fsmt` folds the routed step
over the list. -/
private theorem runFrom_padCallAll (qs : List (RoutedNetQ 2 SmtInput SmtBackdoor)) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom (liftNet (padCallAll qs)) f =
      pure ((), qs.foldl (fun f q => (smtRouted P.msgDom C q f).2) f) := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    rw [padCallAll, List.foldlM_cons]
    have hstep :
        (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
            (liftNet ((fun _ => ()) <$> queryNet q)) f =
          pure ((), (smtRouted P.msgDom C q f).2) := by
      dsimp only [liftNet]
      erw [Machine.liftRightProgram_map, Machine.runFrom_map, runFrom_fsmt_queryNet]
      rfl
    exact (runFrom_liftNet_bind_of_pure _ _ hstep).trans (ih _)

/-- Library infrastructure (no cited result): the program of the simulator on a network query. -/
private theorem padSimWith_handle_net (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
    (s : PadSimState) :
    ((padSimWith P gen κ C).handle (.inr a)).run s =
      (padStatus <$> queryNet (.inr .status)) >>= fun st =>
        padFetch ((s.observe C st).needsCt C st && decide ((1 : Fin 2) ∈ C)) >>= fun got =>
          ProbOracleComp.sample
              (if (s.observe C st).needsCt C st && decide ((1 : Fin 2) ∉ C) then gen κ
                else pure []) >>= fun c =>
            ProbOracleComp.sample
                (((s.observe C st).materialise P κ C ((s.observe C st).needsCt C st) got c).step
                  P C a) >>= fun y =>
              padCallAll (y.2.flush P κ C) >>= fun _ => pure ((Sum.inr y.1 : PadRealR), y.2) :=
  rfl

/-- The part of the simulator's program after the draw, against `fsmt`. -/
private theorem runFrom_padSim_tail (s₂ : PadSimState)
    (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor) (f₁ : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
        (liftNet (ProbOracleComp.sample (s₂.step P C a) >>= fun y =>
          padCallAll (y.2.flush P κ C) >>= fun _ => pure ((Sum.inr y.1 : PadRealR), y.2))) f₁ =
      pure (((Sum.inr (s₂.stepP P C a).1 : PadRealR), (s₂.stepP P C a).2),
        ((s₂.stepP P C a).2.flush P κ C).foldl (fun f q => (smtRouted P.msgDom C q f).2) f₁) := by
  rw [PadSimState.step_eq_pure]
  change (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
    (liftNet (padCallAll ((s₂.stepP P C a).2.flush P κ C) >>= fun _ =>
      pure ((Sum.inr (s₂.stepP P C a).1 : PadRealR), (s₂.stepP P C a).2))) f₁ = _
  refine (runFrom_liftNet_bind_of_pure _ _ (runFrom_padCallAll P κ C _ f₁)).trans ?_
  rfl

/-- The simulator's program on a network query against `fsmt`: one private sample, then a
function of the drawn ciphertext. -/
private theorem runFrom_padSimWith_handle_net (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
    (s : PadSimState) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
        (liftNet (((padSimWith P gen κ C).handle (.inr a)).run s)) f =
      ProbOracleComp.sample (if padDraws C (s, f) then gen κ else pure []) >>= fun c =>
        pure (match padIdealNet P κ C c a (s, f) with
          | (r, s', f') => (((Sum.inr r : PadRealR), s'), f')) := by
  rw [padSimWith_handle_net]
  refine (runFrom_liftNet_bind_of_pure _ _ (runFrom_padStatus P κ C f)).trans ?_
  refine (runFrom_liftNet_bind_of_pure _ _ (runFrom_padFetch P κ C _ f)).trans ?_
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.liftRightProgram_sample,
    Machine.runFrom_sample, bind_map_left]
  refine bind_congr fun c => ?_
  exact (runFrom_padSim_tail P κ C _ a _).trans rfl

/-- A network activation of the simulator machine: it draws a ciphertext from `gen` when
`padDraws` holds, and the reply and the next state are `padIdealNet` of the ciphertext. -/
theorem padIdealMachine_handle_net (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor) (s : PadSimState)
    (f : SmtState) :
    Machine.closeEval (((padIdealMachine P gen κ C).handle (.inr (.inr a))).run (s, f)) =
      (if padDraws C (s, f) then gen κ else pure []).eval.map fun c =>
        ((Sum.inr (padIdealNet P κ C c a (s, f)).1 : PadRealR),
          (padIdealNet P κ C c a (s, f)).2) := by
  refine (congrArg Machine.closeEval (execMachine_handle_inr (fsmt P.msgDom).toProtocol
    (padSimWith P gen) κ C (.inr a) (s, f))).trans ?_
  erw [Machine.closeEval_map, runFrom_padSimWith_handle_net, Machine.closeEval_bind,
    Machine.closeEval_sample, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun c => PMF.pure_map _ _)

end Ideal


/-! ### The cost of the simulator -/

/-- The simulator's closing calls `PadSimState.flush` are at most three. -/
private theorem PadSimState.length_flush_le (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))
    (s : PadSimState) : (s.flush P κ C).length ≤ 3 := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> cases ho : s.ke.out0 <;>
    cases hd : s.due <;> cases hk : s.ke.key <;> cases hm : s.auth.slot.msg <;>
    simp [PadSimState.flush, h0, h1, ho, hd, hk, hm]

/-- `padFetch` makes at most two calls. -/
private theorem isQueryBounded_padFetch (b : Bool) : (padFetch b).IsQueryBounded 2 := by
  unfold padFetch
  split_ifs
  · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Library infrastructure (no cited result): the simulator `padSimWith` makes at most
`p.eval κ + 6` calls in each activation when its ciphertext sampler makes at most `p.eval κ`:
one to read the status, at most two to read the message, the sampler's own, and at most three
closing calls. -/
private theorem padSimWith_polyBounded (P : PadScheme) (gen : ℕ → ProbComp (List Bool))
    (p : Polynomial ℕ) (hgen : ∀ κ, (gen κ).IsQueryBounded (p.eval κ)) :
    (padSimWith P gen).PolyBounded (p + 6) := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with x | a
  · exact OracleComp.IsCostBounded.pure _ _
  · have hb : 1 + (2 + (p.eval κ + (0 + (3 + 0)))) ≤ (p + 6).eval κ := by
      have h6 : (p + 6).eval κ = p.eval κ + 6 := by
        simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
      omega
    refine OracleComp.IsCostBounded.mono ?_ hb
    refine Eq.mpr (congrArg (fun m => OracleComp.IsCostBounded (fun _ => 1) m
      (1 + (2 + (p.eval κ + (0 + (3 + 0))))))
      (padSimWith_handle_net (P := P) (gen := gen) (κ := κ) (C := C) a s)) ?_
    refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query _)).bind fun st => ?_
    refine (isQueryBounded_padFetch _).bind fun got => ?_
    refine (Machine.isQueryBounded_sample ?_).bind fun c => ?_
    · split_ifs
      · exact hgen κ
      · exact OracleComp.IsCostBounded.pure _ _
    refine (Machine.isQueryBounded_sample ?_).bind fun y => ?_
    · rw [PadSimState.step_eq_pure]
      exact OracleComp.IsCostBounded.pure _ _
    have hcall : (padCallAll (R := RoutedNetR (List Bool) SmtStatus)
        (y.2.flush P κ C)).IsQueryBounded (y.2.flush P κ C).length := by
      have hf : ∀ (_ : Unit) (q : RoutedNetQ 2 SmtInput SmtBackdoor),
          ((fun _ => ()) <$> queryNet (NetR := RoutedNetR (List Bool) SmtStatus) q).IsQueryBounded
            1 := fun _ q =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
      simpa only [padCallAll, Nat.mul_one] using
        OracleComp.IsCostBounded.foldlM hf () (y.2.flush P κ C)
    exact (hcall.mono (PadSimState.length_flush_le P κ C _)).bind
      fun _ => OracleComp.IsCostBounded.pure _ _

/-- Library infrastructure (no cited result): the simulator `padSim` is polynomially bounded when
the ciphertext sampler of the pad is. -/
theorem padSim_polyBounded (P : PadScheme) (p : Polynomial ℕ)
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (p.eval κ)) : (padSim P).PolyBounded (p + 6) :=
  padSimWith_polyBounded P P.ctGen p hct

end Cslib.Crypto.Protocols.UC
