/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Activations of the authenticated-channel execution machines

This module computes single-activation equations for two closed execution machines of the
authenticated channel from signatures: the protocol `authChannelProtocol` over `fsig` behind
static-corruption routing (`authRealMachine`), and the authenticated channel `fauth` with the
simulator `authChannelSim` (`authIdealMachine`). Both machines are deterministic, and
`authChannelSim_polyBounded` establishes an oracle-call upper bound of `3` per activation.

These equations and call bounds are library infrastructure only; UC emulation/realization of
`fauth` is not proved in this module and is left to follow-up work tracked under #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authRealMachine`, `Cslib.Crypto.Protocols.UC.authIdealMachine`: the
  two machines.
* `Cslib.Crypto.Protocols.UC.authIdealNet`: one activation of the simulator machine on a network
  query.

## Main results

* `Cslib.Crypto.Protocols.UC.authRealMachine_init`,
  `Cslib.Crypto.Protocols.UC.authRealMachine_handle_sender`,
  `Cslib.Crypto.Protocols.UC.authRealMachine_handle_net`: initial state and non-trivial
  activations of the protocol machine.
* `Cslib.Crypto.Protocols.UC.authIdealMachine_init`,
  `Cslib.Crypto.Protocols.UC.authIdealMachine_handle_inr_inl`,
  `Cslib.Crypto.Protocols.UC.authIdealMachine_handle_net`: initial state and network activations
  of the simulator machine.
* `Cslib.Crypto.Protocols.UC.authChannelSim_polyBounded`: the simulator makes at most three calls
  in each activation.
* `Cslib.Crypto.Protocols.UC.authChanStep_rejects_unsigned`: unforgeability step law rejecting
  any unsigned message even against an adversary `deliverVerify true`.
* `Cslib.Crypto.Protocols.UC.authRealMachine_honest_complete`: end-to-end honest-run delivery
  completeness for arbitrary domains, security parameter, and valid `(m, pk, σ)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### The protocol machine -/

/-- The closed machine of the real execution with the dummy adversary: the protocol over the
signature functionality behind static-corruption routing. Its state is the protocol state and the
state of `fsig`. -/
abbrev authRealMachine (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty
      (protocolSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) :=
  corruptRouter C (compose (authChannelProtocol D) fsig.toProtocol κ C)

section Real

variable (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))

/-- Library infrastructure (no cited result): the initial state distribution of `authRealMachine`
is the point mass at the clean initial protocol state and initial `fsig` state. -/
theorem authRealMachine_init :
    (authRealMachine D κ C).init.eval =
      PMF.pure (({ reg := { secParam := κ } } : AuthChanState),
        ({ signerCorrupt := decide ((0 : Fin 2) ∈ C) } : SigState)) := by
  simp [authRealMachine, corruptRouter, compose, hybridWrap, authChannelProtocol,
    IdealFunctionality.toProtocol, fsig, Machine.comp]

/-- Library infrastructure (no cited result): the program of a script of an honest party, run
against `fsig` behind the routing, computes `SigScript.run`. -/
private theorem runFrom_sigScript {σ : Type} {i : Fin 2} (hi : i ∉ C) (t : SigScript σ)
    (e : SigState) :
    (corruptRouter C (fsig.toProtocol κ C)).runFrom (liftParty (t.program i)) e =
      pure (t.run i e) := by
  induction t generalizing e with
  | done s => rfl
  | call x next ih =>
    rw [SigScript.program]
    uc_norm! [fsig_router_party]
    simp only [sigRoutedCall, hi, ↓reduceIte]
    exact ih _ _

/-- Library infrastructure (no cited result): the program of the honest sender. -/
private theorem authChannelProtocol_handle_sender (h0 : (0 : Fin 2) ∉ C) (x : AuthInput)
    (p : AuthChanState) :
    ((authChannelProtocol D κ C).handle (.inl (0, x))).run p =
      (fun s' => ((none : Option (List Bool)), s')) <$>
        ((p.clean D κ).onSend D κ x).program 0 := by
  simp [authChannelProtocol, StateT.run, h0]

/-- Library infrastructure (no cited result): the program of the honest receiver. -/
private theorem authChannelProtocol_handle_receiver (h1 : (1 : Fin 2) ∉ C) (x : AuthInput)
    (p : AuthChanState) :
    ((authChannelProtocol D κ C).handle (.inl (1, x))).run p =
      pure ((p.clean D κ).output x, p.clean D κ) := by
  simp [authChannelProtocol, StateT.run, h1]

/-- Library infrastructure (no cited result): the program of a corrupted party is not run. -/
private theorem authChannelProtocol_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : AuthInput)
    (p : AuthChanState) :
    ((authChannelProtocol D κ C).handle (.inl (i, x))).run p =
      pure ((none : Option (List Bool)), p) := by
  simp [authChannelProtocol, StateT.run, hi]

/-- An input for a corrupted party does not reach the protocol. -/
theorem authRealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : AuthInput)
    (s : AuthChanState × SigState) :
    ((authRealMachine D κ C).handle (.inl (i, x))).run s =
      pure ((none : Option (List Bool)), s) := by
  rw [corruptRouter_handle_inl_of_mem C _ hi]
  rfl

/-- An activation of an honest party in the protocol machine runs the program of the party
against `fsig` behind static-corruption routing. -/
private theorem authRealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C) (x : AuthInput)
    (p : AuthChanState) (e : SigState) :
    ((authRealMachine D κ C).handle (.inl (i, x))).run (p, e) =
      Equiv.prodAssoc _ _ _ <$>
        (corruptRouter C (fsig.toProtocol κ C)).runFrom
          (liftParty (((authChannelProtocol D κ C).handle (.inl (i, x))).run p)) e := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  rfl

/-- An activation of the honest sender in the protocol machine is `authChanSend`. -/
theorem authRealMachine_handle_sender (h0 : (0 : Fin 2) ∉ C) (x : AuthInput) (p : AuthChanState)
    (e : SigState) :
    ((authRealMachine D κ C).handle (.inl (0, x))).run (p, e) =
      pure ((none : Option (List Bool)), authChanSend D κ x (p, e)) := by
  rw [authRealMachine_handle_inl_of_notMem D κ C h0, authChannelProtocol_handle_sender D κ C h0]
  uc_norm! [runFrom_sigScript κ C h0, authChanSend]

/-- An activation of the honest receiver in the protocol machine returns the accepted message
and makes no call. -/
theorem authRealMachine_handle_receiver (h1 : (1 : Fin 2) ∉ C) (x : AuthInput)
    (p : AuthChanState) (e : SigState) :
    ((authRealMachine D κ C).handle (.inl (1, x))).run (p, e) =
      pure ((p.clean D κ).output x, (p.clean D κ, e)) := by
  rw [authRealMachine_handle_inl_of_notMem D κ C h1, authChannelProtocol_handle_receiver D κ C h1]
  rfl

/-- An input that the adversary routes to a party of the protocol returns `none`: the program of a
corrupted party is not run, and an honest party is not reachable from the network. -/
theorem authRealMachine_handle_inr_inl (i : Fin 2) (x : AuthInput) (p : AuthChanState)
    (e : SigState) :
    ((authRealMachine D κ C).handle (.inr (.inl (i, x)))).run (p, e) =
      pure ((Sum.inl none : AuthChanRealR), (p, e)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    uc_norm! [compose, Machine.comp, hybridWrap, authChannelProtocol_handle_inl_of_mem D κ C hi]
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    rfl

/-- Library infrastructure (no cited result): a query to the embedded key-registration channel,
run against `fsig` behind the routing, is the routed step of `fauth D.key` from the normal
form. -/
private theorem runFrom_authChannelProtocol_reg (q : RoutedNetQ 2 AuthInput AuthBackdoor)
    (p : AuthChanState) (e : SigState) :
    (corruptRouter C (fsig.toProtocol κ C)).runFrom
        (liftParty (((authChannelProtocol D κ C).handle (.inr (.inl q))).run p)) e =
      pure (((Sum.inl (authRouted D.key C q (p.clean D κ).reg).1 : AuthChanNetR),
        ({ p.clean D κ with reg := (authRouted D.key C q (p.clean D κ).reg).2 } :
          AuthChanState)), e) := by
  change (corruptRouter C (fsig.toProtocol κ C)).runFrom (liftParty
    ((fun y : RoutedNetR (List Bool) (Option (List Bool)) × AuthState =>
        (((Sum.inl y.1 : AuthChanNetR), { p.clean D κ with reg := y.2 }) :
          AuthChanNetR × AuthChanState)) <$>
      ProbOracleComp.sample (((fauth D.key).routedStep C q).run (p.clean D κ).reg))) e = _
  rw [fauth_routedStep_run]
  rfl

/-- Library infrastructure (no cited result): a wire query, run against `fsig` behind the
routing, is `authWireStep` from the normal form. -/
private theorem runFrom_authChannelProtocol_wire (w : AuthWireQ) (p : AuthChanState)
    (e : SigState) :
    (corruptRouter C (fsig.toProtocol κ C)).runFrom
        (liftParty (((authChannelProtocol D κ C).handle (.inr (.inr w))).run p)) e =
      pure (((Sum.inr ((p.clean D κ).wireReply w) : AuthChanNetR),
        (authWireStep D κ C w (p.clean D κ, e)).1), (authWireStep D κ C w (p.clean D κ, e)).2) := by
  dsimp only [authChannelProtocol, StateT.run]
  by_cases hw : w.party ∈ C
  · simp only [hw, ↓reduceIte, authWireStep]
    rfl
  · simp only [hw, ↓reduceIte, authWireStep]
    uc_norm! [runFrom_sigScript κ C hw]

/-- A network activation of the protocol machine is `authChanStep`. -/
theorem authRealMachine_handle_net (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    (p : AuthChanState) (e : SigState) :
    ((authRealMachine D κ C).handle (.inr (.inr a))).run (p, e) =
      pure ((Sum.inr (authChanStep D κ C a (p, e)).1 : AuthChanRealR),
        (authChanStep D κ C a (p, e)).2) := by
  rw [corruptRouter_handle_inr_inr]
  rcases a with (q | w) | b
  · uc_norm! [compose, Machine.comp, hybridWrap]
    uc_norm! [StateT.run]
    exact (congrArg _ (runFrom_authChannelProtocol_reg D κ C q p e)).trans rfl
  · uc_norm! [compose, Machine.comp, hybridWrap]
    uc_norm! [StateT.run]
    exact (congrArg _ (runFrom_authChannelProtocol_wire D κ C w p e)).trans rfl
  · uc_norm! [compose, Machine.comp, hybridWrap, StateT.run_lift, fsig_router_net, authChanStep]

end Real

/-! ### The simulator machine -/

/-- The closed machine of the ideal execution: the simulator `authChannelSim D` in front of
`fauth` behind static-corruption routing. Its state is the simulator's copies and the state of
`fauth`. -/
abbrev authIdealMachine (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (execSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) :=
  execMachine (fauth D.msg).toProtocol (authChannelSim D) κ C

/-- A network activation of the simulator on the query `a`, as a function of the state of its
copies and of `fauth`: it brings the copies up to date with the recorded word, applies
`authChanStep`, and brings `fauth` up to date with the copies. -/
@[expose] def authIdealNet (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :
    AuthChanSimState × AuthState →
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) × (AuthChanSimState × AuthState)
  | (s, f) =>
    ((authChanStep D κ C a (authChanObserve D κ C f.slot.msg s)).1,
      ((authChanStep D κ C a (authChanObserve D κ C f.slot.msg s)).2,
        (authChanFlush C (authChanStep D κ C a (authChanObserve D κ C f.slot.msg s)).2).foldl
          (fun f q => (authRouted D.msg C q f).2) f))

section Ideal

variable (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))

/-- Library infrastructure (no cited result): the initial state distribution of `authIdealMachine`
is the point mass at the initial simulator copies and initial `fauth` state. -/
theorem authIdealMachine_init :
    (authIdealMachine D κ C).init.eval =
      PMF.pure ((({ reg := { secParam := κ } } : AuthChanState),
        ({ signerCorrupt := decide ((0 : Fin 2) ∈ C) } : SigState)),
        ({ secParam := κ } : AuthState)) := by
  simp [authIdealMachine, execMachine, Machine.comp, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fauth, liftAdversary, authChannelSim]

/-- A query routed by the adversary to a party in the ideal execution returns `none` and changes
nothing. -/
theorem authIdealMachine_handle_inr_inl (q : Fin 2 × AuthInput) (s : AuthChanSimState)
    (f : AuthState) :
    ((authIdealMachine D κ C).handle (.inr (.inl q))).run (s, f) =
      pure ((Sum.inl none : AuthChanRealR), (s, f)) :=
  rfl

/-- An input of an honest party in the ideal execution is the party step of `fauth`. -/
theorem authIdealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C) (x : AuthInput)
    (s : AuthChanSimState) (f : AuthState) :
    ((authIdealMachine D κ C).handle (.inl (i, x))).run (s, f) =
      pure ((AuthState.input D.msg i x f).1, (s, (AuthState.input D.msg i x f).2)) :=
  (execMachine_handle_inl_of_notMem (fauth D.msg).toProtocol (authChannelSim D) κ C hi x
    (s, f)).trans rfl

/-- An input of a corrupted party in the ideal execution returns `none` and changes nothing. -/
theorem authIdealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : AuthInput)
    (s : AuthChanSimState) (f : AuthState) :
    ((authIdealMachine D κ C).handle (.inl (i, x))).run (s, f) =
      pure ((none : Option (List Bool)), (s, f)) :=
  congrFun (execMachine_handle_inl_of_mem (fauth D.msg).toProtocol (authChannelSim D) κ C hi x)
    (s, f)

/-- Library infrastructure (no cited result): the program of the simulator on a network query. -/
private theorem authChannelSim_handle_net (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    (s : AuthChanSimState) :
    ((authChannelSim D κ C).handle (.inr a)).run s =
      (authLeaked <$> queryNet (.inr .leak)) >>= fun w =>
        queryNetAll (authChanFlush C (authChanStep D κ C a (authChanObserve D κ C w s)).2) >>=
          fun _ => pure ((Sum.inr (authChanStep D κ C a (authChanObserve D κ C w s)).1 :
            AuthChanRealR), (authChanStep D κ C a (authChanObserve D κ C w s)).2) :=
  rfl

/-- A network activation of the simulator machine is `authIdealNet`. -/
theorem authIdealMachine_handle_net (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    (s : AuthChanSimState) (f : AuthState) :
    ((authIdealMachine D κ C).handle (.inr (.inr a))).run (s, f) =
      pure ((Sum.inr (authIdealNet D κ C a (s, f)).1 : AuthChanRealR),
        (authIdealNet D κ C a (s, f)).2) := by
  refine (execMachine_handle_inr (fauth D.msg).toProtocol (authChannelSim D) κ C (.inr a)
    (s, f)).trans ?_
  rw [authChannelSim_handle_net]
  have hleak := runFrom_liftNet_queryNet_map_pure
    (corruptRouter C ((fauth D.msg).toProtocol κ C)) authLeaked (.inr .leak) f
    (authRouted D.msg C (.inr .leak) f) (fauth_corruptRouter_handle_inr D.msg κ C (.inr .leak) f)
  have hflush := fun y => runFrom_liftNet_queryNetAll
    (corruptRouter C ((fauth D.msg).toProtocol κ C)) (authRouted D.msg C)
    (fauth_corruptRouter_handle_inr D.msg κ C) y (authRouted D.msg C (.inr .leak) f).2
  refine (congrArg (_ <$> ·) ((runFrom_liftNet_bind_of_pure _ _ hleak).trans
    ((runFrom_liftNet_bind_of_pure _ _ (hflush _)).trans rfl))).trans ?_
  rfl

end Ideal

/-! ### Behavioral properties -/

/-- Unforgeability step law: with an honest receiver (`1 ∉ C`), a released key `pk` matching the
honest signer's `fsig` key, no pending verification or accept, and an unsigned valid message `m`,
delivering `(m, σ)`, answering `fsig` with any adversary verdict `ok`, and ticking the receiver
clears `candidate`, leaves `latched = none`, leaves the honest receiver returning `none`, and
records `verifyOut = some false`. -/
theorem authChanStep_rejects_unsigned (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (h1 : (1 : Fin 2) ∉ C) (p : AuthChanState) (e : SigState) (pk m σ : List Bool)
    (ok : Bool) (hreg : (p.clean D κ).reg.slot.read = some pk)
    (hlat : p.latched = none) (hcand : p.candidate = none) (hpv : e.pendingVerify = none)
    (hvk : e.vk = some pk) (hc : e.signerCorrupt = false)
    (hno : ∀ σ', (σ', m) ∉ e.signedPairs) (hm : D.msg κ m = true) :
    let qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inl (.inr (.deliver m σ)), .inr (.inr (.deliverVerify ok)), .inl (.inr .tickReceiver)]
    let s₃ := qs.foldl (fun s a => (authChanStep D κ C a s).2) (p, e)
    s₃.1.latched = none ∧ s₃.1.candidate = none ∧ (s₃.1.clean D κ).output .recv = none ∧
      s₃.2.verifyOut = some false := by
  let p₀ := p.clean D κ
  have hlat₀ : p₀.latched = none := by
    simp only [p₀, AuthChanState.clean, hlat, Option.filter_none]
  have hcand₀ : p₀.candidate = none := by
    simp only [p₀, AuthChanState.clean, hcand, Option.filter_none]
  let slots : SigSlots := e.toSigSlots
  let e₁ : SigState :=
    { e with toSigSlots := { slots with pendingVerify := some (pk, m, σ), verifyOut := none } }
  have hs₁ : (authChanStep D κ C (.inl (.inr (.deliver m σ))) (p, e)).2 =
      ({ p₀ with candidate := some m }, e₁) := by
    dsimp only [authChanStep, authWireStep, AuthWireQ.party]
    simp only [h1, ↓reduceIte, AuthChanState.onWire, AuthChanState.onDeliver, hreg,
      show p₀.latched = none from hlat₀,
      show (AuthChanState.clean D κ p).latched = none from hlat₀,
      show (AuthChanState.clean D κ p).candidate = none from hcand₀,
      hm, Option.isNone_none, Bool.and_self, ↓reduceIte, SigScript.run, fsigOnInput_one,
      SigSlots.onVerifier, show e.toSigSlots.pendingVerify = none from hpv]
    rfl
  let e₂ : SigState := (fsigOnBackdoor (.deliverVerify ok) e₁).2
  have hs₂ : (authChanStep D κ C (.inr (.inr (.deliverVerify ok))) ({ p₀ with candidate := some m },
      e₁)).2 = ({ p₀ with candidate := some m }, e₂) := by
    dsimp only [authChanStep]
    rw [sigRoutedNet_inr]
  have hv : (e₁.verdict pk m σ ok).1 = false := e₁.verdict_of_unsigned hvk hc hno ok
  have he₂ : e₂.verifyOut = some false := by
    dsimp only [e₂, fsigOnBackdoor, e₁]
    rw [hv]
  let p₁ : AuthChanState := { p₀ with candidate := some m }
  have hcand₁ : (p₁.clean D κ).candidate = some m := by
    simp only [p₁, AuthChanState.clean, Option.filter_some, hm, ↓reduceIte]
  have hlat₁ : (p₁.clean D κ).latched = none := by
    simp only [p₁, AuthChanState.clean, hlat₀, Option.filter_none]
  have hs₃ : (authChanStep D κ C (.inl (.inr .tickReceiver)) (p₁, e₂)).2 =
      ({ p₁.clean D κ with candidate := none }, e₂) := by
    dsimp only [authChanStep, authWireStep, AuthWireQ.party]
    simp only [h1, ↓reduceIte, AuthChanState.onWire, AuthChanState.receiverTick, hcand₁, hlat₁,
      Option.isNone_none, ↓reduceIte, SigScript.run, fsigOnInput_one, SigSlots.onVerifier, he₂,
      Option.map_some]
  dsimp only
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [hs₁, hs₂, hs₃]
  refine ⟨hlat₁, rfl, ?_, he₂⟩
  simp only [AuthChanState.output, AuthChanState.clean, p₁, hlat₀, Option.filter_none]

/-- Library infrastructure (no cited result): honest sender prefix reaching the wire pair `(m, σ)`
and registered key `pk`. -/
private theorem authChanStep_honest_wire (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (m pk σ : List Bool)
    (hm : D.msg κ m = true) (hk : D.key κ pk = true) (hsig : D.sig κ σ = true) :
    let s₀ : AuthChanState × SigState := ({ reg := { secParam := κ } }, { signerCorrupt := false })
    let qs₁ : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen pk)), .inl (.inr .tickSender),
       .inr (.inr (.deliverSign σ)), .inl (.inr .tickSender)]
    qs₁.foldl (fun s a => (authChanStep D κ C a s).2) (authChanSend D κ (.send m) s₀) =
      ({ reg := { secParam := κ, slot := { msg := some pk } }, pending := some m, keyed := true,
         wire := some (m, σ) },
       { signerCorrupt := false, vk := some pk, sigOut := some σ, signedPairs := [(σ, m)] }) := by
  dsimp only [List.foldl_cons, List.foldl_nil]
  have hs₁ : authChanSend D κ (.send m) ({ reg := { secParam := κ } }, { signerCorrupt := false }) =
      ({ reg := { secParam := κ }, pending := some m },
       { signerCorrupt := false, keyGenPending := true }) := by
    simp only [authChanSend, AuthChanState.clean, Option.filter_none, AuthChanState.fresh,
      AuthChanState.onSend, Option.isNone_none, hm, ↓reduceIte, SigScript.run, fsigOnInput_zero,
      SigSlots.onSigner, Bool.not_false, Bool.and_self]
    rfl
  let e₂ : SigState := { signerCorrupt := false, vk := some pk }
  have hs₂ : (authChanStep D κ C (.inr (.inr (.deliverKeyGen pk)))
      ({ reg := { secParam := κ }, pending := some m },
       { signerCorrupt := false, keyGenPending := true })).2 =
      ({ reg := { secParam := κ }, pending := some m }, e₂) := by
    dsimp only [authChanStep]; rw [sigRoutedNet_inr]; rfl
  let p₃ : AuthChanState :=
    { reg := { secParam := κ, slot := { msg := some pk } }, pending := some m, keyed := true }
  let e₃ : SigState := { signerCorrupt := false, vk := some pk, pendingSign := some m }
  have hs₃ : (authChanStep D κ C (.inl (.inr .tickSender))
      ({ reg := { secParam := κ }, pending := some m }, e₂)).2 = (p₃, e₃) := by
    dsimp only [authChanStep, authWireStep, AuthWireQ.party]
    simp only [h0, ↓reduceIte, AuthChanState.clean, Option.all_none, Option.filter_none,
      Option.filter_some, hm, AuthChanState.onWire, AuthChanState.senderTick, Bool.false_eq_true,
      SigScript.run, fsigOnInput_zero, SigSlots.onSigner, e₂, Option.map_some, Option.isSome_some,
      Option.isNone_none, Bool.and_self, AuthChanState.register, AuthState.input, AuthSlot.submit,
      Bool.true_and, hk]
    rfl
  let e₄ : SigState :=
    { signerCorrupt := false, vk := some pk, sigOut := some σ, signedPairs := [(σ, m)] }
  have hs₄ : (authChanStep D κ C (.inr (.inr (.deliverSign σ))) (p₃, e₃)).2 = (p₃, e₄) := by
    dsimp only [authChanStep]; rw [sigRoutedNet_inr]; rfl
  have hs₅ : (authChanStep D κ C (.inl (.inr .tickSender)) (p₃, e₄)).2 =
      ({ p₃ with wire := some (m, σ) }, e₄) := by
    dsimp only [authChanStep, authWireStep, AuthWireQ.party]
    simp only [h0, ↓reduceIte, p₃, AuthChanState.clean, Option.all_some, hk, Option.filter_some, hm,
      Option.filter_none, AuthChanState.onWire, AuthChanState.senderTick, Option.isNone_none,
      SigScript.run, fsigOnInput_zero, SigSlots.onSigner, e₄, Option.map_some, hsig]
  rw [hs₁, hs₂, hs₃, hs₄, hs₅]

/-- Completeness along an honest run: for arbitrary domains `D`, security parameter `κ`, honest
parties (`0 ∉ C`, `1 ∉ C`), and valid `(m, pk, σ)`, running the sender activation, key generation,
sender ticks, key release, signature delivery, receiver delivery, and receiver tick places `(m, σ)`
on `wire`, latches `m`, and makes the honest receiver's `recv` activation of `authRealMachine`
return `some m`, even when the adversary proposes `ok : Bool` (`false`) to `deliverVerify`. -/
theorem authRealMachine_honest_complete (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (m pk σ : List Bool) (ok : Bool)
    (hm : D.msg κ m = true) (hk : D.key κ pk = true) (hsig : D.sig κ σ = true) :
    let s₀ : AuthChanState × SigState := ({ reg := { secParam := κ } }, { signerCorrupt := false })
    let s₁ := authChanSend D κ (.send m) s₀
    let qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen pk)), .inl (.inr .tickSender),
       .inr (.inr (.deliverSign σ)), .inl (.inr .tickSender),
       .inl (.inl (.inr .release)), .inl (.inr (.deliver m σ)),
       .inr (.inr (.deliverVerify ok)), .inl (.inr .tickReceiver)]
    let sEnd := qs.foldl (fun s a => (authChanStep D κ C a s).2) s₁
    sEnd.1.wire = some (m, σ) ∧ sEnd.1.latched = some m ∧
      ((authRealMachine D κ C).handle (.inl (1, .recv))).run sEnd =
        pure (some m, (sEnd.1.clean D κ, sEnd.2)) := by
  dsimp only [List.foldl_cons, List.foldl_nil]
  have hwire := authChanStep_honest_wire D κ C h0 m pk σ hm hk hsig
  dsimp only [List.foldl_cons, List.foldl_nil] at hwire
  let p₅ : AuthChanState :=
    { reg := { secParam := κ, slot := { msg := some pk } }, pending := some m, keyed := true,
      wire := some (m, σ) }
  let e₄ : SigState :=
    { signerCorrupt := false, vk := some pk, sigOut := some σ, signedPairs := [(σ, m)] }
  let p₆ : AuthChanState :=
    { p₅ with reg := { secParam := κ, slot := { msg := some pk, released := true } } }
  have hs₆ : (authChanStep D κ C (.inl (.inl (.inr .release))) (p₅, e₄)).2 = (p₆, e₄) := by
    dsimp only [authChanStep]
    simp only [p₅, AuthChanState.clean, Option.all_some, hk, Option.filter_some, hm, hsig,
      Bool.and_self, ↓reduceIte, Option.filter_none, authRouted, routedPure_inr, AuthState.backdoor,
      AuthSlot.release, Option.isSome_some]
    rfl
  let p₇ : AuthChanState := { p₆ with candidate := some m }
  let e₇ : SigState := { e₄ with pendingVerify := some (pk, m, σ) }
  have hs₇ : (authChanStep D κ C (.inl (.inr (.deliver m σ))) (p₆, e₄)).2 = (p₇, e₇) := by
    dsimp only [authChanStep, authWireStep, AuthWireQ.party]
    simp only [h1, ↓reduceIte, p₆, p₅, AuthChanState.clean, Option.all_some, hk,
      Option.filter_some, hm, hsig, Bool.and_self, Option.filter_none, AuthChanState.onWire,
      AuthChanState.onDeliver, AuthSlot.read, Option.isNone_none, SigScript.run, fsigOnInput_one,
      SigSlots.onVerifier]
    rfl
  let e₈ : SigState := { e₄ with verifyOut := some true }
  have hv₈ : e₇.verdict pk m σ ok = (true, []) := by
    simp only [SigState.verdict, e₇, e₄, hasSignedPair, List.any_cons, List.any_nil,
      beq_self_eq_true, Bool.and_self, Bool.or_false, eq_self, and_self, ↓reduceIte]
  have hs₈ : (authChanStep D κ C (.inr (.inr (.deliverVerify ok))) (p₇, e₇)).2 = (p₇, e₈) := by
    dsimp only [authChanStep]; rw [sigRoutedNet_inr]; simp only [fsigOnBackdoor, e₇, hv₈]; rfl
  let p₉ : AuthChanState := { p₆ with latched := some m }
  have hs₉ : (authChanStep D κ C (.inl (.inr .tickReceiver)) (p₇, e₈)).2 = (p₉, e₈) := by
    dsimp only [authChanStep, authWireStep, AuthWireQ.party]
    simp only [h1, ↓reduceIte, p₇, p₆, p₅, AuthChanState.clean, Option.all_some, hk,
      Option.filter_some, hm, hsig, Bool.and_self, Option.filter_none, AuthChanState.onWire,
      AuthChanState.receiverTick, Option.isNone_none, SigScript.run, fsigOnInput_one,
      SigSlots.onVerifier, e₈, Option.map_some]
    rfl
  rw [hwire, hs₆, hs₇, hs₈, hs₉]
  refine ⟨rfl, rfl, ?_⟩
  refine (authRealMachine_handle_receiver D κ C h1 .recv p₉ e₈).trans ?_
  simp only [p₉, p₆, p₅, AuthChanState.output, AuthChanState.clean, Option.all_some, hk,
    Option.filter_some, hm, hsig, Bool.and_self, ↓reduceIte, Option.filter_none]
  rfl

/-! ### The cost of the simulator -/

/-- The simulator's closing calls `authChanFlush` are at most two. -/
private theorem length_authChanFlush_le (C : Finset (Fin 2)) (s : AuthChanSimState) :
    (authChanFlush C s).length ≤ 2 := by
  obtain ⟨p, e⟩ := s
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> cases hl : p.latched <;>
    simp [authChanFlush, h0, h1, hl]

/-- Library infrastructure (no cited result): the simulator `authChannelSim` makes at most three
calls in each activation: one to read the recorded word, and at most two closing calls. -/
theorem authChannelSim_polyBounded (D : AuthChanDomains) : (authChannelSim D).PolyBounded 3 :=
  fun κ C => ⟨OracleComp.IsCostBounded.pure _ _, fun q s => by
    rcases q with _ | a
    · exact OracleComp.IsCostBounded.pure _ _
    · refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query _)).bind fun w =>
        ((isQueryBounded_queryNetAll _).mono (length_authChanFlush_le C _)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by simp)⟩

end Cslib.Crypto.Protocols.UC
