/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Handlers

/-!
# The invariant of the authenticated-channel simulation

This module relates the states of the two executions that the realization statement for
`authChannelProtocol` compares: the execution of the protocol over the signature functionality
`fsig`, and the execution of the authenticated channel `fauth` with the simulator
`authChannelSim`.

A state of the ideal execution is a pair of the simulator's copies and the state of `fauth`.
`AuthChanInv` is the invariant such states satisfy between activations. `authReal` assigns to an
ideal state the state of the protocol execution it stands for: the simulator's copies, brought up
to date with the word that `fauth` has recorded. The only step of an honest party that the
simulator does not execute at once on its copies is the activation in which the sender records
its message; `authReal` applies it. The main results state that every activation of the ideal
execution keeps the invariant and has, on the corresponding protocol states, the effect of the
same activation of the protocol.

The invariant records, for an honest sender, that `fsig` has signed and is asked to sign only the
sender's message and that the registered key is the key of `fsig`; for an honest receiver, that a
verification request of `fsig` is the receiver's, under the registered key; and for both, that a
verdict `true` on the receiver's candidate means that the candidate is the sender's message. The
last fact is the unforgeability rule of `fsig` (`SigState.verdict_of_unsigned`).

The invariant and the correspondence are constructions of this library for its execution model
and are not taken from the literature. Multi-message, multi-session, and adaptive-corruption
extensions are tracked in #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthChanInv`: the invariant of the ideal execution.
* `Cslib.Crypto.Protocols.UC.AuthChanState.IsClean`: domain-membership normal-form invariant for
  `AuthChanState`.
* `Cslib.Crypto.Protocols.UC.AuthMove`: nine-move characterization of a normalized protocol network
  step.
* `Cslib.Crypto.Protocols.UC.authReal`: the protocol state behind an ideal state.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthChanState.IsClean.clean_eq`,
  `Cslib.Crypto.Protocols.UC.AuthChanState.clean_isClean`,
  `Cslib.Crypto.Protocols.UC.authChanStep_move`, `Cslib.Crypto.Protocols.UC.AuthMove.isClean`,
  `Cslib.Crypto.Protocols.UC.authChanSend_eq`: normal-form and single-step move invariants shared by
  the simulation and strict-PPT bounds.
* `Cslib.Crypto.Protocols.UC.authIdealNet_spec`: a network activation of the simulator keeps the
  invariant and matches the network activation of the protocol.
* `Cslib.Crypto.Protocols.UC.authReal_sender`, `Cslib.Crypto.Protocols.UC.authReal_receiver`: the
  same for the inputs of an honest sender and of an honest receiver.
* `Cslib.Crypto.Protocols.UC.authChanInv_init`, `Cslib.Crypto.Protocols.UC.authReal_init`: the
  initial states satisfy `AuthChanInv` and correspond under `authReal`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239; August 15, 2004 revision): authentication from
  signatures and registered keys.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

section Definitions

variable (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))

/-- The state of the protocol execution that corresponds to a state of the ideal execution: the
simulator's copies, brought up to date with the word that `fauth` has recorded. -/
@[expose] def authReal : AuthChanSimState × AuthState → AuthChanState × SigState
  | (s, f) => authChanObserve D κ C f.slot.msg s

/-- The words that a protocol state holds are in their domains, and its key registration stores
the security parameter. Such a state is its own normal form (`AuthChanState.IsClean.clean_eq`),
so the words that the protocol and the simulator store are bounded by the domains. -/
structure AuthChanState.IsClean (p : AuthChanState) : Prop where
  /-- The key registration stores the security parameter. -/
  param : p.reg.secParam = κ
  /-- The registered key is in the key domain. -/
  key : ∀ pk, p.reg.slot.msg = some pk → D.key κ pk = true
  /-- The recorded message is in the message domain. -/
  pending : ∀ m, p.pending = some m → D.msg κ m = true
  /-- The pair on the wire is in the message and signature domains. -/
  wire : ∀ m σ, p.wire = some (m, σ) → D.msg κ m = true ∧ D.sig κ σ = true
  /-- The receiver's candidate is in the message domain. -/
  candidate : ∀ m, p.candidate = some m → D.msg κ m = true
  /-- The accepted message is in the message domain. -/
  latched : ∀ m, p.latched = some m → D.msg κ m = true

/-- What the copies satisfy when the sender is honest: `fsig` has signed, and is asked to sign,
only the sender's message, and a registered key is the key of `fsig`. -/
private structure SignerInv (p : AuthChanState) (e : SigState) : Prop where
  signed : ∀ sig msg, (sig, msg) ∈ e.signedPairs → p.pending = some msg
  signing : ∀ msg, e.pendingSign = some msg → p.pending = some msg
  key : ∀ pk, p.reg.slot.msg = some pk → e.vk = some pk

/-- What the copies satisfy when the receiver is honest: a verification request of `fsig` is the
receiver's, on its candidate and under the registered key, and it is answered at most once. -/
private structure VerifierInv (p : AuthChanState) (e : SigState) : Prop where
  idle : p.candidate = none → e.pendingVerify = none
  request : ∀ pk msg sig, e.pendingVerify = some (pk, msg, sig) →
    p.candidate = some msg ∧ p.reg.slot.msg = some pk
  answered : ∀ b, e.verifyOut = some b → e.pendingVerify = none

/-- What the copies satisfy when both parties are honest: a verdict `true` on the receiver's
candidate means that the candidate is the sender's message. -/
private def AcceptInv (p : AuthChanState) (e : SigState) : Prop :=
  e.verifyOut = some true → ∀ m, p.candidate = some m → p.pending = some m

/-- The invariant of the simulator's copies of the protocol state and of the state of `fsig`. -/
private structure AuthCopyInv (p : AuthChanState) (e : SigState) : Prop where
  clean : p.IsClean D κ
  signerCorrupt : e.signerCorrupt = decide ((0 : Fin 2) ∈ C)
  signer : (0 : Fin 2) ∉ C → SignerInv p e
  verifier : (1 : Fin 2) ∉ C → VerifierInv p e
  accepted : (0 : Fin 2) ∉ C → (1 : Fin 2) ∉ C → AcceptInv p e

/-- How the copy of the protocol state and the state of `fauth` are linked between activations:
with an honest sender the copy's recorded message is the word of `fauth`; with an honest receiver
the receiver reads from `fauth` what the copy has accepted; with a corrupted sender and an honest
receiver the word of `fauth` is the accepted message. -/
private structure AuthLinkInv (p : AuthChanState) (f : AuthState) : Prop where
  param : f.secParam = κ
  wordDom : ∀ m, f.slot.msg = some m → D.msg κ m = true
  releasedWord : f.slot.released = true → f.slot.msg.isSome = true
  recorded : (0 : Fin 2) ∉ C → ∀ m, p.pending = some m → f.slot.msg = some m
  read : (1 : Fin 2) ∉ C → f.slot.read = p.latched
  forged : (0 : Fin 2) ∈ C → (1 : Fin 2) ∉ C → f.slot.msg = p.latched

/-- The invariant of the ideal execution between activations: the invariant of the simulator's
copies, and the link between the copies and the state of `fauth`. -/
def AuthChanInv : AuthChanSimState × AuthState → Prop
  | ((p, e), f) => AuthCopyInv D κ C p e ∧ AuthLinkInv D κ C p f

/-- The state of `fauth` after the calls `authChanFlush` of the copies `s`. -/
private def authPush (s : AuthChanSimState) (f : AuthState) : AuthState :=
  (authChanFlush C s).foldl (fun f q => (authRouted D.msg C q f).2) f

/-- What a network activation of the protocol over `fsig` does to the two states, from a protocol
state in normal form: one of nine moves. -/
inductive AuthMove (p : AuthChanState) (e : SigState) : AuthChanState × SigState → Prop
  /-- Nothing changes. -/
  | stay : AuthMove p e (p, e)
  /-- A routed step of the embedded key-registration channel `fauth D.key`. -/
  | reg (q : RoutedNetQ 2 AuthInput AuthBackdoor) :
      AuthMove p e ({ p with reg := (authRouted D.key C q p.reg).2 }, e)
  /-- The sender puts its message on the wire, with a signature from `fsig` in the domain. -/
  | wire (m σ : List Bool) (hp : p.pending = some m) :
      AuthMove p e (if D.sig κ σ then { p with wire := some (m, σ) } else p, e)
  /-- The sender registers the key of `fsig` and asks for the signature on its message. -/
  | keyed (m pk : List Bool) (hp : p.pending = some m) (hk : e.vk = some pk) :
      AuthMove p e (p.register D pk, (fsigOnInput 0 (.sign m) e).2)
  /-- The receiver asks `fsig` to verify a delivered pair under the released key. -/
  | deliver (pk m σ : List Bool) (hr : p.reg.slot.read = some pk) (hc : p.candidate = none)
      (hm : D.msg κ m = true) :
      AuthMove p e ({ p with candidate := some m }, (fsigOnInput 1 (.verify pk m σ) e).2)
  /-- The receiver accepts its candidate on the verdict `true`. -/
  | accept (h1 : (1 : Fin 2) ∉ C) (m : List Bool) (hc : p.candidate = some m)
      (hl : p.latched = none) (hv : e.verifyOut = some true) :
      AuthMove p e ({ p with latched := some m, candidate := none }, e)
  /-- The receiver drops its candidate on the verdict `false`. -/
  | reject (hv : e.verifyOut = some false) : AuthMove p e ({ p with candidate := none }, e)
  /-- A corrupted party gives `fsig` an input. -/
  | sigInput (i : Fin 2) (hi : i ∈ C) (x : SigInput) : AuthMove p e (p, (fsigOnInput i x e).2)
  /-- A backdoor query to `fsig`. -/
  | sigBack (q : SigBackQ) : AuthMove p e (p, (fsigOnBackdoor q e).2)

end Definitions

section Lemmas

variable {D : AuthChanDomains} {κ : ℕ} {C : Finset (Fin 2)}

/-! ### Slots, routing and the steps of the functionalities -/

/-- A protocol state whose words are in their domains, and whose key registration stores the
security parameter, is its own normal form. -/
theorem AuthChanState.IsClean.clean_eq {p : AuthChanState} (h : p.IsClean D κ) :
    p.clean D κ = p := by
  obtain ⟨⟨κr, ⟨key, released⟩⟩, pending, keyed, wire, candidate, latched⟩ := p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e0 : κ = κr := h1.symm
  have e1 : (if Option.all (D.key κ) key = true then
      ({ msg := key, released := released } : AuthSlot) else {}) =
      { msg := key, released := released } := by
    cases key with
    | none => rfl
    | some pk => simp [h2 pk rfl]
  have e2 : pending.filter (D.msg κ) = pending := by
    cases pending with
    | none => rfl
    | some m => simp [Option.filter, h3 m rfl]
  have e3 : wire.filter (fun w => D.msg κ w.1 && D.sig κ w.2) = wire := by
    cases wire with
    | none => rfl
    | some w => simp [Option.filter, h4 w.1 w.2 rfl]
  have e4 : candidate.filter (D.msg κ) = candidate := by
    cases candidate with
    | none => rfl
    | some m => simp [Option.filter, h5 m rfl]
  have e5 : latched.filter (D.msg κ) = latched := by
    cases latched with
    | none => rfl
    | some m => simp [Option.filter, h6 m rfl]
  simp only [AuthChanState.clean, e1, e2, e3, e4, e5, ← e0]

/-- Normalization `AuthChanState.clean D κ` always produces a state satisfying `IsClean D κ`. -/
theorem AuthChanState.clean_isClean (D : AuthChanDomains) (κ : ℕ) (p : AuthChanState) :
    (p.clean D κ).IsClean D κ := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro pk hpk
    dsimp only [AuthChanState.clean] at hpk
    split_ifs at hpk with hk
    rw [hpk] at hk
    exact hk
  · intro m hm
    exact (Option.filter_eq_some_iff.mp hm).2
  · intro m σ hw
    exact Bool.and_eq_true _ _ |>.mp (Option.filter_eq_some_iff.mp hw).2
  · intro m hm
    exact (Option.filter_eq_some_iff.mp hm).2
  · intro m hm
    exact (Option.filter_eq_some_iff.mp hm).2

/-- What an input of the signer changes in the slots of `fsig`: nothing of the verification
exchange, and the signing request only by `sign`. -/
private theorem fsigOnInput_zero_frame (x : SigInput) (e : SigState) :
    (fsigOnInput 0 x e).2.pendingVerify = e.pendingVerify ∧
      (fsigOnInput 0 x e).2.verifyOut = e.verifyOut ∧
      ∀ msg, (fsigOnInput 0 x e).2.pendingSign = some msg →
        e.pendingSign = some msg ∨ x = .sign msg := by
  obtain ⟨⟨kg, ps, so, pv, vo⟩, sc, vk, sp, vt⟩ := e
  cases x <;> cases vk <;> cases kg <;> cases ps <;>
    first
    | exact ⟨rfl, rfl, fun msg h => .inl h⟩
    | exact ⟨rfl, rfl, fun msg h => .inr (congrArg SigInput.sign (Option.some.inj h))⟩

/-- An input of the verifier does not change the signing request of `fsig`. -/
private theorem fsigOnInput_one_pendingSign (x : SigInput) (e : SigState) :
    (fsigOnInput 1 x e).2.pendingSign = e.pendingSign := by
  obtain ⟨⟨kg, ps, so, pv, vo⟩, sc, vk, sp, vt⟩ := e
  cases x <;> cases pv <;> rfl

/-- A verification request is recorded when none is outstanding. -/
private theorem fsigOnInput_verify (pk m σ : List Bool) {e : SigState}
    (h : e.pendingVerify = none) :
    (fsigOnInput 1 (.verify pk m σ) e).2.pendingVerify = some (pk, m, σ) ∧
      (fsigOnInput 1 (.verify pk m σ) e).2.verifyOut = none := by
  simp [fsigOnInput_one, SigSlots.onVerifier, h]

/-! ### The moves of a network activation -/

private theorem onDeliver_move (m σ : List Bool) (p : AuthChanState) (e : SigState) :
    AuthMove D κ C p e ((p.onDeliver D κ m σ).run 1 e) := by
  unfold AuthChanState.onDeliver
  obtain ⟨⟨κr, ⟨key, released⟩⟩, pending, keyed, wire, candidate, latched⟩ := p
  rcases key with _ | pk <;> cases released <;> cases latched <;> cases candidate <;>
    cases hm : D.msg κ m <;>
    first
    | exact .stay
    | exact .deliver pk m σ rfl rfl hm

private theorem senderTick_move (p : AuthChanState) (e : SigState) :
    AuthMove D κ C p e ((p.senderTick D κ).run 0 e) := by
  unfold AuthChanState.senderTick
  obtain ⟨reg, pending, keyed, wire, candidate, latched⟩ := p
  obtain ⟨⟨kg, ps, so, pv, vo⟩, sc, vk, sp, vt⟩ := e
  rcases pending with _ | m
  · exact .stay
  · cases keyed
    · rcases vk with _ | pk
      · exact .stay
      · exact .keyed m pk rfl rfl
    · rcases wire with _ | w
      · rcases so with _ | σ
        · exact .stay
        · exact .wire m σ rfl
      · exact .stay

private theorem receiverTick_move (h1 : (1 : Fin 2) ∉ C) (p : AuthChanState) (e : SigState) :
    AuthMove D κ C p e (p.receiverTick.run 1 e) := by
  unfold AuthChanState.receiverTick
  obtain ⟨reg, pending, keyed, wire, candidate, latched⟩ := p
  obtain ⟨⟨kg, ps, so, pv, vo⟩, sc, vk, sp, vt⟩ := e
  rcases candidate with _ | m
  · exact .stay
  · rcases latched with _ | l
    · rcases vo with _ | (_ | _)
      · exact .stay
      · exact .reject rfl
      · exact .accept h1 m rfl rfl rfl
    · exact .stay

private theorem authWireStep_move (w : AuthWireQ) (p : AuthChanState) (e : SigState) :
    AuthMove D κ C p e (authWireStep D κ C w (p, e)) := by
  by_cases hw : w.party ∈ C
  · have h : authWireStep D κ C w (p, e) = (p, e) := by
      simp only [authWireStep, hw, ↓reduceIte]
    rw [h]
    exact .stay
  · have h : authWireStep D κ C w (p, e) = (p.onWire D κ w).run w.party e := by
      simp only [authWireStep, hw, ↓reduceIte]
    rw [h]
    cases w with
    | read => exact .stay
    | deliver m σ => exact onDeliver_move m σ p e
    | tickSender => exact senderTick_move p e
    | tickReceiver => exact receiverTick_move hw p e

private theorem sigRouted_move (b : RoutedNetQ 2 SigInput SigBackQ) (p : AuthChanState)
    (e : SigState) : AuthMove D κ C p e (p, (sigRoutedNet C b e).2) := by
  rcases b with ⟨i, x⟩ | q
  · rw [sigRoutedNet_inl]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact .sigInput i hi x
    · simp only [hi, ↓reduceIte]
      exact .stay
  · rw [sigRoutedNet_inr]
    exact .sigBack q

/-- A network activation of the protocol over `fsig`, from a protocol state in normal form, makes
one of the moves. -/
theorem authChanStep_move (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    {p : AuthChanState} (hp : p.IsClean D κ) (e : SigState) :
    AuthMove D κ C p e (authChanStep D κ C a (p, e)).2 := by
  rcases a with (q | w) | b
  · have h : (authChanStep D κ C (.inl (.inl q)) (p, e)).2 =
        ({ p with reg := (authRouted D.key C q p.reg).2 }, e) := by
      simp only [authChanStep, hp.clean_eq]
    rw [h]
    exact .reg q
  · have h : (authChanStep D κ C (.inl (.inr w)) (p, e)).2 = authWireStep D κ C w (p, e) := by
      simp only [authChanStep, hp.clean_eq]
    rw [h]
    exact authWireStep_move w p e
  · exact sigRouted_move b p e

/-- Every move keeps the protocol state in normal form. -/
theorem AuthMove.isClean {p p' : AuthChanState} {e e' : SigState} (h : p.IsClean D κ)
    (hm : AuthMove D κ C p e (p', e')) : p'.IsClean D κ := by
  cases hm with
  | reg q =>
    obtain ⟨f1, -, -, f4⟩ := authRouted_facts D.key C q p.reg
    exact ⟨f1.trans h.param, fun pk hpk => (f4 pk hpk).elim (h.key pk) fun hd => h.param ▸ hd,
      h.pending, h.wire, h.candidate, h.latched⟩
  | wire m σ hp =>
    cases hσ : D.sig κ σ with
    | false => exact h
    | true =>
      exact ⟨h.param, h.key, h.pending,
        fun m' σ' hw => (by cases hw; exact ⟨h.pending m hp, hσ⟩), h.candidate, h.latched⟩
  | keyed m pk hp hk =>
    obtain ⟨g1, -, -, g4⟩ := AuthState.input_facts D.key 0 (.send pk) p.reg
    exact ⟨g1.trans h.param,
      fun pk' hpk => (g4 pk' hpk).elim (h.key pk') fun hd => h.param ▸ hd.2.2,
      h.pending, h.wire, h.candidate, h.latched⟩
  | deliver pk m σ hr hc hmsg =>
    exact ⟨h.param, h.key, h.pending, h.wire, fun m' hm' => (by cases hm'; exact hmsg),
      h.latched⟩
  | accept h1 m hc hl hv =>
    exact ⟨h.param, h.key, h.pending, h.wire, fun m' hm' => (by cases hm'),
      fun m' hm' => (by cases hm'; exact h.candidate m hc)⟩
  | reject hv =>
    exact ⟨h.param, h.key, h.pending, h.wire, fun m' hm' => (by cases hm'), h.latched⟩
  | _ => exact h

/-! ### The invariant of the copies along the moves -/

private theorem SignerInv.of_eq {p p' : AuthChanState} {e e' : SigState} (h : SignerInv p e)
    (hp : p'.pending = p.pending) (hk : p'.reg.slot.msg = p.reg.slot.msg)
    (hs : e'.signedPairs = e.signedPairs) (hg : e'.pendingSign = e.pendingSign)
    (hv : e'.vk = e.vk) : SignerInv p' e' :=
  ⟨fun sig msg hmem => hp.trans (h.signed sig msg (by rwa [hs] at hmem)),
    fun msg hmsg => hp.trans (h.signing msg (hg.symm.trans hmsg)),
    fun pk hpk => hv.trans (h.key pk (hk.symm.trans hpk))⟩

private theorem VerifierInv.of_eq {p p' : AuthChanState} {e e' : SigState}
    (h : VerifierInv p e) (hc : p'.candidate = p.candidate)
    (hk : p'.reg.slot.msg = p.reg.slot.msg) (hq : e'.pendingVerify = e.pendingVerify)
    (ho : e'.verifyOut = e.verifyOut) : VerifierInv p' e' :=
  ⟨fun hn => hq.trans (h.idle (hc.symm.trans hn)),
    fun pk msg sig hreq =>
      ⟨hc.trans (h.request pk msg sig (hq.symm.trans hreq)).1,
        hk.trans (h.request pk msg sig (hq.symm.trans hreq)).2⟩,
    fun b hb => hq.trans (h.answered b (ho.symm.trans hb))⟩

private theorem AuthCopyInv.regStep {p : AuthChanState} {e : SigState}
    (h : AuthCopyInv D κ C p e) (q : RoutedNetQ 2 AuthInput AuthBackdoor)
    (hq : AuthChanState.IsClean D κ { p with reg := (authRouted D.key C q p.reg).2 }) :
    AuthCopyInv D κ C { p with reg := (authRouted D.key C q p.reg).2 } e := by
  obtain ⟨-, f2, f3, -⟩ := authRouted_facts D.key C q p.reg
  exact ⟨hq, h.signerCorrupt, fun h0 => (h.signer h0).of_eq rfl (f3 h0) rfl rfl rfl,
    fun h1 => ⟨(h.verifier h1).idle, fun pk msg sig hreq =>
      ⟨((h.verifier h1).request pk msg sig hreq).1,
        f2 pk ((h.verifier h1).request pk msg sig hreq).2⟩, (h.verifier h1).answered⟩,
    h.accepted⟩

private theorem AuthCopyInv.putWire {p : AuthChanState} {e : SigState}
    (h : AuthCopyInv D κ C p e) (m σ : List Bool)
    (hq : AuthChanState.IsClean D κ (if D.sig κ σ then { p with wire := some (m, σ) } else p)) :
    AuthCopyInv D κ C (if D.sig κ σ then { p with wire := some (m, σ) } else p) e := by
  revert hq
  cases D.sig κ σ <;> exact fun hq => ⟨hq, h.signerCorrupt,
    fun h0 => (h.signer h0).of_eq rfl rfl rfl rfl rfl,
    fun h1 => (h.verifier h1).of_eq rfl rfl rfl rfl, h.accepted⟩

private theorem AuthCopyInv.keyed {p : AuthChanState} {e : SigState} (h : AuthCopyInv D κ C p e)
    {m pk : List Bool} (hp : p.pending = some m) (hk : e.vk = some pk)
    (hq : (p.register D pk).IsClean D κ) :
    AuthCopyInv D κ C (p.register D pk) (fsigOnInput 0 (.sign m) e).2 := by
  obtain ⟨-, g2, -, g4⟩ := AuthState.input_facts D.key 0 (.send pk) p.reg
  obtain ⟨s1, s2, s3⟩ := fsigOnInput_zero_frame (.sign m) e
  refine ⟨hq, h.signerCorrupt,
    fun h0 => ⟨(h.signer h0).signed, fun msg hmsg => ?_, fun pk' hpk => ?_⟩,
    fun h1 => ⟨fun hc => s1.trans ((h.verifier h1).idle hc), fun pk' msg sig hreq => ?_,
      fun b hb => s1.trans ((h.verifier h1).answered b (s2.symm.trans hb))⟩,
    fun h0 h1 hv => h.accepted h0 h1 (s2.symm.trans hv)⟩
  · rcases s3 msg hmsg with hold | hnew
    · exact (h.signer h0).signing msg hold
    · cases hnew
      exact hp
  · rcases g4 pk' hpk with hold | ⟨-, hreg, -⟩
    · exact (h.signer h0).key pk' hold
    · cases hreg
      exact hk
  · exact ⟨((h.verifier h1).request pk' msg sig (s1.symm.trans hreq)).1,
      g2 pk' ((h.verifier h1).request pk' msg sig (s1.symm.trans hreq)).2⟩

private theorem AuthCopyInv.deliver {p : AuthChanState} {e : SigState}
    (h : AuthCopyInv D κ C p e) {pk m : List Bool} (σ : List Bool)
    (hr : p.reg.slot.read = some pk) (hc : p.candidate = none)
    (hq : AuthChanState.IsClean D κ { p with candidate := some m }) :
    AuthCopyInv D κ C { p with candidate := some m } (fsigOnInput 1 (.verify pk m σ) e).2 := by
  refine ⟨hq, h.signerCorrupt,
    fun h0 => (h.signer h0).of_eq rfl rfl rfl (fsigOnInput_one_pendingSign _ e) rfl,
    fun h1 => ?_, fun h0 h1 hv => ?_⟩
  · obtain ⟨v1, v2⟩ := fsigOnInput_verify pk m σ ((h.verifier h1).idle hc)
    refine ⟨fun hn => (by cases hn), fun pk' msg sig hreq => ?_, fun b hb => ?_⟩
    · cases v1.symm.trans hreq
      exact ⟨rfl, congrArg AuthSlot.msg (AuthSlot.eq_of_read hr)⟩
    · cases v2.symm.trans hb
  · cases (fsigOnInput_verify pk m σ ((h.verifier h1).idle hc)).2.symm.trans hv

/-- The receiver settles its candidate once `fsig` has answered: the candidate is cleared, and
the accepted message may change. -/
private theorem AuthCopyInv.settle {p : AuthChanState} {e : SigState}
    (h : AuthCopyInv D κ C p e) {l : Option (List Bool)}
    (hq : AuthChanState.IsClean D κ { p with latched := l, candidate := none }) {b : Bool}
    (hb : e.verifyOut = some b) :
    AuthCopyInv D κ C { p with latched := l, candidate := none } e :=
  ⟨hq, h.signerCorrupt, fun h0 => (h.signer h0).of_eq rfl rfl rfl rfl rfl,
    fun h1 => ⟨fun _ => (h.verifier h1).answered b hb,
      fun pk msg sig hreq => (by cases ((h.verifier h1).answered b hb).symm.trans hreq),
      (h.verifier h1).answered⟩,
    fun _ _ _ m hm => (by cases hm)⟩

private theorem AuthCopyInv.sigInput {p : AuthChanState} {e : SigState}
    (h : AuthCopyInv D κ C p e) (i : Fin 2) (hi : i ∈ C) (x : SigInput) :
    AuthCopyInv D κ C p (fsigOnInput i x e).2 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨s1, s2, -⟩ := fsigOnInput_zero_frame x e
    exact ⟨h.clean, h.signerCorrupt, fun h0 => absurd hi h0,
      fun h1 => (h.verifier h1).of_eq rfl rfl s1 s2, fun h0 => absurd hi h0⟩
  · exact ⟨h.clean, h.signerCorrupt,
      fun h0 => (h.signer h0).of_eq rfl rfl rfl (fsigOnInput_one_pendingSign x e) rfl,
      fun h1 => absurd hi h1, fun _ h1 => absurd hi h1⟩

/-- The unforgeability step: when `fsig` answers the receiver's request with honest parties, the
verdict `true` means that the sender has recorded the candidate. -/
private theorem AuthCopyInv.verdict {p : AuthChanState} {e : SigState}
    (h : AuthCopyInv D κ C p e) {pk msg sig : List Bool}
    (hpv : e.pendingVerify = some (pk, msg, sig)) (ok : Bool) :
    AuthCopyInv D κ C p { e with
      pendingVerify := none, verifyOut := some (e.verdict pk msg sig ok).1,
      verifyTable := (e.verdict pk msg sig ok).2 } := by
  refine ⟨h.clean, h.signerCorrupt, fun h0 => (h.signer h0).of_eq rfl rfl rfl rfl rfl,
    fun h1 => ⟨fun _ => rfl, fun pk' m' s' hreq => (by cases hreq), fun _ _ => rfl⟩,
    fun h0 h1 hv m hc => ?_⟩
  obtain ⟨hcand, hkey⟩ := (h.verifier h1).request pk msg sig hpv
  have hm : m = msg := Option.some.inj (hc.symm.trans hcand)
  have hv' : some (e.verdict pk msg sig ok).1 = some true := hv
  rw [hm]
  by_contra hne
  rw [SigState.verdict_of_unsigned (sig := sig) ((h.signer h0).key pk hkey)
    (h.signerCorrupt.trans (decide_eq_false h0))
    (fun sig' hmem => hne ((h.signer h0).signed sig' msg hmem)) ok] at hv'
  cases hv'

private theorem AuthCopyInv.sigBack {p : AuthChanState} {e : SigState}
    (h : AuthCopyInv D κ C p e) (q : SigBackQ) : AuthCopyInv D κ C p (fsigOnBackdoor q e).2 := by
  cases q with
  | deliverKeyGen pk =>
    rcases fsigOnBackdoor_deliverKeyGen pk e with heq | ⟨-, hacc, heq⟩ <;> rw [heq]
    · exact h
    · exact ⟨h.clean, h.signerCorrupt,
        fun h0 => ⟨(h.signer h0).signed, (h.signer h0).signing, fun pk' hpk =>
          (Option.some_ne_none pk' (((h.signer h0).key pk' hpk).symm.trans
            (SigState.vk_none_of_acceptsKey hacc))).elim⟩,
        fun h1 => (h.verifier h1).of_eq rfl rfl rfl rfl, h.accepted⟩
  | deliverSign σ =>
    rcases fsigOnBackdoor_deliverSign σ e with heq | ⟨msg, hps, -, heq⟩ <;> rw [heq]
    · exact h
    · exact ⟨h.clean, h.signerCorrupt,
        fun h0 => ⟨fun sig m' hmem => (List.mem_cons.1 hmem).elim
            (fun hhead => ((h.signer h0).signing msg hps).trans
              (congrArg some (Prod.mk.inj hhead).2.symm))
            ((h.signer h0).signed sig m'),
          fun m' hm' => (by cases hm'), (h.signer h0).key⟩,
        fun h1 => (h.verifier h1).of_eq rfl rfl rfl rfl, h.accepted⟩
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok e with ⟨-, heq⟩ | ⟨pk, msg, sig, hpv, heq⟩ <;>
      rw [heq]
    · exact h
    · exact h.verdict hpv ok
  | _ => exact h

/-- The sender's activation that records the message `m`, applied to the copies. -/
private theorem AuthCopyInv.record {p : AuthChanState} {e : SigState}
    (h : AuthCopyInv D κ C p e) {m : List Bool} (hp : p.pending = none)
    (hm : D.msg κ m = true) :
    AuthCopyInv D κ C { p with pending := some m } (fsigOnInput 0 .keyGen e).2 := by
  obtain ⟨s1, s2, s3⟩ := fsigOnInput_zero_frame .keyGen e
  have hno : ∀ m', p.pending ≠ some m' := fun m' h' => Option.some_ne_none m' (h'.symm.trans hp)
  exact ⟨⟨h.clean.param, h.clean.key, fun m' hm' => (by cases hm'; exact hm), h.clean.wire,
      h.clean.candidate, h.clean.latched⟩, h.signerCorrupt,
    fun h0 => ⟨fun sig msg hmem => absurd ((h.signer h0).signed sig msg hmem) (hno msg),
      fun msg hmsg => (s3 msg hmsg).elim
        (fun hold => absurd ((h.signer h0).signing msg hold) (hno msg))
        (fun hk => (by cases hk)),
      (h.signer h0).key⟩,
    fun h1 => (h.verifier h1).of_eq rfl rfl s1 s2,
    fun h0 h1 hv m' hc => absurd (h.accepted h0 h1 (s2.symm.trans hv) m' hc) (hno m')⟩

/-- Every move keeps the invariant of the copies. -/
private theorem AuthMove.copyInv {p p' : AuthChanState} {e e' : SigState}
    (h : AuthCopyInv D κ C p e) (hm : AuthMove D κ C p e (p', e')) :
    AuthCopyInv D κ C p' e' := by
  have hq := hm.isClean h.clean
  cases hm with
  | stay => exact h
  | reg q => exact h.regStep q hq
  | wire m σ hp => exact h.putWire m σ hq
  | keyed m pk hp hk => exact h.keyed hp hk hq
  | deliver pk m σ hr hc hmsg => exact h.deliver σ hr hc hq
  | accept h1 m hc hl hv => exact h.settle hq hv
  | reject hv => exact h.settle hq hv
  | sigInput i hi x => exact h.sigInput i hi x
  | sigBack q => exact h.sigBack q

/-! ### The link with the authenticated channel -/

private theorem AuthLinkInv.of_eq {p p' : AuthChanState} {f : AuthState}
    (h : AuthLinkInv D κ C p f) (hp : p'.pending = p.pending) (hl : p'.latched = p.latched) :
    AuthLinkInv D κ C p' f :=
  ⟨h.param, h.wordDom, h.releasedWord, fun h0 m hm => h.recorded h0 m (hp.symm.trans hm),
    fun h1 => (h.read h1).trans hl.symm, fun h0 h1 => (h.forged h0 h1).trans hl.symm⟩

private theorem AuthLinkInv.unreleased {p : AuthChanState} {f : AuthState}
    (h : AuthLinkInv D κ C p f) (hn : f.slot.msg = none) : f.slot.released = false := by
  cases hr : f.slot.released with
  | false => rfl
  | true => exact absurd (h.releasedWord hr) (by simp [hn])

/-- The link survives the recording of a first valid word by `fauth` for an honest sender. -/
private theorem AuthLinkInv.submit {p : AuthChanState} {f : AuthState}
    (h : AuthLinkInv D κ C p f) (h0 : (0 : Fin 2) ∉ C) {w : List Bool} (hn : f.slot.msg = none)
    (hv : D.msg κ w = true) :
    AuthLinkInv D κ C p { f with slot := { f.slot with msg := some w } } :=
  ⟨h.param, fun m hm => (by cases hm; exact hv), fun _ => rfl,
    fun h0' m hm => (Option.some_ne_none m ((h.recorded h0' m hm).symm.trans hn)).elim,
    fun h1 => (show ({ f.slot with msg := some w } : AuthSlot).read = f.slot.read by
      simp [AuthSlot.read, h.unreleased hn]).trans (h.read h1),
    fun h0' => absurd h0' h0⟩

private theorem authRouted_send (h0 : (0 : Fin 2) ∈ C) (m : List Bool) (f : AuthState) :
    (authRouted D.msg C (.inl (0, .send m)) f).2 =
      { f with slot := f.slot.submit (D.msg f.secParam) m } :=
  congrArg Prod.snd
    (routedPure_inl_of_mem (AuthState.input D.msg) AuthState.backdoor h0 (.send m) f)

private theorem authPush_idle {p : AuthChanState} (e : SigState) (f : AuthState)
    (h : p.latched = none ∨ (1 : Fin 2) ∈ C) : authPush D C (p, e) f = f := by
  have hf : authChanFlush C (p, e) = [] := by
    rcases h with h | h
    · simp only [authChanFlush, h]
    · cases hl : p.latched with
      | none => simp only [authChanFlush, hl]
      | some m => simp only [authChanFlush, hl, h, ↓reduceIte]
  exact (congrArg (fun l => l.foldl (fun f q => (authRouted D.msg C q f).2) f) hf).trans rfl

private theorem authPush_forged {p : AuthChanState} (e : SigState) (f : AuthState)
    {m : List Bool} (hl : p.latched = some m) (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) :
    authPush D C (p, e) f =
      { f with slot := (f.slot.submit (D.msg f.secParam) m).release } := by
  have hf : authChanFlush C (p, e) = [.inl (0, .send m), .inr .release] := by
    simp only [authChanFlush, hl, h1, h0, ↓reduceIte]
  exact (congrArg (fun l => l.foldl (fun f q => (authRouted D.msg C q f).2) f) hf).trans
    ((congrArg (fun g => (authRouted D.msg C (.inr .release) g).2)
      (authRouted_send h0 m f)).trans rfl)

private theorem authPush_honest {p : AuthChanState} (e : SigState) (f : AuthState)
    {m : List Bool} (hl : p.latched = some m) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) :
    authPush D C (p, e) f = { f with slot := f.slot.release } := by
  have hf : authChanFlush C (p, e) = [.inr .release] := by
    simp only [authChanFlush, hl, h1, h0, ↓reduceIte]
  exact (congrArg (fun l => l.foldl (fun f q => (authRouted D.msg C q f).2) f) hf).trans rfl

/-- The closing calls of the simulator change nothing when `fauth` is up to date with the
copies. -/
private theorem authPush_eq_self {p : AuthChanState} (e : SigState) {f : AuthState}
    (h : AuthLinkInv D κ C p f) : authPush D C (p, e) f = f := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact authPush_idle e f (.inr h1)
  · cases hl : p.latched with
    | none => exact authPush_idle e f (.inl hl)
    | some m =>
      obtain ⟨κf, slot⟩ := f
      have hs : slot = { msg := some m, released := true } :=
        AuthSlot.eq_of_read ((h.read h1).trans hl)
      subst hs
      by_cases h0 : (0 : Fin 2) ∈ C
      · exact (authPush_forged e _ hl h0 h1).trans rfl
      · exact (authPush_honest e _ hl h0 h1).trans rfl

/-- The closing calls of the simulator after the receiver's copy has accepted the message `m`:
`fauth` holds `m`, released. -/
private theorem authPush_accept {p : AuthChanState} (e : SigState) {f : AuthState}
    {m : List Bool} (h : AuthLinkInv D κ C p f) (h1 : (1 : Fin 2) ∉ C) (hl : p.latched = none)
    (hm : D.msg κ m = true) (hp : (0 : Fin 2) ∉ C → f.slot.msg = some m) :
    authPush D C ({ p with latched := some m, candidate := none }, e) f =
      { f with slot := { msg := some m, released := true } } := by
  obtain ⟨κf, ⟨msg, rel⟩⟩ := f
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hn : msg = none := (h.forged h0 h1).trans hl
    have hr : rel = false := h.unreleased hn
    have hκ : κf = κ := h.param
    subst hn hr hκ
    refine (authPush_forged e _ rfl h0 h1).trans ?_
    simp [AuthSlot.submit, AuthSlot.release, hm]
  · have hw : msg = some m := hp h0
    subst hw
    exact (authPush_honest e _ rfl h0 h1).trans rfl

private theorem authLink_accept {p : AuthChanState} (e : SigState) {f : AuthState}
    {m : List Bool} (h : AuthLinkInv D κ C p f) (h1 : (1 : Fin 2) ∉ C) (hl : p.latched = none)
    (hm : D.msg κ m = true) (hp : (0 : Fin 2) ∉ C → p.pending = some m) :
    AuthLinkInv D κ C { p with latched := some m, candidate := none }
        (authPush D C ({ p with latched := some m, candidate := none }, e) f) ∧
      ((0 : Fin 2) ∉ C → p.pending =
        (authPush D C ({ p with latched := some m, candidate := none }, e) f).slot.msg) := by
  rw [authPush_accept e h h1 hl hm fun h0 => h.recorded h0 m (hp h0)]
  exact ⟨⟨h.param, fun m' hm' => (by cases hm'; exact hm), fun _ => rfl,
    fun h0 m' hm' => (hp h0).symm.trans hm', fun _ => rfl, fun _ _ => rfl⟩, hp⟩

private theorem authLink_same {p p' : AuthChanState} (e' : SigState) {f : AuthState}
    (hl : AuthLinkInv D κ C p f) (hs : (0 : Fin 2) ∉ C → p.pending = f.slot.msg)
    (hp : p'.pending = p.pending) (hlat : p'.latched = p.latched) :
    AuthLinkInv D κ C p' (authPush D C (p', e') f) ∧
      ((0 : Fin 2) ∉ C → p'.pending = (authPush D C (p', e') f).slot.msg) := by
  rw [authPush_eq_self e' (hl.of_eq hp hlat)]
  exact ⟨hl.of_eq hp hlat, fun h0 => hp.trans (hs h0)⟩

/-- After a move and the closing calls of the simulator, the copies and `fauth` are linked again,
and the copy has recorded the word of `fauth`. -/
private theorem AuthMove.link {p p' : AuthChanState} {e e' : SigState} {f : AuthState}
    (hc : AuthCopyInv D κ C p e) (hl : AuthLinkInv D κ C p f)
    (hs : (0 : Fin 2) ∉ C → p.pending = f.slot.msg) (hm : AuthMove D κ C p e (p', e')) :
    AuthLinkInv D κ C p' (authPush D C (p', e') f) ∧
      ((0 : Fin 2) ∉ C → p'.pending = (authPush D C (p', e') f).slot.msg) := by
  cases hm with
  | accept h1 m hcand hlat hv =>
    exact authLink_accept e hl h1 hlat (hc.clean.candidate m hcand)
      fun h0 => hc.accepted h0 h1 hv m hcand
  | wire m σ hp => cases D.sig κ σ <;> exact authLink_same e hl hs rfl rfl
  | _ => exact authLink_same _ hl hs rfl rfl

/-! ### Bringing the copies up to date -/

/-- Unfolding equation for `authChanSend D κ x (p, e)` in terms of `p.clean` and `fresh`. -/
theorem authChanSend_eq {p : AuthChanState} (e : SigState) (x : AuthInput) :
    authChanSend D κ x (p, e) = match (p.clean D κ).fresh D κ x with
      | some m => ({ p.clean D κ with pending := some m }, (fsigOnInput 0 .keyGen e).2)
      | none => (p.clean D κ, e) := by
  change ((p.clean D κ).onSend D κ x).run 0 e = _
  unfold AuthChanState.onSend
  cases (p.clean D κ).fresh D κ x <;> rfl

/-- With a corrupted sender, the update of the simulator's copies only normalizes the copy of the
protocol state, whatever word `fauth` has recorded. -/
private theorem authChanObserve_of_mem (h0 : (0 : Fin 2) ∈ C) (w : Option (List Bool))
    (p : AuthChanState) (e : SigState) :
    authChanObserve D κ C w (p, e) = (p.clean D κ, e) := by
  cases w with
  | none => rfl
  | some m => simp only [authChanObserve, h0, ↓reduceIte]

private theorem authChanObserve_some (h0 : (0 : Fin 2) ∉ C) (m : List Bool)
    (p : AuthChanState) (e : SigState) :
    authChanObserve D κ C (some m) (p, e) = authChanSend D κ (.send m) (p, e) := by
  simp only [authChanObserve, h0, ↓reduceIte]

/-- Bringing the copies up to date changes nothing when the copy is in normal form and, for an
honest sender, has recorded the word. -/
private theorem authChanObserve_of_synced {p : AuthChanState} (e : SigState)
    {w : Option (List Bool)} (hp : p.IsClean D κ) (hs : (0 : Fin 2) ∉ C → p.pending = w) :
    authChanObserve D κ C w (p, e) = (p, e) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · rw [authChanObserve_of_mem h0, hp.clean_eq]
  · cases w with
    | none => exact congrArg (fun q => (q, e)) hp.clean_eq
    | some m =>
      have hf : p.fresh D κ (.send m) = none := by simp [AuthChanState.fresh, hs h0]
      simp only [authChanObserve_some h0, authChanSend_eq, hp.clean_eq, hf]

/-- Bringing the copies up to date with the word of `fauth` keeps the two invariants, and
afterwards the copy of an honest sender has recorded the word. -/
private theorem authChanObserve_spec {p : AuthChanState} {e : SigState} {f : AuthState}
    (hc : AuthCopyInv D κ C p e) (hl : AuthLinkInv D κ C p f) :
    ∃ p₁ e₁, authChanObserve D κ C f.slot.msg (p, e) = (p₁, e₁) ∧ AuthCopyInv D κ C p₁ e₁ ∧
      AuthLinkInv D κ C p₁ f ∧ ((0 : Fin 2) ∉ C → p₁.pending = f.slot.msg) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact ⟨p, e, by rw [authChanObserve_of_mem h0, hc.clean.clean_eq], hc, hl,
      fun h => absurd h0 h⟩
  by_cases hsync : p.pending = f.slot.msg
  · exact ⟨p, e, authChanObserve_of_synced e hc.clean fun _ => hsync, hc, hl, fun _ => hsync⟩
  cases hp : p.pending with
  | some m' => exact absurd (hp.trans (hl.recorded h0 m' hp).symm) hsync
  | none =>
    cases hw : f.slot.msg with
    | none => exact absurd (hp.trans hw.symm) hsync
    | some m =>
      have hd : D.msg κ m = true := hl.wordDom m hw
      have hf : p.fresh D κ (.send m) = some m := by simp [AuthChanState.fresh, hp, hd]
      refine ⟨{ p with pending := some m }, (fsigOnInput 0 .keyGen e).2, ?_, hc.record hp hd,
        ⟨hl.param, hl.wordDom, hl.releasedWord, fun _ m' hm' => ?_, hl.read, hl.forged⟩,
        fun _ => rfl⟩
      · simp only [authChanObserve_some h0, authChanSend_eq, hc.clean.clean_eq, hf]
      · cases hm'
        exact hw

/-- The sender's input at `fauth`, for a protocol state that has recorded the word of `fauth`:
either the input records nothing on both sides, or it is a first valid message. -/
private theorem authInput_sender_cases {q : AuthChanState} {f : AuthState}
    (hp : q.pending = f.slot.msg) (hκ : f.secParam = κ) (x : AuthInput) :
    (q.fresh D κ x = none ∧ (AuthState.input D.msg 0 x f).2 = f) ∨
      ∃ w, x = .send w ∧ f.slot.msg = none ∧ D.msg κ w = true ∧
        (AuthState.input D.msg 0 x f).2 = { f with slot := { f.slot with msg := some w } } := by
  subst hκ
  cases x with
  | recv => exact .inl ⟨rfl, rfl⟩
  | send w =>
    rcases AuthSlot.submit_cases (D.msg f.secParam) w f.slot with ⟨hc, h⟩ | ⟨hn, hv, h⟩
    · refine .inl ⟨?_, (congrArg (fun t => ({ f with slot := t } : AuthState)) h).trans rfl⟩
      simp [AuthChanState.fresh, hp, hc]
    · exact .inr ⟨w, rfl, hn, hv, congrArg (fun t => ({ f with slot := t } : AuthState)) h⟩

/-! ### The activations of the two executions -/

/-- A network activation of the simulator, computed from the copies after they are brought up to
date and from the result of the step. -/
private theorem authIdealNet_eq (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    {s s₁ s₂ : AuthChanSimState} {f : AuthState}
    {r : AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR}
    (hobs : authChanObserve D κ C f.slot.msg s = s₁)
    (hstep : authChanStep D κ C a s₁ = (r, s₂)) :
    authIdealNet D κ C a (s, f) = (r, (s₂, authPush D C s₂ f)) := by
  subst hobs
  exact congrArg (fun y => (y.1, (y.2, authPush D C y.2 f))) hstep

/-- A network activation of the simulator keeps the invariant and has, on the corresponding
protocol states, the effect of the network activation `authChanStep` of the protocol: the same
reply, and corresponding next states. -/
theorem authIdealNet_spec (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    {x : AuthChanSimState × AuthState} (hx : AuthChanInv D κ C x) :
    AuthChanInv D κ C (authIdealNet D κ C a x).2 ∧
      authChanStep D κ C a (authReal D κ C x) =
        ((authIdealNet D κ C a x).1, authReal D κ C (authIdealNet D κ C a x).2) := by
  obtain ⟨⟨p, e⟩, f⟩ := x
  obtain ⟨hc, hl⟩ := hx
  obtain ⟨p₁, e₁, hobs, hc₁, hl₁, hs₁⟩ := authChanObserve_spec hc hl
  have hmove := authChanStep_move (C := C) a hc₁.clean e₁
  rcases hy : authChanStep D κ C a (p₁, e₁) with ⟨r, p₂, e₂⟩
  rw [hy] at hmove
  obtain ⟨hl₂, hs₂⟩ := hmove.link hc₁ hl₁ hs₁
  have hc₂ := hmove.copyInv hc₁
  rw [authIdealNet_eq a hobs hy]
  refine ⟨⟨hc₂, hl₂⟩, ?_⟩
  change authChanStep D κ C a (authChanObserve D κ C f.slot.msg (p, e)) =
    (r, authChanObserve D κ C (authPush D C (p₂, e₂) f).slot.msg (p₂, e₂))
  rw [hobs, hy, authChanObserve_of_synced e₂ hc₂.clean hs₂]

/-- An input of the honest sender to `fauth` returns nothing, keeps the invariant, and has, on the
corresponding protocol states, the effect of the sender's activation `authChanSend` in the
protocol. -/
theorem authReal_sender (h0 : (0 : Fin 2) ∉ C) {s : AuthChanSimState} {f : AuthState}
    (hx : AuthChanInv D κ C (s, f)) (x : AuthInput) :
    (AuthState.input D.msg 0 x f).1 = none ∧
      AuthChanInv D κ C (s, (AuthState.input D.msg 0 x f).2) ∧
      authChanSend D κ x (authReal D κ C (s, f)) =
        authReal D κ C (s, (AuthState.input D.msg 0 x f).2) := by
  obtain ⟨p, e⟩ := s
  obtain ⟨hc, hl⟩ := hx
  obtain ⟨p₁, e₁, hobs, hc₁, -, hs₁⟩ := authChanObserve_spec hc hl
  refine ⟨by cases x <;> rfl, ?_⟩
  rcases authInput_sender_cases (D := D) (hs₁ h0) hl.param x with
    ⟨hf, heq⟩ | ⟨w, rfl, hn, hv, heq⟩
  · rw [heq]
    refine ⟨⟨hc, hl⟩, ?_⟩
    change authChanSend D κ x (authChanObserve D κ C f.slot.msg (p, e)) =
      authChanObserve D κ C f.slot.msg (p, e)
    simp only [hobs, authChanSend_eq, hc₁.clean.clean_eq, hf]
  · rw [heq]
    refine ⟨⟨hc, hl.submit h0 hn hv⟩, ?_⟩
    change authChanSend D κ (.send w) (authChanObserve D κ C f.slot.msg (p, e)) =
      authChanObserve D κ C (some w) (p, e)
    rw [hn, authChanObserve_some h0]
    change authChanSend D κ (.send w) (p.clean D κ, e) = authChanSend D κ (.send w) (p, e)
    simp only [authChanSend_eq, AuthChanState.clean_clean]

/-- With an honest receiver, the protocol state behind an ideal state is in normal form, and the
receiver's input at `fauth` returns what the receiver of the protocol returns, without changing
the state of `fauth`. -/
theorem authReal_receiver (h1 : (1 : Fin 2) ∉ C) {s : AuthChanSimState} {f : AuthState}
    (hx : AuthChanInv D κ C (s, f)) (x : AuthInput) :
    ∃ p e, authReal D κ C (s, f) = (p, e) ∧ p.clean D κ = p ∧
      AuthState.input D.msg 1 x f = (p.output x, f) := by
  obtain ⟨p, e⟩ := s
  obtain ⟨hc, hl⟩ := hx
  obtain ⟨p₁, e₁, hobs, hc₁, hl₁, -⟩ := authChanObserve_spec hc hl
  refine ⟨p₁, e₁, hobs, hc₁.clean.clean_eq, ?_⟩
  cases x with
  | send w => rfl
  | recv => exact congrArg (fun o => (o, f)) (hl₁.read h1)

/-- The initial states of the ideal execution satisfy the invariant. -/
theorem authChanInv_init :
    AuthChanInv D κ C (({ reg := { secParam := κ } },
      { signerCorrupt := decide ((0 : Fin 2) ∈ C) }), { secParam := κ }) :=
  ⟨⟨⟨rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h)⟩, rfl,
      fun _ => ⟨fun _ _ h => (by simp at h), fun _ h => (by cases h), fun _ h => (by cases h)⟩,
      fun _ => ⟨fun _ => rfl, fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩,
      fun _ _ h => (by cases h)⟩,
    ⟨rfl, fun _ h => (by cases h), fun h => (by cases h), fun _ _ h => (by cases h),
      fun _ => rfl, fun _ _ => rfl⟩⟩

/-- The protocol state behind the initial states of the ideal execution is the initial state of
the protocol execution. -/
theorem authReal_init :
    authReal D κ C (({ reg := { secParam := κ } },
      { signerCorrupt := decide ((0 : Fin 2) ∈ C) }), { secParam := κ }) =
      ({ reg := { secParam := κ } }, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }) :=
  rfl

end Lemmas

end Cslib.Crypto.Protocols.UC
