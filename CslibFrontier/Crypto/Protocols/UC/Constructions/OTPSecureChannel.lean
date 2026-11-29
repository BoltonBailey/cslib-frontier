/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Probability.BitString.List
public import CslibFrontier.Probability.PMF.Bind

/-!
# A one-time-pad secure channel over key exchange and an authenticated channel

This module defines a two-party protocol `padProtocol` that carries one message from party
`0 : Fin 2`, the sender, to party `1 : Fin 2`, the receiver. The sender masks the message with a
key obtained from the ideal key exchange `fke` and submits the result to an authenticated channel;
the receiver unmasks the released word with the same key. The module also defines the simulator
`padSim`, with which the protocol over `fke` is shown to realize the secure message transmission
functionality `fsmt`; that statement is proved on top of this module.

The protocol and the simulator are constructions of this library for the execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. They follow the idea of obtaining a secure
channel from key exchange and authenticated communication (Canetti and Krawczyk, 2002) and are not
a transcription of a published protocol. The conventions are:

* *One subroutine.* A hybrid protocol of this library calls one subroutine, here the key exchange.
  The authenticated channel is embedded in the protocol: `padProtocol` keeps the state of `fauth`
  and answers its network port with `IdealFunctionality.routedStep`, which is the network port of
  `fauth` behind static-corruption routing
  (`IdealFunctionality.routedStep_eq_corruptRouter`).
* *Static corruption.* The program of a corrupted party is not run. The adversary acts for that
  party on the routed ports of the key exchange and of the embedded channel.
* *Pull model.* A party acts only when it is activated. The sender asks for the key once it holds a
  message, and submits the ciphertext at its first activation after the key was delivered to it.
* *Abstract pad.* Masking is a parameter, `PadScheme`. Its law `PadScheme.secrecy` states perfect
  secrecy in the form the simulation uses.

A computational key exchange in place of `fke` (for example Diffie-Hellman) and polynomial-time
certificates for these machines are outside this module (see #6043); multi-message, multi-session,
and adaptive-corruption secure channels are tracked in #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PadScheme`: one-time pads on binary words.
* `Cslib.Crypto.Protocols.UC.PadScheme.xor`: the pad of exclusive or on words of `κ` bits.
* `Cslib.Crypto.Protocols.UC.IdealFunctionality.routedStep`: one step of a functionality seen
  through static-corruption routing.
* `Cslib.Crypto.Protocols.UC.PadState`, `Cslib.Crypto.Protocols.UC.padProtocol`: the protocol.
* `Cslib.Crypto.Protocols.UC.PadSimState`, `Cslib.Crypto.Protocols.UC.padSimWith`,
  `Cslib.Crypto.Protocols.UC.padSim`: the simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.IdealFunctionality.routedStep_eq_corruptRouter`: the routed step is
  the network port of the ideal protocol behind `corruptRouter`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework.
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: secure channels from key exchange.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Pads -/

/-- A one-time pad on binary words, indexed by the security parameter: the domains of keys,
messages and ciphertexts, the masking operation with its two inverses, and samplers for keys and
ciphertexts. The law `secrecy` is perfect secrecy in the form a simulator uses: drawing a key and
masking a fixed message gives the same joint law as drawing a ciphertext and solving for the
key. -/
structure PadScheme : Type where
  /-- The key domain at each security parameter. -/
  keyDom : ℕ → List Bool → Bool
  /-- The message domain at each security parameter. -/
  msgDom : ℕ → List Bool → Bool
  /-- The ciphertext domain at each security parameter. -/
  ctDom : ℕ → List Bool → Bool
  /-- `mask κ k m` is the ciphertext of the message `m` under the key `k`. -/
  mask : ℕ → List Bool → List Bool → List Bool
  /-- `unmask κ k c` is the message whose ciphertext under the key `k` is `c`. -/
  unmask : ℕ → List Bool → List Bool → List Bool
  /-- `unkey κ c m` is the key under which the message `m` has the ciphertext `c`. -/
  unkey : ℕ → List Bool → List Bool → List Bool
  /-- The key sampler. -/
  keyGen : ℕ → ProbComp (List Bool)
  /-- The ciphertext sampler. -/
  ctGen : ℕ → ProbComp (List Bool)
  /-- Masking a valid message under a valid key gives a valid ciphertext. -/
  mask_dom : ∀ κ k m, keyDom κ k → msgDom κ m → ctDom κ (mask κ k m)
  /-- Unmasking a valid ciphertext under a valid key gives a valid message. -/
  unmask_dom : ∀ κ k c, keyDom κ k → ctDom κ c → msgDom κ (unmask κ k c)
  /-- Unmasking undoes masking. -/
  unmask_mask : ∀ κ k m, keyDom κ k → msgDom κ m → unmask κ k (mask κ k m) = m
  /-- Solving for the key gives a valid key. -/
  unkey_dom : ∀ κ c m, ctDom κ c → msgDom κ m → keyDom κ (unkey κ c m)
  /-- The solved key masks the message to the given ciphertext. -/
  mask_unkey : ∀ κ c m, ctDom κ c → msgDom κ m → mask κ (unkey κ c m) m = c
  /-- Sampled keys are valid. -/
  keyGen_dom : ∀ κ k, k ∈ (keyGen κ).eval.support → keyDom κ k
  /-- Sampled ciphertexts are valid. -/
  ctGen_dom : ∀ κ c, c ∈ (ctGen κ).eval.support → ctDom κ c
  /-- Perfect secrecy: for a valid message, a fresh key together with the ciphertext it gives has
  the law of a fresh ciphertext together with the key it determines. -/
  secrecy : ∀ κ m, msgDom κ m →
    (keyGen κ).eval.map (fun k => (k, mask κ k m)) =
      (ctGen κ).eval.map (fun c => (unkey κ c m, c))

/-! ### Routed steps -/

/-- One step of the functionality `G` as it is seen through static-corruption routing with
corrupted parties `C`: an input to a corrupted party runs the party's step, an input to an honest
party is refused, and a backdoor query runs the backdoor step. A protocol that keeps the state of
`G` and answers its network port with this step embeds `G` as a channel
(`IdealFunctionality.routedStep_eq_corruptRouter`). -/
def IdealFunctionality.routedStep {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) :
    RoutedNetQ n In BackQ → StateT G.State ProbComp (RoutedNetR Out BackR) :=
  routeNet C G.onInput G.onBackdoor

/-- Library infrastructure (no cited result): the routed step of a functionality is the network
port of its ideal protocol behind `corruptRouter`, as a private sample of the caller. -/
theorem IdealFunctionality.routedStep_eq_corruptRouter {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    ((corruptRouter C (G.toProtocol κ C)).handle (.inr q)).run s =
      ProbOracleComp.sample ((G.routedStep C q).run s) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte, StateT.run_map,
        ProbOracleComp.sample_map]
      exact StateT.run_map _ _ _
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]
      rfl
  · rw [corruptRouter_handle_inr_inr]
    simp only [IdealFunctionality.routedStep, routeNet, StateT.run_map, ProbOracleComp.sample_map]
    exact StateT.run_map _ _ _

/-! ### The protocol -/

/-- The network queries of `padProtocol`: the routed queries of its embedded authenticated
channel. -/
abbrev PadNetQ : Type := RoutedNetQ 2 AuthInput AuthBackdoor

/-- The network replies of `padProtocol`: the routed replies of its embedded authenticated
channel. -/
abbrev PadNetR : Type := RoutedNetR (List Bool) (Option (List Bool))

/-- The state of `padProtocol`: the embedded authenticated channel and the sender's progress. The
receiver keeps no state of its own. -/
structure PadState : Type where
  /-- The embedded authenticated channel, which carries the ciphertext. -/
  auth : AuthState
  /-- The message the sender has recorded, if any. -/
  pending : Option (List Bool) := none
  /-- Whether the sender has submitted the ciphertext. -/
  sent : Bool := false
  deriving DecidableEq, Repr

/-- The normal form of a protocol state at security parameter `κ`: the channel stores `κ`, a
stored word outside the ciphertext domain empties the channel, and a recorded message outside the
message domain is dropped. Every activation of `padProtocol` starts from the normal form, which is
the state itself on every state the protocol reaches. -/
def PadState.clean (P : PadScheme) (κ : ℕ) (s : PadState) : PadState where
  auth := { secParam := κ, slot := if s.auth.slot.msg.all (P.ctDom κ) then s.auth.slot else {} }
  pending := s.pending.filter (P.msgDom κ)
  sent := s.sent

/-- The sender records the message of the input `send m` if it is valid and no message is recorded
yet. -/
def PadState.record (P : PadScheme) (κ : ℕ) (x : SmtInput) (s : PadState) : PadState :=
  match x with
  | .send m => if s.pending.isNone && P.msgDom κ m then { s with pending := some m } else s
  | .recv => s

/-- The sender's move after it asked the key exchange for the key and obtained the reply `r`: with
a key `k` and a recorded message `m` it submits the ciphertext `P.mask κ k m` to the channel. -/
def PadState.transmit (P : PadScheme) (κ : ℕ) (r : Option (List Bool)) (s : PadState) :
    PadState :=
  match r, s.pending with
  | some k, some m =>
    { s with
      sent := true
      auth := { s.auth with slot := s.auth.slot.submit (P.ctDom κ) (P.mask κ k m) } }
  | _, _ => s

/-- The receiver's output given the reply `r` of the key exchange: the released word unmasked
under the key, once both are there. -/
def PadState.output (P : PadScheme) (κ : ℕ) (r : Option (List Bool)) (s : PadState) :
    Option (List Bool) :=
  r.bind fun k => s.auth.slot.read.map (P.unmask κ k)

/-- The one-time-pad protocol in the hybrid model of a key exchange with party port
`Unit`/`List Bool`: two parties, static corruption, one message, pull model.

* The sender `0` records the first valid message. While it holds a message it has not sent, each
  of its activations asks the key exchange for the key; with the key it submits the masked message
  to the embedded authenticated channel.
* Every activation of the receiver `1` asks the key exchange for the key and returns the released
  word unmasked under it, once both are there.
* The network port is the routed network port of the embedded channel `fauth P.ctDom`.
* The program of a corrupted party is not run: its activation returns `none`.

This is a construction of this library, composed with `fke` by `compose`. -/
def padProtocol (P : PadScheme) :
    HybridProtocol 2 SmtInput (List Bool) PadNetQ PadNetR Unit (List Bool) :=
  fun κ C =>
    { State := PadState
      init := pure { auth := { secParam := κ } }
      handle
        | .inl (i, x) => fun s =>
            if i ∈ C then pure ((none : Option (List Bool)), s)
            else if i = 0 then
              let s₁ := (s.clean P κ).record P κ x
              if s₁.pending.isSome && !s₁.sent then do
                let r ← ProbOracleComp.query (spec := partySpec 2 Unit (List Bool)) (0, ())
                pure ((none : Option (List Bool)), s₁.transmit P κ r)
              else pure ((none : Option (List Bool)), s₁)
            else do
              let r ← ProbOracleComp.query (spec := partySpec 2 Unit (List Bool)) (1, ())
              pure ((s.clean P κ).output P κ r, s.clean P κ)
        | .inr q => fun s =>
            (fun y => (y.1, { s.clean P κ with auth := y.2 })) <$>
              ProbOracleComp.sample (((fauth P.ctDom).routedStep C q).run (s.clean P κ).auth) }

/-! ### The simulator -/

/-- The state of the simulator `padSimWith`: its own copies of the embedded authenticated channel
and of the key exchange, as the adversary has driven them so far. -/
structure PadSimState : Type where
  /-- The copy of the embedded authenticated channel. -/
  auth : AuthState
  /-- The copy of the key exchange. -/
  ke : KeState
  deriving DecidableEq, Repr

/-- The simulator's copies at the start of the ideal execution. -/
def PadSimState.initial (κ : ℕ) (C : Finset (Fin 2)) : PadSimState where
  auth := { secParam := κ }
  ke :=
    if C = ∅ then { secParam := κ, external := false, key := some [] }
    else { secParam := κ, external := true, key := none }

/-- The adversary's queries to the composed protocol `compose (padProtocol P) (fke ..).toProtocol`
behind static-corruption routing: inputs to corrupted parties, queries to the embedded channel,
and routed queries to the key exchange. -/
abbrev PadRealQ : Type := RoutedNetQ 2 SmtInput (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)

/-- The replies to `PadRealQ`. -/
abbrev PadRealR : Type :=
  RoutedNetR (List Bool) (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool))

/-- Record in the key exchange copy what the status `st` of `fsmt` shows about honest parties: an
honest sender has asked for the key once it holds a message, and an honest receiver once it has
been activated. -/
def PadSimState.observe (C : Finset (Fin 2)) (st : SmtStatus) (s : PadSimState) : PadSimState :=
  { s with
    ke := { s.ke with
      req0 := if (0 : Fin 2) ∈ C then s.ke.req0 else st.submitted
      req1 := if (1 : Fin 2) ∈ C then s.ke.req1 else st.receiverActive } }

/-- Whether the simulator must now produce the ciphertext: the sender is honest, its message is
live, and the channel copy holds no word yet. -/
def PadSimState.needsCt (C : Finset (Fin 2)) (st : SmtStatus) (s : PadSimState) : Bool :=
  decide ((0 : Fin 2) ∉ C) && st.live && s.auth.slot.msg.isNone

/-- Submit the word `c` to the channel copy. -/
def PadSimState.putCt (P : PadScheme) (κ : ℕ) (c : List Bool) (s : PadSimState) : PadSimState :=
  { s with auth := { s.auth with slot := s.auth.slot.submit (P.ctDom κ) c } }

/-- Produce the ciphertext when `fetch` holds. With a corrupted receiver the simulator has read
the message `got` and masks it under the key of its key exchange copy; with an honest receiver it
shows the fresh ciphertext `c`. -/
def PadSimState.materialise (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (fetch : Bool)
    (got : Option (List Bool)) (c : List Bool) (s : PadSimState) : PadSimState :=
  if fetch then
    if (1 : Fin 2) ∈ C then
      match got, s.ke.key with
      | some m, some k => s.putCt P κ (P.mask κ k m)
      | _, _ => s
    else s.putCt P κ c
  else s

/-- The simulator's step on its copies: the routed step of the functionality the query addresses,
which is what the protocol's embedded channel and the key exchange do with the same query. -/
def PadSimState.step (P : PadScheme) (C : Finset (Fin 2)) (s : PadSimState) :
    PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor →
      ProbComp ((PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) × PadSimState)
  | .inl a => (fun y => (.inl y.1, { s with auth := y.2 })) <$>
      ((fauth P.ctDom).routedStep C a).run s.auth
  | .inr b => (fun y => (.inr y.1, { s with ke := y.2 })) <$>
      ((fke P.keyGen P.keyDom).routedStep C b).run s.ke

/-- Whether the receiver can read in the copies: its key is out and the ciphertext is released. -/
def PadSimState.due (s : PadSimState) : Bool := s.ke.out1 && s.auth.slot.released

/-- The calls with which the simulator brings `fsmt` up to date with its copies. With an honest
sender it arms the transmission once the sender's key is out. With an honest receiver that can
read, it has the message delivered; if the sender is corrupted it first submits, as the sender,
the message that the receiver would compute. Every call is harmless when repeated. -/
def PadSimState.flush (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (s : PadSimState) :
    List (RoutedNetQ 2 SmtInput SmtBackdoor) :=
  let arm : List (RoutedNetQ 2 SmtInput SmtBackdoor) :=
    if (0 : Fin 2) ∉ C ∧ s.ke.out0 then [.inr .arm] else []
  let deliver : List (RoutedNetQ 2 SmtInput SmtBackdoor) :=
    if (1 : Fin 2) ∉ C ∧ s.due then
      if (0 : Fin 2) ∉ C then [.inr .deliver]
      else
        match s.ke.key, s.auth.slot.msg with
        | some k, some c => [.inr .arm, .inl (0, .send (P.unmask κ k c)), .inr .deliver]
        | _, _ => []
    else []
  arm ++ deliver

/-- The status in a reply of the routed network port of `fsmt`. -/
def padStatus : RoutedNetR (List Bool) SmtStatus → SmtStatus
  | .inr st => st
  | .inl _ => { submitted := false, live := false, receiverActive := false }

/-- The party output in a reply of the routed network port of `fsmt`. -/
def padOutput : RoutedNetR (List Bool) SmtStatus → Option (List Bool)
  | .inl o => o
  | .inr _ => none

/-- When `b` holds, have the live message delivered and read it as the receiver. -/
def padFetch (b : Bool) :
    ProbOracleComp (netSpec (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus))
      (Option (List Bool)) :=
  if b then do
    let _ ← queryNet (.inr .deliver)
    padOutput <$> queryNet (.inl (1, .recv))
  else pure none

/-- Issue the network calls of a list in order and ignore the replies. -/
def padCallAll {Q R : Type} (qs : List Q) : ProbOracleComp (netSpec Q R) Unit :=
  qs.foldlM (fun _ q => (fun _ => ()) <$> queryNet q) ()

/-- The simulator for `padProtocol` over `fke` against `fsmt`, drawing its ciphertexts from
`gen`. It keeps copies of the embedded authenticated channel and of the key exchange and answers
every query to them from the copies, so the adversary sees the same interface as in the protocol.
An input for a corrupted party is answered `none`, as the protocol does. On every other query it

1. reads the status of `fsmt` and records which honest parties have asked for the key;
2. if an honest sender's message is live and the channel copy is still empty, fills the copy: with
   a corrupted receiver it has the message delivered, reads it as the receiver and masks it under
   the key the adversary chose; with an honest receiver it draws a ciphertext from `gen`;
3. runs the routed step of `fauth` or `fke` on the copy the query addresses;
4. brings `fsmt` up to date with the copies (`PadSimState.flush`).

Without corruption the key exchange copy holds the placeholder key `[]`: the adversary never sees
the key, and the ciphertext it sees is drawn without it. -/
def padSimWith (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) :
    Adversary 2 PadRealQ PadRealR (RoutedNetQ 2 SmtInput SmtBackdoor)
      (RoutedNetR (List Bool) SmtStatus) :=
  fun κ C =>
    { State := PadSimState
      init := pure (PadSimState.initial κ C)
      handle
        | .inl _ => fun s => pure (.inl none, s)
        | .inr a => fun s => do
            let st ← padStatus <$> queryNet (.inr .status)
            let s₁ := s.observe C st
            let got ← padFetch (s₁.needsCt C st && decide ((1 : Fin 2) ∈ C))
            let c ← ProbOracleComp.sample
              (if s₁.needsCt C st && decide ((1 : Fin 2) ∉ C) then gen κ else pure [])
            let s₂ := s₁.materialise P κ C (s₁.needsCt C st) got c
            let y ← ProbOracleComp.sample (s₂.step P C a)
            padCallAll (y.2.flush P κ C)
            pure (.inr y.1, y.2) }

/-- The simulator for `padProtocol`: `padSimWith` drawing from the ciphertext sampler of the
pad. -/
abbrev padSim (P : PadScheme) :
    Adversary 2 PadRealQ PadRealR (RoutedNetQ 2 SmtInput SmtBackdoor)
      (RoutedNetR (List Bool) SmtStatus) :=
  padSimWith P P.ctGen

/-! ### The XOR pad -/

/-- The one-time pad on `κ`-bit words: keys, messages and ciphertexts are the words of length
`κ`, masking is the pointwise exclusive or `List.zipWith Bool.xor`, which is its own inverse in
either argument, and keys and ciphertexts are uniform words (`BitString.sampleList`). It is the
pad of the cipher `otpCipher`, in the form `PadScheme` asks for. -/
noncomputable def PadScheme.xor : PadScheme where
  keyDom κ w := decide (w.length = κ)
  msgDom κ w := decide (w.length = κ)
  ctDom κ w := decide (w.length = κ)
  mask _ k m := List.zipWith Bool.xor k m
  unmask _ k c := List.zipWith Bool.xor k c
  unkey _ c m := List.zipWith Bool.xor c m
  keyGen κ := BitString.sampleList κ
  ctGen κ := BitString.sampleList κ
  mask_dom κ k m hk hm := by
    simp only [decide_eq_true_eq] at hk hm ⊢
    rw [List.length_zipWith, hk, hm, Nat.min_self]
  unmask_dom κ k c hk hc := by
    simp only [decide_eq_true_eq] at hk hc ⊢
    rw [List.length_zipWith, hk, hc, Nat.min_self]
  unmask_mask κ k m hk hm := by
    simp only [decide_eq_true_eq] at hk hm
    exact BitString.zipWith_xor_self_left k m (hk.trans hm.symm)
  unkey_dom κ c m hc hm := by
    simp only [decide_eq_true_eq] at hc hm ⊢
    rw [List.length_zipWith, hc, hm, Nat.min_self]
  mask_unkey κ c m hc hm := by
    simp only [decide_eq_true_eq] at hc hm
    exact BitString.zipWith_xor_self_right c m (hc.trans hm.symm)
  keyGen_dom κ k hk := by
    rw [BitString.eval_sampleList] at hk
    simpa using BitString.length_of_mem_support_uniformList hk
  ctGen_dom κ c hc := by
    rw [BitString.eval_sampleList] at hc
    simpa using BitString.length_of_mem_support_uniformList hc
  secrecy κ m hm := by
    simp only [decide_eq_true_eq] at hm
    subst hm
    simp only [BitString.eval_sampleList]
    have hR : (BitString.uniformList m.length).map (fun c => (List.zipWith Bool.xor c m, c)) =
        (BitString.uniformList m.length).map fun k =>
          (List.zipWith Bool.xor (List.zipWith Bool.xor k m) m, List.zipWith Bool.xor k m) :=
      (congrArg (PMF.map fun c => (List.zipWith Bool.xor c m, c))
        (BitString.uniformList_map_zipWith_xor m)).symm.trans (PMF.map_comp _ _ _)
    refine Eq.trans ?_ hR.symm
    have hpt : ∀ k ∈ (BitString.uniformList m.length).support,
        (k, List.zipWith Bool.xor k m) =
          (List.zipWith Bool.xor (List.zipWith Bool.xor k m) m, List.zipWith Bool.xor k m) :=
      fun k hk => by
        rw [BitString.zipWith_xor_self_right k m
          (BitString.length_of_mem_support_uniformList hk)]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun k hk => congrArg PMF.pure (hpt k hk)

end Cslib.Crypto.Protocols.UC
