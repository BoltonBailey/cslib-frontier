/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Ideal authenticated and secure message transmission

This module defines two ideal functionalities for the execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`: an authenticated channel `fauth` and a secure
message transmission functionality `fsmt`. Both carry one message from party `0 : Fin 2`, the
sender, to party `1 : Fin 2`, the receiver.

Both are constructions of this library after definitions of Canetti's universal composability
framework, not those definitions: `fauth` follows the functionality of the figure "The Message
Authentication functionality" (section "Authenticated Communication"), and `fsmt` the one of the
figure "The Secure Message Transmission functionality" (section "Secure Communication"). The
differences are conventions of this library:

* *Queried backdoor.* Messages are pulled in this execution model. A functionality does not notify
  the adversary; the adversary queries the backdoor, and the receiver polls for its output.
* *Static corruption.* The corrupted parties are fixed before the execution, and neither
  functionality depends on them: a corrupted sender is the adversary submitting the message.
* *One message.* Each functionality transmits a single message. The first valid submission is
  recorded and every later submission is ignored.
* *Fixed message domain.* Messages are words of a domain `dom κ` fixed by the security parameter,
  which the functionality stores when it starts. A word outside the domain is ignored, so `fsmt`
  reveals no content or length of the message beyond the three status flags.
* *Arming.* In `fsmt` the adversary sets a flag `armed`, and the message becomes `live` at the
  first activation of the sender after that; only a live message can be delivered. This mirrors a
  pulled protocol, where the sender can transmit only when it is activated after its key arrived.

Multi-message, multi-session, and adaptive-corruption channel functionalities and push-based
extensions are tracked in #8377; computational polynomial-time realizations are tracked in #6043.

Nothing is proved about the functionalities here. Each is given by its two step functions on
the state, so that a construction can reason about one activation as a function. They are the
ideal objects of the one-time-pad secure channel of
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthSlot`: one authenticated transmission, with the operations
  `AuthSlot.submit`, `AuthSlot.release` and `AuthSlot.read`.
* `Cslib.Crypto.Protocols.UC.fauth`: the single-message authenticated channel, with the steps
  `AuthState.input` and `AuthState.backdoor`.
* `Cslib.Crypto.Protocols.UC.fsmt`: the single-message secure transmission functionality, with
  the steps `SmtState.input` and `SmtState.backdoor`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the sections "Authenticated
  Communication" and "Secure Communication".
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Authenticated transmission slots -/

/-- One authenticated transmission: the submitted word, and whether the adversary has released it
to the receiver. -/
structure AuthSlot : Type where
  /-- The submitted word, once a valid word was submitted. -/
  msg : Option (List Bool) := none
  /-- Whether the word has been released to the receiver. -/
  released : Bool := false
  deriving DecidableEq, Repr

/-- Submit the word `w`: it is recorded if no word is recorded yet and `valid w` holds, so the
first valid submission wins. -/
def AuthSlot.submit (valid : List Bool → Bool) (w : List Bool) (t : AuthSlot) : AuthSlot :=
  if t.msg.isNone && valid w then { t with msg := some w } else t

/-- Release the recorded word to the receiver. Nothing happens before a word is recorded. -/
def AuthSlot.release (t : AuthSlot) : AuthSlot :=
  if t.msg.isSome then { t with released := true } else t

/-- The receiver's view: the recorded word, once it is released. -/
def AuthSlot.read (t : AuthSlot) : Option (List Bool) :=
  if t.released then t.msg else none

/-! ### The authenticated channel -/

/-- Party inputs to `fauth`: the sender `0` submits the word `w` (`send w`), and the receiver `1`
polls for the released word (`recv`). An input of the other party has no effect. -/
inductive AuthInput : Type
  | send (w : List Bool)
  | recv
  deriving DecidableEq, Repr

/-- Backdoor queries of `fauth`: read the recorded word (`leak`), or release it to the receiver
(`release`). -/
inductive AuthBackdoor : Type
  | leak
  | release
  deriving DecidableEq, Repr

/-- The state of `fauth`: the security parameter and the transmission. -/
structure AuthState : Type where
  /-- The security parameter, stored at initialization; it fixes the message domain. -/
  secParam : ℕ
  /-- The transmission. -/
  slot : AuthSlot := {}
  deriving DecidableEq, Repr

/-- The step of `fauth` on the input `x` of party `i`, as a function of the state: the party's
output and the next state. Only the sender `0` submits, and only the receiver `1` reads. -/
def AuthState.input (dom : ℕ → List Bool → Bool) (i : Fin 2) (x : AuthInput) (s : AuthState) :
    Option (List Bool) × AuthState :=
  match x with
  | .send w => (none, if i = 0 then { s with slot := s.slot.submit (dom s.secParam) w } else s)
  | .recv => (if i = 1 then s.slot.read else none, s)

/-- The step of `fauth` on the backdoor query `q`, as a function of the state: the reply and the
next state. -/
def AuthState.backdoor (q : AuthBackdoor) (s : AuthState) : Option (List Bool) × AuthState :=
  match q with
  | .leak => (s.slot.msg, s)
  | .release => (none, { s with slot := s.slot.release })

/-- Single-message authenticated channel from party `0` to party `1` for the message domain `dom`:
two parties, static corruption, one message, queried backdoor. The sender submits a word of
`dom κ`; the adversary reads it on the backdoor and decides when it is released; the receiver
polls and obtains the word once it is released. The adversary cannot change the word, and the
functionality does not depend on the corrupted parties.

This is a construction of this library after the message authentication functionality of the
universal composability framework [Canetti2020], not that definition: the adversary queries
instead of being notified, corruption is static, and only the first valid word is transmitted. -/
def fauth (dom : ℕ → List Bool → Bool) :
    IdealFunctionality 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) where
  State := AuthState
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (AuthState.input dom i x s)
  onBackdoor q s := pure (AuthState.backdoor q s)

/-! ### Secure message transmission -/

/-- Party inputs to `fsmt`. The sender `0` submits the message `m` (`send m`) or is activated
without submitting (`recv`). Every input of the receiver `1` polls for the delivered message. -/
inductive SmtInput : Type
  | send (m : List Bool)
  | recv
  deriving DecidableEq, Repr

/-- Backdoor queries of `fsmt`: read the status (`status`), arm the transmission (`arm`), or
deliver a live message to the receiver (`deliver`). Every query is answered with the status
after it. -/
inductive SmtBackdoor : Type
  | status
  | arm
  | deliver
  deriving DecidableEq, Repr

/-- What `fsmt` shows the adversary: three flags, and no part of the message. -/
structure SmtStatus : Type where
  /-- Whether a message has been submitted. -/
  submitted : Bool
  /-- Whether the message is live, that is, ready to be delivered. -/
  live : Bool
  /-- Whether the receiver has been activated. -/
  receiverActive : Bool
  deriving DecidableEq, Repr

/-- The state of `fsmt`. -/
structure SmtState : Type where
  /-- The security parameter, stored at initialization; it fixes the message domain. -/
  secParam : ℕ
  /-- The submitted message, once a valid message was submitted. -/
  msg : Option (List Bool) := none
  /-- Whether the adversary has armed the transmission. -/
  armed : Bool := false
  /-- Whether the message is live: recorded, and the sender was activated after arming. -/
  live : Bool := false
  /-- Whether the receiver has been activated. -/
  receiverActive : Bool := false
  /-- Whether the message has been delivered to the receiver. -/
  delivered : Bool := false
  deriving DecidableEq, Repr

/-- The step of `fsmt` on the input `x` of party `i`, as a function of the state: the party's
output and the next state. The sender `0` records the first valid message, and the message becomes
live at an activation of the sender once the transmission is armed. Every input of the receiver
`1` polls for the delivered message. -/
def SmtState.input (dom : ℕ → List Bool → Bool) (i : Fin 2) (x : SmtInput) (s : SmtState) :
    Option (List Bool) × SmtState :=
  if i = 0 then
    let s₁ : SmtState := match x with
      | .send m => if s.msg.isNone && dom s.secParam m then { s with msg := some m } else s
      | .recv => s
    (none, if s₁.armed && s₁.msg.isSome then { s₁ with live := true } else s₁)
  else
    (if s.delivered then s.msg else none, { s with receiverActive := true })

/-- The step of `fsmt` on the backdoor query `q`, as a function of the state: the status after the
query and the next state. -/
def SmtState.backdoor (q : SmtBackdoor) (s : SmtState) : SmtStatus × SmtState :=
  let s₁ : SmtState := match q with
    | .status => s
    | .arm => { s with armed := true }
    | .deliver => if s.live then { s with delivered := true } else s
  ({ submitted := s₁.msg.isSome, live := s₁.live, receiverActive := s₁.receiverActive }, s₁)

/-- Single-message secure transmission from party `0` to party `1` for the message domain `dom`:
two parties, static corruption, one message, queried backdoor. The sender submits a message of
`dom κ`. The adversary sees only the status flags `SmtStatus`. Once it has armed the transmission,
the message becomes live at the next activation of the sender, and the adversary can then have it
delivered; the receiver polls and obtains the message once it is delivered. The functionality does
not depend on the corrupted parties.

This is a construction of this library after the secure message transmission functionality of
the universal composability framework [Canetti2020], not that definition: the adversary queries
instead of being notified, corruption is static, only the first valid message is transmitted, the
message domain is fixed by the security parameter (so no length is leaked), and delivery waits
for the arming flag and a later activation of the sender. -/
def fsmt (dom : ℕ → List Bool → Bool) :
    IdealFunctionality 2 SmtInput (List Bool) SmtBackdoor SmtStatus where
  State := SmtState
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (SmtState.input dom i x s)
  onBackdoor q s := pure (SmtState.backdoor q s)

end Cslib.Crypto.Protocols.UC
