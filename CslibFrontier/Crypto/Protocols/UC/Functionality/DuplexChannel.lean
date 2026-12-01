/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel

/-!
# Two-direction single-message ideal authenticated channel

This module defines `fauthDuplex`, a two-party single-message-per-direction authenticated channel
between party `0 : Fin 2` and party `1 : Fin 2` in the execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. It reuses `AuthSlot` and `AuthInput` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`: each party `i` owns one outgoing
slot `s.get i` read by its peer `1 - i`, while the adversary may inspect either slot (`leak i`)
and release it (`release i`) without modifying the recorded word.

This is an original construction of this library adapted from the message authentication
functionality of Canetti's universal composability framework ([Canetti2020], section
"Authenticated Communication"), not a direct transcription of that definition: backdoor access is
queried (pulled), corruption is static (and the functionality does not branch on the corrupted
set), each direction accepts only its first valid submission in `dom κ`, and both directions are
packaged into one functionality for single-subroutine composition (`UC.compose`). Multi-message,
multi-session, adaptive-corruption, and push-based extensions are tracked in #8377; computational
polynomial-time realizations and efficiency witnesses are tracked in #8377 and #5293.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DuplexBackdoor`: adversary queries `leak i` and `release i`.
* `Cslib.Crypto.Protocols.UC.DuplexState`: the security parameter and one `AuthSlot` per sender,
  with slot operations `DuplexState.get`, `DuplexState.set`, and pure step functions
  `DuplexState.input`, `DuplexState.backdoor`, and `DuplexState.routed`.
* `Cslib.Crypto.Protocols.UC.fauthDuplex`: the two-direction authenticated channel functionality.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the section "Authenticated
  Communication".
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- Backdoor queries of `fauthDuplex`: inspect the word recorded by sender `i` (`leak i`), or
release it to the peer `1 - i` (`release i`). -/
inductive DuplexBackdoor : Type
  /-- Read the recorded word in sender `i`'s slot, if any. -/
  | leak (i : Fin 2)
  /-- Release sender `i`'s recorded word to its peer `1 - i`. -/
  | release (i : Fin 2)
  deriving DecidableEq, Repr

/-- The state of `fauthDuplex`: the security parameter and one authenticated slot per sender. -/
structure DuplexState : Type where
  /-- The security parameter stored at initialization; it indexes the message domain `dom`. -/
  secParam : ℕ
  /-- The authenticated slot from party `0` to party `1`. -/
  slot0 : AuthSlot := {}
  /-- The authenticated slot from party `1` to party `0`. -/
  slot1 : AuthSlot := {}
  deriving DecidableEq, Repr

/-- The outgoing slot of sender `i`. -/
def DuplexState.get (s : DuplexState) (i : Fin 2) : AuthSlot :=
  if i = 0 then s.slot0 else s.slot1

/-- Replace the outgoing slot of sender `i` with `t`. -/
def DuplexState.set (s : DuplexState) (i : Fin 2) (t : AuthSlot) : DuplexState :=
  if i = 0 then { s with slot0 := t } else { s with slot1 := t }

/-- Updating sender `i`'s slot and reading it back yields the new slot. -/
@[simp] theorem DuplexState.get_set_self (s : DuplexState) (i : Fin 2) (t : AuthSlot) :
    (s.set i t).get i = t := by
  fin_cases i <;> rfl

/-- Updating sender `i`'s slot leaves any other sender `j`'s slot unchanged. -/
@[simp] theorem DuplexState.get_set_of_ne (s : DuplexState) {i j : Fin 2} (h : j ≠ i)
    (t : AuthSlot) : (s.set i t).get j = s.get j := by
  fin_cases i <;> fin_cases j <;> simp_all [DuplexState.get, DuplexState.set]

/-- Updating sender `i`'s slot preserves `secParam`. -/
@[simp] theorem DuplexState.secParam_set (s : DuplexState) (i : Fin 2) (t : AuthSlot) :
    (s.set i t).secParam = s.secParam := by
  fin_cases i <;> rfl

/-- Updating sender `i`'s slot with its existing contents is the identity. -/
@[simp] theorem DuplexState.set_get_self (s : DuplexState) (i : Fin 2) :
    s.set i (s.get i) = s := by
  fin_cases i <;> rfl

/-- Pure step of `fauthDuplex` on input `x` of party `i`: `send w` submits `w` into sender `i`'s
slot under `dom s.secParam`, and `recv` reads the peer `1 - i`'s slot once released. -/
def DuplexState.input (dom : ℕ → List Bool → Bool) (i : Fin 2) (x : AuthInput) (s : DuplexState) :
    Option (List Bool) × DuplexState :=
  match x with
  | .send w => (none, s.set i ((s.get i).submit (dom s.secParam) w))
  | .recv => ((s.get (1 - i)).read, s)

/-- Pure step of `fauthDuplex` on backdoor query `q`. -/
def DuplexState.backdoor (q : DuplexBackdoor) (s : DuplexState) :
    Option (List Bool) × DuplexState :=
  match q with
  | .leak i => ((s.get i).msg, s)
  | .release i => (none, s.set i (s.get i).release)

/-- Static-corruption-routed pure step of `fauthDuplex` built via `routedPure`. -/
def DuplexState.routed (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 AuthInput DuplexBackdoor) (s : DuplexState) :
    RoutedNetR (List Bool) (Option (List Bool)) × DuplexState :=
  routedPure C (DuplexState.input dom) DuplexState.backdoor q s

/-- Two-direction single-message authenticated channel between parties `0` and `1` for message
domain `dom`: static corruption, one message per direction (first valid submission wins), and a
queried backdoor (`leak i` / `release i`). The adversary cannot alter a submitted word, and the
functionality does not branch on the corrupted set.

This is an original construction of this library after the message authentication functionality of
[Canetti2020], section "Authenticated Communication", not that definition. -/
def fauthDuplex (dom : ℕ → List Bool → Bool) :
    IdealFunctionality 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) where
  State := DuplexState
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (DuplexState.input dom i x s)
  onBackdoor q s := pure (DuplexState.backdoor q s)

end Cslib.Crypto.Protocols.UC
